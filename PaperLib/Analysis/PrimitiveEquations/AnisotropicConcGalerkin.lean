module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicLimit
public import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Clamped Linear Galerkin ODE for the $\varepsilon$-Anisotropic Concentration

This module constructs the finite-dimensional linear Galerkin approximations for the shifted
$\varepsilon$-anisotropic concentration equation driven by a known global spectral velocity
solution `a`:
$$
  \partial_t c_N + P_N\!\bigl((P_N \mathbf{u} \cdot \nabla) c_N\bigr)
  - \frac{1}{h} P_N u_3 - \bigl(\varepsilon K_1 \partial_1^2 + K_2 \partial_2^2 +
    K_3 \partial_3^2\bigr) c_N = P_N s^\varepsilon.
$$
By augmenting the state space to `ℝ × ConcState N` with clamped time `t ↦ max 0 (min t T)` and
clamped convective state `ballRetract R x`, the time-dependent linear ODE is solved directly via
`ODE.globalSolution`. Unconditional linear $H^2$ Grönwall estimates yield automatic unclamping on
`[0, T]` and uniform $L^2(0, T; H^3)$ bounds.

## Main sections

1. **Modal RHS and time-augmented Galerkin ODE**: `concModalRHS`, `ConcState`, `concClampTime`,
   `concVelTrunc`, `concGalerkinField`, `exists_lipschitz_concGalerkinField`, `concGalerkinSol`,
   and Hermitian / $z$-odd symmetry preservation (`concGalerkinSol_symmetries`).
2. **Uniform $H^2$ and $L^2(0, T; H^3)$ bounds**: `concStateEnergy`, `concStateDissip`, and
   `concGalerkinSol_uniform_bounds` with automatic unclamping.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.PrimitiveEquations

@[expose] public section

/-! ### 1. Modal RHS and time-augmented linear concentration Galerkin ODE -/

section ConcGalerkinODE

/-- Spectral right-hand side of the shifted $\varepsilon$-anisotropic concentration equation at
mode `k`: $-\nu_K(k) c_k - ((u \cdot \nabla) c)_k + \frac{1}{h} u_{3,k} + \hat{s}_k$. -/
def concModalRHS (K₁ K₂ K₃ L₁ L₂ h ε : ℝ) (u : Fin 3 → Mode3 → ℂ)
    (sHat c : Mode3 → ℂ) (k : Mode3) : ℂ :=
  -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * c k -
    convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) c k +
    ((1 / h : ℝ) : ℂ) * u 2 k + sHat k

/-- Definitional evaluation lemma for `concModalRHS`. -/
@[simp, grind =] theorem concModalRHS_apply (K₁ K₂ K₃ L₁ L₂ h ε : ℝ)
    (u : Fin 3 → Mode3 → ℂ) (sHat c : Mode3 → ℂ) (k : Mode3) :
    concModalRHS K₁ K₂ K₃ L₁ L₂ h ε u sHat c k =
      -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * c k -
        convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) c k +
        ((1 / h : ℝ) : ℂ) * u 2 k + sHat k := rfl

/-- Finite-dimensional spectral Galerkin state space for the shifted concentration on
`modeBox N`. -/
abbrev ConcState (N : ℕ) := ModeBoxSub N → ℂ

/-- Time clamp onto `[0, T]` used to make the time-augmented ODE globally Lipschitz on `ℝ`. -/
def concClampTime (T t : ℝ) : ℝ := max 0 (min t T)

/-- Definitional unfolding of `concClampTime`. -/
@[simp, grind =] theorem concClampTime_def (T t : ℝ) :
    concClampTime T t = max 0 (min t T) := rfl

theorem concClampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    concClampTime T t ∈ Icc 0 T := by
  simp only [concClampTime_def, mem_Icc, le_max_iff, le_refl, true_or, max_le_iff, hT,
    min_le_right, and_self]

theorem concClampTime_eq_self {T t : ℝ} (ht : t ∈ Icc 0 T) :
    concClampTime T t = t := by
  simp only [concClampTime_def, min_eq_left ht.2, max_eq_right ht.1]

theorem abs_concClampTime_sub_le (T t₁ t₂ : ℝ) :
    |concClampTime T t₁ - concClampTime T t₂| ≤ |t₁ - t₂| := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    simp only [max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmin : ∀ a b : ℝ, |min a T - min b T| ≤ |a - b| := fun a b ↦ by
    simp only [min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  simp only [concClampTime_def]
  exact (hmax _ _).trans (hmin _ _)

/-- Derivative of `t ↦ ‖f t‖ ^ 2` for a complex-valued function `f : ℝ → ℂ`. -/
theorem hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (hd : HasDerivAt f v s) :
    HasDerivAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * (v * starRingEnd ℂ (f s)).re) s := by
  have hre : HasDerivAt (fun τ ↦ (f τ).re) v.re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  have him : HasDerivAt (fun τ ↦ (f τ).im) v.im s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd
  have heq : (fun τ ↦ ‖f τ‖ ^ 2) = fun τ ↦ (f τ).re ^ 2 + (f τ).im ^ 2 :=
    funext fun τ ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by simp [Complex.mul_re]; ring)

/-- Mode-truncated, time-clamped spectral velocity sequence driving the `N`-mode concentration
Galerkin ODE on `[0, T]`. -/
def concVelTrunc (N : ℕ) (T : ℝ) (a : ℝ → Fin 3 → Mode3 → ℂ) (t : ℝ) : Fin 3 → Mode3 → ℂ :=
  anisoEmbed N (anisoTrunc N (a (concClampTime T t)))

@[simp] theorem concVelTrunc_apply_of_mem {N : ℕ} {T : ℝ} {a : ℝ → Fin 3 → Mode3 → ℂ} {t : ℝ}
    (i : Fin 3) {k : Mode3} (hk : k ∈ modeBox N) :
    concVelTrunc N T a t i k = a (concClampTime T t) i k := by
  simp [concVelTrunc, hk]

@[simp] theorem concVelTrunc_apply_of_not_mem {N : ℕ} {T : ℝ} {a : ℝ → Fin 3 → Mode3 → ℂ} {t : ℝ}
    (i : Fin 3) {k : Mode3} (hk : k ∉ modeBox N) :
    concVelTrunc N T a t i k = 0 := by
  simp [concVelTrunc, hk]

/-- Time-augmented clamped linear Galerkin vector field on `ℝ × ConcState N`. Viscosity and
forcing are kept unclamped so the $H^2$ linear Grönwall bound holds unconditionally for all
`R ≥ 0`. -/
def concGalerkinField (K₁ K₂ K₃ L₁ L₂ h ε T R : ℝ) (N : ℕ)
    (a : ℝ → Fin 3 → Mode3 → ℂ) (sHat : Mode3 → ℂ) :
    ℝ × ConcState N → ℝ × ConcState N := fun p ↦
  (1, fun k ↦
    -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) * p.2 k -
      convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
        (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R p.2)) k.1 +
      ((1 / h : ℝ) : ℂ) * concVelTrunc N T a p.1 2 k.1 + sHat k.1)

@[simp] theorem concGalerkinField_fst (K₁ K₂ K₃ L₁ L₂ h ε T R : ℝ) (N : ℕ)
    (a : ℝ → Fin 3 → Mode3 → ℂ) (sHat : Mode3 → ℂ) (p : ℝ × ConcState N) :
    (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p).1 = 1 := rfl

@[simp] theorem concGalerkinField_snd (K₁ K₂ K₃ L₁ L₂ h ε T R : ℝ) (N : ℕ)
    (a : ℝ → Fin 3 → Mode3 → ℂ) (sHat : Mode3 → ℂ) (p : ℝ × ConcState N) (k : ModeBoxSub N) :
    (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p).2 k =
      -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) * p.2 k -
        convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
          (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R p.2)) k.1 +
        ((1 / h : ℝ) : ℂ) * concVelTrunc N T a p.1 2 k.1 + sHat k.1 := rfl

private lemma convect3DCoeff_finSupp_eq_sum (L₁ L₂ h : ℝ) (N : ℕ)
    {u : Fin 3 → Mode3 → ℂ} (hu : ∀ i k, k ∉ modeBox N → u i k = 0)
    (g : Mode3 → ℂ) (k : Mode3) :
    convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) g k =
      ∑ m ∈ modeBox N,
        (u 0 m * fourierDerivCoeff L₁ L₂ h 0 g (k - m) +
         u 1 m * fourierDerivCoeff L₁ L₂ h 1 g (k - m) +
         u 2 m * fourierDerivCoeff L₁ L₂ h 2 g (k - m)) := by
  have hsupp : ∀ (f b : Mode3 → ℂ), (∀ m, m ∉ modeBox N → f m = 0) →
      fourierConv f b k = ∑ m ∈ modeBox N, f m * b (k - m) := fun f b hf ↦ by
    rw [fourierConv_def, tsum_eq_sum_modeBox fun m hm ↦ by simp [hf m hm]]
  rw [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one,
    hsupp _ _ (hu 0), hsupp _ _ (hu 1), hsupp _ _ (hu 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma norm_convect3DCoeff_finSupp_le (L₁ L₂ h : ℝ) (N : ℕ)
    {u : Fin 3 → Mode3 → ℂ} {g : Mode3 → ℂ} {U G Mf : ℝ}
    (hU : 0 ≤ U) (hG : 0 ≤ G) (hMf : 0 ≤ Mf)
    (hu_supp : ∀ i m, m ∉ modeBox N → u i m = 0)
    (hg_supp : ∀ m, m ∉ modeBox N → g m = 0)
    (hu_le : ∀ i m, ‖u i m‖ ≤ U) (hg_le : ∀ m, ‖g m‖ ≤ G)
    (hf_le : ∀ j : Fin 3, ∀ m ∈ modeBox N, |modeFreq L₁ L₂ h m j| ≤ Mf) (k : Mode3) :
    ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) g k‖ ≤
      3 * ((modeBox N).card : ℝ) * Mf * U * G := by
  rw [convect3DCoeff_finSupp_eq_sum L₁ L₂ h N hu_supp g k]
  have hderiv_le : ∀ (j : Fin 3) (m : Mode3),
      ‖fourierDerivCoeff L₁ L₂ h j g m‖ ≤ Mf * G := fun j m ↦ by
    by_cases hm : m ∈ modeBox N
    · rw [norm_fourierDerivCoeff]
      exact mul_le_mul (hf_le j m hm) (hg_le m) (norm_nonneg _) hMf
    · simp only [fourierDerivCoeff_def, hg_supp m hm, mul_zero, norm_zero]
      exact mul_nonneg hMf hG
  have hterm : ∀ m ∈ modeBox N,
      ‖u 0 m * fourierDerivCoeff L₁ L₂ h 0 g (k - m) +
        u 1 m * fourierDerivCoeff L₁ L₂ h 1 g (k - m) +
        u 2 m * fourierDerivCoeff L₁ L₂ h 2 g (k - m)‖ ≤ 3 * (Mf * U * G) := fun m _ ↦ by
    have hcomp : ∀ j : Fin 3, ‖u j m * fourierDerivCoeff L₁ L₂ h j g (k - m)‖ ≤ Mf * U * G :=
      fun j ↦ by
        rw [norm_mul]
        have h1 := mul_le_mul (hu_le j m) (hderiv_le j (k - m)) (norm_nonneg _) hU
        linarith only [h1]
    have htri1 := norm_add_le
      (u 0 m * fourierDerivCoeff L₁ L₂ h 0 g (k - m) +
        u 1 m * fourierDerivCoeff L₁ L₂ h 1 g (k - m))
      (u 2 m * fourierDerivCoeff L₁ L₂ h 2 g (k - m))
    have htri2 := norm_add_le
      (u 0 m * fourierDerivCoeff L₁ L₂ h 0 g (k - m))
      (u 1 m * fourierDerivCoeff L₁ L₂ h 1 g (k - m))
    linarith only [htri1, htri2, hcomp 0, hcomp 1, hcomp 2]
  calc ‖∑ m ∈ modeBox N,
          (u 0 m * fourierDerivCoeff L₁ L₂ h 0 g (k - m) +
           u 1 m * fourierDerivCoeff L₁ L₂ h 1 g (k - m) +
           u 2 m * fourierDerivCoeff L₁ L₂ h 2 g (k - m))‖
      ≤ ∑ m ∈ modeBox N,
          ‖u 0 m * fourierDerivCoeff L₁ L₂ h 0 g (k - m) +
           u 1 m * fourierDerivCoeff L₁ L₂ h 1 g (k - m) +
           u 2 m * fourierDerivCoeff L₁ L₂ h 2 g (k - m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ modeBox N, (3 * (Mf * U * G)) := Finset.sum_le_sum hterm
    _ = 3 * ((modeBox N).card : ℝ) * Mf * U * G := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform modewise Lipschitz continuity and boundedness of any `IsSpectralAnisoLocalSol` on
`[0, T]`. -/
theorem anisoLocalSol_mode_lipschitz {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a) :
    ∃ (U Ca : ℝ), 0 ≤ U ∧ 0 ≤ Ca ∧
      (∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U) ∧
      (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
        ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) := by
  obtain ⟨B_raw, hB_raw⟩ := ha.h2_bdd
  let Ba : ℝ := (ε ^ 2)⁻¹ * max B_raw 0
  have hBa_nn : 0 ≤ Ba := by positivity
  have ha2_le : ∀ t ∈ Icc 0 T, ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t j k‖ ^ 2) ≤ Ba := fun t ht j ↦ by
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a t m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ j)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a t j k‖ ^ 2 ≤ max B_raw 0 :=
      (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw t ht).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  have ha_norm_le : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t i k‖ ≤ Real.sqrt Ba := fun t ht i k ↦ by
    have h1 : ‖a t i k‖ ^ 2 ≤ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by
        rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
    have h2 := h1.trans ((ha.h2 t ht i).le_tsum k fun _ _ ↦
      mul_nonneg (modeWeight_pos 2 _).le (sq_nonneg _))
    exact (Real.le_sqrt (norm_nonneg _) hBa_nn).mpr (h2.trans (ha2_le t ht i))
  -- Uniform `L²` bound on `anisoModalRHS (a s)` from `H²` bound `Ba`
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  let C_sq : ℝ := (ε ^ 2)⁻¹ * (9 * (νmax ^ 2 * Ba + 2 * γ ^ 2 * Ba + 9 * S * Ba ^ 2))
  have hC_sq_nn : 0 ≤ C_sq := by positivity
  have hrhs_le : ∀ s ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ≤ Real.sqrt C_sq := fun s hs i k ↦ by
    have hraw_k : ∀ j : Fin 3,
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 ≤
          3 * (νmax ^ 2 * Ba + 2 * γ ^ 2 * Ba + 9 * S * Ba ^ 2) := fun j ↦ by
      have hvisc : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k‖ ^ 2 ≤ νmax ^ 2 * Ba := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hv1 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤
            (νmax * modeFreqSq L₁ L₂ h k) ^ 2 :=
          pow_le_pow_left₀ (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)
            (anisoViscCoeff_le_max_mul_modeFreqSq L₁ L₂ h k) 2
        rw [mul_pow] at hv1
        have hv2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
        have hpt := mul_le_mul_of_nonneg_right
          (hv1.trans (mul_le_mul_of_nonneg_left hv2 (sq_nonneg νmax))) (sq_nonneg ‖a s j k‖)
        have hts := (ha.h2 s hs j).le_tsum k fun _ _ ↦
          mul_nonneg (modeWeight_pos 2 _).le (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_left (hts.trans (ha2_le s hs j)) (sq_nonneg νmax)
        linarith only [hpt, hm]
      have hcor : ‖coriolis3DCoeff γ (a s) j k‖ ^ 2 ≤ 2 * γ ^ 2 * Ba := by
        have hle_m : ∀ m : Fin 3, ‖a s m k‖ ^ 2 ≤ Ba := fun m ↦ by
          have h := ha_norm_le s hs m k
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
          rwa [Real.sq_sqrt hBa_nn] at hsq
        fin_cases j
        · change ‖coriolis3DCoeff γ (a s) 0 k‖ ^ 2 ≤ _
          rw [coriolis3DCoeff_zero, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]
          nlinarith only [hle_m 1, sq_nonneg γ, hBa_nn]
        · change ‖coriolis3DCoeff γ (a s) 1 k‖ ^ 2 ≤ _
          rw [coriolis3DCoeff_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          nlinarith only [hle_m 0, sq_nonneg γ, hBa_nn]
        · change ‖coriolis3DCoeff γ (a s) 2 k‖ ^ 2 ≤ _
          rw [coriolis3DCoeff_two, norm_zero, zero_pow two_ne_zero]; positivity
      have hconv : ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖ ^ 2 ≤
          9 * S * Ba ^ 2 := by
        have ha2_h : ∀ m : Fin 2,
            Summable fun q ↦ modeWeight L₁ L₂ h 2 q * ‖anisoHoriz (a s) m q‖ ^ 2 := fun m ↦ by
          fin_cases m
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha.h2 s hs 0
          · simpa only [Fin.mk_one, anisoHoriz_one] using ha.h2 s hs 1
        have ha1_j : Summable fun q ↦ modeFreqSq L₁ L₂ h q * ‖a s j q‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (modeFreqSq_nonneg q) (sq_nonneg _))
            (fun q ↦ mul_le_mul_of_nonneg_right (by
              rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) q])
              (sq_nonneg _)) (ha.h2 s hs j)
        have ha1_le : (∑' q, modeFreqSq L₁ L₂ h q * ‖a s j q‖ ^ 2) ≤ Ba :=
          (ha1_j.tsum_le_tsum (fun q ↦ mul_le_mul_of_nonneg_right (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) q])
            (sq_nonneg _)) (ha.h2 s hs j)).trans (ha2_le s hs j)
        obtain ⟨hcs, hcb⟩ := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh ha2_h (ha.h2 s hs 2) ha1_j
        have hle1 := (hcs.le_tsum k fun _ _ ↦ sq_nonneg _).trans hcb
        have hsum3 : (∑' q, modeWeight L₁ L₂ h 2 q * ‖anisoHoriz (a s) 0 q‖ ^ 2) +
            (∑' q, modeWeight L₁ L₂ h 2 q * ‖anisoHoriz (a s) 1 q‖ ^ 2) +
            (∑' q, modeWeight L₁ L₂ h 2 q * ‖a s 2 q‖ ^ 2) ≤ 3 * Ba := by
          simp only [anisoHoriz_zero, anisoHoriz_one]
          linarith only [ha2_le s hs 0, ha2_le s hs 1, ha2_le s hs 2]
        have hmul : 3 * S * ((∑' q, modeWeight L₁ L₂ h 2 q * ‖anisoHoriz (a s) 0 q‖ ^ 2) +
              (∑' q, modeWeight L₁ L₂ h 2 q * ‖anisoHoriz (a s) 1 q‖ ^ 2) +
              (∑' q, modeWeight L₁ L₂ h 2 q * ‖a s 2 q‖ ^ 2)) *
            (∑' q, modeFreqSq L₁ L₂ h q * ‖a s j q‖ ^ 2) ≤ 9 * S * Ba ^ 2 := by
          have h3S : 0 ≤ 3 * S := by positivity
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsum3 h3S) ha1_le
            (tsum_nonneg fun q ↦ mul_nonneg (modeFreqSq_nonneg q) (sq_nonneg _)) (by positivity)
          exact hm.trans_eq (by ring)
        exact hle1.trans hmul
      rw [anisoRawTerm_apply, sub_eq_add_neg, sub_eq_add_neg]
      have htri1 := norm_add_le
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k + -coriolis3DCoeff γ (a s) j k)
        (-convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k)
      have htri2 := norm_add_le
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k) (-coriolis3DCoeff γ (a s) j k)
      simp only [norm_neg] at htri1 htri2
      have htri : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k +
            -coriolis3DCoeff γ (a s) j k +
            -convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖ ≤
          ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k‖ +
            ‖coriolis3DCoeff γ (a s) j k‖ +
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖ := by
        linarith only [htri1, htri2]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h3 : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k +
            -coriolis3DCoeff γ (a s) j k +
            -convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖ ^ 2 ≤
          3 * (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k‖ ^ 2 +
            ‖coriolis3DCoeff γ (a s) j k‖ ^ 2 +
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖ ^ 2) := by
        nlinarith only [hsq,
          sq_nonneg (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k‖ -
            ‖coriolis3DCoeff γ (a s) j k‖),
          sq_nonneg (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k‖ -
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖),
          sq_nonneg (‖coriolis3DCoeff γ (a s) j k‖ -
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s j) k‖)]
      linarith only [h3, hvisc, hcor, hconv]
    have hler := leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k
      (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k)
    have hl1 := mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 i)
      (sq_nonneg ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖)
    have hl2 := Finset.single_le_sum
      (f := fun j ↦ epsCompWeight ε j * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) j k‖ ^ 2)
      (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i)
    have hr2 : (∑ j : Fin 3, epsCompWeight ε j *
          ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
        9 * (νmax ^ 2 * Ba + 2 * γ ^ 2 * Ba + 9 * S * Ba ^ 2) := by
      have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
        fin_cases j
        · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
        · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
        · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith only [hε0, hε1]
      have hsum : (∑ j : Fin 3, epsCompWeight ε j *
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
          ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          have hm := mul_le_mul_of_nonneg_right (heps_ub j)
            (sq_nonneg ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖)
          linarith only [hm]
      conv_rhs at hsum => rw [Fin.sum_univ_three]
      linarith only [hsum, hraw_k 0, hraw_k 1, hraw_k 2]
    have hmul := mul_le_mul_of_nonneg_left (hl1.trans (hl2.trans (hler.trans hr2)))
      (inv_nonneg.mpr (sq_nonneg ε))
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at hmul
    exact (Real.le_sqrt (norm_nonneg _) hC_sq_nn).mpr hmul
  refine ⟨Real.sqrt Ba, Real.sqrt C_sq, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ha_norm_le, ?_⟩
  have hlip_le : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      ∀ (i : Fin 3) (k : Mode3), ‖a t₂ i k - a t₁ i k‖ ≤ Real.sqrt C_sq * (t₂ - t₁) := by
    intro t₁ t₂ ht₁ ht₂ hle i k
    have hdiff : a t₂ i k - a t₁ i k =
        ∫ s in Ioc t₁ t₂, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k := by
      have h1 := ha.eq_int t₁ ht₁ i k
      have h2 := ha.eq_int t₂ ht₂ i k
      rw [h2, h1, add_sub_add_left_eq_sub, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₂.1,
        ← intervalIntegral.integral_of_le ht₁.1]
      have hint1 : IntervalIntegrable
          (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) volume 0 t₁ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1).mpr
          (IntegrableOn.mono_set (ha.rhs_int i k) (Icc_subset_Icc_right ht₁.2))
      have hint2 : IntervalIntegrable
          (fun s ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
          (IntegrableOn.mono_set (ha.rhs_int i k) (Icc_subset_Icc ht₁.1 ht₂.2))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left,
        intervalIntegral.integral_of_le hle]
    rw [hdiff]
    calc ‖∫ s in Ioc t₁ t₂, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖
        ≤ ∫ s in Ioc t₁ t₂, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc t₁ t₂, Real.sqrt C_sq :=
          setIntegral_mono_on
            ((IntegrableOn.mono_set (ha.rhs_int i k)
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁.1 ht₂.2))).norm)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun s hs ↦ hrhs_le s ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩ i k
      _ = Real.sqrt C_sq * (t₂ - t₁) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul, mul_comm]
  intro t₁ ht₁ t₂ ht₂ i k
  rcases le_total t₁ t₂ with hle | hle
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact hlip_le ht₁ ht₂ hle i k
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hlip_le ht₂ ht₁ hle i k

/-- Global Lipschitz constant for the time-augmented clamped linear Galerkin field
`concGalerkinField` on `ℝ × ConcState N`. -/
theorem exists_lipschitz_concGalerkinField {K₁ K₂ K₃ L₁ L₂ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) :
    ∃ K : ℝ≥0, LipschitzWith K (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat) := by
  obtain ⟨Mv, hMv_nn, hv_le⟩ : ∃ Mv : ℝ, 0 ≤ Mv ∧
      ∀ m ∈ modeBox N, anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h m ≤ Mv :=
    ⟨∑ m ∈ modeBox N, anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h m,
      Finset.sum_nonneg fun m _ ↦
        anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h m,
      fun m hm ↦ Finset.single_le_sum
        (f := fun q ↦ anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h q)
        (fun q _ ↦ anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h q) hm⟩
  obtain ⟨Mf, hMf_nn, hf_le⟩ : ∃ Mf : ℝ, 0 ≤ Mf ∧
      ∀ j : Fin 3, ∀ m ∈ modeBox N, |modeFreq L₁ L₂ h m j| ≤ Mf :=
    ⟨∑ m ∈ modeBox N, ∑ j : Fin 3, |modeFreq L₁ L₂ h m j|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun j m hm ↦ (Finset.single_le_sum (f := fun r : Fin 3 ↦ |modeFreq L₁ L₂ h m r|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun q ↦ ∑ r : Fin 3, |modeFreq L₁ L₂ h q r|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm)⟩
  obtain ⟨K_real, hK_nn, hK_def⟩ : ∃ K_real : ℝ, 0 ≤ K_real ∧
      K_real = Mv + 3 * ((modeBox N).card : ℝ) * Mf * (Ca * R + 2 * U) + h⁻¹ * Ca :=
    ⟨Mv + 3 * ((modeBox N).card : ℝ) * Mf * (Ca * R + 2 * U) + h⁻¹ * Ca, by positivity, rfl⟩
  refine ⟨NNReal.mk K_real hK_nn, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  have hp_fst : |p₁.1 - p₂.1| ≤ ‖p₁ - p₂‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p₁ - p₂)
  have hp_snd : ‖p₁.2 - p₂.2‖ ≤ ‖p₁ - p₂‖ := by
    simpa only [Prod.snd_sub] using norm_snd_le (p₁ - p₂)
  have h1_sub : (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₁ -
      concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₂).1 = 0 := by
    rw [Prod.fst_sub, concGalerkinField_fst, concGalerkinField_fst, sub_self]
  have hprod_le : ‖concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₁ -
        concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₂‖ ≤
      ‖(concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₁).2 -
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₂).2‖ := by
    rw [Prod.norm_def, h1_sub, norm_zero, max_eq_right (norm_nonneg _), Prod.snd_sub]
  refine hprod_le.trans ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))]
  intro k
  let u₁ := concVelTrunc N T a p₁.1
  let u₂ := concVelTrunc N T a p₂.1
  let g₁ := embedBox N (ballRetract R p₁.2)
  let g₂ := embedBox N (ballRetract R p₂.2)
  have hu_diff_supp : ∀ i m, m ∉ modeBox N → (u₁ i m - u₂ i m) = 0 := fun i m hm ↦ by
    simp [u₁, u₂, hm]
  have hu₂_supp : ∀ i m, m ∉ modeBox N → u₂ i m = 0 := fun i m hm ↦ by simp [u₂, hm]
  have hg₁_supp : ∀ m, m ∉ modeBox N → g₁ m = 0 := fun m hm ↦ by simp [g₁, hm]
  have hg_diff_supp : ∀ m, m ∉ modeBox N → (g₁ m - g₂ m) = 0 := fun m hm ↦ by simp [g₁, g₂, hm]
  have hu_diff_le : ∀ i m, ‖u₁ i m - u₂ i m‖ ≤ Ca * |p₁.1 - p₂.1| := fun i m ↦ by
    by_cases hm : m ∈ modeBox N
    · simp only [u₁, u₂, concVelTrunc_apply_of_mem i hm]
      exact (ha_lip _ (concClampTime_mem_Icc hT p₁.1) _ (concClampTime_mem_Icc hT p₂.1) i m).trans
        (mul_le_mul_of_nonneg_left (abs_concClampTime_sub_le T p₁.1 p₂.1) hCa)
    · simp only [u₁, u₂, concVelTrunc_apply_of_not_mem i hm, sub_self, norm_zero]
      exact mul_nonneg hCa (abs_nonneg _)
  have hu₂_le : ∀ i m, ‖u₂ i m‖ ≤ U := fun i m ↦ by
    by_cases hm : m ∈ modeBox N
    · simp only [u₂, concVelTrunc_apply_of_mem i hm]
      exact ha_bdd _ (concClampTime_mem_Icc hT p₂.1) i m
    · simp only [u₂, concVelTrunc_apply_of_not_mem i hm, norm_zero]; exact hU
  have hg₁_le : ∀ m, ‖g₁ m‖ ≤ R := fun m ↦ by
    by_cases hm : m ∈ modeBox N
    · simp only [g₁, embedBox_apply_of_mem _ hm]
      exact (norm_le_pi_norm (ballRetract R p₁.2) ⟨m, hm⟩).trans (norm_ballRetract_le hR p₁.2)
    · simp only [g₁, embedBox_apply_of_not_mem _ hm, norm_zero]; exact hR
  have hg_diff_le : ∀ m, ‖g₁ m - g₂ m‖ ≤ 2 * ‖p₁.2 - p₂.2‖ := fun m ↦ by
    by_cases hm : m ∈ modeBox N
    · simp only [g₁, g₂, embedBox_apply_of_mem _ hm]
      have hlip := (lipschitzWith_ballRetract (E := ConcState N) hR).dist_le_mul p₁.2 p₂.2
      rw [dist_eq_norm, dist_eq_norm] at hlip
      have hnorm : ‖ballRetract R p₁.2 ⟨m, hm⟩ - ballRetract R p₂.2 ⟨m, hm⟩‖ ≤
          ‖ballRetract R p₁.2 - ballRetract R p₂.2‖ :=
        norm_le_pi_norm (ballRetract R p₁.2 - ballRetract R p₂.2) ⟨m, hm⟩
      exact hnorm.trans (by simpa only [NNReal.coe_ofNat] using hlip)
    · simp only [g₁, g₂, embedBox_apply_of_not_mem _ hm, sub_self, norm_zero]; positivity
  -- Split `conv(u₁, g₁) - conv(u₂, g₂) = conv(u₁ - u₂, g₁) + conv(u₂, g₁ - g₂)`
  have hconv_split : convect3DCoeff L₁ L₂ h (anisoHoriz u₁) (u₁ 2) g₁ k.1 -
      convect3DCoeff L₁ L₂ h (anisoHoriz u₂) (u₂ 2) g₂ k.1 =
      convect3DCoeff L₁ L₂ h (anisoHoriz (fun i m ↦ u₁ i m - u₂ i m))
        (fun m ↦ u₁ 2 m - u₂ 2 m) g₁ k.1 +
      convect3DCoeff L₁ L₂ h (anisoHoriz u₂) (u₂ 2) (fun m ↦ g₁ m - g₂ m) k.1 := by
    rw [convect3DCoeff_finSupp_eq_sum L₁ L₂ h N (fun i m hm ↦ by simp [u₁, hm]) g₁ k.1,
      convect3DCoeff_finSupp_eq_sum L₁ L₂ h N hu₂_supp g₂ k.1,
      convect3DCoeff_finSupp_eq_sum L₁ L₂ h N hu_diff_supp g₁ k.1,
      convect3DCoeff_finSupp_eq_sum L₁ L₂ h N hu₂_supp (fun m ↦ g₁ m - g₂ m) k.1,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hd : ∀ j : Fin 3, fourierDerivCoeff L₁ L₂ h j (fun q ↦ g₁ q - g₂ q) (k.1 - m) =
        fourierDerivCoeff L₁ L₂ h j g₁ (k.1 - m) - fourierDerivCoeff L₁ L₂ h j g₂ (k.1 - m) :=
      fun j ↦ by simp only [fourierDerivCoeff_def]; ring
    rw [hd 0, hd 1, hd 2]; ring
  have hconv_le : ‖convect3DCoeff L₁ L₂ h (anisoHoriz u₁) (u₁ 2) g₁ k.1 -
        convect3DCoeff L₁ L₂ h (anisoHoriz u₂) (u₂ 2) g₂ k.1‖ ≤
      3 * ((modeBox N).card : ℝ) * Mf * (Ca * R + 2 * U) * ‖p₁ - p₂‖ := by
    rw [hconv_split]
    have h1 := norm_convect3DCoeff_finSupp_le L₁ L₂ h N (mul_nonneg hCa (abs_nonneg _)) hR hMf_nn
      hu_diff_supp hg₁_supp hu_diff_le hg₁_le hf_le k.1
    have h2 := norm_convect3DCoeff_finSupp_le L₁ L₂ h N hU (mul_nonneg zero_le_two (norm_nonneg _))
      hMf_nn hu₂_supp hg_diff_supp hu₂_le hg_diff_le hf_le k.1
    have h3CM : 0 ≤ 3 * ((modeBox N).card : ℝ) * Mf := by positivity
    have h3CMU : 0 ≤ 3 * ((modeBox N).card : ℝ) * Mf * U := by positivity
    have h1' : 3 * ((modeBox N).card : ℝ) * Mf * (Ca * |p₁.1 - p₂.1|) * R ≤
        3 * ((modeBox N).card : ℝ) * Mf * (Ca * ‖p₁ - p₂‖) * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_fst hCa) h3CM) hR
    have h2' : 3 * ((modeBox N).card : ℝ) * Mf * U * (2 * ‖p₁.2 - p₂.2‖) ≤
        3 * ((modeBox N).card : ℝ) * Mf * U * (2 * ‖p₁ - p₂‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_snd zero_le_two) h3CMU
    exact (norm_add_le _ _).trans <| (add_le_add (h1.trans h1') (h2.trans h2')).trans_eq (by ring)
  have hvisc_le : ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) * (p₁.2 k - p₂.2 k)‖ ≤
      Mv * ‖p₁ - p₂‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k.1)]
    exact mul_le_mul (hv_le k.1 k.2) ((norm_le_pi_norm (p₁.2 - p₂.2) k).trans hp_snd)
      (norm_nonneg _) hMv_nn
  have hforc_le : ‖((1 / h : ℝ) : ℂ) * (u₁ 2 k.1 - u₂ 2 k.1)‖ ≤ h⁻¹ * Ca * ‖p₁ - p₂‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left
      ((hu_diff_le 2 k.1).trans (mul_le_mul_of_nonneg_left hp_fst hCa))
      (inv_pos.mpr hh).le).trans_eq (by ring)
  have hsub_eq : ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₁).2 -
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat p₂).2) k =
      (-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) * (p₁.2 k - p₂.2 k)) -
      (convect3DCoeff L₁ L₂ h (anisoHoriz u₁) (u₁ 2) g₁ k.1 -
        convect3DCoeff L₁ L₂ h (anisoHoriz u₂) (u₂ 2) g₂ k.1) +
      ((1 / h : ℝ) : ℂ) * (u₁ 2 k.1 - u₂ 2 k.1) := by
    simp only [Pi.sub_apply, concGalerkinField_snd, u₁, u₂, g₁, g₂]; ring
  rw [hsub_eq]
  exact (norm_add_le _ _).trans <|
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hvisc_le hconv_le)) hforc_le).trans_eq
      (by rw [hK_def]; ring)

/-- Global solution of the time-augmented clamped linear Galerkin ODE on `ℝ × ConcState N`. -/
def concGalerkinSolFull (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) :
    ℝ → ℝ × ConcState N :=
  ODE.globalSolution (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat)
    (exists_lipschitz_concGalerkinField hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat ha_bdd
      ha_lip).choose_spec
    (0, truncBox N c₀)

/-- Concentration component `(concGalerkinSolFull ... t).2` of the time-augmented Galerkin ODE. -/
def concGalerkinSol (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) (t : ℝ) : ConcState N :=
  (concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t).2

theorem concGalerkinSolFull_fst (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) (t : ℝ) :
    (concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t).1 =
      t := by
  let g : ℝ → ℝ := fun s ↦
    (concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip s).1 - s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hd := (ContinuousLinearMap.fst ℝ ℝ (ConcState N)).hasFDerivAt.comp_hasDerivAt s
      (ODE.hasDerivAt_globalSolution (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat)
        (exists_lipschitz_concGalerkinField hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa
          N sHat ha_bdd ha_lip).choose_spec (0, truncBox N c₀) s)
    change HasDerivAt (fun τ ↦
        (concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip τ).1)
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat
          (concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd
            ha_lip s)).1 s at hd
    rw [concGalerkinField_fst] at hd
    have hsub := hd.fun_sub (hasDerivAt_id s)
    rwa [sub_self] at hsub
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 0 := by
    dsimp only [g, concGalerkinSolFull]
    rw [ODE.globalSolution_zero]; simp
  dsimp only [g] at hg_const
  linarith only [hg_const, hg0]

@[simp] theorem concGalerkinSol_zero (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) :
    concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip 0 =
      truncBox N c₀ := by
  dsimp only [concGalerkinSol, concGalerkinSolFull]
  rw [ODE.globalSolution_zero]

theorem hasDerivAt_concGalerkinSol (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) (t : ℝ) :
    HasDerivAt (concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip)
      (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat
        (t, concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t)).2
      t := by
  have hd := (ContinuousLinearMap.snd ℝ ℝ (ConcState N)).hasFDerivAt.comp_hasDerivAt t
    (ODE.hasDerivAt_globalSolution (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat)
      (exists_lipschitz_concGalerkinField hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat ha_bdd
        ha_lip).choose_spec (0, truncBox N c₀) t)
  have hfst := concGalerkinSolFull_fst L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀
    ha_bdd ha_lip t
  have hp : concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t =
      (t, concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t) :=
    Prod.ext hfst rfl
  change HasDerivAt (concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip)
    (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat
      (concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t)).2
    t at hd
  rwa [hp] at hd

theorem continuous_concGalerkinSol (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) :
    Continuous
      (concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip
      t).continuousAt

theorem concGalerkinSol_eq_add_integral (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} (sHat c₀ : Mode3 → ℂ)
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|) (k : ModeBoxSub N) {t : ℝ} (ht : 0 ≤ t) :
    concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t k =
      c₀ k.1 + ∫ s in Ioo 0 t,
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat
          (s, concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd
            ha_lip s)).2 k := by
  let sol := concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip
  let f := concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat
  have hlip := (exists_lipschitz_concGalerkinField (L₁ := L₁) (L₂ := L₂) hK₁ hK₂ hK₃ hh hε0 hT hR
    hU hCa N sHat ha_bdd ha_lip).choose_spec
  have hcont_f : Continuous (fun s ↦ (f (s, sol s)).2 k) :=
    (continuous_apply k).comp <| continuous_snd.comp <| hlip.continuous.comp <|
      continuous_id.prodMk (continuous_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat
        c₀ ha_bdd ha_lip)
  let L : ConcState N →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ sol r k) ((f (s, sol s)).2 k) s := fun s _ ↦
    L.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_f.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo] at hftc
  have h0 : sol 0 k = c₀ k.1 := by simp [sol]
  linear_combination -hftc + h0

/-- Hermitian and $z$-odd symmetry preservation along `concGalerkinSol` for all `t : ℝ`. -/
theorem concGalerkinSol_symmetries (L₁ L₂ : ℝ) {K₁ K₂ K₃ h ε T R U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T) (hR : 0 ≤ R) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    (N : ℕ) {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ}
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|)
    (ha_herm : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), a t i (-k) = starRingEnd ℂ (a t i k))
    (ha_even0 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 0 (modeVertReflect k) = a t 0 k)
    (ha_even1 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 1 (modeVertReflect k) = a t 1 k)
    (ha_odd2 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 2 (modeVertReflect k) = -a t 2 k)
    (hs_herm : ∀ k : Mode3, sHat (-k) = starRingEnd ℂ (sHat k))
    (hs_odd : ∀ k : Mode3, sHat (modeVertReflect k) = -sHat k)
    (hc_herm : ∀ k : Mode3, c₀ (-k) = starRingEnd ℂ (c₀ k))
    (hc_odd : ∀ k : Mode3, c₀ (modeVertReflect k) = -c₀ k) (t : ℝ) :
    let u := embedBox N
      (concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip t)
    (∀ k : Mode3, u (-k) = starRingEnd ℂ (u k)) ∧
    (∀ k : Mode3, u (modeVertReflect k) = -u k) := by
  intro u
  let solFull := concGalerkinSolFull L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR hU hCa N sHat c₀ ha_bdd ha_lip
  let f := concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat
  have hlip := (exists_lipschitz_concGalerkinField (L₁ := L₁) (L₂ := L₂) hK₁ hK₂ hK₃ hh hε0 hT hR
    hU hCa N sHat ha_bdd ha_lip).choose_spec
  -- Build Hermitian and z-odd norm-preserving ℝ-linear involutions on `ConcState N`
  let Th : ConcState N →L[ℝ] ConcState N := LinearMap.toContinuousLinearMap
    { toFun := fun x k ↦ starRingEnd ℂ (x ⟨-k.1, neg_mem_modeBox k.2⟩)
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun r x ↦ by ext k; simp [Complex.real_smul] }
  let To : ConcState N →L[ℝ] ConcState N := LinearMap.toContinuousLinearMap
    { toFun := fun x k ↦ -x ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
      map_add' := fun x y ↦ by ext k; simp; ring
      map_smul' := fun r x ↦ by ext k; simp [Complex.real_smul] }
  have hTh_norm : ∀ x : ConcState N, ‖Th x‖ = ‖x‖ := fun x ↦ by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro k
      change ‖starRingEnd ℂ (x ⟨-k.1, neg_mem_modeBox k.2⟩)‖ ≤ ‖x‖
      rw [RCLike.norm_conj]
      exact norm_le_pi_norm x ⟨-k.1, neg_mem_modeBox k.2⟩
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (Th x))]
      intro k
      have hk_eq : x k = starRingEnd ℂ (Th x ⟨-k.1, neg_mem_modeBox k.2⟩) := by
        change x k = starRingEnd ℂ (starRingEnd ℂ (x ⟨-(-k.1), _⟩))
        rw [starRingEnd_self_apply]
        congr 1; exact Subtype.ext (neg_neg k.1).symm
      rw [hk_eq, RCLike.norm_conj]
      exact norm_le_pi_norm (Th x) ⟨-k.1, neg_mem_modeBox k.2⟩
  have hTo_norm : ∀ x : ConcState N, ‖To x‖ = ‖x‖ := fun x ↦ by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro k
      change ‖-x ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩‖ ≤ ‖x‖
      rw [norm_neg]
      exact norm_le_pi_norm x ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (To x))]
      intro k
      have hk_eq : x k = -(To x ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩) := by
        change x k = -(-x ⟨modeVertReflect (modeVertReflect k.1), _⟩)
        rw [neg_neg]
        congr 1; exact Subtype.ext (modeVertReflect_invol k.1).symm
      rw [hk_eq, norm_neg]
      exact norm_le_pi_norm (To x) ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
  have hTh_embed : ∀ (x : ConcState N) (k : Mode3),
      embedBox N (Th x) k = starRingEnd ℂ (embedBox N x (-k)) := fun x k ↦ by
    by_cases hk : k ∈ modeBox N
    · have hnk : -k ∈ modeBox N := neg_mem_modeBox hk
      simp only [embedBox_apply_of_mem _ hk, embedBox_apply_of_mem _ hnk]; rfl
    · have hnk : -k ∉ modeBox N := fun h ↦ hk (by simpa using neg_mem_modeBox h)
      simp only [embedBox_apply_of_not_mem _ hk, embedBox_apply_of_not_mem _ hnk, map_zero]
  have hTo_embed : ∀ (x : ConcState N) (k : Mode3),
      embedBox N (To x) k = -embedBox N x (modeVertReflect k) := fun x k ↦ by
    by_cases hk : k ∈ modeBox N
    · have hrk : modeVertReflect k ∈ modeBox N := vertReflect_mem_modeBox hk
      simp only [embedBox_apply_of_mem _ hk, embedBox_apply_of_mem _ hrk]; rfl
    · have hrk : modeVertReflect k ∉ modeBox N :=
        fun h ↦ hk (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h)
      simp only [embedBox_apply_of_not_mem _ hk, embedBox_apply_of_not_mem _ hrk, neg_zero]
  -- Lift `Th` and `To` to `(t, x) ↦ (t, Th x)` and `(t, x) ↦ (t, To x)`
  let Ph : ℝ × ConcState N →L[ℝ] ℝ × ConcState N :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap Th
  let Po : ℝ × ConcState N →L[ℝ] ℝ × ConcState N :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap To
  have hPh_eq : ∀ s : ℝ, Ph (solFull s) = solFull s := fun s ↦ by
    refine ode_comm_invariant hlip Ph ?_ (fun τ ↦ ODE.hasDerivAt_globalSolution _ _ _ τ) ?_ s
    · refine fun p ↦ Prod.ext rfl ?_
      ext k
      have hu_herm : ∀ (i : Fin 3) (m : Mode3),
          concVelTrunc N T a p.1 i (-m) = starRingEnd ℂ (concVelTrunc N T a p.1 i m) := fun i m ↦ by
        by_cases hm : m ∈ modeBox N
        · have hnm := neg_mem_modeBox hm
          simp only [concVelTrunc_apply_of_mem i hm, concVelTrunc_apply_of_mem i hnm]
          exact ha_herm _ (concClampTime_mem_Icc hT p.1) i m
        · have hnm : -m ∉ modeBox N := fun h ↦ hm (by simpa using neg_mem_modeBox h)
          simp only [concVelTrunc_apply_of_not_mem i hm, concVelTrunc_apply_of_not_mem i hnm,
            map_zero]
      have hclamp : ballRetract R (Th p.2) = Th (ballRetract R p.2) :=
        (ballRetract_comm_norm_preserving Th.toLinearMap hTh_norm R p.2).symm
      have hconv_h : convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
            (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R (Th p.2))) k.1 =
          starRingEnd ℂ (convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
            (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R p.2)) (-k.1)) := by
        rw [hclamp]
        have h1 : ∀ (m : Mode3), embedBox N (Th (ballRetract R p.2)) m =
            starRingEnd ℂ (embedBox N (ballRetract R p.2) (-m)) := fun m ↦ hTh_embed _ m
        have h2 : convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
              (concVelTrunc N T a p.1 2) (embedBox N (Th (ballRetract R p.2))) k.1 =
            ∑ m ∈ modeBox N,
              (concVelTrunc N T a p.1 0 m *
                  fourierDerivCoeff L₁ L₂ h 0 (embedBox N (Th (ballRetract R p.2))) (k.1 - m) +
               concVelTrunc N T a p.1 1 m *
                  fourierDerivCoeff L₁ L₂ h 1 (embedBox N (Th (ballRetract R p.2))) (k.1 - m) +
               concVelTrunc N T a p.1 2 m *
                  fourierDerivCoeff L₁ L₂ h 2 (embedBox N (Th (ballRetract R p.2))) (k.1 - m)) :=
          convect3DCoeff_finSupp_eq_sum L₁ L₂ h N (fun i m hm ↦ concVelTrunc_apply_of_not_mem i hm)
            _ k.1
        have h3 : convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
              (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R p.2)) (-k.1) =
            ∑ m ∈ modeBox N,
              (concVelTrunc N T a p.1 0 m *
                  fourierDerivCoeff L₁ L₂ h 0 (embedBox N (ballRetract R p.2)) (-k.1 - m) +
               concVelTrunc N T a p.1 1 m *
                  fourierDerivCoeff L₁ L₂ h 1 (embedBox N (ballRetract R p.2)) (-k.1 - m) +
               concVelTrunc N T a p.1 2 m *
                  fourierDerivCoeff L₁ L₂ h 2 (embedBox N (ballRetract R p.2)) (-k.1 - m)) :=
          convect3DCoeff_finSupp_eq_sum L₁ L₂ h N (fun i m hm ↦ concVelTrunc_apply_of_not_mem i hm)
            _ (-k.1)
        rw [h2, h3, map_sum]
        refine Finset.sum_equiv (Equiv.neg Mode3) (fun m ↦ by
          simp only [Equiv.neg_apply]
          exact ⟨neg_mem_modeBox, fun h ↦ by simpa using neg_mem_modeBox h⟩) (fun m _ ↦ ?_)
        simp only [Equiv.neg_apply, map_add, map_mul]
        have hder : ∀ j : Fin 3,
            fourierDerivCoeff L₁ L₂ h j (embedBox N (Th (ballRetract R p.2))) (k.1 - m) =
              starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h j (embedBox N (ballRetract R p.2))
                (-k.1 - -m)) := fun j ↦ by
          have heq_idx : -(k.1 - m) = -k.1 - -m := by abel
          have hmf : modeFreq L₁ L₂ h (-k.1 - -m) j = -modeFreq L₁ L₂ h (k.1 - m) j := by
            rw [← heq_idx, modeFreq_neg]
          simp only [fourierDerivCoeff_def, h1 (k.1 - m), heq_idx, map_mul, Complex.conj_I,
            Complex.conj_ofReal, hmf]
          push_cast; ring
        rw [hder 0, hder 1, hder 2, hu_herm 0 m, hu_herm 1 m, hu_herm 2 m,
          starRingEnd_self_apply, starRingEnd_self_apply, starRingEnd_self_apply]
      change starRingEnd ℂ ((f p).2 ⟨-k.1, neg_mem_modeBox k.2⟩) = (f (p.1, Th p.2)).2 k
      simp only [f, concGalerkinField_snd, map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal,
        anisoViscCoeff_neg, hconv_h]
      have htk : Th p.2 k = starRingEnd ℂ (p.2 ⟨-k.1, neg_mem_modeBox k.2⟩) := rfl
      rw [htk, hu_herm 2 k.1, hs_herm k.1, starRingEnd_self_apply, starRingEnd_self_apply]
    · rw [ODE.globalSolution_zero]
      refine Prod.ext rfl ?_
      ext k
      change starRingEnd ℂ (c₀ (-k.1)) = c₀ k.1
      rw [hc_herm k.1, starRingEnd_self_apply]
  have hPo_eq : ∀ s : ℝ, Po (solFull s) = solFull s := fun s ↦ by
    refine ode_comm_invariant hlip Po ?_ (fun τ ↦ ODE.hasDerivAt_globalSolution _ _ _ τ) ?_ s
    · refine fun p ↦ Prod.ext rfl ?_
      ext k
      have hu_e0 : ∀ m, concVelTrunc N T a p.1 0 (modeVertReflect m) =
          concVelTrunc N T a p.1 0 m := fun m ↦ by
        by_cases hm : m ∈ modeBox N
        · have hrm := vertReflect_mem_modeBox hm
          simp only [concVelTrunc_apply_of_mem 0 hm, concVelTrunc_apply_of_mem 0 hrm]
          exact ha_even0 _ (concClampTime_mem_Icc hT p.1) m
        · have hrm : modeVertReflect m ∉ modeBox N :=
            fun h ↦ hm (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h)
          simp only [concVelTrunc_apply_of_not_mem 0 hm, concVelTrunc_apply_of_not_mem 0 hrm]
      have hu_e1 : ∀ m, concVelTrunc N T a p.1 1 (modeVertReflect m) =
          concVelTrunc N T a p.1 1 m := fun m ↦ by
        by_cases hm : m ∈ modeBox N
        · have hrm := vertReflect_mem_modeBox hm
          simp only [concVelTrunc_apply_of_mem 1 hm, concVelTrunc_apply_of_mem 1 hrm]
          exact ha_even1 _ (concClampTime_mem_Icc hT p.1) m
        · have hrm : modeVertReflect m ∉ modeBox N :=
            fun h ↦ hm (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h)
          simp only [concVelTrunc_apply_of_not_mem 1 hm, concVelTrunc_apply_of_not_mem 1 hrm]
      have hu_o2 : ∀ m, concVelTrunc N T a p.1 2 (modeVertReflect m) =
          -concVelTrunc N T a p.1 2 m := fun m ↦ by
        by_cases hm : m ∈ modeBox N
        · have hrm := vertReflect_mem_modeBox hm
          simp only [concVelTrunc_apply_of_mem 2 hm, concVelTrunc_apply_of_mem 2 hrm]
          exact ha_odd2 _ (concClampTime_mem_Icc hT p.1) m
        · have hrm : modeVertReflect m ∉ modeBox N :=
            fun h ↦ hm (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h)
          simp only [concVelTrunc_apply_of_not_mem 2 hm, concVelTrunc_apply_of_not_mem 2 hrm,
            neg_zero]
      have hclamp : ballRetract R (To p.2) = To (ballRetract R p.2) :=
        (ballRetract_comm_norm_preserving To.toLinearMap hTo_norm R p.2).symm
      have hconv_o : convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
            (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R (To p.2))) k.1 =
          -convect3DCoeff L₁ L₂ h (anisoHoriz (concVelTrunc N T a p.1))
            (concVelTrunc N T a p.1 2) (embedBox N (ballRetract R p.2)) (modeVertReflect k.1) := by
        rw [hclamp,
          convect3DCoeff_finSupp_eq_sum L₁ L₂ h N (fun i m hm ↦ concVelTrunc_apply_of_not_mem i hm)
            _ k.1,
          convect3DCoeff_finSupp_eq_sum L₁ L₂ h N (fun i m hm ↦ concVelTrunc_apply_of_not_mem i hm)
            _ (modeVertReflect k.1),
          ← Finset.sum_neg_distrib]
        let eR : Mode3 ≃ Mode3 :=
          { toFun := modeVertReflect, invFun := modeVertReflect,
            left_inv := modeVertReflect_invol, right_inv := modeVertReflect_invol }
        refine Finset.sum_equiv eR (fun m ↦ by
          exact ⟨vertReflect_mem_modeBox,
            fun h ↦ by simpa [eR, modeVertReflect_invol] using vertReflect_mem_modeBox h⟩)
          (fun m _ ↦ ?_)
        simp only [eR, Equiv.coe_fn_mk]
        have hsub_r : modeVertReflect (k.1 - m) = modeVertReflect k.1 - modeVertReflect m := by
          ext i; fin_cases i <;> simp [modeVertReflect_zero, modeVertReflect_one,
            modeVertReflect_two]; ring
        have hd0 : fourierDerivCoeff L₁ L₂ h 0 (embedBox N (To (ballRetract R p.2))) (k.1 - m) =
            -fourierDerivCoeff L₁ L₂ h 0 (embedBox N (ballRetract R p.2))
              (modeVertReflect k.1 - modeVertReflect m) := by
          rw [fourierDerivCoeff_def, fourierDerivCoeff_def, hTo_embed, hsub_r,
            ← modeFreq_vertReflect_zero L₁ L₂ h (k.1 - m), hsub_r]; ring
        have hd1 : fourierDerivCoeff L₁ L₂ h 1 (embedBox N (To (ballRetract R p.2))) (k.1 - m) =
            -fourierDerivCoeff L₁ L₂ h 1 (embedBox N (ballRetract R p.2))
              (modeVertReflect k.1 - modeVertReflect m) := by
          rw [fourierDerivCoeff_def, fourierDerivCoeff_def, hTo_embed, hsub_r,
            ← modeFreq_vertReflect_one L₁ L₂ h (k.1 - m), hsub_r]; ring
        have hd2 : fourierDerivCoeff L₁ L₂ h 2 (embedBox N (To (ballRetract R p.2))) (k.1 - m) =
            fourierDerivCoeff L₁ L₂ h 2 (embedBox N (ballRetract R p.2))
              (modeVertReflect k.1 - modeVertReflect m) := by
          have hf2 : modeFreq L₁ L₂ h (modeVertReflect k.1 - modeVertReflect m) 2 =
              -modeFreq L₁ L₂ h (k.1 - m) 2 := by
            rw [← hsub_r, modeFreq_vertReflect_two]
          rw [fourierDerivCoeff_def, fourierDerivCoeff_def, hTo_embed, hsub_r, hf2]
          push_cast; ring
        rw [hu_e0 m, hu_e1 m, hu_o2 m, hd0, hd1, hd2]; ring
      change -((f p).2 ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩) = (f (p.1, To p.2)).2 k
      simp only [f, concGalerkinField_snd, anisoViscCoeff_vertReflect, hconv_o]
      have htk : To p.2 k = -p.2 ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩ := rfl
      rw [htk, hu_o2 k.1, hs_odd k.1]; ring
    · rw [ODE.globalSolution_zero]
      refine Prod.ext rfl ?_
      ext k
      change -c₀ (modeVertReflect k.1) = c₀ k.1
      rw [hc_odd k.1, neg_neg]
  constructor
  · intro k
    have h1 : Th (solFull t).2 = (solFull t).2 := congrArg Prod.snd (hPh_eq t)
    have h2 := congrArg (fun y ↦ embedBox N y (-k)) h1
    rw [hTh_embed, neg_neg] at h2
    exact h2.symm
  · intro k
    have h1 : To (solFull t).2 = (solFull t).2 := congrArg Prod.snd (hPo_eq t)
    have h2 := congrArg (fun y ↦ embedBox N y (modeVertReflect k)) h1
    rw [hTo_embed, modeVertReflect_invol] at h2
    exact h2.symm

end ConcGalerkinODE

/-! ### 2. Uniform $H^2$ and $L^2(0, T; H^3)$ bounds and automatic unclamping -/

section ConcUniformBounds

/-- Spectral $H^s$ squared energy of a finite-dimensional concentration state `x : ConcState N`. -/
def concStateEnergy (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) : ℝ :=
  ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖x k‖ ^ 2

/-- Spectral $H^s$ dissipation functional $\sum_k |\xi(k)|^2 (1 + |\xi(k)|^2)^s |x_k|^2$. -/
def concStateDissip (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) : ℝ :=
  ∑ k : ModeBoxSub N, modeFreqSq L₁ L₂ h k.1 * modeWeight L₁ L₂ h s k.1 * ‖x k‖ ^ 2

@[simp] theorem concStateEnergy_def (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    concStateEnergy L₁ L₂ h s N x = ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖x k‖ ^ 2 := rfl

@[simp] theorem concStateDissip_def (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    concStateDissip L₁ L₂ h s N x =
      ∑ k : ModeBoxSub N, modeFreqSq L₁ L₂ h k.1 * modeWeight L₁ L₂ h s k.1 * ‖x k‖ ^ 2 := rfl

theorem concStateEnergy_nonneg (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    0 ≤ concStateEnergy L₁ L₂ h s N x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (modeWeight_pos s k.1).le (sq_nonneg _)

theorem concStateDissip_nonneg (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    0 ≤ concStateDissip L₁ L₂ h s N x :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (modeFreqSq_nonneg k.1) (modeWeight_pos s k.1).le) (sq_nonneg _)

theorem concStateEnergy_succ_eq_add_dissip (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    concStateEnergy L₁ L₂ h (s + 1) N x =
      concStateEnergy L₁ L₂ h s N x + concStateDissip L₁ L₂ h s N x := by
  simp only [concStateEnergy_def, concStateDissip_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [modeWeight_def, modeWeight_def, pow_succ]; ring

theorem concStateEnergy_eq_tsum (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    concStateEnergy L₁ L₂ h s N x =
      ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖embedBox N x k‖ ^ 2 := by
  rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk]]
  rw [concStateEnergy_def, ← Finset.sum_coe_sort (modeBox N)]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [embedBox_apply_of_mem x k.2]

theorem concStateEnergy_clampBall_le (L₁ L₂ h : ℝ) {R : ℝ} (hR : 0 ≤ R) (s N : ℕ)
    (x : ConcState N) :
    concStateEnergy L₁ L₂ h s N (ballRetract R x) ≤ concStateEnergy L₁ L₂ h s N x := by
  by_cases hle : ‖x‖ ≤ R
  · rw [ballRetract_eq_self hle]
  · have hcl : ballRetract R x = (R / ‖x‖) • x := by
      change (if ‖x‖ ≤ R then x else (R / ‖x‖) • x) = _
      simp only [hle, ↓reduceIte]
    rw [hcl, concStateEnergy_def, concStateEnergy_def]
    have hlt : R < ‖x‖ := not_le.mp hle
    have hpos : 0 < ‖x‖ := hR.trans_lt hlt
    have hq_nn : 0 ≤ R / ‖x‖ := div_nonneg hR hpos.le
    have hq_le : R / ‖x‖ ≤ 1 := (div_le_one hpos).mpr hlt.le
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hq_nn, mul_pow]
    have hsq : (R / ‖x‖) ^ 2 ≤ 1 := by nlinarith only [hq_nn, hq_le]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖x k‖)])
      (modeWeight_pos s k.1).le

theorem norm_sq_le_concStateEnergy (L₁ L₂ h : ℝ) (s N : ℕ) (x : ConcState N) :
    ‖x‖ ^ 2 ≤ concStateEnergy L₁ L₂ h s N x := by
  have hle : ‖x‖ ≤ Real.sqrt (concStateEnergy L₁ L₂ h s N x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    refine (Real.le_sqrt (norm_nonneg _) (concStateEnergy_nonneg L₁ L₂ h s N x)).mpr ?_
    have hw1 : 1 ≤ modeWeight L₁ L₂ h s k.1 := by
      rw [modeWeight_def]
      exact one_le_pow₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k.1])
    exact (le_mul_of_one_le_left (sq_nonneg _) hw1).trans
      (Finset.single_le_sum (f := fun m : ModeBoxSub N ↦ modeWeight L₁ L₂ h s m.1 * ‖x m‖ ^ 2)
        (fun m _ ↦ mul_nonneg (modeWeight_pos s m.1).le (sq_nonneg _)) (Finset.mem_univ k))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [Real.sq_sqrt (concStateEnergy_nonneg L₁ L₂ h s N x)] at hsq

theorem concStateEnergy_truncBox_le (L₁ L₂ h : ℝ) (s N : ℕ) {c : Mode3 → ℂ}
    (hc : Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖c k‖ ^ 2) :
    concStateEnergy L₁ L₂ h s N (truncBox N c) ≤
      ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖c k‖ ^ 2 := by
  rw [concStateEnergy_def]
  have heq : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖truncBox N c k‖ ^ 2) =
      ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖c k‖ ^ 2 := by
    simpa only [truncBox_apply] using
      Finset.sum_coe_sort (modeBox N) (fun k ↦ modeWeight L₁ L₂ h s k * ‖c k‖ ^ 2)
  rw [heq]
  exact hc.sum_le_tsum (modeBox N) fun k _ ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)

/-- Uniform-in-`N` linear $H^2$ and $L^2(0, T; H^3)$ bounds and automatic unclamping for
`concGalerkinSol` on `[0, T]`. -/
theorem concGalerkinSol_uniform_bounds {K₁ K₂ K₃ L₁ L₂ h ε T Ba S2 C0 U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T)
    (hBa : 0 ≤ Ba) (hS2 : 0 ≤ S2) (hC0 : 0 ≤ C0) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ}
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|)
    (ha_herm : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), a t i (-k) = starRingEnd ℂ (a t i k))
    (ha_even0 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 0 (modeVertReflect k) = a t 0 k)
    (ha_even1 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 1 (modeVertReflect k) = a t 1 k)
    (ha_odd2 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 2 (modeVertReflect k) = -a t 2 k)
    (ha_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)
    (ha_h2_le : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba)
    (hs_herm : ∀ k : Mode3, sHat (-k) = starRingEnd ℂ (sHat k))
    (hs_odd : ∀ k : Mode3, sHat (modeVertReflect k) = -sHat k)
    (hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
    (hs_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2) ≤ S2)
    (hc_herm : ∀ k : Mode3, c₀ (-k) = starRingEnd ℂ (c₀ k))
    (hc_odd : ∀ k : Mode3, c₀ (modeVertReflect k) = -c₀ k)
    (hc_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2)
    (hc_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2) ≤ C0) :
    let Kmin : ℝ := min (ε * K₁) (min K₂ K₃)
    let C_lin : ℝ := Kmin + 9 * h1ProdConst L₁ L₂ h * Ba * Kmin⁻¹ + 1
    let C_f : ℝ := 2 * ((1 / h) ^ 2 * Ba + S2)
    let M_E2 : ℝ := (C0 + T * C_f) * Real.exp (T * C_lin)
    let R : ℝ := Real.sqrt (M_E2 + 1)
    ∀ N : ℕ,
      let sol := concGalerkinSol L₁ L₂ (R := R) hK₁ hK₂ hK₃ hh hε0 hT (Real.sqrt_nonneg _) hU hCa N
        sHat c₀ ha_bdd ha_lip
      (∀ t ∈ Icc 0 T, concStateEnergy L₁ L₂ h 2 N (sol t) ≤ M_E2) ∧
      (∀ t ∈ Icc 0 T, ballRetract R (sol t) = sol t) ∧
      (∫ s in Icc 0 T, concStateEnergy L₁ L₂ h 3 N (sol s)) ≤ (T + Kmin⁻¹) * M_E2 := by
  intro Kmin C_lin C_f M_E2 R N sol
  have hKmin_pos : 0 < Kmin := lt_min (mul_pos hε0 hK₁) (lt_min hK₂ hK₃)
  have hC_prod_nn : 0 ≤ h1ProdConst L₁ L₂ h := h1ProdConst_nonneg hL₁ hL₂ hh
  have hC_lin_nn : 0 ≤ C_lin := by positivity
  have hC_f_nn : 0 ≤ C_f := by positivity
  have hM_E2_nn : 0 ≤ M_E2 := by positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hsol_cont : Continuous sol :=
    continuous_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU hCa N sHat c₀ ha_bdd ha_lip
  let E : ℝ → ℝ := fun t ↦ concStateEnergy L₁ L₂ h 2 N (sol t)
  let D : ℝ → ℝ := fun t ↦ concStateDissip L₁ L₂ h 2 N (sol t)
  have hE_cont : Continuous E := continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (((continuous_apply k).comp hsol_cont).norm.pow 2)
  have hD_cont : Continuous D := continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (((continuous_apply k).comp hsol_cont).norm.pow 2)
  -- Pointwise energy derivative inequality for `s ∈ Icc 0 T`
  have hderiv_le : ∀ s ∈ Icc 0 T,
      HasDerivAt E (2 * ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
          starRingEnd ℂ (sol s k)).re) s ∧
      2 * (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
          starRingEnd ℂ (sol s k)).re) + Kmin * D s ≤ C_lin * E s + C_f := by
    intro s hs
    have hhas : HasDerivAt E (2 * ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
          starRingEnd ℂ (sol s k)).re) s := by
      have hcomp : ∀ k : ModeBoxSub N,
          HasDerivAt (fun τ ↦ modeWeight L₁ L₂ h 2 k.1 * ‖sol τ k‖ ^ 2)
            (2 * (modeWeight L₁ L₂ h 2 k.1 *
              ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
                starRingEnd ℂ (sol s k)).re)) s := fun k ↦ by
        let Lk : ConcState N →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hdk : HasDerivAt (fun τ ↦ sol τ k)
            ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k) s :=
          Lk.hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU hCa N sHat c₀ ha_bdd
              ha_lip s)
        have hsq := hasDerivAt_norm_sq_complex hdk
        simpa only [mul_assoc, mul_left_comm] using hsq.const_mul (modeWeight L₁ L₂ h 2 k.1)
      simpa only [E, concStateEnergy_def, Finset.mul_sum] using
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hcomp k
    refine ⟨hhas, ?_⟩
    let u := concVelTrunc N T a s
    let y := embedBox N (ballRetract R (sol s))
    have hclamp_s : concClampTime T s = s := concClampTime_eq_self hs
    have hu_supp : ∀ i k, k ∉ modeBox N → u i k = 0 := fun i k hk ↦
      concVelTrunc_apply_of_not_mem i hk
    have hy_supp : ∀ k, k ∉ modeBox N → y k = 0 := fun k hk ↦ embedBox_apply_of_not_mem _ hk
    have hu_herm : ∀ i k, u i (-k) = starRingEnd ℂ (u i k) := fun i k ↦ by
      by_cases hk : k ∈ modeBox N
      · have hnk := neg_mem_modeBox hk
        simp only [u, concVelTrunc_apply_of_mem i hk, concVelTrunc_apply_of_mem i hnk, hclamp_s]
        exact ha_herm s hs i k
      · have hnk : -k ∉ modeBox N := fun h ↦ hk (by simpa using neg_mem_modeBox h)
        simp only [u, concVelTrunc_apply_of_not_mem i hk, concVelTrunc_apply_of_not_mem i hnk,
          map_zero]
    have hy_herm : ∀ k, y (-k) = starRingEnd ℂ (y k) := fun k ↦ by
      have hsym := (concGalerkinSol_symmetries L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU hCa N ha_bdd
        ha_lip ha_herm ha_even0 ha_even1 ha_odd2 hs_herm hs_odd hc_herm hc_odd s).1
      by_cases hle : ‖sol s‖ ≤ R
      · have hcl : ballRetract R (sol s) = sol s := ballRetract_eq_self hle
        simpa only [y, hcl] using hsym k
      · have hcl : ballRetract R (sol s) = (R / ‖sol s‖) • sol s := by
          change (if ‖sol s‖ ≤ R then sol s else (R / ‖sol s‖) • sol s) = _
          simp only [hle, ↓reduceIte]
        simp only [y, hcl]
        by_cases hk : k ∈ modeBox N
        · have hnk := neg_mem_modeBox hk
          simp only [embedBox_apply_of_mem _ hk, embedBox_apply_of_mem _ hnk, Pi.smul_apply,
            Complex.real_smul, map_mul, Complex.conj_ofReal]
          have hs_k : sol s ⟨-k, hnk⟩ = starRingEnd ℂ (sol s ⟨k, hk⟩) := by
            simpa only [embedBox_apply_of_mem _ hk, embedBox_apply_of_mem _ hnk] using hsym k
          rw [hs_k]
        · have hnk : -k ∉ modeBox N := fun h ↦ hk (by simpa using neg_mem_modeBox h)
          simp only [embedBox_apply_of_not_mem _ hk, embedBox_apply_of_not_mem _ hnk, map_zero]
    -- Apply `convect3DCoeff_h1_bound_h2_h2` to `(u, y)`
    have hu_h2_le : ∀ i : Fin 3, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2) ≤ Ba := by
      intro i
      rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hu_supp i k hk]]
      have heq : (∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2) =
          ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [u, concVelTrunc_apply_of_mem i hk, hclamp_s]
      rw [heq]
      exact ((ha_h2 s hs i).sum_le_tsum (modeBox N) fun k _ ↦
        mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)).trans (ha_h2_le s hs i)
    have hconv_h1 : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 1 k.1 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ ^ 2) ≤
        9 * h1ProdConst L₁ L₂ h * Ba * E s := by
      have hu_h_supp : ∀ (j : Fin 2) (k : Mode3), k ∉ modeBox N → anisoHoriz u j k = 0 :=
        fun j k hk ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using hu_supp 0 k hk
          · simpa only [Fin.mk_one, anisoHoriz_one] using hu_supp 1 k hk
      have hu_h_herm : ∀ (j : Fin 2) (k : Mode3),
          anisoHoriz u j (-k) = starRingEnd ℂ (anisoHoriz u j k) := fun j k ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using hu_herm 0 k
        · simpa only [Fin.mk_one, anisoHoriz_one] using hu_herm 1 k
      have hcb := convect3DCoeff_h1_bound_h2_h2 hL₁ hL₂ hh hu_h_supp (hu_supp 2) hy_supp
        hu_h_herm (hu_herm 2) hy_herm
      have hconv_supp : ∀ k, k ∉ modeBox (2 * N) →
          convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k = 0 := fun k hk ↦ by
        rw [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one]
        have hd_supp : ∀ j : Fin 3, ∀ m, m ∉ modeBox N → fourierDerivCoeff L₁ L₂ h j y m = 0 :=
          fun j m hm ↦ by simp [fourierDerivCoeff_def, hy_supp m hm]
        rw [fourierConv_eq_zero_of_not_mem_two (hu_supp 0) (hd_supp 0) hk,
          fourierConv_eq_zero_of_not_mem_two (hu_supp 1) (hd_supp 1) hk,
          fourierConv_eq_zero_of_not_mem_two (hu_supp 2) (hd_supp 2) hk, add_zero, add_zero]
      have hcs : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k‖ ^ 2 :=
        summable_modeWeight_of_finSupport 1 hconv_supp
      have hsum_le : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 1 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k‖ ^ 2 := by
        rw [Finset.sum_coe_sort (modeBox N)
          (fun k ↦ modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k‖ ^ 2)]
        exact hcs.sum_le_tsum (modeBox N) fun k _ ↦
          mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
      have hsum_u : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz u 0 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz u 1 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u 2 k‖ ^ 2) ≤ 3 * Ba := by
        simp only [anisoHoriz_zero, anisoHoriz_one]
        linarith only [hu_h2_le 0, hu_h2_le 1, hu_h2_le 2]
      have hy_e2 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖y k‖ ^ 2) ≤ E s := by
        rw [← concStateEnergy_eq_tsum L₁ L₂ h 2 N (ballRetract R (sol s))]
        exact concStateEnergy_clampBall_le L₁ L₂ h hR_nn 2 N (sol s)
      have hmul : 3 * h1ProdConst L₁ L₂ h *
            ((∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz u 0 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz u 1 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u 2 k‖ ^ 2)) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖y k‖ ^ 2) ≤
          9 * h1ProdConst L₁ L₂ h * Ba * E s := by
        have h3C : 0 ≤ 3 * h1ProdConst L₁ L₂ h := by positivity
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsum_u h3C) hy_e2
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) (by positivity)
        exact hm.trans_eq (by ring)
      exact hsum_le.trans (hcb.trans hmul)
    -- Forcing `H²` bound
    have hforc_h2 : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
          ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ ^ 2) ≤ C_f := by
      have hpt : ∀ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
            ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ ^ 2 ≤
          2 * ((1 / h) ^ 2 * (modeWeight L₁ L₂ h 2 k.1 * ‖u 2 k.1‖ ^ 2) +
            modeWeight L₁ L₂ h 2 k.1 * ‖sHat k.1‖ ^ 2) := fun k ↦ by
        have htri := norm_add_le (((1 / h : ℝ) : ℂ) * u 2 k.1) (sHat k.1)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hn1 : ‖((1 / h : ℝ) : ℂ) * u 2 k.1‖ ^ 2 = (1 / h) ^ 2 * ‖u 2 k.1‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h2 : ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ ^ 2 ≤
            2 * ((1 / h) ^ 2 * ‖u 2 k.1‖ ^ 2 + ‖sHat k.1‖ ^ 2) := by
          nlinarith only [hsq, hn1, sq_nonneg (‖((1 / h : ℝ) : ℂ) * u 2 k.1‖ - ‖sHat k.1‖)]
        have hw2 : 0 ≤ modeWeight L₁ L₂ h 2 k.1 := (modeWeight_pos 2 k.1).le
        exact (mul_le_mul_of_nonneg_left h2 hw2).trans_eq (by ring)
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hu2_sum : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 * ‖u 2 k.1‖ ^ 2) ≤ Ba := by
        have heq : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 * ‖u 2 k.1‖ ^ 2) =
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u 2 k‖ ^ 2 := by
          rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hu_supp 2 k hk]]
          exact Finset.sum_coe_sort (modeBox N) (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u 2 k‖ ^ 2)
        rw [heq]; exact hu_h2_le 2
      have hs_sum : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 * ‖sHat k.1‖ ^ 2) ≤ S2 := by
        have heq : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 * ‖sHat k.1‖ ^ 2) =
            ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2 :=
          Finset.sum_coe_sort (modeBox N) (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
        rw [heq]
        exact (hs_h2.sum_le_tsum (modeBox N) fun k _ ↦
          mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)).trans hs_le
      dsimp only [C_f]
      nlinarith only [hsum, hu2_sum, hs_sum, sq_nonneg (1 / h)]
    -- Combine modewise viscosity, convection Young, and forcing Young
    have hmode_le : ∀ k : ModeBoxSub N,
        2 * (modeWeight L₁ L₂ h 2 k.1 *
          ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
            starRingEnd ℂ (sol s k)).re) ≤
        -2 * Kmin * (modeFreqSq L₁ L₂ h k.1 * modeWeight L₁ L₂ h 2 k.1 * ‖sol s k‖ ^ 2) +
        (Kmin⁻¹ * (modeWeight L₁ L₂ h 1 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ ^ 2) +
          Kmin * (modeWeight L₁ L₂ h 3 k.1 * ‖sol s k‖ ^ 2)) +
        (modeWeight L₁ L₂ h 2 k.1 * ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k.1 * ‖sol s k‖ ^ 2) := fun k ↦ by
      have hsplit : ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
            starRingEnd ℂ (sol s k)).re =
          -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 * ‖sol s k‖ ^ 2) -
          (convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 * starRingEnd ℂ (sol s k)).re +
          ((((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1) * starRingEnd ℂ (sol s k)).re := by
        simp only [concGalerkinField_snd]
        have h1 : (-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) * sol s k -
              convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 +
              ((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1) * starRingEnd ℂ (sol s k) =
            -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) * (sol s k * starRingEnd ℂ (sol s k)) -
            convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 * starRingEnd ℂ (sol s k) +
            (((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1) * starRingEnd ℂ (sol s k) := by ring
        rw [h1, Complex.add_re, Complex.sub_re, Complex.mul_conj', neg_mul, Complex.neg_re,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hsplit]
      have hv_ge : Kmin * modeFreqSq L₁ L₂ h k.1 ≤ anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 :=
        min_mul_modeFreqSq_le_anisoViscCoeff L₁ L₂ h k.1
      have hv_term : -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 * ‖sol s k‖ ^ 2) ≤
          -(Kmin * modeFreqSq L₁ L₂ h k.1 * ‖sol s k‖ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right hv_ge (sq_nonneg ‖sol s k‖)
        linarith only [hm]
      have hc_abs : -(convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 *
            starRingEnd ℂ (sol s k)).re ≤
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ * ‖sol s k‖ := by
        calc -(convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 * starRingEnd ℂ (sol s k)).re
            ≤ |(convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 *
                starRingEnd ℂ (sol s k)).re| := neg_le_abs _
          _ ≤ ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1 *
                starRingEnd ℂ (sol s k)‖ := Complex.abs_re_le_norm _
          _ = ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ * ‖sol s k‖ := by
              rw [norm_mul, RCLike.norm_conj]
      have hc_young : 2 * (modeWeight L₁ L₂ h 2 k.1 *
            (‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ * ‖sol s k‖)) ≤
          Kmin⁻¹ * (modeWeight L₁ L₂ h 1 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ ^ 2) +
          Kmin * (modeWeight L₁ L₂ h 3 k.1 * ‖sol s k‖ ^ 2) := by
        let w1 : ℝ := modeWeight L₁ L₂ h 1 k.1
        have hw1_nn : 0 ≤ w1 := (modeWeight_pos 1 k.1).le
        have hw2 : modeWeight L₁ L₂ h 2 k.1 = w1 ^ 2 := by
          dsimp only [w1]; simp only [modeWeight_def]; ring
        have hw3 : modeWeight L₁ L₂ h 3 k.1 = w1 ^ 3 := by
          dsimp only [w1]; simp only [modeWeight_def]; ring
        rw [hw2, hw3]
        have hsq : 0 ≤ Kmin⁻¹ * w1 *
            (‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ - Kmin * w1 * ‖sol s k‖) ^ 2 := by
          positivity
        have hid : Kmin⁻¹ * w1 *
              (‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ - Kmin * w1 * ‖sol s k‖) ^ 2 =
            Kmin⁻¹ * (w1 * ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ ^ 2) +
              Kmin * (w1 ^ 3 * ‖sol s k‖ ^ 2) -
              2 * (w1 ^ 2 * (‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ * ‖sol s k‖)) := by
          field_simp [hKmin_pos.ne']; ring
        linarith only [hsq, hid]
      have hf_abs : ((((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1) * starRingEnd ℂ (sol s k)).re ≤
          ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ * ‖sol s k‖ := by
        calc ((((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1) * starRingEnd ℂ (sol s k)).re
            ≤ ‖(((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1) * starRingEnd ℂ (sol s k)‖ :=
              Complex.re_le_norm _
          _ = ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ * ‖sol s k‖ := by
              rw [norm_mul, RCLike.norm_conj]
      have hf_young : 2 * (‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ * ‖sol s k‖) ≤
          ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ ^ 2 + ‖sol s k‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ - ‖sol s k‖)]
      have hw2_nn : 0 ≤ modeWeight L₁ L₂ h 2 k.1 := (modeWeight_pos 2 k.1).le
      nlinarith only [hv_term, hc_abs, hc_young, hf_abs, hf_young, hw2_nn]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmode_le k
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hE3 : concStateEnergy L₁ L₂ h 3 N (sol s) = E s + D s :=
      concStateEnergy_succ_eq_add_dissip L₁ L₂ h 2 N (sol s)
    change 2 * (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
          starRingEnd ℂ (sol s k)).re) ≤
      -2 * Kmin * D s +
        (Kmin⁻¹ * (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 1 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) y k.1‖ ^ 2) +
          Kmin * concStateEnergy L₁ L₂ h 3 N (sol s)) +
        ((∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
            ‖((1 / h : ℝ) : ℂ) * u 2 k.1 + sHat k.1‖ ^ 2) + E s) at hsum
    have hconv_scaled := mul_le_mul_of_nonneg_left hconv_h1 (inv_pos.mpr hKmin_pos).le
    rw [hE3] at hsum
    dsimp only [C_lin]
    linarith only [hsum, hconv_scaled, hforc_h2]
  -- Integrate differential inequality on `[0, t]` and apply `gronwall_integral_with_dissipation`
  have hineq : ∀ t ∈ Icc 0 T,
      E t + ∫ s in Ioo 0 t, Kmin * D s ≤
        E 0 + (∫ s in Ioo 0 t, C_f) + ∫ s in Ioo 0 t, C_lin * E s := by
    intro t ht
    have hlip := (exists_lipschitz_concGalerkinField (L₁ := L₁) (L₂ := L₂) hK₁ hK₂ hK₃ hh hε0 hT
      hR_nn hU hCa N sHat ha_bdd ha_lip).choose_spec
    have hcont_rhs : Continuous (fun s ↦ 2 * ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
          starRingEnd ℂ (sol s k)).re) :=
      continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_const.mul <|
        Complex.continuous_re.comp <|
          (((continuous_apply k).comp <| continuous_snd.comp <| hlip.continuous.comp <|
            continuous_id.prodMk hsol_cont).mul
            (Complex.continuous_conj.comp ((continuous_apply k).comp hsol_cont))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact (hderiv_le s ⟨hs.1, hs.2.trans ht.2⟩).1)
      (hcont_rhs.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hftc
    have hKD_cont : Continuous (fun s ↦ Kmin * D s) := continuous_const.mul hD_cont
    have hCE_cont : Continuous (fun s ↦ C_lin * E s) := continuous_const.mul hE_cont
    have hint1 : IntegrableOn (fun s ↦ 2 * ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol s)).2 k *
          starRingEnd ℂ (sol s k)).re + Kmin * D s) (Ioo 0 t) volume :=
      (hcont_rhs.add hKD_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun s ↦ C_lin * E s + C_f) (Ioo 0 t) volume :=
      (hCE_cont.add continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun s hs ↦
      (hderiv_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2
    rw [integral_add (hcont_rhs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hKD_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      integral_add (hCE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))] at hmono
    linarith only [hftc, hmono]
  obtain ⟨M_loc, hM_loc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := E) hE_cont.continuousOn
  have hE_bdd : ∀ t ∈ Icc 0 T, E t ≤ M_loc := fun t ht ↦
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM_loc t ht)
  have hgron : ∀ t ∈ Icc 0 T, E t + ∫ s in Ioo 0 t, Kmin * D s ≤ M_E2 := fun t ht ↦ by
    have hg := gronwall_integral_with_dissipation (y := E) (d := fun s ↦ Kmin * D s)
      (a := fun _ ↦ C_lin) (b := fun _ ↦ C_f) (T := T) (M := M_loc)
      hE_bdd (fun s _ ↦ mul_nonneg hKmin_pos.le (concStateDissip_nonneg L₁ L₂ h 2 N (sol s)))
      (fun _ _ ↦ hC_lin_nn) (fun _ _ ↦ hC_f_nn)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((continuous_const.mul hE_cont).continuousOn.integrableOn_Icc) hineq t ht
    have hE0 : E 0 ≤ C0 := by
      dsimp only [E, sol]
      rw [concGalerkinSol_zero]
      exact (concStateEnergy_truncBox_le L₁ L₂ h 2 N hc_h2).trans hc_le
    have hint_f : (∫ _ in Ioo 0 t, C_f) ≤ T * C_f := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht.2 hC_f_nn
    have hint_a : (∫ _ in Ioo 0 t, C_lin) ≤ T * C_lin := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht.2 hC_lin_nn
    exact hg.trans (mul_le_mul (add_le_add hE0 hint_f) (Real.exp_le_exp.mpr hint_a)
      (Real.exp_pos _).le (by positivity))
  have hE_le : ∀ t ∈ Icc 0 T, E t ≤ M_E2 := fun t ht ↦ by
    have hd_nn : 0 ≤ ∫ s in Ioo 0 t, Kmin * D s :=
      setIntegral_nonneg measurableSet_Ioo fun s _ ↦
        mul_nonneg hKmin_pos.le (concStateDissip_nonneg L₁ L₂ h 2 N (sol s))
    linarith only [hgron t ht, hd_nn]
  have hunclamp : ∀ t ∈ Icc 0 T, ballRetract R (sol t) = sol t := fun t ht ↦ by
    refine ballRetract_eq_self ?_
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
    exact (norm_sq_le_concStateEnergy L₁ L₂ h 2 N (sol t)).trans (by linarith only [hE_le t ht])
  refine ⟨hE_le, hunclamp, ?_⟩
  have hE3_eq : (fun s ↦ concStateEnergy L₁ L₂ h 3 N (sol s)) = fun s ↦ E s + D s :=
    funext fun s ↦ concStateEnergy_succ_eq_add_dissip L₁ L₂ h 2 N (sol s)
  rw [hE3_eq, integral_add hE_cont.continuousOn.integrableOn_Icc
    hD_cont.continuousOn.integrableOn_Icc]
  have hE_int : (∫ s in Icc 0 T, E s) ≤ T * M_E2 := by
    calc ∫ s in Icc 0 T, E s
        ≤ ∫ _ in Icc 0 T, M_E2 :=
          setIntegral_mono_on hE_cont.continuousOn.integrableOn_Icc
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hE_le
      _ = T * M_E2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hT, smul_eq_mul]
  have hD_int : (∫ s in Icc 0 T, D s) ≤ Kmin⁻¹ * M_E2 := by
    have h1 := hgron T ⟨hT, le_rfl⟩
    rw [integral_const_mul, ← integral_Icc_eq_integral_Ioo] at h1
    have h2 : Kmin * ∫ s in Icc 0 T, D s ≤ M_E2 := by
      linarith only [h1, concStateEnergy_nonneg L₁ L₂ h 2 N (sol T)]
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hKmin_pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hKmin_pos.ne', one_mul] at h3
  linarith only [hE_int, hD_int]

end ConcUniformBounds

end

end TauCeti.PDE

end
