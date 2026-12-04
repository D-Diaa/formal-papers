module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicGlobal
public import PaperLib.Analysis.PrimitiveEquations.PeriodicUniqueness

/-!
# Physical-Space Synthesis and $O(\varepsilon^2)$ Velocity Difference Bounds

This module synthesizes the global parity-symmetric periodic strong velocity and pressure fields
$(\mathbf{u}_h^\varepsilon, \partial_t \mathbf{u}_h^\varepsilon, u_3^\varepsilon,
\partial_t u_3^\varepsilon, p^\varepsilon)$ of the $\varepsilon$-rescaled 3D anisotropic
Navier–Stokes system (at $\alpha = \beta = 0$) from the global spectral trajectory produced by
`exists_spectralAnisoGlobalSol`, proves the exact equivalence between a.e. vanishing of the three
physical momentum residuals and the spectral equation `b = anisoModalRHS a`, and establishes all
seven conjuncts of the global $O(\varepsilon^2)$ velocity difference estimate against the
hydrostatic primitive velocity solution.

## Main declarations

* `TauCeti.PDE.anisoPressureMode_props`: Hermitian symmetry, vertical evenness, and $H^2$
  summability of `anisoPressureMode` for any $H^3$ parity-symmetric velocity mode sequence.
* `TauCeti.PDE.anisoModalRHS_props`: Hermitian symmetry and $H^1$ summability of `anisoModalRHS`.
* `TauCeti.PDE.anisoMomentumResiduals_ae_zero_of_fourier`: a.e. vanishing of the three physical
  anisotropic momentum residuals from exact Fourier mode matching.
* `TauCeti.PDE.anisoModalRHS_eq_of_residuals_ae_zero`: backward modal extraction
  `b = anisoModalRHS a` from a.e. vanishing of the three physical momentum residuals and 3D
  divergence-free time derivative.
* `TauCeti.PDE.exists_periodicAnisoVel_with_diffBound`: coupled PE + $\varepsilon$-anisotropic
  global physical velocity/pressure existence with uniform-in-$(\varepsilon, T)$ $O(\varepsilon^2)$
  velocity difference bounds.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Spectral symmetry, pressure $H^2$, and RHS $H^1$ synthesis lemmas -/

section AnisoSpectralSynth

/-- Hermitian symmetry of `anisoRawTerm`. -/
theorem anisoRawTerm_herm {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ} {a : Fin 3 → Mode3 → ℂ}
    (hherm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k)) (i : Fin 3) (k : Mode3) :
    anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i (-k) =
      starRingEnd ℂ (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k) := by
  simp only [anisoRawTerm_apply, anisoViscCoeff_neg, map_sub, map_mul, map_neg,
    Complex.conj_ofReal, hherm i k]
  rw [coriolis3DCoeff_herm γ hherm i k,
    convect3DCoeff_herm L₁ L₂ h (uh := anisoHoriz a) (fun j m ↦ hherm j.castSucc m)
      (hherm 2) (hherm i) k]

/-- Vertical reflection parity of `anisoRawTerm`: horizontal components are even and vertical
component is odd. -/
theorem anisoRawTerm_parity {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ} {a : Fin 3 → Mode3 → ℂ}
    (heven0 : ∀ k, a 0 (modeVertReflect k) = a 0 k)
    (heven1 : ∀ k, a 1 (modeVertReflect k) = a 1 k)
    (hodd2 : ∀ k, a 2 (modeVertReflect k) = -a 2 k) :
    (∀ k, anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 (modeVertReflect k) =
      anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k) ∧
    (∀ k, anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 (modeVertReflect k) =
      anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k) ∧
    (∀ k, anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 (modeVertReflect k) =
      -anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k) := by
  have hev : ∀ j : Fin 2, ∀ k, anisoHoriz a j (modeVertReflect k) = anisoHoriz a j k := fun j k ↦ by
    fin_cases j
    · exact heven0 k
    · exact heven1 k
  have hcor := coriolis3DCoeff_parity γ heven0 heven1
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [anisoRawTerm_apply, anisoViscCoeff_vertReflect, heven0 k, hcor 0 k,
      convect3DCoeff_even L₁ L₂ h hev hodd2 heven0 k]
    simp
  · simp only [anisoRawTerm_apply, anisoViscCoeff_vertReflect, heven1 k, hcor 1 k,
      convect3DCoeff_even L₁ L₂ h hev hodd2 heven1 k]
    simp
  · simp only [anisoRawTerm_apply, anisoViscCoeff_vertReflect, hodd2 k, hcor 2 k,
      convect3DCoeff_odd L₁ L₂ h hev hodd2 hodd2 k]
    simp only [↓reduceIte]
    ring

/-- Hermitian symmetry, vertical evenness, and $H^2$ summability of `anisoPressureMode` for any
$H^3$ parity-symmetric velocity mode sequence and $0 < \varepsilon \le 1$. -/
theorem anisoPressureMode_props {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a : Fin 3 → Mode3 → ℂ}
    (hherm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (heven0 : ∀ k, a 0 (modeVertReflect k) = a 0 k)
    (heven1 : ∀ k, a 1 (modeVertReflect k) = a 1 k)
    (hodd2 : ∀ k, a 2 (modeVertReflect k) = -a 2 k)
    (ha3 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2) :
    (∀ k, anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a (-k) =
      starRingEnd ℂ (anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k)) ∧
    (∀ k, anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a (modeVertReflect k) =
      anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k) ∧
    Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k‖ ^ 2 := by
  have hpar := anisoRawTerm_parity (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (L₁ := L₁) (L₂ := L₂) (h := h) heven0 heven1 hodd2
  have hherm_p : ∀ k, anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a (-k) =
      starRingEnd ℂ (anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k) := fun k ↦ by
    rw [anisoPressureMode_apply, anisoPressureMode_apply]
    exact anisoPressureCoeff_herm L₁ L₂ h ε
      (v := fun m j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j m)
      (fun m j ↦ anisoRawTerm_herm hherm j m) k
  have heven_p : ∀ k, anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a (modeVertReflect k) =
      anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k := fun k ↦ by
    rw [anisoPressureMode_apply, anisoPressureMode_apply]
    exact anisoPressureCoeff_even L₁ L₂ h ε
      (v := fun m j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j m) hpar.1 hpar.2.1 hpar.2.2 k
  refine ⟨hherm_p, heven_p, ?_⟩
  let Bw : ℝ := ∑ m : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2
  have hBw_nn : 0 ≤ Bw := Finset.sum_nonneg fun m _ ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have ha2_le : ∀ m : Fin 3, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2) ≤ Bw :=
    fun m ↦ Finset.single_le_sum
      (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2)
      (fun j _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      (Finset.mem_univ m)
  have hraw : ∀ j : Fin 3, Summable fun k ↦
      modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2 := fun j ↦
    (anisoRawTerm_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hBw_nn ha3 ha2_le j).1
  let Cp : ℝ := (poincareFreqSq L₁ L₂ h)⁻¹ + 1
  have hdom : Summable fun k : Mode3 ↦ Cp *
      ((modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2) +
       modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2) :=
    (((hraw 0).add (hraw 1)).add (hraw 2)).mul_left Cp
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) (fun k ↦ ?_) hdom
  have hp0 := norm_anisoPressureCoeff_sq_le hL₁ hL₂ hh hε0 hε1 k
    (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)
  have hp1 := modeFreqSq_mul_norm_anisoPressureCoeff_sq_le (L₁ := L₁) (L₂ := L₂) (h := h)
    hε0 hε1 k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
  have hr_sum : ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
        ε ^ 2 * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2 ≤
      ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hε_sq
      (sq_nonneg ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖)
    linarith only [h2]
  have hw2_eq : modeWeight L₁ L₂ h 2 k =
      modeWeight L₁ L₂ h 1 k * (1 + modeFreqSq L₁ L₂ h k) := by
    simp only [modeWeight_def]; ring
  rw [hw2_eq, anisoPressureMode_apply]
  have hcomb : (1 + modeFreqSq L₁ L₂ h k) *
        ‖anisoPressureCoeff L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)‖ ^ 2 ≤
      Cp * (‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2) := by
    have hCp_pos : 0 < Cp := by
      dsimp only [Cp]
      have hP := poincareFreqSq_pos hL₁ hL₂ hh
      positivity
    have hadd : (1 + modeFreqSq L₁ L₂ h k) *
          ‖anisoPressureCoeff L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)‖ ^ 2 ≤
        Cp * (‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
          ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
          ε ^ 2 * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2) := by
      dsimp only [Cp]; linarith only [hp0, hp1]
    exact hadd.trans (mul_le_mul_of_nonneg_left hr_sum hCp_pos.le)
  have hm := mul_le_mul_of_nonneg_left hcomb
    (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
  linarith only [hm]

/-- Hermitian symmetry and $H^1$ summability of `anisoModalRHS` for any $H^3$ Hermitian velocity
mode sequence and $0 < \varepsilon \le 1$. -/
theorem anisoModalRHS_props {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a : Fin 3 → Mode3 → ℂ}
    (hherm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (ha3 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2) :
    (∀ i k, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i (-k) =
      starRingEnd ℂ (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k)) ∧
    ∀ i : Fin 3, Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 1 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖ ^ 2 := by
  have hherm_r : ∀ i k, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i (-k) =
      starRingEnd ℂ (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k) := fun i k ↦ by
    change leray3DEps L₁ L₂ h ε (-k) (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j (-k)) i =
      starRingEnd ℂ (leray3DEps L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k) i)
    have heq : (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j (-k)) =
        fun j ↦ starRingEnd ℂ (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k) :=
      funext fun j ↦ anisoRawTerm_herm hherm j k
    rw [heq, leray3DEps_conj]
  refine ⟨hherm_r, fun i ↦ ?_⟩
  let Bw : ℝ := ∑ m : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2
  have hBw_nn : 0 ≤ Bw := Finset.sum_nonneg fun m _ ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have ha2_le : ∀ m : Fin 3, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2) ≤ Bw :=
    fun m ↦ Finset.single_le_sum
      (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2)
      (fun j _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      (Finset.mem_univ m)
  have hraw : ∀ j : Fin 3, Summable fun k ↦
      modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2 := fun j ↦
    (anisoRawTerm_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hBw_nn ha3 ha2_le j).1
  have hdom : Summable fun k : Mode3 ↦ (ε ^ 2)⁻¹ *
      ((modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2) +
       modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2) :=
    (((hraw 0).add (hraw 1)).add (hraw 2)).mul_left ((ε ^ 2)⁻¹)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)) (fun k ↦ ?_) hdom
  have hler := leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k
    (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)
  have heps_lb : ε ^ 2 ≤ epsCompWeight ε i := by
    fin_cases i
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
    fin_cases j
    · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
    · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
    · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith only [hε0, hε1]
  have h1 : ε ^ 2 * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖ ^ 2 ≤
      ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2 := by
    have hl1 := mul_le_mul_of_nonneg_right heps_lb
      (sq_nonneg ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖)
    have hl2 := Finset.single_le_sum
      (f := fun j ↦ epsCompWeight ε j * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a j k‖ ^ 2)
      (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i)
    have hr2 : (∑ j : Fin 3, epsCompWeight ε j *
          ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2) ≤
        ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
          ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
          ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2 := by
      have hr2_eq : (∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2) =
          ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 0 k‖ ^ 2 +
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 1 k‖ ^ 2 +
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a 2 k‖ ^ 2 := Fin.sum_univ_three _
      rw [← hr2_eq]
      exact Finset.sum_le_sum fun j _ ↦ by
        have hm := mul_le_mul_of_nonneg_right (heps_ub j)
          (sq_nonneg ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖)
        linarith only [hm]
    exact hl1.trans (hl2.trans (hler.trans hr2))
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2
    (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
  linarith only [h3]

/-- $L^2$-in-time integrability of the spectral $L^2$ norm of `anisoModalRHS` for any local
spectral anisotropic solution on `[0, T]`. -/
theorem anisoLocalSol_rhs_l2_int {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a) (i : Fin 3) :
    IntegrableOn
      (fun s ↦ ∑' k : Mode3, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2)
      (Icc 0 T) volume := by
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  obtain ⟨B_raw, hB_raw⟩ := ha.h2_bdd
  let B : ℝ := max B_raw 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  let Ba : ℝ := (ε ^ 2)⁻¹ * B
  have hBa_nn : 0 ≤ Ba := by positivity
  have heps_lb : ∀ j : Fin 3, ε ^ 2 ≤ epsCompWeight ε j := fun j ↦ by
    fin_cases j
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
    fin_cases j
    · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
    · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
    · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith only [hε0, hε1]
  have ha2_le : ∀ s ∈ Icc 0 T, ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2) ≤ Ba := fun s hs j ↦ by
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ j)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2 ≤ B :=
      (mul_le_mul_of_nonneg_right (heps_lb j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw s hs).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  have hzero_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs _
    exact hs
  let h3a : ℝ → ℝ := fun s ↦ ∑ m : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s m k‖ ^ 2
  let C_raw : ℝ := 3 * (νmax ^ 2 + γ ^ 2 + 36 * S * Ba)
  let g : ℝ → ℝ := fun s ↦ (ε ^ 2)⁻¹ * (3 * (C_raw * h3a s + 108 * S * Ba ^ 2))
  have hg_int : IntegrableOn g (Icc 0 T) volume := by
    have hh3_int : IntegrableOn h3a (Icc 0 T) volume :=
      integrable_finsetSum _ fun m _ ↦ ha.h3_int m
    exact ((hh3_int.const_mul C_raw).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul 3 |>.const_mul ((ε ^ 2)⁻¹)
  have hpt_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (Summable fun k : Mode3 ↦ ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2) ∧
      (∑' k : Mode3, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2) ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hzero_ae] with s hs hne
    have hs_oc : s ∈ Ioc 0 T := ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), hs.2⟩
    have hraw := fun j ↦ anisoRawTerm_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hBa_nn
      (ha.h3_pos s hs_oc) (ha2_le s hs) j
    have hpt : ∀ k, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 ≤
        (ε ^ 2)⁻¹ * ∑ j : Fin 3,
          modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := fun k ↦ by
      have hler := leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k
        (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k)
      have h1 : ε ^ 2 * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 ≤
          ∑ j : Fin 3, modeWeight L₁ L₂ h 1 k *
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := by
        have hl1 := mul_le_mul_of_nonneg_right (heps_lb i)
          (sq_nonneg ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖)
        have hl2 := Finset.single_le_sum
          (f := fun j ↦ epsCompWeight ε j * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) j k‖ ^ 2)
          (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i)
        have hr2 : (∑ j : Fin 3, epsCompWeight ε j *
              ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
            ∑ j : Fin 3, modeWeight L₁ L₂ h 1 k *
              ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              ((heps_ub j).trans (by
                rw [modeWeight_def]
                linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]))
              (sq_nonneg _)
        exact hl1.trans (hl2.trans (hler.trans hr2))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h2
    have hsum_raw : Summable fun k : Mode3 ↦ ∑ j : Fin 3,
        modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
      summable_sum fun j _ ↦ (hraw j).1
    have hdom := hsum_raw.mul_left ((ε ^ 2)⁻¹)
    have hss := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
    refine ⟨hss, ?_⟩
    have hle := hss.tsum_le_tsum hpt hdom
    rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ (hraw j).1] at hle
    have hsum3 : (∑ j : Fin 3, ∑' k : Mode3,
          modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
        3 * (C_raw * h3a s + 108 * S * Ba ^ 2) := by
      rw [Fin.sum_univ_three]
      dsimp only [C_raw, νmax, S, h3a]
      linarith only [(hraw 0).2, (hraw 1).2, (hraw 2).2]
    exact hle.trans (mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr (sq_nonneg ε)))
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ∑' k : Mode3, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2)
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_tsum_of_modeBox
      (fun k ↦ (ha.rhs_int i k).aestronglyMeasurable.norm.pow 2) (hpt_ae.mono fun _ h ↦ h.1)
  refine Integrable.mono' hg_int hmeas ?_
  filter_upwards [hpt_ae] with s hs
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact hs.2

end AnisoSpectralSynth

/-! ### 2. Physical-space momentum residual ↔ modal RHS equivalence -/

section AnisoResidualBridge

/-- Forward bridge: exact Fourier mode matching with `anisoModalRHS` and `anisoPressureMode`
implies a.e. vanishing of all three physical anisotropic momentum residuals (at
$\alpha = \beta = 0$). -/
theorem anisoMomentumResiduals_ae_zero_of_fourier {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε)
    {uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 dtU3 p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : Fin 3 → Mode3 → ℂ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hdtUh : MemPeriodicHorizHk L₁ L₂ h 1 dtUh) (hdtU3 : MemPeriodicDomainHk L₁ L₂ h 1 dtU3)
    (hp : MemPeriodicDomainHk L₁ L₂ h 1 p) (hp_per : IsBoxPeriodic L₁ L₂ h p)
    (huh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i.castSucc k)
    (hu3_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k = a 2 k)
    (hdtUh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ dtUh x i) k =
        anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i.castSucc k)
    (hdtU3_fc : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h dtU3 k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a 2 k)
    (hp_fc : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h p k = anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k) :
    (fun x ↦ dtUh x 0 + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0) x -
        γ * uh x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
    (fun x ↦ dtUh x 1 + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1) x +
        γ * uh x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
    (fun x ↦ ε ^ 2 * (dtU3 x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3 x) +
        weakPartialDeriv (periodicBox L₁ L₂ h) 2 p x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have huh_lp : ∀ j : Fin 2, MemLp (fun x ↦ uh x j) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun j ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((huh.1 j).mono (by decide))
  have hdtUh_lp : ∀ j : Fin 2, MemLp (fun x ↦ dtUh x j) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun j ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((hdtUh.1 j).mono (by decide))
  have hdtU3_lp : MemLp dtU3 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hdtU3.1.mono (by decide))
  have hconv_h_lp : ∀ j : Fin 2,
      MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y j)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per ((huh.1 j).mono (by decide))
  have hconv_3_lp : MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per (hu3.1.mono (by decide))
  have hlap_h_lp : ∀ j : Fin 2,
      MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y j)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    memLp_weakAnisotropicLaplacian (huh.1 j)
  have hlap_3_lp : MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakAnisotropicLaplacian hu3.1
  have hdp_lp : ∀ j : Fin 3, MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j p) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    (memDomainHk_zero_iff_memLp hΩ).mp (hp.1.weakPartialDeriv_mem j)
  have hah_eq : (fun j : Fin 2 ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) = anisoHoriz a :=
    funext fun j ↦ funext fun m ↦ huh_fc j m
  have ha2_eq : perFourierCoeff L₁ L₂ h u3 = a 2 := funext hu3_fc
  have hdp_fc : ∀ (j : Fin 3) (k : Mode3),
      perFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) j p) k =
        Complex.I * (modeFreq L₁ L₂ h k j : ℂ) *
          anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k := fun j k ↦ by
    rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hp.2 hp_per.isBoxPeriodicAE j k, hp_fc k]
  refine ⟨?_, ?_, ?_⟩
  · have hlp : MemLp (fun x ↦ dtUh x 0 +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0) x -
          γ * uh x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p x) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      ((((hdtUh_lp 0).add (hconv_h_lp 0)).sub (hlap_h_lp 0)).sub
        ((huh_lp 1).const_mul γ)).add (hdp_lp 0)
    refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hlp MemLp.zero fun k ↦ ?_
    rw [perFourierCoeff_zero]
    have hsplit : (fun x ↦ dtUh x 0 +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0) x -
          γ * uh x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p x) =
        ((((fun x ↦ dtUh x 0) + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0)) -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0)) -
          (fun x ↦ γ * uh x 1)) + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p := rfl
    rw [hsplit,
      perFourierCoeff_add ((((hdtUh_lp 0).add (hconv_h_lp 0)).sub (hlap_h_lp 0)).sub
        ((huh_lp 1).const_mul γ)) (hdp_lp 0),
      perFourierCoeff_sub (((hdtUh_lp 0).add (hconv_h_lp 0)).sub (hlap_h_lp 0))
        ((huh_lp 1).const_mul γ),
      perFourierCoeff_sub ((hdtUh_lp 0).add (hconv_h_lp 0)) (hlap_h_lp 0),
      perFourierCoeff_add (hdtUh_lp 0) (hconv_h_lp 0),
      hdtUh_fc 0 k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
        ⟨(huh.1 0).mono (by decide), (huh.2 0).mono (by decide)⟩ (isBoxPeriodic_comp huh_per 0),
      hah_eq, ha2_eq, show perFourierCoeff L₁ L₂ h (fun y ↦ uh y 0) = a 0 from funext (huh_fc 0),
      perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh ⟨huh.1 0, huh.2 0⟩
        (isBoxPeriodic_comp huh_per 0), huh_fc 0 k,
      perFourierCoeff_const_mul γ, huh_fc 1 k, hdp_fc 0 k]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, anisoModalRHS_apply, anisoRawTerm_apply,
      coriolis3DCoeff_zero, epsInvCompWeight_zero, Complex.ofReal_one]
    ring
  · have hlp : MemLp (fun x ↦ dtUh x 1 +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1) x +
          γ * uh x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p x) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      ((((hdtUh_lp 1).add (hconv_h_lp 1)).sub (hlap_h_lp 1)).add
        ((huh_lp 0).const_mul γ)).add (hdp_lp 1)
    refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hlp MemLp.zero fun k ↦ ?_
    rw [perFourierCoeff_zero]
    have hsplit : (fun x ↦ dtUh x 1 +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1) x +
          γ * uh x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p x) =
        ((((fun x ↦ dtUh x 1) + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1)) -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1)) +
          (fun x ↦ γ * uh x 0)) + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p := rfl
    rw [hsplit,
      perFourierCoeff_add ((((hdtUh_lp 1).add (hconv_h_lp 1)).sub (hlap_h_lp 1)).add
        ((huh_lp 0).const_mul γ)) (hdp_lp 1),
      perFourierCoeff_add (((hdtUh_lp 1).add (hconv_h_lp 1)).sub (hlap_h_lp 1))
        ((huh_lp 0).const_mul γ),
      perFourierCoeff_sub ((hdtUh_lp 1).add (hconv_h_lp 1)) (hlap_h_lp 1),
      perFourierCoeff_add (hdtUh_lp 1) (hconv_h_lp 1),
      hdtUh_fc 1 k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
        ⟨(huh.1 1).mono (by decide), (huh.2 1).mono (by decide)⟩ (isBoxPeriodic_comp huh_per 1),
      hah_eq, ha2_eq, show perFourierCoeff L₁ L₂ h (fun y ↦ uh y 1) = a 1 from funext (huh_fc 1),
      perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh ⟨huh.1 1, huh.2 1⟩
        (isBoxPeriodic_comp huh_per 1), huh_fc 1 k,
      perFourierCoeff_const_mul γ, huh_fc 0 k, hdp_fc 1 k]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, anisoModalRHS_apply, anisoRawTerm_apply,
      coriolis3DCoeff_one, epsInvCompWeight_one, Complex.ofReal_one]
    ring
  · have hlp : MemLp (fun x ↦ ε ^ 2 * (dtU3 x +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3 x) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 p x) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (((hdtU3_lp.add hconv_3_lp).sub hlap_3_lp).const_mul (ε ^ 2)).add (hdp_lp 2)
    refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hlp MemLp.zero fun k ↦ ?_
    rw [perFourierCoeff_zero]
    have hsplit : (fun x ↦ ε ^ 2 * (dtU3 x +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3 x) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 p x) =
        (fun x ↦ ε ^ 2 * ((dtU3 + weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3) x)) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 p := rfl
    rw [hsplit,
      perFourierCoeff_add (((hdtU3_lp.add hconv_3_lp).sub hlap_3_lp).const_mul (ε ^ 2)) (hdp_lp 2),
      perFourierCoeff_const_mul (ε ^ 2),
      perFourierCoeff_sub (hdtU3_lp.add hconv_3_lp) hlap_3_lp,
      perFourierCoeff_add hdtU3_lp hconv_3_lp,
      hdtU3_fc k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
        (hu3.mono (by decide)) hu3_per, hah_eq, ha2_eq,
      perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh hu3 hu3_per, hu3_fc k, hdp_fc 2 k]
    simp only [anisoModalRHS_apply, anisoRawTerm_apply, coriolis3DCoeff_two,
      epsInvCompWeight_two, Complex.ofReal_inv, Complex.ofReal_pow]
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    field_simp [hεc]
    ring

/-- Backward bridge: if the three physical anisotropic momentum residuals (at $\alpha = \beta = 0$)
vanish a.e. and the time-derivative Fourier modes are 3D divergence-free, then the time-derivative
Fourier modes equal `anisoModalRHS`. -/
theorem anisoModalRHS_eq_of_residuals_ae_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε)
    {uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 dtU3 p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a b : Fin 3 → Mode3 → ℂ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hdtUh : MemPeriodicHorizHk L₁ L₂ h 1 dtUh) (hdtU3 : MemPeriodicDomainHk L₁ L₂ h 1 dtU3)
    (hp : MemPeriodicDomainHk L₁ L₂ h 1 p) (hp_per : IsBoxPeriodic L₁ L₂ h p)
    (huh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i.castSucc k)
    (hu3_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k = a 2 k)
    (hdtUh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ dtUh x i) k = b i.castSucc k)
    (hdtU3_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h dtU3 k = b 2 k)
    (hdiv_b : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * b 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * b 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * b 2 k = 0)
    (hres1 : (fun x ↦ dtUh x 0 + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0) x -
        γ * uh x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0)
    (hres2 : (fun x ↦ dtUh x 1 + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1) x +
        γ * uh x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0)
    (hres3 : (fun x ↦ ε ^ 2 * (dtU3 x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3 x) +
        weakPartialDeriv (periodicBox L₁ L₂ h) 2 p x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) :
    ∀ (i : Fin 3) (k : Mode3), b i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k := by
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have huh_lp : ∀ j : Fin 2, MemLp (fun x ↦ uh x j) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun j ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((huh.1 j).mono (by decide))
  have hdtUh_lp : ∀ j : Fin 2, MemLp (fun x ↦ dtUh x j) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun j ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((hdtUh.1 j).mono (by decide))
  have hdtU3_lp : MemLp dtU3 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hdtU3.1.mono (by decide))
  have hconv_h_lp : ∀ j : Fin 2,
      MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y j)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per ((huh.1 j).mono (by decide))
  have hconv_3_lp : MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per (hu3.1.mono (by decide))
  have hlap_h_lp : ∀ j : Fin 2,
      MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y j)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    memLp_weakAnisotropicLaplacian (huh.1 j)
  have hlap_3_lp : MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakAnisotropicLaplacian hu3.1
  have hdp_lp : ∀ j : Fin 3, MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j p) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    (memDomainHk_zero_iff_memLp hΩ).mp (hp.1.weakPartialDeriv_mem j)
  have hah_eq : (fun j : Fin 2 ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) = anisoHoriz a :=
    funext fun j ↦ funext fun m ↦ huh_fc j m
  have ha2_eq : perFourierCoeff L₁ L₂ h u3 = a 2 := funext hu3_fc
  have hεc : (ε : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hε0.ne')
  intro i k
  let r : Fin 3 → ℂ := fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k
  let ph : ℂ := perFourierCoeff L₁ L₂ h p k
  have heq0 : b 0 k - r 0 + Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ) * ph = 0 := by
    have hfc := perFourierCoeff_congr_ae (L₁ := L₁) (L₂ := L₂) (h := h) hres1 k
    rw [perFourierCoeff_zero] at hfc
    have hsplit : (fun x ↦ dtUh x 0 +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0) x -
          γ * uh x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p x) =
        ((((fun x ↦ dtUh x 0) + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 0)) -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 0)) -
          (fun x ↦ γ * uh x 1)) + weakPartialDeriv (periodicBox L₁ L₂ h) 0 p := rfl
    rw [hsplit,
      perFourierCoeff_add ((((hdtUh_lp 0).add (hconv_h_lp 0)).sub (hlap_h_lp 0)).sub
        ((huh_lp 1).const_mul γ)) (hdp_lp 0),
      perFourierCoeff_sub (((hdtUh_lp 0).add (hconv_h_lp 0)).sub (hlap_h_lp 0))
        ((huh_lp 1).const_mul γ),
      perFourierCoeff_sub ((hdtUh_lp 0).add (hconv_h_lp 0)) (hlap_h_lp 0),
      perFourierCoeff_add (hdtUh_lp 0) (hconv_h_lp 0),
      hdtUh_fc 0 k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
        ⟨(huh.1 0).mono (by decide), (huh.2 0).mono (by decide)⟩ (isBoxPeriodic_comp huh_per 0),
      hah_eq, ha2_eq, show perFourierCoeff L₁ L₂ h (fun y ↦ uh y 0) = a 0 from funext (huh_fc 0),
      perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh ⟨huh.1 0, huh.2 0⟩
        (isBoxPeriodic_comp huh_per 0), huh_fc 0 k,
      perFourierCoeff_const_mul γ, huh_fc 1 k,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hp.2 hp_per.isBoxPeriodicAE 0 k] at hfc
    dsimp only [r, ph, anisoRawTerm_apply, coriolis3DCoeff_zero]
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hfc
    linear_combination hfc
  have heq1 : b 1 k - r 1 + Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ) * ph = 0 := by
    have hfc := perFourierCoeff_congr_ae (L₁ := L₁) (L₂ := L₂) (h := h) hres2 k
    rw [perFourierCoeff_zero] at hfc
    have hsplit : (fun x ↦ dtUh x 1 +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1) x +
          γ * uh x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p x) =
        ((((fun x ↦ dtUh x 1) + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y 1)) -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y 1)) +
          (fun x ↦ γ * uh x 0)) + weakPartialDeriv (periodicBox L₁ L₂ h) 1 p := rfl
    rw [hsplit,
      perFourierCoeff_add ((((hdtUh_lp 1).add (hconv_h_lp 1)).sub (hlap_h_lp 1)).add
        ((huh_lp 0).const_mul γ)) (hdp_lp 1),
      perFourierCoeff_add (((hdtUh_lp 1).add (hconv_h_lp 1)).sub (hlap_h_lp 1))
        ((huh_lp 0).const_mul γ),
      perFourierCoeff_sub ((hdtUh_lp 1).add (hconv_h_lp 1)) (hlap_h_lp 1),
      perFourierCoeff_add (hdtUh_lp 1) (hconv_h_lp 1),
      hdtUh_fc 1 k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
        ⟨(huh.1 1).mono (by decide), (huh.2 1).mono (by decide)⟩ (isBoxPeriodic_comp huh_per 1),
      hah_eq, ha2_eq, show perFourierCoeff L₁ L₂ h (fun y ↦ uh y 1) = a 1 from funext (huh_fc 1),
      perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh ⟨huh.1 1, huh.2 1⟩
        (isBoxPeriodic_comp huh_per 1), huh_fc 1 k,
      perFourierCoeff_const_mul γ, huh_fc 0 k,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hp.2 hp_per.isBoxPeriodicAE 1 k] at hfc
    dsimp only [r, ph, anisoRawTerm_apply, coriolis3DCoeff_one]
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hfc
    linear_combination hfc
  have heq2 : b 2 k - r 2 + ((ε : ℂ) ^ 2)⁻¹ * Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * ph = 0 := by
    have hfc := perFourierCoeff_congr_ae (L₁ := L₁) (L₂ := L₂) (h := h) hres3 k
    rw [perFourierCoeff_zero] at hfc
    have hsplit : (fun x ↦ ε ^ 2 * (dtU3 x +
          weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3 x) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 p x) =
        (fun x ↦ ε ^ 2 * ((dtU3 + weakConvect3D (periodicBox L₁ L₂ h) uh u3 u3 -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) u3) x)) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 p := rfl
    rw [hsplit,
      perFourierCoeff_add (((hdtU3_lp.add hconv_3_lp).sub hlap_3_lp).const_mul (ε ^ 2)) (hdp_lp 2),
      perFourierCoeff_const_mul (ε ^ 2),
      perFourierCoeff_sub (hdtU3_lp.add hconv_3_lp) hlap_3_lp,
      perFourierCoeff_add hdtU3_lp hconv_3_lp,
      hdtU3_fc k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
        (hu3.mono (by decide)) hu3_per, hah_eq, ha2_eq,
      perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh hu3 hu3_per, hu3_fc k,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hp.2 hp_per.isBoxPeriodicAE 2 k] at hfc
    have hmul : ((ε : ℂ) ^ 2)⁻¹ * ((ε : ℂ) ^ 2 * (b 2 k - r 2) +
        Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * ph) = 0 := by
      have h0 : (ε : ℂ) ^ 2 * (b 2 k - r 2) + Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * ph = 0 := by
        dsimp only [r, ph, anisoRawTerm_apply, coriolis3DCoeff_two]
        push_cast at hfc ⊢
        linear_combination hfc
      rw [h0, mul_zero]
    have hε0c : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    field_simp [hε0c] at hmul ⊢
    linear_combination hmul
  by_cases hk0 : k = 0
  · subst hk0
    rw [anisoModalRHS_apply, anisoPressureMode_zero, mul_zero, sub_zero]
    simp only [modeFreq_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at heq0 heq1 heq2
    fin_cases i
    · exact sub_eq_zero.mp heq0
    · exact sub_eq_zero.mp heq1
    · exact sub_eq_zero.mp heq2
  · have hD_pos : 0 < anisoLapDenom L₁ L₂ h ε k := anisoLapDenom_pos hL₁ hL₂ hh hε0 hk0
    have hD_ne : (anisoLapDenom L₁ L₂ h ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hD_eq : (anisoLapDenom L₁ L₂ h ε k : ℂ) =
        (modeFreq L₁ L₂ h k 0 : ℂ) ^ 2 + (modeFreq L₁ L₂ h k 1 : ℂ) ^ 2 +
          ((ε : ℂ) ^ 2)⁻¹ * (modeFreq L₁ L₂ h k 2 : ℂ) ^ 2 := by
      rw [anisoLapDenom_def]
      push_cast
      field_simp [hεc]
    have hcomb : Complex.I * (anisoLapDenom L₁ L₂ h ε k : ℂ) * ph =
        (modeFreq L₁ L₂ h k 0 : ℂ) * r 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * r 1 +
          (modeFreq L₁ L₂ h k 2 : ℂ) * r 2 := by
      rw [hD_eq]
      linear_combination (modeFreq L₁ L₂ h k 0 : ℂ) * heq0 +
        (modeFreq L₁ L₂ h k 1 : ℂ) * heq1 + (modeFreq L₁ L₂ h k 2 : ℂ) * heq2 - hdiv_b k
    have hph : ph = anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k := by
      let p₀ : ℂ := anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k
      have hler_div := leray3DEps_div3D_zero hL₁ hL₂ hh hε0 k r
      have hler_j : ∀ j : Fin 3, leray3DEps L₁ L₂ h ε k r j =
          r j - (epsInvCompWeight ε j : ℂ) * Complex.I * (modeFreq L₁ L₂ h k j : ℂ) * p₀ :=
        fun j ↦ by
          rw [leray3DEps_apply]
          dsimp only [p₀, r]
          rw [anisoPressureMode_apply]
      rw [hler_j 0, hler_j 1, hler_j 2, epsInvCompWeight_zero, epsInvCompWeight_one,
        epsInvCompWeight_two, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow]
        at hler_div
      have hcomb0 : Complex.I * (anisoLapDenom L₁ L₂ h ε k : ℂ) * p₀ =
          (modeFreq L₁ L₂ h k 0 : ℂ) * r 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * r 1 +
            (modeFreq L₁ L₂ h k 2 : ℂ) * r 2 := by
        rw [hD_eq]
        linear_combination -hler_div
      exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hD_ne) (hcomb.trans hcomb0.symm)
    rw [anisoModalRHS_apply, ← hph]
    fin_cases i
    · change b 0 k = r 0 - (epsInvCompWeight ε 0 : ℂ) * Complex.I *
        (modeFreq L₁ L₂ h k 0 : ℂ) * ph
      rw [epsInvCompWeight_zero, Complex.ofReal_one]
      linear_combination heq0
    · change b 1 k = r 1 - (epsInvCompWeight ε 1 : ℂ) * Complex.I *
        (modeFreq L₁ L₂ h k 1 : ℂ) * ph
      rw [epsInvCompWeight_one, Complex.ofReal_one]
      linear_combination heq1
    · change b 2 k = r 2 - (epsInvCompWeight ε 2 : ℂ) * Complex.I *
        (modeFreq L₁ L₂ h k 2 : ℂ) * ph
      rw [epsInvCompWeight_two, Complex.ofReal_inv, Complex.ofReal_pow]
      linear_combination heq2

end AnisoResidualBridge

/-! ### 3. Physical-space velocity/pressure synthesis and global $O(\varepsilon^2)$ diff bounds -/

section AnisoPhysicalSynthesis

private lemma anisoVel_diff_pointwise_bounds {L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uhA uhPE : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A u3PE : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : Fin 3 → Mode3 → ℂ} {u : Fin 2 → Mode3 → ℂ}
    (huhA : MemPeriodicHorizHk L₁ L₂ h 3 uhA) (huhA_per : IsBoxPeriodic L₁ L₂ h uhA)
    (hu3A : MemPeriodicDomainHk L₁ L₂ h 2 u3A) (hu3A_per : IsBoxPeriodic L₁ L₂ h u3A)
    (huhPE : MemPeriodicHorizHk L₁ L₂ h 3 uhPE) (huhPE_per : IsBoxPeriodic L₁ L₂ h uhPE)
    (hu3PE : MemPeriodicDomainHk L₁ L₂ h 2 u3PE) (hu3PE_per : IsBoxPeriodic L₁ L₂ h u3PE)
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (ha_even0 : ∀ k, a 0 (modeVertReflect k) = a 0 k)
    (ha_even1 : ∀ k, a 1 (modeVertReflect k) = a 1 k)
    (ha_odd2 : ∀ k, a 2 (modeVertReflect k) = -a 2 k)
    (ha_div : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (hu_herm : ∀ i k, u i (-k) = starRingEnd ℂ (u i k))
    (hu_even : ∀ i k, u i (modeVertReflect k) = u i k)
    (hu_div : ∀ k, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k = 0)
    (huhA_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uhA x i) k = a i.castSucc k)
    (hu3A_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3A k = a 2 k)
    (huhPE_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uhPE x i) k = u i k)
    (hu3PE_fc : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h u3PE k = baroclinicCoeff L₁ L₂ h u k) :
    scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA - uhPE) (u3A - u3PE) ≤
        boxVolume L₁ L₂ h * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k - peToAniso3 L₁ L₂ h u i k‖ ^ 2 ∧
      (MemPeriodicDomainHk L₁ L₂ h 3 u3A → MemPeriodicDomainHk L₁ L₂ h 3 u3PE →
        scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA - uhPE) (u3A - u3PE) ≤
          boxVolume L₁ L₂ h * ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
              ‖a i k - peToAniso3 L₁ L₂ h u i k‖ ^ 2) ∧
      domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A - u3PE) ≤
        (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA - uhPE) ∧
      domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A - u3PE) ≤
        (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA - uhPE) := by
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hV_nn : 0 ≤ boxVolume L₁ L₂ h := (boxVolume_pos hL₁ hL₂ hh).le
  have huhD : MemPeriodicHorizHk L₁ L₂ h 3 (uhA - uhPE) := huhA.sub huhPE
  have hu3D : MemPeriodicDomainHk L₁ L₂ h 2 (u3A - u3PE) := hu3A.sub hu3PE
  have huhD_per : IsBoxPeriodic L₁ L₂ h (uhA - uhPE) := huhA_per.sub huhPE_per
  have hu3D_per : IsBoxPeriodic L₁ L₂ h (u3A - u3PE) := hu3A_per.sub hu3PE_per
  have hlp_uhA : ∀ i : Fin 2, MemLp (fun x ↦ uhA x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun i ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((huhA.1 i).mono (by decide))
  have hlp_uhPE : ∀ i : Fin 2, MemLp (fun x ↦ uhPE x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun i ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((huhPE.1 i).mono (by decide))
  have hlp_u3A : MemLp u3A 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hu3A.1.mono (by decide))
  have hlp_u3PE : MemLp u3PE 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hu3PE.1.mono (by decide))
  have hfc_uhD : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ (uhA - uhPE) x i) k =
        a i.castSucc k - u i k := fun i k ↦ by
    have hsub : (fun x ↦ (uhA - uhPE) x i) = (fun x ↦ uhA x i) - (fun x ↦ uhPE x i) := rfl
    rw [hsub, perFourierCoeff_sub (hlp_uhA i) (hlp_uhPE i), huhA_fc i k, huhPE_fc i k]
  have hfc_u3D : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h (u3A - u3PE) k = a 2 k - baroclinicCoeff L₁ L₂ h u k := fun k ↦ by
    rw [perFourierCoeff_sub hlp_u3A hlp_u3PE, hu3A_fc k, hu3PE_fc k]
  have hscaled_h2 : scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA - uhPE) (u3A - u3PE) ≤
      boxVolume L₁ L₂ h * ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k - peToAniso3 L₁ L₂ h u i k‖ ^ 2 := by
    have h0 := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh (k := 2)
      ⟨(huhD.1 0).mono (by decide : 2 ≤ 3), (huhD.2 0).mono (by decide : 2 ≤ 3)⟩
      (isBoxPeriodic_comp huhD_per 0).isBoxPeriodicAE
    have h1 := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh (k := 2)
      ⟨(huhD.1 1).mono (by decide : 2 ≤ 3), (huhD.2 1).mono (by decide : 2 ≤ 3)⟩
      (isBoxPeriodic_comp huhD_per 1).isBoxPeriodicAE
    have h2 := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh hu3D hu3D_per.isBoxPeriodicAE
    rw [fourierHkSq_def] at h0 h1 h2
    simp_rw [hfc_uhD 0, Fin.castSucc_zero] at h0
    simp_rw [hfc_uhD 1, Fin.castSucc_one] at h1
    simp_rw [hfc_u3D] at h2
    rw [scaledVelHkNormSq_def, horizHkNormSq_apply, domainHkNormSq_smul ε, Fin.sum_univ_three,
      epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two, one_mul, one_mul]
    have hp0 : ∀ k, peToAniso3 L₁ L₂ h u 0 k = u 0 k := fun _ ↦ rfl
    have hp1 : ∀ k, peToAniso3 L₁ L₂ h u 1 k = u 1 k := fun _ ↦ rfl
    have hp2 : ∀ k, peToAniso3 L₁ L₂ h u 2 k = baroclinicCoeff L₁ L₂ h u k := fun _ ↦ rfl
    simp_rw [hp0, hp1, hp2]
    have h2m := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
    linarith only [h0, h1, h2m]
  have hscaled_g2 : MemPeriodicDomainHk L₁ L₂ h 3 u3A → MemPeriodicDomainHk L₁ L₂ h 3 u3PE →
      scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA - uhPE) (u3A - u3PE) ≤
        boxVolume L₁ L₂ h * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
            ‖a i k - peToAniso3 L₁ L₂ h u i k‖ ^ 2 := by
    intro hu3A3 hu3PE3
    have h0 := (scalarGradHkNormSq_fourier_bounds hL₁ hL₂ hh (s := 2)
      ⟨huhD.1 0, huhD.2 0⟩ (isBoxPeriodic_comp huhD_per 0).isBoxPeriodicAE).1
    have h1 := (scalarGradHkNormSq_fourier_bounds hL₁ hL₂ hh (s := 2)
      ⟨huhD.1 1, huhD.2 1⟩ (isBoxPeriodic_comp huhD_per 1).isBoxPeriodicAE).1
    have hu3D3 : MemPeriodicDomainHk L₁ L₂ h 3 (ε • (u3A - u3PE)) := (hu3A3.sub hu3PE3).smul ε
    have hu3D3_per : IsBoxPeriodicAE L₁ L₂ h (ε • (u3A - u3PE)) :=
      (hu3D_per.smul ε).isBoxPeriodicAE
    have h2 := (scalarGradHkNormSq_fourier_bounds hL₁ hL₂ hh (s := 2) hu3D3 hu3D3_per).1
    have hfc_smul : ∀ k, ‖perFourierCoeff L₁ L₂ h (ε • (u3A - u3PE)) k‖ ^ 2 =
        ε ^ 2 * ‖a 2 k - baroclinicCoeff L₁ L₂ h u k‖ ^ 2 := fun k ↦ by
      rw [show ε • (u3A - u3PE) = fun x ↦ ε * (u3A - u3PE) x from rfl,
        perFourierCoeff_const_mul ε, hfc_u3D k, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    simp_rw [hfc_uhD 0, Fin.castSucc_zero] at h0
    simp_rw [hfc_uhD 1, Fin.castSucc_one] at h1
    simp_rw [hfc_smul] at h2
    have h2_pull : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
          (ε ^ 2 * ‖a 2 k - baroclinicCoeff L₁ L₂ h u k‖ ^ 2)) =
        ε ^ 2 * ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
          ‖a 2 k - baroclinicCoeff L₁ L₂ h u k‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    rw [h2_pull] at h2
    rw [scaledVelGradHkNormSq_def, horizGradHkNormSq_apply, Fin.sum_univ_three,
      epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two, one_mul, one_mul]
    have hp0 : ∀ k, peToAniso3 L₁ L₂ h u 0 k = u 0 k := fun _ ↦ rfl
    have hp1 : ∀ k, peToAniso3 L₁ L₂ h u 1 k = u 1 k := fun _ ↦ rfl
    have hp2 : ∀ k, peToAniso3 L₁ L₂ h u 2 k = baroclinicCoeff L₁ L₂ h u k := fun _ ↦ rfl
    simp_rw [hp0, hp1, hp2]
    linarith only [h0, h1, h2]
  let d : Fin 2 → Mode3 → ℂ := fun i k ↦ a i.castSucc k - u i k
  have hd_herm : ∀ i k, d i (-k) = starRingEnd ℂ (d i k) := fun i k ↦ by
    dsimp only [d]; rw [ha_herm i.castSucc k, hu_herm i k, map_sub]
  have hd_even : ∀ i k, d i (modeVertReflect k) = d i k := fun i k ↦ by
    dsimp only [d]
    fin_cases i
    · change a 0 (modeVertReflect k) - u 0 (modeVertReflect k) = a 0 k - u 0 k
      rw [ha_even0 k, hu_even 0 k]
    · change a 1 (modeVertReflect k) - u 1 (modeVertReflect k) = a 1 k - u 1 k
      rw [ha_even1 k, hu_even 1 k]
  have ha_hdiv := (eq_baroclinicCoeff_of_div3D_odd hh ha_div ha_odd2).1
  have ha_bar := (eq_baroclinicCoeff_of_div3D_odd hh ha_div ha_odd2).2
  have hd_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * d 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * d 1 k = 0 := fun k hk2 ↦ by
    dsimp only [d]
    simp only [Fin.castSucc_zero, Fin.castSucc_one]
    have h1 := ha_hdiv k hk2
    have h2 := hu_div k hk2
    linear_combination h1 - h2
  have hd_h3 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖d i k‖ ^ 2 := by
    intro i
    have hsum := summable_modeWeight_perFourierCoeff hL₁ hL₂ hh ⟨huhD.1 i, huhD.2 i⟩
      (isBoxPeriodic_comp huhD_per i).isBoxPeriodicAE
    simpa only [hfc_uhD i] using hsum
  let uhE : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![fourierEval L₁ L₂ h (d 0) x, fourierEval L₁ L₂ h (d 1) x]
  let u3E : EuclideanSpace ℝ (Fin 3) → ℝ := fourierEval L₁ L₂ h (baroclinicCoeff L₁ L₂ h d)
  obtain ⟨huhE_h3, huhE_per, huhE_fc⟩ :=
    fourierEvalHoriz_props hL₁ hL₂ hh (by decide : 2 ≤ 3) hd_herm hd_h3
  obtain ⟨hu3E_h2, _, hu3E_per, hu3E_odd, hu3E_fc, hu3E_bar⟩ :=
    fourierEval_baroclinic_props hL₁ hL₂ hh (s := 2) le_rfl hd_herm hd_even hd_div hd_h3
  have huh_ae : (uhA - uhPE) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhE := by
    have hcomp : ∀ i : Fin 2, (fun x ↦ (uhA - uhPE) x i) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fun x ↦ uhE x i := fun i ↦ by
      refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
        ((memDomainHk_zero_iff_memLp hΩ).mp ((huhD.1 i).mono (by decide)))
        ((memDomainHk_zero_iff_memLp hΩ).mp ((huhE_h3.1 i).mono (by decide))) fun k ↦ ?_
      rw [hfc_uhD i k, huhE_fc i k]
    filter_upwards [hcomp 0, hcomp 1] with x h0 h1
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hu3_ae : (u3A - u3PE) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3E := by
    refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
      ((memDomainHk_zero_iff_memLp hΩ).mp (hu3D.1.mono (by decide)))
      ((memDomainHk_zero_iff_memLp hΩ).mp (hu3E_h2.1.mono (by decide))) fun k ↦ ?_
    rw [hfc_u3D k, hu3E_fc k, ha_bar k]
    have hd_sub : d = anisoHoriz a - u := rfl
    rw [hd_sub, baroclinicCoeff_sub]
  have hbar1 : domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A - u3PE) ≤
      (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA - uhPE) := by
    rw [domainHkNormSq_congr_ae hu3_ae, horizGradHkNormSq_congr_ae huh_ae]
    exact domainHkNormSq_one_baroclinic_le hL₁ hL₂ hh
      ⟨fun i ↦ (huhE_h3.1 i).mono (by decide), fun i ↦ (huhE_h3.2 i).mono (by decide)⟩
      (fun i ↦ (isBoxPeriodic_comp huhE_per i).isBoxPeriodicAE)
      (hu3E_h2.mono (by decide)) hu3E_per.isBoxPeriodicAE hu3E_odd hu3E_bar
  have hbar2 : domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A - u3PE) ≤
      (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA - uhPE) := by
    rw [domainHkNormSq_congr_ae hu3_ae, horizGradHkNormSq_congr_ae huh_ae]
    exact domainHkNormSq_two_baroclinic_le hL₁ hL₂ hh huhE_h3
      (fun i ↦ (isBoxPeriodic_comp huhE_per i).isBoxPeriodicAE)
      hu3E_h2 hu3E_per.isBoxPeriodicAE hu3E_odd hu3E_bar
  exact ⟨hscaled_h2, hscaled_g2, hbar1, hbar2⟩

/-- Global coupled synthesis of the periodic primitive-equation velocity solution and the
$\varepsilon$-anisotropic 3D Navier–Stokes velocity/pressure strong solution
(for $\alpha = \beta = 0$) with uniform-in-$(\varepsilon, T)$ $O(\varepsilon^2)$ velocity
difference bounds. -/
theorem exists_periodicAnisoVel_with_diffBound {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ε₀ κ : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 ≤ κ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ (uhA dtUhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (u3A dtU3A pA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
          (aA : ℝ → Fin 3 → Mode3 → ℂ),
          (∀ T, 0 ≤ T → IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T
            (peToAniso3 L₁ L₂ h (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i))) aA) ∧
          (∀ t, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
            perFourierCoeff L₁ L₂ h (fun x ↦ uhA t x i) k = aA t i.castSucc k) ∧
          (∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3A t) k = aA t 2 k) ∧
          uhA 0 = uh₀ ∧ u3A 0 = u3₀ ∧
          (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uhA t) ∧ IsEvenInZ (uhA t)) ∧
          (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3A t) ∧ IsOddInZ (u3A t)) ∧
          (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (pA t) ∧ IsEvenInZ (pA t)) ∧
          (∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uhA t)) ∧
          (∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3A t)) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (u3A t)) ∧
          (∀ T, 0 ≤ T → IntegrableOn
            (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t)) (Icc 0 T)) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (pA t)) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 1 (dtUhA t)) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (dtU3A t)) ∧
          HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uhA dtUhA ∧
          HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) u3A dtU3A ∧
          (∀ t, 0 ≤ t → u3A t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
            weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uhA t)) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0),
            (fun x ↦ dtUhA t x 0 +
                weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (fun y ↦ uhA t y 0) x -
                weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uhA t y 0) x -
                γ * uhA t x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 (pA t) x)
              =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
            (fun x ↦ dtUhA t x 1 +
                weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (fun y ↦ uhA t y 1) x -
                weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uhA t y 1) x +
                γ * uhA t x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 (pA t) x)
              =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
            (fun x ↦ ε ^ 2 * (dtU3A t x +
                weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (u3A t) x -
                weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (u3A t) x) +
                weakPartialDeriv (periodicBox L₁ L₂ h) 2 (pA t) x)
              =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) ∧
          (∀ T, 0 ≤ T → IntegrableOn
            (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) (Icc 0 T)) ∧
          (∀ T, 0 ≤ T → IntegrableOn
            (fun t ↦ scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
              (uhA t - uhPE t) (u3A t - u3PE t)) (Icc 0 T)) ∧
          (∀ T, 0 ≤ T →
            scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA T - uhPE T) (u3A T - u3PE T) +
              (∫ t in Icc 0 T, scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
                (uhA t - uhPE t) (u3A t - u3PE t)) ≤ κ * ε ^ 2) ∧
          (∀ t, 0 ≤ t →
            domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A t - u3PE t) ≤
              (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA t - uhPE t)) ∧
          (∀ T, 0 ≤ T → IntegrableOn
            (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t)) (Icc 0 T)) ∧
          (∀ t, 0 ≤ t →
            domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t) ≤
              (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) := by
  have ⟨hL₁, hL₂, hh, huh₀_mem, hu3₀_mem, huh₀_per, huh₀_even, hu3₀_per, hu3₀_odd, hu3₀_bar⟩ :=
    hinit
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, aPE, M₃, C_glob, hM₃_nn, hC_nn, hPE_sol,
    huhPE_fc, hu3PE_fc, _, hPE_spec⟩ :=
    exists_periodicPE_with_spectral (γ := γ) hν₁ hν₂ hν₃ hinit
  let u₀ : Fin 2 → Mode3 → ℂ := fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i)
  obtain ⟨ε₀, κ_spec, M_aniso, hε₀_pos, hε₀_le1, hκ_nn, _, hglob_aniso⟩ :=
    exists_spectralAnisoGlobalSol (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM₃_nn hC_nn hPE_spec
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  let V : ℝ := boxVolume L₁ L₂ h
  have hV_pos : 0 < V := boxVolume_pos hL₁ hL₂ hh
  let κ : ℝ := V * max 1 (2 / νmin) * κ_spec
  have hκ_ge0 : 0 ≤ κ := by
    have hmax_pos : 0 ≤ max 1 (2 / νmin) := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hV_pos.le hmax_pos) hκ_nn
  refine ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀_pos, hε₀_le1, hκ_ge0, hPE_sol,
    fun ε hε0 hε_lt ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_lt.trans_le hε₀_le1).le
  obtain ⟨aA, ha_glob⟩ := hglob_aniso ε hε0 hε_lt
  have hsol_at : ∀ {t : ℝ}, 0 ≤ t →
      IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε t (peToAniso3 L₁ L₂ h u₀) aA :=
    fun {t} ht ↦ (ha_glob t ht).1
  have hfc_u3₀ : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3₀ k = peToAniso3 L₁ L₂ h u₀ 2 k := by
    intro k
    have hbar_pe := hPE_sol.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 le_rfl
    rw [hPE_sol.1] at hbar_pe
    have hae : u3₀ =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3PE 0 := hu3₀_bar.trans hbar_pe.symm
    rw [perFourierCoeff_congr_ae hae k, hu3PE_fc 0 le_rfl k, (hPE_spec 0 le_rfl).1.init]; rfl
  let uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t = 0 then uh₀ else
      fun x ↦ WithLp.toLp 2 ![fourierEval L₁ L₂ h (aA t 0) x, fourierEval L₁ L₂ h (aA t 1) x]
  let u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if t = 0 then u3₀ else fourierEval L₁ L₂ h (aA t 2)
  let pA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if t = 0 then 0 else fourierEval L₁ L₂ h (anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε (aA t))
  have hrhs_ex : ∀ (t : ℝ), 0 < t → ∀ i : Fin 3,
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
        MemPeriodicDomainHk L₁ L₂ h 1 f ∧ IsBoxPeriodicAE L₁ L₂ h f ∧
        ∀ k : Mode3, perFourierCoeff L₁ L₂ h f k =
          anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (aA t) i k := fun t ht i ↦ by
    have hs := hsol_at ht.le
    have hprops := anisoModalRHS_props (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
      (hs.herm t ⟨ht.le, le_rfl⟩) (hs.h3_pos t ⟨ht, le_rfl⟩)
    obtain ⟨f, hf1, hfper, hffc, _⟩ := exists_memPeriodicDomainHk_of_summable_modeWeight
      hL₁ hL₂ hh 1 (hprops.1 i) (hprops.2 i)
    exact ⟨f, hf1, hfper, hffc⟩
  let dtComp : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun t i ↦
    if ht : 0 < t then Classical.choose (hrhs_ex t ht i) else 0
  let dtUhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun t x ↦
    WithLp.toLp 2 ![dtComp t 0 x, dtComp t 1 x]
  let dtU3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ dtComp t 2
  have hpos_ae_Icc : ∀ {T : ℝ}, 0 ≤ T → ∀ᵐ t ∂volume.restrict (Icc 0 T), (0 : ℝ) < t :=
    fun {T} _ ↦ by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton (0 : ℝ))
      exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp ht.1) ht.2.1)
  have hpos_ae_Ici : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), (0 : ℝ) < t :=
    ae_restrict_Ici_of_forall_Icc fun n ↦ hpos_ae_Icc (by positivity)
  have huhA_props : ∀ t, 0 ≤ t →
      IsBoxPeriodic L₁ L₂ h (uhA t) ∧ IsEvenInZ (uhA t) ∧
      MemPeriodicHorizHk L₁ L₂ h 3 (uhA t) ∧
      ∀ (i : Fin 2) (k : Mode3),
        perFourierCoeff L₁ L₂ h (fun x ↦ uhA t x i) k = aA t i.castSucc k := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [uhA, ↓reduceIte, (hsol_at le_rfl).init]
      exact ⟨huh₀_per, huh₀_even, huh₀_mem, fun i k ↦ by fin_cases i <;> rfl⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      simp only [uhA, ht0, ↓reduceIte]
      have hs := hsol_at ht
      have htm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      have hherm_h : ∀ (i : Fin 2) (k : Mode3),
          anisoHoriz (aA t) i (-k) = starRingEnd ℂ (anisoHoriz (aA t) i k) :=
        fun i k ↦ hs.herm t htm i.castSucc k
      have hh3_h : ∀ i : Fin 2, Summable fun k ↦
          modeWeight L₁ L₂ h 3 k * ‖anisoHoriz (aA t) i k‖ ^ 2 :=
        fun i ↦ hs.h3_pos t ⟨ht_pos, le_rfl⟩ i.castSucc
      obtain ⟨hm, hp, hfc⟩ := fourierEvalHoriz_props hL₁ hL₂ hh (by decide : 2 ≤ 3) hherm_h hh3_h
      exact ⟨hp, fun x ↦ by
        ext i; fin_cases i
        · exact isEvenInZ_fourierEval (hs.even0 t htm) x
        · exact isEvenInZ_fourierEval (hs.even1 t htm) x, hm, hfc⟩
  have hu3A_props : ∀ t, 0 ≤ t →
      IsBoxPeriodic L₁ L₂ h (u3A t) ∧ IsOddInZ (u3A t) ∧
      MemPeriodicDomainHk L₁ L₂ h 2 (u3A t) ∧
      (∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3A t) k = aA t 2 k) ∧
      u3A t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uhA t) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [u3A, uhA, ↓reduceIte, (hsol_at le_rfl).init]
      exact ⟨hu3₀_per, hu3₀_odd, hu3₀_mem, hfc_u3₀, hu3₀_bar⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      simp only [u3A, uhA, ht0, ↓reduceIte]
      have hs := hsol_at ht
      have htm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      have hherm_h : ∀ (i : Fin 2) (k : Mode3),
          anisoHoriz (aA t) i (-k) = starRingEnd ℂ (anisoHoriz (aA t) i k) :=
        fun i k ↦ hs.herm t htm i.castSucc k
      have heven_h : ∀ (i : Fin 2) (k : Mode3),
          anisoHoriz (aA t) i (modeVertReflect k) = anisoHoriz (aA t) i k := fun i k ↦ by
        fin_cases i
        · exact hs.even0 t htm k
        · exact hs.even1 t htm k
      have hbar_eq := eq_baroclinicCoeff_of_div3D_odd hh (hs.div t htm) (hs.odd2 t htm)
      have ha2_eq : aA t 2 = baroclinicCoeff L₁ L₂ h (anisoHoriz (aA t)) := funext hbar_eq.2
      rw [ha2_eq]
      have hh3_h : ∀ i : Fin 2, Summable fun k ↦
          modeWeight L₁ L₂ h 3 k * ‖anisoHoriz (aA t) i k‖ ^ 2 :=
        fun i ↦ hs.h3_pos t ⟨ht_pos, le_rfl⟩ i.castSucc
      obtain ⟨hm, _, hp, ho, hfc, hbar⟩ := fourierEval_baroclinic_props hL₁ hL₂ hh (s := 2) le_rfl
        hherm_h heven_h hbar_eq.1 hh3_h
      exact ⟨hp, ho, hm, hfc, hbar⟩
  have hu3A_h3_pos : ∀ t, 0 < t → MemPeriodicDomainHk L₁ L₂ h 3 (u3A t) := fun t ht ↦ by
    simp only [u3A, ht.ne', ↓reduceIte]
    have hs := hsol_at ht.le
    exact (fourierEval_props hL₁ hL₂ hh (s := 3) (by decide)
      (hs.herm t ⟨ht.le, le_rfl⟩ 2) (hs.h3_pos t ⟨ht, le_rfl⟩ 2)).1
  have hpA_props : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (pA t) ∧ IsEvenInZ (pA t) := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simp only [pA, ↓reduceIte]
      exact ⟨isBoxPeriodic_const L₁ L₂ h 0, isEvenInZ_zero⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      simp only [pA, ht0, ↓reduceIte]
      have hs := hsol_at ht
      have htm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      obtain ⟨hp_herm, hp_even, hp_h2⟩ := anisoPressureMode_props (γ := γ) hν₁ hν₂ hν₃
        hL₁ hL₂ hh hε0 hε1 (hs.herm t htm) (hs.even0 t htm) (hs.even1 t htm) (hs.odd2 t htm)
        (hs.h3_pos t ⟨ht_pos, le_rfl⟩)
      exact ⟨(fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl hp_herm hp_h2).2.2.1,
        isEvenInZ_fourierEval hp_even⟩
  have hpA_pos : ∀ t, 0 < t →
      MemPeriodicDomainHk L₁ L₂ h 1 (pA t) ∧
      ∀ k : Mode3, perFourierCoeff L₁ L₂ h (pA t) k =
        anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε (aA t) k := fun t ht ↦ by
    simp only [pA, ht.ne', ↓reduceIte]
    have hs := hsol_at ht.le
    have htm : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
    obtain ⟨hp_herm, _, hp_h2⟩ := anisoPressureMode_props (γ := γ) hν₁ hν₂ hν₃
      hL₁ hL₂ hh hε0 hε1 (hs.herm t htm) (hs.even0 t htm) (hs.even1 t htm) (hs.odd2 t htm)
      (hs.h3_pos t ⟨ht, le_rfl⟩)
    obtain ⟨hm2, _, _, hfc⟩ := fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl hp_herm hp_h2
    exact ⟨hm2.mono (by decide), hfc⟩
  have hdt_pos : ∀ t, 0 < t →
      MemPeriodicHorizHk L₁ L₂ h 1 (dtUhA t) ∧ MemPeriodicDomainHk L₁ L₂ h 1 (dtU3A t) ∧
      (∀ (i : Fin 2) (k : Mode3),
        perFourierCoeff L₁ L₂ h (fun x ↦ dtUhA t x i) k =
          anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (aA t) i.castSucc k) ∧
      (∀ k : Mode3, perFourierCoeff L₁ L₂ h (dtU3A t) k =
        anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (aA t) 2 k) := fun t ht ↦ by
    have hspec : ∀ i : Fin 3,
        MemPeriodicDomainHk L₁ L₂ h 1 (dtComp t i) ∧
        ∀ k : Mode3, perFourierCoeff L₁ L₂ h (dtComp t i) k =
          anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (aA t) i k := fun i ↦ by
      have hsp := Classical.choose_spec (hrhs_ex t ht i)
      simp only [dtComp, ht, ↓reduceDIte]
      exact ⟨hsp.1, hsp.2.2⟩
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, (hspec 2).1, fun j k ↦ ?_, (hspec 2).2⟩
    · fin_cases j
      · exact (hspec 0).1.1
      · exact (hspec 1).1.1
    · fin_cases j
      · exact (hspec 0).1.2
      · exact (hspec 1).1.2
    · fin_cases j
      · exact (hspec 0).2 k
      · exact (hspec 1).2 k
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hdtUh_wtd : HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uhA dtUhA := by
    intro T hT
    have hs := hsol_at hT
    refine hasHorizWeakTimeDerivOn_of_modal_integral hL₁ hL₂ hh hT
      (fun t ht i ↦ (memDomainHk_zero_iff_memLp hΩ).mp
        (((huhA_props t ht.1).2.2.1.1 i).mono (by decide)))
      ((hpos_ae_Icc hT).mono fun s hs_pos i ↦ (memDomainHk_zero_iff_memLp hΩ).mp
        (((hdt_pos s hs_pos).1.1 i).mono (by decide)))
      (fun i ↦ ?_) (fun i k ↦ ?_) (fun i k t ht ↦ ?_) T ⟨hT, le_rfl⟩
    · refine (anisoLocalSol_rhs_l2_int hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hs i.castSucc).congr ?_
      filter_upwards [hpos_ae_Icc hT] with s hs_pos
      exact tsum_congr fun k ↦ by rw [(hdt_pos s hs_pos).2.2.1 i k]
    · refine (hs.rhs_int i.castSucc k).congr ?_
      filter_upwards [hpos_ae_Icc hT] with s hs_pos
      exact ((hdt_pos s hs_pos).2.2.1 i k).symm
    · rw [(huhA_props t ht.1).2.2.2 i k, (huhA_props 0 le_rfl).2.2.2 i k,
        hs.eq_int t ht i.castSucc k, hs.init]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs_oo ↦ ?_
      exact ((hdt_pos s hs_oo.1).2.2.1 i k).symm
  have hdtU3_wtd : HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) u3A dtU3A := by
    intro T hT
    have hs := hsol_at hT
    refine hasScalarWeakTimeDerivOn_of_modal_integral hL₁ hL₂ hh hT
      (fun t ht ↦ (memDomainHk_zero_iff_memLp hΩ).mp
        ((hu3A_props t ht.1).2.2.1.1.mono (by decide)))
      ((hpos_ae_Icc hT).mono fun s hs_pos ↦ (memDomainHk_zero_iff_memLp hΩ).mp
        ((hdt_pos s hs_pos).2.1.1.mono (by decide)))
      ?_ (fun k ↦ ?_) (fun k t ht ↦ ?_) T ⟨hT, le_rfl⟩
    · refine (anisoLocalSol_rhs_l2_int hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hs 2).congr ?_
      filter_upwards [hpos_ae_Icc hT] with s hs_pos
      exact tsum_congr fun k ↦ by rw [(hdt_pos s hs_pos).2.2.2 k]
    · refine (hs.rhs_int 2 k).congr ?_
      filter_upwards [hpos_ae_Icc hT] with s hs_pos
      exact ((hdt_pos s hs_pos).2.2.2 k).symm
    · rw [(hu3A_props t ht.1).2.2.2.1 k, (hu3A_props 0 le_rfl).2.2.2.1 k,
        hs.eq_int t ht 2 k, hs.init]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs_oo ↦ ?_
      exact ((hdt_pos s hs_oo.1).2.2.2 k).symm
  have hres_ae : ∀ᵐ t ∂volume.restrict (Ici 0),
      (fun x ↦ dtUhA t x 0 +
          weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (fun y ↦ uhA t y 0) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uhA t y 0) x -
          γ * uhA t x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 (pA t) x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
      (fun x ↦ dtUhA t x 1 +
          weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (fun y ↦ uhA t y 1) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uhA t y 1) x +
          γ * uhA t x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 (pA t) x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
      (fun x ↦ ε ^ 2 * (dtU3A t x +
          weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (u3A t) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (u3A t) x) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 (pA t) x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
    filter_upwards [hpos_ae_Ici] with t ht
    have huh_p := huhA_props t ht.le
    have hu3_p := hu3A_props t ht.le
    have hp_p := hpA_props t ht.le
    have hp_1 := hpA_pos t ht
    have hdt_1 := hdt_pos t ht
    exact anisoMomentumResiduals_ae_zero_of_fourier hL₁ hL₂ hh hε0
      ⟨fun i ↦ (huh_p.2.2.1.1 i).mono (by decide), fun i ↦ (huh_p.2.2.1.2 i).mono (by decide)⟩
      huh_p.1 hu3_p.2.2.1 hu3_p.1 hdt_1.1 hdt_1.2.1 hp_1.1 hp_p.1
      huh_p.2.2.2 hu3_p.2.2.2.1 hdt_1.2.2.1 hdt_1.2.2.2 hp_1.2
  have heps_u3_grad_int : ∀ T, 0 ≤ T → IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t)) (Icc 0 T) volume := by
    intro T hT
    have hs := hsol_at hT
    have hmeas : AEStronglyMeasurable
        (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_scalarGradHkNormSq_of_fourier hL₁ hL₂ hh (s := 2)
        (a := fun t k ↦ (ε : ℂ) * aA t 2 k)
        (fun k ↦ (continuous_const.mul continuous_id).comp_aestronglyMeasurable
          ((hs.cont 2 k).aestronglyMeasurable measurableSet_Icc))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae_Icc hT] with t ht hpos
          refine ⟨(hu3A_h3_pos t hpos).smul ε,
            ((hu3A_props t ht.1).1.smul ε).isBoxPeriodicAE, fun k ↦ ?_⟩
          rw [show ε • u3A t = fun x ↦ ε * u3A t x from rfl,
            perFourierCoeff_const_mul ε, (hu3A_props t ht.1).2.2.2.1 k])
    have hdom : IntegrableOn
        (fun t ↦ V * ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖aA t 2 k‖ ^ 2)
        (Icc 0 T) volume := (hs.h3_int 2).const_mul (V * ε ^ 2)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae_Icc hT] with t ht hpos
    rw [Real.norm_of_nonneg (scalarGradHkNormSq_nonneg _ _ _)]
    have hbd := (scalarGradHkNormSq_fourier_bounds hL₁ hL₂ hh (s := 2)
      ((hu3A_h3_pos t hpos).smul ε)
      ((hu3A_props t ht.1).1.smul ε).isBoxPeriodicAE).1
    have hfc : ∀ k, ‖perFourierCoeff L₁ L₂ h (ε • u3A t) k‖ ^ 2 = ε ^ 2 * ‖aA t 2 k‖ ^ 2 :=
      fun k ↦ by
        rw [show ε • u3A t = fun x ↦ ε * u3A t x from rfl, perFourierCoeff_const_mul ε,
          (hu3A_props t ht.1).2.2.2.1 k, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
    simp_rw [hfc] at hbd
    have hts : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
          (ε ^ 2 * ‖aA t 2 k‖ ^ 2)) ≤
        ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖aA t 2 k‖ ^ 2 := by
      rw [← tsum_mul_left]
      have hs3 := (hs.h3_pos t ⟨hpos, ht.2⟩ 2).mul_left (ε ^ 2)
      refine (Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
          (mul_nonneg (sq_nonneg ε) (sq_nonneg _)))
        (fun k ↦ ?_) hs3).tsum_le_tsum (fun k ↦ ?_) hs3
      · have hle := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
        nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg ε) (sq_nonneg ‖aA t 2 k‖))]
      · have hle := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
        nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg ε) (sq_nonneg ‖aA t 2 k‖))]
    exact hbd.trans (by
      have hm := mul_le_mul_of_nonneg_left hts hV_pos.le
      linarith only [hm])
  have hdiff_pt : ∀ t, 0 ≤ t →
      scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA t - uhPE t) (u3A t - u3PE t) ≤
        V * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            ‖aA t i k - peToAniso3 L₁ L₂ h (aPE t) i k‖ ^ 2 ∧
      (MemPeriodicDomainHk L₁ L₂ h 3 (u3A t) → MemPeriodicDomainHk L₁ L₂ h 3 (u3PE t) →
        scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA t - uhPE t) (u3A t - u3PE t) ≤
          V * ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
              ‖aA t i k - peToAniso3 L₁ L₂ h (aPE t) i k‖ ^ 2) ∧
      domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A t - u3PE t) ≤
        (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA t - uhPE t) ∧
      domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t) ≤
        (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t) := by
    intro t ht
    have hsA := hsol_at ht
    have hsPE := (hPE_spec t ht).1
    have htm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    have huhA_p := huhA_props t ht
    have hu3A_p := hu3A_props t ht
    exact anisoVel_diff_pointwise_bounds hL₁ hL₂ hh
      huhA_p.2.2.1 huhA_p.1 hu3A_p.2.2.1 hu3A_p.1
      (hPE_sol.2.2.2.2.1 t ht) (hPE_sol.2.1 t ht).1
      (hPE_sol.2.2.2.2.2.2.2.2.2.2.2.1 t ht) (hPE_sol.2.2.1 t ht).1
      (hsA.herm t htm) (hsA.even0 t htm) (hsA.even1 t htm) (hsA.odd2 t htm) (hsA.div t htm)
      (hsPE.herm t htm) (hsPE.even t htm) (hsPE.div t htm)
      huhA_p.2.2.2 hu3A_p.2.2.2.1 (huhPE_fc t ht) (hu3PE_fc t ht)
  have hdiff_grad_int : ∀ T, 0 ≤ T →
      IntegrableOn
        (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) (Icc 0 T) ∧
      IntegrableOn
        (fun t ↦ scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
          (uhA t - uhPE t) (u3A t - u3PE t)) (Icc 0 T) ∧
      IntegrableOn
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t)) (Icc 0 T) := by
    intro T hT
    have hgb := ha_glob T hT
    have hsA := hgb.1
    have hD_int := hgb.2.1
    have hsPE := (hPE_spec T hT).1
    have hpe_u3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 3 (u3PE t) :=
      ae_mono (Measure.restrict_mono (show Icc 0 T ⊆ Ici 0 from fun t ht ↦ ht.1) le_rfl)
        hPE_sol.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbar_cont : ∀ k : Mode3, ContinuousOn (fun t ↦ baroclinicCoeff L₁ L₂ h (aPE t) k)
        (Icc 0 T) := fun k ↦ by
      by_cases hk2 : k 2 = 0
      · simpa only [baroclinicCoeff_def, hk2, ↓reduceIte] using continuousOn_const
      · simp only [baroclinicCoeff_def, hk2, ↓reduceIte]
        exact (((continuousOn_const.mul (hsPE.cont 0 k)).add
          (continuousOn_const.mul (hsPE.cont 1 k))).neg).div_const _
    have hmeas_uh : AEStronglyMeasurable
        (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_horizGradHkNormSq_of_fourier hL₁ hL₂ hh (s := 2)
        (a := fun t i k ↦ aA t i.castSucc k - aPE t i k)
        (fun i k ↦ ((hsA.cont i.castSucc k).sub (hsPE.cont i k)).aestronglyMeasurable
          measurableSet_Icc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have huhA_p := huhA_props t ht.1
          have huhPE3 := hPE_sol.2.2.2.2.1 t ht.1
          have huhPE_per := (hPE_sol.2.1 t ht.1).1
          refine ⟨huhA_p.2.2.1.sub huhPE3,
            fun i ↦ (isBoxPeriodic_comp (huhA_p.1.sub huhPE_per) i).isBoxPeriodicAE,
            fun i k ↦ ?_⟩
          have hsub : (fun x ↦ (uhA t - uhPE t) x i) =
              (fun x ↦ uhA t x i) - (fun x ↦ uhPE t x i) := rfl
          rw [hsub, perFourierCoeff_sub
            ((memDomainHk_zero_iff_memLp hΩ).mp ((huhA_p.2.2.1.1 i).mono (by decide)))
            ((memDomainHk_zero_iff_memLp hΩ).mp ((huhPE3.1 i).mono (by decide))),
            huhA_p.2.2.2 i k, huhPE_fc t ht.1 i k])
    have hmeas_u3g : AEStronglyMeasurable
        (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t)))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_scalarGradHkNormSq_of_fourier hL₁ hL₂ hh (s := 2)
        (a := fun t k ↦ (ε : ℂ) * (aA t 2 k - baroclinicCoeff L₁ L₂ h (aPE t) k))
        (fun k ↦ (continuousOn_const.mul ((hsA.cont 2 k).sub (hbar_cont k))).aestronglyMeasurable
          measurableSet_Icc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae_Icc hT, hpe_u3_ae]
            with t ht hpos hu3pe3
          have hu3A_p := hu3A_props t ht.1
          have hu3PE_per := (hPE_sol.2.2.1 t ht.1).1
          refine ⟨((hu3A_h3_pos t hpos).sub hu3pe3).smul ε,
            ((hu3A_p.1.sub hu3PE_per).smul ε).isBoxPeriodicAE, fun k ↦ ?_⟩
          rw [show ε • (u3A t - u3PE t) = fun x ↦ ε * (u3A t - u3PE t) x from rfl,
            perFourierCoeff_const_mul ε, perFourierCoeff_sub
            ((memDomainHk_zero_iff_memLp hΩ).mp (hu3A_p.2.2.1.1.mono (by decide)))
            ((memDomainHk_zero_iff_memLp hΩ).mp (hu3pe3.1.mono (by decide))),
            hu3A_p.2.2.2.1 k, hu3PE_fc t ht.1 k])
    have hmeas_u3_h2 : AEStronglyMeasurable
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_domainHkNormSq_of_fourier hL₁ hL₂ hh (s := 2)
        (a := fun t k ↦ aA t 2 k - baroclinicCoeff L₁ L₂ h (aPE t) k)
        (fun k ↦ ((hsA.cont 2 k).sub (hbar_cont k)).aestronglyMeasurable measurableSet_Icc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have hu3A_p := hu3A_props t ht.1
          have hu3PE2 := hPE_sol.2.2.2.2.2.2.2.2.2.2.2.1 t ht.1
          have hu3PE_per := (hPE_sol.2.2.1 t ht.1).1
          refine ⟨hu3A_p.2.2.1.sub hu3PE2, (hu3A_p.1.sub hu3PE_per).isBoxPeriodicAE, fun k ↦ ?_⟩
          rw [perFourierCoeff_sub
            ((memDomainHk_zero_iff_memLp hΩ).mp (hu3A_p.2.2.1.1.mono (by decide)))
            ((memDomainHk_zero_iff_memLp hΩ).mp (hu3PE2.1.mono (by decide))),
            hu3A_p.2.2.2.1 k, hu3PE_fc t ht.1 k])
    have hint_scaled : IntegrableOn
        (fun t ↦ scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
          (uhA t - uhPE t) (u3A t - u3PE t)) (Icc 0 T) volume := by
      refine (hD_int.const_mul V).mono' (hmeas_uh.add hmeas_u3g) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae_Icc hT, hpe_u3_ae]
        with t ht hpos hu3pe3
      rw [Real.norm_of_nonneg (scaledVelGradHkNormSq_nonneg _ _ _ _ _)]
      exact (hdiff_pt t ht.1).2.1 (hu3A_h3_pos t hpos) hu3pe3
    have hint_uh : IntegrableOn
        (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) (Icc 0 T) volume := by
      refine hint_scaled.mono' hmeas_uh ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (horizGradHkNormSq_nonneg _ _ _), scaledVelGradHkNormSq_def]
      linarith only [scalarGradHkNormSq_nonneg (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t))]
    have hint_u3 : IntegrableOn
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t)) (Icc 0 T) volume := by
      refine (hint_uh.const_mul (4 * h ^ 2 + 1)).mono' hmeas_u3_h2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (domainHkNormSq_nonneg _ _ _)]
      exact (hdiff_pt t ht.1).2.2.2
    exact ⟨hint_uh, hint_scaled, hint_u3⟩
  refine ⟨uhA, dtUhA, u3A, dtU3A, pA, aA, fun T hT ↦ hsol_at hT,
    fun t ht ↦ (huhA_props t ht).2.2.2, fun t ht ↦ (hu3A_props t ht).2.2.2.1,
    by simp [uhA], by simp [u3A],
    fun t ht ↦ ⟨(huhA_props t ht).1, (huhA_props t ht).2.1⟩,
    fun t ht ↦ ⟨(hu3A_props t ht).1, (hu3A_props t ht).2.1⟩,
    hpA_props,
    fun t ht ↦ (huhA_props t ht).2.2.1,
    fun t ht ↦ (hu3A_props t ht).2.2.1,
    hpos_ae_Ici.mono fun t ht ↦ hu3A_h3_pos t ht,
    heps_u3_grad_int,
    hpos_ae_Ici.mono fun t ht ↦ (hpA_pos t ht).1,
    hpos_ae_Ici.mono fun t ht ↦ (hdt_pos t ht).1,
    hpos_ae_Ici.mono fun t ht ↦ (hdt_pos t ht).2.1,
    hdtUh_wtd, hdtU3_wtd,
    fun t ht ↦ (hu3A_props t ht).2.2.2.2,
    hres_ae,
    fun T hT ↦ (hdiff_grad_int T hT).1,
    fun T hT ↦ (hdiff_grad_int T hT).2.1,
    fun T hT ↦ ?_,
    fun t ht ↦ (hdiff_pt t ht).2.2.1,
    fun T hT ↦ (hdiff_grad_int T hT).2.2,
    fun t ht ↦ (hdiff_pt t ht).2.2.2⟩
  have hgb := ha_glob T hT
  have hD_int := hgb.2.1
  have hboot_T := hgb.2.2.1 T ⟨hT, le_rfl⟩
  have hpe_u3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 3 (u3PE t) :=
    ae_mono (Measure.restrict_mono (show Icc 0 T ⊆ Ici 0 from fun t ht ↦ ht.1) le_rfl)
      hPE_sol.2.2.2.2.2.2.2.2.2.2.2.2.1
  let D : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
      ‖aA s i k - peToAniso3 L₁ L₂ h (aPE s) i k‖ ^ 2
  let E : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖aA T i k - peToAniso3 L₁ L₂ h (aPE T) i k‖ ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
  have hD_nn : ∀ s, 0 ≤ D s := fun s ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))
  have hint_le : (∫ t in Icc 0 T, scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
        (uhA t - uhPE t) (u3A t - u3PE t)) ≤ V * ∫ s in Ioo 0 T, D s := by
    rw [← integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Icc]
    refine setIntegral_mono_ae_restrict (hdiff_grad_int T hT).2.1 (hD_int.const_mul V) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae_Icc hT, hpe_u3_ae]
      with t ht hpos hu3pe3
    exact (hdiff_pt t ht.1).2.1 (hu3A_h3_pos t hpos) hu3pe3
  have hET_le : scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA T - uhPE T) (u3A T - u3PE T) ≤
      V * E := (hdiff_pt T hT).1
  have hintD_nn : 0 ≤ ∫ s in Ioo 0 T, D s := integral_nonneg fun s ↦ hD_nn s
  have hM_ge1 : 1 ≤ max 1 (2 / νmin) := le_max_left _ _
  have hM_ge2 : 2 / νmin ≤ max 1 (2 / νmin) := le_max_right _ _
  have hM_mul : 1 ≤ max 1 (2 / νmin) * (νmin / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge2 (by positivity : 0 ≤ νmin / 2)
    have hcancel : 2 / νmin * (νmin / 2) = 1 := by field_simp [hνmin_pos.ne']
    linarith only [h1, hcancel]
  have hcomb : E + ∫ s in Ioo 0 T, D s ≤
      max 1 (2 / νmin) * (E + (νmin / 2) * ∫ s in Ioo 0 T, D s) := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge1 hE_nn
    have h2 := mul_le_mul_of_nonneg_right hM_mul hintD_nn
    linarith only [h1, h2]
  have hcomb2 : E + ∫ s in Ioo 0 T, D s ≤ max 1 (2 / νmin) * (κ_spec * ε ^ 2) :=
    hcomb.trans (mul_le_mul_of_nonneg_left hboot_T (le_trans zero_le_one hM_ge1))
  have hcomb3 := mul_le_mul_of_nonneg_left hcomb2 hV_pos.le
  dsimp only [κ]
  linarith only [hET_le, hint_le, hcomb3]

end AnisoPhysicalSynthesis

end TauCeti.PDE

end

end
