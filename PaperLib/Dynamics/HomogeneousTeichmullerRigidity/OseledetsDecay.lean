module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.KotaniTheory
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SL2Oseledets

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import PaperLib.Probability.Ergodic.LyapunovExponent
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Furstenberg–Kesten Decay and Almost-Everywhere Ishii–Pastur

This module proves the almost-everywhere Ishii–Pastur vanishing of the absolutely continuous
spectral density on the positive-Lyapunov set $\mathcal{Z}_{\alpha, v}^c$:
1. Complex-real operator-norm equality $\|B_{\mathbb{C}}\| = \|B\|$ and Furstenberg–Kesten
   a.e. convergence of $n^{-1} \log \|T_n(x + \alpha)\|$ to $L(\alpha, E)$ via ergodicity of
   irrational rotation on `AddCircle (1 : ℝ)`.
2. Boundary vanishing $\lim_{\varepsilon \downarrow 0} \mathrm{Im}\, m_+(E + i\varepsilon; V_x) = 0$
   whenever a decaying real transfer solution exists and $E$ is not an atom of the right
   half-line spectral measure.
3. Lattice-shift invariance of Green's functions and diagonal spectral densities, product-space
   Fubini exchange (`Measure.ae_ae_comm`), reflection symmetry for $m_-$, and Green's function
   recovery yielding `ishiiPastur_ae_rnDeriv_zero`.

## Main declarations

- `Dynamics.realQpTransfer`, `Dynamics.realQpIterate`: real quasiperiodic transfer cocycle.
- `Dynamics.greensFn_shiftPotential`, `Dynamics.rnDiag_shiftPotential_ae_eq`:
  lattice-shift invariance of Green's functions and diagonal spectral densities.
- `Dynamics.rnDiag_deltaZ_zero_eq_zero_of_tendsto_im_weyl_zero`: vanishing of the diagonal
  spectral density from boundary vanishing of $\mathrm{Im}\, m_+$ and $\mathrm{Im}\, m_-$.
- `Dynamics.ishiiPastur_ae_rnDeriv_zero`: a.e. Ishii–Pastur vanishing on
  $\mathcal{Z}_{\alpha, v}^c$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex PaperLib.Dynamics
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Dynamics

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ²ℕ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

/-! ### 1. Complex/Real Norm Equality and Furstenberg–Kesten Convergence -/

section FurstenbergKestenLift

private lemma l2_opNorm_map_ofReal (B : Mat2ℝ) :
    ‖B.map Complex.ofReal‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let xr : Vec2ℝ := WithLp.toLp 2 fun i ↦ (z i).re
    let xi : Vec2ℝ := WithLp.toLp 2 fun i ↦ (z i).im
    have hz_sq : ‖z‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_sq_vec2, norm_sq_vec2, Fin.sum_univ_two]
      simp only [xr, xi, Complex.norm_eq_sqrt_sq_add_sq,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      ring
    have hre : ∀ i : Fin 2,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) z i).re =
          Matrix.toEuclideanCLM (𝕜 := ℝ) B xr i := fun i ↦ by
      rw [Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [xr]
    have him : ∀ i : Fin 2,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) z i).im =
          Matrix.toEuclideanCLM (𝕜 := ℝ) B xi i := fun i ↦ by
      rw [Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [xi]
    have hBz_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) z‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B xr‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_sq_vec2, norm_sq_vec2, Fin.sum_univ_two]
      simp only [Complex.norm_eq_sqrt_sq_add_sq,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), hre, him]
      ring
    have hle_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) z‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖z‖) ^ 2 := by
      rw [hBz_sq, mul_pow, hz_sq, mul_add]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm xr) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm xi) 2
      rw [mul_pow] at h1 h2
      linarith
    have h := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let xC : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
    have hx_norm : ‖xC‖ = ‖x‖ := by
      have hsq : ‖xC‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, norm_sq_vec2, Fin.sum_univ_two]
        simp [xC]
      nlinarith [norm_nonneg xC, norm_nonneg x]
    have hBx_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) xC‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) xC‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, norm_sq_vec2, Fin.sum_univ_two]
        simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.map_apply, xC,
          ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal) xC),
        norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) B x)]
    rw [← hBx_norm, ← hx_norm]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofReal)).le_opNorm xC

/-- Real one-step Schrödinger transfer matrix at energy `E` and phase `x`. -/
def realQpTransfer (v : ℂ → ℂ) (E x : ℝ) : Mat2ℝ :=
  !![E - (v (x : ℂ)).re, -1; 1, 0]

/-- Iterated real Schrödinger transfer cocycle over phase rotation by `α`. -/
def realQpIterate (α : ℝ) (v : ℂ → ℂ) (E : ℝ) : ℕ → ℝ → Mat2ℝ
  | 0, _ => 1
  | n + 1, x => realQpTransfer v E (x + (n : ℝ) * α) * realQpIterate α v E n x

private lemma det_realQpTransfer (v : ℂ → ℂ) (E x : ℝ) :
    (realQpTransfer v E x).det = 1 := by
  rw [realQpTransfer, Matrix.det_fin_two]; simp

private lemma map_ofReal_realQpTransfer {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (E x : ℝ) :
    (realQpTransfer v E x).map Complex.ofReal =
      (qpSchrodingerCocycle (E : ℂ) v (x : ℂ) : Mat2ℂ) := by
  have hreal := (isAnalyticPotential_iff.mp hv).2.2.2 x
  have hvx : ((v (x : ℂ)).re : ℂ) = v (x : ℂ) :=
    Complex.ext (by simp) (by simp [hreal])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realQpTransfer, coe_qpSchrodingerCocycle, hvx]

private lemma map_ofReal_realQpIterate {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α E : ℝ) (n : ℕ) (x : ℝ) :
    (realQpIterate α v E n x).map Complex.ofReal =
      (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0) (n : ℤ) x :
        Mat2ℂ) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realQpIterate, TransferCocycle.qpIterate_zero]
  | succ k ih =>
    rw [realQpIterate, TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
    have hslice :
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0
          (x + (k : ℝ) * α) : Mat2ℂ) =
          (qpSchrodingerCocycle (E : ℂ) v ((x + (k : ℝ) * α : ℝ) : ℂ) : Mat2ℂ) := by
      simp [TransferCocycle.complexifiedSlice_apply]
    rw [hslice, ← map_ofReal_realQpTransfer hv, ← ih]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma liftIoc_coe_of_periodic {B : Type*} {f : ℝ → B}
    (hf : Function.Periodic f 1) (x : ℝ) :
    AddCircle.liftIoc (1 : ℝ) 0 f (x : AddCircle (1 : ℝ)) = f x := by
  let k : ℤ := ⌈x⌉ - 1
  let y : ℝ := x - (k : ℝ)
  have hy : y ∈ Ioc (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    refine ⟨?_, ?_⟩
    · have h1 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
      dsimp only [y, k]; push_cast; linarith
    · have h2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
      dsimp only [y, k]; push_cast; linarith
  have hcoe : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    rw [show x = y + (k : ℤ) • (1 : ℝ) by dsimp only [y]; simp [zsmul_eq_mul]]
    simp
  rw [hcoe, AddCircle.liftIoc_coe_apply hy]
  have hper_k : f (y + (k : ℤ) * 1) = f y := hf.int_mul k y
  rw [← hper_k]
  congr 1; dsimp only [y]; ring

/-- **Furstenberg–Kesten convergence for the real quasiperiodic Schrödinger transfer cocycle**:
for irrational `α`, analytic `1`-periodic `v`, and every `E : ℝ`, for a.e. `x ∈ (0, 1]`,
`n⁻¹ * log ‖realQpIterate α v E n (x + α)‖ → L(α, E)`. -/
private theorem ae_tendsto_log_norm_realQpIterate {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) :
    ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦
          Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (realQpIterate α v E n (x + α))‖ /
            (n : ℝ))
        atTop
        (𝓝 (TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0)) := by
  have hprob : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have hv_per : Function.Periodic (fun x : ℝ ↦ (v (x : ℂ)).re) 1 := fun x ↦ by
    have h1 := (isAnalyticPotential_iff.mp hv).2.2.1 (x : ℂ)
      (by simp [(isAnalyticPotential_iff.mp hv).1])
    simp only [Complex.ofReal_add, Complex.ofReal_one, h1]
  have hM_per : Function.Periodic (realQpTransfer v E) 1 := fun x ↦ by
    simp only [realQpTransfer, hv_per x]
  have hv_cont : Continuous (fun x : ℝ ↦ (v (x : ℂ)).re) :=
    Complex.continuous_re.comp (((isAnalyticPotential_iff.mp hv).2.1.continuousOn).comp_continuous
      Complex.continuous_ofReal fun x ↦ by simp [(isAnalyticPotential_iff.mp hv).1])
  have hM_cont : Continuous (realQpTransfer v E) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [realQpTransfer, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    · exact continuous_const.sub hv_cont
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  let M_circ : AddCircle (1 : ℝ) → Mat2ℝ := AddCircle.liftIoc (1 : ℝ) 0 (realQpTransfer v E)
  have hM_circ_coe : ∀ x : ℝ, M_circ (x : AddCircle (1 : ℝ)) = realQpTransfer v E x :=
    fun x ↦ liftIoc_coe_of_periodic hM_per x
  have hM_circ_det : ∀ θ : AddCircle (1 : ℝ), (M_circ θ).det ≠ 0 := fun θ ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hM_circ_coe, det_realQpTransfer]; exact one_ne_zero
  have hM_circ_cont : Continuous M_circ :=
    AddCircle.liftIoc_zero_continuous (by simpa [zero_add] using (hM_per 0).symm)
      hM_cont.continuousOn
  let B_circ : AddCircle (1 : ℝ) → Vec2ℝ ≃L[ℝ] Vec2ℝ :=
    fun θ ↦ (M_circ θ).toEuclideanCLE (hM_circ_det θ)
  let T_circ : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := ((α : AddCircle (1 : ℝ)) + ·)
  have hT_iter : ∀ (n : ℕ) (x : ℝ),
      T_circ^[n] (x : AddCircle (1 : ℝ)) =
        ((x + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    intro n x
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (α : AddCircle (1 : ℝ)) + ((x + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) = _
      rw [← QuotientAddGroup.mk_add]
      congr 1; push_cast; ring
  have hcoc_eq : ∀ (n : ℕ) (x : ℝ),
      operatorCocycle T_circ B_circ n (x : AddCircle (1 : ℝ)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (realQpIterate α v E n x) := by
    intro n x
    induction n with
    | zero =>
      ext v i
      simp [operatorCocycle, linearEquivCocycle_zero, realQpIterate]
    | succ k ih =>
      rw [operatorCocycle_succ, ih, hT_iter k x]
      dsimp only [B_circ]
      rw [Matrix.coe_toEuclideanCLE, hM_circ_coe, realQpIterate]
      ext v i
      simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hErg_haar : Ergodic T_circ (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    AddCircle.ergodic_add_left_haarAddCircle.mpr (addOrderOf_coe_eq_zero_of_irrational hα)
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  have hErg : Ergodic T_circ (volume : Measure (AddCircle (1 : ℝ))) := by
    rwa [hvol_eq]
  have hB_cont : Continuous (fun θ ↦ (B_circ θ : Vec2ℝ →L[ℝ] Vec2ℝ)) := by
    have heq : (fun θ ↦ (B_circ θ : Vec2ℝ →L[ℝ] Vec2ℝ)) =
        fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M_circ θ) := by
      ext θ : 1; exact Matrix.coe_toEuclideanCLE _ _
    rw [heq]
    exact Matrix.continuous_toEuclideanCLM.comp hM_circ_cont
  have hB_symm_cont : Continuous (fun θ ↦ ((B_circ θ).symm : Vec2ℝ →L[ℝ] Vec2ℝ)) := by
    have heq : (fun θ ↦ ((B_circ θ).symm : Vec2ℝ →L[ℝ] Vec2ℝ)) =
        fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M_circ θ)⁻¹ := by
      ext θ v
      rw [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply,
        Matrix.toEuclideanCLM_apply]
    rw [heq]
    have hinv_cont : Continuous (fun θ ↦ (M_circ θ)⁻¹) := by
      have hcr : ∀ θ : AddCircle (1 : ℝ), (M_circ θ)⁻¹ = (M_circ θ).adjugate := by
        intro θ
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
        rw [Matrix.inv_def, hM_circ_coe, det_realQpTransfer, Ring.inverse_one, one_smul]
      simp_rw [hcr]
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.adjugate_fin_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · exact hM_circ_cont.matrix_elem 1 1
      · exact (hM_circ_cont.matrix_elem 0 1).neg
      · exact (hM_circ_cont.matrix_elem 1 0).neg
      · exact hM_circ_cont.matrix_elem 0 0
    exact Matrix.continuous_toEuclideanCLM.comp hinv_cont
  have hint_B : Integrable (fun θ ↦ Real.log ‖(B_circ θ : Vec2ℝ →L[ℝ] Vec2ℝ)‖)
      (volume : Measure (AddCircle (1 : ℝ))) :=
    (Continuous.log hB_cont.norm fun θ ↦
      (B_circ θ).norm_pos.ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_symm :
      Integrable (fun θ ↦ Real.log ‖((B_circ θ).symm : Vec2ℝ →L[ℝ] Vec2ℝ)‖)
        (volume : Measure (AddCircle (1 : ℝ))) :=
    (Continuous.log hB_symm_cont.norm fun θ ↦
      (B_circ θ).norm_symm_pos.ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFK_ae := hErg.ae_tendsto_logOperatorCocycle_div_subadditiveConstant
    hB_cont.aestronglyMeasurable hint_B hint_symm
  have hFK_int := hErg.toMeasurePreserving.tendsto_integral_logOperatorCocycle_div
    hB_cont.aestronglyMeasurable hint_B hint_symm
  have hmp_mk : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) 1)) (volume : Measure (AddCircle (1 : ℝ))) := by
    simpa [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hA_cont : Continuous
      (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0) :=
    (isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ)).continuous_complexifiedSlice
      (by simp [(isAnalyticPotential_iff.mp hv).1])
  have hA_per : ∀ x : ℝ,
      TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0 (x + 1) =
        TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0 x := fun x ↦ by
    apply Subtype.ext
    ext i j
    have hp := (isAnalyticPotential_iff.mp hv).2.2.1 (x : ℂ)
      (by simp [(isAnalyticPotential_iff.mp hv).1])
    fin_cases i <;> fin_cases j <;>
      simp [coe_qpSchrodingerCocycle, Complex.ofReal_add, Complex.ofReal_one, hp]
  have hlim_L : Tendsto (fun n : ℕ ↦
      (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0)
        (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ))
      atTop
      (𝓝 (TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0)) := by
    simpa [TransferCocycle.complexifiedLyapunov_apply] using
      TransferCocycle.tendsto_qpLyapunov α hA_cont hA_per
  have hint_eq : ∀ n : ℕ,
      (∫ θ : AddCircle (1 : ℝ), logOperatorCocycle T_circ B_circ n θ ∂volume) =
        ∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0)
          (n : ℤ) x : Mat2ℂ)‖ := fun n ↦ by
    have hlog_meas : AEStronglyMeasurable (logOperatorCocycle T_circ B_circ n)
        (Measure.map ((↑) : ℝ → AddCircle (1 : ℝ))
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [hmp_mk.map_eq]
      exact AEStronglyMeasurable.logOperatorCocycle
        hErg.toMeasurePreserving.quasiMeasurePreserving hB_cont.aestronglyMeasurable n
    rw [intervalIntegral.integral_of_le zero_le_one, ← hmp_mk.map_eq,
      integral_map QuotientAddGroup.continuous_mk.measurable.aemeasurable hlog_meas]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [logOperatorCocycle_def, hcoc_eq n x, ← l2_opNorm_map_ofReal, map_ofReal_realQpIterate hv]
  have hconst_eq : subadditiveConstant (logOperatorCocycle T_circ B_circ)
      (volume : Measure (AddCircle (1 : ℝ))) =
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 := by
    simp_rw [hint_eq] at hFK_int
    exact tendsto_nhds_unique hFK_int hlim_L
  rw [hconst_eq] at hFK_ae
  have hshift_ae := (hErg.toMeasurePreserving.comp hmp_mk).quasiMeasurePreserving.ae hFK_ae
  filter_upwards [hshift_ae] with x hx
  have hcoe_add : T_circ (x : AddCircle (1 : ℝ)) = ((x + α : ℝ) : AddCircle (1 : ℝ)) := by
    change (α : AddCircle (1 : ℝ)) + (x : AddCircle (1 : ℝ)) = _
    rw [← QuotientAddGroup.mk_add, add_comm]
  refine hx.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hcoe_add, logOperatorCocycle_def, hcoc_eq n (x + α)]

end FurstenbergKestenLift

/-! ### 2. Decaying Solution Implies Boundary Vanishing of $\mathrm{Im}\, m_+$ -/

section DecayingSolutionVanishing

private lemma tendsto_im_weylMPlus_zero_of_exp_decay {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (x E : ℝ)
    (hdec : ∃ w : Vec2ℝ, ‖w‖ = 1 ∧ ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
      ∀ n : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (realQpIterate α v E n (x + α)) w‖ ≤
        K * Real.exp (-L * (n : ℝ)))
    (hatom : ((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
      (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat {E} = 0) :
    Tendsto (fun ε : ℝ ↦ (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨w, hw_norm, K, L, hK, hL, hbound⟩ := hdec
  set V : ℓ∞ℤ := qpPotential α v x
  let wn : ℕ → Vec2ℝ :=
    fun n ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (realQpIterate α v E n (x + α)) w
  let u : ℕ → ℂ := fun n ↦ ((wn n 0 : ℝ) : ℂ)
  have hu_le : ∀ n : ℕ, ‖u n‖ ≤ K * Real.exp (-L * (n : ℝ)) := fun n ↦ by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hcoord : |wn n 0| ≤ ‖wn n‖ := by
      have := norm_sq_vec2 (wn n)
      have hsq : |wn n 0| ^ 2 ≤ ‖wn n‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (wn n 1)]
      nlinarith [abs_nonneg (wn n 0), norm_nonneg (wn n)]
    exact hcoord.trans (hbound n)
  have hu_mem : Memℓp u 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hgeom : Summable (fun n : ℕ ↦ K ^ 2 * (Real.exp (-2 * L)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (K ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
    calc ‖u n‖ ^ (2 : ℝ) = ‖u n‖ ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ ≤ (K * Real.exp (-L * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu_le n) 2
      _ = K ^ 2 * (Real.exp (-2 * L)) ^ n := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 2; ring
  let uC : ℓ²ℕ := ⟨u, hu_mem⟩
  have hwn_step : ∀ n : ℕ,
      wn (n + 1) 0 = (E - V (n + 1 : ℤ)) * wn n 0 - wn n 1 ∧
        wn (n + 1) 1 = wn n 0 := fun n ↦ by
    have hV : V (n + 1 : ℤ) = (v (((x + α) + (n : ℝ) * α : ℝ) : ℂ)).re := by
      dsimp only [V]
      rw [qpPotential_apply hv]
      congr 2; push_cast; ring
    have hrec : wn (n + 1) =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (realQpTransfer v E ((x + α) + (n : ℝ) * α)) (wn n) := by
      dsimp only [wn]
      rw [realQpIterate]
      ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    constructor
    · rw [hrec, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      simp only [realQpTransfer, hV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · rw [hrec, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      simp [realQpTransfer]
  have hwn0 : wn 0 = w := by
    dsimp only [wn]
    ext i
    rw [realQpIterate, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [Matrix.one_apply]
  have hHu : (rightHalfLineOp V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℕ) uC =
      (-(w 1 : ℂ)) • e0Nat := by
    ext n
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    cases n with
    | zero =>
      rw [rightHalfLineOp_apply_zero, e0Nat_apply]
      simp only [↓reduceIte, mul_one]
      have h1 := (hwn_step 0).1
      rw [hwn0] at h1
      change ((wn 1 0 : ℝ) : ℂ) + (V 1 : ℂ) * ((wn 0 0 : ℝ) : ℂ) -
        (E : ℂ) * ((wn 0 0 : ℝ) : ℂ) = -(w 1 : ℂ)
      rw [hwn0, show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by norm_num, h1]
      push_cast; ring
    | succ k =>
      rw [rightHalfLineOp_apply_succ, e0Nat_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero]
      have h1 := (hwn_step (k + 1)).1
      have h2 := (hwn_step k).2
      change ((wn (k + 2) 0 : ℝ) : ℂ) + (V (k + 2 : ℤ) : ℂ) * ((wn (k + 1) 0 : ℝ) : ℂ) +
        ((wn k 0 : ℝ) : ℂ) - (E : ℂ) * ((wn (k + 1) 0 : ℝ) : ℂ) = 0
      rw [show (k + 2 : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring, h1, h2]
      push_cast; ring
  have hres_lim : Tendsto
      (fun ε : ℝ ↦ ((ε : ℂ) * I) • saResolvent (rightHalfLineOp V)
        ((E : ℂ) + (ε : ℂ) * I) e0Nat) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_saResolvent_apply_zero_of_diag_singleton_zero
      (isSelfAdjoint_rightHalfLineOp V) hatom
  have hinner_lim : Tendsto
      (fun ε : ℝ ↦ ⟪uC, ((ε : ℂ) * I) • saResolvent (rightHalfLineOp V)
        ((E : ℂ) + (ε : ℂ) * I) e0Nat⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((innerSL ℂ uC).continuous.tendsto 0).comp hres_lim
    rw [map_zero] at h0
    exact h0
  have hident : ∀ ε : ℝ, 0 < ε →
      (-(w 1 : ℂ)) * weylMPlus V ((E : ℂ) + (ε : ℂ) * I) =
        (w 0 : ℂ) + ⟪uC, ((ε : ℂ) * I) • saResolvent (rightHalfLineOp V)
          ((E : ℂ) + (ε : ℂ) * I) e0Nat⟫_ℂ := fun ε hε ↦ by
    set z : ℂ := (E : ℂ) + (ε : ℂ) * I
    have hz : z.im ≠ 0 := by simp [z, hε.ne']
    let wε : ℓ²ℕ := saResolvent (rightHalfLineOp V) z e0Nat
    have h1 : ⟪uC, e0Nat⟫_ℂ = (w 0 : ℂ) := by
      rw [← inner_conj_symm, inner_e0Nat_left]
      change starRingEnd ℂ ((wn 0 0 : ℝ) : ℂ) = (w 0 : ℂ)
      rw [hwn0, Complex.conj_ofReal]
    have h2 : ⟪uC, e0Nat⟫_ℂ =
        (-(w 1 : ℂ)) * weylMPlus V z - ⟪uC, ((ε : ℂ) * I) • wε⟫_ℂ := by
      have hsub := congrArg (fun T : ℓ²ℕ →L[ℂ] ℓ²ℕ ↦ T e0Nat)
        (sub_mul_saResolvent (isSelfAdjoint_rightHalfLineOp V) hz)
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hsub
      have hadj :
          ⟪uC, (rightHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) wε⟫_ℂ =
          ⟪(rightHalfLineOp V -
            (starRingEnd ℂ z) • ContinuousLinearMap.id ℂ ℓ²ℕ) uC, wε⟫_ℂ := by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
          inner_sub_left, inner_smul_right, inner_smul_left, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        have hsa : ⟪uC, (rightHalfLineOp V) wε⟫_ℂ = ⟪(rightHalfLineOp V) uC, wε⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_rightHalfLineOp V).star_eq]
        rw [hsa]
      have hstar :
          (rightHalfLineOp V - (starRingEnd ℂ z) • ContinuousLinearMap.id ℂ ℓ²ℕ) uC =
            (-(w 1 : ℂ)) • e0Nat + ((ε : ℂ) * I) • uC := by
        have hzstar : starRingEnd ℂ z = (E : ℂ) - (ε : ℂ) * I := by
          simp [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        rw [hzstar, ← hHu]
        ext n
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
          lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      calc ⟪uC, e0Nat⟫_ℂ
          = ⟪uC, (rightHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) wε⟫_ℂ := by
            rw [hsub]
        _ = ⟪(-(w 1 : ℂ)) • e0Nat + ((ε : ℂ) * I) • uC, wε⟫_ℂ := by rw [hadj, hstar]
        _ = (-(w 1 : ℂ)) * weylMPlus V z - ⟪uC, ((ε : ℂ) * I) • wε⟫_ℂ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, weylMPlus_def]
            simp only [map_neg, Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg, neg_mul]
            ring
    linear_combination h2.symm.trans h1
  have hw1_ne : w 1 ≠ 0 := fun h0 ↦ by
    have hzero_lim : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (𝓝[>] 0) (𝓝 ((w 0 : ℂ) + 0)) := by
      refine (tendsto_const_nhds.add hinner_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hi := hident ε (Set.mem_Ioi.mp hε)
      simp only [h0, Complex.ofReal_zero, neg_zero, zero_mul] at hi
      exact hi.symm
    have hw0_eq : (w 0 : ℂ) = 0 := by
      have := tendsto_nhds_unique tendsto_const_nhds hzero_lim
      simpa using this.symm
    have hw0 : w 0 = 0 := Complex.ofReal_eq_zero.mp hw0_eq
    have hsq := norm_sq_vec2 w
    rw [hw_norm, hw0, h0] at hsq
    norm_num at hsq
  have hw1C_ne : (-(w 1 : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hw1_ne)
  have hm_lim : Tendsto (fun ε : ℝ ↦ weylMPlus V ((E : ℂ) + (ε : ℂ) * I))
      (𝓝[>] 0) (𝓝 (((-(w 0 / w 1) : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (-(w 1 : ℂ))⁻¹ * ((w 0 : ℂ) +
        ⟪uC, ((ε : ℂ) * I) • saResolvent (rightHalfLineOp V)
          ((E : ℂ) + (ε : ℂ) * I) e0Nat⟫_ℂ))
        (𝓝[>] 0) (𝓝 ((-(w 1 : ℂ))⁻¹ * ((w 0 : ℂ) + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinner_lim)
    have hval : (-(w 1 : ℂ))⁻¹ * ((w 0 : ℂ) + 0) = ((-(w 0 / w 1) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hw1_ne]; ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hident ε (Set.mem_Ioi.mp hε), ← mul_assoc, inv_mul_cancel₀ hw1C_ne, one_mul]
  have him_lim := (Complex.continuous_im.tendsto _).comp hm_lim
  rw [Complex.ofReal_im] at him_lim
  exact him_lim.congr fun _ ↦ rfl

end DecayingSolutionVanishing

/-! ### 3. Lattice-Shift Invariance and Almost-Everywhere Ishii–Pastur -/

section AlmostEverywhereIshiiPastur

private def shiftUnitaryZ (k : ℤ) : ℓ²ℤ ≃ₗᵢ[ℂ] ℓ²ℤ where
  toFun ψ := ⟨fun n ↦ ψ (n - k), by
    change Memℓp (fun n ↦ ψ (n - k)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (Equiv.subRight k).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ))⟩
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  invFun ψ := ⟨fun n ↦ ψ (n + k), by
    change Memℓp (fun n ↦ ψ (n + k)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (Equiv.addRight k).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ))⟩
  left_inv ψ := by ext n; simp
  right_inv ψ := by ext n; simp
  norm_map' ψ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact (Equiv.subRight k).tsum_eq (fun m : ℤ ↦ ‖ψ m‖ ^ (2 : ℝ≥0∞).toReal)

/-- Lattice-shift identity `G_{S_k V}(a, b; z) = G_V(a + k, b + k; z)`. -/
theorem greensFn_shiftPotential (V : ℓ∞ℤ) (k a b : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    greensFn (shiftPotential k V) z a b = greensFn V z (a + k) (b + k) := by
  let U : ℓ²ℤ ≃ₗᵢ[ℂ] ℓ²ℤ := shiftUnitaryZ k
  have hU_delta : ∀ m : ℤ, U (deltaZ m) = deltaZ (m + k) := fun m ↦ by
    ext n
    change deltaZ m (n - k) = deltaZ (m + k) n
    rw [deltaZ_apply, deltaZ_apply]
    simp only [sub_eq_iff_eq_add]
  have hU_comm : ∀ ψ : ℓ²ℤ,
      JacobiOperator.discreteSchrodinger V (U ψ) =
        U (JacobiOperator.discreteSchrodinger (shiftPotential k V) ψ) := fun ψ ↦ by
    ext n
    rw [JacobiOperator.discreteSchrodinger_apply]
    change ψ (n + 1 - k) + (V n : ℂ) * ψ (n - k) + ψ (n - 1 - k) =
      (JacobiOperator.discreteSchrodinger (shiftPotential k V) ψ) (n - k)
    rw [JacobiOperator.discreteSchrodinger_apply]
    simp only [shiftPotential_apply, show n - k + k = n by ring,
      show n + 1 - k = n - k + 1 by ring, show n - 1 - k = n - k - 1 by ring]
  let w : ℓ²ℤ :=
    saResolvent (JacobiOperator.discreteSchrodinger (shiftPotential k V)) z (deltaZ b)
  have hsub :
      (JacobiOperator.discreteSchrodinger V - z • ContinuousLinearMap.id ℂ ℓ²ℤ) (U w) =
        deltaZ (b + k) := by
    have hw := congrArg (fun T : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ T (deltaZ b))
      (sub_mul_saResolvent (isSelfAdjoint_discreteSchrodinger (shiftPotential k V)) hz)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hw
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hU_comm, ← map_smul, ← map_sub]
    change U ((JacobiOperator.discreteSchrodinger (shiftPotential k V) -
      z • ContinuousLinearMap.id ℂ ℓ²ℤ) w) = deltaZ (b + k)
    rw [hw, hU_delta b]
  have hres_eq : U w = saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ (b + k)) := by
    have h := congrArg (fun T : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ T (U w))
      (saResolvent_mul_sub (isSelfAdjoint_discreteSchrodinger V) hz)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h
    rw [hsub] at h
    exact h.symm
  rw [greensFn_def, greensFn_def, ← hU_delta a, ← hres_eq, U.inner_map_map]

/-- Lattice-shift identity for diagonal spectral densities:
`rnDiag (shiftPotential k V) (deltaZ a) =ᵐ[volume] rnDiag V (deltaZ (a + k))`. -/
theorem rnDiag_shiftPotential_ae_eq (V : ℓ∞ℤ) (k a : ℤ) :
    rnDiag (shiftPotential k V) (deltaZ a) =ᵐ[volume] rnDiag V (deltaZ (a + k)) := by
  filter_upwards [ae_tendsto_im_greensMatrix (shiftPotential k V) a,
    ae_tendsto_im_greensMatrix V (a + k)] with E hS hV
  have h1 : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ *
      (greensFn (shiftPotential k V) ((E : ℂ) + (ε : ℂ) * I) a a).im)
      (𝓝[>] 0) (𝓝 (rnDiag (shiftPotential k V) (deltaZ a) E)) := hS 1 1
  have h2 : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ *
      (greensFn V ((E : ℂ) + (ε : ℂ) * I) (a + k) (a + k)).im)
      (𝓝[>] 0) (𝓝 (rnDiag V (deltaZ (a + k)) E)) := hV 1 1
  have h1' : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ *
      (greensFn V ((E : ℂ) + (ε : ℂ) * I) (a + k) (a + k)).im)
      (𝓝[>] 0) (𝓝 (rnDiag (shiftPotential k V) (deltaZ a) E)) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hz : ((E : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp [(Set.mem_Ioi.mp hε).ne']
    rw [greensFn_shiftPotential V k a a hz]
  exact tendsto_nhds_unique h1' h2

/-- If both $\mathrm{Im}\, m_+(E + i\varepsilon; V)$ and
$\mathrm{Im}\, m_-(E + i\varepsilon; S_{-1} V)$ vanish as $\varepsilon \downarrow 0$ while
$G_V(0, 0; E + i\varepsilon)$ has bounded $\liminf$ and Poisson boundary limit
$\pi \cdot \mathrm{rnDiag}_V(\delta_0; E)$, then $\mathrm{rnDiag}_V(\delta_0; E) = 0$. -/
theorem rnDiag_deltaZ_zero_eq_zero_of_tendsto_im_weyl_zero (V : ℓ∞ℤ) (E : ℝ)
    (hP : Tendsto (fun ε : ℝ ↦ (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 0))
    (hM : Tendsto (fun ε : ℝ ↦
        (weylMMinus (shiftPotential (-1) V) ((E : ℂ) + (ε : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0))
    (hG : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ * (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im)
      (𝓝[>] 0) (𝓝 (rnDiag V (deltaZ 0) E)))
    (hbdd : ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0 : ℝ) δ,
      ‖greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0‖ ≤ M) :
    rnDiag V (deltaZ 0) E = 0 := by
  refine le_antisymm ?_ (rnDiag_nonneg V (deltaZ 0) E)
  by_contra hpos
  push Not at hpos
  obtain ⟨M0, hM0⟩ := hbdd
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := rnDiag V (deltaZ 0) E
  have hsum_lim : Tendsto (fun ε : ℝ ↦ ε +
      (weylMMinus (shiftPotential (-1) V) ((E : ℂ) + (ε : ℂ) * I)).im +
      (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.add hM).add hP
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG (η / 2) (by positivity)
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsum_lim
    (Real.pi * η / (4 * M ^ 2)) (by positivity)
  obtain ⟨ε, hε_mem, hε_norm⟩ := hM0 (min δ1 δ2) (lt_min hδ1 hδ2)
  have hε_pos : 0 < ε := hε_mem.1
  have hG_close := hball1 hε_pos (by
    simpa [Real.dist_eq, abs_of_pos hε_pos] using lt_of_lt_of_le hε_mem.2 (min_le_left _ _))
  have hS_close := hball2 hε_pos (by
    simpa [Real.dist_eq, abs_of_pos hε_pos] using lt_of_lt_of_le hε_mem.2 (min_le_right _ _))
  rw [Real.dist_eq] at hG_close hS_close
  have hG_lo : η / 2 < Real.pi⁻¹ * (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im := by
    have := (abs_lt.mp hG_close).1; linarith
  have hG_im_lo : Real.pi * η / 2 < (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im := by
    have := mul_lt_mul_of_pos_left hG_lo Real.pi_pos
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] at this
    linarith
  have hS_hi : ε + (weylMMinus (shiftPotential (-1) V) ((E : ℂ) + (ε : ℂ) * I)).im +
      (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im < Real.pi * η / (4 * M ^ 2) := by
    have := (abs_lt.mp hS_close).2; linarith
  have hnorm_le : ‖greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0‖ ≤ M :=
    hε_norm.trans (le_max_left _ _)
  have hratio := im_greensFn_zero_zero_div_norm_sq V E hε_pos
  have hG_ne : greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0 ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at hG_im_lo
    linarith [mul_pos Real.pi_pos hpos]
  have hsq_pos : 0 < ‖greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hG_ne)
  have hG_im_hi : (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im ≤
      M ^ 2 * (ε + (weylMMinus (shiftPotential (-1) V) ((E : ℂ) + (ε : ℂ) * I)).im +
        (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im) := by
    have hmul := (div_eq_iff hsq_pos.ne').mp hratio
    rw [hmul, mul_comm]
    have hsum_nn : 0 ≤ ε + (weylMMinus (shiftPotential (-1) V) ((E : ℂ) + (ε : ℂ) * I)).im +
        (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im := by
      have hGim_pos : 0 < (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im :=
        lt_trans (by positivity) hG_im_lo
      rw [← hratio]
      exact div_nonneg hGim_pos.le hsq_pos.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hsum_nn
  have hcontra : (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im < Real.pi * η / 4 :=
    lt_of_le_of_lt hG_im_hi (by
      have := mul_lt_mul_of_pos_left hS_hi (sq_pos_of_pos hM_pos)
      rwa [show M ^ 2 * (Real.pi * η / (4 * M ^ 2)) = Real.pi * η / 4 by
        field_simp [hM_pos.ne']] at this)
  linarith [mul_pos Real.pi_pos hpos]

private lemma tendsto_kotaniEps_zero : Tendsto kotaniEps atTop (𝓝 0) := by
  have h : kotaniEps = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := funext kotaniEps_def
  rw [h]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_kotaniEps_nhdsWithin : Tendsto kotaniEps atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_kotaniEps_zero
    (Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (kotaniEps_pos n))

private lemma countable_atoms_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Set.Countable {E : ℝ | μ {E} ≠ 0} := by
  have hunion : {E : ℝ | μ {E} ≠ 0} =
      ⋃ k : ℕ, {E : ℝ | (((k : ℕ) + 1 : ℝ≥0∞))⁻¹ ≤ μ {E}} := by
    ext E
    simp only [Set.mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hne
      have hpos : 0 < (μ {E}).toReal :=
        ENNReal.toReal_pos hne (measure_ne_top μ {E})
      obtain ⟨k, hk⟩ := exists_nat_gt (μ {E}).toReal⁻¹
      refine ⟨k, ?_⟩
      have hk1 : (μ {E}).toReal⁻¹ < (k : ℝ) + 1 := lt_trans hk (by linarith)
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ (μ {E}).toReal :=
        ((inv_lt_comm₀ hpos (by positivity)).mp hk1).le
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {E}),
        show (((k : ℕ) + 1 : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((k : ℝ) + 1)⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg k)
            zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]]
      exact ENNReal.ofReal_le_ofReal hinv
    · rintro ⟨k, hk⟩ h0
      rw [h0, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hk
      exact (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩) hk
  rw [hunion]
  refine Set.countable_iUnion fun k ↦ Set.Finite.countable ?_
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((μ univ).toReal * ((k : ℝ) + 1))
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hsum_le : ∑ E ∈ F, μ {E} ≤ μ univ := by
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    exact measure_mono (subset_univ _)
  have hsum_ge :
      (N : ℝ≥0∞) * (((k : ℕ) + 1 : ℝ≥0∞))⁻¹ ≤ ∑ E ∈ F, μ {E} := by
    calc (N : ℝ≥0∞) * (((k : ℕ) + 1 : ℝ≥0∞))⁻¹
        = ∑ _ ∈ F, (((k : ℕ) + 1 : ℝ≥0∞))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ E ∈ F, μ {E} := Finset.sum_le_sum fun E hE ↦ hFsub hE
  have hle_univ :
      (N : ℝ≥0∞) * (((k : ℕ) + 1 : ℝ≥0∞))⁻¹ ≤ μ univ := hsum_ge.trans hsum_le
  have hk_ne : ((k : ℕ) + 1 : ℝ≥0∞) ≠ 0 := by simp
  have hk_top : ((k : ℕ) + 1 : ℝ≥0∞) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
  have hle_mul : (N : ℝ≥0∞) ≤ μ univ * ((k : ℕ) + 1 : ℝ≥0∞) := by
    have := mul_le_mul_of_nonneg_right hle_univ (by positivity : (0 : ℝ≥0∞) ≤ (k : ℕ) + 1)
    rwa [mul_assoc, ENNReal.inv_mul_cancel hk_ne hk_top, mul_one] at this
  have hreal : (N : ℝ) ≤ (μ univ).toReal * ((k : ℝ) + 1) := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_ne_top μ univ) hk_top) hle_mul
    simpa [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top]
      using this
  linarith

private lemma tendsto_eps_mul_im_weylMPlus_atom (V : ℓ∞ℤ) (E : ℝ) :
    Tendsto (fun n : ℕ ↦
        kotaniEps n * (weylMPlus V ((E : ℂ) + (kotaniEps n : ℂ) * I)).im)
      atTop
      (𝓝 ((((rightHalfLineOp V).realSpectralPVM
        (isSelfAdjoint_rightHalfLineOp V)).diag e0Nat {E}).toReal)) := by
  let μ : Measure ℝ := ((rightHalfLineOp V).realSpectralPVM
    (isSelfAdjoint_rightHalfLineOp V)).diag e0Nat
  have hEq : ∀ n : ℕ, kotaniEps n * (weylMPlus V ((E : ℂ) + (kotaniEps n : ℂ) * I)).im =
      ∫ t : ℝ, (kotaniEps n) ^ 2 / ((t - E) ^ 2 + (kotaniEps n) ^ 2) ∂μ := fun n ↦ by
    rw [weylMPlus_def,
      im_inner_saResolvent_eq_poisson (isSelfAdjoint_rightHalfLineOp V) E (kotaniEps_pos n) e0Nat,
      ← integral_const_mul]
    congr 1; ext t; ring
  simp_rw [hEq]
  have hind : (μ {E}).toReal =
      ∫ t : ℝ, ({E} : Set ℝ).indicator (1 : ℝ → ℝ) t ∂μ := by
    rw [integral_indicator_one (measurableSet_singleton E)]; rfl
  rw [hind]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
    (integrable_const 1) ?_ ?_
  · intro n
    have he := kotaniEps_pos n
    exact (continuous_const.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
  · intro n
    have he := kotaniEps_pos n
    refine ae_of_all _ fun t ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  · refine ae_of_all _ fun t ↦ ?_
    by_cases ht : t = E
    · subst ht
      simp only [Set.indicator_of_mem (Set.mem_singleton t), Pi.one_apply, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (div_self (pow_ne_zero 2 (kotaniEps_pos n).ne')).symm
    · simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ht)]
      have hsub_pos : 0 < (t - E) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
      have hsq_lim : Tendsto (fun n ↦ (kotaniEps n) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_kotaniEps_zero.pow 2
      have hden_lim : Tendsto (fun n ↦ (t - E) ^ 2 + (kotaniEps n) ^ 2) atTop
          (𝓝 ((t - E) ^ 2 + 0)) := tendsto_const_nhds.add hsq_lim
      have hdiv : Tendsto (fun n ↦ (kotaniEps n) ^ 2 / ((t - E) ^ 2 + (kotaniEps n) ^ 2))
          atTop (𝓝 (0 / ((t - E) ^ 2 + 0))) :=
        (hsq_lim.div hden_lim (by linarith)).congr fun _ ↦ rfl
      simpa using hdiv

private lemma ae_tendsto_im_weylMPlus_zero_on_posLyapunov {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) :
    ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)ᶜ),
        Tendsto (fun ε : ℝ ↦ (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im)
          (𝓝[>] 0) (𝓝 0) := by
  let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let μE : Measure ℝ := volume.restrict (zeroLyapunovSet α v)ᶜ
  let f : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (weylMPlus (qpPotential α v p.1) ((p.2 : ℂ) + (kotaniEps n : ℂ) * I)).im
  have hf_cont : ∀ n : ℕ, Continuous (f n) := fun n ↦
    Complex.continuous_im.comp (continuous_weylMPlus_eps hv α n)
  let atomFun : ℝ × ℝ → ℝ := fun p ↦
    (((rightHalfLineOp (qpPotential α v p.1)).realSpectralPVM
      (isSelfAdjoint_rightHalfLineOp (qpPotential α v p.1))).diag e0Nat {p.2}).toReal
  have hatom_meas : Measurable atomFun :=
    measurable_of_tendsto_metrizable
      (fun n ↦ ((continuous_const (y := kotaniEps n)).mul (hf_cont n)).measurable)
      (tendsto_pi_nhds.mpr fun p ↦ tendsto_eps_mul_im_weylMPlus_atom (qpPotential α v p.1) p.2)
  have hatom_ae_x : ∀ x : ℝ, ∀ᵐ E ∂μE, atomFun (x, E) = 0 := fun x ↦ by
    refine ae_restrict_of_ae ?_
    have hzero : volume {E : ℝ | ((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
        (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat {E} ≠ 0} = 0 :=
      (countable_atoms_of_isFiniteMeasure _).measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun E hE ↦ ?_) hzero
    intro h0
    apply hE
    dsimp only [atomFun]
    rw [h0, ENNReal.toReal_zero]
  have hatom_ae_E : ∀ᵐ E ∂μE, ∀ᵐ x ∂μx, atomFun (x, E) = 0 :=
    (Measure.ae_ae_comm (μ := μx) (ν := μE) (p := fun x E ↦ atomFun (x, E) = 0)
      (measurableSet_eq_fun hatom_meas measurable_const)).mp (ae_of_all _ hatom_ae_x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | Tendsto (fun n ↦ f n p) atTop (𝓝 0)}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {p : ℝ × ℝ | |f n p| ≤ ((k : ℝ) + 1)⁻¹} := by
      ext p
      simp only [S, Set.mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq,
        sub_zero]
      constructor
      · intro h k
        obtain ⟨N, hN⟩ := h ((k : ℝ) + 1)⁻¹ (by positivity)
        exact ⟨N, fun n hn ↦ (hN n hn).le⟩
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
        obtain ⟨N, hN⟩ := h k
        refine ⟨N, fun n hn ↦ (hN n hn).trans_lt ?_⟩
        exact (inv_lt_comm₀ (by positivity) hε).mpr (lt_trans hk (by linarith))
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        (isClosed_le (continuous_abs.comp (hf_cont n)) continuous_const).measurableSet
  have hS_ae_E : ∀ᵐ E ∂μE, ∀ᵐ x ∂μx, (x, E) ∈ S := by
    filter_upwards [hatom_ae_E, ae_restrict_mem (measurableSet_zeroLyapunovSet hv α).compl] with
      E hE_atom hE_pos_mem
    set L : ℝ := TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0
    have hL_pos : 0 < L := by
      have hge : 0 ≤ L := TransferCocycle.qpLyapunov_nonneg _ _
      exact lt_of_le_of_ne hge (Ne.symm hE_pos_mem)
    have hv_cont_real : Continuous (fun y : ℝ ↦ (v (y : ℂ)).re) :=
      Complex.continuous_re.comp (((isAnalyticPotential_iff.mp hv).2.1.continuousOn).comp_continuous
        Complex.continuous_ofReal fun y ↦ by simp [(isAnalyticPotential_iff.mp hv).1])
    have hv_per_real : Function.Periodic (fun y : ℝ ↦ (v (y : ℂ)).re) 1 := fun y ↦ by
      have h1 := (isAnalyticPotential_iff.mp hv).2.2.1 (y : ℂ)
        (by simp [(isAnalyticPotential_iff.mp hv).1])
      simp only [Complex.ofReal_add, Complex.ofReal_one, h1]
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hv_cont_real).isBounded
      |>.subset_closedBall (0 : ℝ)
    let C : ℝ := 2 * (|E| + B + 1) + 2
    have hC_pos : 0 < C := by
      have hB_nn : 0 ≤ B := by
        have h0 : (v (0 : ℂ)).re ∈ Metric.closedBall (0 : ℝ) B :=
          hB ⟨(0 : ℝ), ⟨le_refl 0, zero_le_one⟩, rfl⟩
        exact (norm_nonneg _).trans (mem_closedBall_zero_iff.mp h0)
      dsimp only [C]; positivity
    have hM_le : ∀ y : ℝ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (realQpTransfer v E y)‖ ≤ C := fun y ↦ by
      have hv_le : |(v (y : ℂ)).re| ≤ B := by
        have hfrac : Int.fract y ∈ Icc (0 : ℝ) 1 :=
          ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
        have hv_eq : (v (y : ℂ)).re = (v ((Int.fract y : ℝ) : ℂ)).re := by
          have hy : y = Int.fract y + (⌊y⌋ : ℤ) * (1 : ℝ) := by
            simp [Int.fract_add_floor]
          nth_rw 1 [hy]
          exact hv_per_real.int_mul ⌊y⌋ (Int.fract y)
        rw [hv_eq]
        have hmem : (v ((Int.fract y : ℝ) : ℂ)).re ∈ Metric.closedBall (0 : ℝ) B :=
          hB ⟨Int.fract y, hfrac, rfl⟩
        simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hmem
      refine ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun u ↦ ?_
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (realQpTransfer v E y) u‖ ^ 2 ≤
          (C * ‖u‖) ^ 2 := by
        rw [norm_sq_vec2, mul_pow, norm_sq_vec2]
        simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, realQpTransfer,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, neg_mul, one_mul, zero_mul, add_zero]
        have ha : |E - (v (y : ℂ)).re| ≤ |E| + B :=
          (abs_sub _ _).trans (add_le_add_right hv_le _)
        have hsq1 : ((E - (v (y : ℂ)).re) * u 0 + -(u 1)) ^ 2 ≤
            2 * ((|E| + B) ^ 2 * u 0 ^ 2 + u 1 ^ 2) := by
          have h1 : (E - (v (y : ℂ)).re) ^ 2 ≤ (|E| + B) ^ 2 := by
            rw [← sq_abs (E - (v (y : ℂ)).re)]
            exact pow_le_pow_left₀ (abs_nonneg _) ha 2
          nlinarith [sq_nonneg ((E - (v (y : ℂ)).re) * u 0 + u 1), sq_nonneg (u 0)]
        have hC_sq : 2 * (|E| + B) ^ 2 + 1 ≤ C ^ 2 ∧ 2 ≤ C ^ 2 := by
          have hB_nn : 0 ≤ B := (abs_nonneg _).trans hv_le
          dsimp only [C]; constructor <;> nlinarith [abs_nonneg E]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg hC_pos.le (norm_nonneg _))] at h
    filter_upwards [ae_tendsto_log_norm_realQpIterate hα hv E, hE_atom] with x hx_lim hx_atom
    obtain ⟨w, hw_norm, K, hK, hdec⟩ := exists_exp_decaying_vec_sl2
      (fun k ↦ realQpTransfer v E ((x + α) + (k : ℝ) * α))
      (fun k ↦ det_realQpTransfer v E _)
      hC_pos (fun k ↦ hM_le _)
      (fun n ↦ realQpIterate α v E n (x + α)) rfl (fun _ ↦ rfl) hL_pos hx_lim
    have hatom_zero : ((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
        (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat {E} = 0 := by
      have hne_top := measure_ne_top
        (((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
          (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat) {E}
      exact (ENNReal.toReal_eq_zero_iff _).mp hx_atom |>.resolve_right hne_top
    have hm_lim := tendsto_im_weylMPlus_zero_of_exp_decay hv x E
      ⟨w, hw_norm, K, L / 4, hK, by positivity, hdec⟩ hatom_zero
    exact hm_lim.comp tendsto_kotaniEps_nhdsWithin
  have hS_ae_x : ∀ᵐ x ∂μx, ∀ᵐ E ∂μE, (x, E) ∈ S :=
    (Measure.ae_ae_comm (μ := μx) (ν := μE) hS_meas).mpr hS_ae_E
  filter_upwards [hS_ae_x] with x hx
  have hpoiss := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (ae_tendsto_poissonIntegral_rnDeriv
      (((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
        (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat))
  filter_upwards [hx, hpoiss] with E hE_seq hE_poiss
  have hfull :
      Tendsto (fun ε : ℝ ↦ (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi * ((((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
          (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat).rnDeriv
            volume E).toReal)) := by
    have h1 := hE_poiss.const_mul Real.pi
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [weylMPlus_def,
      im_inner_saResolvent_eq_poisson (isSelfAdjoint_rightHalfLineOp (qpPotential α v x)) E
        (Set.mem_Ioi.mp hε) e0Nat,
      ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  have hval0 : Real.pi * ((((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
      (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat).rnDeriv
        volume E).toReal = 0 :=
    tendsto_nhds_unique (hfull.comp tendsto_kotaniEps_nhdsWithin) hE_seq
  rwa [hval0] at hfull

private lemma ishiiPastur_ae_rnDeriv_zero_site0 {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) :
    ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)ᶜ),
        rnDiag (qpPotential α v x) (deltaZ 0) E = 0 := by
  have hZ_neg : zeroLyapunovSet (-α) v = zeroLyapunovSet α v := by
    ext E
    simp only [mem_zeroLyapunovSet,
      complexifiedLyapunov_qpSchrodinger_neg_alpha hv α (E : ℂ)]
  have hplus := ae_tendsto_im_weylMPlus_zero_on_posLyapunov hα hv
  have hminus := ae_tendsto_im_weylMPlus_zero_on_posLyapunov hα.neg hv
  rw [hZ_neg] at hminus
  filter_upwards [hplus, hminus] with x hxP hxM
  have hG_lim := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (ae_tendsto_im_greensMatrix (qpPotential α v x) 0)
  have hG_bdd := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (ae_liminf_norm_inner_saResolvent_lt_top
      (isSelfAdjoint_discreteSchrodinger (qpPotential α v x)) (deltaZ 0))
  filter_upwards [hxP, hxM, hG_lim, hG_bdd] with E hEP hEM hEG hEbdd
  have hEM' : Tendsto (fun ε : ℝ ↦
      (weylMMinus (shiftPotential (-1) (qpPotential α v x)) ((E : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    refine hEM.congr fun ε ↦ ?_
    rw [weylMMinus_eq_weylMPlus_rev]
    congr 2
    ext n
    rw [revPotential_apply, shiftPotential_apply, qpPotential_apply hv, qpPotential_apply hv]
    congr 2; push_cast; ring
  have hEbdd' : ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0 : ℝ) δ,
      ‖greensFn (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I) 0 0‖ ≤ M := by
    simpa only [greensFn_def] using hEbdd
  exact rnDiag_deltaZ_zero_eq_zero_of_tendsto_im_weyl_zero (qpPotential α v x) E hEP hEM'
    (hEG 1 1) hEbdd'

private lemma isAnalyticPotential_shift {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (s : ℝ) :
    IsAnalyticPotential δ₀ (fun z ↦ v (z + (s : ℂ))) := by
  obtain ⟨hδ₀, hdiff, hper, hreal⟩ := isAnalyticPotential_iff.mp hv
  rw [isAnalyticPotential_iff]
  refine ⟨hδ₀, ?_, fun z hz ↦ by
      simpa [add_right_comm] using hper (z + (s : ℂ))
        (by simpa [Complex.add_im, Complex.ofReal_im] using hz),
    fun x ↦ by simpa [Complex.ofReal_add] using hreal (x + s)⟩
  refine hdiff.comp (differentiableOn_id.add (differentiableOn_const _)) fun z hz ↦ ?_
  simpa [Complex.add_im, Complex.ofReal_im] using hz

private lemma zeroLyapunovSet_shift {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (s : ℝ) :
    zeroLyapunovSet α (fun z ↦ v (z + (s : ℂ))) = zeroLyapunovSet α v := by
  ext E
  simp only [mem_zeroLyapunovSet]
  suffices h : TransferCocycle.complexifiedLyapunov α
      (qpSchrodingerCocycle (E : ℂ) (fun z ↦ v (z + (s : ℂ)))) 0 =
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 by
    rw [h]
  set A1 := TransferCocycle.complexifiedSlice
    (qpSchrodingerCocycle (E : ℂ) (fun z ↦ v (z + (s : ℂ)))) 0
  set A2 := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0
  have hA1_cont : Continuous A1 :=
    (isAnalyticCocycle_qpSchrodingerCocycle
      (isAnalyticPotential_shift hv s) (E : ℂ)).continuous_complexifiedSlice
      (by simp [(isAnalyticPotential_iff.mp hv).1])
  have hA2_cont : Continuous A2 :=
    (isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ)).continuous_complexifiedSlice
      (by simp [(isAnalyticPotential_iff.mp hv).1])
  have hA1_eq : ∀ x : ℝ, A1 x = A2 (x + s) := fun x ↦ by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A1, A2, coe_qpSchrodingerCocycle, Complex.ofReal_add]
  have hit_eq : ∀ (n : ℕ) (x : ℝ),
      TransferCocycle.qpIterate α A1 (n : ℤ) x =
        TransferCocycle.qpIterate α A2 (n : ℤ) (x + s) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast,
        ih x, hA1_eq, show x + (k : ℝ) * α + s = x + s + (k : ℝ) * α by ring]
  have hper2 : Function.Periodic A2 1 := fun x ↦ by
    apply Subtype.ext
    ext i j
    have hp := (isAnalyticPotential_iff.mp hv).2.2.1 (x : ℂ)
      (by simp [(isAnalyticPotential_iff.mp hv).1])
    fin_cases i <;> fin_cases j <;>
      simp [A2, coe_qpSchrodingerCocycle, Complex.ofReal_add, Complex.ofReal_one, hp]
  have hper1 : Function.Periodic A1 1 := fun x ↦ by
    rw [hA1_eq, hA1_eq, add_right_comm, hper2]
  have hper_it : ∀ n : ℕ, Function.Periodic
      (fun x : ℝ ↦
        Real.log ‖(TransferCocycle.qpIterate α A2 (n : ℤ) x : Mat2ℂ)‖) 1 := by
    intro n x
    have hp : ∀ k : ℕ, Function.Periodic (TransferCocycle.qpIterate α A2 (k : ℤ)) 1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ j ih =>
        intro y
        rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast, ih y,
          show y + 1 + (j : ℝ) * α = (y + (j : ℝ) * α) + 1 by ring, hper2]
    simp only [hp n x]
  have hlim1 : Tendsto (fun n : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A1 (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ))
      atTop (𝓝 (TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle (E : ℂ) (fun z ↦ v (z + (s : ℂ)))) 0)) := by
    simpa [TransferCocycle.complexifiedLyapunov_apply] using
      TransferCocycle.tendsto_qpLyapunov α hA1_cont hper1
  have hlim2 : Tendsto (fun n : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A2 (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ))
      atTop
      (𝓝 (TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0)) := by
    simpa [TransferCocycle.complexifiedLyapunov_apply] using
      TransferCocycle.tendsto_qpLyapunov α hA2_cont hper2
  have hseq_eq : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A1 (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ) =
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A2 (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ) := by
    intro n
    congr 1
    simp_rw [hit_eq n]
    exact intervalIntegral_periodic_add_eq (hper_it n) s
  simp_rw [hseq_eq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Almost-everywhere Ishii–Pastur theorem**: for irrational `α` and analytic `1`-periodic `v`,
for a.e. phase `x ∈ (0, 1]` and a.e. energy `E ∈ (zeroLyapunovSet α v)ᶜ`, both cyclic
diagonal spectral densities `rnDiag (qpPotential α v x) (deltaZ 0) E` and
`rnDiag (qpPotential α v x) (deltaZ 1) E` vanish. -/
theorem ishiiPastur_ae_rnDeriv_zero {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) :
    ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)ᶜ),
        rnDiag (qpPotential α v x) (deltaZ 0) E = 0 ∧
        rnDiag (qpPotential α v x) (deltaZ 1) E = 0 := by
  have h0 := ishiiPastur_ae_rnDeriv_zero_site0 hα hv
  have h1 := ishiiPastur_ae_rnDeriv_zero_site0 hα (isAnalyticPotential_shift hv α)
  rw [zeroLyapunovSet_shift hv α] at h1
  filter_upwards [h0, h1] with x hx0 hx1
  have hshift := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (rnDiag_shiftPotential_ae_eq (qpPotential α v x) 1 0)
  filter_upwards [hx0, hx1, hshift] with E hE0 hE1 hEs
  refine ⟨hE0, ?_⟩
  have hEs' : rnDiag (qpPotential α v x) (deltaZ 1) E =
      rnDiag (shiftPotential 1 (qpPotential α v x)) (deltaZ 0) E := by
    simpa using hEs.symm
  rw [hEs']
  have hpot : shiftPotential 1 (qpPotential α v x) =
      qpPotential α (fun z ↦ v (z + (α : ℂ))) x := by
    ext n
    rw [shiftPotential_apply, qpPotential_apply hv,
      qpPotential_apply (isAnalyticPotential_shift hv α)]
    congr 2; push_cast; ring
  rwa [hpot]

end AlmostEverywhereIshiiPastur

end Dynamics
