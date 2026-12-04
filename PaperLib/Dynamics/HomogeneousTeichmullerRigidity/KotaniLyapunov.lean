module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.WeylMatrix

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Kotani Complexified Lyapunov Identities for Analytic Quasiperiodic Operators

This module establishes the symmetries, phase/energy regularity, and exact complexified Lyapunov
identities for analytic one-frequency quasiperiodic Schrödinger operators:
1. Phase-shift and reflection symmetries for `qpPotential` and `weylMMinus`.
2. Joint upper-half-plane and phase continuity of the half-line resolvents, Weyl $m$-functions,
   and their energy derivatives.
3. Frequency-reflection symmetry $L(-\alpha, z) = L(\alpha, z)$.
4. Diagonalization of the transfer cocycle by the Weyl frame for $\mathrm{Im}\, z > 0$,
   yielding $L(\alpha, E + i\varepsilon) = -\int_0^1 \log |m_+(E + i\varepsilon; V_x)|\, dx$ and
   the imaginary-part integral identities for $m_\pm$.

## Main declarations

- `Dynamics.shiftPotential_qpPotential`, `Dynamics.revPotential_qpPotential`,
  `Dynamics.weylMMinus_qpPotential`: lattice-shift and reflection symmetries.
- `Dynamics.addOrderOf_coe_eq_zero_of_irrational`: irrational rotation has additive order `0`.
- `Dynamics.complexifiedLyapunov_qpSchrodinger_neg_alpha`: $L(-\alpha, z) = L(\alpha, z)$.
- `Dynamics.complexifiedLyapunov_eq_neg_integral_log_weylMPlus`:
  $L(\alpha, E + i\varepsilon) = -\int_0^1 \log \|m_+(E + i\varepsilon; V_x)\|\, dx$.
- `Dynamics.complexifiedLyapunov_eq_half_integral_log_im_weylMPlus`,
  `Dynamics.complexifiedLyapunov_eq_half_integral_log_im_weylMMinus`:
  $L(\alpha, E + i\varepsilon) =
    \frac{1}{2} \int_0^1 \log(1 + \varepsilon / \mathrm{Im}\, m_\pm)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex PaperLib.Dynamics
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Dynamics

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℕ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

/-! ### 1. Potential Symmetries, Half-Line Continuity, and Kronecker–Weyl Averages -/

section SymmetriesAndContinuity

/-- Lattice shift of `qpPotential α v x` equals phase shift by `k * α`. -/
theorem shiftPotential_qpPotential {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) (k : ℤ) :
    shiftPotential k (qpPotential α v x) = qpPotential α v (x + (k : ℝ) * α) := by
  ext n
  simp only [shiftPotential_apply, qpPotential_apply hv]
  congr 2
  push_cast
  ring

/-- Reversal of `qpPotential α v x` around `(0, 1)` equals `qpPotential (-α) v (x + α)`. -/
theorem revPotential_qpPotential {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) :
    revPotential (qpPotential α v x) = qpPotential (-α) v (x + α) := by
  ext n
  simp only [revPotential_apply, qpPotential_apply hv]
  congr 2
  push_cast
  ring

/-- Left Weyl $m$-function equals right Weyl $m$-function with reversed frequency `-α`. -/
theorem weylMMinus_qpPotential {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) (z : ℂ) :
    weylMMinus (qpPotential α v x) z = weylMPlus (qpPotential (-α) v (x + α)) z := by
  rw [weylMMinus_eq_weylMPlus_rev, revPotential_qpPotential hv]

/-- Translation invariance of the `[0, 1]` interval integral for `1`-periodic functions. -/
theorem intervalIntegral_periodic_add_eq {f : ℝ → ℝ} (hf : Function.Periodic f 1) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, f (x + c) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right f c]
  simpa [zero_add, add_comm] using hf.intervalIntegral_add_eq c 0

private lemma norm_rightHalfLineOp_sub_le (V W : ℓ∞ℤ) :
    ‖rightHalfLineOp V - rightHalfLineOp W‖ ≤ ‖V - W‖ := by
  have hdiff : rightHalfLineOp V - rightHalfLineOp W =
      JacobiOperator.halfLineJacobi 0 (shiftPotential 1 (V - W)) := by
    ext ψ k
    cases k with
    | zero =>
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
        rightHalfLineOp_apply_zero, JacobiOperator.halfLineJacobi_apply_zero,
        shiftPotential_apply, zero_add]
      simp only [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add,
        Complex.ofReal_sub]
      ring
    | succ k =>
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
        rightHalfLineOp_apply_succ, JacobiOperator.halfLineJacobi_apply_succ,
        shiftPotential_apply]
      have hk : ((k + 1 : ℕ) : ℤ) + 1 = (k + 2 : ℤ) := by push_cast; ring
      rw [hk]
      simp only [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
        Complex.ofReal_sub]
      ring
  rw [hdiff]
  calc ‖JacobiOperator.halfLineJacobi 0 (shiftPotential 1 (V - W))‖
      ≤ ‖JacobiOperator.jacobiOperator 0 (shiftPotential 1 (V - W))‖ :=
        JacobiOperator.norm_halfLineJacobi_le 0 _
    _ ≤ ‖shiftPotential 1 (V - W)‖ + 2 * ‖(0 : ℓ∞ℤ)‖ :=
        JacobiOperator.norm_jacobiOperator_le 0 _
    _ = ‖V - W‖ := by rw [norm_zero, mul_zero, add_zero, norm_shiftPotential]

/-- Joint continuity of the right half-line resolvent in `(z, x) ∈ ℂ_+ × ℝ`. -/
theorem continuousOn_saResolvent_rightHalfLineOp {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    ContinuousOn
      (fun p : ℂ × ℝ ↦ saResolvent (rightHalfLineOp (qpPotential α v p.2)) p.1)
      ({z : ℂ | 0 < z.im} ×ˢ univ) := by
  have hopen : IsOpen ({z : ℂ | 0 < z.im} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt continuous_const Complex.continuous_im).prod isOpen_univ
  rw [hopen.continuousOn_iff]
  rintro ⟨z₀, x₀⟩ ⟨hz₀, _⟩
  simp only [Set.mem_ofPred_eq] at hz₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r : ℝ := z₀.im / 2
  have hr : 0 < r := half_pos hz₀
  have hη : 0 < ε * r * z₀.im / 2 := by positivity
  obtain ⟨δx, hδx, hpot⟩ :=
    Metric.continuous_iff.mp (continuous_qpPotential hv α) x₀ (ε * r ^ 2 / 2) (by positivity)
  refine ⟨min (min r (ε * r * z₀.im / 2)) δx,
    lt_min (lt_min hr hη) hδx, fun ⟨z, x⟩ hp ↦ ?_⟩
  have hz_dist : dist z z₀ < min r (ε * r * z₀.im / 2) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hx_dist : dist x x₀ < δx :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have hz_im : r < z.im := by
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have h2 : ‖z - z₀‖ < r := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hz_dist (min_le_left _ _)
    have h3 := (abs_lt.mp (h1.trans_lt h2)).1
    dsimp only [r] at h3 ⊢
    linarith
  have hz_pos : 0 < z.im := hr.trans hz_im
  have hz_ne : z.im ≠ 0 := hz_pos.ne'
  have hz₀_ne : z₀.im ≠ 0 := hz₀.ne'
  have hRz : ‖saResolvent (rightHalfLineOp (qpPotential α v x)) z‖ ≤ r⁻¹ :=
    (norm_saResolvent_le (isSelfAdjoint_rightHalfLineOp _) hz_ne).trans
      (by rw [abs_of_pos hz_pos]; exact inv_anti₀ hr hz_im.le)
  have hRz0 : ‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z‖ ≤ r⁻¹ :=
    (norm_saResolvent_le (isSelfAdjoint_rightHalfLineOp _) hz_ne).trans
      (by rw [abs_of_pos hz_pos]; exact inv_anti₀ hr hz_im.le)
  have hRz₀ : ‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀‖ ≤ z₀.im⁻¹ := by
    simpa [abs_of_pos hz₀] using norm_saResolvent_le (isSelfAdjoint_rightHalfLineOp _) hz₀_ne
  have hterm1 : ‖saResolvent (rightHalfLineOp (qpPotential α v x)) z -
      saResolvent (rightHalfLineOp (qpPotential α v x₀)) z‖ < ε / 2 := by
    rw [saResolvent_sub_saResolvent_op (isSelfAdjoint_rightHalfLineOp _)
      (isSelfAdjoint_rightHalfLineOp _) hz_ne]
    have hdiff_op : ‖rightHalfLineOp (qpPotential α v x₀) - rightHalfLineOp (qpPotential α v x)‖ <
        ε * r ^ 2 / 2 :=
      (norm_rightHalfLineOp_sub_le _ _).trans_lt (by
        rw [norm_sub_rev]; simpa [dist_eq_norm] using hpot x hx_dist)
    set Rx := saResolvent (rightHalfLineOp (qpPotential α v x)) z
    set Rx₀ := saResolvent (rightHalfLineOp (qpPotential α v x₀)) z
    set D := rightHalfLineOp (qpPotential α v x₀) - rightHalfLineOp (qpPotential α v x)
    calc ‖Rx * D * Rx₀‖
        ≤ ‖Rx‖ * ‖D‖ * ‖Rx₀‖ :=
          (ContinuousLinearMap.opNorm_comp_le (Rx * D) Rx₀).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le Rx D) (norm_nonneg Rx₀))
      _ ≤ r⁻¹ * ‖D‖ * r⁻¹ := by gcongr
      _ < r⁻¹ * (ε * r ^ 2 / 2) * r⁻¹ := by gcongr
      _ = ε / 2 := by field_simp [hr.ne']
  have hterm2 : ‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z -
      saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀‖ < ε / 2 := by
    rw [saResolvent_sub_saResolvent (isSelfAdjoint_rightHalfLineOp _) hz_ne hz₀_ne, norm_smul]
    have hz_lt : ‖z - z₀‖ < ε * r * z₀.im / 2 := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hz_dist (min_le_right _ _)
    calc ‖z - z₀‖ * ‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z *
            saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀‖
        ≤ ‖z - z₀‖ * (‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z‖ *
            ‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖z - z₀‖ * (r⁻¹ * z₀.im⁻¹) := by gcongr
      _ < (ε * r * z₀.im / 2) * (r⁻¹ * z₀.im⁻¹) := by gcongr
      _ = ε / 2 := by field_simp [hr.ne', hz₀.ne']
  rw [dist_eq_norm]
  calc ‖saResolvent (rightHalfLineOp (qpPotential α v x)) z -
          saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀‖
      = ‖(saResolvent (rightHalfLineOp (qpPotential α v x)) z -
            saResolvent (rightHalfLineOp (qpPotential α v x₀)) z) +
          (saResolvent (rightHalfLineOp (qpPotential α v x₀)) z -
            saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀)‖ := by abel_nf
    _ ≤ ‖saResolvent (rightHalfLineOp (qpPotential α v x)) z -
            saResolvent (rightHalfLineOp (qpPotential α v x₀)) z‖ +
        ‖saResolvent (rightHalfLineOp (qpPotential α v x₀)) z -
            saResolvent (rightHalfLineOp (qpPotential α v x₀)) z₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Joint continuity of the right Weyl $m$-function in `(z, x) ∈ ℂ_+ × ℝ`. -/
theorem continuousOn_weylMPlus_qp {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ weylMPlus (qpPotential α v p.2) p.1)
      ({z : ℂ | 0 < z.im} ×ˢ univ) := by
  let L : (ℓ²ℕ →L[ℂ] ℓ²ℕ) →L[ℂ] ℂ :=
    (innerSL ℂ e0Nat).comp (ContinuousLinearMap.apply ℂ ℓ²ℕ e0Nat)
  exact L.continuous.comp_continuousOn (continuousOn_saResolvent_rightHalfLineOp hv α)

/-- Joint continuity of the left Weyl $m$-function in `(z, x) ∈ ℂ_+ × ℝ`. -/
theorem continuousOn_weylMMinus_qp {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ weylMMinus (qpPotential α v p.2) p.1)
      ({z : ℂ | 0 < z.im} ×ˢ univ) := by
  have hcomp : ContinuousOn (fun p : ℂ × ℝ ↦ (p.1, p.2 + α))
      ({z : ℂ | 0 < z.im} ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
  have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (p.1, p.2 + α))
      ({z : ℂ | 0 < z.im} ×ˢ univ) ({z : ℂ | 0 < z.im} ×ˢ univ) := fun _ hp ↦ ⟨hp.1, trivial⟩
  exact ((continuousOn_weylMPlus_qp hv (-α)).comp hcomp hmaps).congr fun p _ ↦
    weylMMinus_qpPotential hv α p.2 p.1

/-- Joint continuity of the energy derivative `∂_z m_+(z; V_x)` in `(z, x) ∈ ℂ_+ × ℝ`. -/
theorem continuousOn_deriv_weylMPlus_qp {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ deriv (weylMPlus (qpPotential α v p.2)) p.1)
      ({z : ℂ | 0 < z.im} ×ˢ univ) := by
  let L : (ℓ²ℕ →L[ℂ] ℓ²ℕ) →L[ℂ] ℂ :=
    (innerSL ℂ e0Nat).comp (ContinuousLinearMap.apply ℂ ℓ²ℕ e0Nat)
  have hsq : ContinuousOn
      (fun p : ℂ × ℝ ↦
        saResolvent (rightHalfLineOp (qpPotential α v p.2)) p.1 *
          saResolvent (rightHalfLineOp (qpPotential α v p.2)) p.1)
      ({z : ℂ | 0 < z.im} ×ˢ univ) :=
    (continuousOn_saResolvent_rightHalfLineOp hv α).mul
      (continuousOn_saResolvent_rightHalfLineOp hv α)
  refine (L.continuous.comp_continuousOn hsq).congr fun p hp ↦ ?_
  have hz : p.1.im ≠ 0 := (Set.mem_ofPred_eq.mp hp.1).ne'
  exact (hasDerivAt_inner_saResolvent (isSelfAdjoint_rightHalfLineOp (qpPotential α v p.2))
    hz e0Nat e0Nat).deriv

/-- Continuity of `x ↦ m_+(z; V_x)` for fixed `Im z > 0`. -/
theorem continuous_weylMPlus_phase {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun x : ℝ ↦ weylMPlus (qpPotential α v x) z) := by
  have h : Continuous ((fun p : ℂ × ℝ ↦ weylMPlus (qpPotential α v p.2) p.1) ∘
      fun x : ℝ ↦ (z, x)) :=
    (continuousOn_weylMPlus_qp hv α).comp_continuous (f := fun x : ℝ ↦ (z, x))
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hz, trivial⟩
  exact h

/-- Continuity of `x ↦ m_-(z; V_x)` for fixed `Im z > 0`. -/
theorem continuous_weylMMinus_phase {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun x : ℝ ↦ weylMMinus (qpPotential α v x) z) := by
  have h : Continuous ((fun p : ℂ × ℝ ↦ weylMMinus (qpPotential α v p.2) p.1) ∘
      fun x : ℝ ↦ (z, x)) :=
    (continuousOn_weylMMinus_qp hv α).comp_continuous (f := fun x : ℝ ↦ (z, x))
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hz, trivial⟩
  exact h

/-- Continuity of `x ↦ ∂_z m_+(z; V_x)` for fixed `Im z > 0`. -/
theorem continuous_deriv_weylMPlus_phase {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun x : ℝ ↦ deriv (weylMPlus (qpPotential α v x)) z) := by
  have h : Continuous ((fun p : ℂ × ℝ ↦ deriv (weylMPlus (qpPotential α v p.2)) p.1) ∘
      fun x : ℝ ↦ (z, x)) :=
    (continuousOn_deriv_weylMPlus_qp hv α).comp_continuous (f := fun x : ℝ ↦ (z, x))
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hz, trivial⟩
  exact h

/-- `1`-periodicity of `x ↦ m_+(z; V_x)`. -/
theorem periodic_weylMPlus_phase {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (z : ℂ) :
    Function.Periodic (fun x : ℝ ↦ weylMPlus (qpPotential α v x) z) 1 := fun x ↦ by
  simpa using congrArg (fun V ↦ weylMPlus V z) (qpPotential_add_int hv α x 1)

/-- `1`-periodicity of `x ↦ m_-(z; V_x)`. -/
theorem periodic_weylMMinus_phase {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (z : ℂ) :
    Function.Periodic (fun x : ℝ ↦ weylMMinus (qpPotential α v x) z) 1 := fun x ↦ by
  simpa using congrArg (fun V ↦ weylMMinus V z) (qpPotential_add_int hv α x 1)

/-- `1`-periodicity of `x ↦ ∂_z m_+(z; V_x)`. -/
theorem periodic_deriv_weylMPlus_phase {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (z : ℂ) :
    Function.Periodic (fun x : ℝ ↦ deriv (weylMPlus (qpPotential α v x)) z) 1 := fun x ↦ by
  simpa using congrArg (fun V ↦ deriv (weylMPlus V) z) (qpPotential_add_int hv α x 1)

/-- An irrational rotation angle has additive order `0` in `AddCircle (1 : ℝ)`. -/
theorem addOrderOf_coe_eq_zero_of_irrational {α : ℝ} (hα : Irrational α) :
    addOrderOf (α : AddCircle (1 : ℝ)) = 0 := by
  by_contra hne
  have hzero : addOrderOf (α : AddCircle (1 : ℝ)) • (α : AddCircle (1 : ℝ)) = 0 :=
    addOrderOf_nsmul_eq_zero _
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  rw [zsmul_one, nsmul_eq_mul] at hk
  refine hα ⟨(k : ℚ) / (addOrderOf (α : AddCircle (1 : ℝ)) : ℚ), ?_⟩
  push_cast
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr hne)).mpr (by linarith)).symm

private lemma tendstoUniformly_cesaro_periodic {α : ℝ} (hα : Irrational α) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    TendstoUniformly
      (fun (n : ℕ) (x : ℝ) ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x + (k : ℝ) * α))
      (fun _ ↦ ∫ t in (0 : ℝ)..1, f t) atTop := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hrel : ∀ a b : ℝ,
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a b → f a = f b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨k, hk⟩ := hab
    have hba : b = a + (k : ℝ) * 1 := by
      have : (k : ℝ) * 1 = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hba, hf_per.int_mul k a]
  let gFun : AddCircle (1 : ℝ) → ℝ := Quotient.lift f hrel
  have hg_cont : Continuous gFun := continuous_quot_lift _ hf_cont
  let g : C(AddCircle (1 : ℝ), ℝ) := ⟨gFun, hg_cont⟩
  have hg_coe : ∀ x : ℝ, g (x : AddCircle (1 : ℝ)) = f x := fun _ ↦ rfl
  have hint : ∫ t, g t ∂(@AddCircle.haarAddCircle 1 _) = ∫ t in (0 : ℝ)..1, f t := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 g, zero_add]
    rfl
  have hunif := AddCircle.tendstoUniformly_cesaro_add_left
    (a := (α : AddCircle (1 : ℝ))) (addOrderOf_coe_eq_zero_of_irrational hα) g
  rw [hint] at hunif
  have hcomp : TendstoUniformly
      (fun (n : ℕ) (x : ℝ) ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        g ((x : AddCircle (1 : ℝ)) + k • (α : AddCircle (1 : ℝ))))
      (fun _ : ℝ ↦ ∫ t in (0 : ℝ)..1, f t) atTop :=
    hunif.comp (fun x : ℝ ↦ (x : AddCircle (1 : ℝ)))
  have hfun : (fun (n : ℕ) (x : ℝ) ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        g ((x : AddCircle (1 : ℝ)) + k • (α : AddCircle (1 : ℝ)))) =
      fun (n : ℕ) (x : ℝ) ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x + (k : ℝ) * α) := by
    funext n x
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpt : (x : AddCircle (1 : ℝ)) + k • (α : AddCircle (1 : ℝ)) =
        ((x + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add, nsmul_eq_mul]
    rw [hpt, hg_coe]
  rwa [hfun] at hcomp

end SymmetriesAndContinuity

/-! ### 2. Frequency Reflection Symmetry and Complexified Lyapunov Diagonalization -/

section LyapunovDiagonalization

private def swapMat : Mat2ℂ := !![(0 : ℂ), 1; 1, 0]

private lemma l2_opNorm_swap_conj (M : Mat2ℂ) : ‖swapMat * M * swapMat‖ = ‖M‖ := by
  have hU : swapMatᴴ * swapMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_self : swapMatᴴ = swapMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapMat]
  have hleft : ∀ A : Mat2ℂ, ‖swapMat * A‖ = ‖A‖ := fun A ↦ by
    have hsq : ‖swapMat * A‖ * ‖swapMat * A‖ = ‖A‖ * ‖A‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc swapMatᴴ swapMat A,
        hU, Matrix.one_mul]
    nlinarith [norm_nonneg (swapMat * A), norm_nonneg A]
  have hright : ∀ A : Mat2ℂ, ‖A * swapMat‖ = ‖A‖ := fun A ↦ by
    rw [← Matrix.l2_opNorm_conjTranspose (A * swapMat), Matrix.conjTranspose_mul, hU_self,
      hleft, Matrix.l2_opNorm_conjTranspose]
  rw [hright, hleft]

private lemma swap_conj_qpSchrodingerCocycle_inv (z : ℂ) (v : ℂ → ℂ) (w : ℂ) :
    swapMat * (((qpSchrodingerCocycle z v w)⁻¹ : SL2ℂ) : Mat2ℂ) * swapMat =
      (qpSchrodingerCocycle z v w : Mat2ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma swap_conj_qpIterate_neg_alpha (α : ℝ) (z : ℂ) (v : ℂ → ℂ) (N : ℕ) (x : ℝ) :
    let A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle z v) 0
    swapMat * (((TransferCocycle.qpIterate (-α) A ((N + 1 : ℕ) : ℤ) x)⁻¹ : SL2ℂ) : Mat2ℂ) *
        swapMat =
      (TransferCocycle.qpIterate α A ((N + 1 : ℕ) : ℤ) (x - (N : ℝ) * α) : Mat2ℂ) := by
  intro A
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one,
      TransferCocycle.qpIterate_one, A, TransferCocycle.complexifiedSlice_zero_apply]
    exact swap_conj_qpSchrodingerCocycle_inv z v x
  | succ N ih =>
    have hmul :
        (((TransferCocycle.qpIterate (-α) A ((N + 2 : ℕ) : ℤ) x)⁻¹ : SL2ℂ) : Mat2ℂ) =
          (((TransferCocycle.qpIterate (-α) A ((N + 1 : ℕ) : ℤ) x)⁻¹ : SL2ℂ) : Mat2ℂ) *
            (((A (x + ((N + 1 : ℕ) : ℝ) * (-α)))⁻¹ : SL2ℂ) : Mat2ℂ) := by
      rw [show ((N + 2 : ℕ) : ℤ) = ((N + 1 + 1 : ℕ) : ℤ) by rfl,
        TransferCocycle.qpIterate_succ_natCast, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]
    have hswap2 : swapMat * swapMat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hrhs :
        (TransferCocycle.qpIterate α A ((N + 2 : ℕ) : ℤ) (x - ((N + 1 : ℕ) : ℝ) * α) : Mat2ℂ) =
          (TransferCocycle.qpIterate α A ((N + 1 : ℕ) : ℤ) (x - (N : ℝ) * α) : Mat2ℂ) *
            (A (x - ((N + 1 : ℕ) : ℝ) * α) : Mat2ℂ) := by
      have hadd := TransferCocycle.qpIterate_add α A ((N + 1 : ℕ) : ℤ) 1
        (x - ((N + 1 : ℕ) : ℝ) * α)
      have harg : x - ((N + 1 : ℕ) : ℝ) * α + ((1 : ℤ) : ℝ) * α = x - (N : ℝ) * α := by
        push_cast; ring
      rw [show ((N + 1 : ℕ) : ℤ) + 1 = ((N + 2 : ℕ) : ℤ) by omega, harg,
        TransferCocycle.qpIterate_one] at hadd
      rw [hadd, Matrix.SpecialLinearGroup.coe_mul]
    rw [hmul, hrhs]
    have hstep :
        swapMat * (((A (x + ((N + 1 : ℕ) : ℝ) * (-α)))⁻¹ : SL2ℂ) : Mat2ℂ) * swapMat =
          (A (x - ((N + 1 : ℕ) : ℝ) * α) : Mat2ℂ) := by
      have harg : x + ((N + 1 : ℕ) : ℝ) * (-α) = x - ((N + 1 : ℕ) : ℝ) * α := by ring
      rw [harg]
      exact swap_conj_qpSchrodingerCocycle_inv z v _
    calc swapMat *
            ((((TransferCocycle.qpIterate (-α) A ((N + 1 : ℕ) : ℤ) x)⁻¹ : SL2ℂ) : Mat2ℂ) *
              (((A (x + ((N + 1 : ℕ) : ℝ) * (-α)))⁻¹ : SL2ℂ) : Mat2ℂ)) * swapMat
        = (swapMat * (((TransferCocycle.qpIterate (-α) A ((N + 1 : ℕ) : ℤ) x)⁻¹ : SL2ℂ) : Mat2ℂ) *
            swapMat) *
          (swapMat * (((A (x + ((N + 1 : ℕ) : ℝ) * (-α)))⁻¹ : SL2ℂ) : Mat2ℂ) * swapMat) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc swapMat swapMat, hswap2, Matrix.one_mul]
      _ = _ := by rw [ih, hstep]

/-- **Frequency-reflection symmetry of the Schrödinger Lyapunov exponent**:
`L(-α, z) = L(α, z)` for every analytic potential `v`, frequency `α`, and complex energy `z`. -/
theorem complexifiedLyapunov_qpSchrodinger_neg_alpha {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) (z : ℂ) :
    TransferCocycle.complexifiedLyapunov (-α) (qpSchrodingerCocycle z v) 0 =
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0 := by
  have hδ₀ : 0 < δ₀ := (isAnalyticPotential_iff.mp hv).1
  let A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle z v) 0
  have hAc := isAnalyticCocycle_qpSchrodingerCocycle hv z
  have hper : Function.Periodic A 1 :=
    hAc.periodic_complexifiedSlice (ε := 0) ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  have hper_it : ∀ (β : ℝ) (n : ℕ),
      Function.Periodic (fun x : ℝ ↦ Real.log ‖(TransferCocycle.qpIterate β A (n : ℤ) x : Mat2ℂ)‖)
        1 := fun β n x ↦ by
    have hp : ∀ k : ℕ, Function.Periodic (TransferCocycle.qpIterate β A (k : ℤ)) 1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro y
        rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast, ih y,
          show y + 1 + (k : ℝ) * β = (y + (k : ℝ) * β) + 1 by ring, hper]
    simp only [hp n x]
  have hint_eq : ∀ N : ℕ,
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate (-α) A ((N + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) =
      ∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A ((N + 1 : ℕ) : ℤ) x : Mat2ℂ)‖ := fun N ↦ by
    have hcongr : (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate (-α) A ((N + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) =
        ∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α A ((N + 1 : ℕ) : ℤ) (x + -(N : ℝ) * α) : Mat2ℂ)‖ :=
      intervalIntegral.integral_congr fun x _ ↦ by
        congr 1
        rw [← Matrix.SpecialLinearGroup.l2_opNorm_coe_inv, ← l2_opNorm_swap_conj,
          swap_conj_qpIterate_neg_alpha]
        dsimp only [A]
        rw [show x - (N : ℝ) * α = x + -(N : ℝ) * α by ring]
    rw [hcongr]
    exact intervalIntegral_periodic_add_eq (hper_it α (N + 1)) (-(N : ℝ) * α)
  simp only [TransferCocycle.complexifiedLyapunov_apply, TransferCocycle.qpLyapunov_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ici]
  constructor <;> rintro ⟨n, hn, rfl⟩ <;> refine ⟨n, hn, ?_⟩
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N + 1 := ⟨n - 1, by omega⟩
    exact congrArg (· / ((N + 1 : ℕ) : ℝ)) (hint_eq N).symm
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N + 1 := ⟨n - 1, by omega⟩
    exact congrArg (· / ((N + 1 : ℕ) : ℝ)) (hint_eq N)

private lemma l2_opNorm_diagonal_fin2 (a b : ℂ) :
    ‖Matrix.diagonal ![a, b]‖ = max ‖a‖ ‖b‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg a)) fun x ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (Matrix.diagonal ![a, b]) x i‖ ^ 2 ≤
        max ‖a‖ ‖b‖ ^ 2 * ∑ i : Fin 2, ‖x i‖ ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.toEuclideanCLM_apply_apply, Matrix.diagonal_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, mul_pow]
      have ha : ‖a‖ ^ 2 ≤ max ‖a‖ ‖b‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) 2
      have hb : ‖b‖ ^ 2 ≤ max ‖a‖ ‖b‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) 2
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    calc Real.sqrt (∑ i : Fin 2, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (Matrix.diagonal ![a, b]) x i‖ ^ 2)
        ≤ Real.sqrt (max ‖a‖ ‖b‖ ^ 2 * ∑ i : Fin 2, ‖x i‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = max ‖a‖ ‖b‖ * Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_max_of_le_left (norm_nonneg a))]
  · refine max_le ?_ ?_
    · let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he0 : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [e0, Fin.sum_univ_two]
      have hle := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![a, b])) e0
      rw [he0, mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hle
      simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.sqrt_sq (norm_nonneg a)] at hle
      exact hle
    · let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he1 : ‖e1‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_two]
      have hle := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![a, b])) e1
      rw [he1, mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hle
      simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, e1, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.sqrt_sq (norm_nonneg b)] at hle
      exact hle

private def weylFrame (α : ℝ) (v : ℂ → ℂ) (z : ℂ) (x : ℝ) : Mat2ℂ :=
  !![weylMPlus (qpPotential α v x) z, -1; -1, weylMMinus (qpPotential α v x) z]

private lemma det_weylFrame (α : ℝ) (v : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    (weylFrame α v z x).det = -(1 - weylMMinus (qpPotential α v x) z *
      weylMPlus (qpPotential α v x) z) := by
  rw [weylFrame, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma qpSchrodingerCocycle_mul_weylFrame {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    (qpSchrodingerCocycle z v ((x + α : ℝ) : ℂ) : Mat2ℂ) * weylFrame α v z x =
      weylFrame α v z (x + α) *
        Matrix.diagonal ![-weylMPlus (qpPotential α v x) z,
          -(weylMMinus (qpPotential α v (x + α)) z)⁻¹] := by
  have hreal := (isAnalyticPotential_iff.mp hv).2.2.2
  have hvreal : ((qpPotential α v x 1 : ℝ) : ℂ) = v ((x + α : ℝ) : ℂ) := by
    rw [qpPotential_apply hv]
    exact Complex.ext (by simp) (by rw [Complex.ofReal_im, hreal (x + α)])
  have hricP : (z - v ((x + α : ℝ) : ℂ)) * weylMPlus (qpPotential α v x) z + 1 =
      -weylMPlus (qpPotential α v x) z * weylMPlus (qpPotential α v (x + α)) z := by
    have hr := weylMPlus_riccati_mul (qpPotential α v x) hz.ne'
    rw [hvreal, shiftPotential_qpPotential hv, Int.cast_one, one_mul] at hr
    linear_combination hr
  have hricM : -(z - v ((x + α : ℝ) : ℂ)) - weylMMinus (qpPotential α v x) z =
      (weylMMinus (qpPotential α v (x + α)) z)⁻¹ := by
    have hr := neg_inv_weylMPlus (revPotential (qpPotential α v (x + α))) hz
    rw [← weylMMinus_eq_weylMPlus_rev, shiftPotential_one_revPotential_eq_rev,
      ← weylMMinus_eq_weylMPlus_rev, revPotential_apply, show (1 : ℤ) - 1 = 0 by norm_num,
      shiftPotential_qpPotential hv, show x + α + ((-1 : ℤ) : ℝ) * α = x by push_cast; ring] at hr
    have hv0 : ((qpPotential α v (x + α) 0 : ℝ) : ℂ) = v ((x + α : ℝ) : ℂ) := by
      rw [qpPotential_apply hv]
      exact Complex.ext (by simp) (by rw [Complex.ofReal_im, hreal (x + α)])
    rw [hv0] at hr
    linear_combination hr
  have hmM_ne : weylMMinus (qpPotential α v (x + α)) z ≠ 0 := weylMMinus_ne_zero _ hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, coe_qpSchrodingerCocycle, weylFrame, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      zero_ne_one, one_ne_zero]
  · linear_combination hricP
  · linear_combination hricM
  · ring
  · have hcancel : weylMMinus (qpPotential α v (x + α)) z *
        (weylMMinus (qpPotential α v (x + α)) z)⁻¹ = 1 := mul_inv_cancel₀ hmM_ne
    linear_combination hcancel

private lemma qpIterate_mul_weylFrame {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) (N : ℕ) (x : ℝ) :
    (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle z v) 0) (N : ℤ) (x + α) : Mat2ℂ) *
        weylFrame α v z x =
      weylFrame α v z (x + (N : ℝ) * α) *
        Matrix.diagonal ![∏ j ∈ Finset.range N, (-weylMPlus (qpPotential α v (x + (j : ℝ) * α)) z),
          ∏ j ∈ Finset.range N,
            (-(weylMMinus (qpPotential α v (x + ((j + 1 : ℕ) : ℝ) * α)) z)⁻¹)] := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, TransferCocycle.qpIterate_zero,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Finset.range_zero, Finset.prod_empty]
    have hdiag1 : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hdiag1, Matrix.mul_one]
  | succ N ih =>
    rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc, TransferCocycle.complexifiedSlice_zero_apply]
    have harg1 : x + α + (N : ℝ) * α = (x + (N : ℝ) * α) + α := by ring
    have harg2 : (x + (N : ℝ) * α) + α = x + ((N + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [harg1, qpSchrodingerCocycle_mul_weylFrame hv α hz (x + (N : ℝ) * α), harg2,
      Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Finset.prod_range_succ, mul_comm]

private lemma neg_integral_log_norm_weylMPlus {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -(∫ x in (0 : ℝ)..1,
        Real.log ‖weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)‖) =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        Real.log (1 + ε / (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im) ∧
    0 < -(∫ x in (0 : ℝ)..1,
        Real.log ‖weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)‖) := by
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hz : 0 < z.im := by simp [z, hε]
  let mP : ℝ → ℂ := fun x ↦ weylMPlus (qpPotential α v x) z
  have hmP_cont : Continuous mP := continuous_weylMPlus_phase hv α hz
  have hmP_per : Function.Periodic mP 1 := periodic_weylMPlus_phase hv α z
  have hmP_im_pos : ∀ x : ℝ, 0 < (mP x).im := fun x ↦ im_weylMPlus_pos _ hz
  have hmP_ne : ∀ x : ℝ, mP x ≠ 0 := fun x ↦ weylMPlus_ne_zero _ hz
  have hlog_im_cont : Continuous (fun x : ℝ ↦ Real.log (mP x).im) :=
    (Complex.continuous_im.comp hmP_cont).log fun x ↦ (hmP_im_pos x).ne'
  have hlog_ratio_cont : Continuous (fun x : ℝ ↦ Real.log (1 + ε / (mP x).im)) := by
    refine Continuous.log (continuous_const.add (continuous_const.div
      (Complex.continuous_im.comp hmP_cont) fun x ↦ (hmP_im_pos x).ne')) fun x ↦ ?_
    have : 0 < ε / (mP x).im := div_pos hε (hmP_im_pos x)
    linarith
  have hpt : ∀ x : ℝ,
      -2 * Real.log ‖mP x‖ =
        (Real.log (mP (x + α)).im - Real.log (mP x).im) +
          Real.log (1 + ε / (mP (x + α)).im) := fun x ↦ by
    have hric := im_weylMPlus_div_norm_sq (qpPotential α v x) E hε
    rw [shiftPotential_qpPotential hv, Int.cast_one, one_mul] at hric
    have h1 : 0 < (mP x).im := hmP_im_pos x
    have h2 : 0 < (mP (x + α)).im := hmP_im_pos (x + α)
    have h3 : 0 < ‖mP x‖ := norm_pos_iff.mpr (hmP_ne x)
    have h4 : 0 < 1 + ε / (mP (x + α)).im := by positivity
    have hmul : (mP x).im / ‖mP x‖ ^ 2 = (mP (x + α)).im * (1 + ε / (mP (x + α)).im) := by
      have : (mP (x + α)).im * (1 + ε / (mP (x + α)).im) = ε + (mP (x + α)).im := by
        field_simp [h2.ne']; ring
      rw [this]
      exact hric
    have hlog := congrArg Real.log hmul
    rw [Real.log_div h1.ne' (pow_ne_zero 2 h3.ne'), Real.log_pow,
      Real.log_mul h2.ne' h4.ne'] at hlog
    push_cast at hlog
    linarith
  have hper_im : Function.Periodic (fun x : ℝ ↦ Real.log (mP x).im) 1 := fun x ↦ by
    simp only [hmP_per x]
  have hper_ratio : Function.Periodic (fun x : ℝ ↦ Real.log (1 + ε / (mP x).im)) 1 := fun x ↦ by
    simp only [hmP_per x]
  have hshift_im : (∫ x in (0 : ℝ)..1, Real.log (mP (x + α)).im) =
      ∫ x in (0 : ℝ)..1, Real.log (mP x).im :=
    intervalIntegral_periodic_add_eq hper_im α
  have hshift_ratio : (∫ x in (0 : ℝ)..1, Real.log (1 + ε / (mP (x + α)).im)) =
      ∫ x in (0 : ℝ)..1, Real.log (1 + ε / (mP x).im) :=
    intervalIntegral_periodic_add_eq hper_ratio α
  have hint_im_shift : IntervalIntegrable (fun x : ℝ ↦ Real.log (mP (x + α)).im) volume 0 1 :=
    (hlog_im_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hint_im : IntervalIntegrable (fun x : ℝ ↦ Real.log (mP x).im) volume 0 1 :=
    hlog_im_cont.intervalIntegrable 0 1
  have hint_ratio_shift :
      IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + ε / (mP (x + α)).im)) volume 0 1 :=
    (hlog_ratio_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hint_eq : -2 * (∫ x in (0 : ℝ)..1, Real.log ‖mP x‖) =
      ∫ x in (0 : ℝ)..1, Real.log (1 + ε / (mP x).im) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ x in (0 : ℝ)..1, -2 * Real.log ‖mP x‖) =
        ∫ x in (0 : ℝ)..1, ((Real.log (mP (x + α)).im - Real.log (mP x).im) +
          Real.log (1 + ε / (mP (x + α)).im)) :=
      intervalIntegral.integral_congr fun x _ ↦ hpt x
    rw [hcongr, intervalIntegral.integral_add (hint_im_shift.sub hint_im) hint_ratio_shift,
      intervalIntegral.integral_sub hint_im_shift hint_im, hshift_im, sub_self, zero_add,
      hshift_ratio]
  have heq : -(∫ x in (0 : ℝ)..1, Real.log ‖mP x‖) =
      (1 / 2) * ∫ x in (0 : ℝ)..1, Real.log (1 + ε / (mP x).im) := by linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos_int : 0 < ∫ x in (0 : ℝ)..1, Real.log (1 + ε / (mP x).im) := by
    refine intervalIntegral.integral_pos zero_lt_one hlog_ratio_cont.continuousOn
      (fun x _ ↦ Real.log_nonneg (by
        have : 0 < ε / (mP x).im := div_pos hε (hmP_im_pos x); linarith))
      ⟨0, ⟨le_rfl, zero_le_one⟩, Real.log_pos (by
        have : 0 < ε / (mP 0).im := div_pos hε (hmP_im_pos 0); linarith)⟩
  positivity

private lemma neg_integral_log_norm_weylMMinus {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -(∫ x in (0 : ℝ)..1,
        Real.log ‖weylMMinus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)‖) =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        Real.log (1 + ε / (weylMMinus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im) ∧
    0 < -(∫ x in (0 : ℝ)..1,
        Real.log ‖weylMMinus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)‖) := by
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hper1 : Function.Periodic (fun x : ℝ ↦ Real.log ‖weylMPlus (qpPotential (-α) v x) z‖) 1 :=
    fun x ↦ by simp only [periodic_weylMPlus_phase hv (-α) z x]
  have hper2 : Function.Periodic (fun x : ℝ ↦
      Real.log (1 + ε / (weylMPlus (qpPotential (-α) v x) z).im)) 1 :=
    fun x ↦ by simp only [periodic_weylMPlus_phase hv (-α) z x]
  have h1 : (∫ x in (0 : ℝ)..1, Real.log ‖weylMMinus (qpPotential α v x) z‖) =
      ∫ x in (0 : ℝ)..1, Real.log ‖weylMPlus (qpPotential (-α) v x) z‖ := by
    simp_rw [weylMMinus_qpPotential hv α _ z]
    exact intervalIntegral_periodic_add_eq hper1 α
  have h2 : (∫ x in (0 : ℝ)..1, Real.log (1 + ε / (weylMMinus (qpPotential α v x) z).im)) =
      ∫ x in (0 : ℝ)..1, Real.log (1 + ε / (weylMPlus (qpPotential (-α) v x) z).im) := by
    simp_rw [weylMMinus_qpPotential hv α _ z]
    exact intervalIntegral_periodic_add_eq hper2 α
  rw [h1, h2]
  exact neg_integral_log_norm_weylMPlus hv (-α) E hε

private lemma weylFrame_bounds {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ x : ℝ, ‖weylFrame α v z x‖ ≤ C) ∧
      (∀ x : ℝ, ‖(weylFrame α v z x)⁻¹‖ ≤ C) ∧
      (∃ mD : ℝ, ∀ x : ℝ, |Real.log ‖(weylFrame α v z x).det‖| ≤ mD) := by
  have hmP_cont : Continuous (fun x : ℝ ↦ weylMPlus (qpPotential α v x) z) :=
    continuous_weylMPlus_phase hv α hz
  have hmM_cont : Continuous (fun x : ℝ ↦ weylMMinus (qpPotential α v x) z) :=
    continuous_weylMMinus_phase hv α hz
  have hU_cont : Continuous (weylFrame α v z) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, weylFrame, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hmP_cont
    · exact continuous_const
    · exact continuous_const
    · exact hmM_cont
  have hU_per : Function.Periodic (weylFrame α v z) 1 := fun x ↦ by
    simp only [weylFrame, periodic_weylMPlus_phase hv α z x, periodic_weylMMinus_phase hv α z x]
  have hdet_ne : ∀ x : ℝ, (weylFrame α v z x).det ≠ 0 := fun x ↦ by
    rw [det_weylFrame]
    exact neg_ne_zero.mpr (one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz)
  have hUinv_cont : Continuous (fun x : ℝ ↦ (weylFrame α v z x)⁻¹) := by
    have hformula : ∀ x : ℝ, (weylFrame α v z x)⁻¹ =
        (weylFrame α v z x).det⁻¹ • Matrix.adjugate (weylFrame α v z x) := fun x ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hformula]
    refine Continuous.smul (Continuous.inv₀ hU_cont.matrix_det hdet_ne) ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.adjugate_fin_two, weylFrame, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hmM_cont
    · exact continuous_const
    · exact continuous_const
    · exact hmP_cont
  have hUinv_per : Function.Periodic (fun x : ℝ ↦ (weylFrame α v z x)⁻¹) 1 := fun x ↦ by
    simp only [hU_per x]
  obtain ⟨CU, hCU⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hU_cont.continuousOn
  obtain ⟨CI, hCI⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hUinv_cont.continuousOn
  obtain ⟨mD, hmD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((continuous_norm.comp hU_cont.matrix_det).log fun x ↦
      norm_ne_zero_iff.mpr (hdet_ne x)).continuousOn)
  have hfract_eq : ∀ x : ℝ, weylFrame α v z x = weylFrame α v z (Int.fract x) := fun x ↦ by
    simpa [Int.fract_add_floor] using hU_per.int_mul ⌊x⌋ (Int.fract x)
  refine ⟨max 1 (max CU CI), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_, ⟨mD, fun x ↦ ?_⟩⟩
  · rw [hfract_eq x]
    exact (hCU _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans
      ((le_max_left CU CI).trans (le_max_right 1 _))
  · have hfx : (weylFrame α v z x)⁻¹ = (weylFrame α v z (Int.fract x))⁻¹ := by
      simpa [Int.fract_add_floor] using hUinv_per.int_mul ⌊x⌋ (Int.fract x)
    rw [hfx]
    exact (hCI _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans
      ((le_max_right CU CI).trans (le_max_right 1 _))
  · rw [hfract_eq x]
    simpa [Real.norm_eq_abs] using hmD _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- **Kotani complexified Lyapunov identity (log-$|m_+|$ form)**: for irrational `α`, analytic `v`,
real `E`, and `ε > 0`, `L(α, E + iε) = -∫_0^1 log ‖m_+(E + iε; V_x)‖ dx`. -/
theorem complexifiedLyapunov_eq_neg_integral_log_weylMPlus {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0 =
      -(∫ x in (0 : ℝ)..1,
        Real.log ‖weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)‖) := by
  have hδ₀ : 0 < δ₀ := (isAnalyticPotential_iff.mp hv).1
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hz : 0 < z.im := by simp [z, hε]
  set A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle z v) 0
  have hAc := isAnalyticCocycle_qpSchrodingerCocycle hv z
  have hA_cont : Continuous A :=
    hAc.continuous_complexifiedSlice (ε := 0) ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  have hA_per : Function.Periodic A 1 :=
    hAc.periodic_complexifiedSlice (ε := 0) ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  let mP : ℝ → ℂ := fun x ↦ weylMPlus (qpPotential α v x) z
  let mM : ℝ → ℂ := fun x ↦ weylMMinus (qpPotential α v x) z
  have hmP_cont : Continuous mP := continuous_weylMPlus_phase hv α hz
  have hmM_cont : Continuous mM := continuous_weylMMinus_phase hv α hz
  have hmP_per : Function.Periodic mP 1 := periodic_weylMPlus_phase hv α z
  have hmM_per : Function.Periodic mM 1 := periodic_weylMMinus_phase hv α z
  set IP : ℝ := -(∫ x in (0 : ℝ)..1, Real.log ‖mP x‖)
  set IM : ℝ := -(∫ x in (0 : ℝ)..1, Real.log ‖mM x‖)
  have hIP_pos : 0 < IP := (neg_integral_log_norm_weylMPlus hv α E hε).2
  have hIM_pos : 0 < IM := (neg_integral_log_norm_weylMMinus hv α E hε).2
  have hdet_ne : ∀ x : ℝ, (weylFrame α v z x).det ≠ 0 := fun x ↦ by
    rw [det_weylFrame]
    exact neg_ne_zero.mpr (one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz)
  obtain ⟨C, hC1, hU_le, hUinv_le, mD, hlogD_le⟩ := weylFrame_bounds hv α hz
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let P : ℕ → ℝ → ℂ := fun N x ↦ ∏ j ∈ Finset.range N, (-mP (x + (j : ℝ) * α))
  let Q : ℕ → ℝ → ℂ := fun N x ↦ ∏ j ∈ Finset.range N, (-(mM (x + ((j + 1 : ℕ) : ℝ) * α))⁻¹)
  have hlogP : ∀ (N : ℕ) (x : ℝ),
      Real.log ‖P N x‖ = ∑ j ∈ Finset.range N, Real.log ‖mP (x + (j : ℝ) * α)‖ := fun N x ↦ by
    simp only [P, norm_prod, norm_neg]
    rw [Real.log_prod fun j _ ↦ norm_ne_zero_iff.mpr (weylMPlus_ne_zero _ hz)]
  have hlogQ : ∀ (N : ℕ) (x : ℝ), Real.log ‖Q N x‖ =
      ∑ j ∈ Finset.range N, (-Real.log ‖mM (x + α + (j : ℝ) * α)‖) := fun N x ↦ by
    simp only [Q, norm_prod, norm_neg, norm_inv]
    rw [Real.log_prod fun j _ ↦ inv_ne_zero (norm_ne_zero_iff.mpr (weylMMinus_ne_zero _ hz))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_inv, show x + ((j + 1 : ℕ) : ℝ) * α = x + α + (j : ℝ) * α by push_cast; ring]
  have hfP_cont : Continuous (fun x : ℝ ↦ Real.log ‖mP x‖) :=
    (continuous_norm.comp hmP_cont).log fun x ↦ norm_ne_zero_iff.mpr (weylMPlus_ne_zero _ hz)
  have hfM_cont : Continuous (fun x : ℝ ↦ -Real.log ‖mM x‖) :=
    ((continuous_norm.comp hmM_cont).log fun x ↦
      norm_ne_zero_iff.mpr (weylMMinus_ne_zero _ hz)).neg
  have hunifP := tendstoUniformly_cesaro_periodic hα hfP_cont fun x ↦ by simp only [hmP_per x]
  have hunifQ := tendstoUniformly_cesaro_periodic hα hfM_cont fun x ↦ by simp only [hmM_per x]
  have hdet_rel : ∀ (N : ℕ) (x : ℝ), (weylFrame α v z x).det =
      (weylFrame α v z (x + (N : ℝ) * α)).det * P N x * Q N x := fun N x ↦ by
    have hdiag := congrArg Matrix.det (qpIterate_mul_weylFrame hv α hz N x)
    rw [Matrix.det_mul, Matrix.det_mul, (TransferCocycle.qpIterate _ _ _ _).2, one_mul,
      Matrix.det_diagonal, Fin.prod_univ_two] at hdiag
    simpa [P, Q, mul_assoc] using hdiag
  have hIP_eq_IM : IP = IM := by
    have hlimP : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log ‖P N 0‖) atTop (𝓝 (-IP)) := by
      have h0 := hunifP.tendsto_at 0
      simp only [IP, neg_neg]
      exact h0.congr fun N ↦ by rw [hlogP]
    have hlimQ : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log ‖Q N 0‖) atTop (𝓝 IM) := by
      have h0 := hunifQ.tendsto_at α
      rw [intervalIntegral.integral_neg] at h0
      exact h0.congr fun N ↦ by rw [hlogQ]; simp only [zero_add]
    have hlimSum : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (Real.log ‖P N 0‖ + Real.log ‖Q N 0‖))
        atTop (𝓝 (-IP + IM)) := by
      simpa [mul_add] using hlimP.add hlimQ
    have hlimZero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (Real.log ‖P N 0‖ + Real.log ‖Q N 0‖))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 * mD)) (fun N ↦ ?_) ?_
      · have hnorm_d := congrArg (fun c : ℂ ↦ Real.log ‖c‖) (hdet_rel N 0)
        have hP_ne : P N 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
          neg_ne_zero.mpr (weylMPlus_ne_zero _ hz)
        have hQ_ne : Q N 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
          neg_ne_zero.mpr (inv_ne_zero (weylMMinus_ne_zero _ hz))
        simp only [norm_mul] at hnorm_d
        rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr (hdet_ne _))
            (norm_ne_zero_iff.mpr hP_ne)) (norm_ne_zero_iff.mpr hQ_ne),
          Real.log_mul (norm_ne_zero_iff.mpr (hdet_ne _)) (norm_ne_zero_iff.mpr hP_ne)] at hnorm_d
        have hdiff : Real.log ‖P N 0‖ + Real.log ‖Q N 0‖ =
            Real.log ‖(weylFrame α v z 0).det‖ -
              Real.log ‖(weylFrame α v z (0 + (N : ℝ) * α)).det‖ := by linarith
        rw [hdiff, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
        calc |Real.log ‖(weylFrame α v z 0).det‖ -
                Real.log ‖(weylFrame α v z (0 + (N : ℝ) * α)).det‖|
            ≤ |Real.log ‖(weylFrame α v z 0).det‖| +
                |Real.log ‖(weylFrame α v z (0 + (N : ℝ) * α)).det‖| := abs_sub _ _
          _ ≤ mD + mD := add_le_add (hlogD_le _) (hlogD_le _)
          _ = 2 * mD := by ring
      · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * mD)
    linarith [tendsto_nhds_unique hlimSum hlimZero]
  have hQ_dom : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, ‖P N x‖ ≤ ‖Q N x‖ := by
    have hP_ev := (Metric.tendstoUniformly_iff.mp hunifP) IP hIP_pos
    have hQ_ev := (Metric.tendstoUniformly_iff.mp hunifQ) IM hIM_pos
    filter_upwards [hP_ev, hQ_ev, eventually_ge_atTop 1] with N hPN hQN hN1 x
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 := hPN x
    rw [Real.dist_eq, abs_lt] at h1
    have hP_lt0 : Real.log ‖P N x‖ < 0 := by
      rw [hlogP]
      have hlt : (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, Real.log ‖mP (x + (j : ℝ) * α)‖ < 0 := by
        dsimp only [IP] at h1; linarith [h1.1]
      have hm := mul_lt_mul_of_pos_left hlt hNpos
      rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, mul_zero] at hm
    have h2 := hQN (x + α)
    rw [intervalIntegral.integral_neg, Real.dist_eq, abs_lt] at h2
    have hQ_gt0 : 0 < Real.log ‖Q N x‖ := by
      rw [hlogQ]
      have hgt : 0 < (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (-Real.log ‖mM (x + α + (j : ℝ) * α)‖) := by
        dsimp only [IM] at h2; linarith [h2.2]
      have hm := mul_lt_mul_of_pos_left hgt hNpos
      rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, mul_zero] at hm
    have hP_pos : 0 < ‖P N x‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        neg_ne_zero.mpr (weylMPlus_ne_zero _ hz))
    have hQ_pos : 0 < ‖Q N x‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        neg_ne_zero.mpr (inv_ne_zero (weylMMinus_ne_zero _ hz)))
    rw [← Real.exp_log hP_pos, ← Real.exp_log hQ_pos]
    exact Real.exp_le_exp.mpr (hP_lt0.le.trans hQ_gt0.le)
  have hnorm_sand : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      |Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ - Real.log ‖Q N x‖| ≤
        2 * Real.log C := by
    filter_upwards [hQ_dom] with N hdom x
    have hU_mul_inv : weylFrame α v z x * (weylFrame α v z x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_ne x))
    have hinv_mul_U : (weylFrame α v z (x + (N : ℝ) * α))⁻¹ *
        weylFrame α v z (x + (N : ℝ) * α) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_ne _))
    have hD_norm : ‖Matrix.diagonal ![P N x, Q N x]‖ = ‖Q N x‖ := by
      rw [l2_opNorm_diagonal_fin2, max_eq_right (hdom x)]
    have heq1 : (TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ) =
        weylFrame α v z (x + (N : ℝ) * α) * Matrix.diagonal ![P N x, Q N x] *
          (weylFrame α v z x)⁻¹ := by
      calc (TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)
          = ((TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ) * weylFrame α v z x) *
              (weylFrame α v z x)⁻¹ := by rw [Matrix.mul_assoc, hU_mul_inv, Matrix.mul_one]
        _ = _ := by rw [qpIterate_mul_weylFrame hv α hz N x]
    have heq2 : Matrix.diagonal ![P N x, Q N x] =
        (weylFrame α v z (x + (N : ℝ) * α))⁻¹ *
          (TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ) * weylFrame α v z x := by
      calc Matrix.diagonal ![P N x, Q N x]
          = (weylFrame α v z (x + (N : ℝ) * α))⁻¹ *
              (weylFrame α v z (x + (N : ℝ) * α) * Matrix.diagonal ![P N x, Q N x]) := by
            rw [← Matrix.mul_assoc, hinv_mul_U, Matrix.one_mul]
        _ = _ := by rw [← qpIterate_mul_weylFrame hv α hz N x, Matrix.mul_assoc]
    have hup : ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ ≤ C ^ 2 * ‖Q N x‖ := by
      rw [heq1]
      calc ‖weylFrame α v z (x + (N : ℝ) * α) * Matrix.diagonal ![P N x, Q N x] *
              (weylFrame α v z x)⁻¹‖
          ≤ ‖weylFrame α v z (x + (N : ℝ) * α)‖ * ‖Matrix.diagonal ![P N x, Q N x]‖ *
              ‖(weylFrame α v z x)⁻¹‖ :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ C * ‖Q N x‖ * C := by
            rw [hD_norm]
            gcongr
            · exact hU_le _
            · exact hUinv_le _
        _ = C ^ 2 * ‖Q N x‖ := by ring
    have hlo : ‖Q N x‖ ≤ C ^ 2 * ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ := by
      rw [← hD_norm, heq2]
      calc ‖(weylFrame α v z (x + (N : ℝ) * α))⁻¹ *
              (TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ) * weylFrame α v z x‖
          ≤ ‖(weylFrame α v z (x + (N : ℝ) * α))⁻¹‖ *
              ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ *
              ‖weylFrame α v z x‖ :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ C * ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ * C := by
            gcongr
            · exact hUinv_le _
            · exact hU_le _
        _ = C ^ 2 * ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ := by ring
    have hAn_pos : 0 < ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hQ_pos : 0 < ‖Q N x‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        neg_ne_zero.mpr (inv_ne_zero (weylMMinus_ne_zero _ hz)))
    have hlog_up := Real.log_le_log hAn_pos hup
    rw [Real.log_mul (pow_ne_zero 2 hCpos.ne') hQ_pos.ne', Real.log_pow] at hlog_up
    have hlog_lo := Real.log_le_log hQ_pos hlo
    rw [Real.log_mul (pow_ne_zero 2 hCpos.ne') hAn_pos.ne', Real.log_pow] at hlog_lo
    push_cast at hlog_up hlog_lo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlim_L := TransferCocycle.tendsto_qpLyapunov α hA_cont hA_per
  have hlim_IM : Tendsto (fun N : ℕ ↦
      (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) /
        (N : ℝ)) atTop (𝓝 IM) := by
    have hper_it : ∀ N : ℕ,
        Function.Periodic
          (fun x : ℝ ↦ Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) 1 :=
      fun N x ↦ by
        have hp : ∀ k : ℕ, Function.Periodic (TransferCocycle.qpIterate α A (k : ℤ)) 1 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro y
            rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast,
              ih y, show y + 1 + (k : ℝ) * α = (y + (k : ℝ) * α) + 1 by ring, hA_per]
        simp only [hp N x]
    have hint_Q : ∀ N : ℕ, ∫ x in (0 : ℝ)..1, Real.log ‖Q N x‖ = (N : ℝ) * IM := fun N ↦ by
      simp_rw [hlogQ]
      rw [intervalIntegral.integral_finsetSum]
      · have hterm : ∀ j ∈ Finset.range N,
            (∫ x in (0 : ℝ)..1, -Real.log ‖mM (x + α + (j : ℝ) * α)‖) = IM := fun j _ ↦ by
          have hper_m : Function.Periodic (fun x : ℝ ↦ -Real.log ‖mM x‖) 1 := fun x ↦ by
            simp only [hmM_per x]
          have hcongr : (∫ x in (0 : ℝ)..1, -Real.log ‖mM (x + α + (j : ℝ) * α)‖) =
              ∫ x in (0 : ℝ)..1, -Real.log ‖mM (x + (α + (j : ℝ) * α))‖ :=
            intervalIntegral.integral_congr fun x _ ↦ by rw [add_assoc]
          rw [hcongr, intervalIntegral_periodic_add_eq hper_m (α + (j : ℝ) * α),
            intervalIntegral.integral_neg]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro j _
        have hc : Continuous (fun x : ℝ ↦ -Real.log ‖mM (x + α + (j : ℝ) * α)‖) :=
          hfM_cont.comp ((continuous_id.add continuous_const).add continuous_const)
        exact hc.intervalIntegrable 0 1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ ↦ (2 * Real.log C) / (N : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hnorm_sand, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hshift_A : (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) =
          ∫ x in (0 : ℝ)..1,
            Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ :=
        (intervalIntegral_periodic_add_eq (hper_it N) α).symm
      rw [hshift_A, Real.norm_eq_abs,
        show (∫ x in (0 : ℝ)..1,
            Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖) / (N : ℝ) - IM =
          ((∫ x in (0 : ℝ)..1,
            Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖) -
            ∫ x in (0 : ℝ)..1, Real.log ‖Q N x‖) / (N : ℝ) by
          rw [hint_Q N]; field_simp [hNpos.ne'],
        abs_div, abs_of_pos hNpos]
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      have hA_cont_shift : Continuous (fun x : ℝ ↦
          Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖) :=
        (TransferCocycle.continuous_log_norm_qpIterate α hA_cont N).comp
          (continuous_id.add continuous_const)
      have hQ_cont : Continuous (fun x : ℝ ↦ Real.log ‖Q N x‖) := by
        simp_rw [hlogQ]
        exact continuous_finsetSum _ fun j _ ↦
          hfM_cont.comp ((continuous_id.add continuous_const).add continuous_const)
      rw [← intervalIntegral.integral_sub (hA_cont_shift.intervalIntegrable 0 1)
        (hQ_cont.intervalIntegrable 0 1)]
      calc |∫ x in (0 : ℝ)..1, (Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ -
              Real.log ‖Q N x‖)|
          ≤ ∫ x in (0 : ℝ)..1, |Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) (x + α) : Mat2ℂ)‖ -
              Real.log ‖Q N x‖| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (2 * Real.log C) :=
            intervalIntegral.integral_mono_on zero_le_one
              ((hA_cont_shift.sub hQ_cont).abs.intervalIntegrable 0 1)
              intervalIntegrable_const fun x _ ↦ hN x
        _ = 2 * Real.log C := by simp
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have heq_IM : TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0 = IM :=
    tendsto_nhds_unique hlim_L hlim_IM
  exact heq_IM.trans hIP_eq_IM.symm

/-- Kotani imaginary-part integral formula for `L(α, E + iε)` in terms of `m_+`. -/
theorem complexifiedLyapunov_eq_half_integral_log_im_weylMPlus {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0 =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        Real.log (1 + ε / (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im) :=
  (complexifiedLyapunov_eq_neg_integral_log_weylMPlus hα hv E hε).trans
    (neg_integral_log_norm_weylMPlus hv α E hε).1

/-- Kotani imaginary-part integral formula for `L(α, E + iε)` in terms of `m_-`. -/
theorem complexifiedLyapunov_eq_half_integral_log_im_weylMMinus {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0 =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        Real.log (1 + ε / (weylMMinus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im) := by
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  rw [← complexifiedLyapunov_qpSchrodinger_neg_alpha hv α z,
    complexifiedLyapunov_eq_half_integral_log_im_weylMPlus hα.neg hv E hε]
  congr 1
  have hper : Function.Periodic
      (fun x : ℝ ↦ Real.log (1 + ε / (weylMPlus (qpPotential (-α) v x) z).im)) 1 := fun x ↦ by
    simp only [periodic_weylMPlus_phase hv (-α) z x]
  simp_rw [weylMMinus_qpPotential hv α _ z]
  exact (intervalIntegral_periodic_add_eq hper α).symm

end LyapunovDiagonalization

end Dynamics
