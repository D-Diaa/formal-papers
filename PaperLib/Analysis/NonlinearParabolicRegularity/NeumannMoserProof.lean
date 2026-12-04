module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.MoserExponent
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannMoserEnergy

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Proof of the LSU Parabolic Neumann Moser `L^∞` Estimate

Completes the proof under standard Lean axioms of
`TauCeti.PDE.lsu_parabolicNeumann_moser_linfty` via De Giorgi–Stampacchia level-set iteration:

1. `stampacchia_iteration`: pure real-analysis iteration lemma showing that any antitone
   nonnegative function `φ` satisfying `φ(h) ≤ (B / (h - k))^p · φ(k)^γ` (`γ > 1`) vanishes
   identically above `k₀ + B · φ(k₀)^((γ - 1)/p) · 2^(γ/(γ - 1))`.
2. `parabolic_sobolev_level_decay`: combines `truncation_energy_inequalities`, the subcritical
   Sobolev embedding `exists_subcritical_sobolev_eLpNorm_le`, slicewise Hölder interpolation, and
   triple Hölder on `∫_{Q_T} |F| (u - k)⁺` to deduce the superlinear level-set decay inequality
   for every `k ≥ M₀ ≥ 0` with `u₀ ≤ M₀` a.e.
3. `ae_upper_bound_of_weakDampedNeumann` and `isWeakDampedNeumannSolution_neg`: deduce the two-sided
   `L^∞(Q_T)` bound `|u| ≤ C (‖u₀‖ + ‖F‖)` a.e. and assemble
   `lsu_parabolicNeumann_moser_linfty_proof`.

## Main declarations

* `TauCeti.PDE.lsu_parabolicNeumann_moser_linfty_proof`: proof under standard Lean axioms of
  the global damping-independent De Giorgi–Moser `L^∞(Q_T)` estimate for weak damped
  homogeneous Neumann parabolic solutions.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

/-! ### Stampacchia superlinear decay iteration -/

private lemma stampacchia_iteration {φ : ℝ → ℝ} {k₀ B p γ : ℝ}
    (hφ_anti : Antitone φ) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hB : 0 < B) (hp : 0 < p) (hγ : 1 < γ)
    (hdecay : ∀ k h, k₀ ≤ k → k < h → φ h ≤ (B / (h - k)) ^ p * (φ k) ^ γ) :
    φ (k₀ + B * (φ k₀) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1))) = 0 := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rcases eq_or_lt_of_le (hφ_nn k₀) with h0 | hpos
  · have hzero : φ k₀ = 0 := h0.symm
    have hpow : (φ k₀) ^ ((γ - 1) / p) = 0 := by
      rw [hzero, Real.zero_rpow (div_pos hγ1 hp).ne']
    rw [hpow, mul_zero, zero_mul, add_zero, hzero]
  · set d : ℝ := B * (φ k₀) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1))
    have hd_pos : 0 < d := by positivity
    let k : ℕ → ℝ := fun m ↦ k₀ + d * (1 - (2 : ℝ)⁻¹ ^ m)
    let r : ℝ := (2 : ℝ) ^ (-(p / (γ - 1)))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
    have hr_lt_one : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (div_pos hp hγ1))
    have hk_ge : ∀ m, k₀ ≤ k m := fun m ↦ by
      have h1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      dsimp only [k]
      nlinarith
    have hk_le : ∀ m, k m ≤ k₀ + d := fun m ↦ by
      have h1 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
      dsimp only [k]
      nlinarith
    have hk_step : ∀ m, k (m + 1) - k m = d * (2 : ℝ)⁻¹ ^ (m + 1) := fun m ↦ by
      dsimp only [k]
      rw [pow_succ]
      ring
    have hind : ∀ m : ℕ, φ (k m) ≤ φ k₀ * r ^ m := by
      intro m
      induction m with
      | zero =>
        simp only [k, pow_zero, sub_self, mul_zero, add_zero, mul_one, le_rfl]
      | succ m ih =>
        have hstep_pos : 0 < k (m + 1) - k m := by
          rw [hk_step]; positivity
        have hlt : k m < k (m + 1) := sub_pos.mp hstep_pos
        have hdec := hdecay (k m) (k (m + 1)) (hk_ge m) hlt
        rw [hk_step] at hdec
        have hBd : B / (d * (2 : ℝ)⁻¹ ^ (m + 1)) =
            (φ k₀) ^ (-((γ - 1) / p)) * (2 : ℝ) ^ (-(γ / (γ - 1))) * (2 : ℝ) ^ (m + 1) := by
          have hφ_pow_ne : (φ k₀) ^ ((γ - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
          have h2_pow_ne : (2 : ℝ) ^ (γ / (γ - 1)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          rw [Real.rpow_neg hpos.le, Real.rpow_neg two_pos.le]
          dsimp only [d]
          rw [inv_pow]
          field_simp [hB.ne', hφ_pow_ne, h2_pow_ne]
        have hpow_lhs : (B / (d * (2 : ℝ)⁻¹ ^ (m + 1))) ^ p =
            (φ k₀) ^ (-(γ - 1)) * (2 : ℝ) ^ (-(γ * p / (γ - 1)) + p * ((m + 1 : ℕ) : ℝ)) := by
          rw [hBd, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hpos.le _)
                (Real.rpow_nonneg two_pos.le _)) (by positivity),
            Real.mul_rpow (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg two_pos.le _),
            ← Real.rpow_mul hpos.le, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul two_pos.le,
            mul_assoc, ← Real.rpow_add two_pos]
          congr 2
          · field_simp [hp.ne']
          · ring
        have hpow_ih : (φ (k m)) ^ γ ≤
            (φ k₀) ^ γ * (2 : ℝ) ^ (-(p * γ * (m : ℝ) / (γ - 1))) := by
          calc (φ (k m)) ^ γ
              ≤ (φ k₀ * r ^ m) ^ γ := Real.rpow_le_rpow (hφ_nn _) ih (by linarith)
            _ = (φ k₀) ^ γ * (r ^ m) ^ γ := Real.mul_rpow hpos.le (by positivity)
            _ = (φ k₀) ^ γ * (2 : ℝ) ^ (-(p * γ * (m : ℝ) / (γ - 1))) := by
                congr 1
                rw [← Real.rpow_natCast r m, ← Real.rpow_mul hr_pos.le]
                dsimp only [r]
                rw [← Real.rpow_mul two_pos.le]
                congr 1; ring
        have hprod : (B / (d * (2 : ℝ)⁻¹ ^ (m + 1))) ^ p * (φ (k m)) ^ γ ≤
            φ k₀ * r ^ (m + 1) := by
          calc (B / (d * (2 : ℝ)⁻¹ ^ (m + 1))) ^ p * (φ (k m)) ^ γ
              ≤ ((φ k₀) ^ (-(γ - 1)) *
                  (2 : ℝ) ^ (-(γ * p / (γ - 1)) + p * ((m + 1 : ℕ) : ℝ))) *
                ((φ k₀) ^ γ * (2 : ℝ) ^ (-(p * γ * (m : ℝ) / (γ - 1)))) := by
                  rw [hpow_lhs]
                  exact mul_le_mul_of_nonneg_left hpow_ih (by positivity)
            _ = ((φ k₀) ^ (-(γ - 1)) * (φ k₀) ^ γ) *
                ((2 : ℝ) ^ (-(γ * p / (γ - 1)) + p * ((m + 1 : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-(p * γ * (m : ℝ) / (γ - 1)))) := by ring
            _ = φ k₀ * r ^ (m + 1) := by
                rw [← Real.rpow_add hpos, show -(γ - 1) + γ = 1 by ring, Real.rpow_one,
                  ← Real.rpow_add two_pos, ← Real.rpow_natCast r (m + 1)]
                dsimp only [r]
                rw [← Real.rpow_mul two_pos.le]
                congr 2
                push_cast
                field_simp [hγ1.ne']
                ring
        exact hdec.trans hprod
    have hlim : Tendsto (fun m : ℕ ↦ φ k₀ * r ^ m) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul
        (φ k₀)
    have hle0 : φ (k₀ + d) ≤ 0 :=
      ge_of_tendsto hlim (.of_forall fun m ↦ (hφ_anti (hk_le m)).trans (hind m))
    exact le_antisymm hle0 (hφ_nn _)

/-! ### Parabolic Sobolev embedding and superlinear level-set decay -/

private lemma sobolev_slice_rpow_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {κ α s p C_S' : ℝ} (hκ : 0 < κ) (hα_pos : 0 < α) (h1mα_pos : 0 < 1 - α)
    (hs_eq : s = 2 / (1 - α)) (hp_eq : p = 2 + 2 * α)
    (hC_S'_pos : 0 < C_S') {C_S : ℝ≥0} (hCS_le : (C_S : ℝ) ≤ C_S')
    (hC_S : ∀ v : TauCeti.W1p volume Ω 2,
      eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ C_S * ‖v‖ₑ)
    (v : TauCeti.W1p volume Ω 2) (wt : EuclideanSpace ℝ (Fin N) → ℝ)
    (hwt_nn : ∀ x, 0 ≤ wt x)
    (hv_ae : (TauCeti.W1p.value v : _ → ℝ) =ᵐ[volume.restrict ↑Ω] wt)
    {I_k : ℝ} (hL2t : (κ / 2) * ∫ x in ↑Ω, (wt x) ^ 2 ≤ I_k) :
    ∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ p ≤
      ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
        ENNReal.ofReal ((2 / κ) * I_k + ‖TauCeti.W1p.gradient v‖ ^ 2) := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hs_pos : 0 < s := by rw [hs_eq]; exact div_pos two_pos h1mα_pos
  have hwt_asm : AEStronglyMeasurable wt μΩ :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.value v)).congr hv_ae
  have hwt_mem2 : MemLp wt 2 μΩ := (Lp.memLp (TauCeti.W1p.value v)).ae_eq hv_ae
  have hp_split : p = 2 * α + s * (1 - α) := by
    rw [hp_eq, hs_eq]; field_simp [h1mα_pos.ne']; ring
  have hsplit : ∀ x, ‖wt x‖ₑ ^ p = ‖wt x‖ₑ ^ (2 * α) * ‖wt x‖ₑ ^ (s * (1 - α)) := fun x ↦ by
    rw [hp_split]
    exact ENNReal.rpow_add_of_nonneg (2 * α) (s * (1 - α)) (by positivity) (by positivity)
  simp_rw [hsplit]
  have hPQ : (α⁻¹).HolderConjugate ((1 - α)⁻¹) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by rw [one_lt_inv_iff₀]; exact ⟨hα_pos, by linarith⟩,
      by rw [inv_inv, inv_inv, add_sub_cancel]⟩
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μΩ hPQ
    (hwt_asm.eNorm.pow_const (2 * α)) (hwt_asm.eNorm.pow_const (s * (1 - α)))
  have hP_simp : (fun x ↦ (‖wt x‖ₑ ^ (2 * α)) ^ α⁻¹) = fun x ↦ ‖wt x‖ₑ ^ (2 : ℝ) := by
    funext x; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hα_pos.ne']
  have hQ_simp : (fun x ↦ (‖wt x‖ₑ ^ (s * (1 - α))) ^ (1 - α)⁻¹) = fun x ↦ ‖wt x‖ₑ ^ s := by
    funext x; rw [← ENNReal.rpow_mul]; congr 1; field_simp [h1mα_pos.ne']
  rw [hP_simp, hQ_simp, one_div, inv_inv, one_div, inv_inv] at hHolder
  have hL2_slice : ∫ x in ↑Ω, (wt x) ^ 2 ≤ (2 / κ) * I_k := by
    have h2 := mul_le_mul_of_nonneg_left hL2t (show (0 : ℝ) ≤ 2 / κ by positivity)
    calc ∫ x in ↑Ω, (wt x) ^ 2
        = (2 / κ) * ((κ / 2) * ∫ x in ↑Ω, (wt x) ^ 2) := by field_simp [hκ.ne']
      _ ≤ (2 / κ) * I_k := h2
  have hF1 : (∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ (2 : ℝ)) ^ α ≤
      ENNReal.ofReal ((2 / κ) * I_k) ^ α := by
    refine ENNReal.rpow_le_rpow ?_ hα_pos.le
    have heq_l2 : ∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x in ↑Ω, (wt x) ^ 2) := by
      have hint_sq : Integrable (fun x ↦ (wt x) ^ 2) μΩ := by
        simpa only [Real.norm_eq_abs, sq_abs] using hwt_mem2.norm.integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal (hwt_nn _), ENNReal.ofReal_rpow_of_nonneg (hwt_nn _)
        zero_le_two, Real.rpow_two]
    rw [heq_l2]
    exact ENNReal.ofReal_le_ofReal hL2_slice
  have hF2_slice : (∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ s) ^ (1 - α) ≤
      ENNReal.ofReal (C_S' ^ 2) *
        ENNReal.ofReal ((2 / κ) * I_k + ‖TauCeti.W1p.gradient v‖ ^ 2) := by
    have hpow_eq : (∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ s) ^ (1 - α) =
        (eLpNorm wt (ENNReal.ofReal s) μΩ) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs_pos).ne'
        ENNReal.ofReal_ne_top hwt_asm, ENNReal.toReal_ofReal hs_pos.le,
        ← ENNReal.rpow_mul]
      congr 1; rw [hs_eq]; field_simp [h1mα_pos.ne']
    rw [hpow_eq, ← eLpNorm_congr_ae hv_ae]
    have hCS_le' : (C_S : ℝ≥0∞) ≤ ENNReal.ofReal C_S' := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hCS_le
    have hsob' : eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal s) μΩ ≤
        ENNReal.ofReal C_S' * ENNReal.ofReal ‖v‖ := by
      rw [ofReal_norm]
      exact (hC_S v).trans (mul_le_mul' hCS_le' le_rfl)
    have hv_sq : ‖v‖ ^ 2 ≤ (2 / κ) * I_k + ‖TauCeti.W1p.gradient v‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v]
      have hval_sq : ‖TauCeti.W1p.value v‖ ^ 2 = ∫ x in ↑Ω, (wt x) ^ 2 := by
        have h1 : ‖TauCeti.W1p.value v‖ ^ 2 = ∫ x in ↑Ω, ‖TauCeti.W1p.value v x‖ ^ 2 := by
          simpa only [real_inner_self_eq_norm_sq] using
            L2.inner_def (𝕜 := ℝ) (TauCeti.W1p.value v) (TauCeti.W1p.value v)
        rw [h1]
        refine integral_congr_ae (hv_ae.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx, Real.norm_eq_abs, sq_abs]
      linarith
    calc (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal s) μΩ) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal C_S' * ENNReal.ofReal ‖v‖) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hsob' zero_le_two
      _ = ENNReal.ofReal C_S' ^ (2 : ℝ) * ENNReal.ofReal ‖v‖ ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
      _ = ENNReal.ofReal (C_S' ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hC_S'_pos.le zero_le_two,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two, Real.rpow_two]
      _ ≤ ENNReal.ofReal (C_S' ^ 2) *
            ENNReal.ofReal ((2 / κ) * I_k + ‖TauCeti.W1p.gradient v‖ ^ 2) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hv_sq)
  calc ∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ (2 * α) * ‖wt x‖ₑ ^ (s * (1 - α))
      ≤ (∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ (2 : ℝ)) ^ α * (∫⁻ x in ↑Ω, ‖wt x‖ₑ ^ s) ^ (1 - α) := hHolder
    _ ≤ ENNReal.ofReal ((2 / κ) * I_k) ^ α *
          (ENNReal.ofReal (C_S' ^ 2) *
            ENNReal.ofReal ((2 / κ) * I_k + ‖TauCeti.W1p.gradient v‖ ^ 2)) :=
        mul_le_mul' hF1 hF2_slice
    _ = ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
          ENNReal.ofReal ((2 / κ) * I_k + ‖TauCeti.W1p.gradient v‖ ^ 2) := by ring

private lemma parabolic_eLpNorm_of_slice_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ α p C_S' I_k : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hα_pos : 0 < α)
    (hp_eq : p = 2 + 2 * α) (hC_S'_pos : 0 < C_S') (hI_nn : 0 ≤ I_k)
    {w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw_asm : AEStronglyMeasurable w (parabolicCylinderMeasure ↑Ω T))
    {g : ℝ → ℝ} (hg_nn : ∀ t, 0 ≤ g t)
    (hg_int : IntegrableOn g (Ioo 0 T) volume)
    (hg_le : ∫ t in Ioo 0 T, g t ≤ I_k)
    (hslice_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∫⁻ x in ↑Ω, ‖w (x, t)‖ₑ ^ p ≤
        ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
          ENNReal.ofReal ((2 / κ) * I_k + g t)) :
    eLpNorm w (ENNReal.ofReal p) (parabolicCylinderMeasure ↑Ω T) ≤
      ENNReal.ofReal (((2 / κ) ^ α * C_S' ^ 2 * (2 * T / κ + 1)) ^ p⁻¹ * √I_k) := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let μ_Q := parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have hp_pos : 0 < p := by linarith
  let K_par : ℝ := (2 / κ) ^ α * C_S' ^ 2 * (2 * T / κ + 1)
  have hK_pos : 0 < K_par := by positivity
  have hprod_eq : ∫⁻ z, ‖w z‖ₑ ^ p ∂μ_Q =
      ∫⁻ t in Ioo 0 T, ∫⁻ x in ↑Ω, ‖w (x, t)‖ₑ ^ p := by
    have hae_m : AEMeasurable (fun z ↦ ‖w z‖ₑ ^ p)
        (μΩ.prod (volume.restrict (Ioo 0 T))) := by
      rw [← parabolicCylinderMeasure_def]
      exact hw_asm.eNorm.pow_const p
    rw [show μ_Q = μΩ.prod (volume.restrict (Ioo 0 T)) from
        parabolicCylinderMeasure_def _ _, lintegral_prod_symm _ hae_m]
  have hsum_int : IntegrableOn (fun t ↦ (2 / κ) * I_k + g t) (Ioo 0 T) volume :=
    (integrable_const _).add hg_int
  have hsum_le : ∫ t in Ioo 0 T, ((2 / κ) * I_k + g t) ≤ (2 * T / κ + 1) * I_k := by
    rw [integral_add (integrable_const _) hg_int, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
    have : T * ((2 / κ) * I_k) + I_k = (2 * T / κ + 1) * I_k := by ring
    linarith [hg_le]
  have hl_p_le : ∫⁻ z, ‖w z‖ₑ ^ p ∂μ_Q ≤ ENNReal.ofReal (K_par * I_k ^ (α + 1)) := by
    rw [hprod_eq]
    calc ∫⁻ t in Ioo 0 T, ∫⁻ x in ↑Ω, ‖w (x, t)‖ₑ ^ p
        ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
            ENNReal.ofReal ((2 / κ) * I_k + g t) := lintegral_mono_ae hslice_le
      _ = ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
            ∫⁻ t in Ioo 0 T, ENNReal.ofReal ((2 / κ) * I_k + g t) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hα_pos.le ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
            ENNReal.ofReal (∫ t in Ioo 0 T, ((2 / κ) * I_k + g t)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hsum_int
            (.of_forall fun t ↦ add_nonneg (by positivity) (hg_nn t))]
      _ ≤ ENNReal.ofReal ((2 / κ) * I_k) ^ α * ENNReal.ofReal (C_S' ^ 2) *
            ENNReal.ofReal ((2 * T / κ + 1) * I_k) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum_le)
      _ = ENNReal.ofReal (K_par * I_k ^ (α + 1)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hα_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
          congr 1
          rw [Real.mul_rpow (by positivity) hI_nn, Real.rpow_add_one' hI_nn (by linarith)]
          dsimp only [K_par]; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hw_asm, ENNReal.toReal_ofReal hp_pos.le, one_div]
  calc (∫⁻ z, ‖w z‖ₑ ^ p ∂μ_Q) ^ p⁻¹
      ≤ (ENNReal.ofReal (K_par * I_k ^ (α + 1))) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow hl_p_le (inv_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal ((K_par * I_k ^ (α + 1)) ^ p⁻¹) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal (K_par ^ p⁻¹ * √I_k) := by
        congr 1
        rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hI_nn _), ← Real.rpow_mul hI_nn,
          Real.sqrt_eq_rpow]
        congr 2; rw [hp_eq]; field_simp [hp_pos.ne']; ring

private lemma parabolic_sobolev_eLpNorm_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ α s p C_S' : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (hα_pos : 0 < α) (h1mα_pos : 0 < 1 - α)
    (hs_eq : s = 2 / (1 - α)) (hp_eq : p = 2 + 2 * α)
    (hC_S'_pos : 0 < C_S') {C_S : ℝ≥0} (hCS_le : (C_S : ℝ) ≤ C_S')
    (hC_S : ∀ v : TauCeti.W1p volume Ω 2,
      eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ C_S * ‖v‖ₑ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hu_l2 : MemLp u 2 (parabolicCylinderMeasure ↑Ω T))
    (huH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    {k I_k : ℝ} (hk : 0 ≤ k) (hI_nn : 0 ≤ I_k)
    (hL2_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (κ / 2) * ∫ x in ↑Ω, (max (u (x, t) - k) 0) ^ 2 ≤ I_k)
    (hG_int : IntegrableOn (fun t ↦
      ‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t))‖ ^ 2)
      (Ioo 0 T) volume)
    (hG_le : ∫ t in Ioo 0 T,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t))‖ ^ 2 ≤
      I_k) :
    eLpNorm (fun z ↦ max (u z - k) 0) (ENNReal.ofReal p) (parabolicCylinderMeasure ↑Ω T) ≤
      ENNReal.ofReal (((2 / κ) ^ α * C_S' ^ 2 * (2 * T / κ + 1)) ^ p⁻¹ * √I_k) := by
  have hw_asm : AEStronglyMeasurable (fun z ↦ max (u z - k) 0)
      (parabolicCylinderMeasure ↑Ω T) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hu_l2.aestronglyMeasurable.sub aestronglyMeasurable_const)
  refine parabolic_eLpNorm_of_slice_le hΩ hT hκ hα_pos hp_eq hC_S'_pos hI_nn hw_asm
    (fun _ ↦ sq_nonneg _) hG_int hG_le ?_
  filter_upwards [huH1_val, hL2_ae] with t hvt hL2t
  have hvt_ae : (TauCeti.W1p.value
      (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t)) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ max (u (x, t) - k) 0 := by
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk (uH1 t), hvt]
      with x h1 h2
    rw [h1, h2]
  exact sobolev_slice_rpow_le hκ hα_pos h1mα_pos hs_eq hp_eq hC_S'_pos hCS_le hC_S
    (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t))
    (fun x ↦ max (u (x, t) - k) 0) (fun _ ↦ le_max_right _ _) hvt_ae hL2t

private lemma triple_holder_enorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F u u_m : α → ℝ} {p q k : ℝ} (hp2 : 2 < p) (hq4 : 4 < q)
    (hFq : MemLp F (ENNReal.ofReal q) μ)
    (hu_m_meas : Measurable u_m) (hu_m_ae : u =ᵐ[μ] u_m)
    (hw_asm : AEStronglyMeasurable (fun z ↦ max (u z - k) 0) μ)
    (hFw_int : Integrable (fun z ↦ |F z| * max (u z - k) 0) μ) :
    ENNReal.ofReal (∫ z, |F z| * max (u z - k) 0 ∂μ) ≤
      eLpNorm (fun z ↦ max (u z - k) 0) (ENNReal.ofReal p) μ *
        eLpNorm F (ENNReal.ofReal q) μ *
        (μ {z | k < u_m z}) ^ (1 - q⁻¹ - p⁻¹) := by
  let w : α → ℝ := fun z ↦ max (u z - k) 0
  have hw_nn : ∀ z, 0 ≤ w z := fun _ ↦ le_max_right _ _
  let A_k : Set α := {z | k < u_m z}
  have hAk_meas : MeasurableSet A_k := measurableSet_lt measurable_const hu_m_meas
  have hp_pos : 0 < p := by linarith
  let p' : ℝ := p / (p - 1)
  have hp1_pos : 0 < p - 1 := by linarith
  have hp'_pos : 0 < p' := div_pos hp_pos hp1_pos
  have hp'_lt2 : p' < 2 := by dsimp only [p']; rw [div_lt_iff₀ hp1_pos]; linarith
  have hp'_ltq : p' < q := hp'_lt2.trans (by linarith)
  have hpp' : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    exact ⟨by linarith, by dsimp only [p']; field_simp [hp_pos.ne', hp1_pos.ne']; ring⟩
  let r₁ : ℝ := q / p'
  let r₂ : ℝ := (1 - p' / q)⁻¹
  have hr₁_gt1 : 1 < r₁ := (one_lt_div hp'_pos).mpr hp'_ltq
  have hr₁r₂ : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr₁_gt1, ?_⟩
    dsimp only [r₁, r₂]; rw [inv_inv, inv_div]; ring
  have hr₂_pos : 0 < r₂ := hr₁r₂.symm.pos
  have hI_eq : ENNReal.ofReal (∫ z, |F z| * w z ∂μ) =
      ∫⁻ z, ‖w z‖ₑ * (‖F z‖ₑ * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hFw_int
      (.of_forall fun z ↦ mul_nonneg (abs_nonneg _) (hw_nn z))]
    refine lintegral_congr_ae (hu_m_ae.mono fun z hz ↦ ?_)
    by_cases hzA : z ∈ A_k
    · simp only [w, indicator_of_mem hzA, mul_one, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (le_max_right (u z - k) 0), mul_comm]
    · have hle : u_m z ≤ k := not_lt.mp hzA
      have hw0 : max (u z - k) 0 = 0 := by rw [hz]; exact max_eq_right (sub_nonpos.mpr hle)
      simp [w, indicator_of_notMem hzA, hw0]
  rw [hI_eq]
  have h1A_m : AEMeasurable (A_k.indicator (fun _ ↦ (1 : ℝ≥0∞))) μ :=
    (measurable_const.indicator hAk_meas).aemeasurable
  have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpp' hw_asm.eNorm
    (hFq.aestronglyMeasurable.eNorm.mul h1A_m)
  have h1A_pow : ∀ (e : ℝ), 0 < e →
      ∀ z, (A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ e =
        A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := fun e he z ↦ by
    by_cases hz : z ∈ A_k <;> simp [hz, ENNReal.zero_rpow_of_pos he]
  have hF_ind_eq : ∫⁻ z, (‖F z‖ₑ * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ p' ∂μ =
      ∫⁻ z, ‖F z‖ₑ ^ p' * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ :=
    lintegral_congr fun z ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp'_pos.le, h1A_pow p' hp'_pos z]
  have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr₁r₂
    (hFq.aestronglyMeasurable.eNorm.pow_const p') h1A_m
  have hF_q_eq : (∫⁻ z, (‖F z‖ₑ ^ p') ^ r₁ ∂μ) ^ (1 / r₁) =
      (∫⁻ z, ‖F z‖ₑ ^ q ∂μ) ^ (p' / q) := by
    have hfn : (fun z ↦ (‖F z‖ₑ ^ p') ^ r₁) = fun z ↦ ‖F z‖ₑ ^ q := by
      funext z; rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r₁]; field_simp [hp'_pos.ne']
    rw [hfn, one_div]; congr 1; dsimp only [r₁]; rw [inv_div]
  have hA_r2_eq : (∫⁻ z, (A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ r₂ ∂μ) ^ (1 / r₂) =
      (μ A_k) ^ (1 - p' / q) := by
    rw [lintegral_congr (h1A_pow r₂ hr₂_pos),
      show (fun _ : α ↦ (1 : ℝ≥0∞)) = (1 : α → ℝ≥0∞) from rfl,
      lintegral_indicator_one hAk_meas, one_div]
    congr 1; dsimp only [r₂]; rw [inv_inv]
  rw [hF_q_eq, hA_r2_eq] at hH2
  have hStep2 : (∫⁻ z, (‖F z‖ₑ * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ p' ∂μ) ^ (1 / p') ≤
      eLpNorm F (ENNReal.ofReal q) μ * (μ A_k) ^ (1 - q⁻¹ - p⁻¹) := by
    rw [hF_ind_eq]
    calc (∫⁻ z, ‖F z‖ₑ ^ p' * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ) ^ (1 / p')
        ≤ ((∫⁻ z, ‖F z‖ₑ ^ q ∂μ) ^ (p' / q) * (μ A_k) ^ (1 - p' / q)) ^ (1 / p') :=
          ENNReal.rpow_le_rpow hH2 (by positivity)
      _ = ((∫⁻ z, ‖F z‖ₑ ^ q ∂μ) ^ (p' / q)) ^ (1 / p') *
            ((μ A_k) ^ (1 - p' / q)) ^ (1 / p') :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = eLpNorm F (ENNReal.ofReal q) μ * (μ A_k) ^ (1 - q⁻¹ - p⁻¹) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by linarith)).ne'
              ENNReal.ofReal_ne_top hFq.aestronglyMeasurable,
            ENNReal.toReal_ofReal (by linarith)]
          congr 2
          · field_simp [hp'_pos.ne']
          · dsimp only [p']; field_simp [hp_pos.ne', hp1_pos.ne', show q ≠ 0 by linarith]; ring
  have hw_eq : (∫⁻ z, ‖w z‖ₑ ^ p ∂μ) ^ (1 / p) = eLpNorm w (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hw_asm, ENNReal.toReal_ofReal hp_pos.le]
  calc ∫⁻ z, ‖w z‖ₑ * (‖F z‖ₑ * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ∂μ
      ≤ (∫⁻ z, ‖w z‖ₑ ^ p ∂μ) ^ (1 / p) *
          (∫⁻ z, (‖F z‖ₑ * A_k.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ p' ∂μ) ^ (1 / p') := hH1
    _ ≤ eLpNorm w (ENNReal.ofReal p) μ *
          (eLpNorm F (ENNReal.ofReal q) μ * (μ A_k) ^ (1 - q⁻¹ - p⁻¹)) := by
        rw [hw_eq]; exact mul_le_mul' le_rfl hStep2
    _ = eLpNorm w (ENNReal.ofReal p) μ * eLpNorm F (ENNReal.ofReal q) μ *
          (μ A_k) ^ (1 - q⁻¹ - p⁻¹) := by ring

private lemma exists_parabolic_sobolev_exponents {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℝ} (hq : lsuMoserThreshold N < q) :
    ∃ (α s p θ γ C_S' : ℝ) (C_S : ℝ≥0),
      0 < α ∧ 0 < 1 - α ∧ s = 2 / (1 - α) ∧ p = 2 + 2 * α ∧ 2 < p ∧
      0 < θ ∧ 1 < γ ∧ γ = p * θ ∧ θ = 1 - q⁻¹ - p⁻¹ ∧ 0 < C_S' ∧ (C_S : ℝ) ≤ C_S' ∧
      ∀ v : TauCeti.W1p volume Ω 2,
        eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ C_S * ‖v‖ₑ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hq4 : 4 < q := (four_le_lsuMoserThreshold N).trans_lt hq
  have hqN : 1 + (N : ℝ) / 2 < q := (one_add_half_lt_lsuMoserThreshold N).trans hq
  have hq1_pos : 0 < q - 1 := by linarith
  have hinv_lt_half : (q - 1)⁻¹ < (1 : ℝ) / 2 := by
    rw [inv_lt_comm₀ hq1_pos (by positivity)]; norm_num; linarith
  have hinv_lt_2N : (q - 1)⁻¹ < 2 / (N : ℝ) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hq1_pos hN_pos]; linarith
  let α : ℝ := ((q - 1)⁻¹ + min ((1 : ℝ) / 2) (2 / (N : ℝ))) / 2
  have hα_gt : (q - 1)⁻¹ < α := by
    dsimp only [α]; linarith [lt_min hinv_lt_half hinv_lt_2N]
  have hα_lt_min : α < min ((1 : ℝ) / 2) (2 / (N : ℝ)) := by
    dsimp only [α]; linarith [lt_min hinv_lt_half hinv_lt_2N]
  have hα_pos : 0 < α := (inv_pos.mpr hq1_pos).trans hα_gt
  have hα_lt_half : α < (1 : ℝ) / 2 := hα_lt_min.trans_le (min_le_left _ _)
  have hα_lt_2N : α < 2 / (N : ℝ) := hα_lt_min.trans_le (min_le_right _ _)
  have h1mα_pos : 0 < 1 - α := by linarith
  have hqα : 1 < (q - 1) * α := by
    have := mul_lt_mul_of_pos_left hα_gt hq1_pos
    rwa [mul_inv_cancel₀ hq1_pos.ne'] at this
  let s : ℝ := 2 / (1 - α)
  have hs_pos : 0 < s := div_pos two_pos h1mα_pos
  have hgap : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal s)⁻¹ + (N : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    have hs_inv : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal s⁻¹ :=
      (ENNReal.ofReal_inv_of_pos hs_pos).symm
    have hN_inv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
    rw [h2, hs_inv, hN_inv, ← ENNReal.ofReal_add (inv_nonneg.mpr hs_pos.le)
      (inv_nonneg.mpr hN_pos.le)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hsinv_eq : s⁻¹ = (1 - α) / 2 := by dsimp only [s]; field_simp
    rw [hsinv_eq]
    have hα_N : α / 2 < (N : ℝ)⁻¹ := by
      rw [div_lt_iff₀ two_pos, ← div_eq_inv_mul]
      simpa [mul_comm] using hα_lt_2N
    linarith
  obtain ⟨C_S, hC_S⟩ := exists_subcritical_sobolev_eLpNorm_le hN hΩ ENNReal.ofReal_ne_top hgap
  let C_S' : ℝ := max (C_S : ℝ) 1
  have hC_S'_pos : 0 < C_S' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let p : ℝ := 2 + 2 * α
  have hp_gt2 : 2 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  let θ : ℝ := 1 - q⁻¹ - p⁻¹
  let γ : ℝ := p * θ
  have hγ : 1 < γ := by
    have hγ_eq : γ = 1 + (2 / q) * ((q - 1) * α - 1) := by
      dsimp only [γ, θ, p]
      field_simp [show q ≠ 0 by linarith, hp_pos.ne']
      ring
    rw [hγ_eq]
    have hpos_term : 0 < (2 / q) * ((q - 1) * α - 1) :=
      mul_pos (div_pos two_pos (by linarith)) (sub_pos.mpr hqα)
    linarith
  have hθ_pos : 0 < θ := by
    by_contra hle
    have : γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_pos.le (not_lt.mp hle)
    linarith
  exact ⟨α, s, p, θ, γ, C_S', C_S, hα_pos, h1mα_pos, rfl, rfl, hp_gt2, hθ_pos, hγ, rfl, rfl,
    hC_S'_pos, le_max_left _ _, hC_S⟩

private lemma level_decay_from_eLpNorm_and_holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {F u u_m : α → ℝ} {p q θ γ C_par k h I_k : ℝ}
    (hp_pos : 0 < p) (hθ_pos : 0 < θ) (hγ_eq : γ = p * θ)
    (hC_par_pos : 0 < C_par) (hI_nn : 0 ≤ I_k) (hkh : k < h)
    (hFq : MemLp F (ENNReal.ofReal q) μ)
    (hu_m_meas : Measurable u_m) (hu_m_ae : u =ᵐ[μ] u_m)
    (hw_asm : AEStronglyMeasurable (fun z ↦ max (u z - k) 0) μ)
    (hw_Lp_le : eLpNorm (fun z ↦ max (u z - k) 0) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C_par * √I_k))
    (hIk_enorm : ENNReal.ofReal I_k ≤
      eLpNorm (fun z ↦ max (u z - k) 0) (ENNReal.ofReal p) μ *
        eLpNorm F (ENNReal.ofReal q) μ * (μ {z | k < u_m z}) ^ θ) :
    μ.real {z | h < u_m z} ≤
      (C_par ^ 2 * (eLpNorm F (ENNReal.ofReal q) μ).toReal / (h - k)) ^ p *
        (μ.real {z | k < u_m z}) ^ γ := by
  let w : α → ℝ := fun z ↦ max (u z - k) 0
  let A_k : Set α := {z | k < u_m z}
  let A_h : Set α := {z | h < u_m z}
  let Fnorm : ℝ := (eLpNorm F (ENNReal.ofReal q) μ).toReal
  have hFnorm_nn : 0 ≤ Fnorm := ENNReal.toReal_nonneg
  have hF_enorm_eq : eLpNorm F (ENNReal.ofReal q) μ = ENNReal.ofReal Fnorm :=
    (ENNReal.ofReal_toReal hFq.eLpNorm_ne_top).symm
  have hAk_enorm_eq : μ A_k = ENNReal.ofReal (μ.real A_k) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ A_k)).symm
  have hIk_real : I_k ≤ C_par * √I_k * Fnorm * (μ.real A_k) ^ θ := by
    have h1 : ENNReal.ofReal I_k ≤
        ENNReal.ofReal (C_par * √I_k * Fnorm * (μ.real A_k) ^ θ) := by
      calc ENNReal.ofReal I_k
          ≤ eLpNorm w (ENNReal.ofReal p) μ * eLpNorm F (ENNReal.ofReal q) μ *
              (μ A_k) ^ θ := hIk_enorm
        _ ≤ ENNReal.ofReal (C_par * √I_k) * ENNReal.ofReal Fnorm *
              (ENNReal.ofReal (μ.real A_k)) ^ θ := by
            rw [hF_enorm_eq, hAk_enorm_eq]
            exact mul_le_mul' (mul_le_mul' hw_Lp_le le_rfl) le_rfl
        _ = ENNReal.ofReal (C_par * √I_k * Fnorm * (μ.real A_k) ^ θ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hθ_pos.le,
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hsqrtI_le : √I_k ≤ C_par * Fnorm * (μ.real A_k) ^ θ := by
    by_cases h0 : I_k = 0
    · rw [h0, Real.sqrt_zero]; positivity
    · have hpos : 0 < I_k := lt_of_le_of_ne hI_nn (Ne.symm h0)
      have hs_pos' : 0 < √I_k := Real.sqrt_pos.mpr hpos
      have hmul : √I_k * √I_k ≤ √I_k * (C_par * Fnorm * (μ.real A_k) ^ θ) := by
        rw [Real.mul_self_sqrt hI_nn]; linarith
      exact le_of_mul_le_mul_left hmul hs_pos'
  have hw_Lp_final : eLpNorm w (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ) :=
    hw_Lp_le.trans (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_left hsqrtI_le hC_par_pos.le
      linarith [show C_par * (C_par * Fnorm * (μ.real A_k) ^ θ) =
        C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ by ring]))
  let w_m : α → ℝ := fun z ↦ max (u_m z - k) 0
  have hwm_ae : w =ᵐ[μ] w_m := hu_m_ae.mono fun z hz ↦ by dsimp only [w, w_m]; rw [hz]
  have hhk_pos : 0 < h - k := sub_pos.mpr hkh
  have hcheb : ENNReal.ofReal ((h - k) ^ p) * μ A_h ≤ (eLpNorm w (ENNReal.ofReal p) μ) ^ p := by
    have hsub : A_h ⊆ {z | ENNReal.ofReal ((h - k) ^ p) ≤ ‖w_m z‖ₑ ^ p} := by
      intro z hz
      have h1 : h - k ≤ w_m z := le_max_of_le_left (by linarith [show h < u_m z from hz])
      change ENNReal.ofReal ((h - k) ^ p) ≤ ‖w_m z‖ₑ ^ p
      dsimp only [w_m]
      rw [Real.eNorm_eq_ofReal (le_max_right (u_m z - k) 0),
        ENNReal.ofReal_rpow_of_nonneg (le_max_right (u_m z - k) 0) hp_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hhk_pos.le h1 hp_pos.le)
    have hwm_meas : Measurable w_m := (hu_m_meas.sub measurable_const).max measurable_const
    have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
      (hwm_meas.eNorm.aemeasurable.pow_const p) (ENNReal.ofReal ((h - k) ^ p))
    have hlp_pow : (eLpNorm w (ENNReal.ofReal p) μ) ^ p = ∫⁻ z, ‖w_m z‖ₑ ^ p ∂μ := by
      rw [eLpNorm_congr_ae hwm_ae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top (hw_asm.congr hwm_ae),
        ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
        ENNReal.rpow_one]
    rw [hlp_pow]
    exact (mul_le_mul' le_rfl (measure_mono hsub)).trans hmark
  have hcheb_real : (h - k) ^ p * μ.real A_h ≤
      (C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ) ^ p := by
    have h1 : ENNReal.ofReal ((h - k) ^ p * μ.real A_h) ≤
        ENNReal.ofReal ((C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ) ^ p) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hhk_pos.le _), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ A_h)]
      calc ENNReal.ofReal ((h - k) ^ p) * μ A_h
          ≤ (eLpNorm w (ENNReal.ofReal p) μ) ^ p := hcheb
        _ ≤ (ENNReal.ofReal (C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ)) ^ p :=
            ENNReal.rpow_le_rpow hw_Lp_final hp_pos.le
        _ = ENNReal.ofReal ((C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ) ^ p) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hdiv : μ.real A_h ≤ (C_par ^ 2 * Fnorm * (μ.real A_k) ^ θ) ^ p / (h - k) ^ p :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hhk_pos p)).mpr (by linarith)
  refine hdiv.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg measureReal_nonneg _),
    mul_div_right_comm, ← Real.div_rpow (by positivity) hhk_pos.le,
    ← Real.rpow_mul measureReal_nonneg]
  congr 2; rw [hγ_eq]; ring

private lemma parabolic_sobolev_level_decay_at {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q α s p θ γ C_S' : ℝ} {C_S : ℝ≥0}
    (hT : 0 < T) (hκ : 0 < κ) (hq4 : 4 < q)
    (hα_pos : 0 < α) (h1mα_pos : 0 < 1 - α)
    (hs_eq : s = 2 / (1 - α)) (hp_eq : p = 2 + 2 * α) (hp_gt2 : 2 < p)
    (hθ_pos : 0 < θ) (hγ_eq : γ = p * θ) (hθ_eq : θ = 1 - q⁻¹ - p⁻¹)
    (hC_S'_pos : 0 < C_S') (hCS_le : (C_S : ℝ) ≤ C_S')
    (hC_S : ∀ v : TauCeti.W1p volume Ω 2,
      eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ C_S * ‖v‖ₑ)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u u_m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1)
    (hFq : MemLp F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T))
    (hu_m_meas : Measurable u_m)
    (hu_m_ae : u =ᵐ[parabolicCylinderMeasure ↑Ω T] u_m)
    {k h : ℝ} (hk : 0 ≤ k) (hkh : k < h)
    (hu₀_lek : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), u₀ x ≤ k) :
    (parabolicCylinderMeasure ↑Ω T).real {z | h < u_m z} ≤
      ((((2 / κ) ^ α * C_S' ^ 2 * (2 * T / κ + 1)) ^ p⁻¹) ^ 2 *
          (eLpNorm F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T)).toReal / (h - k)) ^ p *
        ((parabolicCylinderMeasure ↑Ω T).real {z | k < u_m z}) ^ γ := by
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hp_pos : 0 < p := by linarith
  have hC_par_pos : 0 < ((2 / κ) ^ α * C_S' ^ 2 * (2 * T / κ + 1)) ^ p⁻¹ :=
    Real.rpow_pos_of_pos (by positivity) _
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hu_l2 := hsol'.2.2.2.2.1
  have huH1_val := hsol'.2.2.2.2.2.2.1
  have hF2 : MemLp F 2 (parabolicCylinderMeasure ↑Ω T) := by
    refine hFq.mono_exponent ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have htr := truncation_energy_inequalities hN hΩ hT hκ hsol hF2 hk hu₀_lek
  have hw_asm : AEStronglyMeasurable (fun z ↦ max (u z - k) 0)
      (parabolicCylinderMeasure ↑Ω T) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hu_l2.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hI_nn : 0 ≤ ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T :=
    integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (le_max_right _ _)
  have hwk_mem2 : MemLp (fun z ↦ max (u z - k) 0) 2 (parabolicCylinderMeasure ↑Ω T) := by
    refine hu_l2.norm.mono' hw_asm (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (by linarith [le_abs_self (u z)]) (abs_nonneg _)
  have hFw_int : Integrable (fun z ↦ |F z| * max (u z - k) 0) (parabolicCylinderMeasure ↑Ω T) :=
    hF2.norm.integrable_mul hwk_mem2
  have hw_Lp_le :=
    parabolic_sobolev_eLpNorm_le hΩ hT hκ hα_pos h1mα_pos hs_eq hp_eq hC_S'_pos hCS_le
      hC_S hu_l2 huH1_val hk hI_nn htr.1 htr.2.1 htr.2.2
  have hIk_enorm : ENNReal.ofReal (∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T) ≤
      eLpNorm (fun z ↦ max (u z - k) 0) (ENNReal.ofReal p) (parabolicCylinderMeasure ↑Ω T) *
        eLpNorm F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T) *
        (parabolicCylinderMeasure ↑Ω T {z | k < u_m z}) ^ θ := by
    rw [hθ_eq]
    exact triple_holder_enorm_le hp_gt2 hq4 hFq hu_m_meas hu_m_ae hw_asm hFw_int
  exact level_decay_from_eLpNorm_and_holder hp_pos hθ_pos hγ_eq hC_par_pos hI_nn hkh
    hFq hu_m_meas hu_m_ae hw_asm hw_Lp_le hIk_enorm

private lemma parabolic_sobolev_level_decay {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q) :
    ∃ (p γ C_d : ℝ), 2 < p ∧ 1 < γ ∧ 0 < C_d ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u u_m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
        {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
          (volume.restrict (Ioo (0 : ℝ) T))}
        {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))},
        IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1 →
        MemLp F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T) →
        Measurable u_m →
        u =ᵐ[parabolicCylinderMeasure ↑Ω T] u_m →
        ∀ {M₀ : ℝ}, 0 ≤ M₀ →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), u₀ x ≤ M₀) →
        ∀ k h : ℝ, M₀ ≤ k → k < h →
          (parabolicCylinderMeasure ↑Ω T).real {z | h < u_m z} ≤
            (C_d * (eLpNorm F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T)).toReal /
              (h - k)) ^ p *
              ((parabolicCylinderMeasure ↑Ω T).real {z | k < u_m z}) ^ γ := by
  have hq4 : 4 < q := (four_le_lsuMoserThreshold N).trans_lt hq
  obtain ⟨α, s, p, θ, γ, C_S', C_S, hα_pos, h1mα_pos, hs_eq, hp_eq, hp_gt2,
    hθ_pos, hγ, hγ_eq, hθ_eq, hC_S'_pos, hCS_le, hC_S⟩ :=
    exists_parabolic_sobolev_exponents hN hΩ hq
  refine ⟨p, γ, (((2 / κ) ^ α * C_S' ^ 2 * (2 * T / κ + 1)) ^ p⁻¹) ^ 2, hp_gt2, hγ,
    sq_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro u₀ β F u u_m uLinftyL2 uH1 hsol hFq hu_m_meas hu_m_ae M₀ hM₀ hu₀_le k h hkM₀ hkh
  exact parabolic_sobolev_level_decay_at hN hΩ hT hκ hq4 hα_pos h1mα_pos hs_eq hp_eq hp_gt2
    hθ_pos hγ_eq hθ_eq hC_S'_pos hCS_le hC_S hsol hFq hu_m_meas hu_m_ae (hM₀.trans hkM₀) hkh
    (hu₀_le.mono fun _ hx ↦ hx.trans hkM₀)

/-! ### One-sided `L^∞` bound, sign symmetry, and main theorem proof -/

private lemma ae_upper_bound_of_weakDampedNeumann {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
        {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
          (volume.restrict (Ioo (0 : ℝ) T))}
        {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))},
        IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1 →
        MemLp F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T) →
        ∀ {M₀ : ℝ}, 0 ≤ M₀ →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), u₀ x ≤ M₀) →
        ∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T,
          u z ≤ M₀ + C * (eLpNorm F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T)).toReal := by
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  obtain ⟨p, γ, C_d, hp2, hγ, hCd_pos, hdecay⟩ :=
    parabolic_sobolev_level_decay hN hΩ hT hκ hq
  have hp_pos : 0 < p := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  let μ_Q := parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T
  let C_raw : ℝ := C_d * (μ_Q.real univ) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1))
  let C : ℝ := max C_raw 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro u₀ β F u uLinftyL2 uH1 hsol hFq M₀ hM₀ hu₀_le
  have hu_asm := (isWeakDampedNeumannSolution_iff.mp hsol).2.2.2.2.1.aestronglyMeasurable
  let u_m := hu_asm.mk u
  have hu_m_meas : Measurable u_m := hu_asm.stronglyMeasurable_mk.measurable
  have hu_m_ae : u =ᵐ[μ_Q] u_m := hu_asm.ae_eq_mk
  let Fnorm : ℝ := (eLpNorm F (ENNReal.ofReal q) μ_Q).toReal
  have hFnorm_nn : 0 ≤ Fnorm := ENNReal.toReal_nonneg
  let φ : ℝ → ℝ := fun t ↦ μ_Q.real {z | t < u_m z}
  have hφ_anti : Antitone φ := fun a b hab ↦
    measureReal_mono (fun z hz ↦ lt_of_le_of_lt hab hz)
  have hφ_nn : ∀ t, 0 ≤ φ t := fun _ ↦ measureReal_nonneg
  have hφ_le_univ : φ M₀ ≤ μ_Q.real univ := measureReal_mono (subset_univ _)
  have hnull_eps : ∀ ε : ℝ, 0 < ε → μ_Q {z | M₀ + C * (Fnorm + ε) < u_m z} = 0 := by
    intro ε hε
    let B : ℝ := C_d * (Fnorm + ε)
    have hB_pos : 0 < B := mul_pos hCd_pos (by linarith)
    have hB_decay : ∀ k h, M₀ ≤ k → k < h → φ h ≤ (B / (h - k)) ^ p * (φ k) ^ γ := by
      intro k h hkM₀ hkh
      refine (hdecay hsol hFq hu_m_meas hu_m_ae hM₀ hu₀_le k h hkM₀ hkh).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hφ_nn k) _)
      refine Real.rpow_le_rpow (by positivity) ?_ hp_pos.le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hCd_pos.le) (sub_pos.mpr hkh).le
    have hst := stampacchia_iteration hφ_anti hφ_nn hB_pos hp_pos hγ hB_decay
    have hle_level : M₀ + B * (φ M₀) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1)) ≤
        M₀ + C * (Fnorm + ε) := by
      have hpow_le : (φ M₀) ^ ((γ - 1) / p) ≤ (μ_Q.real univ) ^ ((γ - 1) / p) :=
        Real.rpow_le_rpow (hφ_nn _) hφ_le_univ (div_nonneg hγ1.le hp_pos.le)
      have h1 : B * (φ M₀) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1)) ≤
          C_raw * (Fnorm + ε) := by
        have h2 : B * (φ M₀) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1)) ≤
            B * (μ_Q.real univ) ^ ((γ - 1) / p) * (2 : ℝ) ^ (γ / (γ - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hB_pos.le)
            (Real.rpow_nonneg two_pos.le (γ / (γ - 1)))
        refine h2.trans_eq ?_
        dsimp only [B, C_raw]; ring
      have h2 : C_raw * (Fnorm + ε) ≤ C * (Fnorm + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      linarith
    have hφ0 : φ (M₀ + C * (Fnorm + ε)) = 0 :=
      le_antisymm ((hφ_anti hle_level).trans_eq hst) (hφ_nn _)
    exact (measureReal_eq_zero_iff (measure_ne_top μ_Q _)).mp hφ0
  have hnull_union : μ_Q {z | M₀ + C * Fnorm < u_m z} = 0 := by
    have hsub : {z | M₀ + C * Fnorm < u_m z} ⊆
        ⋃ n : ℕ, {z | M₀ + C * (Fnorm + ((n : ℝ) + 1)⁻¹) < u_m z} := by
      intro z hz
      have hgap : 0 < (u_m z - (M₀ + C * Fnorm)) / C := div_pos (sub_pos.mpr hz) hC_pos
      refine (exists_nat_one_div_lt hgap).elim fun n hn ↦ ?_
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hmul := mul_lt_mul_of_pos_left hn hC_pos
      rw [mul_div_cancel₀ _ hC_pos.ne', one_div] at hmul
      change M₀ + C * (Fnorm + ((n : ℝ) + 1)⁻¹) < u_m z
      rw [mul_add]; linarith
    exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hnull_eps _ (by positivity))
  have hum_le : ∀ᵐ z ∂μ_Q, u_m z ≤ M₀ + C * Fnorm := by
    rw [ae_iff]
    simpa only [not_le] using hnull_union
  filter_upwards [hu_m_ae, hum_le] with z hzu hzm
  linarith

private lemma value_of_eq_neg_ae_eq {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w₁ w₂ : TauCeti.W1p volume Ω 2} (hw : w₁ = -w₂) :
    (TauCeti.W1p.value w₁ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ -(TauCeti.W1p.value w₂ x) := by
  subst hw
  have hval_neg : TauCeti.W1p.value (-w₂) = -(TauCeti.W1p.value w₂) := by
    simpa only [TauCeti.W1p.valueL_apply] using
      map_neg (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) w₂
  rw [hval_neg]
  exact Lp.coeFn_neg (TauCeti.W1p.value w₂)

private lemma mul_integral_inner_gradient_of_eq_neg {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w₁ w₂ : TauCeti.W1p volume Ω 2} (hw : w₁ = -w₂)
    (c : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c * (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient w₁ x) (gradient ψ x)) =
      -(c * (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient w₂ x) (gradient ψ x))) := by
  subst hw
  have hgn : TauCeti.W1p.gradient (-w₂) = -(TauCeti.W1p.gradient w₂) := by
    simpa only [TauCeti.W1p.gradientL_apply] using
      map_neg (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) w₂
  rw [hgn, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient w₂)] with x hx
  rw [hx, Pi.neg_apply, inner_neg_left]

private lemma neg_weak_eq_of_eq {a b c d e a' b' c' d' e' κ φ0 : ℝ}
    (h1 : a' = -a) (h2 : b' = -b) (h3 : c' = -c) (h4 : d' = -d) (h5 : e' = -e)
    (hwk : -κ * a - κ * φ0 * b + c + d = e) :
    -κ * a' - κ * φ0 * b' + c' + d' = e' := by
  subst h1; subst h2; subst h3; subst h4; subst h5; linarith

private lemma isWeakDampedNeumannSolution_neg {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T κ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1) :
    IsWeakDampedNeumannSolution Ω T κ (fun x ↦ -u₀ x) β (fun z ↦ -F z) (fun z ↦ -u z)
      (-uLinftyL2) (-uH1) := by
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hΩ_bdd := hsol'.1
  have hT_pos := hsol'.2.1
  have hβ_nn := hsol'.2.2.1
  have hβu_int := hsol'.2.2.2.1
  have hu_l2 := hsol'.2.2.2.2.1
  have huL_val := hsol'.2.2.2.2.2.1
  have huH1_val := hsol'.2.2.2.2.2.2.1
  have hu₀_int := hsol'.2.2.2.2.2.2.2.1
  have hF_int := hsol'.2.2.2.2.2.2.2.2.1
  have hweak := hsol'.2.2.2.2.2.2.2.2.2
  rw [isWeakDampedNeumannSolution_iff]
  refine ⟨hΩ_bdd, hT_pos, hβ_nn, ?_, hu_l2.neg, ?_, ?_, hu₀_int.neg, hF_int.neg, ?_⟩
  · exact hβu_int.neg.congr (.of_forall fun z ↦ by dsimp only [Pi.neg_apply]; ring)
  · filter_upwards [Lp.coeFn_neg uLinftyL2, huL_val] with t hneg ht
    rw [hneg, Pi.neg_apply]
    filter_upwards [Lp.coeFn_neg (uLinftyL2 t), ht] with x hx1 hx2
    rw [hx1, Pi.neg_apply, hx2]
  · filter_upwards [Lp.coeFn_neg uH1, huH1_val] with t hneg ht
    filter_upwards [value_of_eq_neg_ae_eq hneg, ht] with x hx1 hx2
    rw [hx1, hx2]
  · intro φ hφ hφT ψ hψ
    have hwk := hweak φ hφ hφT ψ hψ
    have h1 : ∫ z, (-u z) * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
        -(∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have h2 : ∫ x in ↑Ω, (-u₀ x) * ψ x = -(∫ x in ↑Ω, u₀ x * ψ x) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have h3 : ∫ t in Ioo 0 T, φ t *
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient ((-uH1) t) x) (gradient ψ x)) =
        -(∫ t in Ioo 0 T, φ t *
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x))) := by
      rw [← integral_neg]
      exact integral_congr_ae ((Lp.coeFn_neg uH1).mono fun t ht ↦
        mul_integral_inner_gradient_of_eq_neg ht (φ t) ψ)
    have h4 : ∫ z, β z * (-u z) * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
        -(∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have h5 : ∫ z, (-F z) * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
        -(∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    exact neg_weak_eq_of_eq h1 h2 h3 h4 h5 hwk

/-- Complete proof under standard Lean axioms of the Ladyzhenskaya–Solonnikov–Ural'ceva parabolic
Neumann Moser `L^∞` a priori estimate. -/
theorem lsu_parabolicNeumann_moser_linfty_proof {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (β : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (F : Lp ℝ (ENNReal.ofReal q)
          (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
        (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uLinftyL2 : Lp
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
          ⊤ (volume.restrict (Ioo (0 : ℝ) T)))
        (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
        IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1 →
        ∃ u_top : Lp ℝ ⊤
          (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T),
          ((u_top : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) ∧
          ‖u_top‖ ≤ C * (‖u₀‖ + ‖F‖) := by
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  obtain ⟨C₁, hC₁_pos, hupper⟩ := ae_upper_bound_of_weakDampedNeumann hN hΩ hT hκ hq
  refine ⟨max 1 C₁, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro u₀ β F u uLinftyL2 uH1 hsol
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let μ_Q := parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T
  have hF_nn : 0 ≤ ‖F‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_nonneg
  have hu₀_ae_bd : ∀ᵐ x ∂μΩ, |u₀ x| ≤ ‖u₀‖ := by
    have htop : eLpNormEssSup (u₀ : _ → ℝ) μΩ ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u₀)]
      exact (Lp.memLp u₀).eLpNorm_ne_top
    filter_upwards [ae_le_eLpNormEssSup (f := (u₀ : _ → ℝ)) (μ := μΩ)]
      with x hx
    have hnorm : ‖u₀‖ = (eLpNormEssSup (u₀ : _ → ℝ) μΩ).toReal := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u₀)]
    rw [hnorm, ← Real.norm_eq_abs, ← toReal_eNorm]
    exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).mpr hx
  have hu₀_le : ∀ᵐ x ∂μΩ, u₀ x ≤ ‖u₀‖ :=
    hu₀_ae_bd.mono fun _ hx ↦ (le_abs_self _).trans hx
  have hneg_u₀_le : ∀ᵐ x ∂μΩ, -u₀ x ≤ ‖u₀‖ :=
    hu₀_ae_bd.mono fun _ hx ↦ (neg_le_abs _).trans hx
  have hF_norm_eq : (eLpNorm (F : _ → ℝ) (ENNReal.ofReal q) μ_Q).toReal = ‖F‖ :=
    (Lp.norm_def F).symm
  have hnegF_norm_eq : (eLpNorm (fun z ↦ -F z) (ENNReal.ofReal q) μ_Q).toReal = ‖F‖ := by
    rw [show (fun z ↦ -F z) = -(F : _ → ℝ) from rfl, eLpNorm_neg, hF_norm_eq]
  have hpos_bd : ∀ᵐ z ∂μ_Q, u z ≤ ‖u₀‖ + C₁ * ‖F‖ :=
    (hupper hsol (Lp.memLp F) (norm_nonneg u₀) hu₀_le).mono fun _ hz ↦
      hz.trans_eq (congrArg (fun r ↦ ‖u₀‖ + C₁ * r) hF_norm_eq)
  have hneg_bd : ∀ᵐ z ∂μ_Q, -u z ≤ ‖u₀‖ + C₁ * ‖F‖ :=
    (hupper (isWeakDampedNeumannSolution_neg hsol) (Lp.memLp F).neg
      (norm_nonneg u₀) hneg_u₀_le).mono fun _ hz ↦
      hz.trans_eq (congrArg (fun r ↦ ‖u₀‖ + C₁ * r) hnegF_norm_eq)
  have habs_bd : ∀ᵐ z ∂μ_Q, ‖u z‖ ≤ max 1 C₁ * (‖u₀‖ + ‖F‖) := by
    filter_upwards [hpos_bd, hneg_bd] with z hz1 hz2
    rw [Real.norm_eq_abs, abs_le]
    have h1 : ‖u₀‖ + C₁ * ‖F‖ ≤ max 1 C₁ * (‖u₀‖ + ‖F‖) := by
      have ha : ‖u₀‖ ≤ max 1 C₁ * ‖u₀‖ := le_mul_of_one_le_left (norm_nonneg u₀) (le_max_left _ _)
      have hb : C₁ * ‖F‖ ≤ max 1 C₁ * ‖F‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hF_nn
      linarith
    exact ⟨by linarith, by linarith⟩
  have hu_asm : AEStronglyMeasurable u μ_Q :=
    (isWeakDampedNeumannSolution_iff.mp hsol).2.2.2.2.1.aestronglyMeasurable
  have hB_nn : 0 ≤ max 1 C₁ * (‖u₀‖ + ‖F‖) :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (add_nonneg (norm_nonneg u₀) hF_nn)
  have hu_top_mem : MemLp u ⊤ μ_Q := MemLp.of_bound hu_asm (max 1 C₁ * (‖u₀‖ + ‖F‖)) habs_bd
  refine ⟨hu_top_mem.toLp u, hu_top_mem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_exponent_top hu_asm]
  exact ENNReal.toReal_le_of_le_ofReal hB_nn (eLpNormEssSup_le_of_ae_bound habs_bd)

end TauCeti.PDE
