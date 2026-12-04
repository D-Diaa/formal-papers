module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CocycleProjections
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicSplitting
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Johnson's Uniform Hyperbolicity Characterization via Combes–Thomas and Green's Functions

This helper module proves both directions of Johnson's theorem (`Johnson 1986`) characterizing
energies outside the spectrum of a quasiperiodic discrete Schrödinger operator $H_{\alpha, v, x}$
in terms of uniform hyperbolicity of its real-slice transfer cocycle:

- `Dynamics.notMem_spectrum_imp_isUniformlyHyperbolic`:
  $E \notin \Sigma_{\alpha, v} \implies \text{uniform hyperbolicity}$, via uniform resolvent
  bounds from the continuous functional calculus, Combes–Thomas exponential off-diagonal decay of
  the resolvent kernel, and cutoff formal solutions.
- `Dynamics.isUniformlyHyperbolic_imp_notMem_spectrum`:
  $\text{uniform hyperbolicity} \implies E \notin \Sigma_{\alpha, v}$, via the Yoccoz uniform
  exponential dichotomy (`Dynamics.exists_exponential_dichotomy_of_uniformlyHyperbolic`),
  Wronskian-normalized Green's function construction, and Schur's test on $\ell^2(\mathbb{Z})$.

## Main declarations

- `Dynamics.notMem_spectrum_imp_isUniformlyHyperbolic`
- `Dynamics.isUniformlyHyperbolic_imp_notMem_spectrum`
-/

public section

open Complex Filter Metric Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace Dynamics

/-! ### 1. Resolvent to Uniform Hyperbolicity (Combes–Thomas) -/

section CombesThomas

private lemma algebraMap_real_eq_smul_id (E : ℝ) :
    algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E = (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ := by
  ext ψ n
  simp only [ContinuousLinearMap.algebraMap_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma abs_exp_sub_one_le {η t : ℝ} (ht : |t| ≤ η) :
    |Real.exp t - 1| ≤ Real.exp η - 1 := by
  have hle := abs_le.mp ht
  have h1 : Real.exp t ≤ Real.exp η := Real.exp_le_exp.mpr hle.2
  have h2 : Real.exp (-η) ≤ Real.exp t := Real.exp_le_exp.mpr hle.1
  have h3 : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
    have hsq : 0 ≤ (Real.exp η - 1) ^ 2 := sq_nonneg _
    have hmul : Real.exp η * (Real.exp η - 1 - (1 - Real.exp (-η))) = (Real.exp η - 1) ^ 2 := by
      have hprod : Real.exp η * Real.exp (-η) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination hprod
    have hpos : 0 < Real.exp η := Real.exp_pos η
    have hdiff : 0 ≤ Real.exp η - 1 - (1 - Real.exp (-η)) := by nlinarith
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right hca, min_eq_right hcb]

private lemma resolvent_norm_bound {δ₀ α : ℝ} {v : ℂ → ℂ} (hα : Irrational α)
    (hv : IsAnalyticPotential δ₀ v) {E : ℝ} (hE : E ∉ qpSchrodingerSpectrum α v) (x : ℝ) :
    let H := qpSchrodingerOp α v x
    let Aop := H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
    IsUnit Aop ∧ ‖Ring.inverse Aop‖ ≤ (Metric.infDist E (qpSchrodingerSpectrum α v))⁻¹ := by
  intro H Aop
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_qpSchrodingerOp α v x
  have hspec : spectrum ℝ H = qpSchrodingerSpectrum α v :=
    spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x
  have hE_H : E ∉ spectrum ℝ H := hspec.symm ▸ hE
  have hAop_eq : Aop = -(algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - H) := by
    simp only [Aop, algebraMap_real_eq_smul_id, neg_sub]
  have hunit : IsUnit Aop := by
    rw [hAop_eq]
    exact (spectrum.notMem_iff.mp hE_H).neg
  refine ⟨hunit, ?_⟩
  have hcomp : IsCompact (qpSchrodingerSpectrum α v) := isCompact_qpSchrodingerSpectrum α v
  have hne : (qpSchrodingerSpectrum α v).Nonempty := nonempty_qpSchrodingerSpectrum α v
  obtain ⟨s₀, hs₀, hdist₀⟩ := hcomp.exists_infDist_eq_dist hne E
  have hd_pos : 0 < Metric.infDist E (qpSchrodingerSpectrum α v) := by
    rw [hdist₀, dist_pos]
    intro heq
    exact hE (heq ▸ hs₀)
  have hne_spec : ∀ t ∈ spectrum ℝ H, t - E ≠ 0 := fun t ht hsub ↦
    hE_H (sub_eq_zero.mp hsub ▸ ht)
  have hcont_sub : ContinuousOn (fun t : ℝ ↦ t - E) (spectrum ℝ H) :=
    continuousOn_id.sub continuousOn_const
  have hcfc_sub : cfc (fun t : ℝ ↦ t - E) H = Aop := by
    rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ E) H continuousOn_id continuousOn_const, cfc_id' ℝ H,
      cfc_const E H, algebraMap_real_eq_smul_id]
  have hcfc_inv : cfc (fun t : ℝ ↦ (t - E)⁻¹) H = Ring.inverse Aop := by
    rw [cfc_inv (fun t : ℝ ↦ t - E) H hne_spec hcont_sub, hcfc_sub]
  rw [← hcfc_inv]
  refine norm_cfc_le (inv_nonneg.mpr hd_pos.le) fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_inv]
  have htS : t ∈ qpSchrodingerSpectrum α v := hspec ▸ ht
  have hdist_le : Metric.infDist E (qpSchrodingerSpectrum α v) ≤ |t - E| := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem htS
  exact inv_anti₀ hd_pos hdist_le

private lemma conj_resolvent_bound {Aop Rx D Di P : ℓ²ℤ →L[ℂ] ℓ²ℤ} {K : ℝ} (hK : 0 < K)
    (hRx_le : ‖Rx‖ ≤ K) (hRxA : Rx * Aop = 1) (hARx : Aop * Rx = 1)
    (hDDi : D * Di = 1) (hDiD : Di * D = 1)
    (hP_def : P = D * Aop * Di - Aop) (hP_le : ‖P‖ ≤ (2 * K)⁻¹) :
    ‖D * Rx * Di‖ ≤ 2 * K := by
  let t : ℓ²ℤ →L[ℂ] ℓ²ℤ := -(Rx * P)
  have ht_le : ‖t‖ ≤ 1 / 2 := by
    rw [norm_neg]
    calc ‖Rx * P‖ ≤ ‖Rx‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le Rx P
      _ ≤ K * (2 * K)⁻¹ := mul_le_mul hRx_le hP_le (norm_nonneg P) hK.le
      _ = 1 / 2 := by
        rw [← div_eq_mul_inv, div_eq_iff (by positivity : (2 * K : ℝ) ≠ 0)]; ring
  have ht_lt1 : ‖t‖ < 1 := lt_of_le_of_lt ht_le (by norm_num)
  let u := Units.oneSub t ht_lt1
  have hu_inv_le : ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ ≤ 2 := by
    have hu_eq : (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) = 1 + t * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) := by
      have hmul : (1 - t) * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) = 1 := by simp [u]
      rw [sub_mul, one_mul] at hmul
      exact eq_add_of_sub_eq hmul
    have hnorm : ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ ≤
        1 + (1 / 2) * ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ := by
      calc ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖
          = ‖(1 : ℓ²ℤ →L[ℂ] ℓ²ℤ) + t * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ := congrArg norm hu_eq
        _ ≤ ‖(1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ + ‖t * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ := norm_add_le _ _
        _ ≤ 1 + ‖t‖ * ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 + (1 / 2) * ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_le (norm_nonneg _))
    linarith
  have hconj_eq : D * Rx * Di = (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx := by
    let B : ℓ²ℤ →L[ℂ] ℓ²ℤ := D * Aop * Di
    have hB_left : (D * Rx * Di) * B = 1 := by
      calc (D * Rx * Di) * (D * Aop * Di)
          = D * Rx * (Di * D) * Aop * Di := by simp only [mul_assoc]
        _ = D * (Rx * Aop) * Di := by rw [hDiD, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hRxA, mul_one, hDDi]
    have hB_fac : B = Aop * (u : ℓ²ℤ →L[ℂ] ℓ²ℤ) := by
      have hu_val : (u : ℓ²ℤ →L[ℂ] ℓ²ℤ) = 1 + Rx * P := by simp [u, t]
      rw [hu_val, mul_add, mul_one, ← mul_assoc, hARx, one_mul, hP_def]
      simp [B]
    have hB_right : B * ((↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx) = 1 := by
      rw [hB_fac, mul_assoc Aop, ← mul_assoc (u : ℓ²ℤ →L[ℂ] ℓ²ℤ), u.mul_inv, one_mul, hARx]
    calc D * Rx * Di = (D * Rx * Di) * (B * ((↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx)) := by
          rw [hB_right, mul_one]
      _ = ((D * Rx * Di) * B) * ((↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx) := by simp only [mul_assoc]
      _ = (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx := by rw [hB_left, one_mul]
  rw [hconj_eq]
  calc ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx‖
      ≤ ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ * ‖Rx‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2 * K := mul_le_mul hu_inv_le hRx_le (norm_nonneg Rx) (by norm_num)

private lemma combes_thomas_decay {δ₀ α : ℝ} {v : ℂ → ℂ} (hα : Irrational α)
    (hv : IsAnalyticPotential δ₀ v) {E : ℝ} (hE : E ∉ qpSchrodingerSpectrum α v) :
    let K := (Metric.infDist E (qpSchrodingerSpectrum α v))⁻¹
    let η := Real.log (1 + (4 * K)⁻¹)
    0 < K ∧ 0 < η ∧ ∀ (x : ℝ) (m n : ℤ),
      ‖(Ring.inverse (qpSchrodingerOp α v x - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ)
        (lp.single 2 m (1 : ℂ))) n‖ ≤ 2 * K * Real.exp (-η * |(n - m : ℝ)|) := by
  intro K η
  have hcomp : IsCompact (qpSchrodingerSpectrum α v) := isCompact_qpSchrodingerSpectrum α v
  have hne : (qpSchrodingerSpectrum α v).Nonempty := nonempty_qpSchrodingerSpectrum α v
  obtain ⟨s₀, hs₀, hdist₀⟩ := hcomp.exists_infDist_eq_dist hne E
  have hd_pos : 0 < Metric.infDist E (qpSchrodingerSpectrum α v) := by
    rw [hdist₀, dist_pos]
    exact fun heq ↦ hE (heq ▸ hs₀)
  have hK : 0 < K := inv_pos.mpr hd_pos
  have hexpη : Real.exp η = 1 + (4 * K)⁻¹ := Real.exp_log (by positivity)
  have hη : 0 < η :=
    Real.log_pos (by linarith [inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) hK)])
  refine ⟨hK, hη, fun x m n ↦ ?_⟩
  let H := qpSchrodingerOp α v x
  let Aop := H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
  let Rx := Ring.inverse Aop
  obtain ⟨hunit, hRx_le⟩ := resolvent_norm_bound hα hv hE x
  have hRxA : Rx * Aop = 1 := Ring.inverse_mul_cancel Aop hunit
  have hARx : Aop * Rx = 1 := Ring.mul_inverse_cancel Aop hunit
  let L : ℕ := (n - m).natAbs
  let φ : ℤ → ℝ := fun k ↦ min |(k - m : ℝ)| (L : ℝ)
  have hφ_nn : ∀ k, 0 ≤ φ k := fun k ↦ le_min (abs_nonneg _) (Nat.cast_nonneg L)
  have hφ_le : ∀ k, φ k ≤ (L : ℝ) := fun k ↦ min_le_right _ _
  have hφ_m : φ m = 0 := by
    simp only [φ, sub_self, abs_zero]
    exact min_eq_left (Nat.cast_nonneg L)
  have hφ_n : φ n = |(n - m : ℝ)| := by
    have hL : (L : ℝ) = |(n - m : ℝ)| := by
      dsimp [L]
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [φ, hL, min_self]
  have hφ_step_plus : ∀ k, |φ k - φ (k + 1)| ≤ 1 := fun k ↦ by
    calc |φ k - φ (k + 1)|
        ≤ abs (|(k - m : ℝ)| - |(k + 1 - m : ℝ)|) := by
          have := abs_min_sub_min_le |(k - m : ℝ)| |((k + 1 : ℤ) - m : ℝ)| (L : ℝ)
          simpa [φ] using this
      _ ≤ |(k - m : ℝ) - (k + 1 - m : ℝ)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = 1 := by ring_nf; norm_num
  have hφ_step_minus : ∀ k, |φ k - φ (k - 1)| ≤ 1 := fun k ↦ by
    calc |φ k - φ (k - 1)|
        ≤ abs (|(k - m : ℝ)| - |(k - 1 - m : ℝ)|) := by
          have := abs_min_sub_min_le |(k - m : ℝ)| |((k - 1 : ℤ) - m : ℝ)| (L : ℝ)
          simpa [φ] using this
      _ ≤ |(k - m : ℝ) - (k - 1 - m : ℝ)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = 1 := by ring_nf; norm_num
  let dE : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun k ↦ (Real.exp (η * φ k) : ℂ), memℓp_infty ⟨Real.exp (η * L), by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ_le k) hη.le)⟩⟩
  let dEi : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨fun k ↦ (Real.exp (-(η * φ k)) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le (hφ_nn k)))⟩⟩
  let dPlus : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun k ↦ ((Real.exp (η * (φ k - φ (k + 1))) - 1 : ℝ) : ℂ), memℓp_infty ⟨Real.exp η - 1, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine abs_exp_sub_one_le ?_
      rw [abs_mul, abs_of_pos hη]
      simpa using mul_le_mul_of_nonneg_left (hφ_step_plus k) hη.le⟩⟩
  let dMinus : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun k ↦ ((Real.exp (η * (φ k - φ (k - 1))) - 1 : ℝ) : ℂ), memℓp_infty ⟨Real.exp η - 1, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine abs_exp_sub_one_le ?_
      rw [abs_mul, abs_of_pos hη]
      simpa using mul_le_mul_of_nonneg_left (hφ_step_minus k) hη.le⟩⟩
  let D : ℓ²ℤ →L[ℂ] ℓ²ℤ := lp.diagonalCLM (p := 2) dE
  let Di : ℓ²ℤ →L[ℂ] ℓ²ℤ := lp.diagonalCLM (p := 2) dEi
  let S : ℓ²ℤ →L[ℂ] ℓ²ℤ := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Si : ℓ²ℤ →L[ℂ] ℓ²ℤ :=
    JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hDDi : D * Di = 1 := by
    ext ψ k
    simp only [D, Di, mul_apply_eq_comp, one_apply_eq_self, lp.diagonalCLM_apply]
    change (Real.exp (η * φ k) : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k) = ψ k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hDiD : Di * D = 1 := by
    ext ψ k
    simp only [D, Di, mul_apply_eq_comp, one_apply_eq_self, lp.diagonalCLM_apply]
    change (Real.exp (-(η * φ k)) : ℂ) * ((Real.exp (η * φ k) : ℂ) * ψ k) = ψ k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  let P : ℓ²ℤ →L[ℂ] ℓ²ℤ := D * Aop * Di - Aop
  have hP_eq : P = lp.diagonalCLM (p := 2) dPlus * S + lp.diagonalCLM (p := 2) dMinus * Si := by
    ext ψ k
    have hexp_p : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ (k + 1))) : ℂ) =
        (Real.exp (η * (φ k - φ (k + 1))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_m : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ (k - 1))) : ℂ) =
        (Real.exp (η * (φ k - φ (k - 1))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_0 : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ k)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    simp only [P, D, Di, Aop, H, S, Si, sub_apply, add_apply, mul_apply_eq_comp,
      smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, lp.diagonalCLM_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, JacobiOperator.bilateralShift_apply,
      JacobiOperator.bilateralShift_symm_apply, qpSchrodingerOp_def,
      JacobiOperator.discreteSchrodinger_apply]
    change (Real.exp (η * φ k) : ℂ) *
        ((Real.exp (-(η * φ (k + 1))) : ℂ) * ψ (k + 1) +
          (qpPotential α v x k : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k) +
          (Real.exp (-(η * φ (k - 1))) : ℂ) * ψ (k - 1) -
          (E : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k)) -
        (ψ (k + 1) + (qpPotential α v x k : ℂ) * ψ k + ψ (k - 1) - (E : ℂ) * ψ k) =
      ((Real.exp (η * (φ k - φ (k + 1))) - 1 : ℝ) : ℂ) * ψ (k + 1) +
        ((Real.exp (η * (φ k - φ (k - 1))) - 1 : ℝ) : ℂ) * ψ (k - 1)
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination ψ (k + 1) * hexp_p + ψ (k - 1) * hexp_m +
      ((qpPotential α v x k : ℂ) - (E : ℂ)) * ψ k * hexp_0
  have hdPlus_le : ‖dPlus‖ ≤ Real.exp η - 1 :=
    lp.norm_le_of_forall_le (by linarith [Real.one_le_exp hη.le]) fun k ↦ by
      change ‖((Real.exp (η * (φ k - φ (k + 1))) - 1 : ℝ) : ℂ)‖ ≤ Real.exp η - 1
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine abs_exp_sub_one_le ?_
      rw [abs_mul, abs_of_pos hη]
      simpa using mul_le_mul_of_nonneg_left (hφ_step_plus k) hη.le
  have hdMinus_le : ‖dMinus‖ ≤ Real.exp η - 1 :=
    lp.norm_le_of_forall_le (by linarith [Real.one_le_exp hη.le]) fun k ↦ by
      change ‖((Real.exp (η * (φ k - φ (k - 1))) - 1 : ℝ) : ℂ)‖ ≤ Real.exp η - 1
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine abs_exp_sub_one_le ?_
      rw [abs_mul, abs_of_pos hη]
      simpa using mul_le_mul_of_nonneg_left (hφ_step_minus k) hη.le
  have hS_le : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound S zero_le_one fun ψ ↦ by
    simp [S]
  have hSi_le : ‖Si‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Si zero_le_one fun ψ ↦ by
    simp [Si]
  have hP_le : ‖P‖ ≤ (2 * K)⁻¹ := by
    rw [hP_eq]
    have h1 := norm_add_le (lp.diagonalCLM (p := 2) dPlus * S)
      (lp.diagonalCLM (p := 2) dMinus * Si)
    have h2 : ‖lp.diagonalCLM (p := 2) dPlus * S‖ ≤ Real.exp η - 1 := by
      calc ‖lp.diagonalCLM (p := 2) dPlus * S‖
          ≤ ‖lp.diagonalCLM (p := 2) dPlus‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Real.exp η - 1) * 1 := by
            rw [lp.norm_diagonalCLM]
            exact mul_le_mul hdPlus_le hS_le (norm_nonneg S) (by linarith [Real.one_le_exp hη.le])
        _ = Real.exp η - 1 := mul_one _
    have h3 : ‖lp.diagonalCLM (p := 2) dMinus * Si‖ ≤ Real.exp η - 1 := by
      calc ‖lp.diagonalCLM (p := 2) dMinus * Si‖
          ≤ ‖lp.diagonalCLM (p := 2) dMinus‖ * ‖Si‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Real.exp η - 1) * 1 := by
            rw [lp.norm_diagonalCLM]
            exact mul_le_mul hdMinus_le hSi_le (norm_nonneg Si)
              (by linarith [Real.one_le_exp hη.le])
        _ = Real.exp η - 1 := mul_one _
    have h2e : 2 * (Real.exp η - 1) = (2 * K)⁻¹ := by
      rw [hexpη]; rw [show (4 * K : ℝ) = 2 * (2 * K) by ring, mul_inv]; ring
    linarith
  have hconj_norm : ‖D * Rx * Di‖ ≤ 2 * K :=
    conj_resolvent_bound hK hRx_le hRxA hARx hDDi hDiD rfl hP_le
  let δm : ℓ²ℤ := lp.single 2 m (1 : ℂ)
  have hDi_single : Di δm = δm := by
    simp only [Di, δm, lp.diagonalCLM_single]
    congr 1
    change (Real.exp (-(η * φ m)) : ℂ) * 1 = 1
    rw [hφ_m, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hstep : ‖(D (Rx δm)) n‖ ≤ 2 * K := by
    have h1 : ‖(D (Rx δm)) n‖ ≤ ‖D (Rx δm)‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ n
    have h2 : D (Rx δm) = (D * Rx * Di) δm := by
      simp only [mul_apply_eq_comp, hDi_single]
    have h3 : ‖(D * Rx * Di) δm‖ ≤ ‖D * Rx * Di‖ * ‖δm‖ := (D * Rx * Di).le_opNorm δm
    have h4 : ‖δm‖ = 1 := by simp [δm]
    rw [← h2] at h3
    rw [h4, mul_one] at h3
    exact h1.trans (h3.trans hconj_norm)
  have hD_eval : ‖(D (Rx δm)) n‖ = Real.exp (η * |(n - m : ℝ)|) * ‖(Rx δm) n‖ := by
    simp only [D, lp.diagonalCLM_apply]
    change ‖(Real.exp (η * φ n) : ℂ) * (Rx δm) n‖ = _
    rw [hφ_n, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hD_eval] at hstep
  have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-η * |(n - m : ℝ)|)).le
  have hcancel : Real.exp (η * |(n - m : ℝ)|) * ‖(Rx δm) n‖ *
      Real.exp (-η * |(n - m : ℝ)|) = ‖(Rx δm) n‖ := by
    have hexp0 : Real.exp (η * |(n - m : ℝ)|) * Real.exp (-η * |(n - m : ℝ)|) = 1 := by
      rw [← Real.exp_add]
      rw [show η * |(n - m : ℝ)| + -η * |(n - m : ℝ)| = 0 by ring, Real.exp_zero]
    linear_combination ‖(Rx δm) n‖ * hexp0
  rwa [hcancel] at hmul

private lemma qpSchrodingerCocycle_orbit_eq {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (E : ℝ) (x : ℝ) (w : Fin 2 → ℂ) :
    let A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0
    let z : ℤ → Fin 2 → ℂ := fun k ↦ (TransferCocycle.qpIterate α A k x : Mat2ℂ) *ᵥ w
    let u : ℤ → ℂ := fun k ↦ z k 0
    (∀ k : ℤ, z k 1 = u (k - 1)) ∧
    (∀ k : ℤ, u (k + 1) + ((qpPotential α v x k : ℂ) - (E : ℂ)) * u k + u (k - 1) = 0) := by
  intro A z u
  obtain ⟨_, _, _, hv_real⟩ := isAnalyticPotential_iff.mp hv
  have hv_eq : ∀ k : ℤ, v ((x : ℂ) + (k : ℂ) * (α : ℂ)) = (qpPotential α v x k : ℂ) := fun k ↦ by
    rw [show (x : ℂ) + (k : ℂ) * (α : ℂ) = ((x + (k : ℝ) * α : ℝ) : ℂ) by push_cast; rfl,
      qpPotential_apply hv]
    exact Complex.ext rfl (hv_real _)
  have hstep : ∀ k : ℤ, z (k + 1) 0 = ((E : ℂ) - (qpPotential α v x k : ℂ)) * z k 0 - z k 1 ∧
      z (k + 1) 1 = z k 0 := fun k ↦ by
    have hcoc : z (k + 1) = (A (x + (k : ℝ) * α) : Mat2ℂ) *ᵥ z k := by
      simp only [z, TransferCocycle.qpIterate_add_one, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mulVec_mulVec]
    rw [hcoc]
    constructor
    · simp [A, coe_qpSchrodingerCocycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv_eq k,
        sub_eq_add_neg]
    · simp [A, coe_qpSchrodingerCocycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz1 : ∀ k : ℤ, z k 1 = u (k - 1) := fun k ↦ by
    simpa [u, sub_add_cancel] using (hstep (k - 1)).2
  refine ⟨hz1, fun k ↦ ?_⟩
  have h0 := (hstep k).1
  rw [hz1 k] at h0
  change u (k + 1) = ((E : ℂ) - (qpPotential α v x k : ℂ)) * u k - u (k - 1) at h0
  linear_combination h0

/-- **Johnson's Theorem (Resolvent $\implies$ Uniform Hyperbolicity)**: if $E$ lies outside the
deterministic spectrum `qpSchrodingerSpectrum α v`, then the real-slice Schrödinger transfer
cocycle at energy $E$ is uniformly hyperbolic. -/
theorem notMem_spectrum_imp_isUniformlyHyperbolic {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ)
    (hE : E ∉ qpSchrodingerSpectrum α v) :
    TransferCocycle.IsUniformlyHyperbolic α
      (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0) := by
  let A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0
  let K := (Metric.infDist E (qpSchrodingerSpectrum α v))⁻¹
  let η := Real.log (1 + (4 * K)⁻¹)
  obtain ⟨hK, hη, hCT⟩ := combes_thomas_decay hα hv hE
  -- Cutoff inequality for any phase x, length m ≥ 1, and initial vector w
  have hcutoff : ∀ (x : ℝ) (m : ℕ), 1 ≤ m → ∀ w : Fin 2 → ℂ,
      ‖WithLp.toLp 2 w‖ ≤ 8 * K * Real.exp (-η * ((m : ℝ) - 1)) *
        (‖WithLp.toLp 2 ((TransferCocycle.qpIterate α A (-(m : ℤ)) x : Mat2ℂ) *ᵥ w)‖ +
         ‖WithLp.toLp 2 ((TransferCocycle.qpIterate α A ((m + 1 : ℕ) : ℤ) x : Mat2ℂ) *ᵥ w)‖) := by
    intro x m hm w
    let H := qpSchrodingerOp α v x
    let Aop := H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
    let Rx := Ring.inverse Aop
    obtain ⟨hunit, _⟩ := resolvent_norm_bound hα hv hE x
    have hRxA : Rx * Aop = 1 := Ring.inverse_mul_cancel Aop hunit
    let z : ℤ → Fin 2 → ℂ := fun k ↦ (TransferCocycle.qpIterate α A k x : Mat2ℂ) *ᵥ w
    let u : ℤ → ℂ := fun k ↦ z k 0
    obtain ⟨hz1, hu_eq⟩ := qpSchrodingerCocycle_orbit_eq hv E x w
    change ∀ k : ℤ, z k 1 = u (k - 1) at hz1
    change ∀ k : ℤ, u (k + 1) + ((qpPotential α v x k : ℂ) - (E : ℂ)) * u k + u (k - 1) = 0
      at hu_eq
    let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
    let χ : ℓ²ℤ := ∑ k ∈ I, lp.single 2 k (u k)
    have hχ_apply : ∀ k : ℤ, χ k = if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then u k else 0 := fun k ↦ by
      have hsum : ∀ s : Finset ℤ, (∑ j ∈ s, lp.single 2 j (u j)) k = if k ∈ s then u k else 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih, lp.single_apply, Pi.single_apply]
          by_cases hka : k = a
          · subst hka; simp [ha]
          · simp [hka]
      simpa [χ, I, Finset.mem_Icc] using hsum I
    have hAχ : Aop χ =
        u (-(m : ℤ)) • lp.single 2 (-(m : ℤ) - 1) (1 : ℂ) -
        u (-(m : ℤ) - 1) • lp.single 2 (-(m : ℤ)) (1 : ℂ) -
        u ((m : ℤ) + 1) • lp.single 2 (m : ℤ) (1 : ℂ) +
        u (m : ℤ) • lp.single 2 ((m : ℤ) + 1) (1 : ℂ) := by
      ext k
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      simp only [Aop, H, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_apply, hχ_apply,
        lp.single_apply, Pi.single_apply]
      by_cases h1 : k = -(m : ℤ) - 1
      · subst h1
        have ha : ¬ (-(m : ℤ) ≤ -(m : ℤ) - 1 ∧ -(m : ℤ) - 1 ≤ (m : ℤ)) := by omega
        have hb : ¬ (-(m : ℤ) ≤ -(m : ℤ) - 1 - 1 ∧ -(m : ℤ) - 1 - 1 ≤ (m : ℤ)) := by omega
        have hc : -(m : ℤ) ≤ -(m : ℤ) ∧ -(m : ℤ) ≤ (m : ℤ) := by omega
        have hne2 : -(m : ℤ) - 1 ≠ -(m : ℤ) := by omega
        have hne3 : -(m : ℤ) - 1 ≠ (m : ℤ) := by omega
        have hne4 : -(m : ℤ) - 1 ≠ (m : ℤ) + 1 := by omega
        simp only [eq_false ha, eq_false hb, sub_add_cancel, eq_true hc, eq_self, eq_false hne2,
          eq_false hne3, eq_false hne4, ↓reduceIte]
        ring
      · by_cases h2 : k = -(m : ℤ)
        · subst h2
          have ha : -(m : ℤ) ≤ -(m : ℤ) + 1 ∧ -(m : ℤ) + 1 ≤ (m : ℤ) := by omega
          have hb : -(m : ℤ) ≤ -(m : ℤ) ∧ -(m : ℤ) ≤ (m : ℤ) := by omega
          have hc : ¬ (-(m : ℤ) ≤ -(m : ℤ) - 1 ∧ -(m : ℤ) - 1 ≤ (m : ℤ)) := by omega
          have hne3 : -(m : ℤ) ≠ (m : ℤ) := by omega
          have hne4 : -(m : ℤ) ≠ (m : ℤ) + 1 := by omega
          simp only [eq_true ha, eq_true hb, eq_false hc, eq_false h1, eq_self, eq_false hne3,
            eq_false hne4, ↓reduceIte]
          linear_combination hu_eq (-(m : ℤ))
        · by_cases h3 : k = (m : ℤ)
          · subst h3
            have ha : ¬ (-(m : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ (m : ℤ)) := by omega
            have hb : -(m : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (m : ℤ) := by omega
            have hc : -(m : ℤ) ≤ (m : ℤ) - 1 ∧ (m : ℤ) - 1 ≤ (m : ℤ) := by omega
            have hne4 : (m : ℤ) ≠ (m : ℤ) + 1 := by omega
            simp only [eq_false ha, eq_true hb, eq_true hc, eq_false h1, eq_false h2, eq_self,
              eq_false hne4, ↓reduceIte]
            linear_combination hu_eq (m : ℤ)
          · by_cases h4 : k = (m : ℤ) + 1
            · subst h4
              have ha : ¬ (-(m : ℤ) ≤ (m : ℤ) + 1 + 1 ∧ (m : ℤ) + 1 + 1 ≤ (m : ℤ)) := by omega
              have hb : ¬ (-(m : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ (m : ℤ)) := by omega
              have hc : -(m : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (m : ℤ) := by omega
              simp only [eq_false ha, eq_false hb, add_sub_cancel_right, eq_true hc, eq_false h1,
                eq_false h2, eq_false h3, eq_self, ↓reduceIte]
              ring
            · by_cases hin : -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ)
              · have ha : -(m : ℤ) ≤ k + 1 ∧ k + 1 ≤ (m : ℤ) := by omega
                have hc : -(m : ℤ) ≤ k - 1 ∧ k - 1 ≤ (m : ℤ) := by omega
                simp only [eq_true ha, eq_true hin, eq_true hc, eq_false h1, eq_false h2,
                  eq_false h3, eq_false h4, ↓reduceIte]
                linear_combination hu_eq k
              · have ha : ¬ (-(m : ℤ) ≤ k + 1 ∧ k + 1 ≤ (m : ℤ)) := by omega
                have hc : ¬ (-(m : ℤ) ≤ k - 1 ∧ k - 1 ≤ (m : ℤ)) := by omega
                simp only [eq_false ha, eq_false hin, eq_false hc, eq_false h1, eq_false h2,
                  eq_false h3, eq_false h4, ↓reduceIte]
                ring
    have hχ_eq : χ =
        u (-(m : ℤ)) • Rx (lp.single 2 (-(m : ℤ) - 1) (1 : ℂ)) -
        u (-(m : ℤ) - 1) • Rx (lp.single 2 (-(m : ℤ)) (1 : ℂ)) -
        u ((m : ℤ) + 1) • Rx (lp.single 2 (m : ℤ) (1 : ℂ)) +
        u (m : ℤ) • Rx (lp.single 2 ((m : ℤ) + 1) (1 : ℂ)) := by
      have h1 : Rx (Aop χ) = χ := by
        simpa [mul_apply_eq_comp] using
          congrArg (fun T : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ T χ) hRxA
      rw [← h1, hAχ]
      simp only [map_add, map_sub, map_smul]
    -- Norms of boundary values bounded by Euclidean norms of z(-m) and z(m+1)
    have hcoord_le : ∀ (y : Fin 2 → ℂ) (i : Fin 2), ‖y i‖ ≤ ‖WithLp.toLp 2 y‖ := fun y i ↦ by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 y) i
    have hu_neg0 : ‖u (-(m : ℤ))‖ ≤ ‖WithLp.toLp 2 (z (-(m : ℤ)))‖ := hcoord_le (z (-(m : ℤ))) 0
    have hu_neg1 : ‖u (-(m : ℤ) - 1)‖ ≤ ‖WithLp.toLp 2 (z (-(m : ℤ)))‖ := by
      rw [← hz1 (-(m : ℤ))]; exact hcoord_le (z (-(m : ℤ))) 1
    have hu_pos0 : ‖u ((m : ℤ) + 1)‖ ≤ ‖WithLp.toLp 2 (z ((m + 1 : ℕ) : ℤ))‖ := by
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      rw [hcast]; exact hcoord_le (z ((m : ℤ) + 1)) 0
    have hu_pos1 : ‖u (m : ℤ)‖ ≤ ‖WithLp.toLp 2 (z ((m + 1 : ℕ) : ℤ))‖ := by
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      have h1 : z ((m : ℤ) + 1) 1 = u (m : ℤ) := by
        simpa [add_sub_cancel_right] using hz1 ((m : ℤ) + 1)
      rw [hcast, ← h1]
      exact hcoord_le (z ((m : ℤ) + 1)) 1
    -- Bound |χ j| for j ∈ {0, -1}
    have hχ_pt : ∀ j : ℤ, (j = 0 ∨ j = -1) →
        ‖χ j‖ ≤ 4 * K * Real.exp (-η * ((m : ℝ) - 1)) *
          (‖WithLp.toLp 2 (z (-(m : ℤ)))‖ + ‖WithLp.toLp 2 (z ((m + 1 : ℕ) : ℤ))‖) := by
      intro j hj
      have hR_le : ∀ p : ℤ, ((m : ℝ) - 1 ≤ |(j - p : ℝ)|) →
          ‖(Rx (lp.single 2 p (1 : ℂ))) j‖ ≤ 2 * K * Real.exp (-η * ((m : ℝ) - 1)) := fun p hp ↦
        (hCT x p j).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
      have hdist1 : (m : ℝ) - 1 ≤ |(j - (-(m : ℤ) - 1 : ℤ) : ℝ)| := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        rcases hj with rfl | rfl <;> push_cast <;> rw [abs_of_nonneg (by linarith)] <;> linarith
      have hdist2 : (m : ℝ) - 1 ≤ |(j - (-(m : ℤ) : ℤ) : ℝ)| := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        rcases hj with rfl | rfl <;> push_cast <;> rw [abs_of_nonneg (by linarith)] <;> linarith
      have hdist3 : (m : ℝ) - 1 ≤ |(j - (m : ℤ) : ℝ)| := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        rcases hj with rfl | rfl <;> push_cast <;> rw [abs_of_nonpos (by linarith)] <;> linarith
      have hdist4 : (m : ℝ) - 1 ≤ |(j - ((m : ℤ) + 1 : ℤ) : ℝ)| := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        rcases hj with rfl | rfl <;> push_cast <;> rw [abs_of_nonpos (by linarith)] <;> linarith
      have heval := congrArg (fun f : ℓ²ℤ ↦ f j) hχ_eq
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at heval
      rw [heval]
      have htri : ‖u (-(m : ℤ)) * (Rx (lp.single 2 (-(m : ℤ) - 1) 1)) j -
            u (-(m : ℤ) - 1) * (Rx (lp.single 2 (-(m : ℤ)) 1)) j -
            u ((m : ℤ) + 1) * (Rx (lp.single 2 (m : ℤ) 1)) j +
            u (m : ℤ) * (Rx (lp.single 2 ((m : ℤ) + 1) 1)) j‖ ≤
          ‖u (-(m : ℤ))‖ * ‖(Rx (lp.single 2 (-(m : ℤ) - 1) 1)) j‖ +
          ‖u (-(m : ℤ) - 1)‖ * ‖(Rx (lp.single 2 (-(m : ℤ)) 1)) j‖ +
          ‖u ((m : ℤ) + 1)‖ * ‖(Rx (lp.single 2 (m : ℤ) 1)) j‖ +
          ‖u (m : ℤ)‖ * ‖(Rx (lp.single 2 ((m : ℤ) + 1) 1)) j‖ := by
        have h1 := norm_add_le
          (u (-(m : ℤ)) * (Rx (lp.single 2 (-(m : ℤ) - 1) 1)) j -
            u (-(m : ℤ) - 1) * (Rx (lp.single 2 (-(m : ℤ)) 1)) j -
            u ((m : ℤ) + 1) * (Rx (lp.single 2 (m : ℤ) 1)) j)
          (u (m : ℤ) * (Rx (lp.single 2 ((m : ℤ) + 1) 1)) j)
        have h2 := norm_sub_le
          (u (-(m : ℤ)) * (Rx (lp.single 2 (-(m : ℤ) - 1) 1)) j -
            u (-(m : ℤ) - 1) * (Rx (lp.single 2 (-(m : ℤ)) 1)) j)
          (u ((m : ℤ) + 1) * (Rx (lp.single 2 (m : ℤ) 1)) j)
        have h3 := norm_sub_le
          (u (-(m : ℤ)) * (Rx (lp.single 2 (-(m : ℤ) - 1) 1)) j)
          (u (-(m : ℤ) - 1) * (Rx (lp.single 2 (-(m : ℤ)) 1)) j)
        simp only [norm_mul] at h1 h2 h3
        linarith
      have hterm1 := mul_le_mul hu_neg0 (hR_le _ hdist1) (norm_nonneg _) (norm_nonneg _)
      have hterm2 := mul_le_mul hu_neg1 (hR_le _ hdist2) (norm_nonneg _) (norm_nonneg _)
      have hterm3 := mul_le_mul hu_pos0 (hR_le _ hdist3) (norm_nonneg _) (norm_nonneg _)
      have hterm4 := mul_le_mul hu_pos1 (hR_le _ hdist4) (norm_nonneg _) (norm_nonneg _)
      linarith
    have hw0 : ‖w 0‖ = ‖χ 0‖ := by
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      have h0in : -(m : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (m : ℤ) := by omega
      simp only [hχ_apply, eq_true h0in, ↓reduceIte]
      simp [u, z]
    have hw1 : ‖w 1‖ = ‖χ (-1)‖ := by
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      have h1in : -(m : ℤ) ≤ -1 ∧ (-1 : ℤ) ≤ (m : ℤ) := by omega
      simp only [hχ_apply, eq_true h1in, ↓reduceIte]
      have hz01 : z 0 1 = u (-1) := by simpa using hz1 0
      rw [← hz01]; simp [z]
    have hnorm_w : ‖WithLp.toLp 2 w‖ ≤ ‖w 0‖ + ‖w 1‖ := by
      have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hle_sq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (‖w 0‖ + ‖w 1‖) ^ 2 := by
        rw [hsq]; nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hle_sq
    have h0 := hχ_pt 0 (Or.inl rfl)
    have h1 := hχ_pt (-1) (Or.inr rfl)
    linarith
  -- Choose threshold N₀ ≥ 2 so that 32 * K ≤ exp (η * (N₀ - 2))
  obtain ⟨N₀_raw, hN₀_raw⟩ := exists_nat_gt (Real.log (32 * K) / η + 2)
  let N₀ : ℕ := max 2 N₀_raw
  have hN₀_ge2 : 2 ≤ N₀ := le_max_left 2 N₀_raw
  have hN₀_exp : 32 * K ≤ Real.exp (η * ((N₀ : ℝ) - 2)) := by
    have hge : Real.log (32 * K) / η + 2 < (N₀ : ℝ) :=
      lt_of_lt_of_le hN₀_raw (Nat.cast_le.mpr (le_max_right 2 N₀_raw))
    have hmul : Real.log (32 * K) < η * ((N₀ : ℝ) - 2) := by
      have := (div_lt_iff₀ hη).mp (by linarith : Real.log (32 * K) / η < (N₀ : ℝ) - 2)
      linarith
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 32 * K)]
    exact (Real.exp_lt_exp.mpr hmul).le
  let C : ℝ := min ((16 * K)⁻¹ * Real.exp (-2 * η)) (Real.exp (-η * (N₀ : ℝ)))
  have hC : 0 < C := lt_min (by positivity) (Real.exp_pos _)
  refine ⟨C, hC, η, hη, fun x n hn ↦ ?_⟩
  by_cases hbig : N₀ ≤ n
  · let m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hmn : m + 1 = n := by omega
    let Mneg_sl : SL2ℂ := TransferCocycle.qpIterate α A (-(m : ℤ)) x
    let Mpos_sl : SL2ℂ := TransferCocycle.qpIterate α A (n : ℤ) x
    have hnorm_inv : 1 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((Mneg_sl⁻¹ : SL2ℂ) : Mat2ℂ)‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe Mneg_sl⁻¹
    have hex_y : ∃ y : EuclideanSpace ℂ (Fin 2),
        (1 / 2 : ℝ) * ‖y‖ <
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((Mneg_sl⁻¹ : SL2ℂ) : Mat2ℂ) y‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((Mneg_sl⁻¹ : SL2ℂ) : Mat2ℂ)‖ ≤
          1 / 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hall
      linarith
    obtain ⟨y, hy⟩ := hex_y
    let w₀ : EuclideanSpace ℂ (Fin 2) :=
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((Mneg_sl⁻¹ : SL2ℂ) : Mat2ℂ) y
    have hw₀_pos : 0 < ‖w₀‖ := lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg y)) hy
    have hneg_w₀ : WithLp.toLp 2 ((Mneg_sl : Mat2ℂ) *ᵥ w₀.ofLp) = y := by
      ext i
      have hclm : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Mneg_sl : Mat2ℂ) w₀ = y := by
        ext j
        have hmul : (Mneg_sl : Mat2ℂ) * ((Mneg_sl⁻¹ : SL2ℂ) : Mat2ℂ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        simp only [w₀, Matrix.toEuclideanCLM_apply_apply]
        have hvec := congrFun (by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] :
          (Mneg_sl : Mat2ℂ) *ᵥ (((Mneg_sl⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ y.ofLp) = y.ofLp) j
        exact hvec
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hclm
      simpa [Matrix.toEuclideanCLM_apply_apply] using this
    have hpos_w₀ : ‖WithLp.toLp 2 ((Mpos_sl : Mat2ℂ) *ᵥ w₀.ofLp)‖ ≤
        ‖(Mpos_sl : Mat2ℂ)‖ * ‖w₀‖ := by
      have hclm : WithLp.toLp 2 ((Mpos_sl : Mat2ℂ) *ᵥ w₀.ofLp) =
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Mpos_sl : Mat2ℂ) w₀ := by
        ext i; simp
      rw [hclm, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Mpos_sl : Mat2ℂ)).le_opNorm w₀
    have hcut := hcutoff x m hm1 w₀.ofLp
    rw [show WithLp.toLp 2 w₀.ofLp = w₀ from rfl, hmn] at hcut
    change ‖w₀‖ ≤ 8 * K * Real.exp (-η * ((m : ℝ) - 1)) *
      (‖WithLp.toLp 2 ((Mneg_sl : Mat2ℂ) *ᵥ w₀.ofLp)‖ +
       ‖WithLp.toLp 2 ((Mpos_sl : Mat2ℂ) *ᵥ w₀.ofLp)‖) at hcut
    rw [hneg_w₀] at hcut
    have hcut2 : ‖w₀‖ ≤ (8 * K * Real.exp (-η * ((m : ℝ) - 1)) * (2 + ‖(Mpos_sl : Mat2ℂ)‖)) *
        ‖w₀‖ := by
      have hsum : ‖y‖ + ‖WithLp.toLp 2 ((Mpos_sl : Mat2ℂ) *ᵥ w₀.ofLp)‖ ≤
          (2 + ‖(Mpos_sl : Mat2ℂ)‖) * ‖w₀‖ := by linarith
      exact hcut.trans (by
        have hpos : 0 ≤ 8 * K * Real.exp (-η * ((m : ℝ) - 1)) := by positivity
        have := mul_le_mul_of_nonneg_left hsum hpos
        linarith)
    have h1_le : 1 ≤ 8 * K * Real.exp (-η * ((m : ℝ) - 1)) * (2 + ‖(Mpos_sl : Mat2ℂ)‖) :=
      le_of_mul_le_mul_right (by simpa using hcut2) hw₀_pos
    have hexp_ge : 32 * K ≤ Real.exp (η * ((m : ℝ) - 1)) := by
      have hm_ge : (N₀ : ℝ) - 2 ≤ (m : ℝ) - 1 := by
        have : (N₀ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : N₀ ≤ m + 1)
        linarith
      exact hN₀_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_ge hη.le))
    have h2_plus : (8 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)) ≤ 2 + ‖(Mpos_sl : Mat2ℂ)‖ := by
      have hmul := mul_le_mul_of_nonneg_left h1_le
        (by positivity : 0 ≤ (8 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)))
      have hsimp : (8 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)) *
          (8 * K * Real.exp (-η * ((m : ℝ) - 1)) * (2 + ‖(Mpos_sl : Mat2ℂ)‖)) =
          2 + ‖(Mpos_sl : Mat2ℂ)‖ := by
        have hexp1 : Real.exp (η * ((m : ℝ) - 1)) * Real.exp (-η * ((m : ℝ) - 1)) = 1 := by
          rw [← Real.exp_add, show η * ((m : ℝ) - 1) + -η * ((m : ℝ) - 1) = 0 by ring,
            Real.exp_zero]
        have hK1 : (8 * K)⁻¹ * (8 * K) = 1 := inv_mul_cancel₀ (by positivity)
        calc (8 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)) *
              (8 * K * Real.exp (-η * ((m : ℝ) - 1)) * (2 + ‖(Mpos_sl : Mat2ℂ)‖))
            = ((8 * K)⁻¹ * (8 * K)) * (Real.exp (η * ((m : ℝ) - 1)) *
                Real.exp (-η * ((m : ℝ) - 1))) * (2 + ‖(Mpos_sl : Mat2ℂ)‖) := by ring
          _ = 2 + ‖(Mpos_sl : Mat2ℂ)‖ := by rw [hK1, hexp1, one_mul, one_mul]
      linarith
    have htwo_le : 2 ≤ (16 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (16 * K)⁻¹)
      have hcalc : (16 * K)⁻¹ * (32 * K) = 2 := by
        rw [← div_eq_inv_mul, div_eq_iff (by positivity : (16 * K : ℝ) ≠ 0)]; ring
      linarith
    have hsplit : (8 * K)⁻¹ = 2 * (16 * K)⁻¹ := by
      rw [show (16 * K : ℝ) = 2 * (8 * K) by ring, mul_inv]; ring
    have hMpos_ge : (16 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)) ≤ ‖(Mpos_sl : Mat2ℂ)‖ := by
      rw [hsplit] at h2_plus; linarith
    have hexp_n : Real.exp (-2 * η) * Real.exp (η * (n : ℝ)) = Real.exp (η * ((m : ℝ) - 1)) := by
      rw [← Real.exp_add]
      congr 1
      have hmnR : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hmn
      linear_combination -η * hmnR
    calc C * Real.exp (η * (n : ℝ))
        ≤ ((16 * K)⁻¹ * Real.exp (-2 * η)) * Real.exp (η * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      _ = (16 * K)⁻¹ * Real.exp (η * ((m : ℝ) - 1)) := by rw [mul_assoc, hexp_n]
      _ ≤ ‖(Mpos_sl : Mat2ℂ)‖ := hMpos_ge
  · have hlt : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_of_not_ge hbig)
    calc C * Real.exp (η * (n : ℝ))
        ≤ Real.exp (-η * (N₀ : ℝ)) * Real.exp (η * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = Real.exp (η * ((n : ℝ) - (N₀ : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
      _ ≤ ‖(TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ)‖ :=
          Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _

end CombesThomas

/-! ### 2. Uniform Hyperbolicity to Resolvent (Green's Function and Schur's Test) -/

section GreensFunction

private lemma summable_exp_abs_int {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun d : ℤ ↦ Real.exp (-γ * |(d : ℝ)|)) ∧
    ∑' d : ℤ, Real.exp (-γ * |(d : ℝ)|) ≤ 2 * (1 - Real.exp (-γ))⁻¹ := by
  let q : ℝ := Real.exp (-γ)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hterm : ∀ d : ℤ, Real.exp (-γ * |(d : ℝ)|) = q ^ d.natAbs := fun d ↦ by
    rw [show |(d : ℝ)| = (d.natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
      ← Real.exp_nat_mul]
    congr 1; ring
  have hbound : ∀ s : Finset ℤ, ∑ d ∈ s, Real.exp (-γ * |(d : ℝ)|) ≤ 2 * (1 - q)⁻¹ := by
    intro s
    simp_rw [hterm]
    let sPos := s.filter (fun d : ℤ ↦ 0 ≤ d)
    let sNeg := s.filter (fun d : ℤ ↦ ¬ (0 ≤ d))
    have hsplit : ∑ d ∈ s, q ^ d.natAbs =
        (∑ d ∈ sPos, q ^ d.natAbs) + (∑ d ∈ sNeg, q ^ d.natAbs) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun d : ℤ ↦ 0 ≤ d)]
    have hsum_range : ∀ N : ℕ, ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := fun N ↦ by
      rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
      exact (div_le_div_iff_of_pos_right h1q).mpr (by linarith [pow_nonneg hq_nn N])
    have hfin_bound : ∀ t : Finset ℤ, Set.InjOn Int.natAbs (t : Set ℤ) →
        ∑ d ∈ t, q ^ d.natAbs ≤ (1 - q)⁻¹ := fun t hinj ↦ by
      let N : ℕ := t.sup Int.natAbs + 1
      have hsub : t.image Int.natAbs ⊆ Finset.range N := fun k hk ↦ by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hd))
      have h1 : ∑ d ∈ t, q ^ d.natAbs = ∑ k ∈ t.image Int.natAbs, q ^ k :=
        (Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab).symm
      rw [h1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq_nn _).trans
        (hsum_range N)
    have hinjPos : Set.InjOn Int.natAbs (sPos : Set ℤ) := fun a ha b hb hab ↦ by
      have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
      have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
      have ha' : (a.natAbs : ℤ) = a := Int.ofNat_natAbs_of_nonneg ha0
      have hb' : (b.natAbs : ℤ) = b := Int.ofNat_natAbs_of_nonneg hb0
      rw [← ha', ← hb', hab]
    have hinjNeg : Set.InjOn Int.natAbs (sNeg : Set ℤ) := fun a ha b hb hab ↦ by
      have ha0 : a < 0 := not_le.mp (Finset.mem_filter.mp ha).2
      have hb0 : b < 0 := not_le.mp (Finset.mem_filter.mp hb).2
      have ha' : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha0.le
      have hb' : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb0.le
      linarith [show (-a : ℤ) = -b by rw [← ha', ← hb', hab]]
    rw [hsplit]
    linarith [hfin_bound sPos hinjPos, hfin_bound sNeg hinjNeg]
  have hnn : ∀ d : ℤ, 0 ≤ Real.exp (-γ * |(d : ℝ)|) := fun d ↦ (Real.exp_pos _).le
  exact ⟨summable_of_sum_le hnn hbound, Real.tsum_le_of_sum_le hnn hbound⟩

private lemma real_orbit_diff_eq {δ₀ α : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (E : ℝ) (v₀ : Fin 2 → ℝ) :
    let A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0
    let w : ℤ → Fin 2 → ℝ := fun m i ↦
      (((TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ fun j ↦ (v₀ j : ℂ)) i).re
    (∀ m : ℤ, w m 1 = w (m - 1) 0) ∧
    (∀ m : ℤ, w (m + 1) 0 + (qpPotential α v 0 m - E) * w m 0 + w (m - 1) 0 = 0) := by
  intro A w
  let z : ℤ → Fin 2 → ℂ := fun m ↦ (TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ fun j ↦ (v₀ j : ℂ)
  obtain ⟨hz1, hu_eq⟩ := qpSchrodingerCocycle_orbit_eq hv E 0 (fun j ↦ (v₀ j : ℂ))
  change ∀ m : ℤ, z m 1 = z (m - 1) 0 at hz1
  change ∀ m : ℤ, z (m + 1) 0 + ((qpPotential α v 0 m : ℂ) - (E : ℂ)) * z m 0 + z (m - 1) 0 = 0
    at hu_eq
  have hw1 : ∀ m : ℤ, w m 1 = w (m - 1) 0 := fun m ↦ by
    change (z m 1).re = (z (m - 1) 0).re
    rw [hz1 m]
  refine ⟨hw1, fun m ↦ ?_⟩
  have hre := congrArg Complex.re (hu_eq m)
  simpa [w, z, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im] using hre

/-- **Johnson's Theorem (Uniform Hyperbolicity $\implies$ Resolvent)**: if the real-slice
Schrödinger transfer cocycle at energy $E$ is uniformly hyperbolic, then $E$ lies outside the
deterministic spectrum `qpSchrodingerSpectrum α v`. -/
theorem isUniformlyHyperbolic_imp_notMem_spectrum {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ)
    (huh : TransferCocycle.IsUniformlyHyperbolic α
      (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0)) :
    E ∉ qpSchrodingerSpectrum α v := by
  let A := TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0
  obtain ⟨hδ₀, hv_diff, hv_per, _⟩ := isAnalyticPotential_iff.mp hv
  have hv_cont : Continuous fun x : ℝ ↦ v (x : ℂ) :=
    hv_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦ by
      simpa [TransferCocycle.mem_horizontalStrip] using hδ₀
  have hA_cont : Continuous A := by
    refine continuous_induced_rng.mpr ?_
    change Continuous fun x : ℝ ↦ (A x : Mat2ℂ)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · have h00 : Continuous fun x : ℝ ↦ (E : ℂ) - v (x : ℂ) := continuous_const.sub hv_cont
      simpa [A, coe_qpSchrodingerCocycle] using h00
    · simpa [A, coe_qpSchrodingerCocycle] using (continuous_const : Continuous fun _ : ℝ ↦ (-1 : ℂ))
    · simpa [A, coe_qpSchrodingerCocycle] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ))
    · simpa [A, coe_qpSchrodingerCocycle] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
  have hA_per : Function.Periodic A 1 := fun x ↦ by
    ext i j
    have hv1 : v ((x : ℂ) + 1) = v (x : ℂ) :=
      hv_per (x : ℂ) (by simpa [TransferCocycle.mem_horizontalStrip] using hδ₀)
    fin_cases i <;> fin_cases j <;> simp [A, coe_qpSchrodingerCocycle, hv1]
  have hA_real : ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0 := fun x i j ↦ by
    simpa [A] using
      (TransferCocycle.hasRealSlice_iff.mp (hasRealSlice_qpSchrodingerCocycle hv E)) x i j
  obtain ⟨vS, vU, Cs, Cu, γs, γu, δ, hCs, hCu, hγs, hγu, hδ, hvS_unit, hvU_unit, hdich⟩ :=
    exists_exponential_dichotomy_of_uniformlyHyperbolic hα hA_cont hA_per hA_real huh
  let wS : ℤ → Fin 2 → ℝ := fun m i ↦
    (((TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ fun j ↦ (vS j : ℂ)) i).re
  let wU : ℤ → Fin 2 → ℝ := fun m i ↦
    (((TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ fun j ↦ (vU j : ℂ)) i).re
  let uS : ℤ → ℝ := fun m ↦ wS m 0
  let uU : ℤ → ℝ := fun m ↦ wU m 0
  let normS : ℤ → ℝ := fun m ↦ Real.sqrt ((wS m 0) ^ 2 + (wS m 1) ^ 2)
  let normU : ℤ → ℝ := fun m ↦ Real.sqrt ((wU m 0) ^ 2 + (wU m 1) ^ 2)
  let V₀ : ℤ → ℝ := fun m ↦ qpPotential α v 0 m
  obtain ⟨hwS1, huS_eq⟩ := real_orbit_diff_eq hv E vS
  change ∀ m : ℤ, wS m 1 = uS (m - 1) at hwS1
  change ∀ m : ℤ, uS (m + 1) + (V₀ m - E) * uS m + uS (m - 1) = 0 at huS_eq
  obtain ⟨hwU1, huU_eq⟩ := real_orbit_diff_eq hv E vU
  change ∀ m : ℤ, wU m 1 = uU (m - 1) at hwU1
  change ∀ m : ℤ, uU (m + 1) + (V₀ m - E) * uU m + uU (m - 1) = 0 at huU_eq
  -- Constant Wronskian W
  let W : ℝ := uS 0 * uU (-1) - uS (-1) * uU 0
  have hW_step : ∀ m : ℤ, uS (m + 1) * uU m - uS m * uU (m + 1) =
      uS m * uU (m - 1) - uS (m - 1) * uU m := fun m ↦ by
    linear_combination uU m * huS_eq m - uS m * huU_eq m
  have hW_const : ∀ m : ℤ, uS m * uU (m - 1) - uS (m - 1) * uU m = W := fun m ↦ by
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have h := hW_step (k : ℤ)
      rw [add_sub_cancel_right]
      linarith
    | pred k ih =>
      have h := hW_step (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      linarith
  have hangle : ∀ m : ℤ, δ * normS m * normU m ≤ |W| := fun m ↦ by
    have h1 := (hdich m).1
    change δ * normS m * normU m ≤ |uS m * wU m 1 - wS m 1 * uU m| at h1
    rwa [hwS1 m, hwU1 m, hW_const m] at h1
  have hW_ge : δ ≤ |W| := by
    have h0 := hangle 0
    have hnS0 : normS 0 = 1 := by
      simp only [normS, wS, TransferCocycle.qpIterate_zero, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mulVec, Complex.ofReal_re, hvS_unit, Real.sqrt_one]
    have hnU0 : normU 0 = 1 := by
      simp only [normU, wU, TransferCocycle.qpIterate_zero, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mulVec, Complex.ofReal_re, hvU_unit, Real.sqrt_one]
    rwa [hnS0, hnU0, mul_one, mul_one] at h0
  have hW_pos : 0 < |W| := lt_of_lt_of_le hδ hW_ge
  have hW_ne : W ≠ 0 := abs_pos.mp hW_pos
  -- Symmetric Green's kernel G n m
  let G : ℤ → ℤ → ℝ := fun n m ↦ W⁻¹ * if m ≤ n then uS n * uU m else uU n * uS m
  have hG_symm : ∀ n m : ℤ, G n m = G m n := fun n m ↦ by
    dsimp [G]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp only [hlt.le, not_le.mpr hlt, ↓reduceIte]; ring
    · simp only [le_rfl, ↓reduceIte]
    · simp only [hgt.le, not_le.mpr hgt, ↓reduceIte]; ring
  have hG_eq : ∀ n m : ℤ,
      G (n + 1) m + (V₀ n - E) * G n m + G (n - 1) m = if n = m then 1 else 0 := fun n m ↦ by
    dsimp [G]
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have hne : n ≠ m := hlt.ne
      have h1 : ¬ m ≤ n := not_le.mpr hlt
      have h2 : ¬ m ≤ n - 1 := by omega
      have htop : (if m ≤ n + 1 then uS (n + 1) * uU m else uU (n + 1) * uS m) =
          uU (n + 1) * uS m := by
        by_cases hle : m ≤ n + 1
        · have heq : n + 1 = m := by omega
          rw [heq]
          simp only [le_rfl, ↓reduceIte]
          ring
        · simp only [hle, ↓reduceIte]
      rw [htop]
      simp only [h1, h2, hne, ↓reduceIte]
      linear_combination W⁻¹ * uS m * huU_eq n
    · have h1 : n ≤ n + 1 := by omega
      have h2 : n ≤ n := le_rfl
      have h3 : ¬ n ≤ n - 1 := by omega
      simp only [h1, h2, h3, eq_self, ↓reduceIte]
      have hnum : uS (n + 1) * uU n + (V₀ n - E) * (uS n * uU n) + uU (n - 1) * uS n = W := by
        linear_combination uU n * huS_eq n + hW_const n
      calc W⁻¹ * (uS (n + 1) * uU n) + (V₀ n - E) * (W⁻¹ * (uS n * uU n)) +
            W⁻¹ * (uU (n - 1) * uS n)
          = W⁻¹ * (uS (n + 1) * uU n + (V₀ n - E) * (uS n * uU n) + uU (n - 1) * uS n) := by ring
        _ = W⁻¹ * W := by rw [hnum]
        _ = 1 := inv_mul_cancel₀ hW_ne
    · have hne : n ≠ m := hgt.ne'
      have h1 : m ≤ n + 1 := by omega
      have h2 : m ≤ n := hgt.le
      have h3 : m ≤ n - 1 := by omega
      simp only [h1, h2, h3, hne, ↓reduceIte]
      linear_combination W⁻¹ * uU m * huS_eq n
  -- Exponential decay of G
  let C_G : ℝ := max Cs Cu / δ
  let γ_G : ℝ := min γs γu
  have hCG : 0 < C_G := div_pos (lt_of_lt_of_le hCs (le_max_left Cs Cu)) hδ
  have hγG : 0 < γ_G := lt_min hγs hγu
  have hG_decay : ∀ n m : ℤ, |G n m| ≤ C_G * Real.exp (-γ_G * |(n - m : ℝ)|) := fun n m ↦ by
    have huS_le : ∀ k, |uS k| ≤ normS k := fun k ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (wS k 1)])
    have huU_le : ∀ k, |uU k| ≤ normU k := fun k ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (wU k 1)])
    have hprod_le : normS m * normU m ≤ |W| / δ := by
      rw [le_div_iff₀ hδ]
      linarith [hangle m]
    dsimp [G]
    rw [abs_mul, abs_inv]
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte, abs_mul]
      let k : ℕ := (n - m).toNat
      have hk_eq : m + (k : ℤ) = n := by omega
      have hk_abs : |(n - m : ℝ)| = (k : ℝ) := by
        have h1 : (n - m : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : n - m = (k : ℤ))
        rw [h1, abs_of_nonneg (Nat.cast_nonneg k)]
      have hdec := (hdich m).2.1 k
      rw [hk_eq] at hdec
      have hstep : |uS n| * |uU m| ≤ Cs * Real.exp (-γs * (k : ℝ)) * (normS m * normU m) := by
        have h1 := mul_le_mul ((huS_le n).trans hdec) (huU_le m) (abs_nonneg _) (by positivity)
        linarith
      calc |W|⁻¹ * (|uS n| * |uU m|)
          ≤ |W|⁻¹ * (Cs * Real.exp (-γs * (k : ℝ)) * (|W| / δ)) :=
            mul_le_mul_of_nonneg_left
              (hstep.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity)))
              (inv_nonneg.mpr hW_pos.le)
        _ = (Cs / δ) * Real.exp (-γs * (k : ℝ)) := by field_simp [hW_pos.ne', hδ.ne']
        _ ≤ C_G * Real.exp (-γ_G * |(n - m : ℝ)|) := by
            rw [hk_abs]
            exact mul_le_mul (div_le_div_of_nonneg_right (le_max_left Cs Cu) hδ.le)
              (Real.exp_le_exp.mpr (by nlinarith [min_le_left γs γu, Nat.cast_nonneg (α := ℝ) k]))
              (Real.exp_pos _).le hCG.le
    · simp only [hmn, ↓reduceIte, abs_mul]
      let k : ℕ := (m - n).toNat
      have hk_eq : m - (k : ℤ) = n := by omega
      have hk_abs : |(n - m : ℝ)| = (k : ℝ) := by
        have h1 : (n - m : ℝ) = -(k : ℝ) := by exact_mod_cast (by omega : n - m = -(k : ℤ))
        rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      have hdec := (hdich m).2.2 k
      rw [hk_eq] at hdec
      have hstep : |uU n| * |uS m| ≤ Cu * Real.exp (-γu * (k : ℝ)) * (normS m * normU m) := by
        have h1 := mul_le_mul ((huU_le n).trans hdec) (huS_le m) (abs_nonneg _) (by positivity)
        linarith
      calc |W|⁻¹ * (|uU n| * |uS m|)
          ≤ |W|⁻¹ * (Cu * Real.exp (-γu * (k : ℝ)) * (|W| / δ)) :=
            mul_le_mul_of_nonneg_left
              (hstep.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity)))
              (inv_nonneg.mpr hW_pos.le)
        _ = (Cu / δ) * Real.exp (-γu * (k : ℝ)) := by field_simp [hW_pos.ne', hδ.ne']
        _ ≤ C_G * Real.exp (-γ_G * |(n - m : ℝ)|) := by
            rw [hk_abs]
            exact mul_le_mul (div_le_div_of_nonneg_right (le_max_right Cs Cu) hδ.le)
              (Real.exp_le_exp.mpr (by nlinarith [min_le_right γs γu, Nat.cast_nonneg (α := ℝ) k]))
              (Real.exp_pos _).le hCG.le
  -- Schur's test row/column ℓ¹ bounds
  obtain ⟨hsum_exp, htsum_exp⟩ := summable_exp_abs_int hγG
  let M_G : ℝ := C_G * (2 * (1 - Real.exp (-γ_G))⁻¹)
  have hMG : 0 < M_G := mul_pos hCG (mul_pos two_pos
    (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγG)))))
  have hrow_sum : ∀ n : ℤ, Summable (fun m : ℤ ↦ |G n m|) ∧ ∑' m : ℤ, |G n m| ≤ M_G := by
    intro n
    have hdom : Summable (fun m : ℤ ↦ C_G * Real.exp (-γ_G * |(n - m : ℝ)|)) := by
      have hsh : Summable (fun m : ℤ ↦ Real.exp (-γ_G * |((Equiv.subLeft n m : ℤ) : ℝ)|)) :=
        (Equiv.subLeft n).summable_iff.mpr hsum_exp
      simpa [Equiv.subLeft_apply] using hsh.mul_left C_G
    have hs : Summable (fun m : ℤ ↦ |G n m|) :=
      Summable.of_nonneg_of_le (fun m ↦ abs_nonneg _) (fun m ↦ hG_decay n m) hdom
    refine ⟨hs, ?_⟩
    calc ∑' m : ℤ, |G n m|
        ≤ ∑' m : ℤ, C_G * Real.exp (-γ_G * |(n - m : ℝ)|) := hs.tsum_le_tsum (hG_decay n) hdom
      _ = C_G * ∑' m : ℤ, Real.exp (-γ_G * |((Equiv.subLeft n m : ℤ) : ℝ)|) := by
          simp [Equiv.subLeft_apply, tsum_mul_left]
      _ = C_G * ∑' d : ℤ, Real.exp (-γ_G * |(d : ℝ)|) := by
          rw [Equiv.tsum_eq (Equiv.subLeft n) (fun d : ℤ ↦ Real.exp (-γ_G * |(d : ℝ)|))]
      _ ≤ M_G := mul_le_mul_of_nonneg_left htsum_exp hCG.le
  have hcol_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ |G n m|) ∧ ∑' n : ℤ, |G n m| ≤ M_G := fun m ↦ by
    simpa only [hG_symm] using hrow_sum m
  -- Build bounded Green operator T : ℓ²ℤ →L[ℂ] ℓ²ℤ via Schur's test
  have hsum_term : ∀ (ψ : ℓ²ℤ) (n : ℤ), Summable (fun m : ℤ ↦ ‖(G n m : ℂ) * ψ m‖) := fun ψ n ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((hrow_sum n).1.mul_right ‖ψ‖)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ m)
      (abs_nonneg _)
  have hsum_sq : ∀ (ψ : ℓ²ℤ) (n : ℤ), Summable (fun m : ℤ ↦ |G n m| * ‖ψ m‖ ^ 2) := fun ψ n ↦ by
    have hψ2 : Summable (fun m : ℤ ↦ ‖ψ m‖ ^ 2) := by
      simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hψ2.mul_left C_G)
    have hG_le : |G n m| ≤ C_G := (hG_decay n m).trans <| by
      have hexp1 : Real.exp (-γ_G * |(n - m : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (n - m : ℝ)])
      simpa using mul_le_mul_of_nonneg_left hexp1 hCG.le
    exact mul_le_mul_of_nonneg_right hG_le (sq_nonneg _)
  let Tfun : ℓ²ℤ → ℤ → ℂ := fun ψ n ↦ ∑' m : ℤ, (G n m : ℂ) * ψ m
  have hT_schur : ∀ (ψ : ℓ²ℤ) (s : Finset ℤ),
      ∑ n ∈ s, ‖Tfun ψ n‖ ^ (2 : ℝ≥0∞).toReal ≤ (M_G * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal := by
    intro ψ s
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htwo]
    simp_rw [Real.rpow_two]
    have hpt : ∀ n : ℤ, ‖Tfun ψ n‖ ^ 2 ≤ M_G * ∑' m : ℤ, |G n m| * ‖ψ m‖ ^ 2 := fun n ↦ by
      have h1 : ‖Tfun ψ n‖ ≤ ∑' m : ℤ, |G n m| * ‖ψ m‖ := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (hsum_term ψ n)
      have hcs : (∑' m : ℤ, |G n m| * ‖ψ m‖) ^ 2 ≤ M_G * ∑' m : ℤ, |G n m| * ‖ψ m‖ ^ 2 := by
        have hsum_abs : Summable (fun m : ℤ ↦ |G n m| * ‖ψ m‖) := by
          simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hsum_term ψ n
        refine le_of_tendsto (hsum_abs.hasSum.pow 2) (Eventually.of_forall fun F : Finset ℤ ↦ ?_)
        have hsq_eq : (∑ m ∈ F, |G n m| * ‖ψ m‖) ^ 2 =
            (∑ m ∈ F, Real.sqrt |G n m| * (Real.sqrt |G n m| * ‖ψ m‖)) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        rw [hsq_eq]
        have hcsF := Finset.sum_mul_sq_le_sq_mul_sq F (fun m ↦ Real.sqrt |G n m|)
          (fun m ↦ Real.sqrt |G n m| * ‖ψ m‖)
        have hL : ∑ m ∈ F, Real.sqrt |G n m| ^ 2 = ∑ m ∈ F, |G n m| :=
          Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (abs_nonneg _)
        have hR : ∑ m ∈ F, (Real.sqrt |G n m| * ‖ψ m‖) ^ 2 = ∑ m ∈ F, |G n m| * ‖ψ m‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
        rw [hL, hR] at hcsF
        have hF1 : ∑ m ∈ F, |G n m| ≤ M_G :=
          ((hrow_sum n).1.sum_le_tsum F fun _ _ ↦ abs_nonneg _).trans (hrow_sum n).2
        have hF2 : ∑ m ∈ F, |G n m| * ‖ψ m‖ ^ 2 ≤ ∑' m : ℤ, |G n m| * ‖ψ m‖ ^ 2 :=
          (hsum_sq ψ n).sum_le_tsum F fun _ _ ↦ by positivity
        exact hcsF.trans (mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ ↦ by positivity) hMG.le)
      exact ((sq_le_sq₀ (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity)).mpr h1).trans hcs
    have hψ2 : Summable (fun m : ℤ ↦ ‖ψ m‖ ^ 2) := by
      simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hψ_norm_sq : ∑' m : ℤ, ‖ψ m‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
      rw [htwo] at h
      simpa only [Real.rpow_two] using h.symm
    calc ∑ n ∈ s, ‖Tfun ψ n‖ ^ 2
        ≤ ∑ n ∈ s, (M_G * ∑' m : ℤ, |G n m| * ‖ψ m‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hpt n
      _ = M_G * ∑ n ∈ s, ∑' m : ℤ, |G n m| * ‖ψ m‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M_G * ∑' m : ℤ, ∑ n ∈ s, |G n m| * ‖ψ m‖ ^ 2 := by
          rw [Summable.tsum_finsetSum fun n _ ↦ hsum_sq ψ n]
      _ = M_G * ∑' m : ℤ, (∑ n ∈ s, |G n m|) * ‖ψ m‖ ^ 2 := by
          congr 1; refine tsum_congr fun m ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ M_G * ∑' m : ℤ, M_G * ‖ψ m‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hMG.le
          have hs_sum : Summable (fun m : ℤ ↦ (∑ n ∈ s, |G n m|) * ‖ψ m‖ ^ 2) := by
            simp_rw [Finset.sum_mul]
            exact summable_sum fun n _ ↦ hsum_sq ψ n
          exact hs_sum.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
            (((hcol_sum m).1.sum_le_tsum s fun _ _ ↦ abs_nonneg _).trans (hcol_sum m).2)
            (sq_nonneg _)) (hψ2.mul_left M_G)
      _ = (M_G * ‖ψ‖) ^ 2 := by
          rw [tsum_mul_left, hψ_norm_sq]; ring
  have hT_mem : ∀ ψ : ℓ²ℤ, Memℓp (Tfun ψ) 2 := fun ψ ↦ memℓp_gen' (hT_schur ψ)
  let Tlin : ℓ²ℤ →ₗ[ℂ] ℓ²ℤ :=
    { toFun := fun ψ ↦ ⟨Tfun ψ, hT_mem ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext n
        change ∑' m : ℤ, (G n m : ℂ) * (ψ₁ m + ψ₂ m) =
          (∑' m : ℤ, (G n m : ℂ) * ψ₁ m) + (∑' m : ℤ, (G n m : ℂ) * ψ₂ m)
        simp_rw [mul_add]
        exact (hsum_term ψ₁ n).of_norm.tsum_add (hsum_term ψ₂ n).of_norm
      map_smul' := fun c ψ ↦ by
        ext n
        change ∑' m : ℤ, (G n m : ℂ) * (c * ψ m) = c * ∑' m : ℤ, (G n m : ℂ) * ψ m
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ by ring }
  let T : ℓ²ℤ →L[ℂ] ℓ²ℤ := Tlin.mkContinuous M_G fun ψ ↦
    lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (mul_nonneg hMG.le (norm_nonneg ψ)) (hT_schur ψ)
  -- Verify T is the two-sided inverse of H₀ - E • 1
  let H₀ := qpSchrodingerOp α v 0
  let A₀ := H₀ - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
  have hAT : A₀ * T = 1 := by
    ext ψ n
    have hs1 := (hsum_term ψ (n + 1)).of_norm
    have hs0 := ((hsum_term ψ n).of_norm).mul_left ((V₀ n : ℂ) - (E : ℂ))
    have hs2 := (hsum_term ψ (n - 1)).of_norm
    simp only [A₀, H₀, mul_apply_eq_comp, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_apply]
    change Tfun ψ (n + 1) + (V₀ n : ℂ) * Tfun ψ n + Tfun ψ (n - 1) - (E : ℂ) * Tfun ψ n = ψ n
    rw [show Tfun ψ (n + 1) + (V₀ n : ℂ) * Tfun ψ n + Tfun ψ (n - 1) - (E : ℂ) * Tfun ψ n =
        Tfun ψ (n + 1) + ((V₀ n : ℂ) - (E : ℂ)) * Tfun ψ n + Tfun ψ (n - 1) by ring]
    dsimp only [Tfun]
    rw [← tsum_mul_left, ← hs1.tsum_add hs0, ← (hs1.add hs0).tsum_add hs2]
    have hrew : ∀ m : ℤ, (G (n + 1) m : ℂ) * ψ m + ((V₀ n : ℂ) - (E : ℂ)) * ((G n m : ℂ) * ψ m) +
        (G (n - 1) m : ℂ) * ψ m = (if n = m then (1 : ℂ) else 0) * ψ m := fun m ↦ by
      have hEq : ((G (n + 1) m + (V₀ n - E) * G n m + G (n - 1) m : ℝ) : ℂ) =
          if n = m then (1 : ℂ) else 0 := by
        rw [hG_eq n m]; split_ifs <;> simp
      rw [← hEq]
      push_cast; ring
    simp_rw [hrew]
    rw [tsum_eq_single n fun m hm ↦ by simp [Ne.symm hm]]
    simp
  have hTA : T * A₀ = 1 := by
    ext ψ n
    have hψ_shift_p : Summable (fun m : ℤ ↦ (G n m : ℂ) * ψ (m + 1)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((hrow_sum n).1.mul_right ‖ψ‖)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ (m + 1)) (abs_nonneg _)
    have hψ_shift_m : Summable (fun m : ℤ ↦ (G n m : ℂ) * ψ (m - 1)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((hrow_sum n).1.mul_right ‖ψ‖)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ (m - 1)) (abs_nonneg _)
    have hψ_diag : Summable (fun m : ℤ ↦ (G n m : ℂ) * (((V₀ m : ℂ) - (E : ℂ)) * ψ m)) := by
      refine Summable.of_norm ?_
      let B : ℝ := (‖qpPotential α v 0‖ + |E|) * ‖ψ‖
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((hrow_sum n).1.mul_right B)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hV : ‖(V₀ m : ℂ) - (E : ℂ)‖ ≤ ‖qpPotential α v 0‖ + |E| := by
        calc ‖(V₀ m : ℂ) - (E : ℂ)‖
            ≤ ‖(V₀ m : ℂ)‖ + ‖(E : ℂ)‖ := norm_sub_le _ _
          _ = ‖qpPotential α v 0 m‖ + |E| := by simp [V₀]
          _ ≤ ‖qpPotential α v 0‖ + |E| := add_le_add
              (lp.norm_apply_le_norm ENNReal.top_ne_zero (qpPotential α v 0) m) le_rfl
      have hψm : ‖ψ m‖ ≤ ‖ψ‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ m
      exact mul_le_mul_of_nonneg_left (mul_le_mul hV hψm (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (abs_nonneg _))) (abs_nonneg _)
    have hsp_eq : ∑' m : ℤ, (G n m : ℂ) * ψ (m + 1) = ∑' m : ℤ, (G n (m - 1) : ℂ) * ψ m := by
      simpa using
        (Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun m : ℤ ↦ (G n m : ℂ) * ψ (m + 1))).symm
    have hsm_eq : ∑' m : ℤ, (G n m : ℂ) * ψ (m - 1) = ∑' m : ℤ, (G n (m + 1) : ℂ) * ψ m := by
      simpa using
        (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun m : ℤ ↦ (G n m : ℂ) * ψ (m - 1))).symm
    have hsp_sum : Summable (fun m : ℤ ↦ (G n (m - 1) : ℂ) * ψ m) := by
      simpa [Function.comp_def] using (Equiv.subRight (1 : ℤ)).summable_iff.mpr hψ_shift_p
    have hsm_sum : Summable (fun m : ℤ ↦ (G n (m + 1) : ℂ) * ψ m) := by
      simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).summable_iff.mpr hψ_shift_m
    simp only [mul_apply_eq_comp, one_apply_eq_self]
    change ∑' m : ℤ, (G n m : ℂ) * (A₀ ψ m) = ψ n
    have hA₀_apply : ∀ m : ℤ, (G n m : ℂ) * (A₀ ψ m) =
        (G n m : ℂ) * ψ (m + 1) + (G n m : ℂ) * (((V₀ m : ℂ) - (E : ℂ)) * ψ m) +
        (G n m : ℂ) * ψ (m - 1) := fun m ↦ by
      simp only [A₀, H₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_apply, V₀]
      ring
    simp_rw [hA₀_apply]
    rw [(hψ_shift_p.add hψ_diag).tsum_add hψ_shift_m, hψ_shift_p.tsum_add hψ_diag,
      hsp_eq, hsm_eq, ← hsp_sum.tsum_add hψ_diag, ← (hsp_sum.add hψ_diag).tsum_add hsm_sum]
    have hrew : ∀ m : ℤ, (G n (m - 1) : ℂ) * ψ m +
        (G n m : ℂ) * (((V₀ m : ℂ) - (E : ℂ)) * ψ m) + (G n (m + 1) : ℂ) * ψ m =
        (if m = n then (1 : ℂ) else 0) * ψ m := fun m ↦ by
      have hEq : ((G (m + 1) n + (V₀ m - E) * G m n + G (m - 1) n : ℝ) : ℂ) =
          if m = n then (1 : ℂ) else 0 := by
        rw [hG_eq m n]; split_ifs <;> simp
      rw [← hEq, hG_symm n (m - 1), hG_symm n m, hG_symm n (m + 1)]
      push_cast; ring
    simp_rw [hrew]
    rw [tsum_eq_single n fun m hm ↦ by simp [hm]]
    simp
  -- Conclude E ∉ spectrum ℝ H₀ = qpSchrodingerSpectrum α v
  rw [qpSchrodingerSpectrum_def, spectrum.notMem_iff]
  have heq_neg : algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - H₀ = -A₀ := by
    simp only [A₀, algebraMap_real_eq_smul_id, neg_sub]
  rw [heq_neg]
  exact (⟨A₀, T, hAT, hTA⟩ : (ℓ²ℤ →L[ℂ] ℓ²ℤ)ˣ).isUnit.neg

end GreensFunction

end Dynamics
