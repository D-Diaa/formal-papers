module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.TraceClassFields

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable Hilbert–Schmidt Factorization, Polar Approximants, and `L¹` Completeness

Building on `TraceClassFields`, this module establishes the three Borel-selection-free
structural theorems for measurable integrable trace-class operator fields
`F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)`:

1. **Measurable Hilbert–Schmidt factorization (`exists_hsSections_of_traceClassField`)**: every
   weakly `μPl`-a.e. measurable trace-class field `F` with `∫ ‖F x‖ ∂μPl < ∞` factors pointwise
   a.e. as `F x = traceClassOfHSProd he x (sA x) (sB x)` for strictly measurable square-integrable
   coordinate HS sections `sA, sB` with `∫ ‖sA x‖² ∂μPl = ∫ ‖sB x‖² ∂μPl = ∫ ‖F x‖ ∂μPl`.
2. **Measurable contractive polar approximants (`exists_contractive_polar_approx`)**: every such
   `F` admits strictly Gram–Schmidt-measurable contractive operator fields `S k` (`‖S k x‖ ≤ 1`)
   with `∫ x, Tr(F x ∘L S k x) ∂μPl → ∫ x, ‖F x‖ ∂μPl`.
3. **Completeness of `L¹` measurable trace-class fields (`exists_tsum_traceClassField`)**: any
   absolutely summable series of measurable trace-class fields sums a.e. in `TraceClassEnd (H x)`
   to a measurable trace-class field converging in `L¹` trace norm.

## References

- G. Arsac, *Sur l'espace de Banach engendré par les coefficients d'une représentation unitaire*,
  Publ. Dép. Math. (Lyon) **13** (1976), no. 2, 1–101.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press, 1980, Chapter VI.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace
open ComplexConjugate Filter MeasureTheory Topology ContinuousLinearMap
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open PaperLib.TopologicalGroup.PlancherelEquiv

namespace PaperLib

namespace TopologicalGroup

namespace Plancherel

universe u v w

/-! ### Section 1: Measurable HS factorization and contractive polar approximants -/

section PolarFactorization

variable {X : Type w} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- Pointwise AM-GM bound `|ε * √(√t) / (√t + ε)| ≤ √ε / 2` for `0 ≤ t` and `0 < ε`. -/
private lemma abs_eps_fourth_root_div_le {t ε : ℝ} (_ht : 0 ≤ t) (hε : 0 < ε) :
    |ε * Real.sqrt (Real.sqrt t) / (Real.sqrt t + ε)| ≤ Real.sqrt ε / 2 := by
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hden : 0 < Real.sqrt t + ε := by linarith
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hε.le (Real.sqrt_nonneg _)) hden.le),
    div_le_div_iff₀ hden two_pos]
  have hamgm : 0 ≤ (Real.sqrt (Real.sqrt t) - Real.sqrt ε) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt (Real.sqrt t) - Real.sqrt ε) ^ 2 =
      Real.sqrt t + ε - 2 * (Real.sqrt (Real.sqrt t) * Real.sqrt ε) := by
    have h1 : Real.sqrt (Real.sqrt t) ^ 2 = Real.sqrt t := Real.sq_sqrt hst
    have h2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith
  have h2 : 2 * (Real.sqrt (Real.sqrt t) * Real.sqrt ε) ≤ Real.sqrt t + ε := by linarith
  have h3 : ε * Real.sqrt (Real.sqrt t) * 2 =
      Real.sqrt ε * (2 * (Real.sqrt (Real.sqrt t) * Real.sqrt ε)) := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc ε * Real.sqrt (Real.sqrt t) * 2
        = (Real.sqrt ε * Real.sqrt ε) * Real.sqrt (Real.sqrt t) * 2 := by rw [hsq]
      _ = Real.sqrt ε * (2 * (Real.sqrt (Real.sqrt t) * Real.sqrt ε)) := by ring
  nlinarith [Real.sqrt_nonneg ε]

/-- Operator-norm bound `‖(r^2)⁻¹ • (T† ∘L T)‖ ≤ 1` when `0 < r` and `‖T‖ ≤ r`. -/
private lemma norm_rescaled_adjoint_comp_le_one {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : K →L[ℂ] K) {r : ℝ} (hr : 0 < r)
    (hle : ‖T‖ ≤ r) : ‖(r ^ 2)⁻¹ • (T.adjoint ∘L T)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  calc (r ^ 2)⁻¹ * ‖T.adjoint ∘L T‖
      ≤ (r ^ 2)⁻¹ * (‖T.adjoint‖ * ‖T‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (inv_nonneg.mpr (sq_nonneg r))
    _ = (r ^ 2)⁻¹ * (‖T‖ ^ 2) := by rw [LinearIsometryEquiv.norm_map, ← sq]
    _ ≤ (r ^ 2)⁻¹ * (r ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg T) hle 2)
          (inv_nonneg.mpr (sq_nonneg r))
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')

/-- Single-fiber norm convergence `A_k ∘L B → T` for the regularized polar square-root factor. -/
private lemma tendsto_polarApprox_comp_sqrtModulus {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : K →L[ℂ] K) {r : ℝ} (hr : 0 < r)
    (hle : ‖T‖ ≤ r) :
    let Q : K →L[ℂ] K := (r ^ 2)⁻¹ • (T.adjoint ∘L T)
    let B : K →L[ℂ] K := Real.sqrt r • cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) Q
    let hk (k : ℕ) (t : ℝ) : ℝ := Real.sqrt (Real.sqrt t) / (Real.sqrt t + 1 / ((k : ℝ) + 1))
    Tendsto (fun k : ℕ ↦ ((Real.sqrt r)⁻¹ • (T ∘L cfc (hk k) Q)) ∘L B) atTop (𝓝 T) := by
  intro Q B hk
  have hQ_nn : 0 ≤ Q := smul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T))
  have hQ_sa : IsSelfAdjoint Q := (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ_nn).isSelfAdjoint
  have hQ_norm : ‖Q‖ ≤ 1 := norm_rescaled_adjoint_comp_le_one T hr hle
  have hspec : spectrum ℝ Q ⊆ Set.Icc 0 1 := spectrum_subset_Icc_zero_one hQ_nn hQ_norm
  have hmod_eq : T.modulus = r • cfc Real.sqrt Q := modulus_eq_smul_cfc_sqrt T hr
  let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have heps_pos (k : ℕ) : 0 < eps k := by positivity
  have hhk_cont (k : ℕ) : ContinuousOn (hk k) (Set.Icc 0 1) := by
    refine (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn.div
      (Real.continuous_sqrt.continuousOn.add continuousOn_const) fun t _ ↦ ?_
    change Real.sqrt t + eps k ≠ 0; linarith [Real.sqrt_nonneg t, heps_pos k]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hbd (k : ℕ) : ‖((Real.sqrt r)⁻¹ • (T ∘L cfc (hk k) Q)) ∘L B - T‖ ≤ r * eps k := by
    have hcomp : ((Real.sqrt r)⁻¹ • (T ∘L cfc (hk k) Q)) ∘L B =
        T ∘L cfc (fun t ↦ Real.sqrt t / (Real.sqrt t + eps k)) Q := by
      simp only [B]
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hr), one_smul, ContinuousLinearMap.comp_assoc]
      congr 1
      change cfc (hk k) Q * cfc (fun t ↦ Real.sqrt (Real.sqrt t)) Q = _
      rw [← cfc_mul (R := ℝ) (hk k) (fun t ↦ Real.sqrt (Real.sqrt t)) Q
        ((hhk_cont k).mono hspec) (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn]
      refine cfc_congr fun t _ ↦ ?_
      simp only [hk, eps, div_mul_eq_mul_div, Real.mul_self_sqrt (Real.sqrt_nonneg t)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hdiff : ((Real.sqrt r)⁻¹ • (T ∘L cfc (hk k) Q)) ∘L B - T =
        T ∘L cfc (fun t ↦ -eps k / (Real.sqrt t + eps k)) Q := by
      rw [hcomp]
      have hid : T = T ∘L cfc (fun _ : ℝ ↦ (1 : ℝ)) Q := by
        have := hQ_sa; rw [cfc_const_one ℝ Q]; rfl
      conv_lhs => rhs; rw [hid]
      rw [← ContinuousLinearMap.comp_sub,
        ← cfc_sub (R := ℝ) (fun t ↦ Real.sqrt t / (Real.sqrt t + eps k))
          (fun _ : ℝ ↦ (1 : ℝ)) Q _ continuousOn_const]
      · congr 1
        refine cfc_congr fun t _ ↦ ?_
        have hden : Real.sqrt t + eps k ≠ 0 := by linarith [Real.sqrt_nonneg t, heps_pos k]
        field_simp [hden]; ring
      · refine (Real.continuous_sqrt.continuousOn.div
          (Real.continuous_sqrt.continuousOn.add continuousOn_const) fun t _ ↦ ?_).mono hspec
        change Real.sqrt t + eps k ≠ 0; linarith [Real.sqrt_nonneg t, heps_pos k]
    rw [hdiff, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.norm_modulus_apply,
      hmod_eq, smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
    have hmul : cfc Real.sqrt Q (cfc (fun t ↦ -eps k / (Real.sqrt t + eps k)) Q v) =
        cfc (fun t ↦ Real.sqrt t * (-eps k / (Real.sqrt t + eps k))) Q v := by
      change (cfc Real.sqrt Q * cfc (fun t ↦ -eps k / (Real.sqrt t + eps k)) Q) v = _
      rw [← cfc_mul (R := ℝ) Real.sqrt (fun t ↦ -eps k / (Real.sqrt t + eps k)) Q
        Real.continuous_sqrt.continuousOn _]
      refine (continuousOn_const.div
        (Real.continuous_sqrt.continuousOn.add continuousOn_const) fun t _ ↦ ?_).mono hspec
      change Real.sqrt t + eps k ≠ 0; linarith [Real.sqrt_nonneg t, heps_pos k]
    rw [hmul]
    have hcfcnorm : ‖cfc (fun t ↦ Real.sqrt t * (-eps k / (Real.sqrt t + eps k))) Q‖ ≤ eps k := by
      refine norm_cfc_le (heps_pos k).le fun t _ ↦ ?_
      have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hden : 0 < Real.sqrt t + eps k := by linarith [heps_pos k]
      rw [Real.norm_eq_abs, mul_div_assoc', abs_div, abs_of_pos hden,
        abs_mul, abs_neg, abs_of_nonneg hst, abs_of_pos (heps_pos k), div_le_iff₀ hden]
      nlinarith [heps_pos k]
    calc r * ‖cfc (fun t ↦ Real.sqrt t * (-eps k / (Real.sqrt t + eps k))) Q v‖
        ≤ r * (‖cfc (fun t ↦ Real.sqrt t * (-eps k / (Real.sqrt t + eps k))) Q‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) hr.le
      _ ≤ r * (eps k * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcfcnorm (norm_nonneg v)) hr.le
      _ = r * eps k * ‖v‖ := by ring
  have heps_lim : Tendsto (fun k : ℕ ↦ r * eps k) atTop (𝓝 0) := by
    have h1 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.mul h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp heps_lim δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hlt : r * eps k < δ := by
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  exact (hbd k).trans_lt hlt

/-- Single-fiber norm convergence `A_k† ∘L A_k → |T|` for the regularized polar factor. -/
private lemma tendsto_polarApprox_adj_comp_self {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : K →L[ℂ] K) {r : ℝ} (hr : 0 < r)
    (hle : ‖T‖ ≤ r) :
    let Q : K →L[ℂ] K := (r ^ 2)⁻¹ • (T.adjoint ∘L T)
    let hk (k : ℕ) (t : ℝ) : ℝ := Real.sqrt (Real.sqrt t) / (Real.sqrt t + 1 / ((k : ℝ) + 1))
    let Ak (k : ℕ) : K →L[ℂ] K := (Real.sqrt r)⁻¹ • (T ∘L cfc (hk k) Q)
    Tendsto (fun k : ℕ ↦ (Ak k).adjoint ∘L Ak k) atTop (𝓝 T.modulus) := by
  intro Q hk Ak
  have hQ_nn : 0 ≤ Q := smul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T))
  have hQ_sa : IsSelfAdjoint Q := (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ_nn).isSelfAdjoint
  have hQ_norm : ‖Q‖ ≤ 1 := norm_rescaled_adjoint_comp_le_one T hr hle
  have hspec : spectrum ℝ Q ⊆ Set.Icc 0 1 := spectrum_subset_Icc_zero_one hQ_nn hQ_norm
  have hmod_eq : T.modulus = r • cfc Real.sqrt Q := modulus_eq_smul_cfc_sqrt T hr
  let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have heps_pos (k : ℕ) : 0 < eps k := by positivity
  have hhk_cont (k : ℕ) : ContinuousOn (hk k) (Set.Icc 0 1) := by
    refine (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn.div
      (Real.continuous_sqrt.continuousOn.add continuousOn_const) fun t _ ↦ ?_
    change Real.sqrt t + eps k ≠ 0; linarith [Real.sqrt_nonneg t, heps_pos k]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hbd (k : ℕ) : ‖(Ak k).adjoint ∘L Ak k - T.modulus‖ ≤ 2 * r * eps k := by
    have hAk_sq : (Ak k).adjoint ∘L Ak k = r • cfc (fun t ↦ t * (hk k t) ^ 2) Q := by
      simp only [Ak]
      rw [adjoint_real_smul, ContinuousLinearMap.adjoint_comp, adjoint_cfc_real,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        ← mul_inv, Real.mul_self_sqrt hr.le]
      have hTQT : T.adjoint ∘L T = (r ^ 2) • Q := by
        simp only [Q, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
      calc r⁻¹ • (cfc (hk k) Q ∘L T.adjoint ∘L T ∘L cfc (hk k) Q)
          = r⁻¹ • (cfc (hk k) Q ∘L ((T.adjoint ∘L T) ∘L cfc (hk k) Q)) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = r⁻¹ • (cfc (hk k) Q ∘L (((r ^ 2) • Q) ∘L cfc (hk k) Q)) := by rw [hTQT]
        _ = r • (cfc (hk k) Q ∘L (Q ∘L cfc (hk k) Q)) := by
            rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
              sq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ = r • cfc (fun t ↦ t * (hk k t) ^ 2) Q := by
            congr 1
            have hQid : Q = cfc id Q := (cfc_id ℝ Q).symm
            change cfc (hk k) Q * (Q * cfc (hk k) Q) = _
            conv_lhs => rhs; lhs; rw [hQid]
            rw [← cfc_mul (R := ℝ) id (hk k) Q continuousOn_id ((hhk_cont k).mono hspec),
              ← cfc_mul (R := ℝ) (hk k) (fun t ↦ id t * hk k t) Q
                ((hhk_cont k).mono hspec) (continuousOn_id.mul ((hhk_cont k).mono hspec))]
            exact cfc_congr fun t _ ↦ by simp only [id_eq]; ring
    rw [hAk_sq, hmod_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    have hsub : cfc (fun t ↦ t * (hk k t) ^ 2) Q - cfc Real.sqrt Q =
        cfc (fun t ↦ t * (hk k t) ^ 2 - Real.sqrt t) Q :=
      (cfc_sub (R := ℝ) (fun t ↦ t * (hk k t) ^ 2) Real.sqrt Q
        (continuousOn_id.mul (((hhk_cont k).mono hspec).pow 2))
        Real.continuous_sqrt.continuousOn).symm
    rw [hsub]
    have hcfcle : ‖cfc (fun t ↦ t * (hk k t) ^ 2 - Real.sqrt t) Q‖ ≤ 2 * eps k := by
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (hspec ht).1
      have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hden : 0 < Real.sqrt t + eps k := by linarith [heps_pos k]
      have hsq1 : Real.sqrt (Real.sqrt t) ^ 2 = Real.sqrt t := Real.sq_sqrt hst
      have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
      have halg : t * (hk k t) ^ 2 - Real.sqrt t =
          -(Real.sqrt t * eps k * (2 * Real.sqrt t + eps k)) / (Real.sqrt t + eps k) ^ 2 := by
        have hstep : t * (hk k t) ^ 2 - Real.sqrt t =
            Real.sqrt t ^ 2 * (Real.sqrt t / (Real.sqrt t + eps k) ^ 2) - Real.sqrt t := by
          simp only [hk, eps, div_pow, hsq1, hsq2]
        rw [hstep]
        field_simp [hden.ne']; ring
      rw [Real.norm_eq_abs, halg, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ Real.sqrt t * eps k * (2 * Real.sqrt t + eps k)),
        abs_of_pos (sq_pos_of_pos hden), div_le_iff₀ (sq_pos_of_pos hden)]
      have hdiff_nn : 0 ≤ eps k * (3 * Real.sqrt t * eps k + 2 * eps k ^ 2) := by positivity
      nlinarith
    calc r * ‖cfc (fun t ↦ t * (hk k t) ^ 2 - Real.sqrt t) Q‖
        ≤ r * (2 * eps k) := mul_le_mul_of_nonneg_left hcfcle hr.le
      _ = 2 * r * eps k := by ring
  have heps_lim : Tendsto (fun k : ℕ ↦ 2 * r * eps k) atTop (𝓝 0) := by
    have h1 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.mul h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp heps_lim δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hlt : 2 * r * eps k < δ := by
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  exact (hbd k).trans_lt hlt

/-- **Measurable Hilbert–Schmidt factorization** of a measurable integrable trace-class field
`F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)`: produces strictly measurable square-integrable
coordinate HS sections `sA, sB` of `hsBasis he` with `traceClassOfHSProd he x (sA x) (sB x) = F x`
for `μPl`-a.e. `x` and `∫ ‖sA x‖² ∂μPl = ∫ ‖sB x‖² ∂μPl = ∫ ‖F x‖ ∂μPl`. -/
theorem exists_hsSections_of_traceClassField {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e)
    {F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)}
    (hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap))
    (hF_int : Integrable (fun x : X ↦ ‖F x‖) μPl) :
    ∃ (sA sB : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x),
      IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl sA ∧
      IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl sB ∧
      (∀ᵐ x ∂μPl, traceClassOfHSProd he x (sA x) (sB x) = F x) ∧
      (∫ x : X, ‖sA x‖ ^ 2 ∂μPl) = (∫ x : X, ‖F x‖ ∂μPl) ∧
      (∫ x : X, ‖sB x‖ ^ 2 ∂μPl) = (∫ x : X, ‖F x‖ ∂μPl) := by
  let T (x : X) : H x →L[ℂ] H x := (F x).toContinuousLinearMap
  let r (x : X) : ℝ := ‖F x‖ + 1
  have hr_pos (x : X) : 0 < r x := by positivity
  have hr_ge (x : X) : ‖T x‖ ≤ r x :=
    (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (F x)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hr_meas : AEStronglyMeasurable r μPl :=
    hF_int.aestronglyMeasurable.add aestronglyMeasurable_const
  let Q (x : X) : H x →L[ℂ] H x := (r x ^ 2)⁻¹ • ((T x).adjoint ∘L T x)
  have hQ_nn (x : X) : 0 ≤ Q x :=
    smul_nonneg (inv_nonneg.mpr (sq_nonneg (r x)))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self (T x)))
  have hQ_norm (x : X) : ‖Q x‖ ≤ 1 :=
    norm_rescaled_adjoint_comp_le_one (T x) (hr_pos x) (hr_ge x)
  have hQ_meas : WeaklyAEMeasurable e μPl Q :=
    (hF_meas.adjoint.comp he hF_meas).smul_real
      ((hr_meas.pow 2).aemeasurable.inv).aestronglyMeasurable
  have hmod_eq (x : X) : (T x).modulus = r x • cfc Real.sqrt (Q x) :=
    modulus_eq_smul_cfc_sqrt (T x) (hr_pos x)
  let B (x : X) : H x →L[ℂ] H x :=
    Real.sqrt (r x) • cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) (Q x)
  have hB_eq (x : X) : B x = cfc Real.sqrt (T x).modulus :=
    sqrt_modulus_eq_smul_cfc_fourthRoot (T x) (hr_pos x)
  have hB_hs (x : X) : (B x).IsHilbertSchmidt := by
    rw [hB_eq x]; exact sqrt_modulus_isHilbertSchmidt (F x)
  have hB_hsnorm (x : X) : (B x).hilbertSchmidtNorm ^ 2 = ‖F x‖ := by
    rw [hB_eq x]; exact sq_hilbertSchmidtNorm_sqrt_modulus (F x)
  have hB_meas : WeaklyAEMeasurable e μPl B :=
    (hQ_meas.cfc_of_continuousOn he hQ_nn hQ_norm
      (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn).smul_real
        (Real.continuous_sqrt.comp_aestronglyMeasurable hr_meas)
  let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have heps_pos (k : ℕ) : 0 < eps k := by positivity
  let hk (k : ℕ) (t : ℝ) : ℝ := Real.sqrt (Real.sqrt t) / (Real.sqrt t + eps k)
  have hhk_cont (k : ℕ) : ContinuousOn (hk k) (Set.Icc 0 1) := by
    refine (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn.div
      (Real.continuous_sqrt.continuousOn.add continuousOn_const) fun t _ ↦ ?_
    change Real.sqrt t + eps k ≠ 0
    linarith [Real.sqrt_nonneg t, heps_pos k]
  let Ak (k : ℕ) (x : X) : H x →L[ℂ] H x :=
    (Real.sqrt (r x))⁻¹ • (T x ∘L cfc (hk k) (Q x))
  have hAk_meas (k : ℕ) : WeaklyAEMeasurable e μPl (Ak k) :=
    (hF_meas.comp he (hQ_meas.cfc_of_continuousOn he hQ_nn hQ_norm (hhk_cont k))).smul_real
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hr_meas).aemeasurable.inv
        ).aestronglyMeasurable
  have hAk_diff_norm (m n : ℕ) (x : X) :
      ‖Ak m x - Ak n x‖ ≤
        Real.sqrt (r x) * (Real.sqrt (eps m) / 2 + Real.sqrt (eps n) / 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hspec : spectrum ℝ (Q x) ⊆ Set.Icc 0 1 :=
      spectrum_subset_Icc_zero_one (hQ_nn x) (hQ_norm x)
    have hsub : Ak m x - Ak n x =
        (Real.sqrt (r x))⁻¹ • (T x ∘L cfc (fun t ↦ hk m t - hk n t) (Q x)) := by
      simp only [Ak]
      rw [← smul_sub, ← ContinuousLinearMap.comp_sub,
        ← cfc_sub (R := ℝ) (hk m) (hk n) (Q x) ((hhk_cont m).mono hspec) ((hhk_cont n).mono hspec)]
    rw [hsub, smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.norm_modulus_apply, hmod_eq x,
      smul_apply, norm_smul, Real.norm_of_nonneg (hr_pos x).le, ← mul_assoc]
    have hcoeff : (Real.sqrt (r x))⁻¹ * r x = Real.sqrt (r x) := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt (hr_pos x).le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hr_pos x)), one_mul]
    rw [hcoeff]
    have hcomp : cfc Real.sqrt (Q x) (cfc (fun t ↦ hk m t - hk n t) (Q x) v) =
        cfc (fun t ↦ Real.sqrt t * (hk m t - hk n t)) (Q x) v := by
      change (cfc Real.sqrt (Q x) * cfc (fun t ↦ hk m t - hk n t) (Q x)) v = _
      rw [← cfc_mul (R := ℝ) Real.sqrt (fun t ↦ hk m t - hk n t) (Q x)
        Real.continuous_sqrt.continuousOn (((hhk_cont m).sub (hhk_cont n)).mono hspec)]
    rw [hcomp]
    have hbound : ‖cfc (fun t ↦ Real.sqrt t * (hk m t - hk n t)) (Q x)‖ ≤
        Real.sqrt (eps m) / 2 + Real.sqrt (eps n) / 2 := by
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (hspec ht).1
      have hden_m : Real.sqrt t + eps m ≠ 0 := by linarith [Real.sqrt_nonneg t, heps_pos m]
      have hden_n : Real.sqrt t + eps n ≠ 0 := by linarith [Real.sqrt_nonneg t, heps_pos n]
      have halg : Real.sqrt t * (hk m t - hk n t) =
          (eps n * Real.sqrt (Real.sqrt t) / (Real.sqrt t + eps n)) -
          (eps m * Real.sqrt (Real.sqrt t) / (Real.sqrt t + eps m)) := by
        simp only [hk]; field_simp [hden_m, hden_n]; ring
      rw [Real.norm_eq_abs, halg]
      exact (abs_sub _ _).trans (by
        linarith [abs_eps_fourth_root_div_le ht0 (heps_pos n),
          abs_eps_fourth_root_div_le ht0 (heps_pos m)])
    calc Real.sqrt (r x) * ‖cfc (fun t ↦ Real.sqrt t * (hk m t - hk n t)) (Q x) v‖
        ≤ Real.sqrt (r x) * (‖cfc (fun t ↦ Real.sqrt t * (hk m t - hk n t)) (Q x)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (r x) * ((Real.sqrt (eps m) / 2 + Real.sqrt (eps n) / 2) * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbound (norm_nonneg v)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (r x) * (Real.sqrt (eps m) / 2 + Real.sqrt (eps n) / 2) * ‖v‖ := by ring
  have hAk_cauchy (x : X) : CauchySeq fun k ↦ Ak k x := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have heps_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (r x) * (Real.sqrt (eps k) / 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ ↦ Real.sqrt (eps k)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rw [Real.sqrt_zero] at h2
      simpa using (tendsto_const_nhds.mul (h2.div_const 2))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp heps_lim (δ / 2) (half_pos hδ))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : Real.sqrt (r x) * (Real.sqrt (eps m) / 2) < δ / 2 := by
      have := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
    have h2 : Real.sqrt (r x) * (Real.sqrt (eps n) / 2) < δ / 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
    calc ‖Ak m x - Ak n x‖
        ≤ Real.sqrt (r x) * (Real.sqrt (eps m) / 2 + Real.sqrt (eps n) / 2) :=
          hAk_diff_norm m n x
      _ = Real.sqrt (r x) * (Real.sqrt (eps m) / 2) +
            Real.sqrt (r x) * (Real.sqrt (eps n) / 2) := by ring
      _ < δ := by linarith
  have hA_ex (x : X) : ∃ L : H x →L[ℂ] H x, Tendsto (fun k ↦ Ak k x) atTop (𝓝 L) :=
    cauchySeq_tendsto_of_complete (hAk_cauchy x)
  choose A hA_lim using hA_ex
  have hA_meas : WeaklyAEMeasurable e μPl A :=
    WeaklyAEMeasurable.of_tendsto_opNorm hAk_meas (Eventually.of_forall hA_lim)
  have hAB_eq (x : X) : A x ∘L B x = T x := by
    have hlim1 : Tendsto (fun k ↦ Ak k x ∘L B x) atTop (𝓝 (A x ∘L B x)) :=
      ((ContinuousLinearMap.compL ℂ (H x) (H x) (H x)).flip
        (B x)).continuous.continuousAt.tendsto.comp
        (hA_lim x)
    exact tendsto_nhds_unique hlim1
      (tendsto_polarApprox_comp_sqrtModulus (T x) (hr_pos x) (hr_ge x))
  have hAA_eq (x : X) : (A x).adjoint ∘L A x = (T x).modulus := by
    have hlim_adj : Tendsto (fun k ↦ (Ak k x).adjoint) atTop (𝓝 (A x).adjoint) :=
      ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp (hA_lim x)
    have hlim1 : Tendsto (fun k ↦ (Ak k x).adjoint ∘L Ak k x) atTop (𝓝 ((A x).adjoint ∘L A x)) :=
      (ContinuousLinearMap.compL ℂ (H x) (H x) (H x)).continuous₂.continuousAt.tendsto.comp
        (hlim_adj.prodMk_nhds (hA_lim x))
    exact tendsto_nhds_unique hlim1 (tendsto_polarApprox_adj_comp_self (T x) (hr_pos x) (hr_ge x))
  have hA_norm_apply (x : X) (v : H x) : ‖A x v‖ = ‖B x v‖ := by
    have h1 : ⟪A x v, A x v⟫_ℂ = ⟪B x v, B x v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        hAA_eq x, hB_eq x, ← ContinuousLinearMap.adjoint_inner_right, adjoint_cfc_real,
        ← ContinuousLinearMap.comp_apply, cfc_sqrt_comp_cfc_sqrt (T x).modulus_nonneg]
    have h2 : ‖A x v‖ ^ 2 = ‖B x v‖ ^ 2 := by
      have hre := congrArg (RCLike.re (K := ℂ)) h1
      simpa only [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re] using hre
    nlinarith [norm_nonneg (A x v), norm_nonneg (B x v)]
  have hA_hs (x : X) : (A x).IsHilbertSchmidt := by
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (H x)
    rw [(A x).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b]
    have heq : (A x).hilbertSchmidtEnergy b = (B x).hilbertSchmidtEnergy b := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← ofReal_norm, hA_norm_apply]
    rw [heq, ← (B x).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b]
    exact hB_hs x
  have hA_hsnorm (x : X) : (A x).hilbertSchmidtNorm ^ 2 = ‖F x‖ := by
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (H x)
    rw [(A x).sq_hilbertSchmidtNorm b]
    have heq : (A x).hilbertSchmidtEnergy b = (B x).hilbertSchmidtEnergy b := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← ofReal_norm, hA_norm_apply]
    rw [heq, ← (B x).sq_hilbertSchmidtNorm b, hB_hsnorm x]
  let rawA (x : X) : FiberSpace.{w, v} (gsSupportPair e) x := hsMatrixOfOp he x (B x) (hB_hs x)
  let rawB (x : X) : FiberSpace.{w, v} (gsSupportPair e) x :=
    hsMatrixOfOp he x (A x).adjoint (hA_hs x).adjoint
  have hrawA_meas (p : ℕ) : AEStronglyMeasurable (fun x : X ↦ (rawA x).val p) μPl := by
    have heq : (fun x : X ↦ (rawA x).val p) =
        fun x : X ↦ ⟪gsVec e (Nat.unpair p).1 x, B x (gsVec e (Nat.unpair p).2 x)⟫_ℂ :=
      funext fun x ↦ hsMatrixOfOp_val he x (B x) (hB_hs x) p
    rw [heq]
    exact (weaklyAEMeasurable_iff_gsVec he).mp hB_meas _ _
  have hrawB_meas (p : ℕ) : AEStronglyMeasurable (fun x : X ↦ (rawB x).val p) μPl := by
    have heq : (fun x : X ↦ (rawB x).val p) =
        fun x : X ↦ ⟪gsVec e (Nat.unpair p).1 x, (A x).adjoint (gsVec e (Nat.unpair p).2 x)⟫_ℂ :=
      funext fun x ↦ hsMatrixOfOp_val he x (A x).adjoint (hA_hs x).adjoint p
    rw [heq]
    exact (weaklyAEMeasurable_iff_gsVec he).mp hA_meas.adjoint _ _
  have hrawA_norm (x : X) : ‖rawA x‖ ^ 2 = ‖F x‖ := by rw [norm_hsMatrixOfOp, hB_hsnorm x]
  have hrawB_norm (x : X) : ‖rawB x‖ ^ 2 = ‖F x‖ := by
    rw [norm_hsMatrixOfOp, ContinuousLinearMap.hilbertSchmidtNorm_adjoint, hA_hsnorm x]
  obtain ⟨sA, hsA_sq, hsA_ae⟩ := exists_isSquareIntegrableSection_ae_eq he hrawA_meas
    (hF_int.congr (Eventually.of_forall fun x ↦ (hrawA_norm x).symm))
  obtain ⟨sB, hsB_sq, hsB_ae⟩ := exists_isSquareIntegrableSection_ae_eq he hrawB_meas
    (hF_int.congr (Eventually.of_forall fun x ↦ (hrawB_norm x).symm))
  refine ⟨sA, sB, hsA_sq, hsB_sq, ?_, ?_, ?_⟩
  · filter_upwards [hsA_ae, hsB_ae] with x hAeq hBeq
    rw [hAeq, hBeq]
    refine TauCeti.OperatorGauge.Carrier.ext ?_
    rw [toContinuousLinearMap_traceClassOfHSProd, opOfHSMatrix_hsMatrixOfOp,
      opOfHSMatrix_hsMatrixOfOp, ContinuousLinearMap.adjoint_adjoint, hAB_eq x]
  · exact integral_congr_ae (hsA_ae.mono fun x hx ↦ by dsimp only; rw [hx, hrawA_norm x])
  · exact integral_congr_ae (hsB_ae.mono fun x hx ↦ by dsimp only; rw [hx, hrawB_norm x])

/-- **Measurable contractive polar approximants** for a measurable integrable trace-class field
`F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)`: produces a sequence `S : ℕ → ∀ x, H x →L[ℂ] H x`
of strictly Gram–Schmidt-measurable contractive operator fields (`‖S k x‖ ≤ 1`) such that
`∫ x, Tr(F x ∘L S k x) ∂μPl → (∫ x, ‖F x‖ ∂μPl : ℂ)` as `k → ∞`. -/
theorem exists_contractive_polar_approx {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e)
    {F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)}
    (hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap))
    (hF_int : Integrable (fun x : X ↦ ‖F x‖) μPl) :
    ∃ S : ℕ → ∀ x : X, H x →L[ℂ] H x,
      (∀ k x, ‖S k x‖ ≤ 1) ∧
      (∀ k i j, Measurable fun x : X ↦ ⟪gsVec e i x, S k x (gsVec e j x)⟫_ℂ) ∧
      Tendsto (fun k ↦ ∫ x : X,
          TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (S k x) (F x)) ∂μPl)
        atTop (𝓝 ((∫ x : X, ‖F x‖ ∂μPl : ℝ) : ℂ)) := by
  let T (x : X) : H x →L[ℂ] H x := (F x).toContinuousLinearMap
  let r (x : X) : ℝ := ‖F x‖ + 1
  have hr_pos (x : X) : 0 < r x := by positivity
  have hr_ge (x : X) : ‖T x‖ ≤ r x :=
    (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (F x)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hr_meas : AEStronglyMeasurable r μPl :=
    hF_int.aestronglyMeasurable.add aestronglyMeasurable_const
  let Q (x : X) : H x →L[ℂ] H x := (r x ^ 2)⁻¹ • ((T x).adjoint ∘L T x)
  have hQ_nn (x : X) : 0 ≤ Q x :=
    smul_nonneg (inv_nonneg.mpr (sq_nonneg (r x)))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self (T x)))
  have hQ_norm (x : X) : ‖Q x‖ ≤ 1 :=
    norm_rescaled_adjoint_comp_le_one (T x) (hr_pos x) (hr_ge x)
  have hQ_meas : WeaklyAEMeasurable e μPl Q :=
    (hF_meas.adjoint.comp he hF_meas).smul_real
      ((hr_meas.pow 2).aemeasurable.inv).aestronglyMeasurable
  have hmod_eq (x : X) : (T x).modulus = r x • cfc Real.sqrt (Q x) :=
    modulus_eq_smul_cfc_sqrt (T x) (hr_pos x)
  let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have heps_pos (k : ℕ) : 0 < eps k := by positivity
  let gk (k : ℕ) (t : ℝ) : ℝ := (Real.sqrt t + eps k)⁻¹
  have hgk_cont (k : ℕ) : ContinuousOn (gk k) (Set.Icc 0 1) := by
    refine (Real.continuous_sqrt.continuousOn.add continuousOn_const).inv₀ fun t _ ↦ ?_
    change Real.sqrt t + eps k ≠ 0
    linarith [Real.sqrt_nonneg t, heps_pos k]
  let rawS (k : ℕ) (x : X) : H x →L[ℂ] H x :=
    cfc (gk k) (Q x) ∘L ((r x)⁻¹ • (T x).adjoint)
  have hrawS_meas (k : ℕ) : WeaklyAEMeasurable e μPl (rawS k) :=
    (hQ_meas.cfc_of_continuousOn he hQ_nn hQ_norm (hgk_cont k)).comp he
      (hF_meas.adjoint.smul_real (hr_meas.aemeasurable.inv).aestronglyMeasurable)
  have hrawS_norm (k : ℕ) (x : X) : ‖rawS k x‖ ≤ 1 := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have hspec : spectrum ℝ (Q x) ⊆ Set.Icc 0 1 :=
      spectrum_subset_Icc_zero_one (hQ_nn x) (hQ_norm x)
    have hadj : (rawS k x).adjoint = (r x)⁻¹ • (T x ∘L cfc (gk k) (Q x)) := by
      simp only [rawS]
      rw [ContinuousLinearMap.adjoint_comp, adjoint_real_smul,
        ContinuousLinearMap.adjoint_adjoint, adjoint_cfc_real, ContinuousLinearMap.smul_comp]
    rw [hadj, smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos x).le),
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.norm_modulus_apply, hmod_eq x,
      smul_apply, norm_smul, Real.norm_of_nonneg (hr_pos x).le, ← mul_assoc,
      inv_mul_cancel₀ (hr_pos x).ne', one_mul]
    have hmul : cfc Real.sqrt (Q x) (cfc (gk k) (Q x) v) =
        cfc (fun t ↦ Real.sqrt t * gk k t) (Q x) v := by
      change (cfc Real.sqrt (Q x) * cfc (gk k) (Q x)) v = _
      rw [← cfc_mul (R := ℝ) Real.sqrt (gk k) (Q x) Real.continuous_sqrt.continuousOn
        ((hgk_cont k).mono hspec)]
    rw [hmul]
    have hcfcle : ‖cfc (fun t ↦ Real.sqrt t * gk k t) (Q x)‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun t _ ↦ ?_
      have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hden : 0 < Real.sqrt t + eps k := by linarith [heps_pos k]
      simp only [gk, Real.norm_eq_abs, ← div_eq_mul_inv]
      rw [abs_of_nonneg (div_nonneg hst hden.le), div_le_one hden]
      linarith [heps_pos k]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      ((mul_le_mul_of_nonneg_right hcfcle (norm_nonneg v)).trans_eq (one_mul _))
  have hS_clean (k : ℕ) := exists_measurable_contractive_ae_eq he (hrawS_meas k) (hrawS_norm k)
  choose S hS_norm hS_meas hS_ae using hS_clean
  have htr_pt (x : X) :
      Tendsto (fun k ↦
          TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (rawS k x) (F x)))
        atTop (𝓝 ((‖F x‖ : ℝ) : ℂ)) := by
    have hspec : spectrum ℝ (Q x) ⊆ Set.Icc 0 1 :=
      spectrum_subset_Icc_zero_one (hQ_nn x) (hQ_norm x)
    set P : H x →L[ℂ] H x := (T x).modulus
    set B : H x →L[ℂ] H x := cfc Real.sqrt P
    have hP_mem := traceClass_modulus_mem (F x)
    have hB_adj : B.adjoint = B := adjoint_cfc_real Real.sqrt P
    have hB_sq : B ∘L B = P := cfc_sqrt_comp_cfc_sqrt (T x).modulus_nonneg
    have hB_eq : B = Real.sqrt (r x) • cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) (Q x) :=
      (sqrt_modulus_eq_smul_cfc_fourthRoot (T x) (hr_pos x)).symm
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (H x)
    let Dk (k : ℕ) : H x →L[ℂ] H x := cfc (fun t ↦ eps k / (Real.sqrt t + eps k)) (Q x)
    have hDk_cont (k : ℕ) : ContinuousOn (fun t ↦ eps k / (Real.sqrt t + eps k)) (Set.Icc 0 1) := by
      refine continuousOn_const.div (Real.continuous_sqrt.continuousOn.add continuousOn_const)
        fun t _ ↦ ?_
      change Real.sqrt t + eps k ≠ 0
      linarith [Real.sqrt_nonneg t, heps_pos k]
    have hDk_norm (k : ℕ) : ‖Dk k‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun t _ ↦ ?_
      have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hden : 0 < Real.sqrt t + eps k := by linarith [heps_pos k]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (heps_pos k).le hden.le), div_le_one hden]
      linarith
    have hDk_comm (k : ℕ) : Dk k ∘L B = B ∘L Dk k := by
      rw [hB_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
      congr 1
      change cfc (fun t ↦ eps k / (Real.sqrt t + eps k)) (Q x) *
          cfc (fun t ↦ Real.sqrt (Real.sqrt t)) (Q x) =
        cfc (fun t ↦ Real.sqrt (Real.sqrt t)) (Q x) *
          cfc (fun t ↦ eps k / (Real.sqrt t + eps k)) (Q x)
      rw [← cfc_mul (R := ℝ) (fun t ↦ eps k / (Real.sqrt t + eps k))
            (fun t ↦ Real.sqrt (Real.sqrt t)) (Q x) ((hDk_cont k).mono hspec)
            (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn,
          ← cfc_mul (R := ℝ) (fun t ↦ Real.sqrt (Real.sqrt t))
            (fun t ↦ eps k / (Real.sqrt t + eps k)) (Q x)
            (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn ((hDk_cont k).mono hspec)]
      exact cfc_congr fun t _ ↦ mul_comm _ _
    have hQ_sa : IsSelfAdjoint (Q x) :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hQ_nn x)).isSelfAdjoint
    have hdiff_op (k : ℕ) : P - rawS k x ∘L T x = Dk k ∘L P := by
      have hST : rawS k x ∘L T x = r x • cfc (fun t ↦ t * gk k t) (Q x) := by
        simp only [rawS]
        have hTQT : (T x).adjoint ∘L T x = (r x ^ 2) • Q x := by
          simp only [Q, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (hr_pos x).ne'), one_smul]
        calc (cfc (gk k) (Q x) ∘L ((r x)⁻¹ • (T x).adjoint)) ∘L T x
            = (r x)⁻¹ • (cfc (gk k) (Q x) ∘L ((T x).adjoint ∘L T x)) := by
              simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.smul_comp,
                ContinuousLinearMap.comp_smul]
          _ = (r x)⁻¹ • (cfc (gk k) (Q x) ∘L ((r x ^ 2) • Q x)) := by rw [hTQT]
          _ = r x • (cfc (gk k) (Q x) ∘L Q x) := by
              rw [ContinuousLinearMap.comp_smul, smul_smul, sq, ← mul_assoc,
                inv_mul_cancel₀ (hr_pos x).ne', one_mul]
          _ = r x • cfc (fun t ↦ t * gk k t) (Q x) := by
              congr 1
              have hQid : Q x = cfc (id : ℝ → ℝ) (Q x) := (cfc_id ℝ (Q x)).symm
              change cfc (gk k) (Q x) * Q x = _
              conv_lhs => rhs; rw [hQid]
              rw [← cfc_mul (R := ℝ) (gk k) id (Q x) ((hgk_cont k).mono hspec) continuousOn_id]
              exact cfc_congr fun t _ ↦ mul_comm _ _
      rw [hST, show P = r x • cfc Real.sqrt (Q x) from hmod_eq x, ← smul_sub,
        ContinuousLinearMap.comp_smul]
      congr 1
      change cfc Real.sqrt (Q x) - cfc (fun t ↦ t * gk k t) (Q x) =
        cfc (fun t ↦ eps k / (Real.sqrt t + eps k)) (Q x) * cfc Real.sqrt (Q x)
      rw [← cfc_sub (R := ℝ) Real.sqrt (fun t ↦ t * gk k t) (Q x)
            Real.continuous_sqrt.continuousOn (continuousOn_id.mul ((hgk_cont k).mono hspec)),
          ← cfc_mul (R := ℝ) (fun t ↦ eps k / (Real.sqrt t + eps k)) Real.sqrt (Q x)
            ((hDk_cont k).mono hspec) Real.continuous_sqrt.continuousOn]
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (hspec ht).1
      have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hden : Real.sqrt t + eps k ≠ 0 := by linarith [heps_pos k]
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
      simp only [gk]; field_simp [hden]; nlinarith
    have htr_diff (k : ℕ) :
        ((‖F x‖ : ℝ) : ℂ) -
          TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (rawS k x) (F x)) =
          ∑' i : ι, ⟪B (b i), Dk k (B (b i))⟫_ℂ := by
      rw [← OperatorIdeal.traceClassTraceCLM_mulLeft_eq_mulRight, TauCeti.traceClassTraceCLM_apply,
        OperatorIdeal.toContinuousLinearMap_mulLeftCLM, ← operatorTrace_modulus (F x)]
      have hsub_mem : (P - rawS k x ∘L T x) ∈
          ((TauCeti.OperatorIdealFamily.traceClass.{0, v, v} ℂ).operatorGauge (H x)
            (H x)).finiteSubmodule := by
        rw [hdiff_op k]
        exact TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule (Dk k) hP_mem
      have hST_mem : (rawS k x ∘L T x) ∈
          ((TauCeti.OperatorIdealFamily.traceClass.{0, v, v} ℂ).operatorGauge (H x)
            (H x)).finiteSubmodule :=
        TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule (rawS k x)
          (F x).mem_finiteSubmodule
      have htr_sub : P.operatorTrace - (rawS k x ∘L T x).operatorTrace =
          (P - rawS k x ∘L T x).operatorTrace := by
        have hadd := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hsub_mem hST_mem
        rw [sub_add_cancel] at hadd
        rw [hadd, add_sub_cancel_right]
      rw [htr_sub, ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        hsub_mem b]
      refine tsum_congr fun i ↦ ?_
      have hcomm := congrArg (fun M ↦ M (B (b i))) (hDk_comm k)
      rw [hdiff_op k, ← hB_sq]
      simp only [ContinuousLinearMap.comp_apply] at hcomm ⊢
      rw [hcomm, ← ContinuousLinearMap.adjoint_inner_left, hB_adj]
    have hsum_bound : Summable fun i : ι ↦ ‖B (b i)‖ ^ 2 := by
      have h1 := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hP_mem b
      refine h1.congr fun i ↦ ?_
      have hinner : ⟪b i, P (b i)⟫_ℂ = ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hB_sq, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          hB_adj, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have htsum_zero :
        Tendsto (fun k ↦ ∑' i : ι, ⟪B (b i), Dk k (B (b i))⟫_ℂ) atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = ∑' _ : ι, (0 : ℂ) := tsum_zero.symm
      rw [h0]
      refine tendsto_tsum_of_dominated_convergence hsum_bound (fun i ↦ ?_)
        (Eventually.of_forall fun k i ↦ ?_)
      · have hDB_norm (k : ℕ) : ‖Dk k (B (b i))‖ ≤ Real.sqrt (r x) * (Real.sqrt (eps k) / 2) := by
          rw [hB_eq, smul_apply, map_smul_of_tower, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hmul : Dk k (cfc (fun t ↦ Real.sqrt (Real.sqrt t)) (Q x) (b i)) =
              cfc (fun t ↦ eps k * Real.sqrt (Real.sqrt t) / (Real.sqrt t + eps k))
                (Q x) (b i) := by
            change (cfc (fun t ↦ eps k / (Real.sqrt t + eps k)) (Q x) *
              cfc (fun t ↦ Real.sqrt (Real.sqrt t)) (Q x)) (b i) = _
            rw [← cfc_mul (R := ℝ) (fun t ↦ eps k / (Real.sqrt t + eps k))
              (fun t ↦ Real.sqrt (Real.sqrt t)) (Q x) ((hDk_cont k).mono hspec)
              (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn]
            congr 1; exact cfc_congr fun t _ ↦ by ring
          rw [hmul]
          have hcfcle :
              ‖cfc (fun t ↦ eps k * Real.sqrt (Real.sqrt t) / (Real.sqrt t + eps k)) (Q x)‖ ≤
                Real.sqrt (eps k) / 2 := by
            refine norm_cfc_le (by positivity) fun t ht ↦ ?_
            rw [Real.norm_eq_abs]; exact abs_eps_fourth_root_div_le (hspec ht).1 (heps_pos k)
          have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
          calc Real.sqrt (r x) *
                ‖cfc (fun t ↦ eps k * Real.sqrt (Real.sqrt t) / (Real.sqrt t + eps k)) (Q x)
                  (b i)‖
              ≤ Real.sqrt (r x) * (‖cfc (fun t ↦ eps k * Real.sqrt (Real.sqrt t) /
                  (Real.sqrt t + eps k)) (Q x)‖ * ‖b i‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt (r x) * (Real.sqrt (eps k) / 2 * 1) := by
                rw [hbi]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcfcle zero_le_one) (Real.sqrt_nonneg _)
            _ = Real.sqrt (r x) * (Real.sqrt (eps k) / 2) := by ring
        have hDB_zero : Tendsto (fun k ↦ ‖Dk k (B (b i))‖) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ norm_nonneg _) hDB_norm ?_
          have h1 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Tendsto (fun k ↦ Real.sqrt (eps k)) atTop (𝓝 (Real.sqrt 0)) :=
            Real.continuous_sqrt.continuousAt.tendsto.comp h1
          rw [Real.sqrt_zero] at h2
          simpa using tendsto_const_nhds.mul (h2.div_const 2)
        refine squeeze_zero_norm (a := fun k ↦ ‖B (b i)‖ * ‖Dk k (B (b i))‖)
          (fun k ↦ norm_inner_le_norm _ _) ?_
        simpa using tendsto_const_nhds.mul hDB_zero
      · calc ‖⟪B (b i), Dk k (B (b i))⟫_ℂ‖
            ≤ ‖B (b i)‖ * ‖Dk k (B (b i))‖ := norm_inner_le_norm _ _
          _ ≤ ‖B (b i)‖ * (‖Dk k‖ * ‖B (b i)‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖B (b i)‖ * (1 * ‖B (b i)‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hDk_norm k) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖B (b i)‖ ^ 2 := by ring
    have hsub_zero : Tendsto (fun k ↦ ((‖F x‖ : ℝ) : ℂ) -
        TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (rawS k x) (F x)))
        atTop (𝓝 0) := by
      convert htsum_zero using 1
      funext k
      exact htr_diff k
    have h1 := tendsto_const_nhds (x := ((‖F x‖ : ℝ) : ℂ)) |>.sub hsub_zero
    simpa [sub_sub_cancel] using h1
  refine ⟨S, hS_norm, hS_meas, ?_⟩
  have hof : ((∫ x : X, ‖F x‖ ∂μPl : ℝ) : ℂ) = ∫ x : X, ((‖F x‖ : ℝ) : ℂ) ∂μPl :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hof]
  have htr_meas (k : ℕ) : AEStronglyMeasurable (fun x : X ↦
      TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (S k x) (F x))) μPl := by
    have heq : (fun x : X ↦
        TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (S k x) (F x))) =
        fun x : X ↦ (T x ∘L S k x).operatorTrace :=
      funext fun x ↦ by
        rw [TauCeti.traceClassTraceCLM_apply, OperatorIdeal.toContinuousLinearMap_mulRightCLM]
    rw [heq]
    exact aestronglyMeasurable_operatorTrace he
      (fun x ↦ by
        simpa only [OperatorIdeal.toContinuousLinearMap_mulRightCLM] using
          (OperatorIdeal.mulRightCLM (S k x) (F x)).mem_finiteSubmodule)
      (hF_meas.comp he ((weaklyAEMeasurable_iff_gsVec he).mpr fun i j ↦
        (hS_meas k i j).aestronglyMeasurable))
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖) htr_meas hF_int
    (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · calc ‖TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (S k x) (F x))‖
        ≤ ‖TauCeti.traceClassTraceCLM ℂ (H x)‖ * ‖OperatorIdeal.mulRightCLM (S k x) (F x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖S k x‖ * ‖F x‖) := by
          refine mul_le_mul TauCeti.norm_traceClassTraceCLM_le ?_ (norm_nonneg _) zero_le_one
          exact ((OperatorIdeal.mulRightCLM (S k x)).le_opNorm (F x)).trans
            (mul_le_mul_of_nonneg_right (OperatorIdeal.norm_mulRightCLM_le _) (norm_nonneg _))
      _ ≤ 1 * (1 * ‖F x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hS_norm k x) (norm_nonneg _)) zero_le_one
      _ = ‖F x‖ := by ring
  · have hall : ∀ᵐ x ∂μPl, ∀ k : ℕ, S k x = rawS k x := ae_all_iff.mpr hS_ae
    filter_upwards [hall] with x hx
    simpa [hx] using htr_pt x

end PolarFactorization

/-! ### Section 2: Completeness of `L¹` measurable trace-class fields -/

section TraceClassCompleteness

variable {X : Type w} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- **Completeness of `L¹` measurable trace-class fields**: if `G : ℕ → ∀ x, TraceClassEnd (H x)`
are weakly a.e.-measurable and `∑' n, ∫ ‖G n x‖ ∂μPl < ∞`, then `F x = ∑' n, G n x` (summable
`μPl`-a.e.) is weakly a.e.-measurable, `‖F ·‖` is `μPl`-integrable, and the partial sums converge to
`F` in `L¹` trace norm. -/
theorem exists_tsum_traceClassField {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e)
    {G : ℕ → ∀ x : X, OperatorIdeal.TraceClassEnd (H x)}
    (hG_meas : ∀ n, WeaklyAEMeasurable e μPl (fun x ↦ (G n x).toContinuousLinearMap))
    (hG_int : ∀ n, Integrable (fun x : X ↦ ‖G n x‖) μPl)
    (hG_sum : Summable fun n : ℕ ↦ ∫ x : X, ‖G n x‖ ∂μPl) :
    ∃ F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x),
      WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap) ∧
      Integrable (fun x : X ↦ ‖F x‖) μPl ∧
      (∀ᵐ x ∂μPl, HasSum (fun n ↦ G n x) (F x)) ∧
      Tendsto (fun N : ℕ ↦ ∫ x : X, ‖F x - ∑ k ∈ Finset.range N, G k x‖ ∂μPl) atTop (𝓝 0) := by
  have hmeas_enorm (n : ℕ) : AEMeasurable (fun x : X ↦ ‖G n x‖ₑ) μPl := by
    simpa only [eNorm_norm] using (hG_int n).aestronglyMeasurable.eNorm
  have hlint_lt : ∫⁻ x : X, ∑' n : ℕ, ‖G n x‖ₑ ∂μPl < ∞ := by
    rw [lintegral_tsum hmeas_enorm]
    have hterm (n : ℕ) : ∫⁻ x : X, ‖G n x‖ₑ ∂μPl = ENNReal.ofReal (∫ x : X, ‖G n x‖ ∂μPl) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hG_int n)
        (Eventually.of_forall fun x ↦ norm_nonneg (G n x))]
      exact lintegral_congr fun x ↦ (ofReal_norm (G n x)).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_sum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μPl, (∑' n : ℕ, ‖G n x‖ₑ) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_enorm) hlint_lt.ne
  have hae_summable_norm : ∀ᵐ x ∂μPl, Summable fun n : ℕ ↦ ‖G n x‖ := by
    filter_upwards [hae_fin] with x hx
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)
  have hae_summable : ∀ᵐ x ∂μPl, Summable fun n : ℕ ↦ G n x :=
    hae_summable_norm.mono fun x hx ↦ hx.of_norm
  let F (x : X) : OperatorIdeal.TraceClassEnd (H x) := ∑' n : ℕ, G n x
  have hF_hasSum : ∀ᵐ x ∂μPl, HasSum (fun n ↦ G n x) (F x) :=
    hae_summable.mono fun x hx ↦ hx.hasSum
  have hSN_meas (N : ℕ) :
      WeaklyAEMeasurable e μPl (fun x ↦ (∑ k ∈ Finset.range N, G k x).toContinuousLinearMap) := by
    rw [weaklyAEMeasurable_iff]
    intro i j
    have heq : (fun x : X ↦ ⟪e i x, (∑ k ∈ Finset.range N, G k x).toContinuousLinearMap
          (e j x)⟫_ℂ) =
        fun x ↦ ∑ k ∈ Finset.range N, ⟪e i x, (G k x).toContinuousLinearMap (e j x)⟫_ℂ := by
      funext x
      have hsum : (∑ k ∈ Finset.range N, G k x).toContinuousLinearMap =
          ∑ k ∈ Finset.range N, (G k x).toContinuousLinearMap := by
        simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
          map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
            (fun k ↦ G k x) (Finset.range N)
      rw [hsum, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (weaklyAEMeasurable_iff.mp (hG_meas k)) i j
  have hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap) := by
    refine WeaklyAEMeasurable.of_tendsto_opNorm hSN_meas ?_
    filter_upwards [hF_hasSum] with x hx
    have hlim :=
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.continuousAt.tendsto.comp
        hx.tendsto_sum_nat
    simpa only [Function.comp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      hlim
  let Bnd (x : X) : ℝ := ∑' n : ℕ, ‖G n x‖
  have hBnd_int : Integrable Bnd μPl := by
    have hBnd_meas : AEStronglyMeasurable Bnd μPl :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hG_int k).aestronglyMeasurable)
        (hae_summable_norm.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat)
    refine ⟨hBnd_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x : X ↦ ‖Bnd x‖ₑ) =ᵐ[μPl] fun x : X ↦ ∑' n : ℕ, ‖G n x‖ₑ := by
      filter_upwards [hae_summable_norm] with x hx
      rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hx]
      exact tsum_congr fun n ↦ ofReal_norm (G n x)
    rw [lintegral_congr_ae heq]
    exact hlint_lt
  refine ⟨F, hF_meas, ?_, hF_hasSum, ?_⟩
  · refine hBnd_int.mono' (aestronglyMeasurable_norm_traceClass he hF_meas) ?_
    filter_upwards [hae_summable_norm] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_tsum_le_tsum_norm hx
  · have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μPl := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * Bnd x) (fun N ↦ ?_)
      (hBnd_int.const_mul 2) (fun N ↦ ?_) ?_
    · refine aestronglyMeasurable_norm_traceClass he
        (F := fun x ↦ F x - ∑ k ∈ Finset.range N, G k x) ?_
      rw [weaklyAEMeasurable_iff]
      intro i j
      have heq : (fun x : X ↦ ⟪e i x, (F x - ∑ k ∈ Finset.range N, G k x).toContinuousLinearMap
            (e j x)⟫_ℂ) =
          fun x ↦ ⟪e i x, (F x).toContinuousLinearMap (e j x)⟫_ℂ -
            ⟪e i x, (∑ k ∈ Finset.range N, G k x).toContinuousLinearMap (e j x)⟫_ℂ := by
        funext x
        change ⟪e i x, ((F x).toContinuousLinearMap -
          (∑ k ∈ Finset.range N, G k x).toContinuousLinearMap) (e j x)⟫_ℂ = _
        rw [sub_apply, inner_sub_right]
      rw [heq]
      exact ((weaklyAEMeasurable_iff.mp hF_meas) i j).sub
        ((weaklyAEMeasurable_iff.mp (hSN_meas N)) i j)
    · filter_upwards [hae_summable_norm] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 : ‖F x‖ ≤ Bnd x := norm_tsum_le_tsum_norm hx
      have h2 : ‖∑ k ∈ Finset.range N, G k x‖ ≤ Bnd x :=
        (norm_sum_le _ _).trans (hx.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)
      calc ‖F x - ∑ k ∈ Finset.range N, G k x‖
          ≤ ‖F x‖ + ‖∑ k ∈ Finset.range N, G k x‖ := norm_sub_le _ _
        _ ≤ Bnd x + Bnd x := add_le_add h1 h2
        _ = 2 * Bnd x := by ring
    · filter_upwards [hF_hasSum] with x hx
      have hsub := tendsto_const_nhds (x := F x) |>.sub hx.tendsto_sum_nat
      rw [sub_self] at hsub
      simpa using hsub.norm

end TraceClassCompleteness

end Plancherel

end TopologicalGroup

end PaperLib
