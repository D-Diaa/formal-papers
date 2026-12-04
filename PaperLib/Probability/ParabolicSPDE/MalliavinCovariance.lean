module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Group.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Malliavin Covariance Operators for Linear Evolution Equations in Hilbert Spaces

Given a strongly continuous semigroup $S(t) = e^{tA}$ on a real Hilbert space $H$ and a
Hilbert–Schmidt noise dispersion operator $\Phi : U \to H$ from a real Hilbert space $U$, the
Malliavin covariance operator at horizon $t \in \mathbb{R}$ is the Bochner integral
\[
  \gamma_t = \int_0^t S(s) \Phi \Phi^* S(s)^* \, ds \in \mathcal{L}(H).
\]
This module establishes the lag-reflection formula
$\gamma_t = \int_0^t S(t-r)\Phi\Phi^*S(t-r)^*\,dr$,
positivity, self-adjointness, kernel and injectivity criteria, trace-class membership and the exact
trace identity $\mathrm{tr}_H(\gamma_t) = \int_0^t \|S(s)\Phi\|_{\mathrm{HS}}^2 \, ds$, the group
factorization $\gamma_t = U(t) C_t U(t)^*$ when $A$ generates a strongly continuous group, and the
semigroup covariance cocycle $\gamma_{t+s} = \gamma_t + S(t)\gamma_s S(t)^*$.

## Main declarations

* `ProbabilityTheory.malliavinCovarianceOp`: Bochner-integral covariance operator
  $\int_0^t S(s) \Phi \Phi^* S(s)^* \, ds$.
* `ProbabilityTheory.malliavinCovarianceOp_eq_integral_sub`: lag-reflected form
  $\int_0^t S(t - r) \Phi \Phi^* S(t - r)^* \, dr$.
* `ProbabilityTheory.inner_malliavinCovarianceOp_apply`: quadratic form identity
  $\langle x, \gamma_t x \rangle_H = \int_0^t \|\Phi^* S(s)^* x\|_U^2 \, ds$.
* `ProbabilityTheory.malliavinCovarianceOp_isSelfAdjoint`: self-adjointness $\gamma_t^* = \gamma_t$.
* `ProbabilityTheory.malliavinCovarianceOp_mem_traceClass`: trace-class membership of $\gamma_t$.
* `ProbabilityTheory.operatorTrace_malliavinCovarianceOp`: exact trace formula
  $\mathrm{tr}_H(\gamma_t) = \int_0^t \|S(s)\Phi\|_{\mathrm{HS}}^2 \, ds$.
* `ProbabilityTheory.groupPulledCovariance` and
  `ProbabilityTheory.malliavinCovarianceOp_eq_group_conj`: group factorization
  $\gamma_t = U(t) C_t U(t)^*$.
* `ProbabilityTheory.malliavinCovarianceOp_add`: semigroup covariance cocycle
  $\gamma_{t+s} = \gamma_t + S(t)\gamma_s S(t)^*$.
-/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology lp

namespace ProbabilityTheory

section MalliavinCovariance

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def covIntegrand (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H) (s : ℝ) :
    H →L[ℝ] H :=
  (S s ∘L Φ) ∘L (S s ∘L Φ).adjoint

private lemma covIntegrand_apply (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H) (s : ℝ) (x : H) :
    covIntegrand S Φ s x = S s (Φ (Φ.adjoint ((S s).adjoint x))) := by
  simp [covIntegrand, ContinuousLinearMap.adjoint_comp]

private lemma inner_covIntegrand_apply (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H) (s : ℝ) (x : H) :
    ⟪x, covIntegrand S Φ s x⟫_ℝ = ‖Φ.adjoint ((S s).adjoint x)‖ ^ 2 := by
  rw [covIntegrand_apply, ← ContinuousLinearMap.adjoint_inner_left (S s),
    ← ContinuousLinearMap.adjoint_inner_left Φ, real_inner_self_eq_norm_sq]

private lemma covIntegrand_isSelfAdjoint (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H) (s : ℝ) :
    IsSelfAdjoint (covIntegrand S Φ s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [covIntegrand, ContinuousLinearMap.adjoint_comp]

private noncomputable def covTraceCurve
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) (s : ℝ) :
    TauCeti.NuclearOperator ℝ H H :=
  (TauCeti.NuclearOperator.traceClassEquiv ℝ H H).symm
    ⟨covIntegrand S.realOperator Φ s,
      (hΦ.comp_left (S.realOperator s)).comp_mem_traceClass
        (hΦ.comp_left (S.realOperator s)).adjoint⟩

private lemma toContinuousLinearMap_covTraceCurve
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) (s : ℝ) :
    (covTraceCurve S hΦ s).toContinuousLinearMap = covIntegrand S.realOperator Φ s := by
  simp [covTraceCurve, TauCeti.NuclearOperator.toContinuousLinearMap_traceClassEquiv_symm]

private lemma continuous_covTraceCurve
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (covTraceCurve S hΦ) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ U
  have hΦ_mem : (fun i : ι ↦ Φ (b i)) ∈ lp (fun _ : ι ↦ H) 2 :=
    (Φ.hilbertSchmidtEnergy_ne_top_iff_memℓp b).1 (hΦ.hilbertSchmidtEnergy_ne_top b)
  let colOf : ℝ → lp (fun _ : ι ↦ H) 2 := fun s ↦
    ⟨fun i ↦ S.realOperator s (Φ (b i)), by
      change Memℓp (fun i ↦ S.realOperator s (Φ (b i))) 2
      rw [memℓp_gen_iff (by norm_num)]
      have hdom : ∀ i : ι, ‖S.realOperator s (Φ (b i))‖ ^ (2 : ℝ) ≤
          ‖S.realOperator s‖ ^ 2 * ‖Φ (b i)‖ ^ (2 : ℝ) := fun i ↦ by
        rw [Real.rpow_two, Real.rpow_two]
        calc
          ‖S.realOperator s (Φ (b i))‖ ^ 2 ≤ (‖S.realOperator s‖ * ‖Φ (b i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
          _ = ‖S.realOperator s‖ ^ 2 * ‖Φ (b i)‖ ^ 2 := by ring
      have hΦ_sum : Summable (fun i : ι ↦ ‖Φ (b i)‖ ^ (2 : ℝ)) := by
        simpa using (memℓp_gen_iff (by norm_num)).1 hΦ_mem
      exact (hΦ_sum.mul_left (‖S.realOperator s‖ ^ 2)).of_nonneg_of_le
        (fun _ ↦ by positivity) hdom⟩
  have hcol_eq : ∀ s : ℝ, b.columnOperator (colOf s) = S.realOperator s ∘L Φ := by
    intro s
    ext x
    rw [b.columnOperator_apply]
    simp only [colOf, ContinuousLinearMap.comp_apply]
    have hrepr := ((b.hasSum_repr x).mapL (S.realOperator s ∘L Φ)).tsum_eq
    rw [← ContinuousLinearMap.comp_apply (S.realOperator s) Φ x, ← hrepr]
    congr 1 with i
    simp [map_smul, b.repr_apply_apply]
  have hhs_eq : ∀ s s₀ : ℝ,
      (S.realOperator s ∘L Φ - S.realOperator s₀ ∘L Φ).hilbertSchmidtNorm =
        ‖colOf s - colOf s₀‖ := by
    intro s s₀
    rw [← hcol_eq s, ← hcol_eq s₀, ← map_sub, b.hilbertSchmidtNorm_columnOperator]
  have hcol_cont : Continuous colOf := by
    rw [Metric.continuous_iff]
    intro s₀ ε hε
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    let R : ℝ := max (|s₀| + 1) 0
    let C : ℝ := M * Real.exp (max ω 0 * R)
    have hC_bound : ∀ s : ℝ, dist s s₀ < 1 → ‖S.realOperator s‖ ≤ C := by
      intro s hs
      by_cases hs_nonneg : 0 ≤ s
      · have hsR : s ≤ R := by
          rw [Real.dist_eq] at hs
          have habs : |s| ≤ |s₀| + 1 := by
            calc
              |s| = |(s - s₀) + s₀| := by ring_nf
              _ ≤ |s - s₀| + |s₀| := abs_add_le _ _
              _ ≤ |s₀| + 1 := by linarith
          exact le_trans (le_abs_self s) (le_trans habs (le_max_left _ _))
        exact hb.norm_le_mul_exp_max_zero_mul_of_le hs_nonneg hsR
      · rw [S.realOperator_of_nonpos (le_of_not_ge hs_nonneg)]
        have hM_nonneg : 0 ≤ M := by linarith [hb.one_le]
        calc
          ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          _ ≤ M * 1 := by linarith [hb.one_le]
          _ ≤ M * Real.exp (max ω 0 * R) :=
              mul_le_mul_of_nonneg_left
                (Real.one_le_exp (mul_nonneg (le_max_right _ _) (le_max_right _ _))) hM_nonneg
    have hsum : Summable fun i : ι ↦ (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 := by
      have h0 : Summable (fun i : ι ↦ ‖Φ (b i)‖ ^ (2 : ℝ)) := by
        simpa using (memℓp_gen_iff (by norm_num)).1 hΦ_mem
      simpa [Real.rpow_two] using h0.mul_left ((2 * C) ^ 2)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨F, hF⟩ := (hsum.hasSum.eventually
      (Ioi_mem_nhds (sub_lt_self (∑' i, (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2) (half_pos hε2)))).exists
    have htail :
        ∑' i : ↑(↑F : Set ↑ι)ᶜ, (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 < ε ^ 2 / 2 := by
      have hsplit :
          (∑ i ∈ F, (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2) +
            ∑' i : ↑(↑F : Set ↑ι)ᶜ, (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 =
          ∑' i : ↑ι, (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 :=
        hsum.sum_add_tsum_compl
      linarith
    have hfin_cont : Continuous fun s : ℝ ↦
        ∑ i ∈ F, ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2 := by
      have hi : ∀ i ∈ F, Continuous fun s : ℝ ↦
          ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2 := fun i _ ↦
        ((S.continuous_realOperator_apply (Φ (b i))).sub continuous_const).norm.pow 2
      fun_prop
    obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.continuous_iff.mp hfin_cont s₀ (ε ^ 2 / 2) (half_pos hε2)
    refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun s hs ↦ ?_⟩
    have hs1 : dist s s₀ < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hsδ₀ : dist s s₀ < δ₀ := lt_of_lt_of_le hs (min_le_right _ _)
    have hns₀ : ‖S.realOperator s₀‖ ≤ C := hC_bound s₀ (by simp)
    have hdom_s : ∀ i : ι,
        ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2 ≤
          (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 := by
      intro i
      have hns : ‖S.realOperator s‖ ≤ C := hC_bound s hs1
      have hdiff : ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ≤
          2 * C * ‖Φ (b i)‖ := by
        calc
          ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖
              ≤ ‖S.realOperator s (Φ (b i))‖ + ‖S.realOperator s₀ (Φ (b i))‖ := norm_sub_le _ _
          _ ≤ ‖S.realOperator s‖ * ‖Φ (b i)‖ + ‖S.realOperator s₀‖ * ‖Φ (b i)‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ C * ‖Φ (b i)‖ + C * ‖Φ (b i)‖ := by gcongr
          _ = 2 * C * ‖Φ (b i)‖ := by ring
      calc
        ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2
            ≤ (2 * C * ‖Φ (b i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
        _ = (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 := by ring
    have hsum_s : Summable fun i : ι ↦
        ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2 :=
      hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom_s
    rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num)]
    have htsum_nonneg : 0 ≤ ∑' i : ι, ‖(colOf s - colOf s₀) i‖ ^ (2 : ℝ) :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have htsum_lt : ∑' i : ι, ‖(colOf s - colOf s₀) i‖ ^ (2 : ℝ) < ε ^ 2 := by
      have heq_sq : (∑' i : ι, ‖(colOf s - colOf s₀) i‖ ^ (2 : ℝ)) =
          ∑' i : ι, ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2 := by
        congr 1 with i
        simp [colOf]
        rfl
      rw [heq_sq, ← hsum_s.sum_add_tsum_compl (s := F)]
      have hfin_lt :
          (∑ i ∈ F,
            ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2) < ε ^ 2 / 2 := by
        have hlt := hδ₀_lt s hsδ₀
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, Real.dist_eq, sub_zero] at hlt
        exact lt_of_le_of_lt (le_abs_self _) hlt
      have htail_le :
          (∑' i : ↑(↑F : Set ↑ι)ᶜ,
            ‖S.realOperator s (Φ (b i)) - S.realOperator s₀ (Φ (b i))‖ ^ 2) ≤
          ∑' i : ↑(↑F : Set ↑ι)ᶜ, (2 * C) ^ 2 * ‖Φ (b i)‖ ^ 2 :=
        Summable.tsum_le_tsum (fun i ↦ hdom_s i)
          (hsum_s.subtype _) (hsum.subtype _)
      linarith
    calc
      (∑' i : ι, ‖(colOf s - colOf s₀) i‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
          < (ε ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_lt_rpow htsum_nonneg htsum_lt (by norm_num)
      _ = ε := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul (le_of_lt hε)]
          norm_num
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  let A₀ : U →L[ℝ] H := S.realOperator s₀ ∘L Φ
  have hA₀_hs : A₀.IsHilbertSchmidt := hΦ.comp_left (S.realOperator s₀)
  let B : ℝ := 2 * A₀.hilbertSchmidtNorm + 1
  have hB_pos : 0 < B := by linarith [A₀.hilbertSchmidtNorm_nonneg]
  let η : ℝ := min 1 (ε / (2 * B))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by linarith))
  obtain ⟨δ, hδ, hδ_col⟩ := Metric.continuous_iff.mp hcol_cont s₀ η hη_pos
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hcol_lt : ‖colOf s - colOf s₀‖ < η := by
    simpa [dist_eq_norm] using hδ_col s hs
  have hdiff_hs : (S.realOperator s ∘L Φ - A₀).IsHilbertSchmidt :=
    (hΦ.comp_left (S.realOperator s)).sub hA₀_hs
  have hdiff_norm_le : (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm ≤ η := by
    rw [hhs_eq s s₀]
    exact hcol_lt.le
  have hAs_norm_le : (S.realOperator s ∘L Φ).hilbertSchmidtNorm ≤ A₀.hilbertSchmidtNorm + 1 := by
    have htri : (S.realOperator s ∘L Φ).hilbertSchmidtNorm ≤
        (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm + A₀.hilbertSchmidtNorm := by
      simpa using ContinuousLinearMap.hilbertSchmidtNorm_add_le
        (S.realOperator s ∘L Φ - A₀) A₀ b (hdiff_hs.hilbertSchmidtEnergy_ne_top b)
    linarith [hdiff_norm_le, min_le_left (1 : ℝ) (ε / (2 * B))]
  have htoCLM_sub :
      ((TauCeti.NuclearOperator.traceClassEquiv ℝ H H) (covTraceCurve S hΦ s) -
          (TauCeti.NuclearOperator.traceClassEquiv ℝ H H)
            (covTraceCurve S hΦ s₀)).toContinuousLinearMap =
      covIntegrand S.realOperator Φ s - covIntegrand S.realOperator Φ s₀ := by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.NuclearOperator.toContinuousLinearMap_traceClassEquiv,
      TauCeti.NuclearOperator.toContinuousLinearMap_traceClassEquiv,
      toContinuousLinearMap_covTraceCurve, toContinuousLinearMap_covTraceCurve]
  rw [dist_eq_norm, ← LinearIsometryEquiv.norm_map (TauCeti.NuclearOperator.traceClassEquiv ℝ H H),
    map_sub, TauCeti.OperatorGauge.Carrier.norm_def, htoCLM_sub,
    ← TauCeti.nuclearGauge_eq_operatorGauge_traceClass, TauCeti.nuclearGauge_eq_nuclearENorm]
  have hdecomp : covIntegrand S.realOperator Φ s - covIntegrand S.realOperator Φ s₀ =
      (S.realOperator s ∘L Φ - A₀) ∘L (S.realOperator s ∘L Φ).adjoint +
        A₀ ∘L (S.realOperator s ∘L Φ - A₀).adjoint := by
    ext x
    simp [covIntegrand, A₀]
  have hterm1 : ((S.realOperator s ∘L Φ - A₀) ∘L (S.realOperator s ∘L Φ).adjoint).nuclearENorm ≤
      ENNReal.ofReal ((S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm *
        (S.realOperator s ∘L Φ).hilbertSchmidtNorm) := by
    rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint (S.realOperator s ∘L Φ)]
    exact hdiff_hs.nuclearENorm_comp_le_ofReal (hΦ.comp_left (S.realOperator s)).adjoint
  have hterm2 : (A₀ ∘L (S.realOperator s ∘L Φ - A₀).adjoint).nuclearENorm ≤
      ENNReal.ofReal (A₀.hilbertSchmidtNorm *
        (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm) := by
    rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint (S.realOperator s ∘L Φ - A₀)]
    exact hA₀_hs.nuclearENorm_comp_le_ofReal hdiff_hs.adjoint
  have hsum_enorm :
      (covIntegrand S.realOperator Φ s - covIntegrand S.realOperator Φ s₀).nuclearENorm ≤
      ENNReal.ofReal (η * B) := by
    rw [hdecomp]
    calc
      ((S.realOperator s ∘L Φ - A₀) ∘L (S.realOperator s ∘L Φ).adjoint +
          A₀ ∘L (S.realOperator s ∘L Φ - A₀).adjoint).nuclearENorm
          ≤ ((S.realOperator s ∘L Φ - A₀) ∘L (S.realOperator s ∘L Φ).adjoint).nuclearENorm +
              (A₀ ∘L (S.realOperator s ∘L Φ - A₀).adjoint).nuclearENorm :=
            ContinuousLinearMap.nuclearENorm_add_le _ _
      _ ≤ ENNReal.ofReal ((S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm *
              (S.realOperator s ∘L Φ).hilbertSchmidtNorm) +
            ENNReal.ofReal (A₀.hilbertSchmidtNorm *
              (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal ((S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm *
              (S.realOperator s ∘L Φ).hilbertSchmidtNorm +
            A₀.hilbertSchmidtNorm * (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm) :=
            (ENNReal.ofReal_add
              (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
              (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))).symm
      _ ≤ ENNReal.ofReal (η * B) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm *
                (S.realOperator s ∘L Φ).hilbertSchmidtNorm ≤
                η * (A₀.hilbertSchmidtNorm + 1) :=
              mul_le_mul hdiff_norm_le hAs_norm_le
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (le_of_lt hη_pos)
            have h2 : A₀.hilbertSchmidtNorm *
                (S.realOperator s ∘L Φ - A₀).hilbertSchmidtNorm ≤
                A₀.hilbertSchmidtNorm * η :=
              mul_le_mul_of_nonneg_left hdiff_norm_le A₀.hilbertSchmidtNorm_nonneg
            have hB_def : B = 2 * A₀.hilbertSchmidtNorm + 1 := rfl
            nlinarith
  have htoReal_le : (covIntegrand S.realOperator Φ s -
      covIntegrand S.realOperator Φ s₀).nuclearENorm.toReal ≤ η * B := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enorm
    rwa [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hη_pos) (le_of_lt hB_pos))] at h1
  have hηB_lt : η * B < ε := by
    have hle : η ≤ ε / (2 * B) := min_le_right 1 (ε / (2 * B))
    have hmul : η * B ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
    have hhalf : (ε / (2 * B)) * B = ε / 2 := by
      field_simp [ne_of_gt hB_pos]
    linarith
  exact lt_of_le_of_lt htoReal_le hηB_lt

private noncomputable def nuclearToCLM :
    TauCeti.NuclearOperator ℝ H H →L[ℝ] (H →L[ℝ] H) :=
  ({ map_add := fun _ _ ↦ rfl
     map_smul := fun _ _ ↦ rfl
     bound := ⟨1, zero_lt_one, fun T ↦ by
       rw [one_mul]
       exact T.norm_toContinuousLinearMap_le⟩ } :
      IsBoundedLinearMap ℝ
        (fun T : TauCeti.NuclearOperator ℝ H H ↦ T.toContinuousLinearMap)).toContinuousLinearMap

private lemma nuclearToCLM_apply (T : TauCeti.NuclearOperator ℝ H H) :
    nuclearToCLM T = T.toContinuousLinearMap := rfl

private noncomputable def sandwichCLM (A B : H →L[ℝ] H) :
    (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  (ContinuousLinearMap.compL ℝ H H H A).comp
    ((ContinuousLinearMap.compL ℝ H H H).flip B)

omit [CompleteSpace H] in
private lemma sandwichCLM_apply (A B T : H →L[ℝ] H) :
    sandwichCLM A B T = A ∘L T ∘L B := rfl

private lemma continuous_covIntegrand
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (covIntegrand S.realOperator Φ) := by
  have heq : covIntegrand S.realOperator Φ = fun s ↦ nuclearToCLM (covTraceCurve S hΦ s) :=
    funext fun s ↦ (toContinuousLinearMap_covTraceCurve S hΦ s).symm
  rw [heq]
  exact nuclearToCLM.continuous.comp (continuous_covTraceCurve S hΦ)

/-- The **Malliavin covariance operator** $\gamma_t = \int_0^t S(s) \Phi \Phi^* S(s)^* \, ds$
associated with a strongly continuous semigroup $S$ on $H$ and a dispersion operator
$\Phi \in \mathcal{L}(U, H)$ at horizon $t \in \mathbb{R}$. -/
noncomputable def malliavinCovarianceOp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (Φ : U →L[ℝ] H) (t : ℝ) :
    H →L[ℝ] H :=
  ∫ s in (0 : ℝ)..t, (S.realOperator s ∘L Φ) ∘L (S.realOperator s ∘L Φ).adjoint

/-- Definitional unfolding of `ProbabilityTheory.malliavinCovarianceOp`. -/
theorem malliavinCovarianceOp_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (Φ : U →L[ℝ] H) (t : ℝ) :
    malliavinCovarianceOp S Φ t =
      ∫ s in (0 : ℝ)..t, (S.realOperator s ∘L Φ) ∘L (S.realOperator s ∘L Φ).adjoint := by
  delta malliavinCovarianceOp
  rfl

/-- At horizon $t = 0$, the Malliavin covariance operator vanishes. -/
@[simp]
theorem malliavinCovarianceOp_zero_horizon
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (Φ : U →L[ℝ] H) :
    malliavinCovarianceOp S Φ 0 = 0 := by
  simp [malliavinCovarianceOp_def]

/-- When the noise dispersion $\Phi = 0$, the Malliavin covariance operator vanishes. -/
@[simp]
theorem malliavinCovarianceOp_zero_disp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (t : ℝ) :
    malliavinCovarianceOp S (0 : U →L[ℝ] H) t = 0 := by
  simp [malliavinCovarianceOp_def]

/-- Lag-reflected integral representation: $\gamma_t = \int_0^t S(t-r)\Phi\Phi^*S(t-r)^*\,dr$. -/
theorem malliavinCovarianceOp_eq_integral_sub
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (Φ : U →L[ℝ] H) (t : ℝ) :
    malliavinCovarianceOp S Φ t =
      ∫ r in (0 : ℝ)..t,
        (S.realOperator (t - r) ∘L Φ) ∘L (S.realOperator (t - r) ∘L Φ).adjoint := by
  change malliavinCovarianceOp S Φ t = ∫ r in (0 : ℝ)..t, covIntegrand S.realOperator Φ (t - r)
  rw [intervalIntegral.integral_comp_sub_left (covIntegrand S.realOperator Φ) t, sub_self, sub_zero]
  exact malliavinCovarianceOp_def S Φ t

/-- Quadratic-form identity:
$\langle x, \gamma_t x \rangle_H = \int_0^t \|\Phi^* S(s)^* x\|_U^2 \, ds$. -/
theorem inner_malliavinCovarianceOp_apply
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) (t : ℝ) (x : H) :
    ⟪x, malliavinCovarianceOp S Φ t x⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2 := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)
  have hint : IntervalIntegrable (covIntegrand S.realOperator Φ) volume 0 t :=
    (continuous_covIntegrand S hΦ).intervalIntegrable 0 t
  have hcomm : L (malliavinCovarianceOp S Φ t) =
      ∫ s in (0 : ℝ)..t, L (covIntegrand S.realOperator Φ s) := by
    rw [malliavinCovarianceOp_def]
    exact (L.intervalIntegral_comp_comm hint).symm
  change L (malliavinCovarianceOp S Φ t) = _
  rw [hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, inner_covIntegrand_apply]

/-- Positive semi-definiteness of $\gamma_t$ for $t \ge 0$:
$\langle x, \gamma_t x \rangle_H \ge 0$. -/
theorem inner_malliavinCovarianceOp_nonneg
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    0 ≤ ⟪x, malliavinCovarianceOp S Φ t x⟫_ℝ := by
  rw [inner_malliavinCovarianceOp_apply S hΦ t x]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

/-- Self-adjointness of the Malliavin covariance operator: $\gamma_t^* = \gamma_t$. -/
theorem malliavinCovarianceOp_isSelfAdjoint
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) (t : ℝ) :
    IsSelfAdjoint (malliavinCovarianceOp S Φ t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext x
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  let L₁ : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H y)
  let L₂ : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x)
  have hint : IntervalIntegrable (covIntegrand S.realOperator Φ) volume 0 t :=
    (continuous_covIntegrand S hΦ).intervalIntegrable 0 t
  have h1 : L₁ (malliavinCovarianceOp S Φ t) =
      ∫ s in (0 : ℝ)..t, L₁ (covIntegrand S.realOperator Φ s) := by
    rw [malliavinCovarianceOp_def]
    exact (L₁.intervalIntegral_comp_comm hint).symm
  have h2 : L₂ (malliavinCovarianceOp S Φ t) =
      ∫ s in (0 : ℝ)..t, L₂ (covIntegrand S.realOperator Φ s) := by
    rw [malliavinCovarianceOp_def]
    exact (L₂.intervalIntegral_comp_comm hint).symm
  change L₁ (malliavinCovarianceOp S Φ t) = L₂ (malliavinCovarianceOp S Φ t)
  rw [h1, h2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply]
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (covIntegrand_isSelfAdjoint S.realOperator Φ s)
  calc
    ⟪x, covIntegrand S.realOperator Φ s y⟫_ℝ
        = ⟪(covIntegrand S.realOperator Φ s).adjoint x, y⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪covIntegrand S.realOperator Φ s x, y⟫_ℝ := by rw [hsymm]
    _ = ⟪y, covIntegrand S.realOperator Φ s x⟫_ℝ := real_inner_comm _ _

/-- Kernel characterization for $t > 0$: $x \in \ker(\gamma_t)$ if and only if
$\Phi^* S(s)^* x = 0$ for every $s \in [0, t]$. -/
theorem mem_ker_malliavinCovarianceOp_iff
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) {t : ℝ} (ht : 0 < t) (x : H) :
    x ∈ (malliavinCovarianceOp S Φ t).ker ↔
      ∀ s ∈ Set.Icc 0 t, Φ.adjoint ((S.realOperator s).adjoint x) = 0 := by
  have hint : IntervalIntegrable (covIntegrand S.realOperator Φ) volume 0 t :=
    (continuous_covIntegrand S hΦ).intervalIntegrable 0 t
  constructor
  · intro hx
    have hinner0 : ⟪x, malliavinCovarianceOp S Φ t x⟫_ℝ = 0 := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
      rw [hx, inner_zero_right]
    rw [inner_malliavinCovarianceOp_apply S hΦ t x] at hinner0
    have hcont_f : Continuous fun s : ℝ ↦ ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2 := by
      have hc : Continuous fun s : ℝ ↦ ⟪x, covIntegrand S.realOperator Φ s x⟫_ℝ :=
        continuous_const.inner ((continuous_covIntegrand S hΦ).clm_apply continuous_const)
      simpa [inner_covIntegrand_apply] using hc
    have hae : (fun s : ℝ ↦ ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2) =ᵐ[
        volume.restrict (Set.Ioc 0 t)] 0 := by
      have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hcont_f.intervalIntegrable 0 t)).mp hinner0
      simpa [Set.Ioc_eq_empty_of_le (le_of_lt ht)] using hae0
    have hae_Ioo : (fun s : ℝ ↦ ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2) =ᵐ[
        volume.restrict (Set.Ioo 0 t)] 0 :=
      hae.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
    have hIoo : Set.EqOn (fun s : ℝ ↦ ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2) 0
        (Set.Ioo 0 t) :=
      Measure.eqOn_Ioo_of_ae_eq volume hae_Ioo hcont_f.continuousOn continuousOn_const
    have hIcc : Set.EqOn (fun s : ℝ ↦ ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2) 0
        (Set.Icc 0 t) := by
      rw [← closure_Ioo (ne_of_lt ht)]
      exact hIoo.closure hcont_f continuous_const
    intro s hs
    have hsq0 : ‖Φ.adjoint ((S.realOperator s).adjoint x)‖ ^ 2 = 0 := hIcc hs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hall
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [inner_zero_right]
    let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x)
    have hcomm : L (malliavinCovarianceOp S Φ t) =
        ∫ s in (0 : ℝ)..t, L (covIntegrand S.realOperator Φ s) := by
      rw [malliavinCovarianceOp_def]
      exact (L.intervalIntegral_comp_comm hint).symm
    have hzero_int :
        (∫ s in (0 : ℝ)..t, L (covIntegrand S.realOperator Φ s)) =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt ht)] at hs
      have h0 : Φ.adjoint ((S.realOperator s).adjoint x) = 0 := hall s hs
      simp [L, covIntegrand_apply, h0]
    change L (malliavinCovarianceOp S Φ t) = 0
    rw [hcomm, hzero_int, intervalIntegral.integral_zero]

/-- Controllability-type injectivity criterion for $t > 0$: if $\Phi^* S(s)^* x = 0$ for all
$s \in [0, t]$ implies $x = 0$, then $\gamma_t$ is injective. -/
theorem injective_malliavinCovarianceOp_of_ker_trivial
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) {t : ℝ} (ht : 0 < t)
    (htriv : ∀ x : H, (∀ s ∈ Set.Icc 0 t, Φ.adjoint ((S.realOperator s).adjoint x) = 0) → x = 0) :
    Function.Injective (malliavinCovarianceOp S Φ t) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact htriv x ((mem_ker_malliavinCovarianceOp_iff S hΦ ht x).mp hx)

/-- Trace-class membership of the Malliavin covariance operator $\gamma_t$ when $\Phi$ is
Hilbert–Schmidt. -/
theorem malliavinCovarianceOp_mem_traceClass
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) (t : ℝ) :
    malliavinCovarianceOp S Φ t ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  let J : TauCeti.NuclearOperator ℝ H H := ∫ s in (0 : ℝ)..t, covTraceCurve S hΦ s
  have hint : IntervalIntegrable (covTraceCurve S hΦ) volume 0 t :=
    (continuous_covTraceCurve S hΦ).intervalIntegrable 0 t
  have heq : nuclearToCLM J = malliavinCovarianceOp S Φ t := by
    rw [malliavinCovarianceOp_def, ← nuclearToCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [nuclearToCLM_apply, toContinuousLinearMap_covTraceCurve, covIntegrand]
  rw [← heq, nuclearToCLM_apply]
  exact TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 J.toContinuousLinearMap_mem

/-- Exact trace identity:
$\mathrm{tr}_H(\gamma_t) = \int_0^t \|S(s)\Phi\|_{\mathrm{HS}}^2 \, ds$. -/
theorem operatorTrace_malliavinCovarianceOp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) (t : ℝ) :
    (malliavinCovarianceOp S Φ t).operatorTrace =
      ∫ s in (0 : ℝ)..t, (S.realOperator s ∘L Φ).hilbertSchmidtNorm ^ 2 := by
  let J : TauCeti.NuclearOperator ℝ H H := ∫ s in (0 : ℝ)..t, covTraceCurve S hΦ s
  have hint : IntervalIntegrable (covTraceCurve S hΦ) volume 0 t :=
    (continuous_covTraceCurve S hΦ).intervalIntegrable 0 t
  have heq : nuclearToCLM J = malliavinCovarianceOp S Φ t := by
    rw [malliavinCovarianceOp_def, ← nuclearToCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [nuclearToCLM_apply, toContinuousLinearMap_covTraceCurve, covIntegrand]
  let trCLM : TauCeti.NuclearOperator ℝ H H →L[ℝ] ℝ :=
    (TauCeti.traceClassTraceCLM ℝ H).comp
      (TauCeti.NuclearOperator.traceClassEquiv ℝ H H).toLinearIsometry.toContinuousLinearMap
  have htr_J : trCLM J = (malliavinCovarianceOp S Φ t).operatorTrace := by
    rw [← heq, nuclearToCLM_apply]
    simp [trCLM, TauCeti.traceClassTraceCLM_apply]
  rw [← htr_J, ← trCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have htr_s : trCLM (covTraceCurve S hΦ s) = (covIntegrand S.realOperator Φ s).operatorTrace := by
    simp [trCLM, TauCeti.traceClassTraceCLM_apply, toContinuousLinearMap_covTraceCurve]
  rw [htr_s]
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ U
  have hAs : (S.realOperator s ∘L Φ).IsHilbertSchmidt := hΦ.comp_left (S.realOperator s)
  calc
    (covIntegrand S.realOperator Φ s).operatorTrace
        = ((S.realOperator s ∘L Φ).adjoint ∘L (S.realOperator s ∘L Φ)).operatorTrace :=
          hAs.operatorTrace_comp_comm hAs.adjoint
    _ = ∑' i : ι, ⟪b i, ((S.realOperator s ∘L Φ).adjoint ∘L (S.realOperator s ∘L Φ)) (b i)⟫_ℝ :=
          (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
            (hAs.adjoint.comp_mem_traceClass hAs) b).symm
    _ = ∑' i : ι, ‖(S.realOperator s ∘L Φ) (b i)‖ ^ 2 := by
          congr 1 with i
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
            real_inner_self_eq_norm_sq]
    _ = (S.realOperator s ∘L Φ).hilbertSchmidtNorm ^ 2 :=
          hAs.tsum_norm_sq_apply b

/-- The pulled-back noise covariance $C_t = \int_0^t U(-r) \Phi \Phi^* U(-r)^* \, dr$ for a
strongly continuous group $U$. -/
noncomputable def groupPulledCovariance
    (G : TauCeti.Semigroups.StronglyContinuousGroup H) (Φ : U →L[ℝ] H) (t : ℝ) :
    H →L[ℝ] H :=
  ∫ r in (0 : ℝ)..t, (G (-r) ∘L Φ) ∘L (G (-r) ∘L Φ).adjoint

/-- Definitional unfolding of `ProbabilityTheory.groupPulledCovariance`. -/
theorem groupPulledCovariance_def
    (G : TauCeti.Semigroups.StronglyContinuousGroup H) (Φ : U →L[ℝ] H) (t : ℝ) :
    groupPulledCovariance G Φ t =
      ∫ r in (0 : ℝ)..t, (G (-r) ∘L Φ) ∘L (G (-r) ∘L Φ).adjoint := by
  delta groupPulledCovariance
  rfl

/-- When $\Phi$ is Hilbert–Schmidt and $t \ge 0$, the pulled-back covariance $C_t$ is trace-class
on $H$. -/
theorem groupPulledCovariance_mem_traceClass
    (G : TauCeti.Semigroups.StronglyContinuousGroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) {t : ℝ} (ht : 0 ≤ t) :
    groupPulledCovariance G Φ t ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  have heq : groupPulledCovariance G Φ t = malliavinCovarianceOp G.reflect.toSemigroup Φ t := by
    rw [groupPulledCovariance_def, malliavinCovarianceOp_def]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht] at hr
    rw [G.reflect_toSemigroup_realOperator_of_nonneg hr.1]
  rw [heq]
  exact malliavinCovarianceOp_mem_traceClass G.reflect.toSemigroup hΦ t

/-- Group factorization $\gamma_t = U(t) C_t U(t)^*$ for $t \ge 0$ when $A$ generates a strongly
continuous group $U$. -/
theorem malliavinCovarianceOp_eq_group_conj
    (G : TauCeti.Semigroups.StronglyContinuousGroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) {t : ℝ} (ht : 0 ≤ t) :
    malliavinCovarianceOp G.toSemigroup Φ t =
      G t ∘L groupPulledCovariance G Φ t ∘L (G t).adjoint := by
  rw [malliavinCovarianceOp_eq_integral_sub]
  have hint_refl :
      IntervalIntegrable (covIntegrand G.reflect.toSemigroup.realOperator Φ) volume 0 t :=
    (continuous_covIntegrand G.reflect.toSemigroup hΦ).intervalIntegrable 0 t
  have hint_grp :
      IntervalIntegrable (fun r : ℝ ↦ (G (-r) ∘L Φ) ∘L (G (-r) ∘L Φ).adjoint) volume 0 t := by
    refine hint_refl.congr fun r hr ↦ ?_
    rw [Set.uIoc_of_le ht] at hr
    simp [covIntegrand, G.reflect_toSemigroup_realOperator_of_nonneg (le_of_lt hr.1)]
  have hcomm := (sandwichCLM (G t) (G t).adjoint).intervalIntegral_comp_comm hint_grp
  change _ = sandwichCLM (G t) (G t).adjoint (groupPulledCovariance G Φ t)
  rw [groupPulledCovariance_def, ← hcomm]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le ht] at hr
  have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
  have hGt_r : G.toSemigroup.realOperator (t - r) = G t ∘L G (-r) := by
    rw [G.toSemigroup_realOperator_of_nonneg htr]
    ext x
    simp [sub_eq_add_neg]
  simp only [sandwichCLM_apply, hGt_r]
  ext x
  simp [ContinuousLinearMap.adjoint_comp]

/-- Semigroup covariance cocycle (recursion):
$\gamma_{t+s} = \gamma_t + S(t)\gamma_s S(t)^*$ for all $t, s \ge 0$. -/
theorem malliavinCovarianceOp_add
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {Φ : U →L[ℝ] H}
    (hΦ : Φ.IsHilbertSchmidt) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    malliavinCovarianceOp S Φ (t + s) =
      malliavinCovarianceOp S Φ t +
        S.realOperator t ∘L malliavinCovarianceOp S Φ s ∘L (S.realOperator t).adjoint := by
  have hint_t : IntervalIntegrable (covIntegrand S.realOperator Φ) volume 0 t :=
    (continuous_covIntegrand S hΦ).intervalIntegrable 0 t
  have hint_ts : IntervalIntegrable (covIntegrand S.realOperator Φ) volume t (t + s) :=
    (continuous_covIntegrand S hΦ).intervalIntegrable t (t + s)
  have hint_s : IntervalIntegrable (covIntegrand S.realOperator Φ) volume 0 s :=
    (continuous_covIntegrand S hΦ).intervalIntegrable 0 s
  have hsplit : malliavinCovarianceOp S Φ (t + s) =
      malliavinCovarianceOp S Φ t +
        ∫ r in t..(t + s), covIntegrand S.realOperator Φ r := by
    rw [malliavinCovarianceOp_def, malliavinCovarianceOp_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_t hint_ts).symm
  have hshift :
      (∫ r in t..(t + s), covIntegrand S.realOperator Φ r) =
        ∫ σ in (0 : ℝ)..s, covIntegrand S.realOperator Φ (t + σ) := by
    simp [intervalIntegral.integral_comp_add_left]
  rw [hsplit]
  congr 1
  rw [hshift]
  have hcomm :=
    (sandwichCLM (S.realOperator t) (S.realOperator t).adjoint).intervalIntegral_comp_comm hint_s
  rw [malliavinCovarianceOp_def]
  change _ =
    sandwichCLM (S.realOperator t) (S.realOperator t).adjoint
      (∫ σ in (0 : ℝ)..s, covIntegrand S.realOperator Φ σ)
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [Set.uIcc_of_le hs] at hσ
  have hSadd : S.realOperator (t + σ) = S.realOperator t ∘L S.realOperator σ :=
    S.realOperator_add t σ ht hσ.1
  simp only [sandwichCLM_apply, covIntegrand, hSadd]
  ext x
  simp [ContinuousLinearMap.adjoint_comp]

end MalliavinCovariance

end ProbabilityTheory
