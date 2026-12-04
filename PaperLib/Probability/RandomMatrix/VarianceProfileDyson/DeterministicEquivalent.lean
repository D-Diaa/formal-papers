module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.ResolventConcentration
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Asymptotic Diagonal Equivalence, Vitali Extension, and Empirical Stieltjes Convergence

Establishes almost-sure deterministic equivalence for variance-profile sample Gram resolvents and
their complex derivatives across the entire cut plane `ℂ \ [0, ∞)` (`TauCeti.extNonnegReals`):

* Diagonal matrix asymptotic equivalence `ProbabilityTheory.IsDiagEquiv` (`A_k ~ B_k`) over
  families of real deterministic matrices `(U_k)` with uniformly bounded diagonal entries, forming
  an equivalence relation (`refl`, `symm`, `trans`).
* Borel--Cantelli concentration (`MeasureTheory.ae_eventually_notMem`) combined with
  leave-one-column-out and coupled Dyson expectation bounds (`RowConcentration`,
  `ResolventConcentration`) along any strict-monotone Marchenko--Pastur schedule
  `ProbabilityTheory.IsMarchenkoPasturSchedule`:
  `ProbabilityTheory.isDiagEquiv_hlnDiagResolvent_of_im_pos` (`Δ[Q_p(z)] ~ R_p(z)` on `ℂ₊`) and
  `ProbabilityTheory.isDiagEquiv_dysonRightSol_of_mem_hlnContractDomain`
  (`Δ[Q_p(z)] ~ T_p(z)` on `hlnContractDomain d γMax`).
* Analytic Vitali continuation (`TauCeti.vitali_of_tendsto`) and Cauchy derivative convergence
  (`TendstoLocallyUniformOn.deriv`) to the entire cut plane `TauCeti.extNonnegReals`:
  `ProbabilityTheory.ae_tendsto_trace_gramRightRes_and_deriv`,
  `ProbabilityTheory.isDiagEquiv_dysonRightSol`,
  `ProbabilityTheory.isDiagEquiv_deriv_dysonRightSol`, and
  `ProbabilityTheory.isDiagEquiv_hlnDiagResolvent_dysonRightSol_of_im_pos`.
* Cut-plane spectral-measure resolvent identity
  `ProbabilityTheory.resolventTransform_spectralMeasure_posSemidef_real`, almost-sure Stieltjes
  convergence for both feature-space and companion sample-space empirical eigenvalue distributions
  (`ProbabilityTheory.ae_tendsto_resolventTransform_gramRightRes_sub_dysonRightSol`,
  `ProbabilityTheory.ae_tendsto_resolventTransform_gramLeftRes_sub_dysonLeftSol`), plus concrete
  zero-profile and Rademacher Marchenko--Pastur benchmarks.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

namespace ProbabilityTheory

section DiagonalEquivalence

/-- Almost-sure asymptotic diagonal equivalence `A_k ~ B_k` along dimension schedule `(p k)`:
for every sequence of real matrices `U k : Matrix (Fin (p k)) (Fin (p k)) ℝ` with uniformly
bounded diagonal entries (`∃ K > 0, ∀ k j, |U k j j| ≤ K`), almost surely
`(p k : ℂ)⁻¹ * Tr[(A k ω - B k ω) U_k] → 0` as `k → ∞`. -/
def IsDiagEquiv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ → ℕ)
    (A B : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℂ) : Prop :=
  ∀ U : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ,
    (∃ K > 0, ∀ k (j : Fin (p k)), |U k j j| ≤ K) →
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ (p k : ℂ)⁻¹ * (((A k ω - B k ω) * (U k).map Complex.ofReal).trace))
        atTop (𝓝 0)

/-- Definitional expansion of `ProbabilityTheory.IsDiagEquiv`. -/
theorem isDiagEquiv_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ → ℕ)
    (A B : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℂ) :
    IsDiagEquiv P p A B ↔
      ∀ U : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ,
        (∃ K > 0, ∀ k (j : Fin (p k)), |U k j j| ≤ K) →
          ∀ᵐ ω ∂P, Tendsto
            (fun k ↦ (p k : ℂ)⁻¹ * (((A k ω - B k ω) * (U k).map Complex.ofReal).trace))
            atTop (𝓝 0) :=
  Iff.rfl

/-- Reflexivity of `ProbabilityTheory.IsDiagEquiv`. -/
theorem IsDiagEquiv.refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ → ℕ)
    (A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℂ) : IsDiagEquiv P p A A := fun _ _ ↦
  ae_of_all P fun _ ↦ by simp [sub_self, Matrix.trace_zero, mul_zero]

/-- Symmetry of `ProbabilityTheory.IsDiagEquiv`. -/
theorem IsDiagEquiv.symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ → ℕ}
    {A B : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℂ} (h : IsDiagEquiv P p A B) :
    IsDiagEquiv P p B A := fun U hU ↦ by
  filter_upwards [h U hU] with ω hω
  have hfun : (fun k ↦ (p k : ℂ)⁻¹ * (((B k ω - A k ω) * (U k).map Complex.ofReal).trace)) =
      fun k ↦ -((p k : ℂ)⁻¹ * (((A k ω - B k ω) * (U k).map Complex.ofReal).trace)) := by
    ext k
    rw [show B k ω - A k ω = -(A k ω - B k ω) by abel, Matrix.neg_mul, Matrix.trace_neg, mul_neg]
  rw [hfun]
  simpa using hω.neg

/-- Transitivity of `ProbabilityTheory.IsDiagEquiv`. -/
theorem IsDiagEquiv.trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ → ℕ}
    {A B C : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℂ} (hAB : IsDiagEquiv P p A B)
    (hBC : IsDiagEquiv P p B C) : IsDiagEquiv P p A C := fun U hU ↦ by
  filter_upwards [hAB U hU, hBC U hU] with ω hω1 hω2
  have hfun : (fun k ↦ (p k : ℂ)⁻¹ * (((A k ω - C k ω) * (U k).map Complex.ofReal).trace)) =
      fun k ↦ (p k : ℂ)⁻¹ * (((A k ω - B k ω) * (U k).map Complex.ofReal).trace) +
        (p k : ℂ)⁻¹ * (((B k ω - C k ω) * (U k).map Complex.ofReal).trace) := by
    ext k
    rw [show A k ω - C k ω = (A k ω - B k ω) + (B k ω - C k ω) by abel, Matrix.add_mul,
      Matrix.trace_add, mul_add]
  rw [hfun]
  simpa using hω1.add hω2

end DiagonalEquivalence

section BorelCantelliHelpers

open scoped Matrix.Norms.L2Operator

private lemma strictMono_id_le {n : ℕ → ℕ} (hn : StrictMono n) (k : ℕ) : k ≤ n k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hn (Nat.lt_succ_self k)))

private lemma diagonal_mul_trace {m : ℕ} (d : Fin m → ℂ) (U : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.diagonal d * U.map Complex.ofReal).trace = ∑ j : Fin m, d j * (U j j : ℂ) := by
  simp [Matrix.trace, Matrix.diagonal_mul]

private lemma diagonal_mul_diagonal_trace {m : ℕ} (d u : Fin m → ℂ) :
    (Matrix.diagonal d * Matrix.diagonal u).trace = ∑ j : Fin m, d j * u j := by
  simp [Matrix.trace, Matrix.diagonal_mul_diagonal]

private lemma diagonal_diag_sub_diagonal_trace_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (d : Fin m → ℂ) (U : Matrix (Fin m) (Fin m) ℝ) :
    let Udiag : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j ↦ (U j j : ℂ)
    ((Matrix.diagonal A.diag - Matrix.diagonal d) * U.map Complex.ofReal).trace =
      (A * Udiag).trace - (Matrix.diagonal d * Udiag).trace := by
  intro Udiag
  rw [Matrix.sub_mul, Matrix.trace_sub, diagonal_mul_trace]
  have hA : ∑ j : Fin m, A.diag j * (U j j : ℂ) = (A * Udiag).trace := by
    simp [Udiag, Matrix.trace, Matrix.mul_diagonal]
  have hD : (Matrix.diagonal d * U.map Complex.ofReal).trace =
      (Matrix.diagonal d * Udiag).trace := by
    simp [Udiag, Matrix.trace, Matrix.diagonal_mul]
  rw [hA, hD]

private lemma l2_opNorm_diagonal_ofReal_le {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hU : ∀ j : Fin m, |U j j| ≤ K) :
    ‖Matrix.diagonal (fun j : Fin m ↦ (U j j : ℂ))‖ ≤ K := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hK).mpr fun j ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hU j

private lemma summable_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ ↦ 4 * Real.exp (-α * (k : ℝ))) := by
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-α)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  refine (hgeom.mul_left 4).congr fun k ↦ ?_
  rw [← Real.exp_nat_mul]; ring_nf

private lemma ae_tendsto_zero_of_exp_tail_and_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} {μ : ℕ → ℂ} (hμ : Tendsto μ atTop (𝓝 0))
    (htail : ∀ ε > 0, ∃ (α : ℝ) (N : ℕ), 0 < α ∧
      ∀ k ≥ N, P.real {ω | ε ≤ ‖f k ω - μ k‖} ≤ 4 * Real.exp (-α * (k : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ f k ω) atTop (𝓝 0) := by
  have hae (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ‖f k ω - μ k‖ < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    obtain ⟨α, N, hα, hN⟩ := htail (((m + 1 : ℕ) : ℝ)⁻¹) (by positivity)
    have hsum : Summable (fun k ↦ P.real {ω | ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ‖f k ω - μ k‖}) := by
      refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).trans ?_) (summable_exp_neg_mul hα))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hle : (k : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k N
      nlinarith
    have htop : (∑' k, P {ω | ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ‖f k ω - μ k‖}) ≠ ∞ := by
      rw [show (fun k ↦ P {ω | ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ‖f k ω - μ k‖}) =
            fun k ↦ ENNReal.ofReal (P.real {ω | ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ‖f k ω - μ k‖}) from
          funext fun k ↦ by rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)],
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_notMem htop).mono fun _ hω ↦ hω.mono fun _ hk ↦ lt_of_not_ge hk
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  have hsub : Tendsto (fun k ↦ f k ω - μ k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine (eventually_atTop.mp (hω m)).imp fun N hN k hk ↦ ?_
    rw [dist_eq_norm, sub_zero]
    exact (hN k hk).trans (by simpa [one_div] using hm)
  have hadd := hsub.add hμ
  simpa only [sub_add_cancel, zero_add] using hadd

private lemma tendsto_const_div_sqrt_nat {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (C : ℝ) :
    Tendsto (fun k ↦ C / Real.sqrt (n k : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ Real.sqrt (n k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hsq)

private lemma ae_tendsto_gramRightRes_sub_hlnDiagResolvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (U : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) {K : ℝ} (hK : 0 < K)
    (hU : ∀ k (j : Fin (p k)), |U k j j| ≤ K) {z : ℂ} (hz : 0 < z.im) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ (p k : ℂ)⁻¹ *
      ((Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag - hlnDiagResolvent (γ k) (X k ω) z) *
        (U k).map Complex.ofReal).trace) atTop (𝓝 0)) := by
  intro X
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  let Udiag : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ :=
    fun k ↦ Matrix.diagonal fun j ↦ (U k j j : ℂ)
  have hUdiag (k : ℕ) : ‖Udiag k‖ ≤ K := l2_opNorm_diagonal_ofReal_le (U k) hK.le (hU k)
  let qf : ℕ → Ω → ℂ := fun k ω ↦ (p k : ℂ)⁻¹ * (Matrix.gramRightRes (X k ω) z * Udiag k).trace
  let rf : ℕ → Ω → ℂ := fun k ω ↦ (p k : ℂ)⁻¹ * (hlnDiagResolvent (γ k) (X k ω) z * Udiag k).trace
  let qm : ℕ → ℂ := fun k ↦ ∫ ω, qf k ω ∂P
  let rm : ℕ → ℂ := fun k ↦ ∫ ω, rf k ω ∂P
  have hq_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ qf k ω - qm k) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_exp_tail_and_mean (μ := fun _ ↦ 0) tendsto_const_nhds fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsched.tendsto_aspectRatio (Metric.ball_mem_nhds c
      (half_pos hsched.aspectRatio_pos)))
    let α : ℝ := ε ^ 2 * (c / 2) ^ 2 * z.im ^ 2 / (4 * (K + 1) ^ 2)
    have hα : 0 < α := by
      have hc0 := hsched.aspectRatio_pos
      positivity
    refine ⟨α, N, hα, fun k hk ↦ ?_⟩
    have hratio : c / 2 ≤ (p k : ℝ) / (n k : ℝ) := by
      have hdist := Metric.mem_ball.mp (hN k hk)
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_le_iff.mp hdist.le]
    have htail := measureReal_norm_trace_gramRightRes_sub_mean_ge_le
      (hsched.featureDim_pos k) (hsched.sampleSize_pos k) (γ k) (hZ k).aemeasurable_entry
      (hZ k).iIndepFun (hUdiag k) hz hε.le
    have htail' : P.real {ω | ε ≤ ‖qf k ω - qm k - 0‖} ≤ 4 * Real.exp (-(ε ^ 2 * (p k : ℝ) ^ 2 *
        z.im ^ 2) / (4 * (n k : ℝ) * (K + 1) ^ 2)) := by
      simpa [qf, qm, X, sub_zero] using htail
    refine htail'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hsched.sampleSize_pos k)
    have hk_nk : (k : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr (strictMono_id_le hn_mono k)
    have hp_sq : (c / 2) ^ 2 * (k : ℝ) ≤ (p k : ℝ) ^ 2 / (n k : ℝ) := by
      have h1 : (c / 2) ^ 2 ≤ ((p k : ℝ) / (n k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (half_pos hsched.aspectRatio_pos).le hratio 2
      have h2 : ((p k : ℝ) / (n k : ℝ)) ^ 2 * (n k : ℝ) = (p k : ℝ) ^ 2 / (n k : ℝ) := by
        field_simp [hnk_pos.ne']
      nlinarith
    have hden_pos : 0 < 4 * (K + 1) ^ 2 := by positivity
    rw [neg_div, neg_mul, neg_le_neg_iff]
    calc α * (k : ℝ)
        = (ε ^ 2 * z.im ^ 2 * ((c / 2) ^ 2 * (k : ℝ))) / (4 * (K + 1) ^ 2) := by
          dsimp [α]; ring
      _ ≤ (ε ^ 2 * z.im ^ 2 * ((p k : ℝ) ^ 2 / (n k : ℝ))) / (4 * (K + 1) ^ 2) := by
          gcongr
      _ = ε ^ 2 * (p k : ℝ) ^ 2 * z.im ^ 2 / (4 * (n k : ℝ) * (K + 1) ^ 2) := by
          field_simp [hnk_pos.ne']
  have hr_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ rf k ω - rm k) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_exp_tail_and_mean (μ := fun _ ↦ 0) tendsto_const_nhds fun ε hε ↦ ?_
    let α : ℝ := ε ^ 2 * z.im ^ 6 / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2)
    have hznorm : 0 < ‖z‖ := hz.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hα : 0 < α := by positivity
    refine ⟨α, 0, hα, fun k _ ↦ ?_⟩
    have htail := measureReal_norm_trace_hlnDiagResolvent_sub_mean_ge_le
      (hsched.featureDim_pos k) (hsched.sampleSize_pos k) (hγ k) (hZ k).aemeasurable_entry
      (hZ k).iIndepFun (hUdiag k) hz hε.le
    have htail' : P.real {ω | ε ≤ ‖rf k ω - rm k - 0‖} ≤ 4 * Real.exp (-(ε ^ 2 * (n k : ℝ) *
        z.im ^ 6) / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2)) := by
      simpa [rf, rm, X, sub_zero] using htail
    refine htail'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hk_nk : (k : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr (strictMono_id_le hn_mono k)
    rw [neg_div, neg_mul, neg_le_neg_iff]
    calc α * (k : ℝ)
        = ε ^ 2 * (k : ℝ) * z.im ^ 6 / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2) := by
          dsimp [α]; ring
      _ ≤ ε ^ 2 * (n k : ℝ) * z.im ^ 6 / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2) := by
          gcongr
  have hmean_bd (k : ℕ) : ‖qm k - rm k‖ ≤ K * hlnApproxConst z M₄ γMax / Real.sqrt (n k : ℝ) := by
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (hsched.featureDim_pos k)
    have hqm_eq : qm k = (p k : ℂ)⁻¹ * ∑ j : Fin (p k),
        (∫ ω, Matrix.gramRightRes (X k ω) z j j ∂P) * (U k j j : ℂ) := by
      simp only [qm, qf, Udiag, Matrix.trace, Matrix.mul_diagonal, Matrix.diag_apply]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        (integrable_gramRightRes_apply (γ k) (hZ k).aemeasurable_entry hzcut j j).mul_const _]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    have hrm_eq : rm k = (p k : ℂ)⁻¹ * ∑ j : Fin (p k),
        (∫ ω, hlnDiagResolventEntry (γ k) (X k ω) z j ∂P) * (U k j j : ℂ) := by
      have hrm_tr (ω : Ω) : (hlnDiagResolvent (γ k) (X k ω) z * Udiag k).trace =
          ∑ j : Fin (p k), hlnDiagResolventEntry (γ k) (X k ω) z j * (U k j j : ℂ) := by
        rw [hlnDiagResolvent_def]; exact diagonal_mul_diagonal_trace _ _
      simp only [rm, rf, hrm_tr]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        (integrable_hlnDiagResolventEntry (γ k) (hZ k).aemeasurable_entry hz j).mul_const _]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    have hdiff : qm k - rm k = (p k : ℂ)⁻¹ * ∑ j : Fin (p k),
        ((∫ ω, Matrix.gramRightRes (X k ω) z j j ∂P) -
          ∫ ω, hlnDiagResolventEntry (γ k) (X k ω) z j ∂P) * (U k j j : ℂ) := by
      rw [hqm_eq, hrm_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    calc (p k : ℝ)⁻¹ * ‖∑ j : Fin (p k), ((∫ ω, Matrix.gramRightRes (X k ω) z j j ∂P) -
            ∫ ω, hlnDiagResolventEntry (γ k) (X k ω) z j ∂P) * (U k j j : ℂ)‖
        ≤ (p k : ℝ)⁻¹ * ∑ j : Fin (p k), ‖((∫ ω, Matrix.gramRightRes (X k ω) z j j ∂P) -
            ∫ ω, hlnDiagResolventEntry (γ k) (X k ω) z j ∂P) * (U k j j : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p k : ℝ)⁻¹ * ∑ _j : Fin (p k),
            (hlnApproxConst z M₄ γMax / Real.sqrt (n k : ℝ)) * K := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [norm_mul]
          refine mul_le_mul (norm_integral_gramRightRes_sub_hlnDiagResolventEntry_le
              (hsched.sampleSize_pos k) (hγ k) (hZ k) hz j)
            (by simpa [Complex.norm_real, Real.norm_eq_abs] using hU k j)
            (norm_nonneg _) (div_nonneg (hlnApproxConst_nonneg z M₄ γMax) (Real.sqrt_nonneg _))
      _ = K * hlnApproxConst z M₄ γMax / Real.sqrt (n k : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hp_pos.ne']
  have hmean_tend : Tendsto (fun k ↦ qm k - rm k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hmean_bd
      (tendsto_const_div_sqrt_nat hsched.tendsto_sampleSize_atTop _))
  filter_upwards [hq_ae, hr_ae] with ω hωq hωr
  have hfun : (fun k ↦ (p k : ℂ)⁻¹ *
      ((Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag - hlnDiagResolvent (γ k) (X k ω) z) *
        (U k).map Complex.ofReal).trace) =
      fun k ↦ (qf k ω - qm k) - (rf k ω - rm k) + (qm k - rm k) := by
    ext k
    simp only [qf, rf, hlnDiagResolvent_def, diagonal_diag_sub_diagonal_trace_eq, Udiag, mul_sub]
    ring
  rw [hfun]
  simpa using (hωq.sub hωr).add hmean_tend

private lemma ae_tendsto_hlnDiagResolvent_sub_dysonRightSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {d : ℝ} (hd : 1 ≤ d) (hc : c < d) {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (U : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) {K : ℝ} (hK : 0 < K)
    (hU : ∀ k (j : Fin (p k)), |U k j j| ≤ K) {z : ℂ} (hz_dom : z ∈ hlnContractDomain d γMax) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ (p k : ℂ)⁻¹ *
      ((hlnDiagResolvent (γ k) (X k ω) z - dysonRightSol (γ k) z) *
        (U k).map Complex.ofReal).trace) atTop (𝓝 0)) := by
  intro X
  have hz : 0 < z.im := (mem_hlnContractDomain_iff.mp hz_dom).1
  let Udiag : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ :=
    fun k ↦ Matrix.diagonal fun j ↦ (U k j j : ℂ)
  have hUdiag (k : ℕ) : ‖Udiag k‖ ≤ K := l2_opNorm_diagonal_ofReal_le (U k) hK.le (hU k)
  let rf : ℕ → Ω → ℂ := fun k ω ↦ (p k : ℂ)⁻¹ * (hlnDiagResolvent (γ k) (X k ω) z * Udiag k).trace
  let rm : ℕ → ℂ := fun k ↦ ∫ ω, rf k ω ∂P
  let tf : ℕ → ℂ := fun k ↦ (p k : ℂ)⁻¹ * (dysonRightSol (γ k) z * Udiag k).trace
  have hznorm : 0 < ‖z‖ := hz.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have hmean_tend : Tendsto (fun k ↦ rm k - tf k) atTop (𝓝 0) := by
    have hev_rat : ∀ᶠ k in atTop, (p k : ℝ) / (n k : ℝ) ≤ d := by
      filter_upwards [hsched.tendsto_aspectRatio (Iio_mem_nhds hc)] with k hk
      exact hk.le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (tendsto_const_div_sqrt_nat hsched.tendsto_sampleSize_atTop
        (K * (dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax))))
    filter_upwards [hev_rat] with k hk
    have hrm_eq : rm k = (p k : ℂ)⁻¹ * ∫ ω, (hlnDiagResolvent (γ k) (X k ω) z * Udiag k).trace ∂P :=
      integral_const_mul _ _
    rw [hrm_eq]
    exact norm_integral_trace_hlnDiagResolvent_sub_dysonRightSol_le (hsched.featureDim_pos k)
      (hsched.sampleSize_pos k) hd hk (hγ k) (hZ k) (Udiag k) (fun j ↦ by
        simpa [Udiag, Complex.norm_real, Real.norm_eq_abs] using hU k j) hz_dom
  have hr_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ rf k ω - tf k) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_exp_tail_and_mean (μ := fun k ↦ rm k - tf k) hmean_tend
      fun ε hε ↦ ?_
    let α : ℝ := ε ^ 2 * z.im ^ 6 / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2)
    refine ⟨α, 0, by positivity, fun k _ ↦ ?_⟩
    have htail := measureReal_norm_trace_hlnDiagResolvent_sub_mean_ge_le
      (hsched.featureDim_pos k) (hsched.sampleSize_pos k) (hγ k) (hZ k).aemeasurable_entry
      (hZ k).iIndepFun (hUdiag k) hz hε.le
    have heq_set : {ω | ε ≤ ‖(rf k ω - tf k) - (rm k - tf k)‖} = {ω | ε ≤ ‖rf k ω - rm k‖} := by
      ext ω; simp [sub_sub_sub_cancel_right]
    rw [heq_set]
    have htail' : P.real {ω | ε ≤ ‖rf k ω - rm k‖} ≤ 4 * Real.exp (-(ε ^ 2 * (n k : ℝ) *
        z.im ^ 6) / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2)) := by
      simpa [rf, rm, X] using htail
    refine htail'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hk_nk : (k : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr (strictMono_id_le hn_mono k)
    rw [neg_div, neg_mul, neg_le_neg_iff]
    calc α * (k : ℝ)
        = ε ^ 2 * (k : ℝ) * z.im ^ 6 / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2) := by
          dsimp [α]; ring
      _ ≤ ε ^ 2 * (n k : ℝ) * z.im ^ 6 / (4 * (K + 1) ^ 2 * ‖z‖ ^ 2 * (γMax ^ 2 + 1) ^ 2) := by
          gcongr
  filter_upwards [hr_ae] with ω hω
  have hfun : (fun k ↦ (p k : ℂ)⁻¹ *
      ((hlnDiagResolvent (γ k) (X k ω) z - dysonRightSol (γ k) z) *
        (U k).map Complex.ofReal).trace) = fun k ↦ rf k ω - tf k := by
    ext k
    dsimp only [rf, tf, Udiag]
    rw [Matrix.sub_mul, Matrix.trace_sub, hlnDiagResolvent_def, dysonRightSol_def,
      diagonal_mul_trace, diagonal_mul_trace, diagonal_mul_diagonal_trace,
      diagonal_mul_diagonal_trace, mul_sub]
  rw [hfun]
  exact hω

end BorelCantelliHelpers

section MainDeterministicEquivalences

open scoped Matrix.Norms.L2Operator

/-- **Lemma `Q_p(z) ~ R_p(z)` on the upper half-plane `ℂ₊`**: along any strict-monotone
Marchenko--Pastur schedule with uniformly bounded variance profile `γ` and standardized
fourth-moment noise matrices `Z`, `Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag` and
`hlnDiagResolvent (γ k) (X k ω) z` are diagonally equivalent for every `z : ℂ` with `0 < z.im`. -/
theorem isDiagEquiv_hlnDiagResolvent_of_im_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ} (hz : 0 < z.im) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    IsDiagEquiv P p (fun k ω ↦ Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag)
      (fun k ω ↦ hlnDiagResolvent (γ k) (X k ω) z) := by
  intro X U ⟨K, hK, hU⟩
  exact ae_tendsto_gramRightRes_sub_hlnDiagResolvent hsched hn_mono hγ hZ U hK hU hz

/-- **Contraction-domain equivalence `Δ[Q_p(z)] ~ T_p(z)`**: on
`z ∈ hlnContractDomain d γMax` with `1 ≤ d` and `c < d`, both
`hlnDiagResolvent (γ k) (X k ω) z ~ dysonRightSol (γ k) z` and
`Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag ~ dysonRightSol (γ k) z`. -/
theorem isDiagEquiv_dysonRightSol_of_mem_hlnContractDomain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {d : ℝ} (hd : 1 ≤ d) (hc : c < d) {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ}
    (hz_dom : z ∈ hlnContractDomain d γMax) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    IsDiagEquiv P p (fun k ω ↦ hlnDiagResolvent (γ k) (X k ω) z)
      (fun k _ ↦ dysonRightSol (γ k) z) ∧
      IsDiagEquiv P p (fun k ω ↦ Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag)
        (fun k _ ↦ dysonRightSol (γ k) z) := by
  intro X
  have hRT : IsDiagEquiv P p (fun k ω ↦ hlnDiagResolvent (γ k) (X k ω) z)
      (fun k _ ↦ dysonRightSol (γ k) z) := fun U ⟨K, hK, hU⟩ ↦
    ae_tendsto_hlnDiagResolvent_sub_dysonRightSol hsched hn_mono hd hc hγ hZ U hK hU hz_dom
  have hQR := isDiagEquiv_hlnDiagResolvent_of_im_pos hsched hn_mono hγ hZ
    (mem_hlnContractDomain_iff.mp hz_dom).1
  exact ⟨hRT, hQR.trans hRT⟩

private lemma continuous_nonnegDist : Continuous Complex.nonnegDist := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε, hε, fun w hw ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  rw [dist_eq_norm] at hw
  have h1 := Complex.nonnegDist_le_add_dist w z
  have h2 := Complex.nonnegDist_le_add_dist z w
  rw [norm_sub_rev] at h2
  exact ⟨by linarith, by linarith⟩

private lemma accPt_range_of_tendsto_ne {seq : ℕ → ℂ} {z₀ : ℂ}
    (hneq : ∀ k : ℕ, seq k ≠ z₀) (htend : Tendsto seq atTop (𝓝 z₀)) :
    AccPt z₀ (𝓟 (Set.range seq)) := by
  rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV, hz₀V, hVU⟩ := hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (hV.mem_nhds hz₀V))
  exact ⟨seq N, hVU ⟨hN N le_rfl, hneq N⟩, Set.mem_range_self N⟩

/-- **Simultaneous cut-plane Vitali convergence for `Q_p(z)` and `Q_p'(z)`**: given a fixed
test-matrix family `U` with uniformly bounded diagonal entries, for `P`-almost every `ω`,
`(p k)⁻¹ Tr[(Δ[Q_p(z)] - T_p(z)) U_k] → 0` and `(p k)⁻¹ Tr[(Δ[Q_p'(z)] - T_p'(z)) U_k] → 0`
simultaneously across every `z ∈ TauCeti.extNonnegReals`. -/
theorem ae_tendsto_trace_gramRightRes_and_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (U : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hU : ∃ K > 0, ∀ k (j : Fin (p k)), |U k j j| ≤ K) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    ∀ᵐ ω ∂P, ∀ z ∈ TauCeti.extNonnegReals,
      Tendsto (fun k ↦ (p k : ℂ)⁻¹ *
        ((Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag - dysonRightSol (γ k) z) *
          (U k).map Complex.ofReal).trace) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (p k : ℂ)⁻¹ *
        ((Matrix.diagonal (deriv (Matrix.gramRightRes (X k ω)) z).diag -
          deriv (dysonRightSol (γ k)) z) * (U k).map Complex.ofReal).trace) atTop (𝓝 0) := by
  intro X
  obtain ⟨K, hK, hUbd⟩ := hU
  let d : ℝ := max 1 (c + 1)
  have hd : 1 ≤ d := le_max_left 1 (c + 1)
  have hc : c < d := lt_of_lt_of_le (lt_add_one c) (le_max_right 1 (c + 1))
  obtain ⟨z₀, seq, hz₀_dom, hseq_props, hseq_tend⟩ := exists_seq_hlnContractDomain_tendsto d γMax
  have hz₀_cut : z₀ ∈ TauCeti.extNonnegReals :=
    hlnContractDomain_subset_extNonnegReals d γMax hz₀_dom
  have hseq_ae (m : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (p k : ℂ)⁻¹ *
      ((Matrix.diagonal (Matrix.gramRightRes (X k ω) (seq m)).diag - dysonRightSol (γ k) (seq m)) *
        (U k).map Complex.ofReal).trace) atTop (𝓝 0) :=
    (isDiagEquiv_dysonRightSol_of_mem_hlnContractDomain hsched hn_mono hd hc hγ hZ
      (hseq_props m).1).2 U ⟨K, hK, hUbd⟩
  filter_upwards [ae_all_iff.mpr hseq_ae] with ω hω
  let F : ℕ → ℂ → ℂ := fun k w ↦ (p k : ℂ)⁻¹ *
    ((Matrix.diagonal (Matrix.gramRightRes (X k ω) w).diag - dysonRightSol (γ k) w) *
      (U k).map Complex.ofReal).trace
  have hF_sum (k : ℕ) (w : ℂ) : F k w = (p k : ℂ)⁻¹ * ∑ j : Fin (p k),
      (Matrix.gramRightRes (X k ω) w j j - dysonRightEntry (γ k) w j) * (U k j j : ℂ) := by
    dsimp only [F]
    rw [Matrix.sub_mul, Matrix.trace_sub, diagonal_mul_trace, dysonRightSol_def,
      diagonal_mul_trace, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sub_mul]
  have hF_hasDeriv (k : ℕ) {w : ℂ} (hw : w ∈ TauCeti.extNonnegReals) :
      HasDerivAt (F k) ((p k : ℂ)⁻¹ *
        ((Matrix.diagonal (deriv (Matrix.gramRightRes (X k ω)) w).diag -
          deriv (dysonRightSol (γ k)) w) * (U k).map Complex.ofReal).trace) w := by
    have hdr := (Matrix.hasDerivAt_gramRightRes (X k ω) hw).deriv
    have hdt := deriv_dysonRightSol_eq_diagonal (γ k) hw
    have h_entry (j : Fin (p k)) : HasDerivAt
        (fun z ↦ (Matrix.gramRightRes (X k ω) z j j - dysonRightEntry (γ k) z j) *
          (U k j j : ℂ))
        ((deriv (Matrix.gramRightRes (X k ω)) w j j -
          deriv (dysonRightSol (γ k)) w j j) * (U k j j : ℂ)) w := by
      have hg := Matrix.hasDerivAt_gramRightRes_apply (X k ω) hw j j
      rw [← hdr] at hg
      have ht := (hasDerivAt_dysonRightEntry (γ k) hw j).differentiableAt.hasDerivAt
      have ht_diag : deriv (dysonRightSol (γ k)) w j j =
          deriv (fun z ↦ dysonRightEntry (γ k) z j) w := by simp [hdt]
      rw [← ht_diag] at ht
      exact (hg.sub ht).mul_const (U k j j : ℂ)
    have htot :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ h_entry j).const_mul ((p k : ℂ)⁻¹)
    rw [show (fun w ↦ (p k : ℂ)⁻¹ * ∑ j : Fin (p k),
        (Matrix.gramRightRes (X k ω) w j j - dysonRightEntry (γ k) w j) * (U k j j : ℂ)) =
        F k from funext fun w ↦ (hF_sum k w).symm] at htot
    refine htot.congr_deriv ?_
    rw [Matrix.sub_mul, Matrix.trace_sub, diagonal_mul_trace, hdt, diagonal_mul_trace,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sub_mul]
  have hF_diff (k : ℕ) : DifferentiableOn ℂ (F k) TauCeti.extNonnegReals :=
    fun w hw ↦ (hF_hasDeriv k hw).differentiableAt.differentiableWithinAt
  have hF_bd (k : ℕ) {w : ℂ} (hw : w ∈ TauCeti.extNonnegReals) :
      ‖F k w‖ ≤ 2 * K * (Complex.nonnegDist w)⁻¹ := by
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (hsched.featureDim_pos k)
    rw [hF_sum, norm_mul, norm_inv, Complex.norm_natCast]
    calc (p k : ℝ)⁻¹ * ‖∑ j : Fin (p k),
          (Matrix.gramRightRes (X k ω) w j j - dysonRightEntry (γ k) w j) * (U k j j : ℂ)‖
        ≤ (p k : ℝ)⁻¹ * ∑ j : Fin (p k),
          ‖(Matrix.gramRightRes (X k ω) w j j - dysonRightEntry (γ k) w j) * (U k j j : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p k : ℝ)⁻¹ * ∑ _j : Fin (p k), (2 * (Complex.nonnegDist w)⁻¹) * K := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [norm_mul]
          have h1 := Matrix.norm_gramRightRes_apply_le (X k ω) hw j j
          have h2 := norm_dysonRightEntry_le (γ k) hw j
          have h3 : ‖Matrix.gramRightRes (X k ω) w j j - dysonRightEntry (γ k) w j‖ ≤
              2 * (Complex.nonnegDist w)⁻¹ :=
            (norm_sub_le _ _).trans (by linarith)
          exact mul_le_mul h3 (by simpa [Complex.norm_real, Real.norm_eq_abs] using hUbd k j)
            (norm_nonneg _) (mul_nonneg zero_le_two (inv_nonneg.mpr (Complex.nonnegDist_pos hw).le))
      _ = 2 * K * (Complex.nonnegDist w)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hp_pos.ne']
  have hF_lb : TauCeti.IsLocallyBoundedOn F TauCeti.extNonnegReals := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro C hC_sub hC_cpct
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · exact ⟨0, fun _ _ hz ↦ (Set.notMem_empty _ hz).elim⟩
    · obtain ⟨w₀, hw₀C, hw₀_min⟩ := hC_cpct.exists_isMinOn hC_ne continuous_nonnegDist.continuousOn
      have hw₀_pos : 0 < Complex.nonnegDist w₀ := Complex.nonnegDist_pos (hC_sub hw₀C)
      refine ⟨2 * K * (Complex.nonnegDist w₀)⁻¹, fun k z hz ↦ (hF_bd k (hC_sub hz)).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hw₀_pos (hw₀_min hz)) (by positivity)
  have hacc : AccPt z₀ (𝓟 (Set.range seq)) :=
    accPt_range_of_tendsto_ne (fun m ↦ (hseq_props m).2) hseq_tend
  have hsub_ext : Set.range seq ⊆ TauCeti.extNonnegReals := by
    rintro _ ⟨m, rfl⟩
    exact hlnContractDomain_subset_extNonnegReals d γMax (hseq_props m).1
  obtain ⟨q, hq_diff, hq_eq, hconv⟩ := TauCeti.vitali_of_tendsto TauCeti.isOpen_extNonnegReals
    Complex.isPreconnected_extNonnegReals hF_diff hF_lb hsub_ext hz₀_cut hacc (g := 0)
    (fun _ ⟨m, hm⟩ ↦ hm ▸ hω m)
  have hq0 : TauCeti.extNonnegReals.EqOn q 0 :=
    (hq_diff.analyticOnNhd TauCeti.isOpen_extNonnegReals).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const Complex.isPreconnected_extNonnegReals hz₀_cut
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hz ↦ hq_eq hz)
  have hlu := hconv.congr_right hq0
  have hlu_deriv := hlu.deriv (Eventually.of_forall hF_diff) TauCeti.isOpen_extNonnegReals
  refine fun z hz ↦ ⟨hlu.tendsto_at hz, ?_⟩
  have hdz := hlu_deriv.tendsto_at hz
  rw [show deriv (0 : ℂ → ℂ) z = 0 from by simp] at hdz
  exact hdz.congr fun k ↦ (hF_hasDeriv k hz).deriv

/-- **Theorem `Δ[Q_p(z)] ~ T_p(z)` across the entire cut plane `ℂ \ [0, ∞)`**. -/
theorem isDiagEquiv_dysonRightSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    IsDiagEquiv P p (fun k ω ↦ Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag)
      (fun k _ ↦ dysonRightSol (γ k) z) := fun U hU ↦ by
  filter_upwards [ae_tendsto_trace_gramRightRes_and_deriv hsched hn_mono hγ hZ U hU] with ω hω
  exact (hω z hz).1

/-- **Theorem `Δ[Q_p'(z)] ~ T_p'(z)` across the entire cut plane `ℂ \ [0, ∞)`**. -/
theorem isDiagEquiv_deriv_dysonRightSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    IsDiagEquiv P p (fun k ω ↦ Matrix.diagonal (deriv (Matrix.gramRightRes (X k ω)) z).diag)
      (fun k _ ↦ deriv (dysonRightSol (γ k)) z) := fun U hU ↦ by
  filter_upwards [ae_tendsto_trace_gramRightRes_and_deriv hsched hn_mono hγ hZ U hU] with ω hω
  exact (hω z hz).2

/-- **Global upper-half-plane HLN-to-Dyson equivalence**: `R_p(z) ~ T_p(z)` for EVERY
`z : ℂ` with `0 < z.im` (not restricted to `hlnContractDomain`). -/
theorem isDiagEquiv_hlnDiagResolvent_dysonRightSol_of_im_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ} (hz : 0 < z.im) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)
    IsDiagEquiv P p (fun k ω ↦ hlnDiagResolvent (γ k) (X k ω) z)
      (fun k _ ↦ dysonRightSol (γ k) z) :=
  (isDiagEquiv_hlnDiagResolvent_of_im_pos hsched hn_mono hγ hZ hz).symm.trans
    (isDiagEquiv_dysonRightSol hsched hn_mono hγ hZ
      (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'))

end MainDeterministicEquivalences

section EmpiricalStieltjesConvergence

private lemma resolventTransform_real_eq_integral_local (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ z = ∫ w : ℝ, ((w : ℂ) - z)⁻¹ ∂μ := by
  rw [resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- **Cut-plane spectral-measure resolvent identity for positive-semidefinite real matrices**:
for any `0 < m`, `M : Matrix (Fin m) (Fin m) ℝ` with `M.PosSemidef`, and ANY
`z ∈ TauCeti.extNonnegReals`,
`resolventTransform (M.spectralMeasure hM.isHermitian) z = m⁻¹ Tr[(M_ℂ - z I)⁻¹]`. -/
theorem resolventTransform_spectralMeasure_posSemidef_real {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    resolventTransform
        (@Matrix.spectralMeasure (Fin m) ℝ _ _ _ ⟨⟨0, hm⟩⟩ M hM.isHermitian : Measure ℝ) z =
      ((m : ℂ)⁻¹) * (M.map Complex.ofReal - z • 1)⁻¹.trace := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let hH := hM.isHermitian
  let U : Matrix (Fin m) (Fin m) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
  have hU_mul : U * Uᴴ = 1 := by
    have h1 : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have h2 : Uᴴ = ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ).map Complex.ofReal := by
      ext i j; simp [U]
    rw [h2]
    ext i j
    simpa [U, Matrix.mul_apply, Complex.ofReal_sum, Matrix.one_apply,
      apply_ite Complex.ofReal] using
      congrArg (fun N : Matrix (Fin m) (Fin m) ℝ ↦ (N i j : ℂ)) h1
  have hU_star : Uᴴ * U = 1 := by
    have h1 : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have h2 : Uᴴ = ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ).map Complex.ofReal := by
      ext i j; simp [U]
    rw [h2]
    ext i j
    simpa [U, Matrix.mul_apply, Complex.ofReal_sum, Matrix.one_apply,
      apply_ite Complex.ofReal] using
      congrArg (fun N : Matrix (Fin m) (Fin m) ℝ ↦ (N i j : ℂ)) h1
  let d : Fin m → ℂ := fun i ↦ (hH.eigenvalues i : ℂ) - z
  have hd_ne (i : Fin m) : d i ≠ 0 := by
    have hpos := Complex.nonnegDist_pos hz
    exact norm_pos_iff.mp
      (hpos.trans_le (Complex.nonnegDist_le_norm_ofReal_sub (hM.eigenvalues_nonneg i) z))
  have hspec : M.map Complex.ofReal =
      U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have h1 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    have hU_adj : Uᴴ = (star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)).map
        Complex.ofReal := by
      ext i j; simp [U]
    rw [hU_adj]
    ext i j
    simpa [U, Matrix.mul_apply, Complex.ofReal_sum, RCLike.ofReal_real_eq_id,
      Matrix.diagonal_apply, apply_ite Complex.ofReal] using
      congrArg (fun N : Matrix (Fin m) (Fin m) ℝ ↦ (N i j : ℂ)) h1
  have hfact : M.map Complex.ofReal - z • 1 = U * Matrix.diagonal d * Uᴴ := by
    rw [hspec]
    have hone : (z • (1 : Matrix (Fin m) (Fin m) ℂ)) =
        U * Matrix.diagonal (fun _ : Fin m ↦ z) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [d, hij]
  let invM : Matrix (Fin m) (Fin m) ℂ := U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ
  have hinv_left : invM * (M.map Complex.ofReal - z • 1) = 1 := by
    rw [hfact]
    calc U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ * (U * Matrix.diagonal d * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * Uᴴ := by
          rw [hU_star, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j <;> simp [hij, hd_ne, Matrix.one_apply]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hinv : (M.map Complex.ofReal - z • 1)⁻¹ = invM := Matrix.inv_eq_left_inv hinv_left
  have htr : (M.map Complex.ofReal - z • 1)⁻¹.trace =
      ∑ i : Fin m, ((hH.eigenvalues i : ℂ) - z)⁻¹ := by
    rw [hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_star, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [resolventTransform_real_eq_integral_local, Matrix.integral_spectralMeasure M hH,
    htr, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma sampleGramRight_ofReal_eq {n p : ℕ} (Xreal : Matrix (Fin n) (Fin p) ℝ) :
    ((n : ℝ)⁻¹ • (Xrealᵀ * Xreal)).map Complex.ofReal =
      Matrix.sampleGramRight (Xreal.map Complex.ofReal) := by
  rw [Matrix.sampleGramRight_def]
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma sampleGramLeft_ofReal_eq {n p : ℕ} (Xreal : Matrix (Fin n) (Fin p) ℝ) :
    ((n : ℝ)⁻¹ • (Xreal * Xrealᵀ)).map Complex.ofReal =
      Matrix.sampleGramLeft (Xreal.map Complex.ofReal) := by
  rw [Matrix.sampleGramLeft_def]
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

/-- **Feature-space empirical Stieltjes convergence across `ℂ \ [0, ∞)`**: for every
`z ∈ TauCeti.extNonnegReals`, almost surely
`g_{μ̂_{X_kᵀ X_k / n_k}}(z) - (p k)⁻¹ Tr[T_p(z)] → 0`. -/
theorem ae_tendsto_resolventTransform_gramRightRes_sub_dysonRightSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    let Xreal : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ :=
      fun k ω ↦ Matrix.of fun i j ↦ γ k i j * Z k ω i j
    let hS_psd : ∀ k ω, ((n k : ℝ)⁻¹ • ((Xreal k ω)ᵀ * Xreal k ω)).PosSemidef := fun k ω ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (Xreal k ω)]
      exact (Matrix.posSemidef_conjTranspose_mul_self (Xreal k ω)).smul (by positivity)
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      resolventTransform (@Matrix.spectralMeasure (Fin (p k)) ℝ _ _ _
        ⟨⟨0, hsched.featureDim_pos k⟩⟩
        ((n k : ℝ)⁻¹ • ((Xreal k ω)ᵀ * Xreal k ω)) (hS_psd k ω).isHermitian : Measure ℝ) z -
        (p k : ℂ)⁻¹ * (dysonRightSol (γ k) z).trace) atTop (𝓝 0) := by
  intro Xreal hS_psd
  have heq_X (k : ℕ) (ω : Ω) : (Xreal k ω).map Complex.ofReal =
      Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal) := by
    ext i j; simp [Xreal]
  have h1 := isDiagEquiv_dysonRightSol hsched hn_mono hγ hZ hz
    (fun k ↦ (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))
    ⟨1, zero_lt_one, fun _ j ↦ by simp⟩
  filter_upwards [h1] with ω hω
  refine hω.congr fun k ↦ ?_
  have _ : Nonempty (Fin (p k)) := ⟨⟨0, hsched.featureDim_pos k⟩⟩
  have hres := resolventTransform_spectralMeasure_posSemidef_real (hsched.featureDim_pos k)
    (hS_psd k ω) hz
  rw [sampleGramRight_ofReal_eq, heq_X k ω, ← Matrix.gramRightRes_def] at hres
  have hone : ((1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).map Complex.ofReal) = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rw [hres, hone, Matrix.mul_one, Matrix.trace_sub,
    show (Matrix.diagonal (Matrix.gramRightRes (Matrix.varianceProfileMul (γ k)
      ((Z k ω).map Complex.ofReal)) z).diag).trace =
      (Matrix.gramRightRes (Matrix.varianceProfileMul (γ k)
        ((Z k ω).map Complex.ofReal)) z).trace from by
      simp [Matrix.trace], mul_sub]

/-- **Sample-space companion Stieltjes convergence across `ℂ \ [0, ∞)`**: for every
`z ∈ TauCeti.extNonnegReals`, almost surely
`g_{μ̃_{X_k X_kᵀ / n_k}}(z) - (n k)⁻¹ Tr[T̃_n(z)] → 0`, deduced directly from feature-space
convergence by exact trace duality. -/
theorem ae_tendsto_resolventTransform_gramLeftRes_sub_dysonLeftSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c : ℝ}
    (hsched : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {γ : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ} {γMax : ℝ}
    (hγ : ∀ k (i : Fin (n k)) (j : Fin (p k)), |γ k i j| ≤ γMax)
    {Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ} {M₄ : ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    let Xreal : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ :=
      fun k ω ↦ Matrix.of fun i j ↦ γ k i j * Z k ω i j
    let hS_psd : ∀ k ω, ((n k : ℝ)⁻¹ • (Xreal k ω * (Xreal k ω)ᵀ)).PosSemidef := fun k ω ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (Xreal k ω)]
      exact (Matrix.posSemidef_self_mul_conjTranspose (Xreal k ω)).smul (by positivity)
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      resolventTransform (@Matrix.spectralMeasure (Fin (n k)) ℝ _ _ _
        ⟨⟨0, hsched.sampleSize_pos k⟩⟩
        ((n k : ℝ)⁻¹ • (Xreal k ω * (Xreal k ω)ᵀ)) (hS_psd k ω).isHermitian : Measure ℝ) z -
        (n k : ℂ)⁻¹ * (dysonLeftSol (γ k) z).trace) atTop (𝓝 0) := by
  intro Xreal hS_psd
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by simp [h0] at hz
  have heq_X (k : ℕ) (ω : Ω) : (Xreal k ω).map Complex.ofReal =
      Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal) := by
    ext i j; simp [Xreal]
  have hR := ae_tendsto_resolventTransform_gramRightRes_sub_dysonRightSol hsched hn_mono hγ hZ hz
  have hrat : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ))) atTop (𝓝 (c : ℂ)) := by
    simpa only [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto c).comp hsched.tendsto_aspectRatio
  filter_upwards [hR] with ω hω
  have hprod : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ)) *
      (resolventTransform (@Matrix.spectralMeasure (Fin (p k)) ℝ _ _ _
        ⟨⟨0, hsched.featureDim_pos k⟩⟩
        ((n k : ℝ)⁻¹ • ((Xreal k ω)ᵀ * Xreal k ω))
        (by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact
          (Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity) :
          ((n k : ℝ)⁻¹ • ((Xreal k ω)ᵀ * Xreal k ω)).PosSemidef).isHermitian : Measure ℝ) z -
        (p k : ℂ)⁻¹ * (dysonRightSol (γ k) z).trace)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrat.mul hω
  refine hprod.congr fun k ↦ ?_
  have _ : Nonempty (Fin (n k)) := ⟨⟨0, hsched.sampleSize_pos k⟩⟩
  have _ : Nonempty (Fin (p k)) := ⟨⟨0, hsched.featureDim_pos k⟩⟩
  have hresL := resolventTransform_spectralMeasure_posSemidef_real (hsched.sampleSize_pos k)
    (hS_psd k ω) hz
  rw [sampleGramLeft_ofReal_eq, heq_X k ω, ← Matrix.gramLeftRes_def] at hresL
  have hresR := resolventTransform_spectralMeasure_posSemidef_real (hsched.featureDim_pos k)
    (by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact
      (Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity) :
      ((n k : ℝ)⁻¹ • ((Xreal k ω)ᵀ * Xreal k ω)).PosSemidef) hz
  rw [sampleGramRight_ofReal_eq, heq_X k ω, ← Matrix.gramRightRes_def] at hresR
  have hdualQ := Matrix.neg_mul_trace_gramLeftRes_sub_gramRightRes
    (Matrix.varianceProfileMul (γ k) ((Z k ω).map Complex.ofReal)) hz
  have hdualT := neg_mul_trace_dysonLeftSol_sub_dysonRightSol (γ k) hz
  have htr_eq : (Matrix.gramLeftRes (Matrix.varianceProfileMul (γ k)
        ((Z k ω).map Complex.ofReal)) z).trace - (dysonLeftSol (γ k) z).trace =
      (Matrix.gramRightRes (Matrix.varianceProfileMul (γ k)
        ((Z k ω).map Complex.ofReal)) z).trace - (dysonRightSol (γ k) z).trace := by
    apply mul_left_cancel₀ hz0
    linear_combination hdualQ - hdualT
  have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hsched.featureDim_pos k).ne'
  rw [hresL, hresR, ← mul_sub, ← mul_sub, htr_eq]
  field_simp [hp0]

end EmpiricalStieltjesConvergence

section Benchmarks

/-- **Zero-profile benchmark for `IsDiagEquiv`**: when `γ k = 0`,
`Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag` and `dysonRightSol 0 z` agree identically,
hence are diagonally equivalent on `TauCeti.extNonnegReals`. -/
theorem isDiagEquiv_zero_profile_dysonRightSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p n : ℕ → ℕ) (Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (0 : Matrix (Fin (n k)) (Fin (p k)) ℝ)
        ((Z k ω).map Complex.ofReal)
    IsDiagEquiv P p (fun k ω ↦ Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag)
      (fun k _ ↦ dysonRightSol (0 : Matrix (Fin (n k)) (Fin (p k)) ℝ) z) := by
  intro X U _
  refine ae_of_all P fun ω ↦ ?_
  have heq (k : ℕ) : Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag =
      dysonRightSol (0 : Matrix (Fin (n k)) (Fin (p k)) ℝ) z := by
    rw [gramRightRes_zero_profile_eq_dysonRightSol ((Z k ω).map Complex.ofReal) hz,
      dysonRightSol_def, Matrix.diag_diagonal]
  simp_rw [heq, sub_self, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  exact tendsto_const_nhds

/-- **Rademacher Marchenko--Pastur benchmark for `IsDiagEquiv`**: for `n k = k + 2`,
`p k = 2 * (k + 2)`, all-ones variance profile, and `rademacherMatrixSlice`, the diagonal of
`gramRightRes` is diagonally equivalent to `resolventTransform (marchenkoPasturMeasure 2) z • 1`
across all `z ∈ TauCeti.extNonnegReals`. -/
theorem rademacher_isDiagEquiv_marchenkoPastur {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    let p : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let n : ℕ → ℕ := fun k ↦ k + 2
    let X : ∀ k, RademacherArraySpace → Matrix (Fin (n k)) (Fin (p k)) ℂ :=
      fun k ω ↦ Matrix.varianceProfileMul (Matrix.of fun _ _ ↦ (1 : ℝ))
        ((rademacherMatrixSlice k (n k) (p k) ω).map Complex.ofReal)
    IsDiagEquiv rademacherArrayMeasure p
      (fun k ω ↦ Matrix.diagonal (Matrix.gramRightRes (X k ω) z).diag)
      (fun k _ ↦ resolventTransform (marchenkoPasturMeasure 2) z •
        (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ)) := by
  intro p n X
  have hk_div (k : ℕ) : (p k : ℝ) / (n k : ℝ) = 2 := by
    have hk0 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [p, n, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk0]
  have hsched : IsMarchenkoPasturSchedule p n 2 := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨fun k ↦ by dsimp [p]; omega, fun k ↦ by dsimp [n]; omega,
      tendsto_add_atTop_nat 2, by norm_num, by simp_rw [hk_div]; exact tendsto_const_nhds⟩
  have hn_mono : StrictMono n := fun a b hab ↦ Nat.add_lt_add_right hab 2
  have hD := isDiagEquiv_dysonRightSol hsched hn_mono (γ := fun k ↦ Matrix.of fun _ _ ↦ (1 : ℝ))
    (γMax := 1) (fun _ _ _ ↦ by norm_num)
    (fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice k (n k) (p k)) hz
  refine fun U hU ↦ (hD U hU).mono fun ω hω ↦ hω.congr fun k ↦ ?_
  have hdyson : dysonRightSol (Matrix.of fun (_ : Fin (n k)) (_ : Fin (p k)) ↦ (1 : ℝ)) z =
      resolventTransform (marchenkoPasturMeasure 2) z •
        (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) := by
    rw [dysonRightSol_def]
    ext i j; by_cases hij : i = j
    · subst hij
      simpa [hk_div k] using dysonRightEntry_eq_resolventTransform_marchenkoPastur
        (Matrix.of fun (_ : Fin (n k)) (_ : Fin (p k)) ↦ (1 : ℝ)) (hsched.sampleSize_pos k)
        (hsched.featureDim_pos k) (fun _ ↦ by simp [div_eq_inv_mul])
        (fun _ ↦ by simp [(hsched.sampleSize_pos k).ne'])
        hz i
    · simp [hij]
  dsimp only
  rw [hdyson]

end Benchmarks

end ProbabilityTheory
