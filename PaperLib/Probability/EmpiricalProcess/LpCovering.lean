module

public import PaperLib.Probability.Concentration.SubGammaMax
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.UniformEntropy

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Maximal Bernstein Expectation Inequalities and $L^p(P)$ Covering Extensions

This module establishes the finite maximal Bernstein expectation inequality for normalized
empirical processes over bounded $L^2(P) \cap L^\infty(P)$ function families (via Pisier's
sub-gamma maximal inequality from `PaperLib.Probability.Concentration.SubGammaMax`), together
with extension lemmas for the canonical $L^p(P)$ metric nets (`IsLpNet`) and covering numbers
(`lpCoveringNumber`) from `PaperLib.Probability.EmpiricalProcess.UniformEntropy`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbabilityTheory.integrable_sup'_abs_empiricalProcessOfFintype`,
  `ProbabilityTheory.max_abs_empiricalProcess_expectation_le_bernstein`:
  integrability and finite maximal Bernstein expectation bound for empirical processes.
- `ProbabilityTheory.IsLpNet.mono_exponent`, `ProbabilityTheory.IsSupNet.isLpNet`,
  `ProbabilityTheory.lpCoveringNumber_mono_exponent`,
  `ProbabilityTheory.lpCoveringNumber_image_le_coveringNumber_of_lipschitz`,
  `ProbabilityTheory.exists_isLpNet_card_le_of_lpCoveringNumber_le`,
  `ProbabilityTheory.lpCoveringNumber_le_ofReal_exp_iff`:
  exponent monotonicity, uniform-net transfer, Lipschitz transfer, finite net extraction, and
  logarithmic characterization for `lpCoveringNumber`.

Following A. W. van der Vaart and J. A. Wellner (2023),
*Weak Convergence and Empirical Processes*, 2nd ed., Springer, and E. Giné and R. Nickl (2016),
*Mathematical Foundations of Infinite-Dimensional Statistical Models*, Cambridge Univ. Press:
- `\label{thm:ep-maximal-bernstein}`: `integrable_sup'_abs_empiricalProcessOfFintype`,
  `max_abs_empiricalProcess_expectation_le_bernstein`.
- `\label{lem:ep-lp-covering-api}`: `IsLpNet.mono_exponent` through
  `lpCoveringNumber_le_ofReal_exp_iff`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Finite Maximal Bernstein Expectation Bound -/

section BernsteinMaximal

private def truncRep {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) (M : ℝ) (x : S) : ℝ :=
  if |hf.mk f x| ≤ M then hf.mk f x else 0

private lemma measurable_truncRep {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) (M : ℝ) : Measurable (truncRep hf M) :=
  Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hf.measurable_mk) measurable_const)
    hf.measurable_mk measurable_const

private lemma abs_truncRep_le {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) {M : ℝ} (hM : 0 ≤ M) (x : S) : |truncRep hf M x| ≤ M := by
  dsimp [truncRep]; split_ifs with h
  · exact h
  · rw [abs_zero]; exact hM

private lemma truncRep_ae_eq {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) {M : ℝ} (hbdd : ∀ᵐ x ∂P, |f x| ≤ M) :
    truncRep hf M =ᵐ[P] f := by
  filter_upwards [hf.ae_eq_mk, hbdd] with x hmk hb
  have hb' : |hf.mk f x| ≤ M := hmk ▸ hb; simp [truncRep, hb', hmk]

private lemma hasTwoSidedSubGammaMGF_empiricalProcess_truncRep {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hvar : ∫ x, (f x) ^ 2 ∂P ≤ σ ^ 2) (hbdd : ∀ᵐ x ∂P, |f x| ≤ M) :
    HasTwoSidedSubGammaMGF (fun ω : Fin m → S ↦ empiricalProcessOfFintype P ω (truncRep hf M))
      (Real.toNNReal σ ^ 2) (2 * Real.toNNReal M / (3 * Real.toNNReal √(m : ℝ)))
      (Measure.pi fun _ : Fin m ↦ P) := by
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  set f₀ : S → ℝ := truncRep hf M
  have hf₀_meas : Measurable f₀ := measurable_truncRep hf M
  have hf₀_ae : f₀ =ᵐ[P] f := truncRep_ae_eq hf hbdd
  have hf₀_int : Integrable f₀ P := Integrable.of_bound hf₀_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_truncRep_le hf hM x))
  set μf : ℝ := ∫ y, f₀ y ∂P
  have hμf_abs : |μf| ≤ M :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm f₀)).trans
      ((integral_mono hf₀_int.abs (integrable_const M)
        fun x ↦ (Real.norm_eq_abs _).trans_le (abs_truncRep_le hf hM x)).trans_eq (by simp))
  set g : S → ℝ := fun x ↦ f₀ x - μf
  have hg_meas : Measurable g := hf₀_meas.sub measurable_const
  have hg_abs : ∀ x, |g x| ≤ 2 * M := fun x ↦ by
    linarith [abs_sub (f₀ x) μf, abs_truncRep_le hf hM x]
  have hg_mean : ∫ x, g x ∂P = 0 := by
    dsimp only [g]
    rw [integral_sub hf₀_int (integrable_const μf), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hf₀_L2 : MemLp f₀ 2 P := MemLp.of_bound hf₀_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_truncRep_le hf hM x))
  have hg_sq : ∫ x, (g x) ^ 2 ∂P ≤ σ ^ 2 := by
    have hsplit : ∫ x, (g x) ^ 2 ∂P = ∫ x, (f₀ x) ^ 2 ∂P - μf ^ 2 := by
      have h1 : Integrable (fun x ↦ f₀ x ^ 2 - 2 * μf * f₀ x) P :=
        hf₀_L2.integrable_sq.sub (hf₀_int.const_mul (2 * μf))
      have hexp : (fun x ↦ (g x) ^ 2) = fun x ↦ (f₀ x ^ 2 - 2 * μf * f₀ x) + μf ^ 2 := by
        ext x; dsimp [g]; ring
      rw [hexp, integral_add h1 (integrable_const (μf ^ 2)),
        integral_sub hf₀_L2.integrable_sq (hf₀_int.const_mul (2 * μf)), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
    have hf₀_sq_eq : ∫ x, (f₀ x) ^ 2 ∂P = ∫ x, (f x) ^ 2 ∂P :=
      integral_congr_ae (hf₀_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
    nlinarith [sq_nonneg μf]
  let Z : Fin m → (Fin m → S) → ℝ := fun i ω ↦ g (ω i)
  have hindep : iIndepFun Z μ :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ P) (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ g)
      fun _ ↦ hg_meas
  let b : ℝ≥0 := 2 * Real.toNNReal M
  have hZ_sg : ∀ i : Fin m, HasTwoSidedSubGammaMGF (Z i) (Real.toNNReal σ ^ 2) (b / 3) μ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) μ P :=
      measurePreserving_eval (fun _ : Fin m ↦ P) i
    have hmean_i : μ[Z i] = 0 := by
      have heq : (∫ ω, g (ω i) ∂μ) = ∫ x, g x ∂P := by
        rw [← hmp.map_eq,
          integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable]
      simpa [Z, hg_mean] using heq
    have hsq_i : ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σ ^ 2 := by
      have heq : (∫ ω, (g (ω i)) ^ 2 ∂μ) = ∫ x, (g x) ^ 2 ∂P := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          (hg_meas.pow_const 2).aestronglyMeasurable]
      exact (by simpa [Z] using heq : ∫ ω, (Z i ω) ^ 2 ∂μ = ∫ x, (g x) ^ 2 ∂P).trans_le hg_sq
    refine (hasTwoSidedSubGammaMGF_of_ae_abs_le (b := b)
      (hg_meas.comp (measurable_pi_apply i)).aemeasurable hmean_i
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Z, b, Real.coe_toNNReal M hM] using hg_abs (ω i))).mono ?_ le_rfl
    exact Real.toNNReal_le_iff_le_coe.mpr (by simpa [Real.coe_toNNReal σ hσ] using hsq_i)
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    fun i _ ↦ hZ_sg i
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hmul_sg := hsum_sg.const_mul ((√(m : ℝ))⁻¹)
  have heq_proc : ∀ ω : Fin m → S,
      (√(m : ℝ))⁻¹ * (∑ i : Fin m, Z i ω) = empiricalProcessOfFintype P ω f₀ := fun ω ↦ by
    rw [empiricalProcessOfFintype_def, empiricalExpectation_def, Fintype.card_fin]
    have hsum_sub : ∑ i : Fin m, Z i ω = (∑ i : Fin m, f₀ (ω i)) - (m : ℝ) * μf := by
      simp [Z, g, Finset.sum_sub_distrib]
    rw [hsum_sub, show (m : ℝ)⁻¹ = (√(m : ℝ))⁻¹ * (√(m : ℝ))⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt hm_pos.le]]
    have hsq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    dsimp [μf]; field_simp [hsqrt_pos.ne']; rw [hsq]
  refine (hmul_sg.congr (Filter.Eventually.of_forall heq_proc)).mono ?_ ?_
  · rw [← NNReal.coe_le_coe]
    have hn : ‖(√(m : ℝ))⁻¹‖ = (√(m : ℝ))⁻¹ := abs_of_pos (inv_pos.mpr hsqrt_pos)
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, hn, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Real.coe_toNNReal σ hσ, NNReal.coe_natCast]
    rw [inv_pow, Real.sq_sqrt hm_pos.le]; exact le_of_eq (by field_simp [hm_pos.ne'])
  · rw [← NNReal.coe_le_coe]
    have hn : ‖(√(m : ℝ))⁻¹‖ = (√(m : ℝ))⁻¹ := abs_of_pos (inv_pos.mpr hsqrt_pos)
    rw [Finset.sup_const ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (b / 3)]
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, hn, b,
      Real.coe_toNNReal M hM, Real.coe_toNNReal _ hsqrt_pos.le]
    exact le_of_eq (by field_simp [hsqrt_pos.ne'])

private lemma sup'_empiricalProcess_ae_eq_truncRep {S ι : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} {J : Finset ι} (hJ : J.Nonempty)
    {h : ι → S → ℝ} (hmeas : ∀ j ∈ J, AEStronglyMeasurable (h j) P) {M : ℝ}
    (hbdd : ∀ j ∈ J, ∀ᵐ x ∂P, |h j x| ≤ M) :
    (fun ω : Fin m → S ↦ J.sup' hJ (fun j ↦ |empiricalProcessOfFintype P ω (h j)|)) =ᵐ[
      Measure.pi fun _ : Fin m ↦ P]
    fun ω ↦ J.attach.sup' (Finset.attach_nonempty_iff.mpr hJ)
      (fun j ↦ |empiricalProcessOfFintype P ω (truncRep (hmeas j.1 j.2) M)|) := by
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  have hae_coord : ∀ j (hj : j ∈ J), ∀ i : Fin m,
      ∀ᵐ ω ∂μ, truncRep (hmeas j hj) M (ω i) = h j (ω i) := fun j hj i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ P) i
    let f₀ := truncRep (hmeas j hj) M
    have h : f₀ =ᵐ[P] h j := truncRep_ae_eq (hmeas j hj) (hbdd j hj)
    rw [← hmp.map_eq] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hae_all : ∀ᵐ ω ∂μ, ∀ j ∈ (J : Set ι), ∀ i : Fin m,
      ∀ (hj : j ∈ J), truncRep (hmeas j hj) M (ω i) = h j (ω i) := by
    rw [ae_ball_iff (Finset.countable_toSet J)]; intro j hj
    rw [ae_all_iff]; intro i
    exact (hae_coord j hj i).mono fun _ hω _ ↦ hω
  filter_upwards [hae_all] with ω hω
  refine le_antisymm (Finset.sup'_le hJ _ fun j hj ↦ ?_)
    (Finset.sup'_le (Finset.attach_nonempty_iff.mpr hJ) _ fun k _ ↦ ?_)
  · have heq : empiricalProcessOfFintype P ω (h j) =
        empiricalProcessOfFintype P ω (truncRep (hmeas j hj) M) := by
      rw [empiricalProcessOfFintype_def, empiricalProcessOfFintype_def,
        empiricalExpectation_def, empiricalExpectation_def,
        integral_congr_ae (truncRep_ae_eq (hmeas j hj) (hbdd j hj)),
        Finset.sum_congr rfl fun i _ ↦ (hω j hj i hj).symm]
    rw [heq]
    exact Finset.le_sup'
      (fun k : {x // x ∈ J} ↦ |empiricalProcessOfFintype P ω (truncRep (hmeas k.1 k.2) M)|)
      (Finset.mem_attach J ⟨j, hj⟩)
  · have heq : empiricalProcessOfFintype P ω (truncRep (hmeas k.1 k.2) M) =
        empiricalProcessOfFintype P ω (h k.1) := by
      rw [empiricalProcessOfFintype_def, empiricalProcessOfFintype_def,
        empiricalExpectation_def, empiricalExpectation_def,
        integral_congr_ae (truncRep_ae_eq (hmeas k.1 k.2) (hbdd k.1 k.2)),
        Finset.sum_congr rfl fun i _ ↦ hω k.1 k.2 i k.2]
    rw [heq]
    exact Finset.le_sup' (fun m ↦ |empiricalProcessOfFintype P ω (h m)|) k.2

/-- Finite supremum of `|empiricalProcessOfFintype P ω (h j)|` over `j ∈ J` is integrable under
`Measure.pi (fun _ : Fin m ↦ P)` whenever each `h j` is `AEStronglyMeasurable` and `P`-essentially
bounded. -/
theorem integrable_sup'_abs_empiricalProcessOfFintype {S ι : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {J : Finset ι}
    (hJ : J.Nonempty) {h : ι → S → ℝ} (hmeas : ∀ j ∈ J, AEStronglyMeasurable (h j) P)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ j ∈ J, ∀ᵐ x ∂P, |h j x| ≤ M) :
    Integrable (fun ω ↦ J.sup' hJ (fun j ↦ |empiricalProcessOfFintype P ω (h j)|))
      (Measure.pi fun _ : Fin m ↦ P) := by
  have hvar : ∀ j ∈ J, ∫ x, (h j x) ^ 2 ∂P ≤ M ^ 2 := fun j hj ↦ by
    have hL2 : MemLp (h j) 2 P := MemLp.of_bound (hmeas j hj) M
      ((hbdd j hj).mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx)
    exact (integral_mono_ae hL2.integrable_sq (integrable_const _)
      ((hbdd j hj).mono fun _ hx ↦ sq_le_sq.mpr (by rwa [abs_of_nonneg hM]))).trans_eq (by simp)
  let Z : {j // j ∈ J} → (Fin m → S) → ℝ := fun j ω ↦
    empiricalProcessOfFintype P ω (truncRep (hmeas j.1 j.2) M)
  have hZ_sg : ∀ j ∈ J.attach, HasTwoSidedSubGammaMGF (Z j) (Real.toNNReal M ^ 2)
      (2 * Real.toNNReal M / (3 * Real.toNNReal √(m : ℝ)))
      (Measure.pi fun _ : Fin m ↦ P) := fun j _ ↦
    hasTwoSidedSubGammaMGF_empiricalProcess_truncRep P hm (hmeas j.1 j.2)
      hM hM (hvar j.1 j.2) (hbdd j.1 j.2)
  exact (HasTwoSidedSubGammaMGF.integrable_sup'_abs
    (Finset.attach_nonempty_iff.mpr hJ) hZ_sg).congr
    (sup'_empiricalProcess_ae_eq_truncRep P hJ hmeas hbdd).symm

/-- **Finite Maximal Bernstein Expectation Bound**: for a nonempty finite family `(h j)_{j ∈ J}` on
a probability space `(S, P)` satisfying `∫ (h j)^2 dP ≤ σ^2` and `|h j| ≤ M` `P`-almost everywhere,
the expected maximum of the normalized empirical process over `m ≥ 1` i.i.d. draws satisfies
`𝔼[max_{j ∈ J} |𝔾_m(h_j)|] ≤ 2 * (σ * √(log (1 + |J|)) + (M / √m) * log (1 + |J|))`. -/
theorem max_abs_empiricalProcess_expectation_le_bernstein {S ι : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {J : Finset ι}
    (hJ : J.Nonempty) {h : ι → S → ℝ} (hmeas : ∀ j ∈ J, AEStronglyMeasurable (h j) P)
    {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) (hvar : ∀ j ∈ J, ∫ x, (h j x) ^ 2 ∂P ≤ σ ^ 2)
    (hbdd : ∀ j ∈ J, ∀ᵐ x ∂P, |h j x| ≤ M) :
    ∫ ω, J.sup' hJ (fun j ↦ |empiricalProcessOfFintype P ω (h j)|)
        ∂Measure.pi (fun _ : Fin m ↦ P) ≤
      2 * (σ * √(Real.log (1 + (J.card : ℝ))) +
        (M / √(m : ℝ)) * Real.log (1 + (J.card : ℝ))) := by
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  let Z : {j // j ∈ J} → (Fin m → S) → ℝ := fun j ω ↦
    empiricalProcessOfFintype P ω (truncRep (hmeas j.1 j.2) M)
  have hZ_sg : ∀ j ∈ J.attach, HasTwoSidedSubGammaMGF (Z j) (Real.toNNReal σ ^ 2)
      (2 * Real.toNNReal M / (3 * Real.toNNReal √(m : ℝ))) μ := fun j _ ↦
    hasTwoSidedSubGammaMGF_empiricalProcess_truncRep P hm (hmeas j.1 j.2)
      hσ hM (hvar j.1 j.2) (hbdd j.1 j.2)
  rw [integral_congr_ae (sup'_empiricalProcess_ae_eq_truncRep P hJ hmeas hbdd)]
  have hpisier := HasTwoSidedSubGammaMGF.integral_sup'_abs_le
    (Finset.attach_nonempty_iff.mpr hJ) hZ_sg
  rw [Finset.card_attach] at hpisier
  have hN1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have hlog_le : Real.log (2 * (J.card : ℝ)) ≤ 2 * Real.log (1 + (J.card : ℝ)) :=
    (Real.log_le_log (by positivity)
      (by nlinarith : 2 * (J.card : ℝ) ≤ (1 + (J.card : ℝ)) ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hlog1_nn : 0 ≤ Real.log (1 + (J.card : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  refine hpisier.trans ?_
  have hterm1 : √(2 * ((Real.toNNReal σ ^ 2 : ℝ≥0) : ℝ) * Real.log (2 * (J.card : ℝ))) ≤
      2 * σ * √(Real.log (1 + (J.card : ℝ))) := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    rw [NNReal.coe_pow, Real.coe_toNNReal σ hσ, mul_pow, Real.sq_sqrt hlog1_nn]
    nlinarith [sq_nonneg σ]
  have hterm2 : ((2 * Real.toNNReal M / (3 * Real.toNNReal √(m : ℝ)) : ℝ≥0) : ℝ) *
      Real.log (2 * (J.card : ℝ)) ≤ 2 * ((M / √(m : ℝ)) * Real.log (1 + (J.card : ℝ))) := by
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_ofNat,
      Real.coe_toNNReal M hM, Real.coe_toNNReal _ hsqrt_pos.le]
    have hdiv_nn : 0 ≤ M / √(m : ℝ) := div_nonneg hM hsqrt_pos.le
    calc 2 * M / (3 * √(m : ℝ)) * Real.log (2 * (J.card : ℝ))
        = (2 / 3) * (M / √(m : ℝ)) * Real.log (2 * (J.card : ℝ)) := by ring
      _ ≤ (2 / 3) * (M / √(m : ℝ)) * (2 * Real.log (1 + (J.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ 2 * ((M / √(m : ℝ)) * Real.log (1 + (J.card : ℝ))) := by nlinarith
  linarith

end BernsteinMaximal

/-! ### 2. $L^p(P)$ Metric Net and Covering-Number Extensions -/

section LpCovering

/-- On a probability space, an $L^q(P)$ `δ`-net is an $L^p(P)$ `δ`-net whenever `p ≤ q`. -/
theorem IsLpNet.mono_exponent {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {p q : ℝ≥0∞} {δ : ℝ} {𝒢 : Set (S → ℝ)} {𝒩 : Finset (S → ℝ)}
    (h : IsLpNet P q δ 𝒢 𝒩) (hpq : p ≤ q) : IsLpNet P p δ 𝒢 𝒩 :=
  isLpNet_iff.mpr fun f hf ↦ let ⟨g, hg, hd⟩ := isLpNet_iff.mp h f hf
    ⟨g, hg, (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans hd⟩

/-- On a probability space, any `Ω`-uniform `δ`-net on a `P`-conull set `Ω` (`P Ωᶜ = 0`) consisting
of `AEStronglyMeasurable` functions is an $L^p(P)$ `δ`-net for every `p : ℝ≥0∞`. -/
theorem IsSupNet.isLpNet {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    (p : ℝ≥0∞) {Ω : Set S} (hΩ : P Ωᶜ = 0) {δ : ℝ} {𝒢 : Set (S → ℝ)} {𝒩 : Finset (S → ℝ)}
    (h𝒢 : ∀ f ∈ 𝒢, AEStronglyMeasurable f P) (h𝒩 : ∀ g ∈ 𝒩, AEStronglyMeasurable g P)
    (h : IsSupNet Ω δ 𝒢 𝒩) : IsLpNet P p δ 𝒢 𝒩 := by
  refine IsLpNet.mono_exponent (q := ⊤) (isLpNet_iff.mpr fun f hf ↦ ?_) le_top
  obtain ⟨g, hg, hbd⟩ := h f hf
  refine ⟨g, hg, ?_⟩
  rw [eLpNorm_exponent_top ((h𝒢 f hf).sub (h𝒩 g hg))]
  refine eLpNormEssSup_le_of_ae_bound ?_
  have hΩ_ae : ∀ᵐ x ∂P, x ∈ Ω := by rw [ae_iff]; exact hΩ
  filter_upwards [hΩ_ae] with x hx
  exact (Real.norm_eq_abs _).trans_le (hbd x hx)

/-- On a probability space, `lpCoveringNumber P p δ 𝒢 ≤ lpCoveringNumber P q δ 𝒢` whenever
`p ≤ q`. -/
theorem lpCoveringNumber_mono_exponent {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {p q : ℝ≥0∞} (hpq : p ≤ q) (δ : ℝ) (𝒢 : Set (S → ℝ)) :
    lpCoveringNumber P p δ 𝒢 ≤ lpCoveringNumber P q δ 𝒢 := by
  rw [lpCoveringNumber_def P q δ 𝒢]
  exact le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_exponent hpq).lpCoveringNumber_le_card

/-- Lipschitz transfer from metric covering numbers on `Θ` to
`lpCoveringNumber P p (L * r) (Φ '' K)`. -/
theorem lpCoveringNumber_image_le_coveringNumber_of_lipschitz {S Θ : Type*}
    [MeasurableSpace S] [PseudoMetricSpace Θ] (P : Measure S) (p : ℝ≥0∞) {K : Set Θ}
    {Φ : Θ → S → ℝ} {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hlip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K,
      eLpNorm (Φ θ₁ - Φ θ₂) p P ≤ ENNReal.ofReal (L * dist θ₁ θ₂)) :
    lpCoveringNumber P p (L * r) (Φ '' K) ≤ Metric.coveringNumber (Real.toNNReal r) K := by
  classical
  rw [Metric.coveringNumber]; refine le_iInf fun C ↦ le_iInf fun hCK ↦ le_iInf fun hcov ↦ ?_
  rcases eq_or_ne C.encard ⊤ with htop | hfin
  · rw [htop]; exact le_top
  have hC_fin : C.Finite := Set.encard_ne_top_iff.mp hfin
  let 𝒩 : Finset (S → ℝ) := hC_fin.toFinset.image Φ
  have hnet : IsLpNet P p (L * r) (Φ '' K) 𝒩 := by
    rw [isLpNet_iff]
    rintro _ ⟨θ, hθ, rfl⟩; obtain ⟨θ', hθ'C, hed⟩ := hcov hθ
    have hdist : dist θ θ' ≤ r := by
      simp only [Set.mem_ofPred_eq, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff hr).mp hed
    exact ⟨Φ θ', Finset.mem_image_of_mem Φ (hC_fin.mem_toFinset.mpr hθ'C),
      (hlip θ hθ θ' (hCK hθ'C)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdist hL))⟩
  exact hnet.lpCoveringNumber_le_card.trans
    ((Nat.cast_le.mpr Finset.card_image_le).trans_eq hC_fin.encard_eq_coe_toFinset_card.symm)

/-- Extracting a finite $L^p(P)$ `δ`-net of cardinality at most `M` from
`(lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal M`. -/
theorem exists_isLpNet_card_le_of_lpCoveringNumber_le {S : Type*} [MeasurableSpace S]
    {P : Measure S} {p : ℝ≥0∞} {δ : ℝ} {𝒢 : Set (S → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hle : (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal M) :
    ∃ 𝒩 : Finset (S → ℝ), IsLpNet P p δ 𝒢 𝒩 ∧ (𝒩.card : ℝ) ≤ M := by
  have hlt : lpCoveringNumber P p δ 𝒢 < ⊤ :=
    ENat.toENNReal_lt_top.mp (hle.trans_lt ENNReal.ofReal_lt_top)
  rw [lpCoveringNumber_def] at hlt
  have hex : ∃ 𝒩 : Finset (S → ℝ), IsLpNet P p δ 𝒢 𝒩 := by
    by_contra hnone; push Not at hnone
    exact hlt.ne (iInf_eq_top.mpr fun 𝒩 ↦ iInf_eq_top.mpr fun h𝒩 ↦ False.elim (hnone 𝒩 h𝒩))
  have : Nonempty {𝒩 : Finset (S → ℝ) // IsLpNet P p δ 𝒢 𝒩} := ⟨⟨hex.choose, hex.choose_spec⟩⟩
  obtain ⟨⟨𝒩₀, h𝒩₀⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun 𝒩 : {𝒩 : Finset (S → ℝ) // IsLpNet P p δ 𝒢 𝒩} ↦ (𝒩.1.card : ℕ∞))
  have hmin' : (𝒩₀.card : ℕ∞) = lpCoveringNumber P p δ 𝒢 := by
    rw [hmin, lpCoveringNumber_def, iInf_subtype]
  have hle' : ((𝒩₀.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENat.toENNReal_coe, hmin']; exact hle
  exact ⟨𝒩₀, h𝒩₀, by rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hM] at hle'⟩

/-- Totalization-safe logarithmic covering-number characterization for nonempty `𝒢`. -/
theorem lpCoveringNumber_le_ofReal_exp_iff {S : Type*} [MeasurableSpace S] {P : Measure S}
    {p : ℝ≥0∞} {δ : ℝ} {𝒢 : Set (S → ℝ)} (hne : 𝒢.Nonempty) {H : ℝ} :
    (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp H) ↔
      lpCoveringNumber P p δ 𝒢 < ⊤ ∧ Real.log ((lpCoveringNumber P p δ 𝒢).toNat : ℝ) ≤ H := by
  have hpos : 0 < lpCoveringNumber P p δ 𝒢 := lpCoveringNumber_pos_iff.mpr hne
  rcases eq_or_ne (lpCoveringNumber P p δ 𝒢) ⊤ with htop | hfin
  · rw [htop]; simp
  · lift lpCoveringNumber P p δ 𝒢 to ℕ using hfin with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (by exact_mod_cast (hk ▸ hpos : (0 : ℕ∞) < k))
    simp only [ENat.toENNReal_coe, ENat.natCast_lt_top, ENat.toNat_natCast, true_and]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg H),
      ← Real.log_le_iff_le_exp hk_pos]

end LpCovering

end ProbabilityTheory

end
