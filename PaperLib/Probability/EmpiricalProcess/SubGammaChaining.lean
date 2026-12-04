module

public import PaperLib.Probability.EmpiricalProcess.Chaining

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Moments.Basic

/-!
# Sub-Gamma Increment Processes and Multiscale Tree-Parent Chaining

This module defines real-valued sub-gamma increment processes on pseudometric spaces, proves the
finite-set sub-gamma maximal expectation inequality via variational optimization of the CGF tilt,
develops multiscale tree-parent dyadic chaining with internal covering numbers in both sharp
$(2, 4\sqrt{2}, 4)$ and classical $(3, 12, 12)$ forms, and extends the entropy bound to
sample-continuous processes over compact subsets under standard Lean axioms (following Boucheron,
Lugosi, and Massart, *Concentration Inequalities*, Oxford University Press, 2013).

## Main declarations

- `ProbabilityTheory.IsSubGammaIncrementProcess`,
  `ProbabilityTheory.isSubGammaIncrementProcess_def`,
  `ProbabilityTheory.isSubGammaIncrementProcess_iff`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.measurable`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integrable`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integrable_exp_mul_sub`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.log_mgf_sub_le`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.mono`,
  `ProbabilityTheory.IsSubgaussianIncrementProcess.isSubGammaIncrementProcess`:
  sub-gamma increment process predicate, definitional API, monotonicity, and sub-Gaussian
  inclusion.
- `ProbabilityTheory.integral_finset_sup'_le_of_subGamma_cgf`: finite-maximum expectation bound
  $b + \sqrt{2 w \log |J|} + c \log |J|$ under shifted sub-gamma CGF bounds.
- `ProbabilityTheory.integrableOn_log_coveringNumber_of_finite`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integral_sup'_sub_le_sharp`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integral_sup'_sub_le`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integrable_iSup_sub`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integral_iSup_sub_le_sharp`,
  `ProbabilityTheory.IsSubGammaIncrementProcess.integral_iSup_sub_le`: sub-gamma Dudley metric
  entropy chaining bounds.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Gamma Increment Processes and Finite Maximal Inequalities -/

section SubGammaProcess

/-- A real-valued stochastic process `(X_t)_{t ∈ T}` on a pseudometric space `T` is a sub-gamma
increment process with drift scale `a`, variance scale `v`, and gamma scale `R` under `μ` if each
coordinate is measurable and integrable, and every increment `X t - X s` satisfies the shifted
sub-gamma logarithmic MGF bound for `0 < lam` with `R * dist t s * lam < 1`. -/
def IsSubGammaIncrementProcess {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (a v R : ℝ) (μ : Measure Ω) : Prop :=
  (∀ t, Measurable (X t)) ∧ (∀ t, Integrable (X t) μ) ∧
    ∀ t s : T, ∀ lam : ℝ, 0 < lam → R * dist t s * lam < 1 →
      Integrable (fun ω ↦ Real.exp (lam * (X t ω - X s ω))) μ ∧
        Real.log (∫ ω, Real.exp (lam * (X t ω - X s ω)) ∂μ) ≤
          a * lam * dist t s + v ^ 2 * lam ^ 2 * dist t s ^ 2 / (2 * (1 - R * lam * dist t s))

theorem isSubGammaIncrementProcess_iff {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {a v R : ℝ} {μ : Measure Ω} :
    IsSubGammaIncrementProcess X a v R μ ↔
      (∀ t, Measurable (X t)) ∧ (∀ t, Integrable (X t) μ) ∧
        ∀ t s : T, ∀ lam : ℝ, 0 < lam → R * dist t s * lam < 1 →
          Integrable (fun ω ↦ Real.exp (lam * (X t ω - X s ω))) μ ∧
            Real.log (∫ ω, Real.exp (lam * (X t ω - X s ω)) ∂μ) ≤
              a * lam * dist t s +
                v ^ 2 * lam ^ 2 * dist t s ^ 2 / (2 * (1 - R * lam * dist t s)) := Iff.rfl

theorem isSubGammaIncrementProcess_def {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (a v R : ℝ) (μ : Measure Ω) :
    IsSubGammaIncrementProcess X a v R μ =
      ((∀ t, Measurable (X t)) ∧ (∀ t, Integrable (X t) μ) ∧
        ∀ t s : T, ∀ lam : ℝ, 0 < lam → R * dist t s * lam < 1 →
          Integrable (fun ω ↦ Real.exp (lam * (X t ω - X s ω))) μ ∧
            Real.log (∫ ω, Real.exp (lam * (X t ω - X s ω)) ∂μ) ≤
              a * lam * dist t s +
                v ^ 2 * lam ^ 2 * dist t s ^ 2 / (2 * (1 - R * lam * dist t s))) :=
  propext isSubGammaIncrementProcess_iff

namespace IsSubGammaIncrementProcess
section Accessors
variable {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω}
  {X : T → Ω → ℝ} {a v R : ℝ}

/-- Coordinate measurability of a sub-gamma increment process. -/
theorem measurable (hX : IsSubGammaIncrementProcess X a v R μ) (t : T) : Measurable (X t) :=
  hX.1 t

/-- Coordinate integrability of a sub-gamma increment process. -/
theorem integrable (hX : IsSubGammaIncrementProcess X a v R μ) (t : T) : Integrable (X t) μ :=
  hX.2.1 t

/-- Exponential integrability of `lam * (X t - X s)` when `0 < lam` and
`R * dist t s * lam < 1`. -/
theorem integrable_exp_mul_sub (hX : IsSubGammaIncrementProcess X a v R μ) (t s : T)
    {lam : ℝ} (hlam : 0 < lam) (hRlam : R * dist t s * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam * (X t ω - X s ω))) μ :=
  (hX.2.2 t s lam hlam hRlam).1

/-- Logarithmic MGF upper bound for `lam * (X t - X s)`. -/
theorem log_mgf_sub_le (hX : IsSubGammaIncrementProcess X a v R μ) (t s : T)
    {lam : ℝ} (hlam : 0 < lam) (hRlam : R * dist t s * lam < 1) :
    Real.log (∫ ω, Real.exp (lam * (X t ω - X s ω)) ∂μ) ≤
      a * lam * dist t s + v ^ 2 * lam ^ 2 * dist t s ^ 2 / (2 * (1 - R * lam * dist t s)) :=
  (hX.2.2 t s lam hlam hRlam).2

/-- Parameter monotonicity of `IsSubGammaIncrementProcess` for `a ≤ a'`, `0 ≤ v ≤ v'`, `R ≤ R'`. -/
theorem mono (hX : IsSubGammaIncrementProcess X a v R μ) {a' v' R' : ℝ}
    (ha : a ≤ a') (hv0 : 0 ≤ v) (hv : v ≤ v') (hR : R ≤ R') :
    IsSubGammaIncrementProcess X a' v' R' μ := by
  refine ⟨hX.measurable, hX.integrable, fun t s lam hlam hR'lam ↦ ?_⟩
  have hd : 0 ≤ dist t s := dist_nonneg
  have hRlam : R * dist t s * lam < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hd) hlam.le).trans_lt hR'lam
  refine ⟨hX.integrable_exp_mul_sub t s hlam hRlam, (hX.log_mgf_sub_le t s hlam hRlam).trans ?_⟩
  have hR_comm : R * lam * dist t s = R * dist t s * lam := by ring
  have hR'_comm : R' * lam * dist t s = R' * dist t s * lam := by ring
  have hR_le : R * dist t s * lam ≤ R' * dist t s * lam :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hd) hlam.le
  have h1 : a * lam * dist t s ≤ a' * lam * dist t s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hlam.le) hd
  have hnum : v ^ 2 * lam ^ 2 * dist t s ^ 2 ≤ v' ^ 2 * lam ^ 2 * dist t s ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv0 hv 2)
      (sq_nonneg lam)) (sq_nonneg _)
  linarith [(div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 2 * (1 - R * lam * dist t s))).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith : 0 < 2 * (1 - R' * lam * dist t s))
      (by linarith))]

end Accessors
end IsSubGammaIncrementProcess

/-- Every coordinate-integrable sub-Gaussian increment process on a probability space is a
sub-gamma increment process with `a = 0`, `v = σ`, and `R = 0`. -/
theorem IsSubgaussianIncrementProcess.isSubGammaIncrementProcess {T Ω : Type*}
    [PseudoMetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} {σ : ℝ≥0} (hX : IsSubgaussianIncrementProcess X σ μ)
    (hint : ∀ t, Integrable (X t) μ) : IsSubGammaIncrementProcess X 0 σ 0 μ := by
  rw [isSubgaussianIncrementProcess_iff_mgf] at hX
  refine ⟨hX.1, hint, fun t s lam _ _ ↦ ⟨(hX.2 t s lam).1, ?_⟩⟩
  exact ((Real.log_le_iff_le_exp (mgf_pos' (IsProbabilityMeasure.ne_zero μ)
    (hX.2 t s lam).1)).mpr (hX.2 t s lam).2).trans_eq (by ring)

private lemma mul_integral_le_log_integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) {lam : ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (lam * Z ω)) μ) :
    lam * ∫ ω, Z ω ∂μ ≤ Real.log (∫ ω, Real.exp (lam * Z ω) ∂μ) := by
  let m : ℝ := ∫ ω, Z ω ∂μ
  have hlamZm : Integrable (fun ω ↦ lam * (Z ω - m)) μ := (hZ.sub (integrable_const m)).const_mul _
  have h1 : ∫ ω, (1 + lam * (Z ω - m)) ∂μ ≤ ∫ ω, Real.exp (-(lam * m)) * Real.exp (lam * Z ω) ∂μ :=
    integral_mono ((integrable_const 1).add hlamZm) (hexp.const_mul _) fun ω ↦ by
      rw [← Real.exp_add, show -(lam * m) + lam * Z ω = lam * (Z ω - m) by ring]
      linarith [Real.add_one_le_exp (lam * (Z ω - m))]
  have hsub_int : ∫ ω, (Z ω - m) ∂μ = 0 := by
    rw [integral_sub hZ (integrable_const m), integral_const, probReal_univ, one_smul]; ring
  rw [integral_add (integrable_const 1) hlamZm, integral_const, probReal_univ, one_smul,
    integral_const_mul, hsub_int, mul_zero, add_zero, integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * m)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  exact (Real.log_exp (lam * m)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)

private lemma integrable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : Finset ι} (hJ : J.Nonempty) {Z : ι → Ω → ℝ} (hZ : ∀ j ∈ J, Integrable (Z j) μ) :
    Integrable (fun ω ↦ J.sup' hJ (fun j ↦ Z j ω)) μ := by
  classical
  induction J using Finset.induction_on with
  | empty => exact absurd hJ Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · exact ((hZ a (Finset.mem_insert_self a s)).sup
        (ih hs (fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj)))).congr
        (ae_of_all _ fun ω ↦ (Finset.sup'_insert (f := fun j ↦ Z j ω) hs).symm)
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [hZ a (Finset.mem_singleton_self a)]

/-- **Finite-maximum sub-gamma expectation bound**: if a family `(Z j)_{j ∈ J}` of integrable
random variables over a nonempty finite set `J` satisfies
`log E[exp(lam * Z j)] ≤ b * lam + w * lam^2 / (2 * (1 - c * lam))` for all `0 < lam` with
`c * lam < 1` (`0 ≤ w`, `0 ≤ c`), then
`E[max_{j ∈ J} Z j] ≤ b + √(2 * w * log |J|) + c * log |J|`. -/
theorem integral_finset_sup'_le_of_subGamma_cgf {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {J : Finset ι} (hJ : J.Nonempty) {Z : ι → Ω → ℝ}
    (hZ_int : ∀ j ∈ J, Integrable (Z j) μ) {b w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hcgf : ∀ j ∈ J, ∀ lam : ℝ, 0 < lam → c * lam < 1 →
      Integrable (fun ω ↦ Real.exp (lam * Z j ω)) μ ∧
        Real.log (∫ ω, Real.exp (lam * Z j ω) ∂μ) ≤
          b * lam + w * lam ^ 2 / (2 * (1 - c * lam))) :
    ∫ ω, J.sup' hJ (fun j ↦ Z j ω) ∂μ ≤
      b + √(2 * w * Real.log (J.card : ℝ)) + c * Real.log (J.card : ℝ) := by
  let M : Ω → ℝ := fun ω ↦ J.sup' hJ (fun j ↦ Z j ω)
  have hM_int : Integrable M μ := integrable_finset_sup' hJ hZ_int
  have hstep : ∀ lam : ℝ, 0 < lam → c * lam < 1 →
      ∫ ω, M ω ∂μ ≤ Real.log (J.card : ℝ) / lam + b + w * lam / (2 * (1 - c * lam)) := by
    intro lam hlam hclam
    have hsum_exp_int : Integrable (fun ω ↦ ∑ j ∈ J, Real.exp (lam * Z j ω)) μ :=
      integrable_finsetSum J fun j hj ↦ (hcgf j hj lam hlam hclam).1
    have hpt_le : ∀ ω, Real.exp (lam * M ω) ≤ ∑ j ∈ J, Real.exp (lam * Z j ω) := fun ω ↦ by
      obtain ⟨j₀, hj₀, h_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ Z j ω)
      exact (congrArg (fun x ↦ Real.exp (lam * x)) h_eq).trans_le <|
        Finset.single_le_sum (f := fun j ↦ Real.exp (lam * Z j ω))
          (fun _ _ ↦ (Real.exp_pos _).le) hj₀
    have hexpM_int : Integrable (fun ω ↦ Real.exp (lam * M ω)) μ :=
      hsum_exp_int.mono' (Real.continuous_exp.comp_aestronglyMeasurable
        (hM_int.aestronglyMeasurable.const_mul lam))
        (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hpt_le ω))
    have hint_le : ∫ ω, Real.exp (lam * M ω) ∂μ ≤
        (J.card : ℝ) * Real.exp (b * lam + w * lam ^ 2 / (2 * (1 - c * lam))) :=
      (integral_mono hexpM_int hsum_exp_int hpt_le).trans <|
        (integral_finsetSum J fun j hj ↦ (hcgf j hj lam hlam hclam).1).trans_le <|
          (Finset.sum_le_sum fun j hj ↦ (Real.log_le_iff_le_exp
            (mgf_pos' (IsProbabilityMeasure.ne_zero μ) (hcgf j hj lam hlam hclam).1)).mp
              (hcgf j hj lam hlam hclam).2).trans_eq (by simp)
    have hcard_pos : (0 : ℝ) < (J.card : ℝ) := mod_cast hJ.card_pos
    have hlog_le : Real.log (∫ ω, Real.exp (lam * M ω) ∂μ) ≤
        Real.log (J.card : ℝ) + (b * lam + w * lam ^ 2 / (2 * (1 - c * lam))) :=
      (Real.log_le_log (mgf_pos' (IsProbabilityMeasure.ne_zero μ) hexpM_int) hint_le).trans_eq
        (by rw [Real.log_mul hcard_pos.ne' (Real.exp_ne_zero _), Real.log_exp])
    rw [← mul_le_mul_iff_right₀ hlam]
    refine ((mul_integral_le_log_integral_exp hM_int hexpM_int).trans hlog_le).trans_eq ?_
    have hden : 2 * (1 - c * lam) ≠ 0 := by linarith
    field_simp [hlam.ne', hden]; ring
  let y₀ : ℝ := Real.log (J.card : ℝ)
  have hy₀ : 0 ≤ y₀ := Real.log_nonneg (by exact_mod_cast hJ.card_pos)
  let yk : ℕ → ℝ := fun k ↦ y₀ + 1 / ((k : ℝ) + 1)
  let wk : ℕ → ℝ := fun k ↦ w + 1 / ((k : ℝ) + 1)
  have hinv_tend : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hyk_tend : Tendsto yk atTop (𝓝 y₀) := by simpa [yk] using tendsto_const_nhds.add hinv_tend
  have hwk_tend : Tendsto wk atTop (𝓝 w) := by simpa [wk] using tendsto_const_nhds.add hinv_tend
  have htend : Tendsto (fun k : ℕ ↦ b + √(2 * wk k * yk k) + c * yk k) atTop
      (𝓝 (b + √(2 * w * y₀) + c * y₀)) :=
    ((tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul hwk_tend).mul hyk_tend))).add (tendsto_const_nhds.mul hyk_tend))
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hyk_pos : 0 < yk k := by dsimp only [yk]; linarith
  have hwk_pos : 0 < wk k := by dsimp only [wk]; linarith
  let D : ℝ := √(wk k) + c * √(2 * yk k)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let lam : ℝ := √(2 * yk k) / D
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (by positivity)) hD_pos
  have h1m : 1 - c * lam = √(wk k) / D := by dsimp only [lam, D]; field_simp [hD_pos.ne']; ring
  have hclam : c * lam < 1 := by linarith [show 0 < 1 - c * lam by rw [h1m]; positivity]
  have hy_le : y₀ / lam ≤ yk k / lam :=
    div_le_div_of_nonneg_right (by dsimp only [yk]; linarith) hlam_pos.le
  have hw_le : w * lam / (2 * (1 - c * lam)) ≤ wk k * lam / (2 * (1 - c * lam)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [wk]; linarith)
      hlam_pos.le) (by linarith)
  have hid : yk k / lam + b + wk k * lam / (2 * (1 - c * lam)) =
      b + √(2 * wk k * yk k) + c * yk k := by
    have hsw : √(wk k) ≠ 0 := (Real.sqrt_pos.mpr hwk_pos).ne'
    have hsy : √(2 * yk k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul_sqrt : √(wk k) * √(2 * yk k) = √(2 * wk k * yk k) := by
      rw [← Real.sqrt_mul hwk_pos.le]; congr 1; ring
    have hprod_ne : √(2 * wk k * yk k) ≠ 0 := by rw [← hmul_sqrt]; exact mul_ne_zero hsw hsy
    rw [h1m]; dsimp only [lam, D]
    calc yk k / (√(2 * yk k) / (√(wk k) + c * √(2 * yk k))) + b +
          wk k * (√(2 * yk k) / (√(wk k) + c * √(2 * yk k))) /
            (2 * (√(wk k) / (√(wk k) + c * √(2 * yk k))))
        = b + c * yk k + ((2 * yk k) * √(wk k) ^ 2 + wk k * √(2 * yk k) ^ 2) /
            (2 * (√(wk k) * √(2 * yk k))) := by field_simp [hD_pos.ne', hsw, hsy]; ring
      _ = b + c * yk k + 2 * √(2 * wk k * yk k) ^ 2 / (2 * √(2 * wk k * yk k)) := by
          rw [Real.sq_sqrt hwk_pos.le, Real.sq_sqrt (by positivity), hmul_sqrt,
            Real.sq_sqrt (by positivity)]; congr 2; ring
      _ = b + √(2 * wk k * yk k) + c * yk k := by field_simp [hprod_ne]; ring
  linarith [hstep lam hlam_pos hclam]

/-! ### 2. Multiscale Tree-Parent Chaining on Finite and Compact Sets -/

section TreeParentChaining

private lemma coveringNumber_ne_top_of_totallyBounded {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : TotallyBounded A) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε A ≠ ⊤ := by
  obtain ⟨N, hNA, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hε.ne' hA
  exact ((hN_cov.coveringNumber_le_encard hNA).trans_lt (Set.encard_lt_top_iff.mpr hN_fin)).ne

private lemma coveringNumber_ne_top_of_finite {T : Type*} [PseudoMetricSpace T] {A : Set T}
    (hA : A.Finite) (ε : ℝ≥0) : Metric.coveringNumber ε A ≠ ⊤ :=
  ((Metric.coveringNumber_le_encard_self A).trans_lt (Set.encard_lt_top_iff.mpr hA)).ne

private lemma antitone_coveringNumber_toNat_of_finite {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : A.Finite) :
    Antitone (fun ε : ℝ ↦ (Metric.coveringNumber (Real.toNNReal ε) A).toNat) := fun _ _ hle ↦
  ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle))
    (coveringNumber_ne_top_of_finite hA _)

private lemma monotone_log_nat : Monotone (fun n : ℕ ↦ Real.log (n : ℝ)) := fun m n hmn ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

private lemma monotone_sqrt_log_nat : Monotone (fun n : ℕ ↦ √(Real.log (n : ℝ))) :=
  fun _ _ hmn ↦ Real.sqrt_le_sqrt (monotone_log_nat hmn)

/-- Integrability of `ε ↦ log N(ε, A, d)` on `(0, D]` for any finite subset `A`. -/
theorem integrableOn_log_coveringNumber_of_finite {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : A.Finite) (D : ℝ) :
    IntegrableOn (fun ε : ℝ ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))
      (Set.Ioc 0 D) := by
  let g : ℝ → ℝ := fun ε ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)
  have hanti : Antitone g :=
    monotone_log_nat.comp_antitone (antitone_coveringNumber_toNat_of_finite hA)
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    hanti.measurable.aestronglyMeasurable (M := g 0) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun ε hε ↦
    (Real.norm_of_nonneg (Real.log_natCast_nonneg _)).trans_le (hanti hε.1.le)

private lemma exists_finset_internal_cover {T : Type*} [PseudoMetricSpace T]
    {S : Finset T} (hS : S.Nonempty) (ε : ℝ≥0) :
    ∃ (C : Finset T) (proj : T → T), C.Nonempty ∧ C ⊆ S ∧
      C.card = (Metric.coveringNumber ε (S : Set T)).toNat ∧
      ∀ t ∈ S, proj t ∈ C ∧ dist t (proj t) ≤ ε := by
  classical
  have htop := coveringNumber_ne_top_of_finite S.finite_toSet ε
  let C : Finset T := (Metric.finite_minimalCover (ε := ε) (A := (S : Set T))).toFinset
  have hC_coe : (C : Set T) = Metric.minimalCover ε (S : Set T) := Set.Finite.coe_toFinset _
  have hcover : Metric.IsCover ε (S : Set T) (C : Set T) :=
    hC_coe ▸ Metric.isCover_minimalCover htop
  rcases Finset.coe_nonempty.mp (hcover.nonempty (Finset.coe_nonempty.mpr hS)) with ⟨c₀, hc₀⟩
  choose proj hproj using fun t : T ↦
    if ht : t ∈ S then
      let ⟨c, hc_mem, htc⟩ := Set.mem_iUnion₂.mp (hcover.subset_iUnion_closedBall ht)
      (⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc_mem, Metric.mem_closedBall.mp htc⟩⟩ :
        ∃ c : T, t ∈ S → c ∈ C ∧ dist t c ≤ ε)
    else ⟨c₀, fun h ↦ False.elim (ht h)⟩
  refine ⟨C, proj, ⟨c₀, hc₀⟩,
    Finset.coe_subset.mp (hC_coe.trans_subset Metric.minimalCover_subset), ?_, hproj⟩
  have henc := Metric.encard_minimalCover htop
  rw [← hC_coe, Set.encard_coe_eq_coe_finsetCard] at henc
  exact (ENat.toNat_natCast C.card).symm.trans (congrArg ENat.toNat henc)

private lemma dyadic_sum_le_two_mul_setIntegral_Ioc_half {r : ℝ} (hr : 0 < r) {K : ℕ}
    {g : ℝ → ℝ} (hg_anti : Antitone g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (Set.Ioc 0 (r / 2))) :
    (∑ k ∈ Finset.Icc 1 K, (r / 2 ^ k) * g (r / 2 ^ k)) ≤ 2 * ∫ ε in Set.Ioc 0 (r / 2), g ε := by
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (r / 2 ^ (k + 1)) (r / 2 ^ k)
  have hsub : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Set.Ioc 0 (r / 2) := fun k hk ε hε ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).1
    exact ⟨lt_trans (by positivity) hε.1,
      hε.2.trans (div_le_div_of_nonneg_left hr.le zero_lt_two hpow)⟩
  have hterm : ∀ k ∈ Finset.Icc 1 K, (r / 2 ^ k) * g (r / 2 ^ k) ≤ 2 * ∫ ε in I k, g ε := by
    intro k hk
    have hle_end : r / 2 ^ (k + 1) ≤ r / 2 ^ k := div_le_div_of_nonneg_left hr.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
    have hconst_le : ∫ _ in I k, g (r / 2 ^ k) ≤ ∫ ε in I k, g ε :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hg_int.mono_set (hsub k hk)) measurableSet_Ioc fun _ hε ↦ hg_anti hε.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul] at hconst_le
    rw [show r / 2 ^ k * g (r / 2 ^ k) =
      2 * ((r / 2 ^ k - r / 2 ^ (k + 1)) * g (r / 2 ^ k)) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left hconst_le zero_le_two
  have hdisj : ((Finset.Icc 1 K : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    intro k₁ _ k₂ _ hne
    have haux : ∀ m n : ℕ, m < n → Disjoint (I m) (I n) := fun m n hmn ↦
      Set.disjoint_left.mpr fun x hxm hxn ↦ by
        have hbd : r / 2 ^ n ≤ r / 2 ^ (m + 1) := div_le_div_of_nonneg_left hr.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
        linarith [hxm.1, hxn.2]
    exact (lt_or_gt_of_ne hne).elim (haux k₁ k₂) fun hgt ↦ (haux k₂ k₁ hgt).symm
  calc (∑ k ∈ Finset.Icc 1 K, (r / 2 ^ k) * g (r / 2 ^ k))
    _ ≤ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ε in I k, g ε :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫ ε in ⋃ k ∈ Finset.Icc 1 K, I k, g ε := by
        rw [integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ ↦ measurableSet_Ioc) hdisj
          (fun k hk ↦ hg_int.mono_set (hsub k hk))]
    _ ≤ 2 * ∫ ε in Set.Ioc 0 (r / 2), g ε := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hg_int (ae_of_all _ hg_nonneg)
          (Set.iUnion₂_subset hsub).eventuallySubset) zero_le_two

private lemma sum_Icc_div_two_pow_le {r : ℝ} (hr : 0 ≤ r) (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, r / 2 ^ k) ≤ r := by
  have h2 : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have h1 : (∑ k ∈ Finset.Icc 1 K, r / 2 ^ k) =
      r * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega,
        one_div, inv_pow, div_eq_mul_inv])
  rw [h1, h2]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

private def treeChainWalk {T : Type*} (proj : ℕ → T → T) : ℕ → ℕ → T → T
  | _, 0, u => u
  | K, m + 1, u => proj (K - 1 - m) (treeChainWalk proj K m u)

private lemma treeChainWalk_mem {T : Type*} {S : Finset T} {C : ℕ → Finset T}
    {proj : ℕ → T → T} (hC_sub : ∀ k, C k ⊆ S) (hproj_mem : ∀ k, ∀ t ∈ S, proj k t ∈ C k) :
    ∀ {K m : ℕ}, m ≤ K → ∀ u ∈ C K, treeChainWalk proj K m u ∈ C (K - m) := by
  intro K m hm u hu
  induction m with
  | zero => simpa [treeChainWalk] using hu
  | succ m ih =>
    rw [show K - (m + 1) = K - 1 - m by omega]
    exact hproj_mem _ _ (hC_sub _ (ih (Nat.le_of_succ_le hm)))

private lemma treeChainWalk_telescope_le {T : Type*} {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    {C : ℕ → Finset T} (hC_ne : ∀ k, (C k).Nonempty) (hC_sub : ∀ k, C k ⊆ S)
    (hC0 : C 0 = {t₀}) {proj : ℕ → T → T} (hproj_mem : ∀ k, ∀ t ∈ S, proj k t ∈ C k)
    (K : ℕ) (f : T → ℝ) :
    S.sup' hS (fun t ↦ f t - f t₀) ≤
      (∑ k ∈ Finset.Icc 1 K, (C k).sup' (hC_ne k) (fun u ↦ f u - f (proj (k - 1) u))) +
        S.sup' hS (fun t ↦ f t - f (proj K t)) := by
  refine Finset.sup'_le hS _ fun s hs ↦ ?_
  let θ : ℕ → T := fun k ↦ treeChainWalk proj K (K - k) (proj K s)
  have hθ_mem : ∀ k ≤ K, θ k ∈ C k := fun k hk ↦ by
    have hm := treeChainWalk_mem hC_sub hproj_mem (Nat.sub_le K k) (proj K s) (hproj_mem K s hs)
    rwa [show K - (K - k) = k by omega] at hm
  have hsum_eq : (∑ k ∈ Finset.Icc 1 K, (f (θ k) - f (θ (k - 1)))) = f (θ K) - f (θ 0) := by
    rw [Finset.sum_bij (t := Finset.range K) (g := fun j ↦ f (θ (j + 1)) - f (θ j))
      (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]),
      Finset.sum_range_sub (fun j ↦ f (θ j)) K]
  have hθ0 : θ 0 = t₀ := Finset.mem_singleton.mp (hC0 ▸ hθ_mem 0 (Nat.zero_le K))
  rw [show f s - f t₀ = (∑ k ∈ Finset.Icc 1 K, (f (θ k) - f (θ (k - 1)))) +
    (f s - f (proj K s)) by rw [hsum_eq, hθ0]; simp only [θ, Nat.sub_self, treeChainWalk]; ring]
  refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_)
    (Finset.le_sup' (fun t ↦ f t - f (proj K t)) hs)
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  rw [show θ (k - 1) = proj (k - 1) (θ k) by
    dsimp only [θ]; rw [show K - (k - 1) = (K - k) + 1 by omega, treeChainWalk,
      show K - 1 - (K - k) = k - 1 by omega]]
  exact Finset.le_sup' (s := C k) (fun u ↦ f u - f (proj (k - 1) u)) (hθ_mem k hkK)

namespace IsSubGammaIncrementProcess

private lemma increment_subGamma_of_dist_le {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    {u w : T} {d : ℝ} (hdist : dist u w ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hRlam : (R * d) * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam * (X u ω - X w ω))) μ ∧
      Real.log (∫ ω, Real.exp (lam * (X u ω - X w ω)) ∂μ) ≤
        (a * d) * lam + (v * d) ^ 2 * lam ^ 2 / (2 * (1 - (R * d) * lam)) := by
  have hRd_le : R * dist u w * lam ≤ (R * d) * lam :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hR) hlam.le
  have hRd_comm : R * lam * dist u w = R * dist u w * lam := by ring
  have hRlam' : R * dist u w * lam < 1 := hRd_le.trans_lt hRlam
  refine ⟨hX.integrable_exp_mul_sub u w hlam hRlam', (hX.log_mgf_sub_le u w hlam hRlam').trans ?_⟩
  have hdrift : a * lam * dist u w ≤ (a * d) * lam :=
    (show a * lam * dist u w = (a * dist u w) * lam by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist ha) hlam.le)
  have hnum : v ^ 2 * lam ^ 2 * dist u w ^ 2 ≤ (v * d) ^ 2 * lam ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist 2)
      (by positivity)).trans_eq (by ring)
  exact add_le_add hdrift ((div_le_div_of_nonneg_right hnum (by linarith)).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)))

/-- **Sharp sub-gamma Dudley metric entropy chaining bound** via tree-parent dyadic nets: for any
nonempty finite set `S : Finset T` contained in the closed ball of radius `r ≥ 0` around `t₀ ∈ S`,
`E[max_{t ∈ S} (X t - X t₀)] ≤ 2 * a * r + 4 * √2 * v * (∫_{(0, r/2]} √(log N(ε, S)) dε) +
4 * R * (∫_{(0, r/2]} log N(ε, S) dε)`. -/
theorem integral_sup'_sub_le_sharp {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    (ht₀ : t₀ ∈ S) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ t ∈ S, dist t t₀ ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hR : 0 ≤ R) :
    ∫ ω, S.sup' hS (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      2 * a * r +
        4 * √2 * v * (∫ ε in Set.Ioc 0 (r / 2),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ))) +
        4 * R * (∫ ε in Set.Ioc 0 (r / 2),
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simpa using integral_finset_sup'_le_of_subGamma_cgf (μ := μ) hS
      (Z := fun t ω ↦ X t ω - X t₀ ω) (fun t _ ↦ (hX.integrable t).sub (hX.integrable t₀))
      (b := 0) (w := 0) (c := 0) le_rfl le_rfl fun t ht lam hlam _ ↦ by
        simpa using hX.increment_subGamma_of_dist_le ha hR (hrad t ht) hlam (by simp)
  · classical
    choose C_pos proj_pos hC_ne_pos hC_sub_pos hC_card_pos hproj_pos using
      fun m : ℕ ↦ exists_finset_internal_cover hS (Real.toNNReal (r / 2 ^ (m + 1)))
    let C : ℕ → Finset T := fun k ↦ Nat.casesOn k {t₀} C_pos
    let proj : ℕ → T → T := fun k ↦ Nat.casesOn k (fun _ ↦ t₀) proj_pos
    have hC_ne : ∀ k, (C k).Nonempty := fun k ↦
      Nat.casesOn k (Finset.singleton_nonempty t₀) hC_ne_pos
    have hC_sub : ∀ k, C k ⊆ S := fun k ↦
      Nat.casesOn k (Finset.singleton_subset_iff.mpr ht₀) hC_sub_pos
    have hproj_mem : ∀ k, ∀ t ∈ S, proj k t ∈ C k := fun k ↦
      Nat.casesOn k (fun _ _ ↦ Finset.mem_singleton_self t₀) fun m t ht ↦ (hproj_pos m t ht).1
    have hproj_dist : ∀ k, ∀ t ∈ S, dist t (proj k t) ≤ r / 2 ^ k := fun k t ht ↦ by
      cases k with
      | zero => simpa [proj] using hrad t ht
      | succ m => exact (hproj_pos m t ht).2.trans_eq (Real.coe_toNNReal _ (by positivity))
    let Isqrt : ℝ := ∫ ε in Set.Ioc 0 (r / 2),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ))
    let Ilog : ℝ := ∫ ε in Set.Ioc 0 (r / 2),
      Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ)
    let B : ℝ := 2 * a * r + 4 * √2 * v * Isqrt + 4 * R * Ilog
    let Crem : ℝ := a * r + v * r * √(2 * Real.log (S.card : ℝ)) + R * r * Real.log (S.card : ℝ)
    refine ge_of_tendsto (by
      simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul Crem) :
          Tendsto (fun K : ℕ ↦ B + Crem * (1 / 2 : ℝ) ^ K) atTop (𝓝 B))
      (Filter.Eventually.of_forall fun K ↦ ?_)
    have hstep_int : ∀ k ∈ Finset.Icc 1 K,
        Integrable (fun ω ↦ (C k).sup' (hC_ne k) (fun u ↦ X u ω - X (proj (k - 1) u) ω)) μ :=
      fun k _ ↦ integrable_finset_sup' (hC_ne k) (Z := fun u ω ↦ X u ω - X (proj (k - 1) u) ω)
        fun u _ ↦ (hX.integrable u).sub (hX.integrable (proj (k - 1) u))
    have hrem_int : Integrable (fun ω ↦ S.sup' hS (fun t ↦ X t ω - X (proj K t) ω)) μ :=
      integrable_finset_sup' hS (Z := fun t ω ↦ X t ω - X (proj K t) ω)
        fun t _ ↦ (hX.integrable t).sub (hX.integrable (proj K t))
    have hint_tele : ∫ ω, S.sup' hS (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
        (∑ k ∈ Finset.Icc 1 K,
          ∫ ω, (C k).sup' (hC_ne k) (fun u ↦ X u ω - X (proj (k - 1) u) ω) ∂μ) +
          ∫ ω, S.sup' hS (fun t ↦ X t ω - X (proj K t) ω) ∂μ := by
      have hsum_i := integrable_finsetSum (Finset.Icc 1 K) hstep_int
      refine (integral_mono (integrable_finset_sup' hS (Z := fun t ω ↦ X t ω - X t₀ ω)
        fun t _ ↦ (hX.integrable t).sub (hX.integrable t₀)) (hsum_i.add hrem_int) fun ω ↦
          treeChainWalk_telescope_le hS hC_ne hC_sub rfl hproj_mem K (fun t ↦ X t ω)).trans_eq ?_
      dsimp only [Pi.add_apply]; rw [integral_add hsum_i hrem_int, integral_finsetSum _ hstep_int]
    have hlevel_le : ∀ k ∈ Finset.Icc 1 K,
        ∫ ω, (C k).sup' (hC_ne k) (fun u ↦ X u ω - X (proj (k - 1) u) ω) ∂μ ≤
          2 * a * (r / 2 ^ k) +
            2 * √2 * v * ((r / 2 ^ k) *
              √(Real.log ((Metric.coveringNumber (Real.toNNReal (r / 2 ^ k))
                (S : Set T)).toNat : ℝ))) +
            2 * R * ((r / 2 ^ k) *
              Real.log ((Metric.coveringNumber (Real.toNNReal (r / 2 ^ k))
                (S : Set T)).toNat : ℝ)) := by
      intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      have hscale : r / 2 ^ (m.succ - 1) = 2 * (r / 2 ^ m.succ) := by
        rw [Nat.succ_sub_one, pow_succ]; field_simp
      let εk : ℝ := r / 2 ^ m.succ
      have hmax := integral_finset_sup'_le_of_subGamma_cgf (μ := μ) (hC_ne m.succ)
        (Z := fun u ω ↦ X u ω - X (proj (m.succ - 1) u) ω)
        (fun u _ ↦ (hX.integrable u).sub (hX.integrable (proj (m.succ - 1) u)))
        (b := a * (2 * εk)) (w := (v * (2 * εk)) ^ 2) (c := R * (2 * εk))
        (sq_nonneg _) (by positivity) fun u hu lam hlam hRlam ↦
          hX.increment_subGamma_of_dist_le ha hR
            ((hproj_dist (m.succ - 1) u (hC_sub m.succ hu)).trans_eq hscale) hlam hRlam
      rw [show (C m.succ).card = (Metric.coveringNumber (Real.toNNReal εk) (S : Set T)).toNat from
        hC_card_pos m] at hmax
      refine hmax.trans_eq ?_
      rw [show 2 * (v * (2 * εk)) ^ 2 *
          Real.log ((Metric.coveringNumber (Real.toNNReal εk) (S : Set T)).toNat : ℝ) =
          (2 * v * εk) ^ 2 * (2 * Real.log
            ((Metric.coveringNumber (Real.toNNReal εk) (S : Set T)).toNat : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul zero_le_two]
      dsimp only [εk]; ring
    have hrem_le :
        ∫ ω, S.sup' hS (fun t ↦ X t ω - X (proj K t) ω) ∂μ ≤ Crem * (1 / 2 : ℝ) ^ K := by
      let εK : ℝ := r / 2 ^ K
      refine (integral_finset_sup'_le_of_subGamma_cgf (μ := μ) hS
        (Z := fun t ω ↦ X t ω - X (proj K t) ω)
        (fun t _ ↦ (hX.integrable t).sub (hX.integrable (proj K t)))
        (b := a * εK) (w := (v * εK) ^ 2) (c := R * εK) (sq_nonneg _) (by positivity)
        fun t ht lam hlam hRlam ↦
          hX.increment_subGamma_of_dist_le ha hR (hproj_dist K t ht) hlam hRlam).trans_eq ?_
      rw [show 2 * (v * εK) ^ 2 * Real.log (S.card : ℝ) =
          (v * εK) ^ 2 * (2 * Real.log (S.card : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      dsimp only [εK, Crem]; rw [div_eq_mul_inv, ← inv_pow, one_div]; ring
    have hdy_sqrt := dyadic_sum_le_two_mul_setIntegral_Ioc_half hr_pos (K := K)
      (g := fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ)))
      (monotone_sqrt_log_nat.comp_antitone (antitone_coveringNumber_toNat_of_finite S.finite_toSet))
      (fun _ ↦ Real.sqrt_nonneg _) (integrableOn_dudleyEntropyIntegrand_of_finite S.finite_toSet _)
    have hdy_log := dyadic_sum_le_two_mul_setIntegral_Ioc_half hr_pos (K := K)
      (g := fun ε ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ))
      (monotone_log_nat.comp_antitone (antitone_coveringNumber_toNat_of_finite S.finite_toSet))
      (fun _ ↦ Real.log_natCast_nonneg _)
      (integrableOn_log_coveringNumber_of_finite S.finite_toSet _)
    have hsum_le := Finset.sum_le_sum hlevel_le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hb_le : B ≥ _ := (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (sum_Icc_div_two_pow_le hr_pos.le K)
        (show 0 ≤ 2 * a by positivity))
      (mul_le_mul_of_nonneg_left hdy_sqrt (show 0 ≤ 2 * √2 * v by positivity)))
      (mul_le_mul_of_nonneg_left hdy_log (show 0 ≤ 2 * R by positivity))).trans_eq
      (by dsimp only [B, Isqrt, Ilog]; ring)
    exact hint_tele.trans (add_le_add (hsum_le.trans hb_le) hrem_le)

/-- Classic `(3, 12, 12)` sub-gamma Dudley chaining corollary over a nonempty finite set `S`. -/
theorem integral_sup'_sub_le {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    (ht₀ : t₀ ∈ S) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ t ∈ S, dist t t₀ ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hR : 0 ≤ R) :
    ∫ ω, S.sup' hS (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      3 * a * r +
        12 * v * (∫ ε in Set.Ioc 0 (r / 2),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ))) +
        12 * R * (∫ ε in Set.Ioc 0 (r / 2),
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ)) := by
  refine (hX.integral_sup'_sub_le_sharp hS ht₀ hr hrad ha hv hR).trans ?_
  have hIsqrt : 0 ≤ ∫ ε in Set.Ioc 0 (r / 2),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ)) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hIlog : 0 ≤ ∫ ε in Set.Ioc 0 (r / 2),
      Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ) :=
    integral_nonneg fun _ ↦ Real.log_natCast_nonneg _
  have hsqrt2 : 4 * √2 ≤ (12 : ℝ) := by
    linarith [show √2 ≤ (3 : ℝ) by rw [Real.sqrt_le_iff]; norm_num]
  exact add_le_add (add_le_add (by nlinarith)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt2 hv) hIsqrt)) (by nlinarith)

private lemma setIntegral_Ioc_half_coveringNumber_subset_le {T : Type*} [PseudoMetricSpace T]
    {K : Set T} (hK : IsCompact K) {S : Set T} (hSK : S ⊆ K) (r : ℝ)
    {φ : ℕ → ℝ} (hφ_mono : Monotone φ) (hφ_nn : ∀ n, 0 ≤ φ n)
    (hintK : IntegrableOn (fun ε : ℝ ↦ φ (Metric.coveringNumber (Real.toNNReal ε) K).toNat)
      (Set.Ioi 0)) :
    (∫ ε in Set.Ioc 0 (r / 2), φ (Metric.coveringNumber (Real.toNNReal ε) S).toNat) ≤
      2 * ∫ ε in Set.Ioi (0 : ℝ), φ (Metric.coveringNumber (Real.toNNReal ε) K).toNat := by
  let gS : ℝ → ℝ := fun ε ↦ φ (Metric.coveringNumber (Real.toNNReal ε) S).toNat
  have hcov_le : ∀ ε : ℝ, 0 < ε →
      gS ε ≤ φ (Metric.coveringNumber (Real.toNNReal (ε / 2)) K).toNat := fun ε hε ↦ by
    apply hφ_mono
    have h1 := Metric.coveringNumber_subset_le (ε := Real.toNNReal ε) hSK
    have hdiv : Real.toNNReal ε / 2 = Real.toNNReal (ε / 2) := NNReal.coe_injective <| by
      push_cast; rw [Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (by positivity)]
    rw [hdiv] at h1
    exact ENat.toNat_le_toNat h1 (coveringNumber_ne_top_of_totallyBounded
      hK.totallyBounded (Real.toNNReal_pos.mpr (half_pos hε)))
  have hmeas_S : AEStronglyMeasurable gS (volume.restrict (Set.Ioc 0 (r / 2))) := by
    have hanti : AntitoneOn gS (Set.Ioc 0 (r / 2)) := fun _ h1 _ _ hle ↦
      hφ_mono (ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle))
        (coveringNumber_ne_top_of_totallyBounded (hK.totallyBounded.subset hSK)
          (Real.toNNReal_pos.mpr h1.1)))
    have hext_meas : Measurable (Function.extend (Subtype.val : Set.Ioc (0 : ℝ) (r / 2) → ℝ)
        (fun x : Set.Ioc (0 : ℝ) (r / 2) ↦ gS x.1) (fun _ ↦ (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
        (Antitone.measurable fun x y hxy ↦ hanti x.2 y.2 hxy) measurable_const
    have hext_eq : Function.extend (Subtype.val : Set.Ioc (0 : ℝ) (r / 2) → ℝ)
        (fun x : Set.Ioc (0 : ℝ) (r / 2) ↦ gS x.1) (fun _ ↦ (0 : ℝ)) =
        (Set.Ioc 0 (r / 2)).indicator gS := by
      ext ε
      by_cases hε : ε ∈ Set.Ioc (0 : ℝ) (r / 2)
      · exact (Subtype.val_injective.extend_apply (fun x : Set.Ioc (0 : ℝ) (r / 2) ↦ gS x.1)
          (fun _ ↦ (0 : ℝ)) ⟨ε, hε⟩).trans (Set.indicator_of_mem hε gS).symm
      · rw [Set.indicator_of_notMem hε, Function.extend_apply']; rintro ⟨x, rfl⟩; exact hε x.2
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mp
      (hext_eq ▸ hext_meas).aestronglyMeasurable
  have hscale_eq :
      (∫ ε in Set.Ioi (0 : ℝ), φ (Metric.coveringNumber (Real.toNNReal (ε / 2)) K).toNat) =
        2 * ∫ δ in Set.Ioi (0 : ℝ), φ (Metric.coveringNumber (Real.toNNReal δ) K).toNat := by
    have hcomp := MeasureTheory.integral_comp_mul_right_Ioi
      (g := fun δ : ℝ ↦ φ (Metric.coveringNumber (Real.toNNReal δ) K).toNat)
      0 (b := (1 / 2 : ℝ)) (by norm_num)
    simp only [zero_mul, one_div, inv_inv, smul_eq_mul] at hcomp
    simpa only [div_eq_mul_inv] using hcomp
  have hint_half : IntegrableOn
      (fun ε : ℝ ↦ φ (Metric.coveringNumber (Real.toNNReal (ε / 2)) K).toNat) (Set.Ioi 0) := by
    simpa only [div_eq_mul_inv] using
      (integrableOn_Ioi_comp_mul_right_iff
        (fun δ : ℝ ↦ φ (Metric.coveringNumber (Real.toNNReal δ) K).toNat) 0
        (a := (2 : ℝ)⁻¹) (by positivity)).mpr (by simpa only [zero_mul] using hintK)
  exact (setIntegral_mono_ae_restrict
    ((hint_half.mono_set Set.Ioc_subset_Ioi_self).mono' hmeas_S (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun ε hε ↦ (Real.norm_of_nonneg (hφ_nn _)).trans_le (hcov_le ε hε.1)))
    (hint_half.mono_set Set.Ioc_subset_Ioi_self)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun ε hε ↦ hcov_le ε hε.1))).trans <|
    (setIntegral_mono_set hint_half (ae_of_all _ fun _ ↦ hφ_nn _)
      Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq hscale_eq

private lemma exists_compact_finset_exhaustion {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) {K : Set T} (hK : IsCompact K) {t₀ : T}
    (ht₀ : t₀ ∈ K) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ t ∈ K, dist t t₀ ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hR : 0 ≤ R) (hcont : ∀ ω, ContinuousOn (fun t ↦ X t ω) K)
    (hint_sqrt : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)))
      (Set.Ioi 0))
    (hint_log : IntegrableOn
      (fun ε : ℝ ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))
      (Set.Ioi 0)) :
    ∃ (M : ℕ → Ω → ℝ), (∀ m ω, 0 ≤ M m ω) ∧ (∀ ω, Monotone (fun m ↦ M m ω)) ∧
      (∀ m, Integrable (M m) μ) ∧
      (∀ ω, (⨆ t : K, (X t.1 ω - X t₀ ω)) = ⨆ m : ℕ, M m ω) ∧
      (∀ ω, BddAbove (range fun m : ℕ ↦ M m ω)) ∧
      (∀ m, ∫ ω, M m ω ∂μ ≤ 2 * a * r +
        8 * √2 * v * (∫ ε in Set.Ioi (0 : ℝ),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))) +
        8 * R * (∫ ε in Set.Ioi (0 : ℝ),
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))) := by
  classical
  have : Nonempty K := ⟨⟨t₀, ht₀⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  let S : ℕ → Finset T := fun m ↦ insert t₀ ((Finset.range (m + 1)).image fun k ↦ (d k).1)
  have hS : ∀ m, (S m).Nonempty := fun m ↦ Finset.insert_nonempty t₀ _
  have hS_sub : ∀ m, (S m : Set T) ⊆ K := fun m t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact ht₀
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem; exact (d k).2
  let M : ℕ → Ω → ℝ := fun m ω ↦ (S m).sup' (hS m) (fun t ↦ X t ω - X t₀ ω)
  have hM_nn : ∀ m ω, 0 ≤ M m ω := fun m ω ↦ by
    simpa using Finset.le_sup' (fun t ↦ X t ω - X t₀ ω) (Finset.mem_insert_self t₀ _)
  have hM_mono : ∀ ω, Monotone (fun m ↦ M m ω) := fun ω _ _ hmn ↦
    Finset.sup'_mono _ (Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_mono (by omega)))) _
  have hM_int : ∀ m, Integrable (M m) μ := fun m ↦
    integrable_finset_sup' (hS m) fun t _ ↦ (hX.integrable t).sub (hX.integrable t₀)
  have hbdd_M : ∀ ω, BddAbove (range fun m : ℕ ↦ M m ω) := fun ω ↦ by
    obtain ⟨U, hU⟩ := (hK.image_of_continuousOn (hcont ω)).bddAbove
    refine ⟨U - X t₀ ω, ?_⟩; rintro _ ⟨m, rfl⟩
    exact Finset.sup'_le (hS m) _ fun t ht ↦ sub_le_sub_right (hU ⟨t, hS_sub m ht, rfl⟩) (X t₀ ω)
  have hsup_eq : ∀ ω, (⨆ t : K, (X t.1 ω - X t₀ ω)) = ⨆ m : ℕ, M m ω := fun ω ↦ by
    have hbdd_K : BddAbove (range fun t : K ↦ X t.1 ω - X t₀ ω) := by
      obtain ⟨U, hU⟩ := (hK.image_of_continuousOn (hcont ω)).bddAbove
      refine ⟨U - X t₀ ω, ?_⟩; rintro _ ⟨t, rfl⟩
      exact sub_le_sub_right (hU ⟨t.1, t.2, rfl⟩) (X t₀ ω)
    refine le_antisymm (ciSup_le fun ⟨t, ht⟩ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (ciSup_le fun m ↦ Finset.sup'_le (hS m) _ fun t ht ↦ le_ciSup hbdd_K ⟨t, hS_sub m ht⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont ω t ht) ε hε
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd ⟨t, ht⟩) δ hδ_pos
    have habs : |X (d k).1 ω - X t ω| < ε := by
      simpa [Real.dist_eq] using hδ (d k).2 (by simpa [Subtype.dist_eq, dist_comm] using hk)
    have h1 := Finset.le_sup' (s := S k) (fun s ↦ X s ω - X t₀ ω) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩))
    have h2 : M k ω ≤ ⨆ m : ℕ, M m ω := le_ciSup (hbdd_M ω) k
    dsimp only [M] at h2; linarith [(abs_lt.mp habs).1]
  refine ⟨M, hM_nn, hM_mono, hM_int, hsup_eq, hbdd_M, fun m ↦ ?_⟩
  have hfin := hX.integral_sup'_sub_le_sharp (hS m) (Finset.mem_insert_self t₀ _) hr
    (fun t ht ↦ hrad t (hS_sub m ht)) ha hv hR
  have h1 := setIntegral_Ioc_half_coveringNumber_subset_le hK (hS_sub m) r
    monotone_sqrt_log_nat (fun _ ↦ Real.sqrt_nonneg _) hint_sqrt
  have h2 := setIntegral_Ioc_half_coveringNumber_subset_le hK (hS_sub m) r
    monotone_log_nat (fun _ ↦ Real.log_natCast_nonneg _) hint_log
  dsimp only [M]
  exact hfin.trans <| (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h1 (by positivity)))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

/-- Integrability of the sample-continuous supremum `ω ↦ ⨆ t : K, (X t ω - X t₀ ω)` over a
compact subset `K` with finite Dudley entropy integrals. -/
theorem integrable_iSup_sub {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) {K : Set T} (hK : IsCompact K) {t₀ : T}
    (ht₀ : t₀ ∈ K) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ t ∈ K, dist t t₀ ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hR : 0 ≤ R) (hcont : ∀ ω, ContinuousOn (fun t ↦ X t ω) K)
    (hint_sqrt : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)))
      (Set.Ioi 0))
    (hint_log : IntegrableOn
      (fun ε : ℝ ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))
      (Set.Ioi 0)) :
    Integrable (fun ω ↦ ⨆ t : K, (X t.1 ω - X t₀ ω)) μ := by
  obtain ⟨M, hM_nn, hM_mono, hM_int, hsup_eq, hbdd_M, hEM_le⟩ :=
    hX.exists_compact_finset_exhaustion hK ht₀ hr hrad ha hv hR hcont hint_sqrt hint_log
  have htend_pt : ∀ ω, Tendsto (fun m ↦ M m ω) atTop (𝓝 (⨆ t : K, (X t.1 ω - X t₀ ω))) :=
    fun ω ↦ (hsup_eq ω).symm ▸ tendsto_atTop_ciSup (hM_mono ω) (hbdd_M ω)
  let B : ℝ := 2 * a * r +
    8 * √2 * v * (∫ ε in Set.Ioi (0 : ℝ),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))) +
    8 * R * (∫ ε in Set.Ioi (0 : ℝ),
      Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))
  have hlim_ne_top : (⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal (M m ω) ∂μ) ≠ ⊤ := by
    refine ((iSup_le fun m ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))).ne
    rw [← ofReal_integral_eq_lintegral_ofReal (hM_int m) (ae_of_all _ (hM_nn m))]
    exact ENNReal.ofReal_le_ofReal (hEM_le m)
  have heq : ∫⁻ ω, ENNReal.ofReal (⨆ t : K, (X t.1 ω - X t₀ ω)) ∂μ =
      ⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal (M m ω) ∂μ :=
    tendsto_nhds_unique
      (lintegral_tendsto_of_tendsto_of_monotone (fun m ↦ (hM_int m).aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hM_mono ω hmn))
        (ae_of_all _ fun ω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend_pt ω)))
      (tendsto_atTop_iSup fun _ _ hmn ↦
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hM_mono ω hmn))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hM_int m).aestronglyMeasurable)
    (ae_of_all _ htend_pt), ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt (heq ▸ lt_top_iff_ne_top.mpr hlim_ne_top)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by
    rw [hsup_eq ω]; exact (hM_nn 0 ω).trans (le_ciSup (hbdd_M ω) 0))]

/-- **Sharp sample-continuous sub-gamma Dudley chaining inequality** on a compact subset `K ⊆ T`:
`E[⨆ t : K, (X t - X t₀)] ≤ 2 * a * r + 8 * √2 * v * (∫_{(0, ∞)} √(log N(ε, K)) dε) +
8 * R * (∫_{(0, ∞)} log N(ε, K) dε)`. -/
theorem integral_iSup_sub_le_sharp {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) {K : Set T} (hK : IsCompact K) {t₀ : T}
    (ht₀ : t₀ ∈ K) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ t ∈ K, dist t t₀ ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hR : 0 ≤ R) (hcont : ∀ ω, ContinuousOn (fun t ↦ X t ω) K)
    (hint_sqrt : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)))
      (Set.Ioi 0))
    (hint_log : IntegrableOn
      (fun ε : ℝ ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))
      (Set.Ioi 0)) :
    ∫ ω, (⨆ t : K, (X t.1 ω - X t₀ ω)) ∂μ ≤
      2 * a * r +
        8 * √2 * v * (∫ ε in Set.Ioi (0 : ℝ),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))) +
        8 * R * (∫ ε in Set.Ioi (0 : ℝ),
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)) := by
  obtain ⟨M, hM_nn, hM_mono, hM_int, hsup_eq, hbdd_M, hEM_le⟩ :=
    hX.exists_compact_finset_exhaustion hK ht₀ hr hrad ha hv hR hcont hint_sqrt hint_log
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun ω ↦ ⨆ t : K, (X t.1 ω - X t₀ ω)) (fun m ↦ (hM_int m).aestronglyMeasurable)
    (hX.integrable_iSup_sub hK ht₀ hr hrad ha hv hR hcont hint_sqrt hint_log)
    (fun m ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hM_nn m ω), hsup_eq ω]; exact le_ciSup (hbdd_M ω) m)
    (ae_of_all _ fun ω ↦ (hsup_eq ω).symm ▸ tendsto_atTop_ciSup (hM_mono ω) (hbdd_M ω)))
    (Filter.Eventually.of_forall hEM_le)

/-- **Sample-continuous sub-gamma Dudley chaining inequality** on a compact subset `K ⊆ T`:
`E[⨆ t : K, (X t - X t₀)] ≤ 3 * a * r + 24 * v * (∫_{(0, ∞)} √(log N(ε, K)) dε) +
24 * R * (∫_{(0, ∞)} log N(ε, K) dε)`. -/
theorem integral_iSup_sub_le {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {a v R : ℝ}
    (hX : IsSubGammaIncrementProcess X a v R μ) {K : Set T} (hK : IsCompact K) {t₀ : T}
    (ht₀ : t₀ ∈ K) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ t ∈ K, dist t t₀ ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hR : 0 ≤ R) (hcont : ∀ ω, ContinuousOn (fun t ↦ X t ω) K)
    (hint_sqrt : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)))
      (Set.Ioi 0))
    (hint_log : IntegrableOn
      (fun ε : ℝ ↦ Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))
      (Set.Ioi 0)) :
    ∫ ω, (⨆ t : K, (X t.1 ω - X t₀ ω)) ∂μ ≤
      3 * a * r +
        24 * v * (∫ ε in Set.Ioi (0 : ℝ),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ))) +
        24 * R * (∫ ε in Set.Ioi (0 : ℝ),
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)) := by
  refine (hX.integral_iSup_sub_le_sharp hK ht₀ hr hrad ha hv hR hcont
    hint_sqrt hint_log).trans ?_
  have hIsqrt : 0 ≤ ∫ ε in Set.Ioi (0 : ℝ),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ)) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hIlog : 0 ≤ ∫ ε in Set.Ioi (0 : ℝ),
      Real.log ((Metric.coveringNumber (Real.toNNReal ε) K).toNat : ℝ) :=
    integral_nonneg fun _ ↦ Real.log_natCast_nonneg _
  have hsqrt2 : 8 * √2 ≤ (24 : ℝ) := by
    linarith [show √2 ≤ (3 : ℝ) by rw [Real.sqrt_le_iff]; norm_num]
  exact add_le_add (add_le_add (by nlinarith)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt2 hv) hIsqrt)) (by nlinarith)

end IsSubGammaIncrementProcess
end TreeParentChaining

end SubGammaProcess
end ProbabilityTheory
end
