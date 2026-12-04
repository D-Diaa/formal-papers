module

public import PaperLib.MeasureTheory.Function.VariableExponent.LebesgueSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# First-Order Variable Exponent Sobolev Spaces $W^{1,p(\cdot)}(\Omega)$

For an open subset `Ω : Opens E` of a real inner product space `E`, a measure `μ` on `E`
(`volume` by default), and a measurable variable exponent `p : E → ℝ` satisfying `1 ≤ p x`
`μ`-almost everywhere on `Ω`, this module develops the unbundled membership predicate
`MeasureTheory.MemVarExpW1p` and the bundled Banach space `MeasureTheory.VarExpW1p Ω p μ`
equipped with the graph Luxemburg norm `‖u‖ = ‖u.value‖ + ‖u.gradient‖`.

## Main declarations

* `MeasureTheory.setLIntegral_enorm_le_mul_measure_add_one`,
  `MeasureTheory.MemVarExpLp.integrableOn_of_measure_lt_top`,
  `MeasureTheory.MemVarExpLp.locallyIntegrableOn`,
  `MeasureTheory.MemVarExpLp.of_bdd_support`,
  `MeasureTheory.VarExpLp.locallyIntegrableOn`,
  `MeasureTheory.VarExpLp.norm_integral_smul_le_of_hasCompactSupport`: local $L^1$ embedding of
  variable exponent Lebesgue spaces without upper exponent bounds, bounded compactly supported
  membership, and continuity of test-function pairings.
* `MeasureTheory.ae_eq_of_hasWeakFDerivOn_innerSL`, `MeasureTheory.MemVarExpW1p`,
  `MeasureTheory.memVarExpW1p_def`, `MeasureTheory.memVarExpW1p_iff`: weak-gradient uniqueness
  on `Ω` and unbundled $W^{1,p(\cdot)}(\Omega)$ membership with algebraic closure and $C^1$ /
  compactly supported constructors.
* `MeasureTheory.VarExpW1p`, `MeasureTheory.VarExpW1p.instNormedAddCommGroup`,
  `MeasureTheory.VarExpW1p.instNormedSpace`, `MeasureTheory.VarExpW1p.instCompleteSpace`:
  the Banach space $W^{1,p(\cdot)}(\Omega)$ under `‖u‖ = ‖u.value‖ + ‖u.gradient‖`, proved
  complete under standard Lean axioms by closedness of the weak-derivative graph.
* `MeasureTheory.memVarExpW1p_const_iff`, `MeasureTheory.VarExpW1p.equivW1pConst`:
  consistency and topological linear isomorphism with constant-exponent `TauCeti.W1p` when
  `p(x) ≡ q ≥ 1`.
* `MeasureTheory.varExpModular_value_w1p_le_of_between`,
  `MeasureTheory.varExpModular_gradient_w1p_le_of_between`,
  `MeasureTheory.memVarExpW1p_of_w1p_of_between`, `MeasureTheory.VarExpW1p.ofW1pBetween`:
  modular bounds and the intersection inclusion
  $W^{1,p^-}(\Omega) \cap W^{1,p^+}(\Omega) \subseteq W^{1,p(\cdot)}(\Omega)$.
* `MeasureTheory.exists_gradient_ne_zero_varExpW1p_real`,
  `MeasureTheory.nontrivial_varExpW1p_real`, `MeasureTheory.not_memVarExpW1p_const_one_real`:
  smooth compactly supported non-vacuity witness with nonzero gradient and negative witness on
  `ℝ`.

## References

* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, Chapter 8
-/

public noncomputable section

open Filter Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace MeasureTheory

section LocalIntegrability

variable {α F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

private lemma le_one_add_rpow_of_one_le (t : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    t ≤ 1 + t ^ q := by
  rcases le_or_gt t 1 with ht | ht
  · exact ht.trans le_self_add
  · exact ((ENNReal.rpow_one t).symm.trans_le
      (ENNReal.rpow_le_rpow_of_exponent_le ht.le hq)).trans le_add_self

private lemma memVarExpLp_mono_measure {p : α → ℝ} {f : α → F} {ν μ : Measure α} (hν : ν ≤ μ)
    (hf : MemVarExpLp p f μ) : MemVarExpLp p f ν := by
  rw [memVarExpLp_iff] at hf ⊢
  refine ⟨hf.1.mono_measure hν, ?_⟩
  have hle : eVarExpNorm p f ν ≤ eVarExpNorm p f μ := by
    rw [eVarExpNorm_def, eVarExpNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
      iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' hν le_rfl).trans hint))
  exact hle.trans_lt hf.2

/-- **Local $L^1$ bound for variable exponent Luxemburg norms.** For any measurable exponent
`p : α → ℝ` with `1 ≤ p x` `μ`-almost everywhere, any `μ`-a.e. strongly measurable `f : α → F`,
and any subset `s : Set α`,
`∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ eVarExpNorm p f μ * (μ s + 1)`. No upper bound on `p` is needed. -/
theorem setLIntegral_enorm_le_mul_measure_add_one {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x) (hf : AEStronglyMeasurable f μ)
    (s : Set α) :
    ∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ eVarExpNorm p f μ * (μ s + 1) := by
  rcases eq_or_ne (eVarExpNorm p f μ) ∞ with htop | hfin
  · rw [htop, ENNReal.top_mul (by simp)]
    exact le_top
  rcases eq_or_ne (eVarExpNorm p f μ) 0 with h0 | h0
  · have hae0 : ∀ᵐ x ∂μ.restrict s, ‖f x‖ₑ = 0 := by
      filter_upwards [ae_restrict_of_ae ((eVarExpNorm_eq_zero_iff hp_meas hp_one hf).1 h0)]
        with x hx
      rw [← ofReal_norm, hx, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]
    exact zero_le
  · set c : ℝ≥0 := (eVarExpNorm p f μ).toNNReal
    have hc_eq : (c : ℝ≥0∞) = eVarExpNorm p f μ := ENNReal.coe_toNNReal hfin
    have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := hp_one.mono fun _ hx ↦ zero_le_one.trans hx
    have hint : ∫⁻ x in s, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1 :=
      (setLIntegral_le_lintegral s _).trans
        (lintegral_div_eVarExpNorm_le_one hp_meas hp_nn hf h0 hfin)
    have hpt : ∀ᵐ x ∂μ.restrict s,
        ‖f x‖ₑ ≤ (c : ℝ≥0∞) * (1 + (‖f x‖ₑ / c) ^ p x) := by
      filter_upwards [ae_restrict_of_ae hp_one] with x hpx
      calc ‖f x‖ₑ
          = (c : ℝ≥0∞) * (‖f x‖ₑ / c) :=
            (ENNReal.mul_div_cancel (hc_eq ▸ h0) ENNReal.coe_ne_top).symm
        _ ≤ (c : ℝ≥0∞) * (1 + (‖f x‖ₑ / c) ^ p x) :=
            mul_le_mul_of_nonneg_left (le_one_add_rpow_of_one_le _ hpx) zero_le
    calc ∫⁻ x in s, ‖f x‖ₑ ∂μ
        ≤ ∫⁻ x in s, (c : ℝ≥0∞) * (1 + (‖f x‖ₑ / c) ^ p x) ∂μ := lintegral_mono_ae hpt
      _ = (c : ℝ≥0∞) * ((∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ) + ∫⁻ x in s, (‖f x‖ₑ / c) ^ p x ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const]
      _ ≤ eVarExpNorm p f μ * (μ s + 1) := by
          rw [setLIntegral_one, ← hc_eq]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hint (μ s)) zero_le

/-- Every `MemVarExpLp p f (μ.restrict Ω)` function is integrable on any subset `s ⊆ Ω` of
finite measure `μ s < ∞` whenever `1 ≤ p x` `μ.restrict Ω`-a.e. -/
theorem MemVarExpLp.integrableOn_of_measure_lt_top {p : α → ℝ} {f : α → F} {μ : Measure α}
    {Ω s : Set α} (hp_meas : AEMeasurable p (μ.restrict Ω))
    (hp_one : ∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x) (hf : MemVarExpLp p f (μ.restrict Ω))
    (hsΩ : s ⊆ Ω) (hs : μ s < ∞) :
    IntegrableOn f s μ := by
  have hrest : (μ.restrict Ω).restrict s = μ.restrict s :=
    Measure.restrict_restrict_of_subset hsΩ
  refine ⟨hf.aestronglyMeasurable.mono_measure (hrest ▸ Measure.restrict_le_self), ?_⟩
  rw [HasFiniteIntegral, ← hrest]
  have hμs : (μ.restrict Ω) s < ∞ := (Measure.restrict_le_self s).trans_lt hs
  exact (setLIntegral_enorm_le_mul_measure_add_one hp_meas hp_one hf.aestronglyMeasurable
    s).trans_lt (ENNReal.mul_lt_top hf.eVarExpNorm_lt_top
      (ENNReal.add_lt_top.2 ⟨hμs, ENNReal.one_lt_top⟩))

/-- Every `MemVarExpLp p f (μ.restrict Ω)` function on a topological space with locally finite
measure `μ` is locally integrable on `Ω` (with no upper bound on `p` required). -/
theorem MemVarExpLp.locallyIntegrableOn [TopologicalSpace α] {p : α → ℝ} {f : α → F}
    {μ : Measure α} [IsLocallyFiniteMeasure μ] {Ω : Set α}
    (hp_meas : AEMeasurable p (μ.restrict Ω)) (hp_one : ∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)
    (hf : MemVarExpLp p f (μ.restrict Ω)) :
    LocallyIntegrableOn f Ω μ := by
  intro x _
  obtain ⟨U, hU, hμU⟩ := μ.finiteAt_nhds x
  exact ⟨Ω ∩ U, inter_mem_nhdsWithin Ω hU,
    hf.integrableOn_of_measure_lt_top hp_meas hp_one inter_subset_left
      ((measure_mono inter_subset_right).trans_lt hμU)⟩

/-- Any `μ`-a.e. strongly measurable function bounded by `M` and vanishing outside a measurable
finite-measure set `K` belongs to `MemVarExpLp p · μ` whenever `1 ≤ p x` `μ`-a.e. -/
theorem MemVarExpLp.of_bdd_support {p : α → ℝ} {f : α → F} {μ : Measure α} {K : Set α} {M : ℝ}
    (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x) (hf : AEStronglyMeasurable f μ) (hK : MeasurableSet K)
    (hμK : μ K < ∞) (hM : 0 ≤ M) (hf_supp : ∀ x ∉ K, f x = 0)
    (hf_bdd : ∀ x ∈ K, ‖f x‖ ≤ M) :
    MemVarExpLp p f μ := by
  rw [memVarExpLp_iff]
  refine ⟨hf, ?_⟩
  let m : ℝ≥0 := ⟨M, hM⟩
  let w : ℝ≥0 := (μ K).toNNReal + 1
  have hw_pos : 0 < w := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  let c : ℝ≥0 := m * w + 1
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have hpt : ∀ᵐ x ∂μ, (‖f x‖ₑ / c) ^ p x ≤ K.indicator (fun _ ↦ ((w⁻¹ : ℝ≥0) : ℝ≥0∞)) x := by
    filter_upwards [hp_one] with x hpx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have hle_m : ‖f x‖ₑ ≤ (m : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hf_bdd x hxK)
      have hdiv_le : ‖f x‖ₑ / c ≤ ((w⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        refine (ENNReal.div_le_div_right hle_m c).trans ?_
        rw [← ENNReal.coe_div hc_pos.ne', ENNReal.coe_le_coe, div_le_iff₀ hc_pos]
        calc m = w⁻¹ * (w * m) := by rw [inv_mul_cancel_left₀ hw_pos.ne']
          _ = w⁻¹ * (m * w) := by rw [mul_comm w m]
          _ ≤ w⁻¹ * c := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le
      have hdiv_one : ‖f x‖ₑ / c ≤ 1 := hdiv_le.trans <| by
        rw [ENNReal.coe_le_one_iff]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left zero_le)
      exact (ENNReal.rpow_le_rpow_of_exponent_ge hdiv_one hpx).trans
        (by simpa only [ENNReal.rpow_one] using hdiv_le)
    · simp [hf_supp x hxK, hxK, ENNReal.zero_div,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hpx)]
  have hint : ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1 := by
    calc ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ
        ≤ ∫⁻ x, K.indicator (fun _ ↦ ((w⁻¹ : ℝ≥0) : ℝ≥0∞)) x ∂μ := lintegral_mono_ae hpt
      _ = ((w⁻¹ : ℝ≥0) : ℝ≥0∞) * μ K := by rw [lintegral_indicator hK, setLIntegral_const]
      _ ≤ 1 := by
          rw [← ENNReal.coe_toNNReal hμK.ne, ← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
          exact (inv_mul_le_iff₀ hw_pos).2 (by simp [w])
  rw [eVarExpNorm_def]
  exact (iInf₂_le_of_le c hc_pos (iInf_le _ hint)).trans_lt ENNReal.coe_lt_top

end LocalIntegrability

section VarExpLpPairing

/-- Elements of `VarExpLp F p (μ.restrict Ω)` are locally integrable on `Ω`. -/
theorem VarExpLp.locallyIntegrableOn {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [NormedAddCommGroup F] {Ω : Set E} {p : E → ℝ} {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {hp_meas : Fact (AEMeasurable p (μ.restrict Ω))}
    {hp_one : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)}
    (f : VarExpLp F p (μ.restrict Ω)) :
    LocallyIntegrableOn f Ω μ :=
  (VarExpLp.memVarExpLp f).locallyIntegrableOn hp_meas.out hp_one.out

/-- Quantitative continuity estimate for pairing `f : VarExpLp F p (μ.restrict Ω)` against a
continuous function `ψ : E → ℝ` with compact support contained in `Ω`. -/
theorem VarExpLp.norm_integral_smul_le_of_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set E} {p : E → ℝ} {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {hp_meas : Fact (AEMeasurable p (μ.restrict Ω))}
    {hp_one : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)}
    (f : VarExpLp F p (μ.restrict Ω)) {ψ : E → ℝ} {C : ℝ} (_hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (hC : 0 ≤ C)
    (hψ_bdd : ∀ x, |ψ x| ≤ C) :
    ‖∫ x, ψ x • f x ∂μ‖ ≤ C * ((μ (tsupport ψ)).toReal + 1) * ‖f‖ := by
  set K := tsupport ψ
  have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hK_fin : μ K < ∞ := hψc.isCompact.measure_lt_top
  have hsupp : ∀ x ∉ K, ψ x • f x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hfK : IntegrableOn f K μ :=
    (VarExpLp.memVarExpLp f).integrableOn_of_measure_lt_top hp_meas.out hp_one.out hψΩ hK_fin
  have hset : ∫ x, ψ x • f x ∂μ = ∫ x in K, ψ x • f x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have h_l1 : ∫ x in K, ‖f x‖ ∂μ ≤ ‖f‖ * ((μ K).toReal + 1) := by
    have hrest : (μ.restrict Ω).restrict K = μ.restrict K :=
      Measure.restrict_restrict_of_subset hψΩ
    have hμK_eq : (μ.restrict Ω) K = μ K := by
      rw [Measure.restrict_apply hK_meas, inter_eq_self_of_subset_left hψΩ]
    have hlin := setLIntegral_enorm_le_mul_measure_add_one hp_meas.out hp_one.out
      (VarExpLp.aestronglyMeasurable f) K
    rw [show ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω) = ∫⁻ x in K, ‖f x‖ₑ ∂μ by rw [hrest],
      hμK_eq, ← VarExpLp.enorm_def f] at hlin
    have hfin_rhs : ‖f‖ₑ * (μ K + 1) ≠ ∞ :=
      ENNReal.mul_ne_top eNorm_ne_top (ENNReal.add_ne_top.2 ⟨hK_fin.ne, ENNReal.one_ne_top⟩)
    have hreal := ENNReal.toReal_mono hfin_rhs hlin
    rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_add hK_fin.ne ENNReal.one_ne_top,
      ENNReal.toReal_one] at hreal
    rwa [integral_norm_eq_lintegral_eNorm hfK.aestronglyMeasurable]
  calc ‖∫ x, ψ x • f x ∂μ‖
      = ‖∫ x in K, ψ x • f x ∂μ‖ := by rw [hset]
    _ ≤ ∫ x in K, ‖ψ x • f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K, C * ‖f x‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hfK.norm.const_mul C)
          (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bdd x) (norm_nonneg _)
    _ = C * ∫ x in K, ‖f x‖ ∂μ := integral_const_mul C _
    _ ≤ C * (‖f‖ * ((μ K).toReal + 1)) := mul_le_mul_of_nonneg_left h_l1 hC
    _ = C * ((μ K).toReal + 1) * ‖f‖ := by ring

private lemma tendsto_integral_smul_varExpLp {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {p : E → ℝ} {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {_ : Fact (AEMeasurable p (μ.restrict Ω))} {_ : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)}
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    {w : ℕ → VarExpLp F p (μ.restrict Ω)} {w₀ : VarExpLp F p (μ.restrict Ω)}
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n ↦ ∫ x, ψ x • w n x ∂μ) atTop (𝓝 (∫ x, ψ x • w₀ x ∂μ)) := by
  obtain ⟨M, hM⟩ := hψc.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  set C := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  have hψ_bdd : ∀ x, |ψ x| ≤ C := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [← Real.norm_eq_abs]
      exact (hM x hx).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact hC_nn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n ↦ C * ((μ (tsupport ψ)).toReal + 1) * ‖w n - w₀‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hw)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  have hint_n : Integrable (fun x ↦ ψ x • w n x) μ :=
    (VarExpLp.locallyIntegrableOn (w n)).integrable_smul_left_of_hasCompactSupport hψ hψc hψΩ
  have hint_0 : Integrable (fun x ↦ ψ x • w₀ x) μ :=
    (VarExpLp.locallyIntegrableOn w₀).integrable_smul_left_of_hasCompactSupport hψ hψc hψΩ
  have hae : (fun x ↦ ψ x • w n x - ψ x • w₀ x) =ᵐ[μ] fun x ↦ ψ x • (w n - w₀) x := by
    filter_upwards [ae_imp_of_ae_restrict (VarExpLp.coeFn_sub (w n) w₀)] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ, Pi.sub_apply, smul_sub]
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (hψΩ h)
      simp [h0]
  rw [← integral_sub hint_n hint_0, integral_congr_ae hae]
  exact VarExpLp.norm_integral_smul_le_of_hasCompactSupport (w n - w₀) hψ hψc hψΩ hC_nn hψ_bdd

end VarExpLpPairing

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Uniqueness of weak gradients on open sets.** Any two vector fields representing the weak
Fréchet derivative of `u` on `Ω` via `innerSL ℝ` coincide `μ.restrict Ω`-almost everywhere. -/
theorem ae_eq_of_hasWeakFDerivOn_innerSL [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : Opens E} {u : E → ℝ} {g₁ g₂ : E → E} {μ : Measure E}
    (h₁ : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g₁ x)))
    (h₂ : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g₂ x))) :
    g₁ =ᵐ[μ.restrict Ω] g₂ :=
  (h₁.ae_eq h₂).mono fun _ hx ↦ innerSL_inj.1 hx

/-- Membership in the first-order variable exponent Sobolev space $W^{1,p(\cdot)}(\Omega, \mu)$:
`u` belongs to `MemVarExpLp p · (μ.restrict Ω)` and admits a weak gradient `g : E → E` in
`MemVarExpLp p · (μ.restrict Ω)`. -/
def MemVarExpW1p (Ω : Opens E) (p : E → ℝ) (u : E → ℝ)
    (μ : Measure E := by volume_tac) : Prop :=
  MemVarExpLp p u (μ.restrict Ω) ∧
    ∃ g : E → E, MemVarExpLp p g (μ.restrict Ω) ∧
      TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))

/-- Definitional unfolding of `MeasureTheory.MemVarExpW1p`. -/
theorem memVarExpW1p_def (Ω : Opens E) (p : E → ℝ) (u : E → ℝ) (μ : Measure E) :
    MemVarExpW1p Ω p u μ ↔
      MemVarExpLp p u (μ.restrict Ω) ∧
        ∃ g : E → E, MemVarExpLp p g (μ.restrict Ω) ∧
          TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) := Iff.rfl

/-- Characterization of `MeasureTheory.MemVarExpW1p`. -/
@[simp, grind =]
theorem memVarExpW1p_iff {Ω : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E} :
    MemVarExpW1p Ω p u μ ↔
      MemVarExpLp p u (μ.restrict Ω) ∧
        ∃ g : E → E, MemVarExpLp p g (μ.restrict Ω) ∧
          TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) := Iff.rfl

/-- Extracting `L^{p(·)}(Ω, μ)` membership of `u` from `MemVarExpW1p`. -/
theorem MemVarExpW1p.memVarExpLp {Ω : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E}
    (hu : MemVarExpW1p Ω p u μ) : MemVarExpLp p u (μ.restrict Ω) := hu.1

/-- Extracting a weak gradient in `L^{p(·)}(Ω, μ)` from `MemVarExpW1p`. -/
theorem MemVarExpW1p.exists_gradient {Ω : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E}
    (hu : MemVarExpW1p Ω p u μ) :
    ∃ g : E → E, MemVarExpLp p g (μ.restrict Ω) ∧
      TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) := hu.2

/-- Every function satisfying `MemVarExpW1p` is locally integrable on `Ω`. -/
theorem MemVarExpW1p.locallyIntegrableOn {Ω : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E}
    (hu : MemVarExpW1p Ω p u μ) : LocallyIntegrableOn u Ω μ := by
  obtain ⟨_, _, hw⟩ := hu.2
  exact hw.locallyIntegrableOn

/-- Invariance of `MemVarExpW1p` under `μ.restrict Ω`-almost everywhere equality. -/
theorem MemVarExpW1p.congr_ae {Ω : Opens E} {p : E → ℝ} {u v : E → ℝ} {μ : Measure E}
    (hu : MemVarExpW1p Ω p u μ) (huv : u =ᵐ[μ.restrict Ω] v) : MemVarExpW1p Ω p v μ := by
  obtain ⟨g, hg, hw⟩ := hu.2
  exact ⟨hu.1.congr_ae huv, g, hg, hw.congr_ae huv⟩

/-- Domain restriction monotonicity of `MemVarExpW1p`: if `Ω' ≤ Ω`, restricting a function in
$W^{1,p(\cdot)}(\Omega)$ yields a function in $W^{1,p(\cdot)}(\Omega')$. -/
theorem MemVarExpW1p.mono {Ω Ω' : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E}
    (hΩ : Ω' ≤ Ω) (hu : MemVarExpW1p Ω p u μ) : MemVarExpW1p Ω' p u μ := by
  have hle : μ.restrict Ω' ≤ μ.restrict Ω := Measure.restrict_mono hΩ le_rfl
  obtain ⟨g, hg, hw⟩ := hu.2
  exact ⟨memVarExpLp_mono_measure hle hu.1, g, memVarExpLp_mono_measure hle hg, hw.mono hΩ⟩

/-- The zero function belongs to `MemVarExpW1p Ω p · μ` whenever `0 < p x` `μ.restrict Ω`-a.e. -/
theorem MemVarExpW1p.zero {Ω : Opens E} {p : E → ℝ} {μ : Measure E}
    (hp : ∀ᵐ x ∂μ.restrict Ω, 0 < p x) : MemVarExpW1p Ω p 0 μ := by
  refine ⟨MemVarExpLp.zero hp, 0, MemVarExpLp.zero hp, ?_⟩
  convert TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := Ω) (F := ℝ) using 1
  ext x v
  simp

/-- Closure of `MemVarExpW1p` under negation. -/
theorem MemVarExpW1p.neg {Ω : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E}
    (hu : MemVarExpW1p Ω p u μ) : MemVarExpW1p Ω p (-u) μ := by
  obtain ⟨g, hg, hw⟩ := hu.2
  refine ⟨hu.1.neg, -g, hg.neg, ?_⟩
  convert hw.neg using 1
  ext x v
  simp

/-- Closure of `MemVarExpW1p` under real scalar multiplication when `0 < p x` a.e. on `Ω`. -/
theorem MemVarExpW1p.const_smul {Ω : Opens E} {p : E → ℝ} {u : E → ℝ} {μ : Measure E}
    (hp : ∀ᵐ x ∂μ.restrict Ω, 0 < p x) (c : ℝ) (hu : MemVarExpW1p Ω p u μ) :
    MemVarExpW1p Ω p (c • u) μ := by
  obtain ⟨g, hg, hw⟩ := hu.2
  refine ⟨hu.1.const_smul hp c, c • g, hg.const_smul hp c, ?_⟩
  convert hw.const_smul c using 1
  ext x v
  simp

/-- Closure of `MemVarExpW1p` under addition when `p` is `AEMeasurable` and `1 ≤ p x` a.e. -/
theorem MemVarExpW1p.add [OpensMeasurableSpace E] {Ω : Opens E} {p : E → ℝ} {u v : E → ℝ}
    {μ : Measure E} (hp_meas : AEMeasurable p (μ.restrict Ω))
    (hp_one : ∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)
    (hu : MemVarExpW1p Ω p u μ) (hv : MemVarExpW1p Ω p v μ) :
    MemVarExpW1p Ω p (u + v) μ := by
  obtain ⟨gu, hgu, hwu⟩ := hu.2
  obtain ⟨gv, hgv, hwv⟩ := hv.2
  refine ⟨hu.1.add hp_meas hp_one hv.1, gu + gv, hgu.add hp_meas hp_one hgv, ?_⟩
  convert hwu.add hwv using 1
  ext x w
  simp

/-- Closure of `MemVarExpW1p` under subtraction when `p` is `AEMeasurable` and `1 ≤ p x` a.e. -/
theorem MemVarExpW1p.sub [OpensMeasurableSpace E] {Ω : Opens E} {p : E → ℝ} {u v : E → ℝ}
    {μ : Measure E} (hp_meas : AEMeasurable p (μ.restrict Ω))
    (hp_one : ∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)
    (hu : MemVarExpW1p Ω p u μ) (hv : MemVarExpW1p Ω p v μ) :
    MemVarExpW1p Ω p (u - v) μ := by
  simpa [sub_eq_add_neg] using hu.add hp_meas hp_one hv.neg

/-- A `C¹` function on `Ω` whose value and classical gradient lie in `L^{p(·)}(Ω, μ)` belongs
to `MemVarExpW1p Ω p · μ` for any additive Haar measure `μ`. -/
theorem MemVarExpW1p.of_contDiffOn [BorelSpace E] [FiniteDimensional ℝ E] {Ω : Opens E}
    {p : E → ℝ} {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    (hu : ContDiffOn ℝ 1 u Ω) (hv : MemVarExpLp p u (μ.restrict Ω))
    (hg : MemVarExpLp p (∇ u) (μ.restrict Ω)) :
    MemVarExpW1p Ω p u μ :=
  ⟨hv, ∇ u, hg, TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu⟩

/-- Any compactly supported `C¹` function on `E` belongs to `MemVarExpW1p ⊤ p · μ` for every
additive Haar measure `μ` and exponent `1 ≤ p x` `μ`-almost everywhere. -/
theorem MemVarExpW1p.of_hasCompactSupport [BorelSpace E] [FiniteDimensional ℝ E] {p : E → ℝ}
    {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x)
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    MemVarExpW1p ⊤ p u μ := by
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := Measure.restrict_univ
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (∇ u) :=
    HasCompactSupport.of_support_subset_isCompact hus.isCompact fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
  obtain ⟨Mu, hMu⟩ := hus.isCompact.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ :=
    hgrad_supp.isCompact.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hv : MemVarExpLp p u μ :=
    MemVarExpLp.of_bdd_support hp_one hu.continuous.aestronglyMeasurable
      (isClosed_tsupport u).measurableSet hus.isCompact.measure_lt_top
      (le_max_right Mu 0) (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
      fun x hx ↦ (hMu x hx).trans (le_max_left Mu 0)
  have hg : MemVarExpLp p (∇ u) μ :=
    MemVarExpLp.of_bdd_support hp_one hgrad_cont.aestronglyMeasurable
      (isClosed_tsupport (∇ u)).measurableSet hgrad_supp.isCompact.measure_lt_top
      (le_max_right Mg 0) (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
      fun x hx ↦ (hMg x hx).trans (le_max_left Mg 0)
  exact MemVarExpW1p.of_contDiffOn hu.contDiffOn (by rwa [hμ]) (by rwa [hμ])

end Unbundled

section BundledSpace

/-- The bundled first-order variable exponent Sobolev space $W^{1,p(\cdot)}(\Omega, \mu)$,
consisting of pairs `(value, gradient)` in `VarExpLp ℝ p (μ.restrict Ω)` and
`VarExpLp E p (μ.restrict Ω)` linked by `TauCeti.HasWeakFDerivOn`. -/
structure VarExpW1p {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (Ω : Opens E) (p : E → ℝ) (μ : Measure E := by volume_tac)
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] where
  /-- The `L^{p(·)}(Ω, μ)` value component of a Sobolev function. -/
  value : VarExpLp ℝ p (μ.restrict Ω)
  /-- The `L^{p(·)}(Ω, μ)` weak-gradient component of a Sobolev function. -/
  gradient : VarExpLp E p (μ.restrict Ω)
  /-- Distributional weak Fréchet derivative identity linking `value` and `gradient` on `Ω`. -/
  hasWeakFDerivOn : TauCeti.HasWeakFDerivOn μ Ω value (fun x ↦ innerSL ℝ (gradient x))

private lemma innerSL_congr_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {ν : Measure E} {f g : E → E} (hfg : f =ᵐ[ν] g) :
    (fun x ↦ innerSL ℝ (f x)) =ᵐ[ν] fun x ↦ innerSL ℝ (g x) :=
  hfg.mono fun _ hx ↦ by dsimp only; rw [hx]

section ToVarExpW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Ω : Opens E} {p : E → ℝ} {μ : Measure E}

/-- Construct an element of `VarExpW1p Ω p μ` from an unbundled `MemVarExpW1p` witness. -/
def MemVarExpW1p.toVarExpW1p {u : E → ℝ} (hu : MemVarExpW1p Ω p u μ)
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    VarExpW1p Ω p μ where
  value := hu.1.toVarExpLp u
  gradient := (Classical.choose_spec hu.2).1.toVarExpLp (Classical.choose hu.2)
  hasWeakFDerivOn :=
    ((Classical.choose_spec hu.2).2.congr_ae (VarExpLp.coeFn_toVarExpLp hu.1).symm).congr_ae_deriv
      (innerSL_congr_ae (VarExpLp.coeFn_toVarExpLp (Classical.choose_spec hu.2).1).symm)

/-- Value representative of `MemVarExpW1p.toVarExpW1p`. -/
theorem VarExpW1p.coeFn_value_toVarExpW1p {u : E → ℝ} (hu : MemVarExpW1p Ω p u μ)
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    ⇑hu.toVarExpW1p.value =ᵐ[μ.restrict Ω] u :=
  VarExpLp.coeFn_toVarExpLp hu.1

/-- Construct an element of `VarExpW1p Ω p μ` from explicit `MemVarExpLp` representatives for
the value and weak gradient. -/
def VarExpW1p.mkOfGrad {u : E → ℝ} {g : E → E} (hu : MemVarExpLp p u (μ.restrict Ω))
    (hg : MemVarExpLp p g (μ.restrict Ω))
    (hw : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    VarExpW1p Ω p μ where
  value := hu.toVarExpLp u
  gradient := hg.toVarExpLp g
  hasWeakFDerivOn :=
    (hw.congr_ae (VarExpLp.coeFn_toVarExpLp hu).symm).congr_ae_deriv
      (innerSL_congr_ae (VarExpLp.coeFn_toVarExpLp hg).symm)

/-- Value component of `VarExpW1p.mkOfGrad`. -/
@[simp]
theorem VarExpW1p.value_mkOfGrad {u : E → ℝ} {g : E → E} (hu : MemVarExpLp p u (μ.restrict Ω))
    (hg : MemVarExpLp p g (μ.restrict Ω))
    (hw : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    (VarExpW1p.mkOfGrad hu hg hw).value = hu.toVarExpLp u := by rw [VarExpW1p.mkOfGrad]

/-- Gradient component of `VarExpW1p.mkOfGrad`. -/
@[simp]
theorem VarExpW1p.gradient_mkOfGrad {u : E → ℝ} {g : E → E} (hu : MemVarExpLp p u (μ.restrict Ω))
    (hg : MemVarExpLp p g (μ.restrict Ω))
    (hw : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    (VarExpW1p.mkOfGrad hu hg hw).gradient = hg.toVarExpLp g := by rw [VarExpW1p.mkOfGrad]

/-- Value representative of `VarExpW1p.mkOfGrad`. -/
theorem VarExpW1p.coeFn_value_mkOfGrad {u : E → ℝ} {g : E → E} (hu : MemVarExpLp p u (μ.restrict Ω))
    (hg : MemVarExpLp p g (μ.restrict Ω))
    (hw : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    ⇑(VarExpW1p.mkOfGrad hu hg hw).value =ᵐ[μ.restrict Ω] u :=
  VarExpLp.coeFn_toVarExpLp hu

/-- Gradient representative of `VarExpW1p.mkOfGrad`. -/
theorem VarExpW1p.coeFn_gradient_mkOfGrad {u : E → ℝ} {g : E → E}
    (hu : MemVarExpLp p u (μ.restrict Ω)) (hg : MemVarExpLp p g (μ.restrict Ω))
    (hw : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    ⇑(VarExpW1p.mkOfGrad hu hg hw).gradient =ᵐ[μ.restrict Ω] g :=
  VarExpLp.coeFn_toVarExpLp hg

end ToVarExpW1p

namespace VarExpW1p

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Ω : Opens E} {p : E → ℝ} {μ : Measure E}
  {_ : Fact (AEMeasurable p (μ.restrict Ω))} {_ : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)}

/-- Two elements of `VarExpW1p` are equal when their value and gradient components coincide. -/
@[ext]
theorem ext {u v : VarExpW1p Ω p μ} (hval : u.value = v.value)
    (hgrad : u.gradient = v.gradient) : u = v := by
  cases u; cases v; congr

/-- On a finite-dimensional real inner product space, two elements of `VarExpW1p` are equal as
soon as their `L^{p(·)}(Ω, μ)` value components coincide. -/
theorem ext_value [FiniteDimensional ℝ E] [BorelSpace E] {u v : VarExpW1p Ω p μ}
    (hval : u.value = v.value) : u = v := by
  refine ext hval (VarExpLp.ext ?_)
  exact ae_eq_of_hasWeakFDerivOn_innerSL (hval ▸ u.hasWeakFDerivOn) v.hasWeakFDerivOn

/-- Every element of `VarExpW1p Ω p μ` satisfies `MemVarExpW1p Ω p · μ`. -/
protected theorem memVarExpW1p (u : VarExpW1p Ω p μ) : MemVarExpW1p Ω p u.value μ :=
  ⟨VarExpLp.memVarExpLp u.value, u.gradient, VarExpLp.memVarExpLp u.gradient, u.hasWeakFDerivOn⟩

end Basic

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Ω : Opens E} {p : E → ℝ} {μ : Measure E}
  {_ : Fact (AEMeasurable p (μ.restrict Ω))} {_ : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)}

/-- Zero element of `VarExpW1p Ω p μ`. -/
instance instZero : Zero (VarExpW1p Ω p μ) where
  zero :=
    { value := 0
      gradient := 0
      hasWeakFDerivOn := by
        have h0 : TauCeti.HasWeakFDerivOn μ Ω (0 : E → ℝ) (fun _ ↦ innerSL ℝ (0 : E)) := by
          convert TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := Ω) (F := ℝ) using 1
          ext x v; simp
        exact (h0.congr_ae VarExpLp.coeFn_zero.symm).congr_ae_deriv
          (innerSL_congr_ae VarExpLp.coeFn_zero.symm) }

/-- Negation on `VarExpW1p Ω p μ`. -/
instance instNeg : Neg (VarExpW1p Ω p μ) where
  neg u :=
    { value := -u.value
      gradient := -u.gradient
      hasWeakFDerivOn := by
        have hneg : TauCeti.HasWeakFDerivOn μ Ω (-⇑u.value)
            (fun x ↦ innerSL ℝ ((-⇑u.gradient) x)) := by
          convert u.hasWeakFDerivOn.neg using 1
          ext x v; simp
        exact (hneg.congr_ae (VarExpLp.coeFn_neg u.value).symm).congr_ae_deriv
          (innerSL_congr_ae (VarExpLp.coeFn_neg u.gradient).symm) }

/-- Addition on `VarExpW1p Ω p μ`. -/
instance instAdd [OpensMeasurableSpace E] : Add (VarExpW1p Ω p μ) where
  add u v :=
    { value := u.value + v.value
      gradient := u.gradient + v.gradient
      hasWeakFDerivOn := by
        have hadd : TauCeti.HasWeakFDerivOn μ Ω (⇑u.value + ⇑v.value)
            (fun x ↦ innerSL ℝ ((⇑u.gradient + ⇑v.gradient) x)) := by
          convert u.hasWeakFDerivOn.add v.hasWeakFDerivOn using 1
          ext x w; simp
        exact (hadd.congr_ae (VarExpLp.coeFn_add u.value v.value).symm).congr_ae_deriv
          (innerSL_congr_ae (VarExpLp.coeFn_add u.gradient v.gradient).symm) }

/-- Subtraction on `VarExpW1p Ω p μ`. -/
instance instSub [OpensMeasurableSpace E] : Sub (VarExpW1p Ω p μ) where
  sub u v := u + -v

/-- Real scalar multiplication on `VarExpW1p Ω p μ`. -/
instance instSMul : SMul ℝ (VarExpW1p Ω p μ) where
  smul c u :=
    { value := c • u.value
      gradient := c • u.gradient
      hasWeakFDerivOn := by
        have hsmul : TauCeti.HasWeakFDerivOn μ Ω (c • ⇑u.value)
            (fun x ↦ innerSL ℝ ((c • ⇑u.gradient) x)) := by
          convert u.hasWeakFDerivOn.const_smul c using 1
          ext x v; simp
        exact (hsmul.congr_ae (VarExpLp.coeFn_smul c u.value).symm).congr_ae_deriv
          (innerSL_congr_ae (VarExpLp.coeFn_smul c u.gradient).symm) }

/-- Value component of `0 : VarExpW1p Ω p μ`. -/
@[simp] theorem value_zero : (0 : VarExpW1p Ω p μ).value = 0 := rfl

/-- Gradient component of `0 : VarExpW1p Ω p μ`. -/
@[simp] theorem gradient_zero : (0 : VarExpW1p Ω p μ).gradient = 0 := rfl

/-- Value component of `-u` in `VarExpW1p Ω p μ`. -/
@[simp] theorem value_neg (u : VarExpW1p Ω p μ) :
    (-u).value = -u.value := rfl

/-- Gradient component of `-u` in `VarExpW1p Ω p μ`. -/
@[simp] theorem gradient_neg (u : VarExpW1p Ω p μ) :
    (-u).gradient = -u.gradient := rfl

/-- Value component of `u + v` in `VarExpW1p Ω p μ`. -/
@[simp] theorem value_add [OpensMeasurableSpace E] (u v : VarExpW1p Ω p μ) :
    (u + v).value = u.value + v.value := rfl

/-- Gradient component of `u + v` in `VarExpW1p Ω p μ`. -/
@[simp] theorem gradient_add [OpensMeasurableSpace E] (u v : VarExpW1p Ω p μ) :
    (u + v).gradient = u.gradient + v.gradient := rfl

/-- Value component of `u - v` in `VarExpW1p Ω p μ`. -/
@[simp] theorem value_sub [OpensMeasurableSpace E] (u v : VarExpW1p Ω p μ) :
    (u - v).value = u.value - v.value :=
  (sub_eq_add_neg u.value v.value).symm

/-- Gradient component of `u - v` in `VarExpW1p Ω p μ`. -/
@[simp] theorem gradient_sub [OpensMeasurableSpace E] (u v : VarExpW1p Ω p μ) :
    (u - v).gradient = u.gradient - v.gradient :=
  (sub_eq_add_neg u.gradient v.gradient).symm

/-- Value component of `c • u` in `VarExpW1p Ω p μ`. -/
@[simp] theorem value_smul (c : ℝ) (u : VarExpW1p Ω p μ) :
    (c • u).value = c • u.value := rfl

/-- Gradient component of `c • u` in `VarExpW1p Ω p μ`. -/
@[simp] theorem gradient_smul (c : ℝ) (u : VarExpW1p Ω p μ) :
    (c • u).gradient = c • u.gradient := rfl

/-- Additive commutative group structure on `VarExpW1p Ω p μ`. -/
instance instAddCommGroup [OpensMeasurableSpace E] : AddCommGroup (VarExpW1p Ω p μ) where
  add_assoc u v w := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := ext (zero_add _) (zero_add _)
  add_zero u := ext (add_zero _) (add_zero _)
  neg_add_cancel u := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm u v := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Graph Luxemburg norm `‖u‖ = ‖u.value‖ + ‖u.gradient‖` on `VarExpW1p Ω p μ`. -/
instance instNorm : Norm (VarExpW1p Ω p μ) where
  norm u := ‖u.value‖ + ‖u.gradient‖

/-- Definitional formula `‖u‖ = ‖u.value‖ + ‖u.gradient‖` on `VarExpW1p Ω p μ`. -/
theorem norm_def (u : VarExpW1p Ω p μ) : ‖u‖ = ‖u.value‖ + ‖u.gradient‖ := rfl

/-- Normed additive commutative group structure on `VarExpW1p Ω p μ` under the graph Luxemburg
norm `‖u‖ = ‖u.value‖ + ‖u.gradient‖`. -/
instance instNormedAddCommGroup [OpensMeasurableSpace E] :
    NormedAddCommGroup (VarExpW1p Ω p μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : VarExpW1p Ω p μ → ℝ)
      map_zero' := by simp [norm_def]
      neg' := fun u ↦ by simp [norm_def]
      add_le' := fun u v ↦ by
        rw [norm_def, norm_def, norm_def, value_add, gradient_add]
        linarith [norm_add_le u.value v.value, norm_add_le u.gradient v.gradient]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        rw [norm_def] at hu
        have hv : ‖u.value‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg u.gradient]) (norm_nonneg _)
        have hg : ‖u.gradient‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg u.value]) (norm_nonneg _)
        exact ext (norm_eq_zero.1 hv) (norm_eq_zero.1 hg) }

/-- The `L^{p(·)}(Ω, μ)` norm of the value is bounded by the `VarExpW1p` norm. -/
theorem norm_value_le (u : VarExpW1p Ω p μ) : ‖u.value‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The `L^{p(·)}(Ω, μ)` norm of the weak gradient is bounded by the `VarExpW1p` norm. -/
theorem norm_gradient_le (u : VarExpW1p Ω p μ) : ‖u.gradient‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

variable [OpensMeasurableSpace E]

/-- Real module structure on `VarExpW1p Ω p μ`. -/
instance instModule : Module ℝ (VarExpW1p Ω p μ) where
  one_smul u := ext (one_smul _ _) (one_smul _ _)
  mul_smul a b u := ext (mul_smul a b u.value) (by simp [gradient_smul, mul_smul])
  smul_zero a := ext (smul_zero _) (smul_zero _)
  smul_add a u v := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul a b u := ext (add_smul a b u.value) (by simp [gradient_smul, add_smul])
  zero_smul u := ext (zero_smul _ _) (zero_smul _ _)

/-- Normed real vector space structure on `VarExpW1p Ω p μ`. -/
instance instNormedSpace : NormedSpace ℝ (VarExpW1p Ω p μ) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, value_smul, gradient_smul, norm_smul, norm_smul, ← mul_add]

/-- Continuous linear projection from `VarExpW1p Ω p μ` onto its `VarExpLp ℝ` value component. -/
def valueL : VarExpW1p Ω p μ →L[ℝ] VarExpLp ℝ p (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := value
      map_add' := value_add
      map_smul' := value_smul }
    1 (fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_value_le u)

/-- Applying `VarExpW1p.valueL` yields `VarExpW1p.value`. -/
@[simp] theorem valueL_apply (u : VarExpW1p Ω p μ) : valueL u = u.value := by
  rw [valueL, LinearMap.mkContinuous_apply]; rfl

/-- Continuous linear projection from `VarExpW1p Ω p μ` onto its `VarExpLp E` weak-gradient
component. -/
def gradientL : VarExpW1p Ω p μ →L[ℝ] VarExpLp E p (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := gradient
      map_add' := gradient_add
      map_smul' := gradient_smul }
    1 (fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_gradient_le u)

/-- Applying `VarExpW1p.gradientL` yields `VarExpW1p.gradient`. -/
@[simp] theorem gradientL_apply (u : VarExpW1p Ω p μ) : gradientL u = u.gradient := by
  rw [gradientL, LinearMap.mkContinuous_apply]; rfl

/-- Convergence in `VarExpW1p Ω p μ` is equivalent to joint convergence of the value and weak
gradient in `VarExpLp`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → VarExpW1p Ω p μ}
    {u₀ : VarExpW1p Ω p μ} :
    Tendsto u l (𝓝 u₀) ↔
      Tendsto (fun i ↦ (u i).value) l (𝓝 u₀.value) ∧
        Tendsto (fun i ↦ (u i).gradient) l (𝓝 u₀.gradient) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hv, hg⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, valueL_apply] using (valueL.continuous.tendsto u₀).comp h
  · simpa only [Function.comp_def, gradientL_apply] using
      (gradientL.continuous.tendsto u₀).comp h
  · rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
    simpa only [norm_def, value_sub, gradient_sub, add_zero] using hv.add hg

end NormedSpace

/-- Norm of `VarExpW1p.mkOfGrad` in terms of unbundled `varExpNorm`. -/
@[simp]
theorem norm_mkOfGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {Ω : Opens E} {p : E → ℝ} {μ : Measure E} {u : E → ℝ} {g : E → E}
    (hu : MemVarExpLp p u (μ.restrict Ω)) (hg : MemVarExpLp p g (μ.restrict Ω))
    (hw : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    [Fact (AEMeasurable p (μ.restrict Ω))] [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)] :
    ‖mkOfGrad hu hg hw‖ = varExpNorm p u (μ.restrict Ω) + varExpNorm p g (μ.restrict Ω) := by
  simp [norm_def]

section Completeness

/-- **Banach completeness of `VarExpW1p Ω p μ`.** Whenever `E` is complete and `μ` is locally
finite, the weak-derivative graph in `VarExpLp ℝ p (μ.restrict Ω) × VarExpLp E p (μ.restrict Ω)`
is closed, making `VarExpW1p Ω p μ` a complete normed space with no upper bound on `p`. -/
instance instCompleteSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {p : E → ℝ}
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {_ : Fact (AEMeasurable p (μ.restrict Ω))} {_ : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)} :
    CompleteSpace (VarExpW1p Ω p μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete (valueL.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₀, hg₀⟩ :=
    cauchySeq_tendsto_of_complete (gradientL.uniformContinuous.comp_cauchySeq hu)
  have hv₀' : Tendsto (fun n ↦ (u n).value) atTop (𝓝 v₀) := by
    simpa only [Function.comp_def, valueL_apply] using hv₀
  have hg₀' : Tendsto (fun n ↦ (u n).gradient) atTop (𝓝 g₀) := by
    simpa only [Function.comp_def, gradientL_apply] using hg₀
  have hw₀ : TauCeti.HasWeakFDerivOn μ Ω v₀ (fun x ↦ innerSL ℝ (g₀ x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hg_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g₀ x) v) Ω μ := by
      intro x hx
      obtain ⟨t, ht, hint⟩ := VarExpLp.locallyIntegrableOn g₀ x hx
      refine ⟨t, ht, ?_⟩
      exact ((innerSL ℝ v).integrable_comp hint).congr
        (ae_of_all _ fun y ↦ by simp [innerSL_apply_apply, real_inner_comm])
    refine ⟨inferInstance, VarExpLp.locallyIntegrableOn v₀, hg_loc, fun φ ↦ ?_⟩
    let dφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v φ
    have hdφ_eq : (dφ : E → ℝ) = fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    have h_lhs : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (u n).value x ∂μ)
        atTop (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • v₀ x ∂μ)) := by
      simpa only [hdφ_eq] using tendsto_integral_smul_varExpLp dφ.continuous
        dφ.hasCompactSupport dφ.tsupport_subset hv₀'
    have h_grad : Tendsto (fun n ↦ ∫ x, (φ : E → ℝ) x • (u n).gradient x ∂μ)
        atTop (𝓝 (∫ x, (φ : E → ℝ) x • g₀ x ∂μ)) :=
      tendsto_integral_smul_varExpLp φ.continuous φ.hasCompactSupport φ.tsupport_subset hg₀'
    have h_comm : ∀ g : VarExpLp E p (μ.restrict Ω),
        -∫ x, (φ : E → ℝ) x • innerSL ℝ (g x) v ∂μ =
          -(innerSL ℝ v) (∫ x, (φ : E → ℝ) x • g x ∂μ) := fun g ↦ by
      congr 1
      have hint_g : Integrable (fun x ↦ (φ : E → ℝ) x • g x) μ :=
        (VarExpLp.locallyIntegrableOn g).integrable_smul_left_of_hasCompactSupport φ.continuous
          φ.hasCompactSupport φ.tsupport_subset
      rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_g]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [innerSL_apply_apply, real_inner_comm]
    have h_rhs : Tendsto (fun n ↦ -∫ x, (φ : E → ℝ) x • innerSL ℝ ((u n).gradient x) v ∂μ)
        atTop (𝓝 (-∫ x, (φ : E → ℝ) x • innerSL ℝ (g₀ x) v ∂μ)) := by
      simp_rw [h_comm]
      exact ((innerSL ℝ v).continuous.tendsto _ |>.comp h_grad).neg
    have h_eq : (fun n ↦ ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (u n).value x ∂μ) =
        fun n ↦ -∫ x, (φ : E → ℝ) x • innerSL ℝ ((u n).gradient x) v ∂μ :=
      funext fun n ↦
        ((u n).hasWeakFDerivOn.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φ
    exact tendsto_nhds_unique h_lhs (h_eq ▸ h_rhs)
  exact ⟨⟨v₀, g₀, hw₀⟩, tendsto_iff.2 ⟨hv₀', hg₀'⟩⟩

end Completeness

end VarExpW1p

end BundledSpace

section ConstantAndIntersection

/-- Modular bound on the value component for $u \in W^{1,p^-}(\Omega) \cap W^{1,p^+}(\Omega)$:
`ρ_{p(·)}(u) ≤ ∫_Ω |u|^{p⁻} + ∫_Ω |u|^{p⁺}`. -/
theorem varExpModular_value_w1p_le_of_between {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Opens E}
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ} {pMinus pPlus : ℝ}
    {_ : Fact (1 ≤ ENNReal.ofReal pMinus)} {_ : Fact (1 ≤ ENNReal.ofReal pPlus)}
    (hp_bounds : ∀ᵐ x ∂μ.restrict Ω, pMinus ≤ p x ∧ p x ≤ pPlus)
    (uMinus : TauCeti.W1p μ Ω (ENNReal.ofReal pMinus))
    (uPlus : TauCeti.W1p μ Ω (ENNReal.ofReal pPlus))
    (hval : TauCeti.W1p.value uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.value uPlus) :
    varExpModular p (TauCeti.W1p.value uMinus) (μ.restrict Ω) ≤
      ∫⁻ x in Ω, ‖TauCeti.W1p.value uMinus x‖ₑ ^ pMinus ∂μ +
        ∫⁻ x in Ω, ‖TauCeti.W1p.value uPlus x‖ₑ ^ pPlus ∂μ := by
  refine (varExpModular_le_add_of_between hp_bounds
    (Lp.aestronglyMeasurable (TauCeti.W1p.value uMinus))).trans_eq ?_
  congr 1
  exact lintegral_congr_ae (hval.mono fun _ hx ↦ by dsimp only; rw [hx])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Constant-exponent consistency with `TauCeti.W1p`.** For any constant exponent `q ≥ 1`,
`MemVarExpW1p Ω (fun _ ↦ q) u μ` holds if and only if `u` is represented almost everywhere on
`Ω` by an element of `TauCeti.W1p μ Ω (ENNReal.ofReal q)`. -/
theorem memVarExpW1p_const_iff (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] {u : E → ℝ} :
    MemVarExpW1p Ω (fun _ ↦ q) u μ ↔
      ∃ U : TauCeti.W1p μ Ω (ENNReal.ofReal q), TauCeti.W1p.value U =ᵐ[μ.restrict Ω] u := by
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.1 Fact.out
  constructor
  · rintro ⟨hu, g, hg, hw⟩
    rw [memVarExpLp_const_iff hq] at hu hg
    have hD : MemLp (fun x ↦ innerSL ℝ (g x)) (ENNReal.ofReal q) (μ.restrict Ω) :=
      hg.of_le ((InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable
        hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)
    obtain ⟨U, hU, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD hw
    exact ⟨U, hU⟩
  · rintro ⟨U, hU⟩
    have hv : MemVarExpLp (fun _ ↦ q) (TauCeti.W1p.value U) (μ.restrict Ω) :=
      (memVarExpLp_const_iff hq).2 (Lp.memLp (TauCeti.W1p.value U))
    have hg : MemVarExpLp (fun _ ↦ q) (TauCeti.W1p.gradient U) (μ.restrict Ω) :=
      (memVarExpLp_const_iff hq).2 (Lp.memLp (TauCeti.W1p.gradient U))
    exact MemVarExpW1p.congr_ae ⟨hv, _, hg, TauCeti.W1p.hasWeakFDerivOn U⟩ hU

/-- **Topological linear isomorphism between `VarExpW1p Ω (fun _ ↦ q) μ` and `TauCeti.W1p`.**
When `p(x) ≡ q ≥ 1` is constant, `VarExpW1p` and `TauCeti.W1p` are isomorphic Banach spaces with
`‖equivW1pConst q u‖ ≤ ‖u‖` and
`‖(equivW1pConst q).symm U‖ = ‖W1p.value U‖ + ‖W1p.gradient U‖`. -/
def VarExpW1p.equivW1pConst (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (AEMeasurable (fun _ : E ↦ q) (μ.restrict Ω))]
    [Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ (fun _ : E ↦ q) x)] :
    VarExpW1p Ω (fun _ ↦ q) μ ≃L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal q) := by
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.1 Fact.out
  let toW1pFun : VarExpW1p Ω (fun _ ↦ q) μ → TauCeti.W1p μ Ω (ENNReal.ofReal q) := fun u ↦
    let hv : MemLp u.value (ENNReal.ofReal q) (μ.restrict Ω) :=
      (memVarExpLp_const_iff hq).1 (VarExpLp.memVarExpLp u.value)
    let hg : MemLp u.gradient (ENNReal.ofReal q) (μ.restrict Ω) :=
      (memVarExpLp_const_iff hq).1 (VarExpLp.memVarExpLp u.gradient)
    TauCeti.W1p.mk (hv.toLp u.value) (hg.toLp u.gradient)
      ((u.hasWeakFDerivOn.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
        (innerSL_congr_ae hg.coeFn_toLp.symm))
  let ofW1pFun : TauCeti.W1p μ Ω (ENNReal.ofReal q) → VarExpW1p Ω (fun _ ↦ q) μ := fun U ↦
    VarExpW1p.mkOfGrad
      ((memVarExpLp_const_iff hq).2 (Lp.memLp (TauCeti.W1p.value U)))
      ((memVarExpLp_const_iff hq).2 (Lp.memLp (TauCeti.W1p.gradient U)))
      (TauCeti.W1p.hasWeakFDerivOn U)
  have hval_to : ∀ u : VarExpW1p Ω (fun _ ↦ q) μ,
      ⇑(TauCeti.W1p.value (toW1pFun u)) =ᵐ[μ.restrict Ω] ⇑u.value := fun u ↦ by
    dsimp only [toW1pFun]
    rw [TauCeti.W1p.value_mk]
    exact MemLp.coeFn_toLp _
  have hgrad_to : ∀ u : VarExpW1p Ω (fun _ ↦ q) μ,
      ⇑(TauCeti.W1p.gradient (toW1pFun u)) =ᵐ[μ.restrict Ω] ⇑u.gradient := fun u ↦ by
    dsimp only [toW1pFun]
    rw [TauCeti.W1p.gradient_mk]
    exact MemLp.coeFn_toLp _
  have h_left : Function.LeftInverse ofW1pFun toW1pFun := fun u ↦
    VarExpW1p.ext_value (VarExpLp.ext ((VarExpW1p.coeFn_value_mkOfGrad _ _ _).trans (hval_to u)))
  have h_right : Function.RightInverse ofW1pFun toW1pFun := fun U ↦
    TauCeti.W1p.ext_value (Lp.ext ((hval_to (ofW1pFun U)).trans
      (VarExpW1p.coeFn_value_mkOfGrad _ _ _)))
  let e : VarExpW1p Ω (fun _ ↦ q) μ ≃ₗ[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal q) :=
    { toFun := toW1pFun
      invFun := ofW1pFun
      left_inv := h_left
      right_inv := h_right
      map_add' := fun u v ↦ TauCeti.W1p.ext_value <| Lp.ext <|
        (hval_to (u + v)).trans ((VarExpLp.coeFn_add u.value v.value).trans
          (((hval_to u).symm.add (hval_to v).symm).trans
            (TauCeti.W1p.value_add_ae (toW1pFun u) (toW1pFun v)).symm))
      map_smul' := fun c u ↦ TauCeti.W1p.ext_value <| Lp.ext <|
        (hval_to (c • u)).trans ((VarExpLp.coeFn_smul c u.value).trans
          (((hval_to u).symm.const_smul c).trans
            (TauCeti.W1p.value_smul_ae c (toW1pFun u)).symm)) }
  refine e.toContinuousLinearEquivOfBounds 1 2 (fun u ↦ ?_) (fun U ↦ ?_)
  · rw [one_mul]
    refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient (e u)).trans_eq ?_
    have hnv : ‖TauCeti.W1p.value (toW1pFun u)‖ = ‖u.value‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hval_to u), VarExpLp.norm_def, varExpNorm_def,
        eVarExpNorm_const hq (VarExpLp.aestronglyMeasurable u.value)]
    have hng : ‖TauCeti.W1p.gradient (toW1pFun u)‖ = ‖u.gradient‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hgrad_to u), VarExpLp.norm_def, varExpNorm_def,
        eVarExpNorm_const hq (VarExpLp.aestronglyMeasurable u.gradient)]
    change ‖TauCeti.W1p.value (toW1pFun u)‖ + ‖TauCeti.W1p.gradient (toW1pFun u)‖ = ‖u‖
    rw [hnv, hng, VarExpW1p.norm_def]
  · change ‖ofW1pFun U‖ ≤ 2 * ‖U‖
    rw [VarExpW1p.norm_mkOfGrad, varExpNorm_def, varExpNorm_def,
      eVarExpNorm_const hq (Lp.aestronglyMeasurable _),
      eVarExpNorm_const hq (Lp.aestronglyMeasurable _), ← Lp.norm_def, ← Lp.norm_def]
    linarith [TauCeti.W1p.norm_value_le U, TauCeti.W1p.norm_gradient_le U]

/-- Modular bound on the weak-gradient component for
$u \in W^{1,p^-}(\Omega) \cap W^{1,p^+}(\Omega)$:
`ρ_{p(·)}(∇u) ≤ ∫_Ω ‖∇u‖^{p⁻} + ∫_Ω ‖∇u‖^{p⁺}`. -/
theorem varExpModular_gradient_w1p_le_of_between {p : E → ℝ} {pMinus pPlus : ℝ}
    {_ : Fact (1 ≤ ENNReal.ofReal pMinus)} {_ : Fact (1 ≤ ENNReal.ofReal pPlus)}
    (hp_bounds : ∀ᵐ x ∂μ.restrict Ω, pMinus ≤ p x ∧ p x ≤ pPlus)
    (uMinus : TauCeti.W1p μ Ω (ENNReal.ofReal pMinus))
    (uPlus : TauCeti.W1p μ Ω (ENNReal.ofReal pPlus))
    (hval : TauCeti.W1p.value uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.value uPlus) :
    varExpModular p (TauCeti.W1p.gradient uMinus) (μ.restrict Ω) ≤
      ∫⁻ x in Ω, ‖TauCeti.W1p.gradient uMinus x‖ₑ ^ pMinus ∂μ +
        ∫⁻ x in Ω, ‖TauCeti.W1p.gradient uPlus x‖ₑ ^ pPlus ∂μ := by
  have hgrad : TauCeti.W1p.gradient uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.gradient uPlus :=
    ae_eq_of_hasWeakFDerivOn_innerSL ((TauCeti.W1p.hasWeakFDerivOn uMinus).congr_ae hval)
      (TauCeti.W1p.hasWeakFDerivOn uPlus)
  refine (varExpModular_le_add_of_between hp_bounds
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient uMinus))).trans_eq ?_
  congr 1
  exact lintegral_congr_ae (hgrad.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- **Intersection inclusion**
$W^{1,p^-}(\Omega) \cap W^{1,p^+}(\Omega) \subseteq W^{1,p(\cdot)}(\Omega)$ whenever
`1 ≤ pMinus ≤ p x ≤ pPlus` `μ.restrict Ω`-a.e. -/
theorem memVarExpW1p_of_w1p_of_between {p : E → ℝ} {pMinus pPlus : ℝ}
    {hpm_fact : Fact (1 ≤ ENNReal.ofReal pMinus)} {_ : Fact (1 ≤ ENNReal.ofReal pPlus)}
    (hp_bounds : ∀ᵐ x ∂μ.restrict Ω, pMinus ≤ p x ∧ p x ≤ pPlus)
    (uMinus : TauCeti.W1p μ Ω (ENNReal.ofReal pMinus))
    (uPlus : TauCeti.W1p μ Ω (ENNReal.ofReal pPlus))
    (hval : TauCeti.W1p.value uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.value uPlus) :
    MemVarExpW1p Ω p (TauCeti.W1p.value uMinus) μ := by
  have hpm : 1 ≤ pMinus := ENNReal.one_le_ofReal.1 hpm_fact.out
  have hgrad : TauCeti.W1p.gradient uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.gradient uPlus :=
    ae_eq_of_hasWeakFDerivOn_innerSL ((TauCeti.W1p.hasWeakFDerivOn uMinus).congr_ae hval)
      (TauCeti.W1p.hasWeakFDerivOn uPlus)
  have hv : MemVarExpLp p (TauCeti.W1p.value uMinus) (μ.restrict Ω) :=
    memVarExpLp_of_memLp_of_between hpm hp_bounds (Lp.memLp (TauCeti.W1p.value uMinus))
      ((Lp.memLp (TauCeti.W1p.value uPlus)).ae_eq hval.symm)
  have hg : MemVarExpLp p (TauCeti.W1p.gradient uMinus) (μ.restrict Ω) :=
    memVarExpLp_of_memLp_of_between hpm hp_bounds (Lp.memLp (TauCeti.W1p.gradient uMinus))
      ((Lp.memLp (TauCeti.W1p.gradient uPlus)).ae_eq hgrad.symm)
  exact ⟨hv, TauCeti.W1p.gradient uMinus, hg, TauCeti.W1p.hasWeakFDerivOn uMinus⟩

/-- Bundled element of `VarExpW1p Ω p μ` induced by a pair in
$W^{1,p^-}(\Omega) \cap W^{1,p^+}(\Omega)$. -/
def VarExpW1p.ofW1pBetween {p : E → ℝ} {pMinus pPlus : ℝ}
    {hp_meas : Fact (AEMeasurable p (μ.restrict Ω))}
    {hp_one : Fact (∀ᵐ x ∂μ.restrict Ω, 1 ≤ p x)}
    {hpm_fact : Fact (1 ≤ ENNReal.ofReal pMinus)} {_ : Fact (1 ≤ ENNReal.ofReal pPlus)}
    (hp_bounds : ∀ᵐ x ∂μ.restrict Ω, pMinus ≤ p x ∧ p x ≤ pPlus)
    (uMinus : TauCeti.W1p μ Ω (ENNReal.ofReal pMinus))
    (uPlus : TauCeti.W1p μ Ω (ENNReal.ofReal pPlus))
    (hval : TauCeti.W1p.value uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.value uPlus) :
    VarExpW1p Ω p μ := by
  let _ := hp_meas; let _ := hp_one
  have hpm : 1 ≤ pMinus := ENNReal.one_le_ofReal.1 hpm_fact.out
  have hgrad : TauCeti.W1p.gradient uMinus =ᵐ[μ.restrict Ω] TauCeti.W1p.gradient uPlus :=
    ae_eq_of_hasWeakFDerivOn_innerSL ((TauCeti.W1p.hasWeakFDerivOn uMinus).congr_ae hval)
      (TauCeti.W1p.hasWeakFDerivOn uPlus)
  exact VarExpW1p.mkOfGrad
    (memVarExpLp_of_memLp_of_between hpm hp_bounds (Lp.memLp (TauCeti.W1p.value uMinus))
      ((Lp.memLp (TauCeti.W1p.value uPlus)).ae_eq hval.symm))
    (memVarExpLp_of_memLp_of_between hpm hp_bounds (Lp.memLp (TauCeti.W1p.gradient uMinus))
      ((Lp.memLp (TauCeti.W1p.gradient uPlus)).ae_eq hgrad.symm))
    (TauCeti.W1p.hasWeakFDerivOn uMinus)

end ConstantAndIntersection

section Witnesses

/-- **Positive non-vacuity witness with nonzero weak gradient.** For any measurable exponent
`p : ℝ → ℝ` satisfying `1 ≤ p x` a.e., there exists `u : VarExpW1p (⊤ : Opens ℝ) p volume`
with `u ≠ 0` and `u.gradient ≠ 0`. -/
theorem exists_gradient_ne_zero_varExpW1p_real (p : ℝ → ℝ)
    [Fact (AEMeasurable p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))]
    [hp_one : Fact (∀ᵐ x ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), 1 ≤ p x)] :
    ∃ u : VarExpW1p (⊤ : Opens ℝ) p (volume : Measure ℝ), u ≠ 0 ∧ u.gradient ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_c1 : ContDiff ℝ (1 : ℕ) b := b.contDiff
  have hb_supp : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hp_vol : ∀ᵐ x ∂(volume : Measure ℝ), 1 ≤ p x := by
    have h := hp_one.out
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  have hmem : MemVarExpW1p (⊤ : Opens ℝ) p b (volume : Measure ℝ) :=
    MemVarExpW1p.of_hasCompactSupport hp_vol hb_c1 hb_supp
  let u := hmem.toVarExpW1p
  have hu_val : ⇑u.value =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (b : ℝ → ℝ) :=
    VarExpW1p.coeFn_value_toVarExpW1p hmem
  have hg_grad : ⇑u.gradient =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] ∇ (b : ℝ → ℝ) :=
    ae_eq_of_hasWeakFDerivOn_innerSL (u.hasWeakFDerivOn.congr_ae hu_val)
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hb_c1.contDiffOn)
  have hg_ne : u.gradient ≠ 0 := by
    intro hg0
    have hae0 : ∇ (b : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      have h1 := hg_grad.symm.trans ((VarExpLp.ext_iff.1 hg0).trans VarExpLp.coeFn_zero)
      rwa [Opens.coe_top, Measure.restrict_univ] at h1
    have hcont : Continuous (∇ (b : ℝ → ℝ)) :=
      (InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp (hb_c1.continuous_fderiv one_ne_zero)
    have hgrad0 : ∀ x : ℝ, ∇ (b : ℝ → ℝ) x = 0 := fun x ↦
      congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae0) x
    have hfderiv0 : ∀ x : ℝ, fderiv ℝ (b : ℝ → ℝ) x = 0 := fun x ↦ by
      rw [← toDual_gradient, hgrad0 x, map_zero]
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope (f := (b : ℝ → ℝ))
      (f' := deriv (b : ℝ → ℝ)) (by norm_num : (0 : ℝ) < 2) hb_c1.continuous.continuousOn
      (fun x _ ↦ (hb_c1.differentiable one_ne_zero x).hasDerivAt)
    have hc_zero : deriv (b : ℝ → ℝ) c = 0 := by
      rw [((hb_c1.differentiable one_ne_zero c).hasFDerivAt.hasDerivAt).deriv,
        hfderiv0 c, zero_apply]
    have hb0 : (b : ℝ → ℝ) 0 = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    have hb2 : (b : ℝ → ℝ) 2 = 0 := b.zero_of_le_dist (by norm_num [b])
    linarith
  exact ⟨u, fun hu0 ↦ hg_ne (by simp [hu0]), hg_ne⟩

/-- `VarExpW1p (⊤ : Opens ℝ) p volume` is nontrivial for every measurable exponent `p ≥ 1` a.e. -/
theorem nontrivial_varExpW1p_real (p : ℝ → ℝ)
    [Fact (AEMeasurable p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))]
    [Fact (∀ᵐ x ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), 1 ≤ p x)] :
    Nontrivial (VarExpW1p (⊤ : Opens ℝ) p (volume : Measure ℝ)) := by
  obtain ⟨u, hu, _⟩ := exists_gradient_ne_zero_varExpW1p_real p
  exact ⟨⟨u, 0, hu⟩⟩

/-- **Negative sharpness witness:** the constant function `1 : ℝ → ℝ` has zero gradient on `ℝ`
yet fails `MemVarExpW1p (⊤ : Opens ℝ) p · volume` whenever `1 ≤ p x ≤ pPlus` a.e. -/
theorem not_memVarExpW1p_const_one_real {p : ℝ → ℝ} {pPlus : ℝ}
    (hp_meas : AEMeasurable p (volume : Measure ℝ))
    (hp_bounds : ∀ᵐ x ∂(volume : Measure ℝ), 1 ≤ p x ∧ p x ≤ pPlus) :
    ¬ MemVarExpW1p (⊤ : Opens ℝ) p (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
  intro h
  have hlp := h.memVarExpLp
  rw [show ((⊤ : Opens ℝ) : Set ℝ) = Set.univ from rfl, Measure.restrict_univ] at hlp
  exact not_memVarExpLp_const_one_real hp_meas hp_bounds hlp

end Witnesses

end MeasureTheory
