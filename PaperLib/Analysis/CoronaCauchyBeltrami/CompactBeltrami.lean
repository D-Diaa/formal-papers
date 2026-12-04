module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothInverse
public import PaperLib.Analysis.CoronaCauchyBeltrami.SobolevArea
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Compactly Supported `L^∞` Beltrami Homeomorphisms

Given an arbitrary compactly supported `k`-Beltrami coefficient `μ` (`0 ≤ k < 1`), this module
constructs a global quasiconformal homeomorphism `f : ℂ ≃ₜ ℂ` satisfying
`IsCompactBeltramiSolution k μ f`, together with Lusin's `(N)` property for both `f` and
`f.symm`, the exact planar area formula, and a `C¹` approximating sequence `u n → f` converging
locally uniformly with `fderiv ℝ (u n) → fderiv ℝ f` in `L¹_loc`.

The proof mollifies `μ` by radial smooth bump kernels, applies
`Complex.exists_smoothCompactBeltrami_homeomorph` and
`Complex.exists_smoothCompactBeltrami_inverse_uniform_bounds`, passes to the `Lᵖ` (`p > 2`)
Beurling–Cauchy limit using dominated convergence, and invokes the equicontinuity, Lusin `(N)`,
area-formula, and `IsACLOn` permanence theorems from `SobolevArea`.
-/

open scoped ComplexConjugate Convolution ENNReal NNReal Pointwise Topology
open Bornology Filter MeasureTheory Metric Set TopologicalSpace

namespace Complex

@[expose] public section

/-! ### Part 1: Smooth mollification of compactly supported `L^∞` Beltrami coefficients -/

/-- Smooth radial mollification of a compactly supported `k`-Beltrami coefficient `μ` with
`tsupport μ ⊆ closedBall 0 R`, producing `C¹` Beltrami coefficients `μₙ` bounded by `k`,
supported in `closedBall 0 (R + 1)`, and converging to `μ` almost everywhere. -/
private theorem exists_mollified_beltrami {k R : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) (hR : tsupport μ ⊆ closedBall (0 : ℂ) R) :
    ∃ μₙ : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ 1 (μₙ n)) ∧
      (∀ n z, ‖μₙ n z‖ ≤ k) ∧
      (∀ n, Function.support (μₙ n) ⊆ closedBall (0 : ℂ) (R + 1)) ∧
      (∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μₙ n z) atTop (𝓝 (μ z))) := by
  classical
  have hk : 0 ≤ k := hμ.isBeltramiCoeff.nonneg
  let μ' : ℂ → ℂ := hμ.aestronglyMeasurable.mk μ
  have hμ'_meas : StronglyMeasurable μ' := hμ.aestronglyMeasurable.stronglyMeasurable_mk
  have hμ'_ae : μ =ᵐ[volume] μ' := hμ.aestronglyMeasurable.ae_eq_mk
  let S : Set ℂ := closedBall (0 : ℂ) R ∩ {z : ℂ | ‖μ' z‖ ≤ k}
  have hS_meas : MeasurableSet S :=
    measurableSet_closedBall.inter (hμ'_meas.measurable.norm measurableSet_Iic)
  let μ0 : ℂ → ℂ := S.indicator μ'
  have hμ0_meas : StronglyMeasurable μ0 := hμ'_meas.indicator hS_meas
  have hμ0_b : ∀ z : ℂ, ‖μ0 z‖ ≤ k := fun z ↦ by
    by_cases hz : z ∈ S
    · simp only [μ0, indicator_of_mem hz]; exact hz.2
    · simp only [μ0, indicator_of_notMem hz, norm_zero]; exact hk
  have hμ0_supp : Function.support μ0 ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
    by_contra hnot
    apply hz
    exact indicator_of_notMem (fun (hmem : z ∈ S) ↦ hnot hmem.1) _
  have hμ0_ae : μ0 =ᵐ[volume] μ := by
    filter_upwards [hμ'_ae, hμ.ae_norm_le] with z hzeq hzle
    by_cases hzR : z ∈ closedBall (0 : ℂ) R
    · have hzS : z ∈ S := ⟨hzR, by change ‖μ' z‖ ≤ k; rwa [← hzeq]⟩
      simp only [μ0, indicator_of_mem hzS, ← hzeq]
    · have hμ_zero : μ z = 0 := by
        by_contra hne
        exact hzR (hR (subset_tsupport μ hne))
      simp only [μ0, hμ_zero, indicator_of_notMem (fun (hmem : z ∈ S) ↦ hzR hmem.1)]
  have hμ0_int : Integrable μ0 volume := by
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hbd : IntegrableOn μ0 (closedBall (0 : ℂ) R) volume :=
      (integrable_const k).mono' hμ0_meas.aestronglyMeasurable.restrict
        (Eventually.of_forall hμ0_b)
    rw [← integrable_indicator_iff measurableSet_closedBall] at hbd
    refine hbd.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · simp [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz]
      symm; by_contra hne; exact hz (hμ0_supp hne)
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_ratio : ∀ n, (φ n).rOut ≤ 2 * (φ n).rIn := fun n ↦ by
    change 1 / ((n : ℝ) + 1) ≤ 2 * ((1 / ((n : ℝ) + 1)) / 2)
    linarith
  let μₙ : ℕ → ℂ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] μ0
  refine ⟨μₙ, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((φ n).hasCompactSupport_normed).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed
      hμ0_int.locallyIntegrable
  · intro n z
    have hφ_int : Integrable ((φ n).normed volume) volume :=
      ((φ n).contDiff_normed (n := (0 : ℕ∞))).continuous.integrable_of_hasCompactSupport
        ((φ n).hasCompactSupport_normed)
    calc ‖μₙ n z‖
        = ‖∫ t, (φ n).normed volume t • μ0 (z - t) ∂volume‖ := rfl
      _ ≤ ∫ t, ‖(φ n).normed volume t • μ0 (z - t)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, (φ n).normed volume t * k ∂volume := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ norm_nonneg _)
            (hφ_int.mul_const k) (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hμ0_b _) ((φ n).nonneg_normed t)
      _ = (∫ t, (φ n).normed volume t ∂volume) * k := integral_mul_const _ _
      _ = k := by rw [(φ n).integral_normed, one_mul]
  · intro n z hz
    have hmem : z ∈ tsupport ((φ n).normed volume) + tsupport μ0 :=
      Set.add_subset_add (subset_tsupport _) (subset_tsupport _)
        (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz)
    rcases Set.mem_add.1 hmem with ⟨x, hx, y, hy, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by
      rw [(φ n).tsupport_normed_eq] at hx
      have hxb := mem_closedBall_zero_iff.1 hx
      have hle1 : (φ n).rOut ≤ 1 := by
        change 1 / ((n : ℝ) + 1) ≤ 1
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact hxb.trans hle1
    have hy' : ‖y‖ ≤ R := by
      have hts : tsupport μ0 ⊆ closedBall (0 : ℂ) R :=
        closure_minimal hμ0_supp isClosed_closedBall
      exact mem_closedBall_zero_iff.1 (hts hy)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le x y).trans (by linarith)
  · have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      hφ_lim (Eventually.of_forall hφ_ratio) hμ0_int.locallyIntegrable
    filter_upwards [hae, hμ0_ae] with z hz hzeq
    rwa [hzeq] at hz

/-! ### Part 2: Additivity of `cauchyTransform` and `Lᵖ` convergence of Beltrami sources -/

/-- Linearity in subtraction for the Cauchy transform of compactly supported `Lᵖ` data
(`p > 2`). -/
private theorem cauchyTransform_sub_of_memLp {p : ℝ≥0∞} (hp2 : 2 < p) {R : ℝ}
    {h₁ h₂ : ℂ → ℂ} (hh₁ : MemLp h₁ p volume)
    (hsupp₁ : Function.support h₁ ⊆ closedBall (0 : ℂ) R)
    (hh₂ : MemLp h₂ p volume)
    (hsupp₂ : Function.support h₂ ⊆ closedBall (0 : ℂ) R) (w : ℂ) :
    TauCeti.cauchyTransform h₁ w - TauCeti.cauchyTransform h₂ w =
      TauCeti.cauchyTransform (h₁ - h₂) w := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2.le
  set q : ℝ≥0∞ := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hq2 : q < 2 := by
    have hinv : p⁻¹ + q⁻¹ = 1 := hconj.inv_add_inv_eq_one
    have hp_inv_lt : p⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 hp2
    have hq_inv_gt : (2 : ℝ≥0∞)⁻¹ < q⁻¹ := by
      have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      by_contra hle
      push Not at hle
      have : p⁻¹ + q⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by norm_num) hle) hp_inv_lt hle
      rw [hinv, h2] at this
      exact lt_irrefl 1 this
    exact ENNReal.inv_lt_inv.1 hq_inv_gt
  have hi₁ : Integrable (fun z ↦ (w - z)⁻¹ • h₁ z) volume :=
    TauCeti.integrable_sub_inv_smul_of_memLp hq2 hh₁ hsupp₁ w
  have hi₂ : Integrable (fun z ↦ (w - z)⁻¹ • h₂ z) volume :=
    TauCeti.integrable_sub_inv_smul_of_memLp hq2 hh₂ hsupp₂ w
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
    TauCeti.cauchyTransform_apply, ← smul_sub, ← integral_sub hi₁ hi₂]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.sub_apply, smul_eq_mul]
  ring

/-- Dominated convergence for Beltrami `Lᵖ` sources: if `μₙ → μ` a.e. with uniform
bound `‖μₙ‖ ≤ k` and support in `closedBall 0 R₁`, then the `Lᵖ` fixed points
`hLpₙ` converge in `Lᵖ(ℂ)` to `hLp`. -/
private theorem tendsto_beltramiSource_of_ae_tendsto
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : (2 : ℝ≥0) < p)
    {k R₁ : ℝ} (hk : 0 ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top‖ < 1)
    {μ : ℂ → ℂ} {μₙ : ℕ → ℂ → ℂ}
    (hμ_m : AEStronglyMeasurable μ volume) (hμ_b : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hμ_supp : Function.support μ ⊆ closedBall (0 : ℂ) R₁)
    (hμₙ_m : ∀ n, AEStronglyMeasurable (μₙ n) volume)
    (hμₙ_b : ∀ n z, ‖μₙ n z‖ ≤ k)
    (hμₙ_supp : ∀ n, Function.support (μₙ n) ⊆ closedBall (0 : ℂ) R₁)
    (hμₙ_ae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μₙ n z) atTop (𝓝 (μ z)))
    {hLp : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)}
    {hLpₙ : ℕ → Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)}
    (hh_eq : (hLp : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * (1 + TauCeti.beurlingLp (F := ℂ)
      (p : ℝ≥0∞) (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2)
      ENNReal.coe_ne_top hLp z))
    (hhₙ_eq : ∀ n, (hLpₙ n : ℂ → ℂ) =ᵐ[volume] fun z ↦ μₙ n z * (1 +
      TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2)
      ENNReal.coe_ne_top (hLpₙ n) z)) :
    Tendsto (fun n ↦ ‖hLpₙ n - hLp‖) atTop (𝓝 0) := by
  have hp2' : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hp1' : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := lt_trans (by norm_num) hp2'
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1').ne'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hp_pos : 0 < (p : ℝ) := by
    exact_mod_cast (show (0 : ℝ≥0) < p from lt_trans (by norm_num) hp2)
  set Bp := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1' hptop
  set v : ℂ → ℂ := fun z ↦ 1 + Bp hLp z
  set B : Set ℂ := closedBall (0 : ℂ) R₁
  have hv_memB : MemLp (B.indicator v) (p : ℝ≥0∞) volume := by
    have h1 : MemLp (B.indicator (fun _ : ℂ ↦ (1 : ℂ))) (p : ℝ≥0∞) volume :=
      memLp_indicator_const _
        (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet (1 : ℂ)
        (Or.inr measure_closedBall_lt_top.ne)
    have h2 : MemLp (B.indicator (Bp hLp : ℂ → ℂ)) (p : ℝ≥0∞) volume :=
      (Lp.memLp (Bp hLp)).indicator (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet
    refine (h1.add h2).ae_eq (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ B
    · simp [v, indicator_of_mem hz]
    · simp [v, indicator_of_notMem hz]
  set rhs : ℕ → ℂ → ℂ := fun n z ↦ (μₙ n z - μ z) * v z
  have hrhs_mem : ∀ n, MemLp (rhs n) (p : ℝ≥0∞) volume := fun n ↦ by
    have hsm : AEStronglyMeasurable (rhs n) volume :=
      ((hμₙ_m n).sub hμ_m).mul
        (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable (Bp hLp)))
    refine (hv_memB.const_mul ((2 * k : ℝ) : ℂ)).mono hsm ?_
    filter_upwards [hμ_b] with z hzb
    by_cases hz : z ∈ B
    · simp only [rhs, indicator_of_mem hz, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * k)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [hμₙ_b n z])
    · have h1 : μₙ n z = 0 := by by_contra hne; exact hz (hμₙ_supp n hne)
      have h2 : μ z = 0 := by by_contra hne; exact hz (hμ_supp hne)
      simp only [rhs, h1, h2, sub_self, zero_mul, norm_zero]
      exact norm_nonneg _
  -- Show `∫⁻ z, ‖rhs n z‖ₑ ^ p → 0` by dominated convergence.
  set bound : ℂ → ℝ≥0∞ :=
    fun z ↦ (ENNReal.ofReal (2 * k) * ‖B.indicator v z‖ₑ) ^ (p : ℝ)
  have hbound_fin : ∫⁻ z, bound z ∂volume ≠ ⊤ := by
    have hmem_bd : MemLp
        (fun z ↦ ((2 * k : ℝ) : ℂ) * B.indicator v z) (p : ℝ≥0∞) volume :=
      hv_memB.const_mul ((2 * k : ℝ) : ℂ)
    have hlt := hmem_bd.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmem_bd.aestronglyMeasurable,
      ENNReal.coe_toReal] at hlt
    have hne := ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp_pos)).1 hlt).ne
    refine ne_of_eq_of_ne ?_ hne
    refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [bound]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlint_zero :
      Tendsto (fun n ↦ ∫⁻ z, ‖rhs n z‖ₑ ^ (p : ℝ) ∂volume) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' bound
      (fun n ↦ ((hrhs_mem n).aestronglyMeasurable.eNorm).pow_const _) (fun n ↦ ?_) hbound_fin ?_
    · filter_upwards [hμ_b] with z hzb
      by_cases hz : z ∈ B
      · simp only [rhs, bound, indicator_of_mem hz, eNorm_mul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith [hμₙ_b n z]))
      · have h1 : μₙ n z = 0 := by by_contra hne; exact hz (hμₙ_supp n hne)
        have h2 : μ z = 0 := by by_contra hne; exact hz (hμ_supp hne)
        simp [rhs, h1, h2, ENNReal.zero_rpow_of_pos hp_pos]
    · filter_upwards [hμₙ_ae] with z hz
      have h1 : Tendsto (fun n ↦ rhs n z) atTop (𝓝 0) := by
        simpa [rhs, sub_self] using (hz.sub (tendsto_const_nhds (x := μ z))).mul_const (v z)
      have h2 : Tendsto (fun n ↦ ‖rhs n z‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_eNorm.tendsto 0).comp h1
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
        ((ENNReal.continuous_rpow_const (y := (p : ℝ))).tendsto 0).comp h2
  have heLp_zero :
      Tendsto (fun n ↦ (eLpNorm (rhs n) (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
    have hrpow : Tendsto
        (fun n ↦ (∫⁻ z, ‖rhs n z‖ₑ ^ (p : ℝ) ∂volume) ^ (1 / (p : ℝ)))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) ^ (1 / (p : ℝ)) = 0 :=
        ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)
      have hcomp :=
        ((ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto 0).comp hlint_zero
      rwa [h0] at hcomp
    have heq : ∀ n, eLpNorm (rhs n) (p : ℝ≥0∞) volume =
        (∫⁻ z, ‖rhs n z‖ₑ ^ (p : ℝ) ∂volume) ^ (1 / (p : ℝ)) := fun n ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hrhs_mem n).aestronglyMeasurable,
        ENNReal.coe_toReal]
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hrpow
    simpa [Function.comp_def, heq] using hto
  have hmul_zero :
      Tendsto (fun n ↦ (1 - k * ‖Bp‖)⁻¹ * (eLpNorm (rhs n) (p : ℝ≥0∞) volume).toReal)
        atTop (𝓝 0) := by
    simpa using heLp_zero.const_mul (1 - k * ‖Bp‖)⁻¹
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul_zero
  exact norm_sub_le_of_beltrami_source hp1' hptop hk (hμₙ_m n)
    (Eventually.of_forall (hμₙ_b n)) hcontr (hhₙ_eq n) hh_eq (hrhs_mem n)

/-! ### Part 3: Derivative `Lᵖ` / `L¹` stability for Cauchy transforms -/

/-- `Lᵖ` derivative difference bound for two Cauchy-transform maps `z + T h₁ z` and
`z + T h₂ z`. -/
private theorem eLpNorm_fderiv_sub_le_of_cauchyTransform
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : (2 : ℝ≥0) < p) {R : ℝ}
    {h₁ h₂ f₁ f₂ : ℂ → ℂ}
    {hLp₁ hLp₂ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)}
    (hh₁ : MemLp h₁ (p : ℝ≥0∞) volume)
    (hsupp₁ : Function.support h₁ ⊆ closedBall (0 : ℂ) R)
    (hh₁_ae : (hLp₁ : ℂ → ℂ) =ᵐ[volume] h₁)
    (hh₂ : MemLp h₂ (p : ℝ≥0∞) volume)
    (hsupp₂ : Function.support h₂ ⊆ closedBall (0 : ℂ) R)
    (hh₂_ae : (hLp₂ : ℂ → ℂ) =ᵐ[volume] h₂)
    (hf₁ : ∀ z, f₁ z = z + TauCeti.cauchyTransform h₁ z)
    (hf₂ : ∀ z, f₂ z = z + TauCeti.cauchyTransform h₂ z) :
    eLpNorm (fun z ↦ fderiv ℝ f₁ z - fderiv ℝ f₂ z) (p : ℝ≥0∞) volume ≤
      ENNReal.ofReal
        ((‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2)
          ENNReal.coe_ne_top‖ + 1) * ‖hLp₁ - hLp₂‖) := by
  have hp2' : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hp1' : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := lt_trans (by norm_num) hp2'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set Bp := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1' hptop
  set dLp : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := hLp₁ - hLp₂
  have htoLp₁ : hh₁.toLp h₁ = hLp₁ := Lp.ext (hh₁.coeFn_toLp.trans hh₁_ae.symm)
  have htoLp₂ : hh₂.toLp h₂ = hLp₂ := Lp.ext (hh₂.coeFn_toLp.trans hh₂_ae.symm)
  have hfd₁ : ∀ᵐ z ∂volume,
      fderiv ℝ f₁ z = mrWirtCLM (1 + Bp hLp₁ z) (h₁ z) := by
    filter_upwards [cauchyTransform_ae_hasFDerivAt hp2' hptop hh₁ hsupp₁] with z hz
    rw [htoLp₁] at hz
    have hsum : HasFDerivAt f₁
        (ContinuousLinearMap.id ℝ ℂ + mrWirtCLM (Bp hLp₁ z) (h₁ z)) z := by
      have hf₁_eq : f₁ = fun w ↦ w + TauCeti.cauchyTransform h₁ w := funext hf₁
      rw [hf₁_eq]
      exact (hasFDerivAt_id z).add hz
    rw [hsum.fderiv]
    ext v
    simp [mr_wirtCLM_apply]; ring
  have hfd₂ : ∀ᵐ z ∂volume,
      fderiv ℝ f₂ z = mrWirtCLM (1 + Bp hLp₂ z) (h₂ z) := by
    filter_upwards [cauchyTransform_ae_hasFDerivAt hp2' hptop hh₂ hsupp₂] with z hz
    rw [htoLp₂] at hz
    have hsum : HasFDerivAt f₂
        (ContinuousLinearMap.id ℝ ℂ + mrWirtCLM (Bp hLp₂ z) (h₂ z)) z := by
      have hf₂_eq : f₂ = fun w ↦ w + TauCeti.cauchyTransform h₂ w := funext hf₂
      rw [hf₂_eq]
      exact (hasFDerivAt_id z).add hz
    rw [hsum.fderiv]
    ext v
    simp [mr_wirtCLM_apply]; ring
  have hdiff_ae : ∀ᵐ z ∂volume,
      ‖fderiv ℝ f₁ z - fderiv ℝ f₂ z‖ ≤
        ‖(Bp dLp : ℂ → ℂ) z‖ + ‖(dLp : ℂ → ℂ) z‖ := by
    filter_upwards [hfd₁, hfd₂, hh₁_ae, hh₂_ae, Lp.coeFn_sub hLp₁ hLp₂,
      Lp.coeFn_sub (Bp hLp₁) (Bp hLp₂)] with z h1 h2 hh1z hh2z hsub hBsub
    rw [h1, h2, wirtingerCLM_sub]
    have hsub1 : (1 + Bp hLp₁ z) - (1 + Bp hLp₂ z) = (Bp dLp : ℂ → ℂ) z := by
      simp only [dLp, map_sub, hBsub, Pi.sub_apply]; ring
    have hsub2 : h₁ z - h₂ z = (dLp : ℂ → ℂ) z := by
      simp only [dLp, hsub, Pi.sub_apply, hh1z, hh2z]
    rw [hsub1, hsub2]
    exact mr_norm_wirtCLM_le _ _
  have hmeas_diff :
      AEStronglyMeasurable (fun z ↦ fderiv ℝ f₁ z - fderiv ℝ f₂ z) volume :=
    (measurable_fderiv ℝ f₁).aestronglyMeasurable.sub
      (measurable_fderiv ℝ f₂).aestronglyMeasurable
  have hle_eLp :
      eLpNorm (fun z ↦ fderiv ℝ f₁ z - fderiv ℝ f₂ z) (p : ℝ≥0∞) volume ≤
        eLpNorm (fun z ↦ ‖(Bp dLp : ℂ → ℂ) z‖ + ‖(dLp : ℂ → ℂ) z‖)
          (p : ℝ≥0∞) volume :=
    eLpNorm_mono_ae_real hmeas_diff hdiff_ae
  have htri :
      eLpNorm (fun z ↦ ‖(Bp dLp : ℂ → ℂ) z‖ + ‖(dLp : ℂ → ℂ) z‖)
          (p : ℝ≥0∞) volume ≤
        eLpNorm (Bp dLp : ℂ → ℂ) (p : ℝ≥0∞) volume +
          eLpNorm (dLp : ℂ → ℂ) (p : ℝ≥0∞) volume := by
    have h1 := eLpNorm_add_le
      (f := fun z ↦ ‖(Bp dLp : ℂ → ℂ) z‖) (g := fun z ↦ ‖(dLp : ℂ → ℂ) z‖)
      (p := (p : ℝ≥0∞)) (μ := (volume : Measure ℂ)) hp1'.le
    rw [Pi.add_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _),
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at h1
    exact h1
  have hBnorm : eLpNorm (Bp dLp : ℂ → ℂ) (p : ℝ≥0∞) volume ≤
      ENNReal.ofReal (‖Bp‖ * ‖dLp‖) := by
    have hne : eLpNorm (Bp dLp : ℂ → ℂ) (p : ℝ≥0∞) volume ≠ ⊤ :=
      (Lp.memLp _).eLpNorm_lt_top.ne
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (by rw [← Lp.norm_def]; exact Bp.le_opNorm _)
  have hhnorm : eLpNorm (dLp : ℂ → ℂ) (p : ℝ≥0∞) volume = ENNReal.ofReal ‖dLp‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  calc eLpNorm (fun z ↦ fderiv ℝ f₁ z - fderiv ℝ f₂ z) (p : ℝ≥0∞) volume
      ≤ eLpNorm (Bp dLp : ℂ → ℂ) (p : ℝ≥0∞) volume +
          eLpNorm (dLp : ℂ → ℂ) (p : ℝ≥0∞) volume :=
        hle_eLp.trans htri
    _ ≤ ENNReal.ofReal (‖Bp‖ * ‖dLp‖) + ENNReal.ofReal ‖dLp‖ := by
        rw [hhnorm]; gcongr
    _ = ENNReal.ofReal ((‖Bp‖ + 1) * ‖dLp‖) := by
        rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
        congr 1; ring

/-! ### Part 4: Existence of compactly supported Beltrami homeomorphisms -/

/-- Auxiliary assembly theorem with an explicit exponent `p ∈ (2, 4)` satisfying
`k * ‖B_p‖ < 1`. -/
private theorem exists_compactBeltrami_solution_with_area_of_exp
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : (2 : ℝ≥0) < p)
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsCompactBeltramiCoeff k μ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ f : ℂ ≃ₜ ℂ,
      IsCompactBeltramiSolution k μ f ∧
      (∀ N : Set ℂ, volume N = 0 → volume (f '' N) = 0) ∧
      (∀ N : Set ℂ, volume N = 0 → volume (f.symm '' N) = 0) ∧
      (∀ s : Set ℂ, MeasurableSet s →
        volume (f '' s) = ∫⁻ z in s, ENNReal.ofReal (complexJacobian f z) ∂volume) ∧
      (∃ u : ℕ → ℂ → ℂ,
        (∀ n, ContDiff ℝ 1 (u n)) ∧
        (∀ R : ℝ, TendstoUniformlyOn u f atTop (closedBall 0 R)) ∧
        (∀ R : ℝ, Tendsto (fun n ↦ ∫⁻ z in closedBall 0 R,
          ‖fderiv ℝ (u n) z - fderiv ℝ f z‖ₑ ∂volume) atTop (𝓝 0))) := by
  have hk : 0 ≤ k := hμ.isBeltramiCoeff.nonneg
  have hk1 : k < 1 := hμ.isBeltramiCoeff.lt_one
  have hp2' : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hp1' : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := lt_trans (by norm_num) hp2'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hp_pos : 0 < (p : ℝ) := by
    exact_mod_cast (show (0 : ℝ≥0) < p from lt_trans (by norm_num) hp2)
  have hp2_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  set Bp := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1' hptop
  -- Step 1: Enclose `tsupport μ` in `closedBall 0 R` (`R ≥ 0`) and mollify `μ`.
  obtain ⟨R₀, hR₀⟩ := hμ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0
  have hR_tsupp : tsupport μ ⊆ closedBall (0 : ℂ) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  have hR1_supp : Function.support μ ⊆ closedBall (0 : ℂ) (R + 1) :=
    (subset_tsupport μ).trans (hR_tsupp.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨μₙ, hμₙ_cd, hμₙ_b, hμₙ_supp, hμₙ_ae⟩ :=
    exists_mollified_beltrami hμ hR_tsupp
  -- Step 2: Solve each smooth `μₙ` and collect uniform inverse bounds.
  have hsmooth : ∀ n, ∃ (hLpₙ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ))
      (hₙ : ℂ → ℂ) (fₙ : ℂ ≃ₜ ℂ),
      Continuous hₙ ∧ Function.support hₙ ⊆ closedBall 0 (R + 1) ∧
      (hLpₙ : ℂ → ℂ) =ᵐ[volume] hₙ ∧
      (hLpₙ : ℂ → ℂ) =ᵐ[volume] (fun z ↦ μₙ n z * (1 + Bp hLpₙ z)) ∧
      (∀ z, fₙ z = z + TauCeti.cauchyTransform hₙ z) ∧ ContDiff ℝ 1 fₙ ∧
      (∀ z, planarWirtingerDerivBar fₙ z = hₙ z) ∧
      (∀ z, planarWirtingerDerivBar fₙ z = μₙ n z * planarWirtingerDeriv fₙ z) ∧
      (∀ z, 0 < complexJacobian fₙ z) ∧
      DifferentiableOn ℂ fₙ (closedBall 0 (R + 1))ᶜ ∧
      Tendsto (fun z ↦ fₙ z - z) (cobounded ℂ) (𝓝 0) :=
    fun n ↦ exists_smoothCompactBeltrami_homeomorph hp2 hk hk1 (hμₙ_cd n) (hμₙ_b n)
      (hμₙ_supp n) hcontr
  choose hLpₙ hₙ fₙ hhₙ_cont hhₙ_supp hhₙ_ae hhₙ_eq hfₙ_eq hfₙ_cd _ hfₙ_belt
    hfₙ_J _ hfₙ_asymp using hsmooth
  obtain ⟨M_disp, M_grad, C_hol, _, hM_grad_nn, hC_hol_nn, hinv_all⟩ :=
    exists_smoothCompactBeltrami_inverse_uniform_bounds hp2 (R := R + 1) hk hcontr
  have hinv_n : ∀ n,
      ContDiff ℝ 1 (fₙ n).symm ∧
      (∀ w : ℂ, ‖(fₙ n).symm w - w‖ ≤ M_disp) ∧
      MemLp (fun w ↦ fderiv ℝ (fₙ n).symm w - ContinuousLinearMap.id ℝ ℂ)
        (p : ℝ≥0∞) volume ∧
      (eLpNorm (fun w ↦ fderiv ℝ (fₙ n).symm w - ContinuousLinearMap.id ℝ ℂ)
        (p : ℝ≥0∞) volume).toReal ≤ M_grad ∧
      (∀ x y : ℂ, dist ((fₙ n).symm x - x) ((fₙ n).symm y - y) ≤
        C_hol * dist x y ^ (1 - 2 / (p : ℝ))) :=
    fun n ↦ hinv_all (hμₙ_cd n) (hμₙ_b n) (hμₙ_supp n) (hhₙ_cont n) (hhₙ_supp n)
      (hhₙ_ae n) (hhₙ_eq n) (hfₙ_eq n) (hfₙ_cd n) (hfₙ_belt n) (hfₙ_J n) (hfₙ_asymp n)
  -- Step 3: Solve `μ` in `Lᵖ(ℂ)` and build a compactly supported representative.
  obtain ⟨hLp, hh_eq, _, _⟩ := exists_compactBeltrami_source hp1' hptop hk
    hμ.aestronglyMeasurable hμ.ae_norm_le hR1_supp hcontr
  let h : ℂ → ℂ := (tsupport μ).indicator (hLp : ℂ → ℂ)
  have hh_mem : MemLp h (p : ℝ≥0∞) volume :=
    (Lp.memLp hLp).indicator (isClosed_tsupport μ).measurableSet.nullMeasurableSet
  have hh_supp_tsupp : Function.support h ⊆ tsupport μ := fun z hz ↦ by
    by_contra hnot
    exact hz (indicator_of_notMem hnot _)
  have hh_supp : Function.support h ⊆ closedBall (0 : ℂ) (R + 1) :=
    hh_supp_tsupp.trans (hR_tsupp.trans (closedBall_subset_closedBall (by linarith)))
  have hh_cs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact hμ.hasCompactSupport.isCompact hh_supp_tsupp
  have hh_ae : (hLp : ℂ → ℂ) =ᵐ[volume] h := by
    filter_upwards [hh_eq] with z hz
    by_cases hzt : z ∈ tsupport μ
    · simp [h, indicator_of_mem hzt]
    · have hμ0 : μ z = 0 := image_eq_zero_of_notMem_tsupport hzt
      simp only [h, indicator_of_notMem hzt, hz, hμ0, zero_mul]
  have hh_toLp : hh_mem.toLp h = hLp := Lp.ext (hh_mem.coeFn_toLp.trans hh_ae.symm)
  have hh_int : Integrable h volume := by
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) (R + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h1 : IntegrableOn h (closedBall (0 : ℂ) (R + 1)) volume :=
      (hh_mem.mono_measure Measure.restrict_le_self).integrable hp1'.le
    rw [← integrable_indicator_iff measurableSet_closedBall] at h1
    refine h1.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ closedBall (0 : ℂ) (R + 1)
    · simp [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz]
      symm; by_contra hne; exact hz (hh_supp hne)
  have hhₙ_mem : ∀ n, MemLp (hₙ n) (p : ℝ≥0∞) volume := fun n ↦
    (Lp.memLp (hLpₙ n)).ae_eq (hhₙ_ae n)
  -- Step 4: `hLpₙ n → hLp` in `Lᵖ(ℂ)` and `fₙ n → f_fun` uniformly on all of `ℂ`.
  have hhLp_tend : Tendsto (fun n ↦ ‖hLpₙ n - hLp‖) atTop (𝓝 0) :=
    tendsto_beltramiSource_of_ae_tendsto hp2 hk hcontr hμ.aestronglyMeasurable
      hμ.ae_norm_le hR1_supp (fun n ↦ (hμₙ_cd n).continuous.aestronglyMeasurable)
      hμₙ_b hμₙ_supp hμₙ_ae hh_eq hhₙ_eq
  let f_fun : ℂ → ℂ := fun z ↦ z + TauCeti.cauchyTransform h z
  obtain ⟨C_T, hC_T_nn, hC_T⟩ := exists_norm_cauchyTransform_le_global hp2' hptop (R + 1)
  have hf_diff_le : ∀ n z, ‖fₙ n z - f_fun z‖ ≤ C_T * ‖hLpₙ n - hLp‖ := by
    intro n z
    have hsub : fₙ n z - f_fun z = TauCeti.cauchyTransform (hₙ n - h) z := by
      simp only [f_fun, hfₙ_eq n, add_sub_add_left_eq_sub]
      exact cauchyTransform_sub_of_memLp hp2' (hhₙ_mem n) (hhₙ_supp n) hh_mem hh_supp z
    have hsupp_sub : Function.support (hₙ n - h) ⊆ closedBall (0 : ℂ) (R + 1) := by
      intro w hw
      by_contra hnot
      have h1 : hₙ n w = 0 := by by_contra hne; exact hnot (hhₙ_supp n hne)
      have h2 : h w = 0 := by by_contra hne; exact hnot (hh_supp hne)
      exact hw (by simp [Pi.sub_apply, h1, h2])
    have heLp_eq : eLpNorm (hₙ n - h) (p : ℝ≥0∞) volume =
        eLpNorm ((hLpₙ n - hLp : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ)
          (p : ℝ≥0∞) volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hhₙ_ae n, hh_ae, Lp.coeFn_sub (hLpₙ n) hLp] with w h1 h2 h3
      rw [h3, Pi.sub_apply, Pi.sub_apply, h1, h2]
    rw [hsub]
    calc ‖TauCeti.cauchyTransform (hₙ n - h) z‖
        ≤ C_T * (eLpNorm (hₙ n - h) (p : ℝ≥0∞) volume).toReal :=
          hC_T ((hhₙ_mem n).sub hh_mem) hsupp_sub z
      _ = C_T * ‖hLpₙ n - hLp‖ := by rw [heLp_eq, Lp.norm_def]
  have hf_unif_all : TendstoUniformly (fun n ↦ (fₙ n : ℂ → ℂ)) f_fun atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun n ↦ C_T * ‖hLpₙ n - hLp‖) atTop (𝓝 0) := by
      simpa using hhLp_tend.const_mul C_T
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn z
    rw [dist_comm, dist_eq_norm]
    have hnn : 0 ≤ C_T * ‖hLpₙ n - hLp‖ := mul_nonneg hC_T_nn (norm_nonneg _)
    have hlt : C_T * ‖hLpₙ n - hLp‖ < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
      exact hn
    exact (hf_diff_le n z).trans_lt hlt
  have hf_cont : Continuous f_fun :=
    hf_unif_all.continuous (Frequently.of_forall fun n ↦ (fₙ n).continuous)
  -- Step 5: Extract a convergent inverse subsequence and assemble `f : ℂ ≃ₜ ℂ`.
  have hα_pos : 0 < 1 - 2 / (p : ℝ) := sub_pos.2 ((div_lt_one hp_pos).2 hp2_real)
  obtain ⟨φ, g_fun, hφ_mono, hg_cont, hg_unif⟩ :=
    sobolev_subseq_tendstoUnif_closedBall (u := fun n ↦ ((fₙ n).symm : ℂ → ℂ))
      hC_hol_nn hα_pos (fun n ↦ (hinv_n n).2.1) (fun n ↦ (hinv_n n).2.2.2.2)
  have hgf : ∀ z : ℂ, g_fun (f_fun z) = z := by
    intro z
    set M : ℝ := ‖f_fun z‖ + 1
    have hfz_tend : Tendsto (fun k ↦ fₙ (φ k) z) atTop (𝓝 (f_fun z)) :=
      (hf_unif_all.tendsto_at z).comp hφ_mono.tendsto_atTop
    have hmem_ev : ∀ᶠ k in atTop, fₙ (φ k) z ∈ closedBall (0 : ℂ) M := by
      filter_upwards [Metric.tendsto_nhds.1 hfz_tend 1 one_pos] with k hk
      rw [mem_closedBall, dist_zero_right]
      have htri : ‖fₙ (φ k) z‖ ≤ ‖fₙ (φ k) z - f_fun z‖ + ‖f_fun z‖ := by
        simpa [sub_add_cancel] using norm_add_le (fₙ (φ k) z - f_fun z) (f_fun z)
      rw [dist_eq_norm] at hk
      linarith
    have hcomp :
        Tendsto (fun k ↦ (fₙ (φ k)).symm (fₙ (φ k) z)) atTop (𝓝 (g_fun (f_fun z))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 : ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : ℂ) M,
          dist (g_fun x) ((fₙ (φ k)).symm x) < ε / 2 :=
        Metric.tendstoUniformlyOn_iff.1 (hg_unif M) (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ k in atTop, dist (g_fun (fₙ (φ k) z)) (g_fun (f_fun z)) < ε / 2 :=
        Metric.tendsto_nhds.1 ((hg_cont.tendsto (f_fun z)).comp hfz_tend) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := (hmem_ev.and (h1.and h2)).exists_forall_of_atTop
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨hkm, hk1, hk2⟩ := hN k hk
      have htri := dist_triangle ((fₙ (φ k)).symm (fₙ (φ k) z)) (g_fun (fₙ (φ k) z))
        (g_fun (f_fun z))
      have hk1' := hk1 (fₙ (φ k) z) hkm
      rw [dist_comm] at hk1'
      linarith
    have hconst : Tendsto (fun k ↦ (fₙ (φ k)).symm (fₙ (φ k) z)) atTop (𝓝 z) := by
      simpa only [Homeomorph.symm_apply_apply] using tendsto_const_nhds
    exact tendsto_nhds_unique hcomp hconst
  have hfg : ∀ w : ℂ, f_fun (g_fun w) = w := by
    intro w
    have hgw_tend : Tendsto (fun k ↦ (fₙ (φ k)).symm w) atTop (𝓝 (g_fun w)) :=
      (hg_unif ‖w‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
    have hcomp :
        Tendsto (fun k ↦ fₙ (φ k) ((fₙ (φ k)).symm w)) atTop (𝓝 (f_fun (g_fun w))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 : ∀ᶠ k in atTop, ∀ x : ℂ, dist (f_fun x) (fₙ (φ k) x) < ε / 2 :=
        hφ_mono.tendsto_atTop.eventually
          (Metric.tendstoUniformly_iff.1 hf_unif_all (ε / 2) (half_pos hε))
      have h2 : ∀ᶠ k in atTop,
          dist (f_fun ((fₙ (φ k)).symm w)) (f_fun (g_fun w)) < ε / 2 :=
        Metric.tendsto_nhds.1 ((hf_cont.tendsto (g_fun w)).comp hgw_tend) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := (h1.and h2).exists_forall_of_atTop
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨hk1, hk2⟩ := hN k hk
      have htri := dist_triangle (fₙ (φ k) ((fₙ (φ k)).symm w)) (f_fun ((fₙ (φ k)).symm w))
        (f_fun (g_fun w))
      have hk1' := hk1 ((fₙ (φ k)).symm w)
      rw [dist_comm] at hk1'
      linarith
    have hconst : Tendsto (fun k ↦ fₙ (φ k) ((fₙ (φ k)).symm w)) atTop (𝓝 w) := by
      simpa only [Homeomorph.apply_symm_apply] using tendsto_const_nhds
    exact tendsto_nhds_unique hcomp hconst
  let f : ℂ ≃ₜ ℂ :=
    { toFun := f_fun
      invFun := g_fun
      left_inv := hgf
      right_inv := hfg
      continuous_toFun := hf_cont
      continuous_invFun := hg_cont }
  have hf_eq : ∀ z, f z = z + TauCeti.cauchyTransform h z := fun _ ↦ rfl
  -- Step 6: A.e. Fréchet / Wirtinger derivatives, Beltrami equation, and `Lᵖ` / `L¹` limits.
  have hf_hasFDeriv :
      ∀ᵐ z ∂volume, HasFDerivAt f (mrWirtCLM (1 + Bp hLp z) (h z)) z := by
    filter_upwards [cauchyTransform_ae_hasFDerivAt hp2' hptop hh_mem hh_supp] with z hz
    rw [hh_toLp] at hz
    have hsum : HasFDerivAt f (ContinuousLinearMap.id ℝ ℂ + mrWirtCLM (Bp hLp z) (h z)) z :=
      (hasFDerivAt_id z).add hz
    have hclm : ContinuousLinearMap.id ℝ ℂ + mrWirtCLM (Bp hLp z) (h z) =
        mrWirtCLM (1 + Bp hLp z) (h z) := by
      ext v; simp [mr_wirtCLM_apply]; ring
    rwa [hclm] at hsum
  have hf_diff : ∀ᵐ z ∂volume, DifferentiableAt ℝ f z :=
    hf_hasFDeriv.mono fun _ hz ↦ hz.differentiableAt
  have hf_belt : ∀ᵐ z ∂volume,
      planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z := by
    filter_upwards [hf_hasFDeriv, hh_ae, hh_eq] with z hfd hae heq
    obtain ⟨hdz, hdbar⟩ := beurling_wirtingerDeriv_of_hasFDerivAt hfd
    rw [hdz, hdbar, ← hae, heq]
  have hf_ecc : ∀ᵐ z ∂volume,
      ‖planarWirtingerDerivBar f z‖ ≤
        beltramiEccentricity (maximalDilatation k) * ‖planarWirtingerDeriv f z‖ := by
    rw [beltramiEccentricity_maximalDilatation hk1]
    filter_upwards [hf_belt, hμ.ae_norm_le] with z hbz hμz
    rw [hbz, norm_mul]
    exact mul_le_mul_of_nonneg_right hμz (norm_nonneg _)
  have hf_J_nn : ∀ᵐ z ∂volume, 0 ≤ complexJacobian f z := by
    filter_upwards [hf_belt, hμ.ae_norm_le] with z hbz hμz
    rw [complexJacobian_apply, hbz, norm_mul, mul_pow]
    have hsq : ‖μ z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ z)]
    nlinarith [sq_nonneg ‖planarWirtingerDeriv f z‖]
  have hfd_f_mem : MemLp
      (fun z ↦ fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ) (p : ℝ≥0∞) volume := by
    have h1 : MemLp (Bp hLp : ℂ → ℂ) (p : ℝ≥0∞) volume := Lp.memLp _
    have h2 : MemLp (fun z ↦ mrWirtCLM (Bp hLp z) (h z)) (p : ℝ≥0∞) volume := by
      have hsm : AEStronglyMeasurable (fun z ↦ mrWirtCLM (Bp hLp z) (h z)) volume :=
        (h1.aestronglyMeasurable.smul_const _).add (hh_mem.aestronglyMeasurable.smul_const _)
      refine (h1.norm.add hh_mem.norm).mono hsm (Eventually.of_forall fun z ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mr_norm_wirtCLM_le _ _
    refine h2.ae_eq ?_
    filter_upwards [hf_hasFDeriv] with z hz
    rw [hz.fderiv]
    ext v; simp [mr_wirtCLM_apply]; ring
  have hfd_f_loc_p : ∀ M : ℝ,
      MemLp (fderiv ℝ f) (p : ℝ≥0∞) (volume.restrict (closedBall 0 M)) := by
    intro M
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) M)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hid : MemLp (fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ) (p : ℝ≥0∞)
        (volume.restrict (closedBall 0 M)) := memLp_const _
    refine ((hfd_f_mem.mono_measure Measure.restrict_le_self).add hid).ae_eq
      (Eventually.of_forall fun z ↦ by simp)
  have hfd_sq_loc : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume := by
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) M)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h2 : MemLp (fderiv ℝ f) 2 (volume.restrict (closedBall (0 : ℂ) M)) :=
      (hfd_f_loc_p M).mono_exponent hp2'.le
    have hintM :
        IntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) (closedBall (0 : ℂ) M) volume :=
      (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
    exact hintM.mono_set hM
  have heLp_diff : ∀ n,
      eLpNorm (fun z ↦ fderiv ℝ (fₙ n) z - fderiv ℝ f z) (p : ℝ≥0∞) volume ≤
        ENNReal.ofReal ((‖Bp‖ + 1) * ‖hLpₙ n - hLp‖) := fun n ↦
    eLpNorm_fderiv_sub_le_of_cauchyTransform hp2 (hhₙ_mem n) (hhₙ_supp n) (hhₙ_ae n)
      hh_mem hh_supp hh_ae (hfₙ_eq n) hf_eq
  have hL1_ball : ∀ M : ℝ, Tendsto (fun n ↦ ∫⁻ z in closedBall (0 : ℂ) M,
      ‖fderiv ℝ (fₙ n) z - fderiv ℝ f z‖ₑ ∂volume) atTop (𝓝 0) := by
    intro M
    have hvol_fin : volume (closedBall (0 : ℂ) M) ^ (1 - 1 / (p : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) hp_pos.le))
        measure_closedBall_lt_top.ne
    have hbound : ∀ n, ∫⁻ z in closedBall (0 : ℂ) M,
        ‖fderiv ℝ (fₙ n) z - fderiv ℝ f z‖ₑ ∂volume ≤
        ENNReal.ofReal ((‖Bp‖ + 1) * ‖hLpₙ n - hLp‖) *
          volume (closedBall (0 : ℂ) M) ^ (1 - 1 / (p : ℝ)) := by
      intro n
      have hmeas : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fₙ n) z - fderiv ℝ f z)
          (volume.restrict (closedBall (0 : ℂ) M)) :=
        (((hfₙ_cd n).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
          (measurable_fderiv ℝ f).aestronglyMeasurable).restrict
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := (p : ℝ≥0∞))
        hp1'.le hmeas
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas, Measure.restrict_apply_univ,
        ENNReal.toReal_one, div_one, ENNReal.coe_toReal] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (heLp_diff n)) bot_le)
    have hrhs_tend : Tendsto (fun n ↦ ENNReal.ofReal ((‖Bp‖ + 1) * ‖hLpₙ n - hLp‖) *
        volume (closedBall (0 : ℂ) M) ^ (1 - 1 / (p : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (‖Bp‖ + 1) * ‖hLpₙ n - hLp‖) atTop (𝓝 0) := by
        simpa using hhLp_tend.const_mul (‖Bp‖ + 1)
      have h2 : Tendsto
          (fun n ↦ ENNReal.ofReal ((‖Bp‖ + 1) * ‖hLpₙ n - hLp‖)) atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hvol_fin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ ↦ bot_le) hbound
  -- Step 7: Lusin `(N)` for both `f` and `f.symm`, exact area formula, and `0 < J_f` a.e.
  have hnorm_bdd : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n, ‖hLpₙ n - hLp‖ ≤ C₀ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hhLp_tend 1 one_pos
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
    set Smax : ℝ := (Finset.range (N + 1)).sup' hne (fun n ↦ ‖hLpₙ n - hLp‖)
    refine ⟨max 1 Smax, le_trans zero_le_one (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (f := fun m ↦ ‖hLpₙ m - hLp‖) (Finset.mem_range.2 hn)).trans
        (le_max_right _ _)
    · have hlt := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_left _ _)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hnorm_bdd
  have hN_f : ∀ N : Set ℂ, volume N = 0 → volume (f '' N) = 0 := by
    intro N hN
    refine measure_image_null_of_tendstoUniformlyOn_contDiff (p := (p : ℝ≥0∞)) hp2' hptop
      (u := fun n ↦ (fₙ n : ℂ → ℂ)) (g := (f : ℂ → ℂ)) hfₙ_cd
      (fun M ↦ hf_unif_all.tendstoUniformlyOn) (fun M ↦ ?_) hN
    set B_M : ℝ := (‖Bp‖ + 1) * C₀ + (eLpNorm (fderiv ℝ f) (p : ℝ≥0∞)
      (volume.restrict (closedBall (0 : ℂ) M))).toReal
    refine ⟨B_M, add_nonneg (by positivity) ENNReal.toReal_nonneg, fun n ↦ ?_⟩
    have hsplit : fderiv ℝ (fₙ n) =
        (fun z ↦ fderiv ℝ (fₙ n) z - fderiv ℝ f z) + fderiv ℝ f := by
      funext z; simp
    have htri : eLpNorm (fderiv ℝ (fₙ n)) (p : ℝ≥0∞)
          (volume.restrict (closedBall (0 : ℂ) M)) ≤
        eLpNorm (fun z ↦ fderiv ℝ (fₙ n) z - fderiv ℝ f z) (p : ℝ≥0∞)
          (volume.restrict (closedBall (0 : ℂ) M)) +
        eLpNorm (fderiv ℝ f) (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) M)) := by
      have h1 := eLpNorm_add_le (f := fun z ↦ fderiv ℝ (fₙ n) z - fderiv ℝ f z)
        (g := fderiv ℝ f) (p := (p : ℝ≥0∞))
        (μ := volume.restrict (closedBall (0 : ℂ) M)) hp1'.le
      rwa [← hsplit] at h1
    have hterm1 : eLpNorm (fun z ↦ fderiv ℝ (fₙ n) z - fderiv ℝ f z) (p : ℝ≥0∞)
        (volume.restrict (closedBall (0 : ℂ) M)) ≤ ENNReal.ofReal ((‖Bp‖ + 1) * C₀) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((heLp_diff n).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hC₀ n) (by positivity))))
    have hfin2 : eLpNorm (fderiv ℝ f) (p : ℝ≥0∞)
        (volume.restrict (closedBall (0 : ℂ) M)) ≠ ⊤ :=
      (hfd_f_loc_p M).eLpNorm_lt_top.ne
    calc (eLpNorm (fderiv ℝ (fₙ n)) (p : ℝ≥0∞)
            (volume.restrict (closedBall (0 : ℂ) M))).toReal
        ≤ (ENNReal.ofReal ((‖Bp‖ + 1) * C₀) +
            eLpNorm (fderiv ℝ f) (p : ℝ≥0∞)
              (volume.restrict (closedBall (0 : ℂ) M))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin2⟩)
            (htri.trans (by gcongr))
      _ = B_M := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin2,
            ENNReal.toReal_ofReal (by positivity)]
  have hN_g : ∀ N : Set ℂ, volume N = 0 → volume (f.symm '' N) = 0 := by
    intro N hN
    refine measure_image_null_of_tendstoUniformlyOn_contDiff (p := (p : ℝ≥0∞)) hp2' hptop
      (u := fun k ↦ ((fₙ (φ k)).symm : ℂ → ℂ)) (g := (f.symm : ℂ → ℂ))
      (fun k ↦ (hinv_n (φ k)).1) hg_unif (fun M ↦ ?_) hN
    set B_M : ℝ := M_grad + (volume (closedBall (0 : ℂ) M) ^ (1 / (p : ℝ))).toReal
    refine ⟨B_M, add_nonneg hM_grad_nn ENNReal.toReal_nonneg, fun k ↦ ?_⟩
    have hsplit : fderiv ℝ (fₙ (φ k)).symm =
        (fun w ↦ fderiv ℝ (fₙ (φ k)).symm w - ContinuousLinearMap.id ℝ ℂ) +
          fun _ ↦ ContinuousLinearMap.id ℝ ℂ := by
      funext w; simp
    have htri : eLpNorm (fderiv ℝ (fₙ (φ k)).symm) (p : ℝ≥0∞)
          (volume.restrict (closedBall (0 : ℂ) M)) ≤
        eLpNorm (fun w ↦ fderiv ℝ (fₙ (φ k)).symm w - ContinuousLinearMap.id ℝ ℂ)
          (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) M)) +
        eLpNorm (fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ) (p : ℝ≥0∞)
          (volume.restrict (closedBall (0 : ℂ) M)) := by
      have h1 := eLpNorm_add_le
        (f := fun w ↦ fderiv ℝ (fₙ (φ k)).symm w - ContinuousLinearMap.id ℝ ℂ)
        (g := fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ)
        (p := (p : ℝ≥0∞)) (μ := volume.restrict (closedBall (0 : ℂ) M)) hp1'.le
      rwa [← hsplit] at h1
    have hterm1 :
        eLpNorm (fun w ↦ fderiv ℝ (fₙ (φ k)).symm w - ContinuousLinearMap.id ℝ ℂ)
          (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) M)) ≤
          ENNReal.ofReal M_grad := by
      have hlt := (hinv_n (φ k)).2.2.1.eLpNorm_lt_top.ne
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [← ENNReal.ofReal_toReal hlt]
      exact ENNReal.ofReal_le_ofReal (hinv_n (φ k)).2.2.2.1
    have hterm2 : eLpNorm (fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ) (p : ℝ≥0∞)
        (volume.restrict (closedBall (0 : ℂ) M)) =
        volume (closedBall (0 : ℂ) M) ^ (1 / (p : ℝ)) := by
      have h1 := eLpNorm_const' (c := ContinuousLinearMap.id ℝ ℂ) (p := (p : ℝ≥0∞))
        (μ := volume.restrict (closedBall (0 : ℂ) M)) (zero_lt_one.trans hp1').ne' hptop
      rw [Measure.restrict_apply_univ, ENNReal.coe_toReal] at h1
      have hid_enorm : ‖ContinuousLinearMap.id ℝ ℂ‖ₑ = 1 := by
        rw [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one]
      simpa [hid_enorm] using h1
    have hfin2 : volume (closedBall (0 : ℂ) M) ^ (1 / (p : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp_pos.le) measure_closedBall_lt_top.ne
    calc (eLpNorm (fderiv ℝ (fₙ (φ k)).symm) (p : ℝ≥0∞)
            (volume.restrict (closedBall (0 : ℂ) M))).toReal
        ≤ (ENNReal.ofReal M_grad + volume (closedBall (0 : ℂ) M) ^ (1 / (p : ℝ))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin2⟩)
            (htri.trans (add_le_add hterm1 hterm2.le))
      _ = B_M := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin2, ENNReal.toReal_ofReal hM_grad_nn]
  obtain ⟨harea, hf_J_pos⟩ :=
    area_formula_and_ae_jacobian_pos_of_lusinN hf_diff hf_J_nn hN_f hN_g
  -- Step 8: `IsACLOn Set.univ f`, holomorphicity off `tsupport μ`, and normalization at `∞`.
  have hf_acl : IsACLOn Set.univ f := by
    refine isACLOn_of_tendstoUniformlyOn_contDiff (u := fun n ↦ (fₙ n : ℂ → ℂ))
      (D := fderiv ℝ f) isOpen_univ (fun n ↦ (hfₙ_cd n).contDiffOn)
      (fun _ _ _ _ _ _ _ ↦ hf_unif_all.tendstoUniformlyOn) ?_ ?_
    · intro a₁ b₁ a₂ b₂ _ _ _
      have hcomp : IsCompact (closedComplexRect a₁ b₁ a₂ b₂) :=
        isCompact_closedComplexRect a₁ b₁ a₂ b₂
      obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
      have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) M)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact ((hfd_f_loc_p M).integrable hp1'.le).mono_measure
        (Measure.restrict_mono hM le_rfl)
    · intro a₁ b₁ a₂ b₂ _ _ _
      have hcomp : IsCompact (closedComplexRect a₁ b₁ a₂ b₂) :=
        isCompact_closedComplexRect a₁ b₁ a₂ b₂
      obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL1_ball M)
        (fun _ ↦ bot_le) (fun n ↦ lintegral_mono_set hM)
  have hf_hol : DifferentiableOn ℂ f (tsupport μ)ᶜ := by
    let Ω : Opens ℂ := ⟨(tsupport μ)ᶜ, (isClosed_tsupport μ).isOpen_compl⟩
    have hweak0 : TauCeti.HasWeakConjWirtingerDerivOn volume Ω (TauCeti.cauchyTransform h) 0 := by
      refine (TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hh_int Ω).congr_ae_deriv ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
      exact Eventually.of_forall fun z hz ↦ indicator_of_notMem hz _
    have hT_cont : Continuous (TauCeti.cauchyTransform h) := by
      have heq : TauCeti.cauchyTransform h = fun z ↦ f z - z := funext fun z ↦ by simp [hf_eq]
      rw [heq]
      exact f.continuous.sub continuous_id
    have hT_hol : DifferentiableOn ℂ (TauCeti.cauchyTransform h) (tsupport μ)ᶜ :=
      hweak0.differentiableOn hT_cont.continuousOn
    have heq : (f : ℂ → ℂ) = fun z ↦ z + TauCeti.cauchyTransform h z := funext hf_eq
    rw [heq]
    exact differentiableOn_id.add hT_hol
  have hf_asymp : Tendsto (fun z : ℂ ↦ f z - z) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (TauCeti.cauchyTransform h) (cobounded ℂ) (𝓝 0) :=
      hh_cs.tendsto_cauchyTransform_cobounded hh_int
    rw [Metric.cobounded_eq_cocompact] at h1
    exact h1.congr fun z ↦ by simp [hf_eq]
  have hf_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k) f Set.univ Set.univ := by
    let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
      (Homeomorph.Set.univ ℂ).trans (f.trans (Homeomorph.Set.univ ℂ).symm)
    refine ⟨one_le_maximalDilatation hμ.isBeltramiCoeff, ⟨e, fun z ↦ by simp [e]⟩,
      hf_acl, hfd_sq_loc, ?_, ?_, ?_⟩ <;> simpa [Measure.restrict_univ] using ‹_›
  refine ⟨f, ⟨hμ, hf_qc, hf_belt, hf_hol, hf_asymp⟩, hN_f, hN_g, harea,
    fun n ↦ (fₙ n : ℂ → ℂ), hfₙ_cd, fun _ ↦ hf_unif_all.tendstoUniformlyOn,
    hL1_ball⟩

/-- **Existence of compactly supported `L^∞` Beltrami homeomorphisms**: every compactly supported
`k`-Beltrami coefficient `μ` (`0 ≤ k < 1`) admits a global `maximalDilatation k`-quasiconformal
solution `f : ℂ ≃ₜ ℂ` satisfying `IsCompactBeltramiSolution k μ f`, Lusin's `(N)` condition
for both `f` and `f.symm`, the exact planar area formula, and a `C¹` approximating sequence
converging locally uniformly to `f` with `L¹_loc` convergence of Fréchet derivatives. -/
theorem exists_compactBeltrami_solution_with_area {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) :
    ∃ f : ℂ ≃ₜ ℂ,
      IsCompactBeltramiSolution k μ f ∧
      (∀ N : Set ℂ, volume N = 0 → volume (f '' N) = 0) ∧
      (∀ N : Set ℂ, volume N = 0 → volume (f.symm '' N) = 0) ∧
      (∀ s : Set ℂ, MeasurableSet s →
        volume (f '' s) = ∫⁻ z in s, ENNReal.ofReal (complexJacobian f z) ∂volume) ∧
      (∃ u : ℕ → ℂ → ℂ,
        (∀ n, ContDiff ℝ 1 (u n)) ∧
        (∀ R : ℝ, TendstoUniformlyOn u f atTop (closedBall 0 R)) ∧
        (∀ R : ℝ, Tendsto (fun n ↦ ∫⁻ z in closedBall 0 R,
          ‖fderiv ℝ (u n) z - fderiv ℝ f z‖ₑ ∂volume) atTop (𝓝 0))) := by
  obtain ⟨p, hp2, _, hcontr⟩ :=
    exists_beurlingLp_norm_mul_lt_one hμ.isBeltramiCoeff.nonneg hμ.isBeltramiCoeff.lt_one
  have : Fact (1 ≤ (p : ℝ≥0∞)) :=
    ⟨by exact_mod_cast (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp2.le⟩
  exact exists_compactBeltrami_solution_with_area_of_exp hp2 hμ
    (hcontr (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top)

end

end Complex
