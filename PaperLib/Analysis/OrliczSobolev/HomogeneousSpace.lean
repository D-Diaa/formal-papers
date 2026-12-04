module

public import PaperLib.Analysis.OrliczSobolev.WeakGradient
public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

/-!
# Homogeneous Orlicz–Sobolev Spaces $D^{1,\Phi}(E)$

Global Meyers–Serrin weak-gradient characterization of `D1Phi E Φ μ`, Stampacchia truncations
and smooth-cutoff multiplication, local `W^{1,m}` restriction and Euclidean Sobolev bounds under
lower power growth, weak-star sequential compactness with local Rellich–Kondrachov / Vallée-Poussin
convergence on balls, and non-vacuity witnesses.

## Main declarations
* `D1Phi.mem_d1PhiSubmodule_iff_exists_hasWeakFDerivOn`, `D1Phi.mkOfWeakGrad`,
  `D1Phi.sobolevEmbeddingL_mkOfWeakGrad`, `not_memOrlicz_const_of_ne_zero`,
  `OrliczSpace.eq_zero_of_hasWeakFDerivOn_zero`.
* `D1Phi.posPartAbove`, `D1Phi.posPart`, `D1Phi.negPart`, `D1Phi.contDiffSMul`.
* `D1Phi.memLp_and_eLpNorm_sobolev_of_pow_le`,
  `D1Phi.memLp_and_eLpNorm_sobolev_contDiffSMul_posPartAbove`.
* `D1Phi.toW1pOneCLM`, `D1Phi.exists_subseq_weakStar_and_loc_tendsto`.
* `nontrivial_d1Phi_euclidean_fin3`, `not_memOrlicz_one_euclidean_fin3`.
-/

@[expose] public noncomputable section
open Filter PaperLib.MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace symmDiff
namespace MeasureTheory

section WeakGradCharacterization
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- Compactly supported weak-gradient pairs in `OrliczSpace` belong to `d1PhiSubmodule E Φ μ`. -/
private lemma mem_d1PhiSubmodule_of_compact_support (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {u : E → ℝ} {g : OrliczSpace E Φ μ} {K : Set E} (hK : IsCompact K)
    (hu_int : Integrable u μ)
    (huK : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hgK : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    (hwk : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) :
    g ∈ d1PhiSubmodule E Φ μ := by
  have hg_int : Integrable g μ := by
    have hg_on := OrliczSpace.integrableOn_of_measure_ne_top g hK.measurableSet hK.measure_lt_top.ne
    exact (integrable_indicator_iff hK.measurableSet).2 hg_on |>.congr (by
      filter_upwards [hgK] with x hx
      by_cases hxK : x ∈ K <;> simp [hxK, hx])
  have hu_lp : MemLp u 1 (μ.restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact memLp_one_iff_integrable.2 hu_int
  have hg_lp : MemLp g 1 (μ.restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact memLp_one_iff_integrable.2 hg_int
  let w : TauCeti.W1p μ ⊤ 1 := TauCeti.W1p.mk (hu_lp.toLp u) (hg_lp.toLp g) <| by
    refine (hwk.congr_ae hu_lp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_lp.coeFn_toLp] with x hx; rw [hx]
  have hwK : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), x ∉ K →
      (w : TauCeti.Sobolev1JetLp μ ⊤ 1) x = 0 := by
    have hv : TauCeti.W1p.value w =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] K.indicator u := by
      rw [TauCeti.W1p.value_mk]
      filter_upwards [hu_lp.coeFn_toLp, ae_restrict_of_ae huK] with x h1 h2
      rw [h1]; by_cases hxK : x ∈ K <;> simp [hxK, h2]
    have hjet := TauCeti.W1p.coe_ae_eq_zero_of_not_mem_tsupport hv
    have hsub : tsupport (K.indicator u) ⊆ K :=
      closure_minimal Set.support_indicator_subset hK.isClosed
    filter_upwards [hjet] with x hx hxK
    exact hx fun hts ↦ hxK (hsub hts)
  let φ_seq : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hrOut : Tendsto (fun k ↦ (φ_seq k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1_ne_top : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.one_ne_top
  have hmem_k : ∀ k, OrliczSpace.normedBumpL hΔ2 (φ_seq k) g ∈ d1PhiSubmodule E Φ μ := fun k ↦ by
    obtain ⟨Φk, hΦk⟩ := TauCeti.W1p.normedBumpL_mem_range_of_ae_eq_zero h1_ne_top (φ_seq k) hK hwK
    have hgrad_eq : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ ⊤ 1 Φk) =
        TauCeti.W1p.gradient (TauCeti.W1p.normedBumpL h1_ne_top (φ_seq k) w) :=
      congrArg TauCeti.W1p.gradient hΦk
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, TauCeti.W1p.gradient_normedBumpL,
      show TauCeti.W1p.gradient w = hg_lp.toLp g from TauCeti.W1p.gradient_mk _ _ _] at hgrad_eq
    have hae1 : (fun x ↦ ∇ (Φk : E → ℝ) x) =ᵐ[μ]
        (φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g := by
      have h1 : ⇑(TauCeti.gradientTestFunctionLp (mu := μ) (Omega := ⊤) 1 Φk) =ᵐ[μ]
          fun x ↦ ∇ (Φk : E → ℝ) x := by
        let f1 : E → E := TauCeti.gradientTestFunctionLp (mu := μ) (Omega := ⊤) 1 Φk
        have h1' : f1 =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] fun x ↦ ∇ (Φk : E → ℝ) x :=
          TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := ⊤) 1 Φk
        rwa [Opens.coe_top, Measure.restrict_univ] at h1'
      have h2 : ⇑(TauCeti.normedBumpLp h1_ne_top (φ_seq k)
          (μ.restrict ((⊤ : Opens E) : Set E)) (hg_lp.toLp g)) =ᵐ[μ]
          (φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g := by
        simpa [Opens.coe_top, Measure.restrict_univ] using
          TauCeti.normedBumpLp_ae_eq_convolution h1_ne_top (φ_seq k) hg_lp
      exact h1.symm.trans ((EventuallyEq.of_eq (congrArg (fun z : Lp E 1 _ ↦ (z : E → E))
        hgrad_eq)).trans h2)
    have hae2 := OrliczSpace.normedBumpL_ae_eq_convolution hΔ2 (φ_seq k) g
      (memLp_one_iff_integrable.2 hg_int)
    have heq_orlicz : OrliczSpace.normedBumpL hΔ2 (φ_seq k) g =
        gradientTestFunctionOrlicz E Φ μ Φk :=
      OrliczSpace.ext (hae2.trans (hae1.symm.trans (coeFn_gradientTestFunctionOrlicz Φk).symm))
    rw [heq_orlicz]
    exact Submodule.le_topologicalClosure _ ⟨Φk, rfl⟩
  exact (d1PhiSubmodule E Φ μ).isClosed.mem_of_tendsto
    (OrliczSpace.tendsto_normedBumpL hΔ2 hrOut g) (Eventually.of_forall hmem_k)

/-- Pointwise Sobolev-conjugate annular control:
for `0 < R` and `0 < ε`, `Φ (|t| / R) ≤ ε * R ^ (-N) + Φ_* (m* * ε ^ (-1 / N) * |t|)`. -/
private lemma phi_div_radius_le_add_sobolevConjugate {N : ℕ} {ℓ m : ℝ} (hN : 1 ≤ N)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (N : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : ℝ) :
    Φ (|t| / R) ≤ ε * R ^ (-(N : ℝ)) +
      sobolevConjugate N Φ (sobolevConjugateExp N m * ε ^ (-(1 / (N : ℝ))) * |t|) := by
  have hΦs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hN
  set y := Φ (|t| / R)
  by_cases hy : y ≤ ε * R ^ (-(N : ℝ))
  · exact hy.trans (le_add_of_nonneg_right (hΦs.nonneg _))
  push Not at hy
  have hy_pos : 0 < y := lt_of_le_of_lt (by positivity) hy
  have hpow : y ^ (-(1 / (N : ℝ))) < ε ^ (-(1 / (N : ℝ))) * R := by
    have h1 : (ε * R ^ (-(N : ℝ))) ^ (1 / (N : ℝ)) < y ^ (1 / (N : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hy (one_div_pos.2 hN_pos)
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      show -(N : ℝ) * (1 / (N : ℝ)) = -1 by field_simp [hN_pos.ne'],
      Real.rpow_neg_one] at h1
    have h2 : ε ^ (1 / (N : ℝ)) < y ^ (1 / (N : ℝ)) * R := by
      have hm := mul_lt_mul_of_pos_right h1 hR
      rwa [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at hm
    have h3 : (y ^ (1 / (N : ℝ)))⁻¹ < (ε ^ (1 / (N : ℝ)))⁻¹ * R := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.rpow_pos_of_pos hy_pos _)]
      calc 1 = (ε ^ (1 / (N : ℝ)))⁻¹ * ε ^ (1 / (N : ℝ)) :=
            (inv_mul_cancel₀ (Real.rpow_pos_of_pos hε _).ne').symm
        _ < (ε ^ (1 / (N : ℝ)))⁻¹ * (y ^ (1 / (N : ℝ)) * R) :=
            mul_lt_mul_of_pos_left h2 (inv_pos.2 (Real.rpow_pos_of_pos hε _))
        _ = (ε ^ (1 / (N : ℝ)))⁻¹ * R * y ^ (1 / (N : ℝ)) := by ring
    rwa [← Real.rpow_neg hy_pos.le, ← Real.rpow_neg hε.le] at h3
  have hinv := (sobolevConjugateInv_bounds hΦ.out hℓ hℓm hmN hsc hy_pos).2
  rw [show nFunctionInv Φ y = |t| / R by
    rw [hΦ.out.nFunctionInv_apply, abs_of_nonneg (by positivity)]] at hinv
  have hmstar_pos : 0 < sobolevConjugateExp N m :=
    sobolevConjugateExp_pos (lt_of_lt_of_le hℓ hℓm) hmN
  have hbound_inv : sobolevConjugateInv N Φ y ≤
      sobolevConjugateExp N m * ε ^ (-(1 / (N : ℝ))) * |t| := by
    calc sobolevConjugateInv N Φ y
        ≤ sobolevConjugateExp N m * (y ^ (-(1 / (N : ℝ))) * (|t| / R)) := hinv
      _ ≤ sobolevConjugateExp N m * ((ε ^ (-(1 / (N : ℝ))) * R) * (|t| / R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow.le (div_nonneg (abs_nonneg t) hR.le)) hmstar_pos.le
      _ = sobolevConjugateExp N m * ε ^ (-(1 / (N : ℝ))) * |t| := by
          field_simp [hR.ne']
  have hy_le : y ≤ sobolevConjugate N Φ (sobolevConjugateExp N m * ε ^ (-(1 / (N : ℝ))) * |t|) := by
    have hmono := hΦs.strictMonoOn_Ici.monotoneOn
      (sobolevConjugateInv_nonneg hΦ.out hℓ hℓm hmN hsc y)
      (mul_nonneg (mul_nonneg hmstar_pos.le (Real.rpow_nonneg hε.le _)) (abs_nonneg t)) hbound_inv
    rw [sobolevConjugate_sobolevConjugateInv hΦ.out hℓ hℓm hmN hsc y, abs_of_pos hy_pos] at hmono
    exact hmono
  exact hy_le.trans (le_add_of_nonneg_left (by positivity))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma tendsto_toOrliczSpace_of_lintegral {F : Type*} [NormedAddCommGroup F]
    {g : ℕ → E → F} {f : OrliczSpace F Φ μ}
    (hg : ∀ n, MemOrlicz (toYoungFunction Φ) (g n) μ)
    (hlim : ∀ {c : ℝ≥0}, 0 < c →
      Tendsto (fun n ↦ ∫⁻ x, toYoungFunction Φ (‖f x - g n x‖₊ / c) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hg n).toOrliczSpace (g n)) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩; have hc : 0 < c := half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim hc).eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, OrliczSpace.norm_def, luxemburgNorm_def]
  have hle : eLuxemburgNorm (toYoungFunction Φ) ((hg n).toOrliczSpace (g n) - f : OrliczSpace F Φ μ)
      μ ≤ c := by
    refine (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction (OrliczSpace.aestronglyMeasurable _)
      hc).2 ?_
    have hae : ∀ᵐ x ∂μ,
        toYoungFunction Φ (‖((hg n).toOrliczSpace (g n) - f : OrliczSpace F Φ μ) x‖₊ / c) =
          toYoungFunction Φ (‖f x - g n x‖₊ / c) := by
      filter_upwards [OrliczSpace.coeFn_sub ((hg n).toOrliczSpace (g n)) f,
        OrliczSpace.coeFn_toOrliczSpace (hg n)] with x h1 h2
      rw [h1, Pi.sub_apply, h2, show ‖g n x - f x‖₊ = ‖f x - g n x‖₊ by
        ext; exact norm_sub_rev _ _]
    rw [lintegral_congr_ae hae]; exact (hN n hn).le
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_lt (half_lt_self hε)

/-- **Meyers–Serrin / weak-gradient characterization of `D1Phi E Φ μ`**:
under `2 ≤ N = Module.finrank ℝ E`, `0 < ℓ ≤ m < N`, and `HasScalingBounds Φ ℓ m`, an element
`g ∈ OrliczSpace E Φ μ` belongs to `d1PhiSubmodule E Φ μ` if and only if there exists
`u ∈ OrliczSpace ℝ (sobolevConjugate N Φ) μ` with `HasWeakFDerivOn μ ⊤ u (innerSL ℝ ∘ g)`. -/
theorem D1Phi.mem_d1PhiSubmodule_iff_exists_hasWeakFDerivOn {ℓ m : ℝ}
    (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (g : OrliczSpace E Φ μ) :
    g ∈ d1PhiSubmodule E Φ μ ↔
      ∃ u : OrliczSpace ℝ (sobolevConjugate (Module.finrank ℝ E) Φ) μ,
        TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x)) := by
  constructor
  · intro hg
    exact ⟨D1Phi.sobolevEmbeddingL ⟨g, hg⟩,
      D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc ⟨g, hg⟩⟩
  · rintro ⟨u, hwk⟩
    set N := Module.finrank ℝ E
    set Φs := sobolevConjugate N Φ
    have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
    have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hℓm
    have hΔ2s : SatisfiesDelta2 (toYoungFunction Φs) :=
      (hasScalingBounds_sobolevConjugate hΦ.out hℓ hℓm hmN hsc).satisfiesDelta2 hΦs
        (sobolevConjugateExp_mono hℓ hℓm hmN)
    obtain ⟨C_cut, hC_nn, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
    let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hR_pos : ∀ n, 0 < R n := fun n ↦ by dsimp [R]; positivity
    choose ρ ρ' hρ_cd hρ_01 hρ_one hρ_zero hρ_fderiv hρ'_bd using
      fun n ↦ hcut 0 (R n) (hR_pos n)
    have hgrad_ρ_bd : ∀ n x, ‖∇ (ρ n) x‖ ≤ C_cut * (R n)⁻¹ := fun n x ↦ by
      rw [_root_.gradient, LinearIsometryEquiv.norm_map, (hρ_fderiv n x).fderiv]
      exact hρ'_bd n x
    have hgrad_ρ_zero_in : ∀ n x, x ∈ Metric.ball (0 : E) (R n) → ∇ (ρ n) x = 0 := fun n x hx ↦ by
      have hev : ρ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
          hρ_one n y (Metric.ball_subset_closedBall hy)
      rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    have hgrad_ρ_zero_out : ∀ n x, x ∉ Metric.closedBall (0 : E) (2 * R n) → ∇ (ρ n) x = 0 :=
      fun n x hx ↦ by
        rw [Metric.mem_closedBall, not_le] at hx
        have hev : ρ n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.dist
            continuous_const)).mem_nhds hx) fun y hy ↦ hρ_zero n y hy
        rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    let g_fn : ℕ → E → E := fun n x ↦ ρ n x • g x + u x • ∇ (ρ n) x
    have hK_meas : ∀ n, MeasurableSet (Metric.closedBall (0 : E) (2 * R n)) := fun _ ↦
      Metric.isClosed_closedBall.measurableSet
    have hK_fin : ∀ n, μ (Metric.closedBall (0 : E) (2 * R n)) ≠ (∞ : ℝ≥0∞) := fun n ↦
      (isCompact_closedBall (0 : E) (2 * R n)).measure_lt_top.ne
    have hAnn_meas : ∀ n,
        MeasurableSet (Metric.closedBall (0 : E) (2 * R n) \ Metric.ball 0 (R n)) :=
      fun n ↦ (hK_meas n).diff Metric.isOpen_ball.measurableSet
    have hu_grad_mem : ∀ n, MemOrlicz (toYoungFunction Φ) (fun x ↦ u x • ∇ (ρ n) x) μ := fun n ↦ by
      have hasm : AEStronglyMeasurable (fun x ↦ u x • ∇ (ρ n) x) μ :=
        (OrliczSpace.aestronglyMeasurable u).smul
          (ContDiff.continuous_gradient (hρ_cd n ⊤) (by simp)).aestronglyMeasurable
      refine (memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction hΔ2).2 ⟨hasm, ?_⟩
      rw [orliczModular_def]
      let K := Metric.closedBall (0 : E) (2 * R n)
      let M_n : ℝ := sobolevConjugateExp N m * (C_cut + 1)
      have hM_pos : 0 < M_n :=
        mul_pos (sobolevConjugateExp_pos (lt_of_lt_of_le hℓ hℓm) hmN) (by linarith)
      let c_inv : ℝ≥0 := ⟨M_n⁻¹, inv_nonneg.2 hM_pos.le⟩
      have hc_pos : 0 < c_inv := inv_pos.2 hM_pos
      have hmod_u : ∫⁻ x, toYoungFunction Φs (‖u x‖₊ / c_inv) ∂μ < (∞ : ℝ≥0∞) :=
        (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦs.isYoungFunction hΔ2s
          (OrliczSpace.aestronglyMeasurable u)).1 (OrliczSpace.eLuxemburgNorm_lt_top u) c_inv hc_pos
      have hpt : ∀ x, toYoungFunction Φ ‖u x • ∇ (ρ n) x‖₊ ≤
          K.indicator (fun _ ↦ ENNReal.ofReal ((R n) ^ (-(N : ℝ)))) x +
            toYoungFunction Φs (‖u x‖₊ / c_inv) := fun x ↦ by
        by_cases hxK : x ∈ K
        · rw [indicator_of_mem hxK, toYoungFunction_apply, toYoungFunction_apply, coe_nnNorm,
            NNReal.coe_div, coe_nnNorm, show (c_inv : ℝ) = M_n⁻¹ from rfl, div_inv_eq_mul,
            mul_comm ‖u x‖ M_n]
          have hle1 : ‖u x • ∇ (ρ n) x‖ ≤ abs ((C_cut + 1) * |u x|) / R n := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_abs,
              abs_of_pos (by linarith : 0 < C_cut + 1), mul_div_assoc]
            have hb := hgrad_ρ_bd n x
            rw [← div_eq_mul_inv] at hb
            calc |u x| * ‖∇ (ρ n) x‖ ≤ |u x| * (C_cut / R n) :=
                  mul_le_mul_of_nonneg_left hb (abs_nonneg _)
              _ ≤ |u x| * ((C_cut + 1) / R n) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (by linarith) (hR_pos n).le) (abs_nonneg _)
              _ = (C_cut + 1) * (|u x| / R n) := by ring
          have hstep := (hΦ.out.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
            (div_nonneg (abs_nonneg _) (hR_pos n).le) hle1).trans
            (phi_div_radius_le_add_sobolevConjugate (le_trans (by norm_num) hN)
              hℓ hℓm hmN hsc (hR_pos n) zero_lt_one ((C_cut + 1) * |u x|))
          rw [Real.one_rpow, one_mul, mul_one, abs_mul, abs_abs,
            abs_of_pos (by linarith : 0 < C_cut + 1), ← mul_assoc] at hstep
          rw [Real.norm_eq_abs]
          exact (ENNReal.ofReal_le_ofReal hstep).trans_eq
            (ENNReal.ofReal_add (Real.rpow_nonneg (hR_pos n).le _) (hΦs.nonneg _))
        · simp [hgrad_ρ_zero_out n x hxK, hxK, toYoungFunction_apply, hΦ.out.map_zero]
      refine (lintegral_mono hpt).trans_lt ?_
      rw [lintegral_add_left (measurable_const.indicator (hK_meas n)),
        lintegral_indicator (hK_meas n), setLIntegral_const]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK_fin n).lt_top,
        hmod_u⟩
    have hρg_mem : ∀ n, MemOrlicz (toYoungFunction Φ) (fun x ↦ ρ n x • g x) μ := fun n ↦
      memOrlicz_iff.2 ⟨((hρ_cd n ⊤).continuous.aestronglyMeasurable).smul
          (OrliczSpace.aestronglyMeasurable g),
        (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_smul,
            Real.norm_of_nonneg (hρ_01 n x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hρ_01 n x).2)).trans_lt
          (OrliczSpace.eLuxemburgNorm_lt_top g)⟩
    have hg_mem : ∀ n, MemOrlicz (toYoungFunction Φ) (g_fn n) μ := fun n ↦
      (hρg_mem n).add hΦ.out.isYoungFunction (hu_grad_mem n)
    have hg_sub : ∀ n, (hg_mem n).toOrliczSpace (g_fn n) ∈ d1PhiSubmodule E Φ μ := fun n ↦ by
      let K := Metric.closedBall (0 : E) (2 * R n)
      have hu_int_n : Integrable (fun x ↦ ρ n x • u x) μ := by
        have hon : IntegrableOn u K μ :=
          OrliczSpace.integrableOn_of_measure_ne_top u (hK_meas n) (hK_fin n)
        have h1 : Integrable (K.indicator u) μ := (integrable_indicator_iff (hK_meas n)).2 hon
        refine h1.mono (((hρ_cd n ⊤).continuous.aestronglyMeasurable).smul
          (OrliczSpace.aestronglyMeasurable u)) (Eventually.of_forall fun x ↦ ?_)
        by_cases hxK : x ∈ K
        · rw [indicator_of_mem hxK, norm_smul, Real.norm_of_nonneg (hρ_01 n x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hρ_01 n x).2
        · rw [Metric.mem_closedBall, not_le] at hxK
          simp [hρ_zero n x hxK]
      have hwk_n : TauCeti.HasWeakFDerivOn μ ⊤ (fun x ↦ ρ n x • u x)
          (fun x ↦ innerSL ℝ (((hg_mem n).toOrliczSpace (g_fn n)) x)) := by
        refine (hwk.contDiff_smul_gradient (hρ_cd n ⊤)).congr_ae_deriv ?_
        rw [Opens.coe_top, Measure.restrict_univ]
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hg_mem n)] with x hx
        rw [hx]
      refine mem_d1PhiSubmodule_of_compact_support hΔ2 (isCompact_closedBall 0 (2 * R n)) hu_int_n
        (Eventually.of_forall fun x hxK ↦ ?_) ?_ hwk_n
      · rw [Metric.mem_closedBall, not_le] at hxK; simp [hρ_zero n x hxK]
      · filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hg_mem n)] with x hx hxK
        rw [hx]; dsimp [g_fn]
        have hxdist : 2 * R n < dist x 0 := by rwa [Metric.mem_closedBall, not_le] at hxK
        simp [hρ_zero n x hxdist, hgrad_ρ_zero_out n x hxK]
    -- Show `ρ_n • g → g` and `u • ∇ ρ_n → 0` in `OrliczSpace E Φ μ`
    have htend1 : Tendsto (fun n ↦ (hρg_mem n).toOrliczSpace (fun x ↦ ρ n x • g x)) atTop
        (𝓝 g) := by
      refine tendsto_toOrliczSpace_of_lintegral hρg_mem fun {c} hc ↦ ?_
      have hdom : ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ ≠ (∞ : ℝ≥0∞) :=
        ((eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦ.out.isYoungFunction hΔ2
          (OrliczSpace.aestronglyMeasurable g)).1 (OrliczSpace.eLuxemburgNorm_lt_top g) c hc).ne
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) ∂μ by simp]
      refine tendsto_lintegral_of_dominated_convergence (fun x ↦ toYoungFunction Φ (‖g x‖₊ / c))
        (fun n ↦ hΦ.out.isYoungFunction.measurable.comp
          ((((OrliczSpace.stronglyMeasurable g).sub
            (((hρ_cd n ⊤).continuous.stronglyMeasurable).smul
              (OrliczSpace.stronglyMeasurable g))).nnNorm).measurable.div_const c))
        (fun n ↦ Eventually.of_forall fun x ↦ hΦ.out.isYoungFunction.monotone
          (div_le_div_of_nonneg_right (by
            change ‖g x - ρ n x • g x‖ ≤ ‖g x‖
            rw [show g x - ρ n x • g x = (1 - ρ n x) • g x by rw [sub_smul, one_smul],
              norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hρ_01 n x).2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hρ_01 n x).1])) zero_le))
        hdom (Eventually.of_forall fun x ↦ ?_)
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ ?_
      have hx_in : x ∈ Metric.closedBall (0 : E) (R n) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hn₀.trans (by dsimp [R]; exact_mod_cast Nat.le_succ_of_le hn)
      simp [hρ_one n x hx_in, toYoungFunction_apply, hΦ.out.map_zero]
    have htend2 : Tendsto (fun n ↦ (hu_grad_mem n).toOrliczSpace (fun x ↦ u x • ∇ (ρ n) x)) atTop
        (𝓝 0) := by
      refine tendsto_toOrliczSpace_of_lintegral (f := 0) hu_grad_mem fun {c} hc ↦ ?_
      have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.2 hc
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      let η₁ : ℝ≥0∞ := min η 1
      have hη₁_pos : 0 < η₁ := lt_min hη zero_lt_one
      have hη₁_ne_top : η₁ ≠ (∞ : ℝ≥0∞) :=
        ((min_le_right η 1).trans_lt ENNReal.one_lt_top).ne
      have hη₁_real_pos : 0 < η₁.toReal := ENNReal.toReal_pos hη₁_pos.ne' hη₁_ne_top
      let B₁ : ℝ := (μ (Metric.ball (0 : E) 1)).toReal
      have hB₁_nn : 0 ≤ B₁ := ENNReal.toReal_nonneg
      let ε_val : ℝ := η₁.toReal / (4 * ((2 : ℝ) ^ N * B₁ + 1))
      have hε_pos : 0 < ε_val := by dsimp [ε_val]; positivity
      let M_ε : ℝ := sobolevConjugateExp N m * ε_val ^ (-(1 / (N : ℝ))) * ((C_cut + 1) / (c : ℝ))
      have hMε_pos : 0 < M_ε := mul_pos
        (mul_pos (sobolevConjugateExp_pos (lt_of_lt_of_le hℓ hℓm) hmN)
          (Real.rpow_pos_of_pos hε_pos _)) (by positivity)
      let c_ε : ℝ≥0 := ⟨M_ε⁻¹, inv_nonneg.2 hMε_pos.le⟩
      have hcε_pos : 0 < c_ε := inv_pos.2 hMε_pos
      have hdom_u : ∫⁻ x, toYoungFunction Φs (‖u x‖₊ / c_ε) ∂μ ≠ (∞ : ℝ≥0∞) :=
        ((eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦs.isYoungFunction hΔ2s
          (OrliczSpace.aestronglyMeasurable u)).1
          (OrliczSpace.eLuxemburgNorm_lt_top u) c_ε hcε_pos).ne
      let tail_fn : ℕ → E → ℝ≥0∞ := fun n x ↦
        (Metric.ball (0 : E) (R n))ᶜ.indicator (fun y ↦ toYoungFunction Φs (‖u y‖₊ / c_ε)) x
      have htail_tend : Tendsto (fun n ↦ ∫⁻ x, tail_fn n x ∂μ) atTop (𝓝 0) := by
        rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) ∂μ by simp]
        refine tendsto_lintegral_of_dominated_convergence
          (fun x ↦ toYoungFunction Φs (‖u x‖₊ / c_ε))
          (fun n ↦ (hΦs.isYoungFunction.measurable.comp
            (((OrliczSpace.stronglyMeasurable u).nnNorm).measurable.div_const c_ε)).indicator
            Metric.isOpen_ball.measurableSet.compl)
          (fun n ↦ Eventually.of_forall fun x ↦ by
            dsimp [tail_fn]; by_cases hx : x ∈ (Metric.ball (0 : E) (R n))ᶜ <;> simp [hx])
          hdom_u (Eventually.of_forall fun x ↦ ?_)
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ ?_
        have hxb : x ∈ Metric.ball (0 : E) (R n) := by
          rw [Metric.mem_ball, dist_zero_right]
          exact hn₀.trans_lt (by dsimp [R]; exact_mod_cast Nat.lt_succ_of_le hn)
        simp [tail_fn, hxb]
      filter_upwards [htail_tend.eventually (Iio_mem_nhds
        (ENNReal.div_pos hη₁_pos.ne' (ENNReal.ofNat_ne_top (n := 2))))] with n hn
      have hzero_ae : ∀ᵐ x ∂μ,
          toYoungFunction Φ (‖(0 : OrliczSpace E Φ μ) x - u x • ∇ (ρ n) x‖₊ / c) =
            toYoungFunction Φ (‖u x • ∇ (ρ n) x‖₊ / c) := by
        filter_upwards [OrliczSpace.coeFn_zero (E := E) (Φ := Φ) (μ := μ)] with x hx
        rw [hx, Pi.zero_apply, zero_sub, nnNorm_neg]
      rw [lintegral_congr_ae hzero_ae]
      let K := Metric.closedBall (0 : E) (2 * R n)
      have hpt : ∀ x, toYoungFunction Φ (‖u x • ∇ (ρ n) x‖₊ / c) ≤
          K.indicator (fun _ ↦ ENNReal.ofReal (ε_val * (R n) ^ (-(N : ℝ)))) x + tail_fn n x := by
        intro x
        by_cases hxK : x ∈ K
        · by_cases hxb : x ∈ Metric.ball (0 : E) (R n)
          · simp [hgrad_ρ_zero_in n x hxb, toYoungFunction_apply, hΦ.out.map_zero]
          · rw [indicator_of_mem hxK]
            dsimp only [tail_fn]
            rw [indicator_of_mem (show x ∈ (Metric.ball (0 : E) (R n))ᶜ from hxb),
              toYoungFunction_apply, toYoungFunction_apply, NNReal.coe_div, coe_nnNorm,
              NNReal.coe_div, coe_nnNorm, show (c_ε : ℝ) = M_ε⁻¹ from rfl, div_inv_eq_mul,
              mul_comm ‖u x‖ M_ε]
            have hle1 : ‖u x • ∇ (ρ n) x‖ / (c : ℝ) ≤
                abs (((C_cut + 1) / (c : ℝ)) * |u x|) / R n := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_abs,
                abs_of_pos (by positivity : 0 < (C_cut + 1) / (c : ℝ))]
              have hb := hgrad_ρ_bd n x
              rw [← div_eq_mul_inv] at hb
              calc |u x| * ‖∇ (ρ n) x‖ / (c : ℝ)
                  ≤ |u x| * ((C_cut + 1) / R n) / (c : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (hb.trans (div_le_div_of_nonneg_right (by linarith) (hR_pos n).le))
                      (abs_nonneg _)) hc_pos.le
                _ = (C_cut + 1) / (c : ℝ) * |u x| / R n := by ring
            have hstep := (hΦ.out.strictMonoOn_Ici.monotoneOn
              (div_nonneg (norm_nonneg _) hc_pos.le) (div_nonneg (abs_nonneg _) (hR_pos n).le)
              hle1).trans (phi_div_radius_le_add_sobolevConjugate (le_trans (by norm_num) hN)
                hℓ hℓm hmN hsc (hR_pos n) hε_pos (((C_cut + 1) / (c : ℝ)) * |u x|))
            rw [abs_mul, abs_abs, abs_of_pos (by positivity : 0 < (C_cut + 1) / (c : ℝ)),
              ← mul_assoc] at hstep
            rw [Real.norm_eq_abs]
            exact (ENNReal.ofReal_le_ofReal hstep).trans_eq
              (ENNReal.ofReal_add (by positivity) (hΦs.nonneg _))
        · simp [hgrad_ρ_zero_out n x hxK, hxK, toYoungFunction_apply, hΦ.out.map_zero]
      have hK_vol : ENNReal.ofReal (ε_val * (R n) ^ (-(N : ℝ))) * μ K ≤ η₁ / 2 := by
        rw [μ.addHaar_closedBall 0 (by positivity : 0 ≤ 2 * R n),
          mul_pow, ← ENNReal.ofReal_toReal (Metric.isBounded_ball.measure_lt_top (μ := μ)).ne,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        have hcancel : (ε_val * (R n) ^ (-(N : ℝ))) * (((2 : ℝ) ^ N * (R n) ^ N) * B₁) =
            ε_val * ((2 : ℝ) ^ N * B₁) := by
          rw [← Real.rpow_natCast (R n) N]
          have h1 : (R n) ^ (-(N : ℝ)) * (R n) ^ (N : ℝ) = 1 := by
            rw [← Real.rpow_add (hR_pos n), neg_add_cancel, Real.rpow_zero]
          linear_combination ε_val * (2 : ℝ) ^ N * B₁ * h1
        rw [hcancel, ← ENNReal.ofReal_toReal hη₁_ne_top,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_den : (2 : ℝ) ^ N * B₁ ≤ (2 : ℝ) ^ N * B₁ + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle_den hε_pos.le
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ N * B₁ + 1 := by positivity
        have heq : ε_val * ((2 : ℝ) ^ N * B₁ + 1) = η₁.toReal / 4 := by
          dsimp [ε_val]
          field_simp [hden_pos.ne']
        linarith
      calc ∫⁻ x, toYoungFunction Φ (‖u x • ∇ (ρ n) x‖₊ / c) ∂μ
          ≤ ∫⁻ x, K.indicator (fun _ ↦ ENNReal.ofReal (ε_val * (R n) ^ (-(N : ℝ)))) x ∂μ +
              ∫⁻ x, tail_fn n x ∂μ := by
            refine (lintegral_mono hpt).trans_eq ?_
            exact lintegral_add_left (measurable_const.indicator (hK_meas n)) _
        _ ≤ η₁ / 2 + η₁ / 2 := by
            rw [lintegral_indicator (hK_meas n), setLIntegral_const]
            exact add_le_add hK_vol hn.le
        _ = η₁ := ENNReal.add_halves η₁
        _ ≤ η := min_le_left η 1
    have hsum_eq : ∀ n, (hg_mem n).toOrliczSpace (g_fn n) =
        (hρg_mem n).toOrliczSpace (fun x ↦ ρ n x • g x) +
          (hu_grad_mem n).toOrliczSpace (fun x ↦ u x • ∇ (ρ n) x) := fun n ↦ by
      apply OrliczSpace.ext
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hg_mem n),
        OrliczSpace.coeFn_add ((hρg_mem n).toOrliczSpace (fun x ↦ ρ n x • g x))
          ((hu_grad_mem n).toOrliczSpace (fun x ↦ u x • ∇ (ρ n) x)),
        OrliczSpace.coeFn_toOrliczSpace (hρg_mem n),
        OrliczSpace.coeFn_toOrliczSpace (hu_grad_mem n)] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    have htend_g : Tendsto (fun n ↦ (hg_mem n).toOrliczSpace (g_fn n)) atTop (𝓝 g) := by
      simp_rw [hsum_eq]
      simpa only [add_zero] using htend1.add htend2
    exact (d1PhiSubmodule E Φ μ).isClosed.mem_of_tendsto htend_g (Eventually.of_forall hg_sub)

/-- Construct an element of `D1Phi E Φ μ` from a pair
`(u, g) ∈ OrliczSpace ℝ Φ_* μ × OrliczSpace E Φ μ` with weak derivative `innerSL ℝ ∘ g`. -/
def D1Phi.mkOfWeakGrad {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : OrliczSpace ℝ (sobolevConjugate (Module.finrank ℝ E) Φ) μ)
    (g : OrliczSpace E Φ μ)
    (hwk : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) :
    D1Phi E Φ μ :=
  ⟨g, (D1Phi.mem_d1PhiSubmodule_iff_exists_hasWeakFDerivOn hN hℓ hℓm hmN hsc g).2 ⟨u, hwk⟩⟩

@[simp]
theorem D1Phi.coe_mkOfWeakGrad {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : OrliczSpace ℝ (sobolevConjugate (Module.finrank ℝ E) Φ) μ)
    (g : OrliczSpace E Φ μ)
    (hwk : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) :
    (D1Phi.mkOfWeakGrad hN hℓ hℓm hmN hsc u g hwk : OrliczSpace E Φ μ) = g := (rfl)

/-- Any nonzero constant function fails `MemOrlicz` on `(E, μ)` when `1 ≤ Module.finrank ℝ E`
and `μ` is an additive Haar measure. -/
theorem not_memOrlicz_const_of_ne_zero {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    (hdim : 1 ≤ Module.finrank ℝ E) {a : ℝ} (ha : a ≠ 0) :
    ¬ MemOrlicz (toYoungFunction Ψ) (fun _ : E ↦ a) μ := by
  intro hmem
  have hN_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le zero_lt_one hdim
  have huniv : μ univ = (∞ : ℝ≥0∞) := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hb_pos : (0 : ℝ≥0∞) < μ (Metric.ball 0 1) := Metric.measure_ball_pos μ 0 zero_lt_one
    have hb_ne_top : μ (Metric.ball 0 1) ≠ (∞ : ℝ≥0∞) :=
      (Metric.isBounded_ball.measure_lt_top (μ := μ)).ne
    have hb_real_pos : 0 < (μ (Metric.ball 0 1)).toReal := ENNReal.toReal_pos hb_pos.ne' hb_ne_top
    let rad : ℝ := max 1 (((r : ℝ) + 1) / (μ (Metric.ball 0 1)).toReal)
    have hrad_ge1 : 1 ≤ rad := le_max_left _ _
    have hpow : rad ≤ rad ^ Module.finrank ℝ E := by
      simpa using pow_le_pow_right₀ hrad_ge1 hdim
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (rad ^ Module.finrank ℝ E * (μ (Metric.ball 0 1)).toReal) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (r : ℝ) + 1 ≤ rad * (μ (Metric.ball 0 1)).toReal :=
            (div_le_iff₀ hb_real_pos).1 (le_max_right _ _)
          nlinarith [mul_le_mul_of_nonneg_right hpow hb_real_pos.le]
      _ = μ (Metric.closedBall 0 rad) := by
          rw [μ.addHaar_closedBall 0 (zero_le_one.trans hrad_ge1),
            ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hrad_ge1) _),
            ENNReal.ofReal_toReal hb_ne_top]
      _ ≤ μ univ := measure_mono (subset_univ _)
  let c : ℝ≥0 := (eLuxemburgNorm (toYoungFunction Ψ) (fun _ : E ↦ a) μ).toNNReal + 1
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have hle : eLuxemburgNorm (toYoungFunction Ψ) (fun _ : E ↦ a) μ ≤ (c : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hmem.eLuxemburgNorm_lt_top.ne, ENNReal.coe_le_coe]
    exact le_add_of_nonneg_right zero_le_one
  have h1 := (eLuxemburgNorm_le_coe_iff hΨ.isYoungFunction aestronglyMeasurable_const hc_pos).1 hle
  have hpos : 0 < toYoungFunction Ψ (‖a‖₊ / c) := by
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]
    exact ENNReal.ofReal_pos.2
      (hΨ.pos_of_ne_zero (div_pos (norm_pos_iff.2 ha) (NNReal.coe_pos.2 hc_pos)).ne')
  rw [lintegral_const, huniv, ENNReal.mul_top hpos.ne'] at h1
  exact not_lt_of_ge h1 ENNReal.one_lt_top

/-- An element of `OrliczSpace ℝ Ψ μ` (`1 ≤ dim E`) whose weak Fréchet derivative on `⊤` vanishes
is `0`. -/
theorem OrliczSpace.eq_zero_of_hasWeakFDerivOn_zero {Ψ : ℝ → ℝ} [hΨ : Fact (IsNFunction Ψ)]
    (hdim : 1 ≤ Module.finrank ℝ E) (w : OrliczSpace ℝ Ψ μ)
    (hw : TauCeti.HasWeakFDerivOn μ ⊤ w 0) : w = 0 := by
  obtain ⟨f, hf_cd, hwf, hdf⟩ := hw.exists_contDiffOn_one_ae_eq continuousOn_const
  rw [Opens.coe_top, Measure.restrict_univ] at hwf
  have hf_diff : Differentiable ℝ f := fun x ↦ (hdf x (Opens.mem_top x)).differentiableAt
  have hf_const : ∀ x, f x = f 0 := fun x ↦
    is_const_of_fderiv_eq_zero hf_diff (fun y ↦ (hdf y (Opens.mem_top y)).fderiv) x 0
  have hae_const : (w : E → ℝ) =ᵐ[μ] fun _ ↦ f 0 :=
    hwf.trans (Eventually.of_forall hf_const)
  have hf0 : f 0 = 0 := by
    by_contra hne
    exact not_memOrlicz_const_of_ne_zero (μ := μ) hΨ.out hdim hne
      ((OrliczSpace.memOrlicz w).congr_ae hae_const)
  apply OrliczSpace.ext
  have hconst0 : (fun _ : E ↦ f 0) =ᵐ[μ] (0 : E → ℝ) :=
    Eventually.of_forall fun _ ↦ hf0
  exact hae_const.trans (hconst0.trans (OrliczSpace.coeFn_zero (E := ℝ) (Φ := Ψ) (μ := μ)).symm)

/-- **`sobolevEmbeddingL` recovers `u` on `mkOfWeakGrad u g hwk`.** -/
@[simp]
theorem D1Phi.sobolevEmbeddingL_mkOfWeakGrad {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : OrliczSpace ℝ (sobolevConjugate (Module.finrank ℝ E) Φ) μ)
    (g : OrliczSpace E Φ μ)
    (hwk : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) :
    D1Phi.sobolevEmbeddingL (D1Phi.mkOfWeakGrad hN hℓ hℓm hmN hsc u g hwk) = u := by
  let v := D1Phi.mkOfWeakGrad hN hℓ hℓm hmN hsc u g hwk
  have hwk_v := D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc v
  have hsub := hwk_v.sub hwk
  have hdiff0 : TauCeti.HasWeakFDerivOn μ ⊤ (D1Phi.sobolevEmbeddingL v - u) 0 := by
    refine (hsub.congr_ae ?_).congr_ae_deriv (Eventually.of_forall fun x ↦ sub_self _)
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (OrliczSpace.coeFn_sub (D1Phi.sobolevEmbeddingL v) u).symm
  exact sub_eq_zero.1 (OrliczSpace.eq_zero_of_hasWeakFDerivOn_zero (le_trans (by norm_num) hN)
    (D1Phi.sobolevEmbeddingL v - u) hdiff0)

end WeakGradCharacterization

section TruncationsAndCutoffs
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- Restriction of a weak-gradient pair in Orlicz spaces to `TauCeti.W1p μ V 1` on any open set
`V` of finite measure. -/
def OrliczSpace.toW1pOne {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)]
    (u : OrliczSpace ℝ Ψ μ) (g : OrliczSpace E Φ μ)
    (hwk : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x)))
    (V : Opens E) (hμV : μ (V : Set E) ≠ (∞ : ℝ≥0∞)) :
    TauCeti.W1p μ V 1 :=
  TauCeti.W1p.mk (OrliczSpace.toL1RestrictCLM V.isOpen.measurableSet hμV u)
    (OrliczSpace.toL1RestrictCLM V.isOpen.measurableSet hμV g) <| by
      refine ((hwk.mono (subset_univ (V : Set E))).congr_ae
        (OrliczSpace.coeFn_toL1RestrictCLM V.isOpen.measurableSet hμV u).symm).congr_ae_deriv ?_
      filter_upwards [OrliczSpace.coeFn_toL1RestrictCLM V.isOpen.measurableSet hμV g] with x hx
      rw [hx]

/-- Global Stampacchia truncation weak derivative on `⊤`: for `(u, g)` in Orlicz spaces with
`HasWeakFDerivOn μ ⊤ u (innerSL ℝ ∘ g)` and any `k : ℝ`, `x ↦ max (u x - k) 0` has weak gradient
`{x | k < u x}.indicator g` on `⊤`. -/
theorem OrliczSpace.hasWeakFDerivOn_posPartAbove {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)]
    (u : OrliczSpace ℝ Ψ μ) (g : OrliczSpace E Φ μ)
    (hwk : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) (k : ℝ) :
    TauCeti.HasWeakFDerivOn μ ⊤ (fun x ↦ max (u x - k) 0)
      (fun x ↦ innerSL ℝ ({y | k < u y}.indicator g x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure]
  intro V hVc _
  have hμV : μ (V : Set E) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  let w := OrliczSpace.toW1pOne u g hwk V hμV
  have hv_ae : TauCeti.W1p.value w =ᵐ[μ.restrict V] u := by
    dsimp only [w, OrliczSpace.toW1pOne]; rw [TauCeti.W1p.value_mk]
    exact OrliczSpace.coeFn_toL1RestrictCLM V.isOpen.measurableSet hμV u
  have hg_ae : TauCeti.W1p.gradient w =ᵐ[μ.restrict V] g := by
    dsimp only [w, OrliczSpace.toW1pOne]; rw [TauCeti.W1p.gradient_mk]
    exact OrliczSpace.coeFn_toL1RestrictCLM V.isOpen.measurableSet hμV g
  refine ((TauCeti.W1p.hasWeakFDerivOn_posPartAbove ENNReal.one_ne_top k w).congr_ae
    ?_).congr_ae_deriv ?_
  · filter_upwards [hv_ae] with x hx; rw [hx]
  · filter_upwards [hv_ae, hg_ae] with x hvx hgx
    congr 1
    by_cases hku : k < u x
    · have hkw : k < TauCeti.W1p.value w x := by rwa [hvx]
      simp [hku, hkw, hgx]
    · have hkw : ¬ k < TauCeti.W1p.value w x := by rwa [hvx]
      simp [hku, hkw]

/-- **Stampacchia truncation `(u - k)⁺` (`0 ≤ k`) in `D1Phi E Φ μ`**. -/
def D1Phi.posPartAbove {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {k : ℝ} (hk : 0 ≤ k) (u : D1Phi E Φ μ) : D1Phi E Φ μ := by
  let U := D1Phi.sobolevEmbeddingL u
  let G : OrliczSpace E Φ μ := u.1
  have hU_mem : MemOrlicz (toYoungFunction (sobolevConjugate (Module.finrank ℝ E) Φ))
      (fun x ↦ max (U x - k) 0) μ :=
    memOrlicz_iff.2 ⟨(((continuous_id.sub continuous_const).max
        continuous_const).comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable U)),
      (eLuxemburgNorm_mono_ae
        (Fact.out : IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)).isYoungFunction.monotone
        (Eventually.of_forall fun x ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
            Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _))).trans_lt
        (OrliczSpace.eLuxemburgNorm_lt_top U)⟩
  have hS_meas : MeasurableSet {x : E | k < U x} :=
    measurableSet_lt measurable_const (OrliczSpace.stronglyMeasurable U).measurable
  have hG_mem : MemOrlicz (toYoungFunction Φ) ({x : E | k < U x}.indicator G) μ :=
    memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable G).indicator hS_meas,
      (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
        by_cases hx : k < U x <;> simp [hx])).trans_lt (OrliczSpace.eLuxemburgNorm_lt_top G)⟩
  refine D1Phi.mkOfWeakGrad hN hℓ hℓm hmN hsc (hU_mem.toOrliczSpace _) (hG_mem.toOrliczSpace _) ?_
  have hwk0 := OrliczSpace.hasWeakFDerivOn_posPartAbove U G
    (D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc u) k
  refine (hwk0.congr_ae ?_).congr_ae_deriv ?_
  · rw [Opens.coe_top, Measure.restrict_univ]
    exact (OrliczSpace.coeFn_toOrliczSpace hU_mem).symm
  · rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hG_mem] with x hx; rw [hx]

/-- Almost-everywhere value formula for `D1Phi.posPartAbove`:
`sobolevEmbeddingL (posPartAbove ... hk u) =ᵐ[μ] fun x ↦ max (sobolevEmbeddingL u x - k) 0`. -/
theorem D1Phi.sobolevEmbeddingL_posPartAbove_ae {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {k : ℝ} (hk : 0 ≤ k) (u : D1Phi E Φ μ) :
    ⇑(D1Phi.sobolevEmbeddingL (D1Phi.posPartAbove hN hℓ hℓm hmN hsc hk u)) =ᵐ[μ]
      fun x ↦ max (D1Phi.sobolevEmbeddingL u x - k) 0 := by
  dsimp only [D1Phi.posPartAbove]; rw [D1Phi.sobolevEmbeddingL_mkOfWeakGrad]
  exact OrliczSpace.coeFn_toOrliczSpace _

/-- Almost-everywhere weak-gradient formula for `D1Phi.posPartAbove`:
`⇑(posPartAbove ... hk u) =ᵐ[μ] {x | k < sobolevEmbeddingL u x}.indicator u.1`. -/
theorem D1Phi.coe_posPartAbove_ae {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {k : ℝ} (hk : 0 ≤ k) (u : D1Phi E Φ μ) :
    ⇑(D1Phi.posPartAbove hN hℓ hℓm hmN hsc hk u : OrliczSpace E Φ μ) =ᵐ[μ]
      {x : E | k < D1Phi.sobolevEmbeddingL u x}.indicator (u : OrliczSpace E Φ μ) := by
  dsimp only [D1Phi.posPartAbove]; rw [D1Phi.coe_mkOfWeakGrad]
  exact OrliczSpace.coeFn_toOrliczSpace _

/-- Norm contraction `‖posPartAbove ... hk u‖ ≤ ‖u‖` in `D1Phi E Φ μ`. -/
theorem D1Phi.norm_posPartAbove_le {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {k : ℝ} (hk : 0 ≤ k) (u : D1Phi E Φ μ) :
    ‖D1Phi.posPartAbove hN hℓ hℓm hmN hsc hk u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe u, OrliczSpace.norm_def, OrliczSpace.norm_def,
    luxemburgNorm_def, luxemburgNorm_def]
  refine ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_ne_top u.1) ?_
  rw [eLuxemburgNorm_congr_ae (D1Phi.coe_posPartAbove_ae hN hℓ hℓm hmN hsc hk u)]
  exact eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
    by_cases hx : k < D1Phi.sobolevEmbeddingL u x <;> simp [hx])

/-- Positive part `u⁺ = (u - 0)⁺` in `D1Phi E Φ μ`. -/
def D1Phi.posPart {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : D1Phi E Φ μ) : D1Phi E Φ μ :=
  D1Phi.posPartAbove hN hℓ hℓm hmN hsc le_rfl u

/-- Negative part `u⁻ = (-u)⁺` in `D1Phi E Φ μ`. -/
def D1Phi.negPart {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : D1Phi E Φ μ) : D1Phi E Φ μ :=
  D1Phi.posPart hN hℓ hℓm hmN hsc (-u)

theorem D1Phi.sobolevEmbeddingL_posPart_ae {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : D1Phi E Φ μ) :
    ⇑(D1Phi.sobolevEmbeddingL (D1Phi.posPart hN hℓ hℓm hmN hsc u)) =ᵐ[μ]
      fun x ↦ max (D1Phi.sobolevEmbeddingL u x) 0 := by
  dsimp only [D1Phi.posPart]
  filter_upwards [D1Phi.sobolevEmbeddingL_posPartAbove_ae hN hℓ hℓm hmN hsc le_rfl u] with x hx
  simpa using hx

theorem D1Phi.coe_posPart_ae {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : D1Phi E Φ μ) :
    ⇑(D1Phi.posPart hN hℓ hℓm hmN hsc u : OrliczSpace E Φ μ) =ᵐ[μ]
      {x : E | 0 < D1Phi.sobolevEmbeddingL u x}.indicator (u : OrliczSpace E Φ μ) :=
  D1Phi.coe_posPartAbove_ae hN hℓ hℓm hmN hsc le_rfl u

/-- **Multiplication by a smooth compactly supported cutoff `η ∈ C_c^∞(E)` in `D1Phi E Φ μ`**. -/
def D1Phi.contDiffSMul {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (u : D1Phi E Φ μ) : D1Phi E Φ μ := by
  let U := D1Phi.sobolevEmbeddingL u
  let G : OrliczSpace E Φ μ := u.1
  set N := Module.finrank ℝ E
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hℓm
  have hΔ2s : SatisfiesDelta2 (toYoungFunction Φs) :=
    (hasScalingBounds_sobolevConjugate hΦ.out hℓ hℓm hmN hsc).satisfiesDelta2 hΦs
      (sobolevConjugateExp_mono hℓ hℓm hmN)
  have hbd_ex := (hη.of_le (by simp)).exists_abs_le_and_norm_gradient_le hη_cpt
  have hηU_mem : MemOrlicz (toYoungFunction Φs) (fun x ↦ η x • U x) μ := by
    obtain ⟨M, hM, hbd, _⟩ := hbd_ex
    have hMU : MemOrlicz (toYoungFunction Φs) (fun x ↦ M • U x) μ :=
      (OrliczSpace.memOrlicz U).const_smul hΦs.isYoungFunction M
    exact memOrlicz_iff.2 ⟨(hη.continuous.aestronglyMeasurable).smul
        (OrliczSpace.aestronglyMeasurable U),
      (eLuxemburgNorm_mono_ae hΦs.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))).trans_lt
        hMU.eLuxemburgNorm_lt_top⟩
  have hηG_mem : MemOrlicz (toYoungFunction Φ) (fun x ↦ η x • G x) μ := by
    obtain ⟨M, hM, hbd, _⟩ := hbd_ex
    have hMG : MemOrlicz (toYoungFunction Φ) (fun x ↦ M • G x) μ :=
      (OrliczSpace.memOrlicz G).const_smul hΦ.out.isYoungFunction M
    exact memOrlicz_iff.2 ⟨(hη.continuous.aestronglyMeasurable).smul
        (OrliczSpace.aestronglyMeasurable G),
      (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))).trans_lt
        hMG.eLuxemburgNorm_lt_top⟩
  have hUgrad_mem : MemOrlicz (toYoungFunction Φ) (fun x ↦ U x • ∇ η x) μ := by
    obtain ⟨M, hM, _, hgradM⟩ := hbd_ex
    have hasm : AEStronglyMeasurable (fun x ↦ U x • ∇ η x) μ :=
      (OrliczSpace.aestronglyMeasurable U).smul
        (ContDiff.continuous_gradient hη (by simp)).aestronglyMeasurable
    refine (memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction hΔ2).2 ⟨hasm, ?_⟩
    rw [orliczModular_def]
    let K := tsupport η
    have hK_meas : MeasurableSet K := hη_cpt.isCompact.measurableSet
    have hK_fin : μ K ≠ (∞ : ℝ≥0∞) := hη_cpt.isCompact.measure_lt_top.ne
    let M₁ : ℝ := sobolevConjugateExp N m * (M + 1)
    have hM₁_pos : 0 < M₁ :=
      mul_pos (sobolevConjugateExp_pos (lt_of_lt_of_le hℓ hℓm) hmN) (by linarith)
    let c_inv : ℝ≥0 := ⟨M₁⁻¹, inv_nonneg.2 hM₁_pos.le⟩
    have hc_pos : 0 < c_inv := inv_pos.2 hM₁_pos
    have hmod_U : ∫⁻ x, toYoungFunction Φs (‖U x‖₊ / c_inv) ∂μ < (∞ : ℝ≥0∞) :=
      (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦs.isYoungFunction hΔ2s
        (OrliczSpace.aestronglyMeasurable U)).1 (OrliczSpace.eLuxemburgNorm_lt_top U) c_inv hc_pos
    have hpt : ∀ x, toYoungFunction Φ ‖U x • ∇ η x‖₊ ≤
        K.indicator (fun _ ↦ ENNReal.ofReal 1) x + toYoungFunction Φs (‖U x‖₊ / c_inv) := fun x ↦ by
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, toYoungFunction_apply, toYoungFunction_apply, coe_nnNorm,
          NNReal.coe_div, coe_nnNorm, show (c_inv : ℝ) = M₁⁻¹ from rfl, div_inv_eq_mul,
          mul_comm ‖U x‖ M₁]
        have hle1 : ‖U x • ∇ η x‖ ≤ abs ((M + 1) * |U x|) / 1 := by
          rw [div_one, norm_smul, Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_pos (by linarith : 0 < M + 1), mul_comm]
          exact mul_le_mul_of_nonneg_right ((hgradM x).trans (by linarith)) (abs_nonneg _)
        have hstep := (hΦ.out.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
          (div_nonneg (abs_nonneg _) zero_le_one) hle1).trans
          (phi_div_radius_le_add_sobolevConjugate (le_trans (by norm_num) hN)
            hℓ hℓm hmN hsc zero_lt_one zero_lt_one ((M + 1) * |U x|))
        rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, abs_mul, abs_abs,
          abs_of_pos (by linarith : 0 < M + 1), ← mul_assoc] at hstep
        rw [Real.norm_eq_abs]
        exact (ENNReal.ofReal_le_ofReal hstep).trans_eq
          (ENNReal.ofReal_add zero_le_one (hΦs.nonneg _))
      · have hfd : fderiv ℝ η x = 0 :=
          Function.notMem_support.1 fun h ↦ hxK (support_fderiv_subset ℝ h)
        simp [_root_.gradient, hfd, hxK, toYoungFunction_apply, hΦ.out.map_zero]
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_add_left (measurable_const.indicator hK_meas),
      lintegral_indicator hK_meas, setLIntegral_const]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin.lt_top, hmod_U⟩
  have hsum_mem : MemOrlicz (toYoungFunction Φ) (fun x ↦ η x • G x + U x • ∇ η x) μ :=
    hηG_mem.add hΦ.out.isYoungFunction hUgrad_mem
  refine D1Phi.mkOfWeakGrad hN hℓ hℓm hmN hsc (hηU_mem.toOrliczSpace _)
    (hsum_mem.toOrliczSpace _) ?_
  have hwk_prod := (D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc
    u).contDiff_smul_gradient hη
  refine (hwk_prod.congr_ae ?_).congr_ae_deriv ?_
  · rw [Opens.coe_top, Measure.restrict_univ]
    exact (OrliczSpace.coeFn_toOrliczSpace hηU_mem).symm
  · rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hsum_mem] with x hx; rw [hx]

/-- Almost-everywhere value formula for `D1Phi.contDiffSMul`. -/
theorem D1Phi.sobolevEmbeddingL_contDiffSMul_ae {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (u : D1Phi E Φ μ) :
    ⇑(D1Phi.sobolevEmbeddingL (D1Phi.contDiffSMul hN hℓ hℓm hmN hsc hη hη_cpt u)) =ᵐ[μ]
      fun x ↦ η x • D1Phi.sobolevEmbeddingL u x := by
  dsimp only [D1Phi.contDiffSMul]; rw [D1Phi.sobolevEmbeddingL_mkOfWeakGrad]
  exact OrliczSpace.coeFn_toOrliczSpace _

/-- Almost-everywhere weak-gradient formula for `D1Phi.contDiffSMul`:
`∇(η • u) = η • ∇u + u • ∇η`. -/
theorem D1Phi.coe_contDiffSMul_ae {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (u : D1Phi E Φ μ) :
    ⇑(D1Phi.contDiffSMul hN hℓ hℓm hmN hsc hη hη_cpt u : OrliczSpace E Φ μ) =ᵐ[μ]
      fun x ↦ η x • (u : OrliczSpace E Φ μ) x + D1Phi.sobolevEmbeddingL u x • ∇ η x := by
  dsimp only [D1Phi.contDiffSMul]; rw [D1Phi.coe_mkOfWeakGrad]
  exact OrliczSpace.coeFn_toOrliczSpace _

/-- **Local `W^{1,m}` membership and Euclidean Sobolev inequality under lower power growth**
`∀ t, C * |t| ^ m ≤ Φ t` (`C > 0`, `1 ≤ m < N = Module.finrank ℝ E`):
for any `w ∈ D1Phi E Φ μ` whose value `sobolevEmbeddingL w` vanishes `μ`-a.e. outside a compact
set `K`, both `w.1` (`L^m`) and `sobolevEmbeddingL w` (`L^{m*}`) belong to `MemLp`, and
`eLpNorm (sobolevEmbeddingL w) (.ofReal (sobolevConjugateExp N m)) μ ≤
  SNormLESNormFDerivOfEqConst ℝ μ m * eLpNorm (w : OrliczSpace E Φ μ) (.ofReal m) μ`. -/
theorem D1Phi.memLp_and_eLpNorm_sobolev_of_pow_le {ℓ m C : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm1 : 1 ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ))
    (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (hC : 0 < C) (hpow : ∀ t, C * |t| ^ m ≤ Φ t)
    (w : D1Phi E Φ μ) {K : Set E} (hK : IsCompact K)
    (hwK : ∀ᵐ x ∂μ, x ∉ K → D1Phi.sobolevEmbeddingL w x = 0) :
    MemLp (w : OrliczSpace E Φ μ) (ENNReal.ofReal m) μ ∧
      MemLp (D1Phi.sobolevEmbeddingL w)
        (ENNReal.ofReal (sobolevConjugateExp (Module.finrank ℝ E) m)) μ ∧
      eLpNorm (D1Phi.sobolevEmbeddingL w)
        (ENNReal.ofReal (sobolevConjugateExp (Module.finrank ℝ E) m)) μ ≤
        (SNormLESNormFDerivOfEqConst ℝ μ m : ℝ≥0∞) *
          eLpNorm (w : OrliczSpace E Φ μ) (ENNReal.ofReal m) μ := by
  set N := Module.finrank ℝ E
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hℓm
  -- First: `w.1 ∈ MemLp _ (.ofReal m) μ` directly from `C * |t|^m ≤ Φ(t)`
  have hg_lp : MemLp (w : OrliczSpace E Φ μ) (ENNReal.ofReal m) μ := by
    rw [← memOrlicz_powerYoung_iff hm1]
    refine (memOrlicz_iff_orliczModular_lt_top (isYoungFunction_powerYoung hm1)
      (satisfiesDelta2_powerYoung hm0.le)).2 ⟨OrliczSpace.aestronglyMeasurable w.1, ?_⟩
    have hmod_w : orliczModular (toYoungFunction Φ) w.1 μ < (∞ : ℝ≥0∞) :=
      ((memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction hΔ2).1
        (OrliczSpace.memOrlicz w.1)).2
    rw [orliczModular_def] at hmod_w ⊢
    have hpt : ∀ x, powerYoung m ‖(w : OrliczSpace E Φ μ) x‖₊ ≤
        ENNReal.ofReal C⁻¹ * toYoungFunction Φ ‖(w : OrliczSpace E Φ μ) x‖₊ := fun x ↦ by
      rw [powerYoung_apply, toYoungFunction_apply, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hm0.le, coe_nnNorm,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hC.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := hpow ‖(w : OrliczSpace E Φ μ) x‖
      rw [abs_of_nonneg (norm_nonneg _)] at hb
      exact (le_inv_mul_iff₀ hC).2 hb
    exact (lintegral_mono hpt).trans_lt
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmod_w))
  -- Second: `sobolevEmbeddingL w ∈ MemLp _ (.ofReal m) μ` via `C * |t|^m ≤ Φ t` +
  -- `tendsto_div_sobolevConjugate_atTop` + compact support `K`!
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hΔ2s : SatisfiesDelta2 (toYoungFunction Φs) :=
    (hasScalingBounds_sobolevConjugate hΦ.out hℓ hℓm hmN hsc).satisfiesDelta2 hΦs
      (sobolevConjugateExp_mono hℓ hℓm hmN)
  let U := D1Phi.sobolevEmbeddingL w
  have hU_lp_m : MemLp U (ENNReal.ofReal m) μ := by
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
      ((tendsto_div_sobolevConjugate_atTop hΦ.out hℓ hℓm hmN hsc).eventually
        (Metric.ball_mem_nhds 0 zero_lt_one))
    let T : ℝ := max t₀ 1
    have hT_ge1 : 1 ≤ T := le_max_right t₀ 1
    have hbig : ∀ t ≥ T, C * t ^ m ≤ Φs t := fun t ht ↦ by
      have hpos_s : 0 < Φs t := hΦs.pos_of_ne_zero (lt_of_lt_of_le zero_lt_one
        (hT_ge1.trans ht)).ne'
      have hb := ht₀ t ((le_max_left t₀ 1).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hΦ.out.nonneg t) hpos_s.le)] at hb
      have hΦ_le : Φ t ≤ Φs t := by simpa using (div_le_one hpos_s).1 hb.le
      have hp := hpow t
      rw [abs_of_nonneg (zero_le_one.trans (hT_ge1.trans ht))] at hp
      exact hp.trans hΦ_le
    rw [← memOrlicz_powerYoung_iff hm1]
    refine (memOrlicz_iff_orliczModular_lt_top (isYoungFunction_powerYoung hm1)
      (satisfiesDelta2_powerYoung hm0.le)).2 ⟨OrliczSpace.aestronglyMeasurable U, ?_⟩
    have hmod_U : orliczModular (toYoungFunction Φs) U μ < (∞ : ℝ≥0∞) :=
      ((memOrlicz_iff_orliczModular_lt_top hΦs.isYoungFunction hΔ2s).1
        (OrliczSpace.memOrlicz U)).2
    rw [orliczModular_def] at hmod_U ⊢
    have hpt : ∀ᵐ x ∂μ, powerYoung m ‖U x‖₊ ≤
        K.indicator (fun _ ↦ ENNReal.ofReal (T ^ m)) x +
          ENNReal.ofReal C⁻¹ * toYoungFunction Φs ‖U x‖₊ := by
      filter_upwards [hwK] with x hxK
      by_cases hmemK : x ∈ K
      · by_cases hUT : ‖U x‖ ≤ T
        · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
          rw [indicator_of_mem hmemK, powerYoung_apply, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hm0.le, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hUT hm0.le)
        · push Not at hUT
          refine le_trans ?_ (le_add_of_nonneg_left zero_le)
          rw [powerYoung_apply, toYoungFunction_apply, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hm0.le, coe_nnNorm,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hC.le)]
          exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hC).2 (hbig _ hUT.le))
      · have hUx0 : U x = 0 := hxK hmemK
        simp [hUx0, powerYoung_apply, ENNReal.zero_rpow_of_pos hm0]
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_add_left (measurable_const.indicator hK.measurableSet),
      lintegral_indicator hK.measurableSet, setLIntegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmod_U⟩
  -- Third: assemble `(U, w.1) ∈ W1p μ ⊤ (.ofReal m)`; compact support gives `w1p0Submodule`!
  let p : ℝ≥0∞ := ENNReal.ofReal m
  let pstar : ℝ≥0∞ := ENNReal.ofReal (sobolevConjugateExp N m)
  have hp1_fact : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.2 hm1⟩
  have hU_top : MemLp U p (μ.restrict (⊤ : Opens E)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  have hg_top : MemLp (w : OrliczSpace E Φ μ) p (μ.restrict (⊤ : Opens E)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  let W : TauCeti.W1p μ ⊤ p := TauCeti.W1p.mk (hU_top.toLp U) (hg_top.toLp w.1) <| by
    refine ((D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc w).congr_ae
      hU_top.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_top.coeFn_toLp] with x hx; rw [hx]
  have hp_ne_top : p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hW_mem0 : W ∈ TauCeti.w1p0Submodule μ ⊤ p :=
    TauCeti.W1p.mem_w1p0Submodule_top hp_ne_top W
  have hpstar_ne_top : pstar ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hmstar_pos : 0 < sobolevConjugateExp N m := sobolevConjugateExp_pos hm0 hmN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hN
  have hexp : pstar⁻¹ + (N : ℝ≥0∞)⁻¹ = p⁻¹ := by
    have hreal : (sobolevConjugateExp N m)⁻¹ + (N : ℝ)⁻¹ = m⁻¹ := by
      rw [sobolevConjugateExp_def, inv_div]; field_simp [hN_pos.ne', hm0.ne']; ring
    rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp,
      ← ENNReal.ofReal_inv_of_pos hmstar_pos, ← ENNReal.ofReal_inv_of_pos hN_pos,
      ← ENNReal.ofReal_inv_of_pos hm0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hmstar_pos.le) (inv_nonneg.2 hN_pos.le), hreal]
  have hgns := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient hpstar_ne_top hexp hW_mem0
  have hval_elp : eLpNorm (TauCeti.W1p.value W : E → ℝ) pstar (μ.restrict (⊤ : Opens E)) =
      eLpNorm U pstar μ := by
    have h1 : eLpNorm (TauCeti.W1p.value W : E → ℝ) pstar (μ.restrict (⊤ : Opens E)) =
        eLpNorm U pstar (μ.restrict (⊤ : Opens E)) := by
      rw [TauCeti.W1p.value_mk]; exact eLpNorm_congr_ae hU_top.coeFn_toLp
    rw [h1, Opens.coe_top, Measure.restrict_univ]
  have hgrad_elp : ‖TauCeti.W1p.gradient W‖ₑ = eLpNorm (w : OrliczSpace E Φ μ) p μ := by
    rw [TauCeti.W1p.gradient_mk, Lp.eNorm_def]
    have h1 : eLpNorm (hg_top.toLp w.1 : E → E) p (μ.restrict (⊤ : Opens E)) =
        eLpNorm (w : OrliczSpace E Φ μ) p (μ.restrict (⊤ : Opens E)) :=
      eLpNorm_congr_ae hg_top.coeFn_toLp
    rw [h1, Opens.coe_top, Measure.restrict_univ]
  rw [hval_elp, hgrad_elp, ENNReal.toReal_ofReal hm0.le] at hgns
  have hU_lt : eLpNorm U pstar μ < (∞ : ℝ≥0∞) :=
    hgns.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_lp.eLpNorm_lt_top)
  exact ⟨hg_lp, memLp_iff.2 hU_lt, hgns⟩

/-- Specialization of `D1Phi.memLp_and_eLpNorm_sobolev_of_pow_le` to smooth cutoffs of
Stampacchia truncations `η • (u - k)⁺` (`k ≥ 0`, `η ∈ C_c^∞(E)`). -/
theorem D1Phi.memLp_and_eLpNorm_sobolev_contDiffSMul_posPartAbove {ℓ m C : ℝ}
    (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm1 : 1 ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (hC : 0 < C) (hpow : ∀ t, C * |t| ^ m ≤ Φ t)
    {k : ℝ} (hk : 0 ≤ k) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (u : D1Phi E Φ μ) :
    let w := D1Phi.contDiffSMul hN hℓ hℓm hmN hsc hη hη_cpt
      (D1Phi.posPartAbove hN hℓ hℓm hmN hsc hk u)
    MemLp (w : OrliczSpace E Φ μ) (ENNReal.ofReal m) μ ∧
      MemLp (D1Phi.sobolevEmbeddingL w)
        (ENNReal.ofReal (sobolevConjugateExp (Module.finrank ℝ E) m)) μ ∧
      eLpNorm (D1Phi.sobolevEmbeddingL w)
        (ENNReal.ofReal (sobolevConjugateExp (Module.finrank ℝ E) m)) μ ≤
        (SNormLESNormFDerivOfEqConst ℝ μ m : ℝ≥0∞) *
          eLpNorm (w : OrliczSpace E Φ μ) (ENNReal.ofReal m) μ := by
  let w := D1Phi.contDiffSMul hN hℓ hℓm hmN hsc hη hη_cpt
    (D1Phi.posPartAbove hN hℓ hℓm hmN hsc hk u)
  refine D1Phi.memLp_and_eLpNorm_sobolev_of_pow_le hN hℓ hℓm hm1 hmN hsc hC hpow w
    hη_cpt.isCompact ?_
  filter_upwards [D1Phi.sobolevEmbeddingL_contDiffSMul_ae hN hℓ hℓm hmN hsc hη hη_cpt
    (D1Phi.posPartAbove hN hℓ hℓm hmN hsc hk u)] with x hx hxK
  rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul]

end TruncationsAndCutoffs

section Compactness
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- Continuous linear map restricting `D1Phi E Φ μ` to `TauCeti.W1p μ V 1` on any bounded open set
`V` (so `μ V < ∞`). -/
def D1Phi.toW1pOneCLM {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (V : Opens E) (hμV : μ (V : Set E) ≠ (∞ : ℝ≥0∞)) :
    D1Phi E Φ μ →L[ℝ] TauCeti.W1p μ V 1 :=
  let L₁ : D1Phi E Φ μ →L[ℝ] Lp ℝ 1 (μ.restrict (V : Set E)) :=
    (OrliczSpace.toL1RestrictCLM V.isOpen.measurableSet hμV).comp D1Phi.sobolevEmbeddingL
  let L₂ : D1Phi E Φ μ →L[ℝ] Lp E 1 (μ.restrict (V : Set E)) :=
    (OrliczSpace.toL1RestrictCLM V.isOpen.measurableSet hμV).comp (d1PhiSubmodule E Φ μ).subtypeL
  LinearMap.mkContinuous
    { toFun := fun u ↦ OrliczSpace.toW1pOne (D1Phi.sobolevEmbeddingL u) u.1
        (D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc u) V hμV
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext
        · dsimp only [OrliczSpace.toW1pOne]
          rw [TauCeti.W1p.value_mk, map_add, map_add, ← TauCeti.W1p.valueL_apply, map_add,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk,
            TauCeti.W1p.value_mk]
        · dsimp only [OrliczSpace.toW1pOne]
          rw [TauCeti.W1p.gradient_mk, Submodule.coe_add, map_add, ← TauCeti.W1p.gradientL_apply,
            map_add, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply,
            TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext
        · dsimp only [OrliczSpace.toW1pOne, RingHom.id_apply]
          rw [TauCeti.W1p.value_mk, map_smul, map_smul, ← TauCeti.W1p.valueL_apply, map_smul,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk]
        · dsimp only [OrliczSpace.toW1pOne, RingHom.id_apply]
          rw [TauCeti.W1p.gradient_mk, Submodule.coe_smul, map_smul, ← TauCeti.W1p.gradientL_apply,
            map_smul, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_mk] }
    (‖L₁‖ + ‖L₂‖) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
      dsimp only [OrliczSpace.toW1pOne]
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk, add_mul]
      exact add_le_add (L₁.le_opNorm u) (L₂.le_opNorm u)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Countable diagonal extraction of a common subsequence yielding a.e. convergence simultaneously
on a countable family of `L¹`-convergent restrictions. -/
private lemma exists_subseq_ae_forall_nat {ν : ℕ → Measure E} {f : ℕ → E → ℝ}
    {g : E → ℝ} (hmeas : ∀ k, TendstoInMeasure (ν k) f atTop g) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ∀ᵐ x ∂ν k, Tendsto (fun n ↦ f (ψ n) x) atTop (𝓝 (g x)) := by
  have hstep : ∀ (k : ℕ) (ρ : ℕ → ℕ), StrictMono ρ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ x ∂ν k, Tendsto (fun n ↦ f (ρ (σ n)) x) atTop (𝓝 (g x)) := fun k ρ hρ ↦ by
    obtain ⟨σ, hσ, hae⟩ := ((hmeas k).comp hρ.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨σ, hσ, hae⟩
  let build : ℕ → { ρ : ℕ → ℕ // StrictMono ρ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      ⟨prev.1 ∘ (hstep k prev.1 prev.2).choose,
        prev.2.comp (hstep k prev.1 prev.2).choose_spec.1⟩
  have hsub_ae : ∀ k, ∀ᵐ x ∂ν k, Tendsto (fun n ↦ f ((build (k + 1)).1 n) x) atTop (𝓝 (g x)) :=
    fun k ↦ (hstep k (build k).1 (build k).2).choose_spec.2
  have hstep_sub : ∀ k, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build (k + 1)).1 = (build k).1 ∘ τ := fun k ↦
    ⟨(hstep k (build k).1 (build k).2).choose, (hstep k (build k).1 (build k).2).choose_spec.1, rfl⟩
  have hle_sub : ∀ {a b : ℕ}, a ≤ b →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build b).1 = (build a).1 ∘ τ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ b hab ih =>
        obtain ⟨τ₁, hτ₁, heq₁⟩ := ih
        obtain ⟨τ₂, hτ₂, heq₂⟩ := hstep_sub b
        exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [heq₂, heq₁]; rfl⟩
  let ψ : ℕ → ℕ := fun n ↦ (build (n + 1)).1 n
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨τ, hτ, heq⟩ := hstep_sub (n + 1)
    change (build (n + 1)).1 n < (build (n + 2)).1 (n + 1)
    rw [heq, Function.comp_apply]
    exact (build (n + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1)))
  refine ⟨ψ, hψ_mono, fun k ↦ ?_⟩
  have htail : ∀ n, ∃ j ≥ n, ψ (n + k) = (build (k + 1)).1 j := fun n ↦ by
    obtain ⟨τ, hτ, heq⟩ := hle_sub (show k + 1 ≤ n + k + 1 by omega)
    refine ⟨τ (n + k), le_trans (Nat.le_add_right n k) (hτ.id_le (n + k)), ?_⟩
    change (build (n + k + 1)).1 (n + k) = (build (k + 1)).1 (τ (n + k))
    rw [heq, Function.comp_apply]
  choose idx hidx_ge hidx_eq using htail
  filter_upwards [hsub_ae k] with x hx
  rw [← tendsto_add_atTop_iff_nat k]
  have hidx_top : Tendsto idx atTop atTop :=
    tendsto_atTop_mono hidx_ge tendsto_id
  simpa only [Function.comp_def, ← hidx_eq] using hx.comp hidx_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma integrable_comp_norm_of_scaling {F : Type*} [NormedAddCommGroup F] {ℓ m : ℝ}
    (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) (f : OrliczSpace F Φ μ) :
    Integrable (fun x ↦ Φ ‖f x‖) μ := by
  have hmod : orliczModular (toYoungFunction Φ) f μ < (∞ : ℝ≥0∞) :=
    ((memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction
      (hsc.satisfiesDelta2 hΦ.out hℓm)).1 (OrliczSpace.memOrlicz f)).2
  rw [orliczModular_def] at hmod
  refine (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.out.continuous.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable f).norm)
    (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).1 ?_
  simpa only [toYoungFunction_apply, coe_nnNorm] using hmod.ne

/-- **Weak-star sequential compactness, local Rellich–Kondrachov / Vallée-Poussin strong
convergence on balls, global a.e. convergence, and modular/norm lower semicontinuity in
`D1Phi E Φ μ`** (Paper Lemma 2.7 & Corollary 2.8). -/
theorem D1Phi.exists_subseq_weakStar_and_loc_tendsto [IsSeparable μ] {ℓ m : ℝ}
    (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    {u : ℕ → D1Phi E Φ μ} (hbdd : ∃ M, ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : D1Phi E Φ μ), StrictMono φ ∧
      (∀ v : orliczClosure E (nComplement Φ) μ,
        Tendsto (fun n ↦ ∫ x, ⟪(u (φ n) : OrliczSpace E Φ μ) x, v.1 x⟫_ℝ ∂μ) atTop
          (𝓝 (∫ x, ⟪(u₀ : OrliczSpace E Φ μ) x, v.1 x⟫_ℝ ∂μ))) ∧
      (∀ w : orliczClosure ℝ (nComplement (sobolevConjugate (Module.finrank ℝ E) Φ)) μ,
        Tendsto (fun n ↦ ∫ x, D1Phi.sobolevEmbeddingL (u (φ n)) x * w.1 x ∂μ) atTop
          (𝓝 (∫ x, D1Phi.sobolevEmbeddingL u₀ x * w.1 x ∂μ))) ∧
      (∀ R : ℝ, 0 < R →
        Tendsto (fun n ↦ luxemburgNorm Φ
            (fun x ↦ D1Phi.sobolevEmbeddingL (u (φ n)) x - D1Phi.sobolevEmbeddingL u₀ x)
            (μ.restrict (Metric.ball 0 R)))
          atTop (𝓝 0)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ D1Phi.sobolevEmbeddingL (u (φ n)) x) atTop
        (𝓝 (D1Phi.sobolevEmbeddingL u₀ x))) ∧
      (orliczModular (toYoungFunction Φ) (u₀ : OrliczSpace E Φ μ) μ ≤
        liminf (fun n ↦ orliczModular (toYoungFunction Φ) (u (φ n) : OrliczSpace E Φ μ) μ)
          atTop) ∧
      (∫ x, Φ ‖(u₀ : OrliczSpace E Φ μ) x‖ ∂μ ≤
        liminf (fun n ↦ ∫ x, Φ ‖(u (φ n) : OrliczSpace E Φ μ) x‖ ∂μ) atTop) ∧
      (‖u₀‖ ≤ liminf (fun n ↦ ‖u (φ n)‖) atTop) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hu_le : ∀ n, ‖u n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left M₀ 0)
  set N := Module.finrank ℝ E
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hsc_s := hasScalingBounds_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hℓs : 0 < sobolevConjugateExp N ℓ := sobolevConjugateExp_pos hℓ (lt_of_le_of_lt hℓm hmN)
  have hℓms : sobolevConjugateExp N ℓ ≤ sobolevConjugateExp N m :=
    sobolevConjugateExp_mono hℓ hℓm hmN
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hℓm
  -- Step 1: weak* convergent subsequence for gradients `u_n.1` and values `sobolevEmbeddingL u_n`
  obtain ⟨φ₁, g₀, hφ₁, hwg⟩ := OrliczSpace.exists_subseq_weakStar_tendsto
    (u := fun n ↦ (u n : OrliczSpace E Φ μ))
    ⟨M, fun n ↦ by simpa [Submodule.norm_coe] using hu_le n⟩
  have hval_bdd : ∃ M₁, ∀ n, ‖D1Phi.sobolevEmbeddingL (u (φ₁ n))‖ ≤ M₁ :=
    ⟨donaldsonTrudingerConst E μ * M, fun n ↦
      (D1Phi.norm_sobolevEmbeddingL_le hN hℓ hℓm hmN hsc (u (φ₁ n))).trans
        (mul_le_mul_of_nonneg_left (hu_le (φ₁ n))
          (donaldsonTrudingerConst_pos E μ hN).le)⟩
  obtain ⟨φ₂, u₀_val, hφ₂, hwu⟩ := OrliczSpace.exists_subseq_weakStar_tendsto hval_bdd
  let ρ₁ : ℕ → ℕ := φ₁ ∘ φ₂
  have hρ₁ : StrictMono ρ₁ := hφ₁.comp hφ₂
  have hwg₁ : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪(u (ρ₁ n) : OrliczSpace E Φ μ) x, v.1 x⟫ ∂μ) atTop
        (𝓝 (∫ x, ⟪g₀ x, v.1 x⟫ ∂μ)) := fun v ↦ (hwg v).comp hφ₂.tendsto_atTop
  -- Step 2: weak* limit `(u₀_val, g₀)` satisfies `HasWeakFDerivOn μ ⊤`, hence gives `u₀ ∈ D1Phi`
  have hwk₀ : TauCeti.HasWeakFDerivOn μ ⊤ u₀_val (fun x ↦ innerSL ℝ (g₀ x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro w
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, (OrliczSpace.locallyIntegrable u₀_val).locallyIntegrableOn _,
      ((innerSL ℝ w).locallyIntegrableOn_comp
        ((OrliczSpace.locallyIntegrable g₀).locallyIntegrableOn _)).congr
        (Eventually.of_forall fun x ↦ by
          simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]),
      fun ψ ↦ ?_⟩
    let dψ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ w ψ
    have hdψ : (dψ : E → ℝ) = fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x w :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    have hdψ_cl : testFunctionOrlicz E (nComplement Φs) μ dψ ∈
        orliczClosure ℝ (nComplement Φs) μ := by
      obtain ⟨B, hB, hbd, _⟩ := (dψ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le
        dψ.hasCompactSupport
      refine mem_orliczClosure_of_ae_bound_of_support dψ.hasCompactSupport.isCompact.measurableSet
        dψ.hasCompactSupport.isCompact.measure_lt_top.ne hB ?_ ?_
      · filter_upwards [coeFn_testFunctionOrlicz (Φ := nComplement Φs) dψ] with x hx
        rw [hx, Real.norm_eq_abs]; exact hbd x
      · filter_upwards [coeFn_testFunctionOrlicz (Φ := nComplement Φs) dψ] with x hx hnx
        rw [hx]; exact image_eq_zero_of_notMem_tsupport hnx
    have hψw_mem : MemOrlicz (toYoungFunction (nComplement Φ)) (fun x ↦ ψ x • w) μ := by
      obtain ⟨B, hB, hbd, _⟩ := (ψ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le
        ψ.hasCompactSupport
      have hbd_w : ∀ x : E, ‖ψ x • w‖ ≤ B * ‖w‖ := fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg w)
      exact memOrlicz_of_bdd_support (Φ := nComplement Φ)
        (ψ.continuous.aestronglyMeasurable.smul aestronglyMeasurable_const)
        ψ.hasCompactSupport.isCompact.measurableSet ψ.hasCompactSupport.isCompact.measure_lt_top.ne
        (mul_nonneg hB (norm_nonneg w)) hbd_w
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    have hψw_cl : hψw_mem.toOrliczSpace (fun x ↦ ψ x • w) ∈
        orliczClosure E (nComplement Φ) μ := by
      obtain ⟨B, hB, hbd, _⟩ := (ψ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le
        ψ.hasCompactSupport
      refine mem_orliczClosure_of_ae_bound_of_support ψ.hasCompactSupport.isCompact.measurableSet
        ψ.hasCompactSupport.isCompact.measure_lt_top.ne (mul_nonneg hB (norm_nonneg w)) ?_ ?_
      · filter_upwards [OrliczSpace.coeFn_toOrliczSpace hψw_mem] with x hx
        rw [hx, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg w)
      · filter_upwards [OrliczSpace.coeFn_toOrliczSpace hψw_mem] with x hx hnx
        rw [hx, image_eq_zero_of_notMem_tsupport hnx, zero_smul]
    have ht1 : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (ψ : E → ℝ) x w •
        D1Phi.sobolevEmbeddingL (u (ρ₁ n)) x ∂μ) atTop
        (𝓝 (∫ x, lineDeriv ℝ (ψ : E → ℝ) x w • u₀_val x ∂μ)) := by
      have h := hwu ⟨testFunctionOrlicz E (nComplement Φs) μ dψ, hdψ_cl⟩
      have heq : ∀ f : OrliczSpace ℝ Φs μ,
          ∫ x, ⟪f x, (testFunctionOrlicz E (nComplement Φs) μ dψ) x⟫ ∂μ =
            ∫ x, lineDeriv ℝ (ψ : E → ℝ) x w • f x ∂μ := fun f ↦
        integral_congr_ae ((coeFn_testFunctionOrlicz (Φ := nComplement Φs) dψ).mono fun x hx ↦ by
          simp only [hx, hdψ, RCLike.inner_apply, conj_trivial, smul_eq_mul])
      simpa only [ρ₁, Function.comp_def, heq] using h
    have ht2 : Tendsto (fun n ↦ ∫ x, (ψ : E → ℝ) x •
        (innerSL ℝ ((u (ρ₁ n) : OrliczSpace E Φ μ) x)) w ∂μ) atTop
        (𝓝 (∫ x, (ψ : E → ℝ) x • (innerSL ℝ (g₀ x)) w ∂μ)) := by
      have h := hwg₁ ⟨hψw_mem.toOrliczSpace (fun x ↦ ψ x • w), hψw_cl⟩
      have heq : ∀ f : OrliczSpace E Φ μ,
          ∫ x, ⟪f x, (hψw_mem.toOrliczSpace (fun x ↦ ψ x • w)) x⟫ ∂μ =
            ∫ x, (ψ : E → ℝ) x • (innerSL ℝ (f x)) w ∂μ := fun f ↦
        integral_congr_ae ((OrliczSpace.coeFn_toOrliczSpace hψw_mem).mono fun x hx ↦ by
          dsimp only
          rw [hx, inner_smul_right, innerSL_apply_apply, smul_eq_mul])
      simpa only [heq] using h
    have hzero : ∀ n, (∫ x, lineDeriv ℝ (ψ : E → ℝ) x w •
          D1Phi.sobolevEmbeddingL (u (ρ₁ n)) x ∂μ) +
        (∫ x, (ψ : E → ℝ) x • (innerSL ℝ ((u (ρ₁ n) : OrliczSpace E Φ μ) x)) w ∂μ) = 0 := fun n ↦ by
      have hibp := ((D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc
        (u (ρ₁ n))).hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul ψ
      rw [← eq_neg_iff_add_eq_zero]; exact hibp
    have hsum := ht1.add ht2
    simp_rw [hzero] at hsum
    exact eq_neg_iff_add_eq_zero.2 (tendsto_nhds_unique hsum tendsto_const_nhds)
  let u₀ : D1Phi E Φ μ := D1Phi.mkOfWeakGrad hN hℓ hℓm hmN hsc u₀_val g₀ hwk₀
  have hu₀_val : D1Phi.sobolevEmbeddingL u₀ = u₀_val :=
    D1Phi.sobolevEmbeddingL_mkOfWeakGrad hN hℓ hℓm hmN hsc u₀_val g₀ hwk₀
  -- Step 3: local Rellich–Kondrachov compactness on balls `B(0, k+1) ⊂⊂ B(0, k+2)` via Tychonoff
  let V : ℕ → Opens E := fun k ↦ ⟨Metric.ball (0 : E) ((k : ℝ) + 1), Metric.isOpen_ball⟩
  let Ω : ℕ → Opens E := fun k ↦ ⟨Metric.ball (0 : E) ((k : ℝ) + 2), Metric.isOpen_ball⟩
  have hVc : ∀ k, IsCompact (closure ((V k : Opens E) : Set E)) := fun k ↦
    (isCompact_closedBall (0 : E) ((k : ℝ) + 1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hVΩ : ∀ k, closure ((V k : Opens E) : Set E) ⊆ (Ω k : Set E) := fun k ↦
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hΩ_fin : ∀ k, μ (Ω k : Set E) ≠ (∞ : ℝ≥0∞) := fun k ↦
    (Metric.isBounded_ball.measure_lt_top (μ := μ)).ne
  have hV_fin : ∀ k, μ (V k : Set E) ≠ (∞ : ℝ≥0∞) := fun k ↦
    (Metric.isBounded_ball.measure_lt_top (μ := μ)).ne
  let T : ∀ k : ℕ, D1Phi E Φ μ →L[ℝ] Lp ℝ 1 (μ.restrict (V k : Set E)) := fun k ↦
    ((TauCeti.W1p.valueL (mu := μ) (Omega := V k) (p := 1)).comp
      (TauCeti.W1p.restrictL (SetLike.coe_subset_coe.1 (subset_closure.trans (hVΩ k))))).comp
      (D1Phi.toW1pOneCLM hN hℓ hℓm hmN hsc (Ω k) (hΩ_fin k))
  have hT_cpt : ∀ k, IsCompactOperator (T k) := fun k ↦
    (TauCeti.W1p.isCompactOperator_valueL_restrictL (hVc k) (hVΩ k)).comp_clm _
  have hT_ae : ∀ k (w : D1Phi E Φ μ),
      ⇑(T k w) =ᵐ[μ.restrict (V k : Set E)] D1Phi.sobolevEmbeddingL w := fun k w ↦ by
    dsimp only [T, ContinuousLinearMap.comp_apply]
    rw [TauCeti.W1p.valueL_apply]
    refine (TauCeti.W1p.value_restrictL_ae _ _).trans ?_
    have hval_Ω : ⇑(TauCeti.W1p.value (D1Phi.toW1pOneCLM hN hℓ hℓm hmN hsc (Ω k) (hΩ_fin k) w))
        =ᵐ[μ.restrict (Ω k : Set E)] D1Phi.sobolevEmbeddingL w := by
      change ⇑(TauCeti.W1p.value (OrliczSpace.toW1pOne (D1Phi.sobolevEmbeddingL w) w.1
          (D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc w) (Ω k) (hΩ_fin k)))
        =ᵐ[μ.restrict (Ω k : Set E)] D1Phi.sobolevEmbeddingL w
      dsimp only [OrliczSpace.toW1pOne]
      rw [TauCeti.W1p.value_mk]
      exact OrliczSpace.coeFn_toL1RestrictCLM (Ω k).isOpen.measurableSet (hΩ_fin k) _
    exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans (hVΩ k)) hval_Ω
  have hS_cpt : IsCompact (univ.pi fun k : ℕ ↦ closure (T k '' Metric.closedBall 0 M)) :=
    isCompact_univ_pi fun k ↦ (hT_cpt k).isCompact_closure_image_closedBall M
  obtain ⟨a, -, φ₃, hφ₃, hxa⟩ := hS_cpt.tendsto_subseq
    (x := fun n k ↦ T k (u (ρ₁ n))) fun n k _ ↦
      subset_closure ⟨u (ρ₁ n), mem_closedBall_zero_iff.2 (hu_le (ρ₁ n)), rfl⟩
  have hxa' : ∀ k, Tendsto (fun n ↦ T k (u (ρ₁ (φ₃ n)))) atTop (𝓝 (a k)) := tendsto_pi_nhds.1 hxa
  -- Identify `a k = T k u₀` via set integrals against `1_s ∈ orliczClosure`
  have ha_eq : ∀ k, a k = T k u₀ := fun k ↦ by
    apply Lp.ext
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ (L1.integrable_coeFn (a k)).integrableOn)
      (fun s _ _ ↦ (L1.integrable_coeFn (T k u₀)).integrableOn) fun s hs _ ↦ ?_
    let sV : Set E := s ∩ (V k : Set E)
    have hsV_meas : MeasurableSet sV := hs.inter (V k).isOpen.measurableSet
    have hsV_fin : μ sV ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top (hV_fin k) (measure_mono inter_subset_right)
    have hL1_lim : Tendsto (fun n ↦ ∫ x in s, (T k (u (ρ₁ (φ₃ n)))) x ∂μ.restrict (V k : Set E))
        atTop (𝓝 (∫ x in s, (a k) x ∂μ.restrict (V k : Set E))) := by
      let I_s : Lp ℝ 1 (μ.restrict (V k : Set E)) →L[ℝ] ℝ :=
        (L1.integralCLM (α := E) (E := ℝ) (μ := (μ.restrict (V k : Set E)).restrict s)).comp
          (LpToLpRestrictCLM E ℝ ℝ (μ.restrict (V k : Set E)) 1 s)
      have hIs : ∀ f : Lp ℝ 1 (μ.restrict (V k : Set E)),
          I_s f = ∫ x in s, f x ∂μ.restrict (V k : Set E) := fun f ↦ by
        dsimp [I_s]
        rw [← L1.integral_eq, L1.integral_eq_integral]
        exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s f)
      simpa only [Function.comp_def, hIs] using (I_s.continuous.tendsto (a k)).comp (hxa' k)
    have hws_lim : Tendsto (fun n ↦ ∫ x in s, (T k (u (ρ₁ (φ₃ n)))) x ∂μ.restrict (V k : Set E))
        atTop (𝓝 (∫ x in s, (T k u₀) x ∂μ.restrict (V k : Set E))) := by
      have hw1 := (hwu ⟨OrliczSpace.indicatorConst (Φ := nComplement Φs) hsV_meas hsV_fin (1 : ℝ),
        indicatorConst_mem_orliczClosure hsV_meas hsV_fin (1 : ℝ)⟩).comp hφ₃.tendsto_atTop
      have heq_int : ∀ w : D1Phi E Φ μ,
          ∫ x, ⟪D1Phi.sobolevEmbeddingL w x,
            (OrliczSpace.indicatorConst (Φ := nComplement Φs) hsV_meas hsV_fin (1 : ℝ)) x⟫ ∂μ =
            ∫ x in s, (T k w) x ∂μ.restrict (V k : Set E) := fun w ↦ by
        rw [Measure.restrict_restrict hs]
        calc ∫ x, ⟪D1Phi.sobolevEmbeddingL w x,
              (OrliczSpace.indicatorConst (Φ := nComplement Φs) hsV_meas hsV_fin (1 : ℝ)) x⟫ ∂μ
            = ∫ x, sV.indicator (fun y ↦ D1Phi.sobolevEmbeddingL w y) x ∂μ := by
              refine integral_congr_ae ((OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φs)
                hsV_meas hsV_fin (1 : ℝ)).mono fun x hx ↦ ?_)
              dsimp only; rw [hx]; by_cases hxV : x ∈ sV <;> simp [hxV]
          _ = ∫ x in sV, D1Phi.sobolevEmbeddingL w x ∂μ := integral_indicator hsV_meas
          _ = ∫ x in sV, (T k w) x ∂μ :=
              integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right
                (hT_ae k w).symm)
      simpa only [Function.comp_def, ρ₁, heq_int, ← hu₀_val] using hw1
    exact tendsto_nhds_unique hL1_lim hws_lim
  -- Step 4: diagonal extraction for global `μ`-a.e. convergence
  let ρ₂ : ℕ → ℕ := ρ₁ ∘ φ₃
  have hρ₂ : StrictMono ρ₂ := hρ₁.comp hφ₃
  have hmeas_V : ∀ k, TendstoInMeasure (μ.restrict (V k : Set E))
      (fun n ↦ ⇑(D1Phi.sobolevEmbeddingL (u (ρ₂ n)))) atTop
      ⇑(D1Phi.sobolevEmbeddingL u₀) := fun k ↦ by
    have hT_lim : Tendsto (fun n ↦ T k (u (ρ₂ n))) atTop (𝓝 (T k u₀)) := by
      simpa only [ρ₂, Function.comp_def, ha_eq k] using hxa' k
    exact (tendstoInMeasure_of_tendsto_Lp hT_lim).congr (fun n ↦ hT_ae k (u (ρ₂ n))) (hT_ae k u₀)
  obtain ⟨φ₄, hφ₄, hae_V⟩ := exists_subseq_ae_forall_nat hmeas_V
  let φ : ℕ → ℕ := ρ₂ ∘ φ₄
  have hφ : StrictMono φ := hρ₂.comp hφ₄
  have hae_global : ∀ᵐ x ∂μ, Tendsto (fun n ↦ D1Phi.sobolevEmbeddingL (u (φ n)) x) atTop
      (𝓝 (D1Phi.sobolevEmbeddingL u₀ x)) := by
    have hcov : (⋃ k : ℕ, (V k : Set E)) = univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      exact ⟨k, show x ∈ Metric.ball (0 : E) ((k : ℝ) + 1) by
        rw [Metric.mem_ball, dist_zero_right]; linarith⟩
    have h := (ae_restrict_iUnion_iff (μ := μ) (s := fun k ↦ (V k : Set E))
      (p := fun x ↦ Tendsto (fun n ↦ D1Phi.sobolevEmbeddingL (u (φ n)) x) atTop
        (𝓝 (D1Phi.sobolevEmbeddingL u₀ x)))).2 hae_V
    rwa [hcov, Measure.restrict_univ] at h
  -- Step 5: assemble weak* limits, Vallée-Poussin strong `L^Φ(B_R)` convergence, and LSC
  have hwg_fin : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪(u (φ n) : OrliczSpace E Φ μ) x, v.1 x⟫ ∂μ) atTop
        (𝓝 (∫ x, ⟪(u₀ : OrliczSpace E Φ μ) x, v.1 x⟫ ∂μ)) := fun v ↦ by
    simpa [u₀, φ, ρ₂, Function.comp_def] using (hwg₁ v).comp (hφ₃.comp hφ₄).tendsto_atTop
  have hwu_fin : ∀ w : orliczClosure ℝ (nComplement Φs) μ,
      Tendsto (fun n ↦ ∫ x, D1Phi.sobolevEmbeddingL (u (φ n)) x * w.1 x ∂μ) atTop
        (𝓝 (∫ x, D1Phi.sobolevEmbeddingL u₀ x * w.1 x ∂μ)) := fun w ↦ by
    have h := (hwu w).comp (hφ₃.comp hφ₄).tendsto_atTop
    simpa only [Function.comp_def, φ, ρ₂, ρ₁, RCLike.inner_apply, conj_trivial, mul_comm,
      ← hu₀_val] using h
  have hloc_strong : ∀ R : ℝ, 0 < R →
      Tendsto (fun n ↦ luxemburgNorm Φ
          (fun x ↦ D1Phi.sobolevEmbeddingL (u (φ n)) x - D1Phi.sobolevEmbeddingL u₀ x)
          (μ.restrict (Metric.ball 0 R)))
        atTop (𝓝 0) := fun R _ ↦ by
    have hfin_ball : IsFiniteMeasure (μ.restrict (Metric.ball (0 : E) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
    let M_val : ℝ := donaldsonTrudingerConst E μ * M
    have hMv_nn : 0 ≤ M_val := mul_nonneg (donaldsonTrudingerConst_pos E μ hN).le hM_nn
    let C_vp : ℝ := simonenkoUpper (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m) M_val
    have hCvp_nn : 0 ≤ C_vp := simonenkoUpper_nonneg _ _ hMv_nn
    refine tendsto_luxemburgNorm_of_ae_tendsto_of_valleePoussin hΦ.out hΔ2
      (fun n ↦ (OrliczSpace.aestronglyMeasurable (D1Phi.sobolevEmbeddingL (u (φ n)))).restrict)
      (ae_restrict_of_ae hae_global) hΦs.continuous (fun t _ ↦ hΦs.nonneg t)
      (eventually_atTop.2 ⟨1, fun t ht ↦ hΦs.pos_of_ne_zero (by linarith)⟩)
      (tendsto_div_sobolevConjugate_atTop hΦ.out hℓ hℓm hmN hsc)
      (fun n ↦ (integrable_comp_norm_of_scaling hℓms hsc_s
        (D1Phi.sobolevEmbeddingL (u (φ n)))).integrableOn)
      hCvp_nn fun n ↦ ?_
    have hint := integrable_comp_norm_of_scaling hℓms hsc_s (D1Phi.sobolevEmbeddingL (u (φ n)))
    calc ∫ x in Metric.ball (0 : E) R, Φs ‖D1Phi.sobolevEmbeddingL (u (φ n)) x‖ ∂μ
        ≤ ∫ x, Φs ‖D1Phi.sobolevEmbeddingL (u (φ n)) x‖ ∂μ :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ hΦs.nonneg _)
      _ ≤ simonenkoUpper (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m)
            (luxemburgNorm Φs (D1Phi.sobolevEmbeddingL (u (φ n))) μ) :=
          integral_le_simonenkoUpper_luxemburgNorm hΦs hℓs hℓms hsc_s
            (OrliczSpace.memOrlicz (D1Phi.sobolevEmbeddingL (u (φ n))))
      _ ≤ C_vp := by
          dsimp only [C_vp]
          rw [← OrliczSpace.norm_def, simonenkoUpper_def, simonenkoUpper_def]
          have hle := (D1Phi.norm_sobolevEmbeddingL_le hN hℓ hℓm hmN hsc (u (φ n))).trans
            (mul_le_mul_of_nonneg_left (hu_le (φ n)) (donaldsonTrudingerConst_pos E μ hN).le)
          exact max_le_max (Real.rpow_le_rpow (norm_nonneg _) hle hℓs.le)
            (Real.rpow_le_rpow (norm_nonneg _) hle (hℓs.le.trans hℓms))
  have hlsc_mod := OrliczSpace.orliczModular_le_liminf_of_weakStar hwg_fin
  have hlsc_int := (OrliczSpace.integral_le_liminf_of_weakStar hwg_fin
    (fun n ↦ integrable_comp_norm_of_scaling hℓm hsc (u (φ n)).1)
    (C := simonenkoUpper ℓ m M) fun n ↦
      (integral_le_simonenkoUpper_luxemburgNorm hΦ.out hℓ hℓm hsc
        (OrliczSpace.memOrlicz (u (φ n)).1)).trans
        (by
          rw [← OrliczSpace.norm_def, Submodule.norm_coe, simonenkoUpper_def, simonenkoUpper_def]
          exact max_le_max (Real.rpow_le_rpow (norm_nonneg _) (hu_le (φ n)) hℓ.le)
            (Real.rpow_le_rpow (norm_nonneg _) (hu_le (φ n)) (hℓ.le.trans hℓm)))).2
  have hlsc_norm : ‖u₀‖ ≤ liminf (fun n ↦ ‖u (φ n)‖) atTop := by
    have h := OrliczSpace.norm_le_liminf_of_weakStar hwg_fin
      (R := M) (fun n ↦ by simpa [Submodule.norm_coe] using hu_le (φ n))
    simpa [Submodule.norm_coe] using h
  exact ⟨φ, u₀, hφ, hwg_fin, hwu_fin, hloc_strong, hae_global, hlsc_mod, hlsc_int, hlsc_norm⟩

end Compactness

section NonVacuityWitnesses

/-- **Positive non-vacuity witness**: `D1Phi (EuclideanSpace ℝ (Fin 3)) Φ volume` is `Nontrivial`
for every real $N$-function `Φ`, witnessed by a smooth bump test function on `ℝ³`. -/
theorem nontrivial_d1Phi_euclidean_fin3 {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] :
    Nontrivial (D1Phi (EuclideanSpace ℝ (Fin 3)) Φ volume) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ Opens.mem_top _⟩
  refine ⟨⟨D1Phi.ofTestFunctionₗ _ _ _ φ, 0, fun h0 ↦ ?_⟩⟩
  have hgrad0 : (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =ᵐ[volume] 0 := by
    have hcoe : gradientTestFunctionOrlicz (EuclideanSpace ℝ (Fin 3)) Φ volume φ = 0 := by
      simpa using congrArg Subtype.val h0
    have h1 := coeFn_gradientTestFunctionOrlicz (E := EuclideanSpace ℝ (Fin 3))
      (Φ := Φ) (μ := volume) φ
    have h2 : ⇑(gradientTestFunctionOrlicz (EuclideanSpace ℝ (Fin 3)) Φ volume φ) =ᵐ[volume] 0 := by
      simpa [hcoe] using (OrliczSpace.coeFn_zero (E := EuclideanSpace ℝ (Fin 3))
        (Φ := Φ) (μ := volume))
    exact h1.symm.trans h2
  have hgrad_all : ∀ x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := fun x ↦
    congrFun (Continuous.ae_eq_iff_eq volume (ContDiff.continuous_gradient φ.contDiff (by simp))
      continuous_const |>.1 hgrad0) x
  have hfd_zero : ∀ x, fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := fun x ↦ by
    have h := hgrad_all x
    rw [_root_.gradient, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).symm.injective] at h
    exact h
  have hconst : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 0 =
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (EuclideanSpace.single 0 (3 : ℝ)) :=
    is_const_of_fderiv_eq_zero (φ.contDiff.differentiable (by simp)) hfd_zero 0 _
  have h0_eq : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have h3_eq : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (EuclideanSpace.single 0 (3 : ℝ)) = 0 := by
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num [b]
  linarith

/-- **Negative witness**: nonzero constant functions fail `MemOrlicz` on `EuclideanSpace ℝ (Fin 3)`
for every $N$-function `Φ`. -/
theorem not_memOrlicz_one_euclidean_fin3 {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    ¬ MemOrlicz (toYoungFunction Φ) (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) volume :=
  not_memOrlicz_const_of_ne_zero (μ := volume) hΦ (by simp) one_ne_zero

end NonVacuityWitnesses

end MeasureTheory
