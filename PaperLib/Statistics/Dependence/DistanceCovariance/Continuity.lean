module

public import PaperLib.Statistics.Dependence.DistanceCovariance.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Sequences

/-!
# Sequential Continuity and $L^1$-Perturbation Stability of Distance Covariance

This module establishes Pratt's sequential dominated convergence theorem, pushforward invariance,
joint characteristic function Lipschitz continuity, measure-sequence continuity, and coupled
$L^1$-perturbation stability for population and finite-sample distance covariance on Euclidean
spaces (`p ≥ 1`, `q ≥ 1`) under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.tendsto_integral_of_dominated_convergence_seq`: Pratt's sequential dominated
  convergence theorem for Bochner integrals of real-valued functions.
- `ProbabilityTheory.distCovSq_eq_map_prod`: pushforward invariance of `distCovSq` onto the joint
  law `μ.map (fun ω ↦ (X ω, Y ω))`.
- `ProbabilityTheory.continuous_empiricalDistCovSq`: continuity of `empiricalDistCovSq` on
  finite product pseudo-metric spaces.
- `ProbabilityTheory.tendsto_distCovSq_of_charFun_of_dist`: general measure-sequence continuity
  criterion for `distCovSq`.
- `ProbabilityTheory.norm_jointCharFun_sub_le`: first-moment Lipschitz bound for `jointCharFun`.
- `ProbabilityTheory.tendsto_distCovSq_of_coupled_l1`,
  `ProbabilityTheory.tendsto_distCovSq_of_tendsto_l1`: coupled $L^1$-perturbation continuity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Pratt's Sequential Dominated Convergence Theorem -/

/-- **Pratt's Dominated Convergence Theorem** (sequential real-valued form): if measurable
functions `f n : α → ℝ` satisfy `‖f n x‖ ≤ g n x` almost everywhere for integrable `g n`, `f n → f₀`
and `g n → g₀` almost everywhere with `g₀` integrable, and `∫ g n → ∫ g₀`, then `∫ f n → ∫ f₀`. -/
theorem tendsto_integral_of_dominated_convergence_seq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) ν)
    (hg_int : ∀ n, Integrable (g n) ν)
    (hg₀_int : Integrable g₀ ν)
    (h_bound : ∀ n, ∀ᵐ x ∂ν, ‖f n x‖ ≤ g n x)
    (hf_lim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g n x ∂ν) atTop (𝓝 (∫ x, g₀ x ∂ν))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂ν) atTop (𝓝 (∫ x, f₀ x ∂ν)) := by
  have hf₀_meas : AEStronglyMeasurable f₀ ν :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hf_lim
  have h₀_bound : ∀ᵐ x ∂ν, ‖f₀ x‖ ≤ g₀ x := by
    filter_upwards [ae_all_iff.mpr h_bound, hf_lim, hg_lim] with x hx hfx hgx
    exact le_of_tendsto_of_tendsto hfx.norm hgx (Eventually.of_forall hx)
  have hf₀_int : Integrable f₀ ν := hg₀_int.mono' hf₀_meas h₀_bound
  have hf_int : ∀ n, Integrable (f n) ν := fun n ↦ (hg_int n).mono' (hf_meas n) (h_bound n)
  have hg₀_nn : ∀ᵐ x ∂ν, 0 ≤ g₀ x := by
    filter_upwards [h₀_bound] with x hx using (norm_nonneg _).trans hx
  set d : ℕ → ℝ := fun n ↦ ∫ x, ‖f n x - f₀ x‖ ∂ν
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hd_le : ∀ n, d n ≤ (∫ x, g n x ∂ν) + ∫ x, g₀ x ∂ν := fun n ↦ by
    have hpt : ∀ᵐ x ∂ν, ‖f n x - f₀ x‖ ≤ g n x + g₀ x := by
      filter_upwards [h_bound n, h₀_bound] with x h1 h2
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    exact (integral_mono_ae ((hf_int n).sub hf₀_int).norm ((hg_int n).add hg₀_int) hpt).trans_eq
      (integral_add (hg_int n) hg₀_int)
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hg_ns : Tendsto (fun k ↦ (∫ x, g (ns k) x ∂ν) + ∫ x, g₀ x ∂ν) atTop
        (𝓝 (2 * ∫ x, g₀ x ∂ν)) := by
      simpa [two_mul] using (hg_int_lim.comp hns).add tendsto_const_nhds
    have hev : ∀ᶠ k in atTop, d (ns k) ≤ 2 * (∫ x, g₀ x ∂ν) + 1 := by
      filter_upwards [hg_ns.eventually (gt_mem_nhds (lt_add_one (2 * ∫ x, g₀ x ∂ν)))] with k hk
      exact (hd_le (ns k)).trans hk.le
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    have hmem : ∀ k, d (ns (k + K)) ∈ Set.Icc 0 (2 * (∫ x, g₀ x ∂ν) + 1) :=
      fun k ↦ ⟨hd_nn _, hK (k + K) (Nat.le_add_left K k)⟩
    obtain ⟨L, hL_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    let ms : ℕ → ℕ := fun k ↦ φ k + K
    have hms_top : Tendsto ms atTop atTop :=
      (tendsto_add_atTop_nat K).comp hφ_mono.tendsto_atTop
    refine ⟨ms, ?_⟩
    suffices hL0 : L = 0 by
      rw [hL0] at hφ_lim
      exact hφ_lim
    have hL_le : L ≤ 2 * ∫ x, g₀ x ∂ν :=
      le_of_tendsto_of_tendsto hφ_lim (hg_ns.comp hms_top)
        (Eventually.of_forall fun k ↦ hd_le (ns (ms k)))
    let h : ℕ → α → ℝ := fun k x ↦ g (ns (ms k)) x + g₀ x - ‖f (ns (ms k)) x - f₀ x‖
    have hh_int : ∀ k, Integrable (h k) ν := fun k ↦
      ((hg_int _).add hg₀_int).sub ((hf_int _).sub hf₀_int).norm
    have hh_nn : ∀ k, ∀ᵐ x ∂ν, 0 ≤ h k x := fun k ↦ by
      filter_upwards [h_bound (ns (ms k)), h₀_bound] with x h1 h2
      linarith [norm_sub_le (f (ns (ms k)) x) (f₀ x)]
    have hu_meas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (h k x)) ν := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hh_int k).aestronglyMeasurable.aemeasurable
    have hfatou := lintegral_liminf_le' (u := atTop) hu_meas
    have hlhs : ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (h k x)) atTop ∂ν =
        ENNReal.ofReal (2 * ∫ x, g₀ x ∂ν) := by
      have hae_eq : ∀ᵐ x ∂ν, liminf (fun k ↦ ENNReal.ofReal (h k x)) atTop =
          ENNReal.ofReal (2 * g₀ x) := by
        filter_upwards [hf_lim, hg_lim] with x hfx hgx
        have hsub : Tendsto (fun k ↦ h k x) atTop (𝓝 (2 * g₀ x)) := by
          have hg_sub : Tendsto (fun k ↦ g (ns (ms k)) x + g₀ x) atTop (𝓝 (g₀ x + g₀ x)) :=
            (hgx.comp (hns.comp hms_top)).add (tendsto_const_nhds (x := g₀ x))
          have hf_sub : Tendsto (fun k ↦ ‖f (ns (ms k)) x - f₀ x‖) atTop (𝓝 ‖f₀ x - f₀ x‖) :=
            ((hfx.comp (hns.comp hms_top)).sub (tendsto_const_nhds (x := f₀ x))).norm
          simpa [h, two_mul] using hg_sub.sub hf_sub
        exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hsub).liminf_eq
      rw [lintegral_congr_ae hae_eq,
        ← ofReal_integral_eq_lintegral_ofReal (hg₀_int.const_mul 2), integral_const_mul]
      filter_upwards [hg₀_nn] with x hx using mul_nonneg zero_le_two hx
    have hrhs : liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (h k x) ∂ν) atTop =
        ENNReal.ofReal (2 * (∫ x, g₀ x ∂ν) - L) := by
      have hint_eq : ∀ k, ∫⁻ x, ENNReal.ofReal (h k x) ∂ν =
          ENNReal.ofReal (((∫ x, g (ns (ms k)) x ∂ν) + ∫ x, g₀ x ∂ν) - d (ns (ms k))) :=
        fun k ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hh_int k) (hh_nn k)]
          congr 1
          dsimp only [h]
          have hsub_eq : ∫ x, ((g (ns (ms k)) x + g₀ x) - ‖f (ns (ms k)) x - f₀ x‖) ∂ν =
              (∫ x, (g (ns (ms k)) x + g₀ x) ∂ν) - ∫ x, ‖f (ns (ms k)) x - f₀ x‖ ∂ν :=
            integral_sub ((hg_int _).add hg₀_int) ((hf_int _).sub hf₀_int).norm
          have hadd_eq : ∫ x, (g (ns (ms k)) x + g₀ x) ∂ν =
              (∫ x, g (ns (ms k)) x ∂ν) + ∫ x, g₀ x ∂ν :=
            integral_add (hg_int _) hg₀_int
          rw [hsub_eq, hadd_eq]
      simp_rw [hint_eq]
      exact (ENNReal.continuous_ofReal.tendsto _ |>.comp
        ((hg_ns.comp hms_top).sub hφ_lim)).liminf_eq
    rw [hlhs, hrhs] at hfatou
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
    rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (integral_nonneg_of_ae hg₀_nn)),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hL_le)] at htoReal
    linarith [hL_mem.1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hd_zero
  rw [← integral_sub (hf_int n) hf₀_int]
  exact norm_integral_le_integral_norm _

/-! ### 2. Structural Bridges and Measure-Sequence Continuity for `distCovSq` -/

/-- Squared population distance covariance of `X` and `Y` under `μ` equals that of `Prod.fst` and
`Prod.snd` under the joint law `μ.map (fun ω ↦ (X ω, Y ω))`. -/
theorem distCovSq_eq_map_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    distCovSq X Y μ = distCovSq Prod.fst Prod.snd (μ.map (fun ω ↦ (X ω, Y ω))) := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hmapX : (μ.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = μ.map X :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY
  have hmapY : (μ.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = μ.map Y :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY
  have hjoint : ∀ t s, jointCharFun Prod.fst Prod.snd (μ.map (fun ω ↦ (X ω, Y ω))) t s =
      jointCharFun X Y μ t s := fun t s ↦ by
    rw [jointCharFun_def, jointCharFun_def, integral_map hXY (by fun_prop)]
  simp only [distCovSq_def, hmapX, hmapY, hjoint]

/-- Continuity of squared sample distance covariance on finite product pseudo-metric spaces. -/
theorem continuous_empiricalDistCovSq {𝒳 𝒴 κ : Type*} [PseudoMetricSpace 𝒳]
    [PseudoMetricSpace 𝒴] [Fintype κ] :
    Continuous (fun p : (κ → 𝒳) × (κ → 𝒴) ↦ empiricalDistCovSq p.1 p.2) := by
  simp only [empiricalDistCovSq_def, doubleCenter_apply, distMatrix_apply]
  fun_prop

private lemma integrable_id_map_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {f : Ω → E} (hf_meas : AEMeasurable f μ)
    (hf_int : Integrable f μ) :
    Integrable (id : E → E) (μ.map f) :=
  (integrable_map_measure aestronglyMeasurable_id hf_meas).mpr hf_int

private lemma integrable_of_empiricalMeasureOfFintype {κ α E : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [NormedAddCommGroup E]
    (x : κ → α) (f : α → E) (hf : StronglyMeasurable f) :
    Integrable f (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac' hf (by simp)).smul_measure (by simp)

private lemma integrable_of_empiricalMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E]
    (x : ℕ → α) (n : ℕ) (f : α → E) (hf : StronglyMeasurable f) :
    Integrable f (TauCeti.Probability.empiricalMeasure x n : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac' hf (by simp)).smul_measure (by simp)

/-- **Measure-Sequence Continuity Criterion for Distance Covariance**: if probability measures
`P_seq n` on `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)` (`p ≥ 1`, `q ≥ 1`) with
integrable marginals converge pointwise in joint characteristic function to `P` (also with
integrable marginals) and their marginal pairwise expected distances converge to those of `P`,
then `distCovSq Prod.fst Prod.snd (P_seq n)` converges to `distCovSq Prod.fst Prod.snd P`. -/
theorem tendsto_distCovSq_of_charFun_of_dist {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {P_seq : ℕ → Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    {P : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    [∀ n, IsProbabilityMeasure (P_seq n)] [IsProbabilityMeasure P]
    (hX_seq : ∀ n, Integrable Prod.fst (P_seq n))
    (hY_seq : ∀ n, Integrable Prod.snd (P_seq n))
    (hX : Integrable Prod.fst P) (hY : Integrable Prod.snd P)
    (h_char : ∀ t s, Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd (P_seq n) t s)
      atTop (𝓝 (jointCharFun Prod.fst Prod.snd P t s)))
    (h_distX : Tendsto
      (fun n ↦ ∫ z, ‖z.1 - z.2‖ ∂((P_seq n).map Prod.fst).prod ((P_seq n).map Prod.fst))
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.fst).prod (P.map Prod.fst))))
    (h_distY : Tendsto
      (fun n ↦ ∫ z, ‖z.1 - z.2‖ ∂((P_seq n).map Prod.snd).prod ((P_seq n).map Prod.snd))
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.snd).prod (P.map Prod.snd)))) :
    Tendsto (fun n ↦ distCovSq Prod.fst Prod.snd (P_seq n))
      atTop (𝓝 (distCovSq Prod.fst Prod.snd P)) := by
  have h_charX : ∀ t, Tendsto (fun n ↦ charFun ((P_seq n).map Prod.fst) t)
      atTop (𝓝 (charFun (P.map Prod.fst) t)) := fun t ↦ by
    simpa only [jointCharFun_zero_right measurable_fst.aemeasurable] using h_char t 0
  have h_charY : ∀ s, Tendsto (fun n ↦ charFun ((P_seq n).map Prod.snd) s)
      atTop (𝓝 (charFun (P.map Prod.snd) s)) := fun s ↦ by
    simpa only [jointCharFun_zero_left measurable_snd.aemeasurable] using h_char 0 s
  let f : ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ := fun n z ↦
    ‖jointCharFun Prod.fst Prod.snd (P_seq n) z.1 z.2 -
      charFun ((P_seq n).map Prod.fst) z.1 * charFun ((P_seq n).map Prod.snd) z.2‖ ^ 2 *
      (distCovWeight p z.1 * distCovWeight q z.2)
  let f₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ := fun z ↦
    ‖jointCharFun Prod.fst Prod.snd P z.1 z.2 -
      charFun (P.map Prod.fst) z.1 * charFun (P.map Prod.snd) z.2‖ ^ 2 *
      (distCovWeight p z.1 * distCovWeight q z.2)
  let gX : ℕ → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun n t ↦ (1 - ‖charFun ((P_seq n).map Prod.fst) t‖ ^ 2) * distCovWeight p t
  let gY : ℕ → EuclideanSpace ℝ (Fin q) → ℝ :=
    fun n s ↦ (1 - ‖charFun ((P_seq n).map Prod.snd) s‖ ^ 2) * distCovWeight q s
  let g₀X : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun t ↦ (1 - ‖charFun (P.map Prod.fst) t‖ ^ 2) * distCovWeight p t
  let g₀Y : EuclideanSpace ℝ (Fin q) → ℝ :=
    fun s ↦ (1 - ‖charFun (P.map Prod.snd) s‖ ^ 2) * distCovWeight q s
  let g : ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ :=
    fun n z ↦ gX n z.1 * gY n z.2
  let g₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ :=
    fun z ↦ g₀X z.1 * g₀Y z.2
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) volume := fun n ↦
    (integrable_distCovSq_integrand hp hq measurable_fst measurable_snd
      (hX_seq n) (hY_seq n)).aestronglyMeasurable
  have hg_int : ∀ n, Integrable (g n) volume := fun n ↦
    (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hp measurable_fst (hX_seq n)).mul_prod
      (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hq measurable_snd (hY_seq n))
  have hg₀_int : Integrable g₀ volume :=
    (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hp measurable_fst hX).mul_prod
      (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hq measurable_snd hY)
  have h_bound : ∀ n, ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin q))), ‖f n z‖ ≤ g n z := fun n ↦ ae_of_all _ fun z ↦ by
    have hw_nn : 0 ≤ distCovWeight p z.1 * distCovWeight q z.2 :=
      mul_nonneg (distCovWeight_nonneg p z.1) (distCovWeight_nonneg q z.2)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    have hcs := norm_jointCharFun_sub_mul_sq_le (μ := P_seq n)
      measurable_fst.aemeasurable measurable_snd.aemeasurable z.1 z.2
    exact (mul_le_mul_of_nonneg_right hcs hw_nn).trans_eq (by dsimp [g, gX, gY]; ring)
  have hf_lim : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))),
      Tendsto (fun n ↦ f n z) atTop (𝓝 (f₀ z)) := ae_of_all _ fun z ↦ by
    dsimp only [f, f₀]
    exact ((((h_char z.1 z.2).sub ((h_charX z.1).mul (h_charY z.2))).norm).pow 2).mul_const _
  have hg_lim : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))),
      Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := ae_of_all _ fun z ↦ by
    dsimp only [g, g₀, gX, gY, g₀X, g₀Y]
    exact (((tendsto_const_nhds.sub (((h_charX z.1).norm).pow 2)).mul_const _)).mul
      ((tendsto_const_nhds.sub (((h_charY z.2).norm).pow 2)).mul_const _)
  have hg_int_val : ∀ (Q : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
      [IsProbabilityMeasure Q], Integrable Prod.fst Q → Integrable Prod.snd Q →
      (∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        ((1 - ‖charFun (Q.map Prod.fst) z.1‖ ^ 2) * distCovWeight p z.1) *
        ((1 - ‖charFun (Q.map Prod.snd) z.2‖ ^ 2) * distCovWeight q z.2)) =
      (∫ z, ‖z.1 - z.2‖ ∂((Q.map Prod.fst).prod (Q.map Prod.fst))) *
      (∫ z, ‖z.1 - z.2‖ ∂((Q.map Prod.snd).prod (Q.map Prod.snd))) := by
    intro Q _ hQX hQY
    have h1 := integral_one_sub_norm_sq_charFun_mul_distCovWeight (μ := Q.map Prod.fst) hp
      measurable_id (integrable_id_map_of_integrable measurable_fst.aemeasurable hQX)
    have h2 := integral_one_sub_norm_sq_charFun_mul_distCovWeight (μ := Q.map Prod.snd) hq
      measurable_id (integrable_id_map_of_integrable measurable_snd.aemeasurable hQY)
    simp only [Measure.map_id, id_eq] at h1 h2
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun t ↦ (1 - ‖charFun (Q.map Prod.fst) t‖ ^ 2) * distCovWeight p t)
        (fun s ↦ (1 - ‖charFun (Q.map Prod.snd) s‖ ^ 2) * distCovWeight q s),
      h1, h2]
  have hg_int_lim : Tendsto (fun n ↦ ∫ z, g n z) atTop (𝓝 (∫ z, g₀ z)) := by
    simp_rw [show ∀ n, ∫ z, g n z = _ from fun n ↦ hg_int_val (P_seq n) (hX_seq n) (hY_seq n),
      show ∫ z, g₀ z = _ from hg_int_val P hX hY]
    exact h_distX.mul h_distY
  simp only [distCovSq_def]
  exact tendsto_integral_of_dominated_convergence_seq hf_meas hg_int hg₀_int h_bound hf_lim hg_lim
    hg_int_lim

/-! ### 3. Coupled $L^1$-Perturbation Continuity -/

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  have hsq : ‖(Complex.cos a + Complex.sin a * Complex.I) -
      (Complex.cos b + Complex.sin b * Complex.I)‖ ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre_im : (↑(Real.cos a) + ↑(Real.sin a) * Complex.I) -
        (↑(Real.cos b) + ↑(Real.sin b) * Complex.I) =
        ↑(Real.cos a - Real.cos b) + ↑(Real.sin a - Real.sin b) * Complex.I := by
      push_cast; ring
    rw [hre_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h1 := Real.cos_sq_add_sin_sq a
    have h2 := Real.cos_sq_add_sin_sq b
    have h3 : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    have h4 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have := Real.cos_two_mul ((a - b) / 2)
      have h5 := Real.cos_sq_add_sin_sq ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at this
      linarith
    nlinarith
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hle_sq : ‖(Complex.cos a + Complex.sin a * Complex.I) -
      (Complex.cos b + Complex.sin b * Complex.I)‖ ^ 2 ≤ |a - b| ^ 2 := by
    rw [hsq]
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hsin
    nlinarith [sq_abs (Real.sin ((a - b) / 2)), abs_nonneg (Real.sin ((a - b) / 2)),
      abs_nonneg (a - b)]
  nlinarith [norm_nonneg ((Complex.cos a + Complex.sin a * Complex.I) -
    (Complex.cos b + Complex.sin b * Complex.I)), abs_nonneg (a - b), hle_sq]

private lemma integrable_exp_inner_add_mul_I {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} {Y : Ω → F}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (t : E) (s : F) :
    Integrable (fun ω ↦ Complex.exp ((⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) * Complex.I)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ by
    rw [← Complex.ofReal_add, Complex.norm_exp_ofReal_mul_I])
  exact ((Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)).add
      (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const))).mul
      continuous_const)).measurable.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable

private lemma integral_norm_sub_map_prod {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : AEMeasurable f μ) :
    ∫ z, ‖z.1 - z.2‖ ∂((μ.map f).prod (μ.map f)) =
      ∫ w : Ω × Ω, ‖f w.1 - f w.2‖ ∂(μ.prod μ) := by
  rw [Measure.map_prod_map_of_aemeasurable μ μ hf hf]
  exact integral_map (hf.prodMap hf) (Continuous.aestronglyMeasurable (by fun_prop))

/-- **Coupled Measure-Sequence $L^1$-Perturbation Continuity**: if probability measures `R_seq n`
on `E × F × F` (`p ≥ 1`, `q ≥ 1`) project on `(r.1, r.2.1)` to a sequence satisfying the joint
characteristic function and pairwise-distance convergence hypotheses toward `P`, and the $L^1$
coupling discrepancy `∫ r, ‖r.2.2 - r.2.1‖ ∂(R_seq n)` tends to `0`, then the perturbed
projections `(r.1, r.2.2)` satisfy `distCovSq Prod.fst Prod.snd (Q_seq n) → distCovSq ... P`. -/
theorem tendsto_distCovSq_of_coupled_l1 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {R_seq : ℕ →
      Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))}
    {P : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    [∀ n, IsProbabilityMeasure (R_seq n)] [IsProbabilityMeasure P]
    (hX_seq : ∀ n, Integrable (fun r ↦ r.1) (R_seq n))
    (hY1_seq : ∀ n, Integrable (fun r ↦ r.2.1) (R_seq n))
    (hY2_seq : ∀ n, Integrable (fun r ↦ r.2.2) (R_seq n))
    (hX : Integrable Prod.fst P) (hY : Integrable Prod.snd P)
    (h_char : ∀ t s, Tendsto
      (fun n ↦ jointCharFun Prod.fst Prod.snd ((R_seq n).map (fun r ↦ (r.1, r.2.1))) t s)
      atTop (𝓝 (jointCharFun Prod.fst Prod.snd P t s)))
    (h_distX : Tendsto
      (fun n ↦ ∫ z, ‖z.1 - z.2‖
        ∂(((R_seq n).map (fun r ↦ (r.1, r.2.1))).map Prod.fst).prod
          (((R_seq n).map (fun r ↦ (r.1, r.2.1))).map Prod.fst))
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.fst).prod (P.map Prod.fst))))
    (h_distY : Tendsto
      (fun n ↦ ∫ z, ‖z.1 - z.2‖
        ∂(((R_seq n).map (fun r ↦ (r.1, r.2.1))).map Prod.snd).prod
          (((R_seq n).map (fun r ↦ (r.1, r.2.1))).map Prod.snd))
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.snd).prod (P.map Prod.snd))))
    (h_l1 : Tendsto (fun n ↦ ∫ r, ‖r.2.2 - r.2.1‖ ∂(R_seq n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ distCovSq Prod.fst Prod.snd ((R_seq n).map (fun r ↦ (r.1, r.2.2))))
      atTop (𝓝 (distCovSq Prod.fst Prod.snd P)) := by
  let π₁ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) := fun r ↦ (r.1, r.2.1)
  let π₂ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) := fun r ↦ (r.1, r.2.2)
  have hπ₁ : Measurable π₁ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₂ : Measurable π₂ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hQX : ∀ n, Integrable Prod.fst ((R_seq n).map π₂) := fun n ↦
    (integrable_map_measure measurable_fst.aestronglyMeasurable hπ₂.aemeasurable).mpr (hX_seq n)
  have hQY : ∀ n, Integrable Prod.snd ((R_seq n).map π₂) := fun n ↦
    (integrable_map_measure measurable_snd.aestronglyMeasurable hπ₂.aemeasurable).mpr (hY2_seq n)
  have hQ_char : ∀ t s, Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd ((R_seq n).map π₂) t s)
      atTop (𝓝 (jointCharFun Prod.fst Prod.snd P t s)) := by
    intro t s
    have hdiff : Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd ((R_seq n).map π₂) t s -
        jointCharFun Prod.fst Prod.snd ((R_seq n).map π₁) t s) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa [mul_zero] using h_l1.const_mul ‖s‖)
      rw [jointCharFun_def, jointCharFun_def, integral_map hπ₂.aemeasurable (by fun_prop),
        integral_map hπ₁.aemeasurable (by fun_prop)]
      have he2 := integrable_exp_inner_add_mul_I (μ := R_seq n) (X := fun r ↦ r.1)
        (Y := fun r ↦ r.2.2) measurable_fst.aemeasurable
        (measurable_snd.comp measurable_snd).aemeasurable t s
      have he1 := integrable_exp_inner_add_mul_I (μ := R_seq n) (X := fun r ↦ r.1)
        (Y := fun r ↦ r.2.1) measurable_fst.aemeasurable
        (measurable_fst.comp measurable_snd).aemeasurable t s
      dsimp only [π₁, π₂]
      rw [← integral_sub he2 he1]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono (he2.sub he1).norm (((hY2_seq n).sub (hY1_seq n)).norm.const_mul ‖s‖)
        fun r ↦ ?_
      dsimp only [Pi.sub_apply]
      rw [← Complex.ofReal_add, ← Complex.ofReal_add]
      refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
      rw [show (⟪r.1, t⟫_ℝ + ⟪r.2.2, s⟫_ℝ) - (⟪r.1, t⟫_ℝ + ⟪r.2.1, s⟫_ℝ) =
        ⟪r.2.2 - r.2.1, s⟫_ℝ by rw [inner_sub_left]; ring]
      exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
    have hsum := hdiff.add (h_char t s)
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ sub_add_cancel _ _
  have hfst_eq : ∀ n, ((R_seq n).map π₂).map Prod.fst = ((R_seq n).map π₁).map Prod.fst :=
    fun n ↦ by rw [Measure.map_map measurable_fst hπ₂, Measure.map_map measurable_fst hπ₁]; rfl
  have hQ_distX : Tendsto
      (fun n ↦ ∫ z, ‖z.1 - z.2‖ ∂(((R_seq n).map π₂).map Prod.fst).prod
        (((R_seq n).map π₂).map Prod.fst))
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.fst).prod (P.map Prod.fst))) := by
    simp_rw [hfst_eq]; exact h_distX
  have hQ_distY : Tendsto
      (fun n ↦ ∫ z, ‖z.1 - z.2‖ ∂(((R_seq n).map π₂).map Prod.snd).prod
        (((R_seq n).map π₂).map Prod.snd))
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.snd).prod (P.map Prod.snd))) := by
    have hdiff : Tendsto (fun n ↦
        (∫ z, ‖z.1 - z.2‖ ∂(((R_seq n).map π₂).map Prod.snd).prod
          (((R_seq n).map π₂).map Prod.snd)) -
        (∫ z, ‖z.1 - z.2‖ ∂(((R_seq n).map π₁).map Prod.snd).prod
          (((R_seq n).map π₁).map Prod.snd))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero, Real.norm_eq_abs]
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        (by simpa [mul_zero] using h_l1.const_mul 2)
      have hsnd2 : ((R_seq n).map π₂).map Prod.snd = (R_seq n).map (fun r ↦ r.2.2) :=
        Measure.map_map measurable_snd hπ₂
      have hsnd1 : ((R_seq n).map π₁).map Prod.snd = (R_seq n).map (fun r ↦ r.2.1) :=
        Measure.map_map measurable_snd hπ₁
      have hm2 : AEMeasurable (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q) ↦ r.2.2) (R_seq n) :=
        (measurable_snd.comp measurable_snd).aemeasurable
      have hm1 : AEMeasurable (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q) ↦ r.2.1) (R_seq n) :=
        (measurable_fst.comp measurable_snd).aemeasurable
      rw [hsnd2, hsnd1, integral_norm_sub_map_prod hm2, integral_norm_sub_map_prod hm1]
      have hint2 : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2.2 - w.2.2.2‖) ((R_seq n).prod (R_seq n)) :=
        (((hY2_seq n).comp_fst (R_seq n)).sub ((hY2_seq n).comp_snd (R_seq n))).norm
      have hint1 : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2.1 - w.2.2.1‖) ((R_seq n).prod (R_seq n)) :=
        (((hY1_seq n).comp_fst (R_seq n)).sub ((hY1_seq n).comp_snd (R_seq n))).norm
      have herr1 : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2.2 - w.1.2.1‖) ((R_seq n).prod (R_seq n)) :=
        (((hY2_seq n).sub (hY1_seq n)).norm).comp_fst (R_seq n)
      have herr2 : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin q)) ↦ ‖w.2.2.2 - w.2.2.1‖) ((R_seq n).prod (R_seq n)) :=
        (((hY2_seq n).sub (hY1_seq n)).norm).comp_snd (R_seq n)
      rw [← integral_sub hint2 hint1]
      refine abs_integral_le_integral_abs.trans
        ((integral_mono (hint2.sub hint1).abs (herr1.add herr2) fun w ↦ ?_).trans ?_)
      · dsimp only [Pi.sub_apply]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [show (w.1.2.2 - w.2.2.2) - (w.1.2.1 - w.2.2.1) =
          (w.1.2.2 - w.1.2.1) - (w.2.2.2 - w.2.2.1) by abel]
        exact norm_sub_le _ _
      · have hadd_err : ∫ w, (‖w.1.2.2 - w.1.2.1‖ + ‖w.2.2.2 - w.2.2.1‖) ∂((R_seq n).prod (R_seq n))
            = (∫ w, ‖w.1.2.2 - w.1.2.1‖ ∂((R_seq n).prod (R_seq n))) +
              ∫ w, ‖w.2.2.2 - w.2.2.1‖ ∂((R_seq n).prod (R_seq n)) :=
          integral_add herr1 herr2
        change ∫ w, (‖w.1.2.2 - w.1.2.1‖ + ‖w.2.2.2 - w.2.2.1‖) ∂((R_seq n).prod (R_seq n)) ≤ _
        rw [hadd_err,
          integral_fun_fst (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
            EuclideanSpace ℝ (Fin q) ↦ ‖r.2.2 - r.2.1‖),
          integral_fun_snd (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
            EuclideanSpace ℝ (Fin q) ↦ ‖r.2.2 - r.2.1‖),
          probReal_univ, one_smul]
        linarith
    have hsum := hdiff.add h_distY
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ sub_add_cancel _ _
  exact tendsto_distCovSq_of_charFun_of_dist hp hq hQX hQY hX hY hQ_char hQ_distX hQ_distY

/-- **Coupled $L^1$-Perturbation Continuity of Population Distance Covariance**: on a probability
space `(Ω, μ)`, if `X : Ω → EuclideanSpace ℝ (Fin p)` and `Y : Ω → EuclideanSpace ℝ (Fin q)`
(`p ≥ 1`, `q ≥ 1`) are integrable, and integrable random vectors `Y_seq n` satisfy
`∫ ω, ‖Y_seq n ω - Y ω‖ ∂μ → 0`, then `distCovSq X (Y_seq n) μ → distCovSq X Y μ`. -/
theorem tendsto_distCovSq_of_tendsto_l1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    {Y_seq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ)
    (hY_seq_int : ∀ n, Integrable (Y_seq n) μ)
    (h_l1 : Tendsto (fun n ↦ ∫ ω, ‖Y_seq n ω - Y ω‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ distCovSq X (Y_seq n) μ) atTop (𝓝 (distCovSq X Y μ)) := by
  have hX_meas : AEMeasurable X μ := hX_int.aestronglyMeasurable.aemeasurable
  have hY_meas : AEMeasurable Y μ := hY_int.aestronglyMeasurable.aemeasurable
  have hYn_meas : ∀ n, AEMeasurable (Y_seq n) μ :=
    fun n ↦ (hY_seq_int n).aestronglyMeasurable.aemeasurable
  let R_seq : ℕ → Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
      EuclideanSpace ℝ (Fin q)) := fun n ↦ μ.map (fun ω ↦ (X ω, Y ω, Y_seq n ω))
  let P : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    μ.map (fun ω ↦ (X ω, Y ω))
  have hR_meas : ∀ n, AEMeasurable (fun ω ↦ (X ω, Y ω, Y_seq n ω)) μ :=
    fun n ↦ hX_meas.prodMk (hY_meas.prodMk (hYn_meas n))
  have hproj1 : ∀ n, (R_seq n).map (fun r ↦ (r.1, r.2.1)) = P := fun n ↦
    AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable (hR_meas n)
  have hproj2 : ∀ n, (R_seq n).map (fun r ↦ (r.1, r.2.2)) =
      μ.map (fun ω ↦ (X ω, Y_seq n ω)) := fun n ↦
    AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable (hR_meas n)
  have hRX : ∀ n, Integrable (fun r ↦ r.1) (R_seq n) := fun n ↦
    (integrable_map_measure measurable_fst.aestronglyMeasurable (hR_meas n)).mpr hX_int
  have hRY1 : ∀ n, Integrable (fun r ↦ r.2.1) (R_seq n) := fun n ↦
    (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      (hR_meas n)).mpr hY_int
  have hRY2 : ∀ n, Integrable (fun r ↦ r.2.2) (R_seq n) := fun n ↦
    (integrable_map_measure (measurable_snd.comp measurable_snd).aestronglyMeasurable
      (hR_meas n)).mpr (hY_seq_int n)
  have hPX : Integrable Prod.fst P :=
    (integrable_map_measure measurable_fst.aestronglyMeasurable
      (hX_meas.prodMk hY_meas)).mpr hX_int
  have hPY : Integrable Prod.snd P :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hX_meas.prodMk hY_meas)).mpr hY_int
  have hR_l1 : Tendsto (fun n ↦ ∫ r, ‖r.2.2 - r.2.1‖ ∂(R_seq n)) atTop (𝓝 0) := by
    refine h_l1.congr fun n ↦ ?_
    dsimp only [R_seq]
    symm
    exact integral_map (hR_meas n) (Continuous.aestronglyMeasurable (by fun_prop))
  have hmain := tendsto_distCovSq_of_coupled_l1 hp hq hRX hRY1 hRY2 hPX hPY
    (fun t s ↦ by simp_rw [hproj1]; exact tendsto_const_nhds)
    (by simp_rw [hproj1]; exact tendsto_const_nhds)
    (by simp_rw [hproj1]; exact tendsto_const_nhds) hR_l1
  rw [distCovSq_eq_map_prod (X := X) (Y := Y) hX_meas hY_meas]
  refine hmain.congr fun n ↦ ?_
  rw [hproj2 n, ← distCovSq_eq_map_prod (X := X) (Y := Y_seq n) hX_meas (hYn_meas n)]


/-- First-moment Lipschitz bound for `jointCharFun` in the frequency arguments `(t, s)`. -/
theorem norm_jointCharFun_sub_le {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) (t t' : E) (s s' : F) :
    ‖jointCharFun X Y μ t s - jointCharFun X Y μ t' s'‖ ≤
      ‖t - t'‖ * (∫ ω, ‖X ω‖ ∂μ) + ‖s - s'‖ * (∫ ω, ‖Y ω‖ ∂μ) := by
  have he1 := integrable_exp_inner_add_mul_I
    hX_int.aestronglyMeasurable.aemeasurable hY_int.aestronglyMeasurable.aemeasurable t s
  have he2 := integrable_exp_inner_add_mul_I
    hX_int.aestronglyMeasurable.aemeasurable hY_int.aestronglyMeasurable.aemeasurable t' s'
  rw [jointCharFun_def, jointCharFun_def, ← integral_sub he1 he2]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : Integrable (fun ω ↦ ‖t - t'‖ * ‖X ω‖ + ‖s - s'‖ * ‖Y ω‖) μ :=
    (hX_int.norm.const_mul _).add (hY_int.norm.const_mul _)
  refine (integral_mono (he1.sub he2).norm hdom fun ω ↦ ?_).trans_eq ?_
  · dsimp only [Pi.sub_apply]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add]
    refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
    rw [show (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) - (⟪X ω, t'⟫_ℝ + ⟪Y ω, s'⟫_ℝ) =
      ⟪X ω, t - t'⟫_ℝ + ⟪Y ω, s - s'⟫_ℝ by rw [inner_sub_right, inner_sub_right]; ring]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))
      ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)))
  · rw [integral_add (hX_int.norm.const_mul _) (hY_int.norm.const_mul _),
      integral_const_mul, integral_const_mul]


end ProbabilityTheory
