module

public import PaperLib.Statistics.Asymptotic.PitmanEfficiency
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# One-Sided Linear-Density LAN Without Upper Boundedness

Local asymptotic normality, mutual contiguity, Le Cam's third-lemma Gaussian mean shift, and the
asymptotic Neyman–Pearson power envelope for one-sided (`h ≥ 0`) linear-density perturbations
`linearPerturbPi μ ω n (toLp 2 ![h / √n])` assuming only `MemLp ω 2 μ`, `∫ ω ∂μ = 0`, and
essential lower boundedness `∃ c, ∀ᵐ x ∂μ, -c ≤ ω x` — with no upper bound on `ω`.

## Main declarations

* `ProbabilityTheory.eventually_linearPerturbPi_eq_withDensity_of_bddBelow`,
  `ProbabilityTheory.eventually_ac_linearPerturbPi_of_bddBelow`,
  `ProbabilityTheory.eventually_rnDeriv_linearPerturbPi_of_bddBelow`: eventual exact product
  density, absolute continuity, and log-likelihood Radon–Nikodym representation for `h ≥ 0`.
* `ProbabilityTheory.tendsto_measureReal_llr_sub_quadratic_of_bddBelow`: quadratic expansion of
  the log-likelihood ratio in `Measure.pi`-probability via a uniform one-sided `log (1 + u)` tail
  bound, dominated convergence, and the strong law of large numbers for `ω ^ 2`.
* `ProbabilityTheory.tendstoInDistribution_llr_linearPerturbPi_of_bddBelow`,
  `ProbabilityTheory.isMutuallyContiguous_linearPerturbPi_of_bddBelow`: Gaussian log-likelihood
  limit and mutual contiguity via Le Cam's first lemma.
* `ProbabilityTheory.tendstoInDistribution_scalar_shift_of_bddBelow`,
  `ProbabilityTheory.tendstoInDistribution_llr_shift_linearPerturbPi_of_bddBelow`: one-sided
  scalar Le Cam third-lemma shift and shifted log-likelihood distribution under local alternatives.
* `ProbabilityTheory.limsup_integral_le_power_bound_of_bddBelow`: asymptotic LAN power upper
  bound `1 - Φ(z_α - h * √I₀)` for all `[0, 1]`-valued tests of asymptotic size `≤ α`.
* `ProbabilityTheory.exists_oneSidedLAN_unbounded_above_unitUniform_witness`: concrete
  `[Nontrivial]` unbounded-above `L²` score `ω(x) = x ^ (-(1 / 4 : ℝ)) - 4 / 3` on
  `unitUniformMeasure` demonstrating applicability strictly beyond essentially bounded scores.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Log-Taylor Bound and Product-Measure Helpers -/

section Helpers

private lemma tendsto_sqrt_natCast : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma posSemidef_matrix_one {c : ℝ} (hc : 0 ≤ c) : (Matrix.of ![![c]]).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i; fin_cases j; simp,
    fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, star_trivial]; nlinarith [sq_nonneg (x 0)]

private lemma continuous_toLp_one :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i; exact continuous_id

private lemma hasLaw_eval_zero_multivariateGaussian_one (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (gaussianReal m (NNReal.mk v hv))
      (multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![v]])) := by
  refine ⟨(PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aemeasurable, ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (WithLp.toLp 2 ![m]) e
    (posSemidef_matrix_one hv)
  have hqe : ⟪e, (Matrix.of ![![v]]).toEuclideanLin e⟫ = v := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    simp [e, dotProduct, Matrix.mulVec]
  rwa [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪e, z⟫) = fun z ↦ z 0 by
        ext z; simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct],
      show ⟪e, WithLp.toLp 2 ![m]⟫ = m by
        simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct],
      show ⟪e, (Matrix.of ![![v]]).toEuclideanLin e⟫.toNNReal = NNReal.mk v hv by
        rw [hqe]; ext; exact Real.coe_toNNReal v hv] at hmap

private lemma tendstoInDistribution_of_hasLaw {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    [MeasurableSpace F] [TopologicalSpace F] [BorelSpace F]
    {ν : Measure E} [IsProbabilityMeasure ν] {μ : Measure F} [IsProbabilityMeasure μ]
    {X : (i : ι) → Ω i → E} {g : E → F}
    (hX : TendstoInDistribution X l id P ν) (hg : Continuous g) (hlaw : HasLaw g μ ν) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l id P μ := by
  have hcomp := hX.continuous_comp hg
  have _ : IsProbabilityMeasure (ν.map (g ∘ id)) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  have hpm : (⟨ν.map (g ∘ id), inferInstance⟩ : ProbabilityMeasure F) =
      ⟨μ.map id, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective <| by
    simpa only [ProbabilityMeasure.coe_mk, Function.comp_id, Measure.map_id] using hlaw.map_eq
  exact ⟨hcomp.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp.tendsto⟩

private lemma hasDerivAt_log_quad_rem {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2 / 2)) (t ^ 2 / (1 + t)) t := by
  have hpos : 0 < 1 + t := by linarith
  exact (((by simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne' :
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t).sub
    ((hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)))).congr_deriv
    (by field_simp [hpos.ne']; ring)

private lemma abs_log_one_add_sub_quad_le_one_sided {δ u : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ δ * u ^ 2 + if δ < |u| then u ^ 2 else 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hcube_bnd {v : ℝ} (hv : |v| ≤ 1 / 2) : |g v| ≤ |v| * v ^ 2 := by
    have hsign (σ s : ℝ) (hσ : |σ| = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) : |g (σ * s)| ≤ s ^ 3 := by
      have hmem : ∀ t ∈ Set.Icc (0 : ℝ) s, -1 / 2 ≤ σ * t := fun t ht ↦ by
        have habs : |σ * t| ≤ 1 / 2 := by
          rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]; linarith [ht.2]
        linarith [(abs_le.mp habs).1]
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ ↦ g (σ * x)) (((σ * t) ^ 2 / (1 + σ * t)) * σ) t := fun t ht ↦ by
        have hm : -1 < σ * t := by linarith [hmem t ht]
        simpa [Function.comp_def] using
          (hasDerivAt_log_quad_rem hm).comp t ((hasDerivAt_id t).const_mul σ)
      have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun x ↦ g (σ * x)) (f' := fun t ↦ ((σ * t) ^ 2 / (1 + σ * t)) * σ)
        (B := fun x : ℝ ↦ 2 / 3 * x ^ 3) (B' := fun t : ℝ ↦ 2 * t ^ 2)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [g])
        (fun t ↦ by convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1; ring)
        (fun t ht ↦ by
          have hmt := hmem t ⟨ht.1, ht.2.le⟩; have hpos : 0 < 1 + σ * t := by linarith
          rw [Real.norm_eq_abs, abs_mul, hσ, mul_one, abs_div, abs_of_nonneg (sq_nonneg _),
            abs_of_pos hpos, div_le_iff₀ hpos, mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
          nlinarith [sq_nonneg t]) ⟨hs0, le_rfl⟩
      rw [Real.norm_eq_abs] at hle; nlinarith [pow_nonneg hs0 3]
    have hpow : |v| ^ 3 = |v| * v ^ 2 := by rw [pow_succ', sq_abs]
    rw [← hpow]; rcases le_or_gt 0 v with hv0 | hv0
    · simpa [abs_of_nonneg hv0] using
        hsign 1 v (by norm_num) hv0 (by rwa [abs_of_nonneg hv0] at hv)
    · simpa [abs_of_neg hv0] using
        hsign (-1) (-v) (by norm_num) (by linarith) (by linarith [(abs_le.mp hv).1])
  by_cases hlt : δ < |u|
  · rw [ite_eq_left hlt]
    have hsq : |g u| ≤ u ^ 2 := by
      rcases le_or_gt 0 u with hu0 | hu0
      · have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht ↦
            (hasDerivAt_log_quad_rem (by linarith [ht.out])).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hasDerivAt_log_quad_rem (by
            linarith [(interior_subset ht).out])).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            have ht0 : 0 ≤ t := (interior_subset ht).out
            rw [(hasDerivAt_log_quad_rem (by linarith)).deriv]; positivity
        have h0 : 0 ≤ g u := by simpa [g] using hmono (Set.mem_Ici.mpr le_rfl) hu0 hu0
        have hlog : Real.log (1 + u) ≤ u := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
        rw [abs_of_nonneg h0]; dsimp only [g]; nlinarith [sq_nonneg u]
      · have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [hcube_bnd habs, sq_nonneg u]
    nlinarith [sq_nonneg u]
  · rw [ite_eq_right hlt, add_zero]
    have habs : |u| ≤ δ := not_lt.mp hlt
    exact (hcube_bnd (habs.trans hδ1)).trans (mul_le_mul_of_nonneg_right habs (sq_nonneg u))

private lemma measurePreserving_prefix_infinitePi {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (y : ℕ → Ω) (i : Fin n) ↦ y i.val)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.pi (fun _ : Fin n ↦ μ)) :=
  ⟨by fun_prop, (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
    (Measure.infinitePi_eq_pi (fun _ : Fin n ↦ μ))⟩

private lemma identDistrib_eval_infinitePi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (i : ℕ) :
    IdentDistrib (fun y : ℕ → Ω ↦ f (y i)) (fun y : ℕ → Ω ↦ f (y 0))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, (hf.comp (measurable_pi_apply 0)).aemeasurable,
    by
      change (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (f ∘ Function.eval i) =
        (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (f ∘ Function.eval 0)
      rw [← Measure.map_map hf (measurable_pi_apply i),
        ← Measure.map_map hf (measurable_pi_apply 0),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).map_eq]⟩

private lemma integral_eval_infinitePi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (i : ℕ) {f : Ω → ℝ} (hf : AEMeasurable f μ) :
    ∫ y : ℕ → Ω, f (y i) ∂Measure.infinitePi (fun _ : ℕ ↦ μ) = ∫ a, f a ∂μ := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private lemma integral_eval_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) {f : Ω → ℝ} (hf : AEMeasurable f μ) :
    ∫ x : Fin n → Ω, f (x i) ∂Measure.pi (fun _ : Fin n ↦ μ) = ∫ a, f a ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private lemma integral_eq_integral_mul_of_ac_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g L : Ω → ℝ}
    (hL_nn : ∀ ω, 0 ≤ L ω) (hac : Q ≪ P)
    (hrn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] L) : ∫ ω, g ω ∂Q = ∫ ω, g ω * L ω ∂P := by
  have hdens_ae : Q.rnDeriv P =ᵐ[P] fun ω ↦ ((L ω).toNNReal : ℝ≥0∞) := by
    filter_upwards [hrn, Q.rnDeriv_lt_top P] with ω hω hlt
    rw [← hω]; exact (ENNReal.ofReal_toReal hlt.ne).symm
  rw [(Measure.withDensity_rnDeriv_eq Q P hac).symm.trans (withDensity_congr_ae hdens_ae),
    integral_withDensity_eq_integral_smul₀
      ((Measure.measurable_rnDeriv Q P).ennreal_toReal.aemeasurable.congr hrn).real_toNNReal]
  exact integral_congr_ae (ae_of_all P fun ω ↦ by
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hL_nn ω), smul_eq_mul, mul_comm])

private lemma neyman_pearson_integral_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ Λ : Ω → ℝ} {c : ℝ}
    (hφ_meas : Measurable φ) (hφ_Icc : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1)
    (hΛ_aem : AEMeasurable Λ P) (hac : Q ≪ P)
    (hrn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] fun ω ↦ Real.exp (Λ ω)) :
    ∫ ω, φ ω ∂Q ≤
      Q.real {ω | c < Λ ω} + Real.exp c * (∫ ω, φ ω ∂P - P.real {ω | c < Λ ω}) := by
  let L : Ω → ℝ := fun ω ↦ Real.exp (Λ ω)
  let A : Set Ω := {ω | c < Λ ω}; let ψ : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hA : NullMeasurableSet A P := nullMeasurableSet_lt aemeasurable_const hΛ_aem
  have hL : Integrable L P := (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := P)).congr hrn
  have hφ_bdd : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hφ_Icc ω).1]; exact (hφ_Icc ω).2
  have hφ : Integrable φ P := Integrable.of_bound hφ_meas.aestronglyMeasurable 1 hφ_bdd
  have hψ : Integrable ψ P :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator₀ hA
  have hψL : Integrable (fun ω ↦ ψ ω * L ω) P :=
    hL.bdd_mul (c := 1) (aemeasurable_const.indicator₀ hA).aestronglyMeasurable <|
      ae_of_all _ fun ω ↦ by dsimp only [ψ]; by_cases hω : ω ∈ A <;> simp [hω]
  have hk_diff : Integrable (fun ω ↦ Real.exp c * (φ ω - ψ ω)) P := (hφ.sub hψ).const_mul _
  have hpt (ω : Ω) : φ ω * L ω ≤ ψ ω * L ω + Real.exp c * (φ ω - ψ ω) := by
    have : (φ ω - ψ ω) * (L ω - Real.exp c) ≤ 0 := by
      dsimp only [ψ, L]; by_cases hω : c < Λ ω
      · rw [Set.indicator_of_mem hω]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hφ_Icc ω).2])
          (by linarith [Real.exp_lt_exp.mpr hω])
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hφ_Icc ω).1])
          (by linarith [Real.exp_le_exp.mpr (not_lt.mp hω)])
    linarith
  rw [integral_eq_integral_mul_of_ac_rnDeriv (fun _ ↦ Real.exp_nonneg _) hac hrn,
    ← (by rw [integral_indicator₀ (hA.mono_ac hac), setIntegral_const, smul_eq_mul, mul_one] :
      ∫ ω, ψ ω ∂Q = Q.real A),
    ← (by rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one] :
      ∫ ω, ψ ω ∂P = P.real A),
    integral_eq_integral_mul_of_ac_rnDeriv (fun _ ↦ Real.exp_nonneg _) hac hrn]
  exact (integral_mono (hL.bdd_mul hφ_meas.aestronglyMeasurable hφ_bdd) (hψL.add hk_diff)
    hpt).trans_eq <| by
    simp only [Pi.add_apply]; rw [integral_add hψL hk_diff, integral_const_mul, integral_sub hφ hψ]

end Helpers

/-! ### 2. Eventual Exact Product Density and Radon–Nikodym Derivative (`h ≥ 0`) -/

section EventualDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ω : Ω → ℝ}

/-- For any `h ≥ 0` and centered, integrable, a.e.-lower-bounded score `ω`, the local perturbation
`linearPerturbPi μ ω n (toLp 2 ![h / √n])` eventually equals the product density
`(Measure.pi (fun _ ↦ μ)).withDensity (fun x ↦ ∏ i, ENNReal.ofReal (1 + (h / √n) * ω (x i)))`. -/
theorem eventually_linearPerturbPi_eq_withDensity_of_bddBelow (hω_int : Integrable ω μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᶠ n : ℕ in atTop,
      linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]) =
        (Measure.pi (fun _ : Fin n ↦ μ)).withDensity
          (fun x ↦ ∏ i : Fin n, ENNReal.ofReal (1 + (h / √(n : ℝ)) * ω (x i))) := by
  obtain ⟨c, hω_c⟩ := hω_bddBelow; let c' : ℝ := max c 0
  filter_upwards [tendsto_sqrt_natCast.eventually_ge_atTop (2 * h * c' + 1),
    eventually_ge_atTop 1] with n hn_ge hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  let θ : ℝ := h / √(n : ℝ)
  have hθc : θ * c' ≤ 1 / 2 := by
    dsimp only [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith
  have hnn : ∀ᵐ a ∂μ, 0 ≤ 1 + θ * ω a := hω_c.mono fun a ha ↦ by
    have := mul_le_mul_of_nonneg_left (show -c' ≤ ω a by linarith [le_max_left c 0])
      (div_nonneg hh hsqrt_pos.le); linarith
  have hint : Integrable (fun a ↦ 1 + θ * ω a) μ :=
    (integrable_const (1 : ℝ)).add (hω_int.const_mul θ)
  have h1 : ∫ a, (1 + θ * ω a) ∂μ = 1 := by
    rw [integral_add (integrable_const (1 : ℝ)) (hω_int.const_mul θ), integral_const,
      probReal_univ, one_smul, integral_const_mul, hω_mean, mul_zero, add_zero]
  have _ : IsProbabilityMeasure (μ.withDensity (fun a ↦ ENNReal.ofReal (1 + θ * ω a))) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hnn hint h1
  rw [linearPerturbPi_def,
    show (WithLp.toLp 2 ![h / √(n : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = θ from rfl,
    linearPerturbMeasure_eq_withDensity hnn hint h1]
  exact TauCeti.pi_withDensity₀ (fun _ : Fin n ↦ μ) fun _ ↦
    ENNReal.measurable_ofReal.comp_aemeasurable ((hω_int.aemeasurable.const_mul θ).const_add 1)

/-- Eventual absolute continuity of one-sided (`h ≥ 0`) linear-density perturbations for any
centered, integrable, a.e.-lower-bounded score `ω`. -/
theorem eventually_ac_linearPerturbPi_of_bddBelow (hω_int : Integrable ω μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᶠ n : ℕ in atTop,
      linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]) ≪ Measure.pi (fun _ : Fin n ↦ μ) :=
  (eventually_linearPerturbPi_eq_withDensity_of_bddBelow hω_int hω_mean hω_bddBelow hh).mono
    fun _ hn ↦ hn ▸ withDensity_absolutelyContinuous _ _

/-- Eventual exponential log-likelihood Radon–Nikodym derivative of one-sided (`h ≥ 0`)
linear-density perturbations for any centered, integrable, a.e.-lower-bounded score `ω`. -/
theorem eventually_rnDeriv_linearPerturbPi_of_bddBelow (hω_int : Integrable ω μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᶠ n : ℕ in atTop,
      (fun x : Fin n → Ω ↦
        ((linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)])).rnDeriv
          (Measure.pi (fun _ : Fin n ↦ μ)) x).toReal) =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)]
      fun x ↦ Real.exp (∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i))) := by
  obtain ⟨c, hω_c⟩ := hω_bddBelow; let c' : ℝ := max c 0
  filter_upwards [eventually_linearPerturbPi_eq_withDensity_of_bddBelow hω_int hω_mean ⟨c, hω_c⟩ hh,
    tendsto_sqrt_natCast.eventually_ge_atTop (2 * h * c' + 1), eventually_ge_atTop 1] with
    n hn_dens hn_ge hn1
  let P₀ : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n ↦ μ); let θ : ℝ := h / √(n : ℝ)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hpos_ae : ∀ᵐ a ∂μ, 1 / 2 ≤ 1 + θ * ω a := hω_c.mono fun a ha ↦ by
    have hθc : θ * c' ≤ 1 / 2 := by
      dsimp only [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith
    have := mul_le_mul_of_nonneg_left (show -c' ≤ ω a by linarith [le_max_left c 0])
      (div_nonneg hh hsqrt_pos.le); linarith
  have hf_aem : AEMeasurable
      (fun x : Fin n → Ω ↦ ∏ i : Fin n, ENNReal.ofReal (1 + θ * ω (x i))) P₀ :=
    Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (((hω_int.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving).const_mul
        θ).const_add 1)
  rw [hn_dens, withDensity_congr_ae hf_aem.ae_eq_mk]
  filter_upwards [P₀.rnDeriv_withDensity hf_aem.measurable_mk, hf_aem.ae_eq_mk, ae_all_iff.mpr
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hpos_ae]
    with x hx_rn hx_mk hx_pos
  rw [hx_rn, ← hx_mk, ENNReal.toReal_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi_pos : 0 < 1 + θ * ω (x i) := by linarith [hx_pos i]
  rw [ENNReal.toReal_ofReal hi_pos.le, Real.exp_log hi_pos]

end EventualDensity

/-! ### 3. One-Sided Quadratic LLR Expansion, CLT, and Mutual Contiguity -/

section OneSidedLANMain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ω : Ω → ℝ}

private lemma tendsto_measureReal_avg_sq_of_memLp (hω_mem : MemLp ω 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi (fun _ : Fin n ↦ μ)).real
      {x : Fin n → Ω | δ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - ∫ a, ω a ^ 2 ∂μ|})
      atTop (𝓝 0) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  let ω' : Ω → ℝ := hω_mem.aestronglyMeasurable.aemeasurable.mk ω
  have hω'_meas : Measurable ω' := hω_mem.aestronglyMeasurable.aemeasurable.measurable_mk
  have hω_ae : ω =ᵐ[μ] ω' := hω_mem.aestronglyMeasurable.aemeasurable.ae_eq_mk
  let Pinf : Measure (ℕ → Ω) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Y : ℕ → (ℕ → Ω) → ℝ := fun i y ↦ ω' (y i) ^ 2
  have hY0_int : Integrable (Y 0) Pinf := by
    change Integrable ((fun a ↦ ω' a ^ 2) ∘ Function.eval 0) Pinf
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).integrable_comp_of_integrable
      (hω_mem.integrable_sq.congr (hω_ae.mono fun _ ha ↦ by simp [ha]))
  have hY0_mean : Pinf[Y 0] = I₀ :=
    (integral_eval_infinitePi 0 (hω'_meas.pow_const 2).aemeasurable).trans <|
      integral_congr_ae (hω_ae.mono fun _ ha ↦ by simp [ha])
  have hae := strong_law_ae_real Y hY0_int
    (fun _ _ hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun (_ : ℕ) a ↦ ω' a ^ 2)
      (fun _ ↦ hω'_meas.pow_const 2)).indepFun hij)
    (fun i ↦ identDistrib_eval_infinitePi (hω'_meas.pow_const 2) i)
  rw [hY0_mean] at hae
  have hmeas := tendstoInMeasure_of_tendsto_ae (fun n ↦
    ((Finset.measurable_sum (Finset.range n) fun i _ ↦
      (hω'_meas.pow_const 2).comp (measurable_pi_apply i)).div_const (n : ℝ)).aestronglyMeasurable)
    hae
  have hreal0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendstoInMeasure_iff_dist.mp hmeas δ hδ)
  have hreal : Tendsto (fun n : ℕ ↦ Pinf.real
      {y : ℕ → Ω | δ ≤ |(∑ i ∈ Finset.range n, Y i y) / (n : ℝ) - I₀|}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← measureReal_def, Real.dist_eq, Y] using
      hreal0
  refine hreal.congr fun n ↦ ?_
  let S' : Set (Fin n → Ω) :=
    {x : Fin n → Ω | δ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ω' (x i) ^ 2) - I₀|}
  have hS'_meas : MeasurableSet S' := measurableSet_le measurable_const <|
    continuous_abs.measurable.comp <| (((Finset.measurable_sum Finset.univ fun i _ ↦
      (hω'_meas.pow_const 2).comp (measurable_pi_apply i)).const_mul _).sub_const I₀)
  have hpre : (fun (y : ℕ → Ω) (i : Fin n) ↦ y i.val) ⁻¹' S' =
      {y : ℕ → Ω | δ ≤ |(∑ i ∈ Finset.range n, Y i y) / (n : ℝ) - I₀|} := by
    ext y
    simp only [Set.mem_preimage, S', Set.mem_ofPred_eq, Y, div_eq_inv_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω' (y k) ^ 2)]
  rw [← hpre, measureReal_def,
    (measurePreserving_prefix_infinitePi μ n).measure_preimage hS'_meas.nullMeasurableSet,
    ← measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_all_iff.mpr fun i : Fin n ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hω_ae] with x hx
  simp only [S', Set.mem_ofPred_eq]
  rw [Finset.sum_congr rfl fun i _ ↦ show ω' (x i) ^ 2 = ω (x i) ^ 2 by rw [← hx i]]

private lemma tendsto_measureReal_sum_log_rem_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi (fun _ : Fin n ↦ μ)).real
      {x : Fin n → Ω | ε ≤ |∑ i : Fin n, (Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
        ((h / √(n : ℝ)) * ω (x i) - ((h / √(n : ℝ)) * ω (x i)) ^ 2 / 2))|}) atTop (𝓝 0) := by
  obtain ⟨c, hω_c⟩ := hω_bddBelow; let c' : ℝ := max c 0; let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hg_meas : Measurable g := (Real.measurable_log.comp (measurable_const.add measurable_id)).sub
    (measurable_id.sub ((measurable_id.pow_const 2).div_const 2))
  let ω' : Ω → ℝ := hω_mem.aestronglyMeasurable.aemeasurable.mk ω
  have hω'_meas : Measurable ω' := hω_mem.aestronglyMeasurable.aemeasurable.measurable_mk
  have hω_ae : ω =ᵐ[μ] ω' := hω_mem.aestronglyMeasurable.aemeasurable.ae_eq_mk
  rw [Metric.tendsto_atTop]; intro η hη
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := min (1 / 2) (ε * η / (2 * h ^ 2 * (I₀ + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hε hη) (by positivity))
  have hδ_bound : δ * h ^ 2 * I₀ < ε * η / 2 := calc
    δ * h ^ 2 * I₀ ≤ (ε * η / (2 * h ^ 2 * (I₀ + 1))) * h ^ 2 * I₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg h))
        hI₀_nn
    _ < (ε * η / (2 * h ^ 2 * (I₀ + 1))) * h ^ 2 * (I₀ + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε * η / 2 := by field_simp [hh.ne', (show (0 : ℝ) < I₀ + 1 by linarith).ne']
  let F : ℕ → Ω → ℝ := fun n a ↦ {b | δ * √(n : ℝ) < h * |ω' b|}.indicator (fun b ↦ ω' b ^ 2) a
  have hF_meas (n : ℕ) : MeasurableSet {b : Ω | δ * √(n : ℝ) < h * |ω' b|} :=
    measurableSet_lt measurable_const ((continuous_abs.measurable.comp hω'_meas).const_mul h)
  have hF_lim : Tendsto (fun n : ℕ ↦ ∫ a, F n a ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun a ↦ ω' a ^ 2)
      (fun n ↦ ((hω'_meas.pow_const 2).indicator (hF_meas n)).aestronglyMeasurable)
      (hω_mem.integrable_sq.congr (hω_ae.mono fun _ ha ↦ by simp [ha]))
      (fun n ↦ ae_of_all _ fun a ↦ by
        by_cases ha : a ∈ {b : Ω | δ * √(n : ℝ) < h * |ω' b|}
        · rw [Set.indicator_of_mem ha, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem ha, norm_zero]; exact sq_nonneg _)
      (ae_of_all _ fun a ↦ tendsto_atTop_of_eventually_const
        (i₀ := Nat.ceil ((h * |ω' a| / δ) ^ 2)) fun n hn ↦ Set.indicator_of_notMem (not_lt.mpr <| by
          have h1 : h * |ω' a| / δ ≤ √(n : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ h * |ω' a| / δ)]
            exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
          exact (div_le_iff₀ hδ0).mp h1 |>.trans_eq (mul_comm _ _)) _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (tendsto_sqrt_natCast.eventually_ge_atTop (2 * h * c' + 1)).and ((eventually_ge_atTop 1).and <|
      (by simpa using hF_lim.const_mul (h ^ 2) :
        Tendsto (fun n ↦ h ^ 2 * ∫ a, F n a ∂μ) atTop (𝓝 0)).eventually
        (gt_mem_nhds (half_pos (mul_pos hε hη))))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hn_ge, hn1, hn_tail⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let θ : ℝ := h / √(n : ℝ); have hθ_pos : 0 < θ := div_pos hh hsqrt_pos
  have hpoint : ∀ᵐ a ∂μ, |g (θ * ω a)| ≤ δ * θ ^ 2 * ω a ^ 2 + θ ^ 2 * F n a := by
    filter_upwards [hω_c, hω_ae] with a ha hwa
    have hθc : θ * c' ≤ 1 / 2 := by
      dsimp only [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith
    have hu : -(1 / 2 : ℝ) ≤ θ * ω a := by
      have := mul_le_mul_of_nonneg_left (show -c' ≤ ω a by linarith [le_max_left c 0]) hθ_pos.le
      linarith
    have h1 := abs_log_one_add_sub_quad_le_one_sided hδ0 (min_le_left _ _) hu
    have hiff : δ < |θ * ω a| ↔ δ * √(n : ℝ) < h * |ω' a| := by
      rw [← hwa, abs_mul, abs_of_pos hθ_pos, show θ * |ω a| = h * |ω a| / √(n : ℝ) by
        dsimp only [θ]; ring, lt_div_iff₀ hsqrt_pos]
    have hF_eq : (if δ < |θ * ω a| then (θ * ω a) ^ 2 else 0) = θ ^ 2 * F n a := by
      dsimp only [F]; by_cases hcond : δ < |θ * ω a|
      · rw [ite_eq_left hcond, Set.indicator_of_mem (hiff.mp hcond), ← hwa, mul_pow]
      · rw [ite_eq_right hcond, Set.indicator_of_notMem (mt hiff.mpr hcond), mul_zero]
    rw [hF_eq, mul_pow] at h1; dsimp only [g]; rw [mul_pow]; linarith
  have hF_int : Integrable (F n) μ :=
    (hω_mem.integrable_sq.congr (hω_ae.mono fun _ ha ↦ by simp [ha])).indicator (hF_meas n)
  have hg_aem : AEMeasurable (fun a ↦ |g (θ * ω a)|) μ :=
    continuous_abs.measurable.comp_aemeasurable
      (hg_meas.comp_aemeasurable (hω_mem.aestronglyMeasurable.aemeasurable.const_mul θ))
  have hg_int : Integrable (fun a ↦ |g (θ * ω a)|) μ :=
    ((hω_mem.integrable_sq.const_mul (δ * θ ^ 2)).add (hF_int.const_mul (θ ^ 2))).mono'
      hg_aem.aestronglyMeasurable (hpoint.mono fun _ ha ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact ha)
  have hg_int_le : ∫ a, |g (θ * ω a)| ∂μ ≤ δ * θ ^ 2 * I₀ + θ ^ 2 * ∫ a, F n a ∂μ :=
    (integral_mono_ae hg_int ((hω_mem.integrable_sq.const_mul _).add (hF_int.const_mul _))
      hpoint).trans_eq <| by
      simp only [Pi.add_apply]
      rw [integral_add (hω_mem.integrable_sq.const_mul _) (hF_int.const_mul _),
        integral_const_mul, integral_const_mul]
  let P₀ : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n ↦ μ)
  have hg_pi (i : Fin n) : Integrable (fun x : Fin n → Ω ↦ |g (θ * ω (x i))|) P₀ :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hg_int
  have hsum_int : Integrable (fun x : Fin n → Ω ↦ |∑ i : Fin n, g (θ * ω (x i))|) P₀ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hg_pi i).mono'
      (continuous_abs.measurable.comp_aemeasurable <|
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hg_meas.comp_aemeasurable
          ((hω_mem.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving).const_mul
            θ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact Finset.abs_sum_le_sum_abs _ _)
  have hL1_le : ∫ x : Fin n → Ω, |∑ i : Fin n, g (θ * ω (x i))| ∂P₀ < ε * η := by
    have hcalc : ∫ x : Fin n → Ω, |∑ i : Fin n, g (θ * ω (x i))| ∂P₀ ≤
        δ * h ^ 2 * I₀ + h ^ 2 * ∫ a, F n a ∂μ := calc
      ∫ x, |∑ i : Fin n, g (θ * ω (x i))| ∂P₀
        ≤ ∫ x, ∑ i : Fin n, |g (θ * ω (x i))| ∂P₀ :=
          integral_mono hsum_int (integrable_finsetSum Finset.univ fun i _ ↦ hg_pi i)
            fun x ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∫ x, |g (θ * ω (x i))| ∂P₀ :=
          integral_finsetSum Finset.univ fun i _ ↦ hg_pi i
      _ = (n : ℝ) * ∫ a, |g (θ * ω a)| ∂μ := by
          rw [Finset.sum_congr rfl fun i _ ↦ integral_eval_pi i hg_aem, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (δ * θ ^ 2 * I₀ + θ ^ 2 * ∫ a, F n a ∂μ) :=
          mul_le_mul_of_nonneg_left hg_int_le hn_pos.le
      _ = δ * h ^ 2 * I₀ + h ^ 2 * ∫ a, F n a ∂μ := by
          rw [show θ ^ 2 = h ^ 2 / (n : ℝ) by dsimp only [θ]; rw [div_pow, Real.sq_sqrt hn_pos.le]]
          field_simp [hn_pos.ne']
    linarith
  have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all P₀ fun _ ↦ abs_nonneg _)
    hsum_int ε).trans_lt hL1_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_mul_lt_mul_left hmk hε.le

/-- **One-Sided Quadratic LLR Expansion in Probability**: for any `L²`, a.e.-lower-bounded score
`ω` (with no upper bound) and any `h ≥ 0`, the log-likelihood ratio
`∑ i, log (1 + (h / √n) * ω (x i))` admits the quadratic expansion
`h * ((√n)⁻¹ * ∑ i, ω (x i)) - (1 / 2) * h ^ 2 * ∫ ω ^ 2 ∂μ` with remainder tending to `0` in
`Measure.pi`-probability. -/
theorem tendsto_measureReal_llr_sub_quadratic_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi (fun _ : Fin n ↦ μ)).real
      {x : Fin n → Ω | ε ≤
        |∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
          (h * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) -
            (1 / 2) * h ^ 2 * ∫ a, ω a ^ 2 ∂μ)|}) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {x : Fin n → Ω | ε ≤ |∑ i : Fin n, Real.log (1 + (0 / √(n : ℝ)) * ω (x i)) -
        (0 * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) -
          (1 / 2) * 0 ^ 2 * ∫ a, ω a ^ 2 ∂μ)|} = ∅ by ext x; simp [hε], measureReal_empty]
  · let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
    have hrem := tendsto_measureReal_sum_log_rem_of_bddBelow hω_mem hω_bddBelow hh_pos (half_pos hε)
    have hsq := tendsto_measureReal_avg_sq_of_memLp hω_mem (div_pos hε (sq_pos_of_pos hh_pos))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hrem.add hsq)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let A : Set (Fin n → Ω) := {x | ε / 2 ≤ |∑ i : Fin n,
      (Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
        ((h / √(n : ℝ)) * ω (x i) - ((h / √(n : ℝ)) * ω (x i)) ^ 2 / 2))|}
    let B : Set (Fin n → Ω) :=
      {x | ε / h ^ 2 ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀|}
    have hsub : {x : Fin n → Ω | ε ≤
          |∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
            (h * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) - (1 / 2) * h ^ 2 * I₀)|} ⊆ A ∪ B := by
      intro x hx
      have hid : ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
          (h * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) - (1 / 2) * h ^ 2 * I₀) =
          (∑ i : Fin n, (Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
              ((h / √(n : ℝ)) * ω (x i) - ((h / √(n : ℝ)) * ω (x i)) ^ 2 / 2))) -
            (1 / 2) * h ^ 2 * ((n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀) := by
        have h1 : ∑ i : Fin n, (h / √(n : ℝ)) * ω (x i) =
            h * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ i : Fin n, ((h / √(n : ℝ)) * ω (x i)) ^ 2 =
            h ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ω (x i) ^ 2) := by
          simp_rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le, ← Finset.mul_sum]; ring
        have h3 : ∑ i : Fin n, (Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
              ((h / √(n : ℝ)) * ω (x i) - ((h / √(n : ℝ)) * ω (x i)) ^ 2 / 2)) =
            (∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i))) -
              (∑ i : Fin n, (h / √(n : ℝ)) * ω (x i)) +
              (∑ i : Fin n, ((h / √(n : ℝ)) * ω (x i)) ^ 2) / 2 := by
          simp_rw [sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_div]; ring
        rw [h3, h1, h2]; ring
      have htri := abs_sub (∑ i : Fin n, (Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
          ((h / √(n : ℝ)) * ω (x i) - ((h / √(n : ℝ)) * ω (x i)) ^ 2 / 2)))
        ((1 / 2) * h ^ 2 * ((n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀))
      rw [← hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * h ^ 2)] at htri
      by_contra hnot
      simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have h2 := (lt_div_iff₀ (sq_pos_of_pos hh_pos)).mp hnot.2
      linarith [show ε ≤ |∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)) -
        (h * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) - (1 / 2) * h ^ 2 * I₀)| from hx]
    exact (measureReal_mono hsub).trans (measureReal_union_le A B)

private lemma tendstoInDistribution_score_pi_of_memLp (hω_mem : MemLp ω 2 μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → Ω) ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ))
      (gaussianReal 0 (NNReal.mk (∫ a, ω a ^ 2 ∂μ) (integral_nonneg fun _ ↦ sq_nonneg _))) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  let ω' : Ω → ℝ := hω_mem.aestronglyMeasurable.aemeasurable.mk ω
  have hω'_meas : Measurable ω' := hω_mem.aestronglyMeasurable.aemeasurable.measurable_mk
  have hω_ae : ω =ᵐ[μ] ω' := hω_mem.aestronglyMeasurable.aemeasurable.ae_eq_mk
  let Pinf : Measure (ℕ → Ω) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : ℕ → (ℕ → Ω) → ℝ := fun i y ↦ ω' (y i)
  have hX0_mem : MemLp (X 0) 2 Pinf :=
    (hω_mem.ae_eq hω_ae).comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ ↦ μ) 0)
  have hX0_mean : Pinf[X 0] = 0 :=
    (integral_eval_infinitePi 0 hω'_meas.aemeasurable).trans <|
      (integral_congr_ae hω_ae.symm).trans hω_mean
  have hX0_var : Var[X 0; Pinf] = I₀ := by
    rw [variance_eq_sub hX0_mem, hX0_mean, zero_pow two_ne_zero, sub_zero]
    exact (integral_eval_infinitePi 0 (hω'_meas.pow_const 2).aemeasurable).trans <|
      integral_congr_ae (hω_ae.symm.mono fun a ha ↦ show ω' a ^ 2 = ω a ^ 2 by rw [ha])
  have hv : Var[X 0; Pinf].toNNReal = NNReal.mk I₀ (integral_nonneg fun _ ↦ sq_nonneg _) := by
    ext; rw [hX0_var, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]; rfl
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; Pinf].toNNReal)) hX0_mem
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ ω') (fun _ ↦ hω'_meas))
    (fun i ↦ identDistrib_eval_infinitePi hω'_meas i)
  simp_rw [hX0_mean, mul_zero, sub_zero, hv] at hclt
  refine ⟨fun n ↦ (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      hω_mem.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving).const_mul _,
    aemeasurable_id, hclt.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [ProbabilityMeasure.coe_mk]
  have hmp := measurePreserving_prefix_infinitePi μ n
  have hmap_eq : (Measure.pi (fun _ : Fin n ↦ μ)).map
      (fun x : Fin n → Ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)) =
      (Measure.pi (fun _ : Fin n ↦ μ)).map
        (fun x : Fin n → Ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ω' (x i)) :=
    Measure.map_congr <| (ae_all_iff.mpr fun i : Fin n ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hω_ae).mono
      fun x hx ↦ by dsimp only; rw [Finset.sum_congr rfl fun i _ ↦ hx i]
  rw [hmap_eq, ← hmp.map_eq, Measure.map_map (by fun_prop) hmp.measurable]
  congr 1; ext y; dsimp only [Function.comp_def, X]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω' (y k))]

/-- **One-Sided LLR Gaussian Limit (`h ≥ 0`)**: for any centered, `L²`, a.e.-lower-bounded score
`ω` and any `h ≥ 0`, the log-likelihood ratio `∑ i, log (1 + (h / √n) * ω (x i))` converges in
distribution under `Measure.pi (fun _ ↦ μ)` to
`gaussianReal (-(h ^ 2 * I₀) / 2) (NNReal.mk (h ^ 2 * I₀) ...)` where `I₀ = ∫ a, ω a ^ 2 ∂μ`. -/
theorem tendstoInDistribution_llr_linearPerturbPi_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → Ω) ↦ ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ))
      (gaussianReal (-(h ^ 2 * ∫ a, ω a ^ 2 ∂μ) / 2)
        (NNReal.mk (h ^ 2 * ∫ a, ω a ^ 2 ∂μ)
          (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let v : ℝ≥0 := NNReal.mk (h ^ 2 * I₀) (mul_nonneg (sq_nonneg h) hI₀_nn)
  let g : ℝ → ℝ := fun t ↦ h * t - (1 / 2) * h ^ 2 * I₀
  have hlaw : HasLaw g (gaussianReal (-(v : ℝ) / 2) v) (gaussianReal 0 (NNReal.mk I₀ hI₀_nn)) := by
    have h1 := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 (NNReal.mk I₀ hI₀_nn))) h
    have h2 := gaussianReal_add_const h1 (-(1 / 2) * h ^ 2 * I₀)
    have hmul : NNReal.mk (h ^ 2) (sq_nonneg h) * NNReal.mk I₀ hI₀_nn = v := by ext; rfl
    rwa [mul_zero, zero_add, hmul, show (fun t : ℝ ↦ h * id t + -(1 / 2) * h ^ 2 * I₀) = g by
        ext t; dsimp only [g, id]; ring,
      show -(1 / 2) * h ^ 2 * I₀ = -(v : ℝ) / 2 by
        dsimp only [v]; rw [NNReal.coe_mk]; ring] at h2
  have hlin := tendstoInDistribution_of_hasLaw
    (tendstoInDistribution_score_pi_of_memLp hω_mem hω_mean)
    ((continuous_const.mul continuous_id).sub continuous_const) hlaw
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin (fun n ↦
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ Real.measurable_log.comp_aemeasurable <|
      ((hω_mem.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving).const_mul
        _).const_add 1) fun ε hε ↦
    (tendsto_measureReal_llr_sub_quadratic_of_bddBelow hω_mem hω_bddBelow hh hε).congr
      fun n ↦ congrArg (Measure.pi (fun _ : Fin n ↦ μ)).real <|
        Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.sub_apply, Pi.mul_apply,
          id_eq, I₀]

/-- **One-Sided Mutual Contiguity (`h ≥ 0`)**: for any centered, `L²`, a.e.-lower-bounded score
`ω` and any `h ≥ 0`, the local perturbation sequence `linearPerturbPi μ ω n (toLp 2 ![h / √n])`
and `Measure.pi (fun _ ↦ μ)` are mutually contiguous along `atTop`. -/
theorem isMutuallyContiguous_linearPerturbPi_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) :
    IsMutuallyContiguous atTop
      (fun n : ℕ ↦ linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ μ)) :=
  (isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal
    (tendstoInDistribution_llr_linearPerturbPi_of_bddBelow hω_mem hω_mean hω_bddBelow hh)
    (HasLaw.id (μ := gaussianReal (-(h ^ 2 * ∫ a, ω a ^ 2 ∂μ) / 2)
      (NNReal.mk (h ^ 2 * ∫ a, ω a ^ 2 ∂μ)
        (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)))))
    (eventually_ac_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two) hω_mean
      hω_bddBelow hh)
    (eventually_rnDeriv_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two) hω_mean
      hω_bddBelow hh)).symm

end OneSidedLANMain

/-! ### 4. One-Sided Le Cam Third-Lemma Shift and LAN Power Upper Bound -/

section OneSidedShiftAndPower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ω : Ω → ℝ}

/-- **One-Sided Scalar Le Cam Third-Lemma Shift (`h ≥ 0`)**: if `ω` is centered, `L²`, and
a.e. lower bounded, and `(T n, (√n)⁻¹ ∑ ω (x i))` converges in distribution under
`Measure.pi (fun _ ↦ μ)` to `multivariateGaussian 0 !![σ^2, τ; τ, ∫ ω^2 ∂μ]`, then under
`linearPerturbPi μ ω n (toLp 2 ![h / √n])`, `T n` converges in distribution to
`gaussianReal (h * τ) (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem tendstoInDistribution_scalar_shift_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h)
    {T : (n : ℕ) → (Fin n → Ω) → ℝ} {σ τ : ℝ}
    (hS₂ : (Matrix.of ![![σ ^ 2, τ], ![τ, ∫ a, ω a ^ 2 ∂μ]]).PosSemidef)
    (hJoint : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → Ω) ↦
        WithLp.toLp 2 ![T n x, (√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ))
      (multivariateGaussian 0 (Matrix.of ![![σ ^ 2, τ], ![τ, ∫ a, ω a ^ 2 ∂μ]]))) :
    TendstoInDistribution T atTop (id : ℝ → ℝ)
      (fun n ↦ linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))
      (gaussianReal (h * τ) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  let v_nn : ℝ≥0 := NNReal.mk (h ^ 2 * I₀)
    (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _))
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![σ ^ 2, τ], ![τ, I₀]]
  let S_mat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![σ ^ 2]]
  let g_map : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun z ↦ (WithLp.toLp 2 ![z 0], h * z 1 - (1 / 2) * (v_nn : ℝ))
  have hJoint0 := hJoint.continuous_comp (g := g_map) <|
    (continuous_toLp_one.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).prodMk
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).sub
        continuous_const)
  have hΛ_aem (n : ℕ) : AEMeasurable
      (fun x : Fin n → Ω ↦ ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)))
      (Measure.pi (fun _ : Fin n ↦ μ)) :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ Real.measurable_log.comp_aemeasurable <|
      ((hω_mem.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving).const_mul
        _).const_add 1
  have hJointΛ : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → Ω) ↦
        (WithLp.toLp 2 ![T n x], ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i))))
      atTop g_map (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ)) (multivariateGaussian 0 S₂) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hJoint0
      (fun n ↦ (measurable_fst.comp_aemeasurable (hJoint0.forall_aemeasurable n)).prodMk (hΛ_aem n))
      fun ε hε ↦ (tendsto_measureReal_llr_sub_quadratic_of_bddBelow hω_mem hω_bddBelow hh hε).congr
        fun n ↦ ?_
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, Function.comp_apply, g_map, Real.dist_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, v_nn, I₀, mul_assoc]
    rw [max_eq_right (abs_nonneg _)]; rfl
  have hT_Q (n : ℕ) : AEMeasurable (fun x : Fin n → Ω ↦ (WithLp.toLp 2 ![T n x] :
      EuclideanSpace ℝ (Fin 1))) (linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)])) :=
    (continuous_toLp_one.measurable.comp_aemeasurable
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp_aemeasurable
        (hJoint.forall_aemeasurable n))).mono_ac (linearPerturbPi_absolutelyContinuous μ ω n _)
  have hshift_vec : TendstoInDistribution (fun n x ↦ (WithLp.toLp 2 ![T n x] :
      EuclideanSpace ℝ (Fin 1))) atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fun n ↦ linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))
      (multivariateGaussian (0 + WithLp.toLp 2 ![h * τ]) S_mat) := by
    refine tendstoInDistribution_multivariateGaussian_shift_of_eventually_ac
      (μ := 0) (τ := WithLp.toLp 2 ![h * τ]) (S := S_mat) (v := v_nn)
      (posSemidef_matrix_one (sq_nonneg σ)) hJointΛ (fun u s ↦ ?_) HasLaw.id hT_Q
      (eventually_ac_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two) hω_mean hω_bddBelow
        hh)
      (eventually_rnDeriv_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two) hω_mean
        hω_bddBelow hh)
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u 0, s * h]
    refine ⟨⟪q, S₂.toEuclideanLin q⟫.toNNReal, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ (by
          rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
          exact hS₂.dotProduct_mulVec_nonneg q.ofLp),
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S_mat u,
        Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
      simp only [q, S₂, S_mat, v_nn, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, NNReal.coe_mk]; ring
    · have hsh := gaussianReal_add_const
        (⟨(continuous_const.inner continuous_id).measurable.aemeasurable, by
          simpa [inner_zero_right] using
            TauCeti.Probability.map_inner_multivariateGaussian 0 q hS₂⟩ :
          HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, z⟫)
            (gaussianReal 0 ⟪q, S₂.toEuclideanLin q⟫.toNNReal) (multivariateGaussian 0 S₂))
        (-(s * (v_nn : ℝ) / 2))
      rw [zero_add] at hsh
      rwa [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, z⟫ + -(s * (v_nn : ℝ) / 2)) =
          fun z ↦ ⟪u, WithLp.toLp 2 ![z 0]⟫ + s * (h * z 1 - (1 / 2) * (v_nn : ℝ)) by
            ext z; simp only [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
              Fin.sum_univ_two, Fin.sum_univ_one, star_trivial, Matrix.cons_val_zero,
              Matrix.cons_val_one]; ring,
        show -(s * (v_nn : ℝ) / 2) =
          ⟪u, (0 : EuclideanSpace ℝ (Fin 1))⟫ - s * (v_nn : ℝ) / 2 by simp] at hsh
  rw [zero_add] at hshift_vec
  simpa only [Matrix.cons_val_zero] using tendstoInDistribution_of_hasLaw hshift_vec
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    (hasLaw_eval_zero_multivariateGaussian_one (h * τ) (sq_nonneg σ))

/-- **One-Sided Shifted LLR Distribution (`h ≥ 0`)**: under the local perturbation sequence
`linearPerturbPi μ ω n (toLp 2 ![h / √n])`, the log-likelihood ratio converges in distribution to
`gaussianReal (h ^ 2 * I₀ / 2) (NNReal.mk (h ^ 2 * I₀) ...)`. -/
theorem tendstoInDistribution_llr_shift_linearPerturbPi_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x) {h : ℝ} (hh : 0 ≤ h) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → Ω) ↦ ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))
      (gaussianReal (h ^ 2 * (∫ a, ω a ^ 2 ∂μ) / 2)
        (NNReal.mk (h ^ 2 * ∫ a, ω a ^ 2 ∂μ)
          (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  let v_val : ℝ := h ^ 2 * ∫ a, ω a ^ 2 ∂μ
  have hv_nn : 0 ≤ v_val := mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)
  let v : ℝ≥0 := NNReal.mk v_val hv_nn
  have hΛ := tendstoInDistribution_llr_linearPerturbPi_of_bddBelow hω_mem hω_mean hω_bddBelow hh
  have hshift_vec : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → Ω) ↦
        (WithLp.toLp 2 ![∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i))] :
          EuclideanSpace ℝ (Fin 1)))
      atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fun n ↦ linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))
      (multivariateGaussian (WithLp.toLp 2 ![-v_val / 2] + WithLp.toLp 2 ![v_val])
        (Matrix.of ![![v_val]])) := by
    refine tendstoInDistribution_multivariateGaussian_shift_of_eventually_ac (v := v)
      (posSemidef_matrix_one hv_nn)
      (hΛ.continuous_comp (continuous_toLp_one.prodMk continuous_id))
      (fun u s ↦ ?_) HasLaw.id
      (fun n ↦ (continuous_toLp_one.measurable.comp_aemeasurable
        (hΛ.forall_aemeasurable n)).mono_ac (linearPerturbPi_absolutelyContinuous μ ω n _))
      (eventually_ac_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two) hω_mean hω_bddBelow
        hh)
      (eventually_rnDeriv_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two) hω_mean
        hω_bddBelow hh)
    refine ⟨NNReal.mk ((u 0 + s) ^ 2 * v_val) (mul_nonneg (sq_nonneg _) hv_nn), ?_, ?_⟩
    · rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v,
        NNReal.coe_mk]
      ring
    · have hm := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal (-v_val / 2) v)) (u 0 + s)
      have hw : NNReal.mk ((u 0 + s) ^ 2) (sq_nonneg _) * v =
          NNReal.mk ((u 0 + s) ^ 2 * v_val) (mul_nonneg (sq_nonneg _) hv_nn) := by ext; rfl
      rwa [hw, show (fun t : ℝ ↦ (u 0 + s) * id t) =
          fun t ↦ ⟪u, WithLp.toLp 2 ![id t]⟫ + s * id (id t) by
          ext t; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring,
        show (u 0 + s) * (-v_val / 2) =
            ⟪u, WithLp.toLp 2 ![-v_val / 2]⟫ - s * (v : ℝ) / 2 by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, v]; ring] at hm
  have hmean_eq : (WithLp.toLp 2 ![-v_val / 2] + WithLp.toLp 2 ![v_val] :
      EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![v_val / 2] := by
    ext i; fin_cases i; simp; ring
  rw [hmean_eq] at hshift_vec
  simpa only [Matrix.cons_val_zero] using tendstoInDistribution_of_hasLaw hshift_vec
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    (hasLaw_eval_zero_multivariateGaussian_one (v_val / 2) hv_nn)

/-- **One-Sided LAN Asymptotic Power Envelope (`h ≥ 0`)**: for any centered, `L²`,
a.e.-lower-bounded score `ω` with positive Fisher information `I₀ := ∫ ω ^ 2 ∂μ > 0`, any
significance level `α ∈ (0, 1)`, any `h ≥ 0`, and any sequence of measurable tests
`φ n : (Fin n → Ω) → [0, 1]` with asymptotic size `≤ α`, the asymptotic local power satisfies
`limsup ∫ φ n ∂Q n ≤ 1 - Φ(z_α - h * √I₀)`. -/
theorem limsup_integral_le_power_bound_of_bddBelow (hω_mem : MemLp ω 2 μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) (hω_bddBelow : ∃ c : ℝ, ∀ᵐ x ∂μ, -c ≤ ω x)
    (hI₀ : 0 < ∫ a, ω a ^ 2 ∂μ) {α h : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 ≤ h)
    {φ : (n : ℕ) → (Fin n → Ω) → ℝ} (hφ_meas : ∀ n, Measurable (φ n))
    (hφ_Icc : ∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1)
    (hsize : Filter.limsup (fun n ↦ ∫ x, φ n x ∂(Measure.pi (fun _ : Fin n ↦ μ))) atTop ≤ α) :
    Filter.limsup
      (fun n ↦ ∫ x, φ n x ∂(linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))) atTop ≤
      1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * √(∫ a, ω a ^ 2 ∂μ)) := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simpa only [zero_div, show (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 by
      ext i; fin_cases i; simp, linearPerturbPi_zero, zero_mul, sub_zero,
      cdf_normalUpperQuantile hα, sub_sub_cancel] using hsize
  · let s : ℝ := h * √(∫ a, ω a ^ 2 ∂μ)
    have hs_pos : 0 < s := mul_pos hh_pos (Real.sqrt_pos.mpr hI₀)
    have hs_sq : h ^ 2 * ∫ a, ω a ^ 2 ∂μ = s ^ 2 := by
      dsimp only [s]; rw [mul_pow, Real.sq_sqrt hI₀.le]
    let c : ℝ := s * normalUpperQuantile α - (1 / 2) * s ^ 2
    let k : ℝ := Real.exp c; have hk_pos : 0 < k := Real.exp_pos c
    let A : (n : ℕ) → Set (Fin n → Ω) :=
      fun n ↦ {x | c < ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i))}
    let L_Q : ℝ := 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - s)
    have hv_eq : NNReal.mk (h ^ 2 * ∫ a, ω a ^ 2 ∂μ)
        (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)) =
        NNReal.mk (s ^ 2) (sq_nonneg s) := by ext; exact hs_sq
    have hΛ_P := tendstoInDistribution_llr_linearPerturbPi_of_bddBelow hω_mem hω_mean hω_bddBelow
      hh_pos.le
    have hΛ_Q := tendstoInDistribution_llr_shift_linearPerturbPi_of_bddBelow hω_mem hω_mean
      hω_bddBelow hh_pos.le
    have hpm_P : (⟨(gaussianReal (-(h ^ 2 * ∫ a, ω a ^ 2 ∂μ) / 2)
        (NNReal.mk (h ^ 2 * ∫ a, ω a ^ 2 ∂μ)
          (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)))).map id,
        inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal (-s ^ 2 / 2) (NNReal.mk (s ^ 2) (sq_nonneg s))).map id,
        inferInstance⟩ := ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id]; congr 1; rw [hs_sq]
    have hpm_Q : (⟨(gaussianReal (h ^ 2 * (∫ a, ω a ^ 2 ∂μ) / 2)
        (NNReal.mk (h ^ 2 * ∫ a, ω a ^ 2 ∂μ)
          (mul_nonneg (sq_nonneg h) (integral_nonneg fun _ ↦ sq_nonneg _)))).map id,
        inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal (s ^ 2 / 2) (NNReal.mk (s ^ 2) (sq_nonneg s))).map id,
        inferInstance⟩ := ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id]; congr 1; rw [hs_sq]
    have hP_lim : Tendsto (fun n ↦ (Measure.pi (fun _ : Fin n ↦ μ)).real (A n)) atTop (𝓝 α) := by
      have h1 := tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal hs_pos
        ⟨hΛ_P.forall_aemeasurable, aemeasurable_id, hpm_P ▸ hΛ_P.tendsto⟩ c
      rwa [show (c - -s ^ 2 / 2) / s = normalUpperQuantile α by
            dsimp only [c]; field_simp [hs_pos.ne']; ring,
          show 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α) = α by
            rw [cdf_normalUpperQuantile hα]; ring] at h1
    have hQ_lim : Tendsto (fun n ↦
        (linearPerturbPi μ ω n (WithLp.toLp 2 ![h / √(n : ℝ)])).real (A n)) atTop (𝓝 L_Q) := by
      have h1 := tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal hs_pos
        ⟨hΛ_Q.forall_aemeasurable, aemeasurable_id, hpm_Q ▸ hΛ_Q.tendsto⟩ c
      rwa [show (c - s ^ 2 / 2) / s = normalUpperQuantile α - s by
        dsimp only [c]; field_simp [hs_pos.ne']; ring] at h1
    refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
        Eventually.of_forall fun n ↦ integral_nonneg fun x ↦ (hφ_Icc n x).1) ?_
    have hεk : 0 < ε / (3 * k) := div_pos hε (by positivity)
    filter_upwards [eventually_ac_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two)
        hω_mean hω_bddBelow hh_pos.le,
      eventually_rnDeriv_linearPerturbPi_of_bddBelow (hω_mem.integrable one_le_two)
        hω_mean hω_bddBelow hh_pos.le,
      hQ_lim.eventually (gt_mem_nhds (by linarith : L_Q < L_Q + ε / 3)),
      hP_lim.eventually (lt_mem_nhds (by linarith : α - ε / (3 * k) < α)),
      Filter.eventually_lt_of_limsup_lt (hsize.trans_lt (by linarith : α < α + ε / (3 * k)))
        (Filter.isBoundedUnder_of ⟨1, fun n ↦
          (integral_mono (Integrable.of_bound (hφ_meas n).aestronglyMeasurable 1 <|
              ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hφ_Icc n x).1]; exact (hφ_Icc n x).2)
            (integrable_const 1) fun x ↦ (hφ_Icc n x).2).trans_eq (by simp)⟩)] with
      n hac_n hrn_n hn_Q hn_P hn_φP
    have hn_NP := neyman_pearson_integral_le (c := c) (hφ_meas n) (hφ_Icc n)
      (hΛ_P.forall_aemeasurable n) hac_n hrn_n
    have hdiff : k * (∫ x, φ n x ∂(Measure.pi (fun _ : Fin n ↦ μ)) -
        (Measure.pi (fun _ : Fin n ↦ μ)).real (A n)) ≤ 2 * ε / 3 := by
      rw [show 2 * ε / 3 = k * (2 * (ε / (3 * k))) by field_simp [hk_pos.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
    linarith

end OneSidedShiftAndPower

/-! ### 5. Non-Vacuity Unbounded-Above Witness on `unitUniformMeasure` -/

section NonVacuityWitness

private lemma integrable_rpow_unitUniformMeasure {r : ℝ} (hr : -1 < r) :
    Integrable (fun x : ℝ ↦ x ^ r) unitUniformMeasure := by
  rw [unitUniformMeasure_eq_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr

/-- Active `[Nontrivial]` unbounded-above `L²` score witness on `unitUniformMeasure`:
`ω(x) = x ^ (-(1 / 4 : ℝ)) - 4 / 3` satisfies `MemLp ω 2 unitUniformMeasure`, `∫ ω = 0`,
`∫ ω ^ 2 = 2 / 9`, `-(4 / 3) ≤ ω` a.e., and is NOT essentially bounded above, yet satisfies both
`tendstoInDistribution_llr_linearPerturbPi_of_bddBelow` and
`isMutuallyContiguous_linearPerturbPi_of_bddBelow` for every `h ≥ 0`. -/
theorem exists_oneSidedLAN_unbounded_above_unitUniform_witness :
    Nontrivial ℝ ∧
      let ω : ℝ → ℝ := fun x ↦ x ^ (-(1 / 4 : ℝ)) - 4 / 3
      MemLp ω 2 unitUniformMeasure ∧
      (∫ x, ω x ∂unitUniformMeasure = 0) ∧
      (∫ x, ω x ^ 2 ∂unitUniformMeasure = 2 / 9) ∧
      (∀ᵐ x ∂unitUniformMeasure, -(4 / 3 : ℝ) ≤ ω x) ∧
      (¬ ∃ C : ℝ, ∀ᵐ x ∂unitUniformMeasure, |ω x| ≤ C) ∧
      (∀ h : ℝ, 0 ≤ h →
        TendstoInDistribution
          (fun (n : ℕ) (x : Fin n → ℝ) ↦ ∑ i : Fin n, Real.log (1 + (h / √(n : ℝ)) * ω (x i)))
          atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi (fun _ : Fin n ↦ unitUniformMeasure))
          (gaussianReal (-(h ^ 2 * (2 / 9 : ℝ)) / 2)
            (NNReal.mk (h ^ 2 * (2 / 9 : ℝ)) (by positivity)))) ∧
      (∀ h : ℝ, 0 ≤ h →
        IsMutuallyContiguous atTop
          (fun n : ℕ ↦ linearPerturbPi unitUniformMeasure ω n (WithLp.toLp 2 ![h / √(n : ℝ)]))
          (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ unitUniformMeasure))) := by
  let ω : ℝ → ℝ := fun x ↦ x ^ (-(1 / 4 : ℝ)) - 4 / 3
  have hint1 : Integrable (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) unitUniformMeasure :=
    integrable_rpow_unitUniformMeasure (by norm_num)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) unitUniformMeasure :=
    integrable_rpow_unitUniformMeasure (by norm_num)
  have hω_sq_ae : (fun x : ℝ ↦ ω x ^ 2) =ᵐ[unitUniformMeasure]
      fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) - (8 / 3) * x ^ (-(1 / 4 : ℝ)) + 16 / 9 :=
    ae_mem_Ioo_unitUniformMeasure.mono fun x hx ↦ by
      have hr : (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
      dsimp only [ω]; linear_combination hr
  have hω_sq_int : Integrable (fun x : ℝ ↦ ω x ^ 2) unitUniformMeasure :=
    ((hint2.sub (hint1.const_mul (8 / 3 : ℝ))).add (integrable_const (16 / 9 : ℝ))).congr
      hω_sq_ae.symm
  have hω_mem : MemLp ω 2 unitUniformMeasure :=
    (memLp_two_iff_integrable_sq
      ((hint1.sub (integrable_const (4 / 3 : ℝ))).aestronglyMeasurable)).mpr hω_sq_int
  have h1_val : ∫ x : ℝ, x ^ (-(1 / 4 : ℝ)) ∂unitUniformMeasure = 4 / 3 := by
    rw [integral_unitUniformMeasure, integral_rpow (Or.inl (by norm_num))]; norm_num
  have h2_val : ∫ x : ℝ, x ^ (-(1 / 2 : ℝ)) ∂unitUniformMeasure = 2 := by
    rw [integral_unitUniformMeasure, integral_rpow (Or.inl (by norm_num))]; norm_num
  have hω_mean : ∫ x, ω x ∂unitUniformMeasure = 0 := by
    rw [show ω = fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ)) - 4 / 3 from rfl,
      integral_sub hint1 (integrable_const (4 / 3 : ℝ)), h1_val, integral_const, probReal_univ,
      one_smul]; norm_num
  have hω_sq : ∫ x, ω x ^ 2 ∂unitUniformMeasure = 2 / 9 := by
    rw [integral_congr_ae hω_sq_ae,
      integral_add (f := fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) - (8 / 3) * x ^ (-(1 / 4 : ℝ)))
        (hint2.sub (hint1.const_mul (8 / 3 : ℝ))) (integrable_const (16 / 9 : ℝ)),
      integral_sub hint2 (hint1.const_mul (8 / 3 : ℝ)), integral_const_mul, h2_val, h1_val,
      integral_const, probReal_univ, one_smul]; norm_num
  have hω_bddBelow : ∀ᵐ x ∂unitUniformMeasure, -(4 / 3 : ℝ) ≤ ω x :=
    ae_mem_Icc_unitUniformMeasure.mono fun x hx ↦ by
      dsimp only [ω]; linarith [Real.rpow_nonneg hx.1 (-(1 / 4 : ℝ))]
  have hω_not_bdd : ¬ ∃ C : ℝ, ∀ᵐ x ∂unitUniformMeasure, |ω x| ≤ C := by
    rintro ⟨C, hC⟩
    let M : ℝ := max C 0 + 3
    have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right C 0]
    let δ : ℝ := M⁻¹ ^ 4
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 := pow_lt_one₀ (inv_nonneg.mpr hM_pos.le)
      (inv_lt_one_of_one_lt₀ (by dsimp only [M]; linarith [le_max_right C 0])) (by norm_num)
    have hsub : Set.Ioo (0 : ℝ) δ ⊆ {x : ℝ | ¬ |ω x| ≤ C} := fun x hx ↦ by
      have hx1 : x ^ (1 / 4 : ℝ) < M⁻¹ := by
        calc x ^ (1 / 4 : ℝ) < δ ^ (1 / 4 : ℝ) :=
              Real.rpow_lt_rpow hx.1.le hx.2 (by norm_num)
          _ = M⁻¹ := by
              dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le)]
              norm_num
      have hx2 : M < x ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hx.1.le]
        exact (lt_inv_comm₀ hM_pos (Real.rpow_pos_of_pos hx.1 _)).mpr hx1
      have hgt : C < ω x := by dsimp only [ω, M]; linarith [le_max_left C 0]
      exact not_le.mpr (hgt.trans_le (le_abs_self (ω x)))
    have hpos : 0 < unitUniformMeasure (Set.Ioo (0 : ℝ) δ) := by
      rw [unitUniformMeasure_eq_Ioo, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hδ_lt.le), Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr hδ_pos
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hC))
  refine ⟨inferInstance, hω_mem, hω_mean, hω_sq, hω_bddBelow, hω_not_bdd, fun h hh ↦ ?_,
    fun h hh ↦ isMutuallyContiguous_linearPerturbPi_of_bddBelow hω_mem hω_mean
      ⟨4 / 3, hω_bddBelow⟩ hh⟩
  simpa only [hω_sq] using
    tendstoInDistribution_llr_linearPerturbPi_of_bddBelow hω_mem hω_mean ⟨4 / 3, hω_bddBelow⟩ hh

end NonVacuityWitness

end ProbabilityTheory

end
