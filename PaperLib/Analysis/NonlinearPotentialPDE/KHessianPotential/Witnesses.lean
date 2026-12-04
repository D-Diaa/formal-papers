/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure

/-!
# Auxiliary Identities, Base-Case Witnesses, and Sharpness for $k$-Hessian Potential Theory

Unconditional (under standard Lean axioms) calculus identities, vague-convergence lemmas for density
measures, base-case
witnesses, and hypothesis-sharpness counterexamples supporting the proved Trudinger–Wang measure
theorem and the three $k$-Hessian potential theory megatheorems in
`PaperLib.Analysis.NonlinearPotentialPDE.KHessianPotential`:

1. **Auxiliary identities, boundary continuity, and vague density limits**: middle-dimensional Wolff
   exponent identities ($N = 2k$), boundary collar continuity of `TauCeti.PDE.radialTorsion`,
   $L^1(\Omega)$-to-vague convergence for nonnegative density measures, and preservation of vague
   convergence under addition of a finite-mass measure on $\Omega$.
2. **Base-case witnesses and hypothesis-sharpness counterexamples**: degree-$0$, non-tautology, and
   above-dimension degeneracy witnesses for `IsTrudingerWangMeasureOp`; zero-solution,
   middle-dimensional ($N = 2, 4$) radial torsion, and missing-boundary-vanishing sharpness
   witnesses for the Wolff potential upper bound; trivial-addition and $\infty \cdot \delta_0$
   sharpness witnesses for additive-measure comparison; and constant-sequence, radial-torsion, and
   unbounded-scaling sharpness witnesses for uniform boundary collar continuity.

## Main declarations

* `TauCeti.PDE.middle_dim_wolff_alpha_eq`, `TauCeti.PDE.middle_dim_wolff_p_eq`,
  `TauCeti.PDE.continuousNearBoundaryZero_radialTorsion`,
  `TauCeti.PDE.tendstoVaguelyOn_withDensity_of_tendsto_setIntegral_abs`,
  `TauCeti.PDE.TendstoVaguelyOn.add_const_of_lt_top`.
* `TauCeti.PDE.exists_isTrudingerWangMeasureOp_ball_zero_deg_dim1`,
  `TauCeti.PDE.exists_isTrudingerWangMeasureOp_ball_zero_deg_dim2`,
  `TauCeti.PDE.not_isTrudingerWangMeasureOp_zero_and_volume_ball`,
  `TauCeti.PDE.isTrudingerWangMeasureOp_zero_of_gt_dim`,
  `TauCeti.PDE.trudingerWang_kHessianMeasure_sharpness_gt_dim`.
* `TauCeti.PDE.zero_dirichletSol_le_truncatedWolffPotential_ball`,
  `TauCeti.PDE.radialTorsion_le_truncatedWolffPotential_dim2`,
  `TauCeti.PDE.radialTorsion_le_truncatedWolffPotential_dim4`,
  `TauCeti.PDE.labutin_phucVerbitsky_sharpness_no_boundary_zero`.
* `TauCeti.PDE.exists_kHessianDirichletSol_add_zero_zero`,
  `TauCeti.PDE.exists_kHessianDirichletSol_add_zero_right`,
  `TauCeti.PDE.not_exists_kHessianDirichletSol_add_top_dirac`.
* `TauCeti.PDE.continuousNearBoundaryZero_monotoneEnvelopeOn_zero`,
  `TauCeti.PDE.continuousNearBoundaryZero_monotoneEnvelopeOn_const`,
  `TauCeti.PDE.continuousNearBoundaryZero_monotoneEnvelopeOn_radialTorsion`,
  `TauCeti.PDE.not_continuousNearBoundaryZero_monotoneEnvelopeOn_mul_radialTorsion`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. standard Lean axioms Auxiliary Identities, Boundary Continuity, and Vague Density
Limits -/

section StandardAxiomsHelpers

variable {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- In middle dimension $N = 2k$, $\frac{2k}{k + 1} = \frac{2N}{N + 2}$. -/
theorem middle_dim_wolff_alpha_eq (hN : N = 2 * k) :
    2 * (k : ℝ) / ((k : ℝ) + 1) = 2 * (N : ℝ) / ((N : ℝ) + 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [hN, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hk_pos.ne', hN_pos.ne']

/-- In middle dimension $N = 2k$, $k + 1 = \frac{N + 2}{2}$. -/
theorem middle_dim_wolff_p_eq (hN : N = 2 * k) : (k : ℝ) + 1 = ((N : ℝ) + 2) / 2 := by
  rw [hN, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- On $B_R(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $R > 0$), `radialTorsion R` satisfies
`ContinuousNearBoundaryZero`. -/
theorem continuousNearBoundaryZero_radialTorsion (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ContinuousNearBoundaryZero (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (radialTorsion R) := by
  have : NeZero N := ⟨by omega⟩
  rw [continuousNearBoundaryZero_iff]
  refine ⟨Set.univ, isOpen_univ, subset_univ _,
    fun x _ ↦ by rw [radialTorsion_def]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    (continuous_radialTorsion R).continuousOn, fun x hx ↦ ?_⟩
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) hR.ne', Metric.mem_sphere, dist_zero_right] at hx
  simp [radialTorsion_def, radialTorsionReal_def, hx]

private lemma integral_withDensity_ofReal_restrict (hΩm : MeasurableSet Ω)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_nn : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_int : IntegrableOn g Ω volume) (φ : C_c(EuclideanSpace ℝ (Fin N), ℝ)) :
    ∫ x in Ω, φ x ∂((volume.withDensity fun y ↦ ENNReal.ofReal (g y)).restrict Ω) =
      ∫ x in Ω, g x * φ x := by
  let gm : EuclideanSpace ℝ (Fin N) → ℝ := hg_int.aestronglyMeasurable.mk g
  have hgm_ae : g =ᵐ[volume.restrict Ω] gm := hg_int.aestronglyMeasurable.ae_eq_mk
  have hgm_meas : Measurable fun x ↦ ENNReal.ofReal (gm x) :=
    hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal
  have hmeas_eq : ((volume.withDensity fun y ↦ ENNReal.ofReal (g y)).restrict Ω).restrict Ω =
      (volume.restrict Ω).withDensity fun y ↦ ENNReal.ofReal (gm y) := by
    rw [Measure.restrict_restrict hΩm, inter_self, restrict_withDensity hΩm]
    exact withDensity_congr_ae (hgm_ae.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  rw [hmeas_eq, integral_withDensity_eq_integral_toReal_smul hgm_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hΩm).mpr (Eventually.of_forall hg_nn), hgm_ae] with x hx0 hxeq
  rw [← hxeq, ENNReal.toReal_ofReal hx0, smul_eq_mul]

/-- $L^1(\Omega)$ convergence of nonnegative integrable densities on a measurable set $\Omega$
implies vague convergence of the corresponding restricted density measures on $\Omega$. -/
theorem tendstoVaguelyOn_withDensity_of_tendsto_setIntegral_abs (hΩm : MeasurableSet Ω)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfSeq_nn : ∀ m, ∀ x ∈ Ω, 0 ≤ fSeq m x) (hf_nn : ∀ x ∈ Ω, 0 ≤ f x)
    (hfSeq_int : ∀ m, IntegrableOn (fSeq m) Ω volume) (hf_int : IntegrableOn f Ω volume)
    (hl1 : Tendsto (fun m ↦ ∫ x in Ω, |fSeq m x - f x|) atTop (𝓝 0)) :
    TendstoVaguelyOn Ω
      (fun m ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (fSeq m x)).restrict Ω)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).restrict Ω) := by
  rw [tendstoVaguelyOn_iff]; intro φ _
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set C : ℝ := max M 0
  have hφ_le : ∀ x, |φ x| ≤ C := fun x ↦ (hM x).trans (le_max_left M 0)
  have hmul_int : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ}, IntegrableOn g Ω volume →
      IntegrableOn (fun x ↦ g x * φ x) Ω volume := fun {g} hg ↦
    (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hφ_le x) (abs_nonneg (g x)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (by simpa [mul_zero] using hl1.const_mul C)
  rw [integral_withDensity_ofReal_restrict hΩm (hfSeq_nn m) (hfSeq_int m) φ,
    integral_withDensity_ofReal_restrict hΩm hf_nn hf_int φ,
    ← integral_sub (hmul_int (hfSeq_int m)) (hmul_int hf_int)]
  calc ‖∫ x in Ω, (fSeq m x * φ x - f x * φ x)‖
      ≤ ∫ x in Ω, ‖fSeq m x * φ x - f x * φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, C * |fSeq m x - f x| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hfSeq_int m).sub hf_int).abs.const_mul C) (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hφ_le x) (abs_nonneg _)
    _ = C * ∫ x in Ω, |fSeq m x - f x| := integral_const_mul C _

/-- Adding a measure with finite mass on $\Omega$ preserves `TendstoVaguelyOn Ω` along sequences
whose terms and limit have finite mass on $\Omega$. -/
theorem TendstoVaguelyOn.add_const_of_lt_top
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {ν μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hlim : TendstoVaguelyOn Ω νSeq ν)
    (hνSeq : ∀ m, νSeq m Ω < ⊤) (hν : ν Ω < ⊤) (hμ : μ Ω < ⊤) :
    TendstoVaguelyOn Ω (fun m ↦ νSeq m + μ) (ν + μ) := by
  rw [tendstoVaguelyOn_iff]; intro φ hφ
  have hfin_μ : IsFiniteMeasure (μ.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hfin_ν : IsFiniteMeasure (ν.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hfin_seq : ∀ m, IsFiniteMeasure ((νSeq m).restrict Ω) := fun m ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hνSeq m⟩
  have hφ_int : ∀ (η : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure η → Integrable φ η :=
    fun η _ ↦ by
      obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      exact (integrable_const (max M 0)).mono' φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hM x).trans (le_max_left M 0))
  have hstep : ∀ m, ∫ x in Ω, φ x ∂(νSeq m + μ) =
      (∫ x in Ω, φ x ∂(νSeq m)) + ∫ x in Ω, φ x ∂μ := fun m ↦ by
    rw [Measure.restrict_add]
    exact integral_add_measure (hφ_int _ (hfin_seq m)) (hφ_int _ hfin_μ)
  have htarget : ∫ x in Ω, φ x ∂(ν + μ) = (∫ x in Ω, φ x ∂ν) + ∫ x in Ω, φ x ∂μ := by
    rw [Measure.restrict_add]
    exact integral_add_measure (hφ_int _ hfin_ν) (hφ_int _ hfin_μ)
  simp_rw [hstep, htarget]
  exact ((tendstoVaguelyOn_iff ..).mp hlim φ hφ).add tendsto_const_nhds

end StandardAxiomsHelpers

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxiomsWitnesses

/-! #### 2a. Witnesses and Sharpness for `trudingerWang_kHessianMeasure` -/

/-- Base-case (under standard Lean axioms) witness 1 for `trudingerWang_kHessianMeasure`: degree $k
  =
0$ on
$B_R(0) \subseteq \mathbb{R}^1$ ($R > 0$). -/
theorem exists_isTrudingerWangMeasureOp_ball_zero_deg_dim1 {R : ℝ} (hR : 0 < R) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin 1)))
      (μOp : (EuclideanSpace ℝ (Fin 1) → EReal) → Measure (EuclideanSpace ℝ (Fin 1))),
      IsTrudingerWangMeasureOp 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) μOp ∧
        0 < μOp 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) :=
  exists_isTrudingerWangMeasureOp_ball_zero_degree (N := 1) 0 hR

/-- Base-case (under standard Lean axioms) witness 2 for `trudingerWang_kHessianMeasure`: degree $k
  =
0$ on
$B_R(0) \subseteq \mathbb{R}^2$ ($R > 0$). -/
theorem exists_isTrudingerWangMeasureOp_ball_zero_deg_dim2 {R : ℝ} (hR : 0 < R) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin 2)))
      (μOp : (EuclideanSpace ℝ (Fin 2) → EReal) → Measure (EuclideanSpace ℝ (Fin 2))),
      IsTrudingerWangMeasureOp 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) μOp ∧
        0 < μOp 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :=
  exists_isTrudingerWangMeasureOp_ball_zero_degree (N := 2) 0 hR

/-- Under standard Lean axioms, non-tautology witness: for $1 \le k \le N$ and $R > 0$, neither
the zero operator
nor the constant Lebesgue operator is a Trudinger–Wang $k$-Hessian measure operator on $B_R(0)$.
-/
theorem not_isTrudingerWangMeasureOp_zero_and_volume_ball {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {R : ℝ} (hR : 0 < R) :
    ¬ IsTrudingerWangMeasureOp k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) (fun _ ↦ 0) ∧
      ¬ IsTrudingerWangMeasureOp k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
        (fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin N)))) :=
  ⟨not_isTrudingerWangMeasureOp_zero hkN 0 hR,
    not_isTrudingerWangMeasureOp_volume_of_one_le hk1 hkN 0 hR⟩

/-- Under standard Lean axioms, degeneracy above dimension: when $N < k$, $F_k[w] \equiv 0$, so
the trivial zero
operator satisfies `IsTrudingerWangMeasureOp k Ω (fun _ ↦ 0)`. -/
theorem isTrudingerWangMeasureOp_zero_of_gt_dim {N k : ℕ} (hk : N < k)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsTrudingerWangMeasureOp k Ω (fun _ ↦ (0 : Measure (EuclideanSpace ℝ (Fin N)))) := by
  rw [isTrudingerWangMeasureOp_iff]
  refine ⟨fun _ _ _ _ _ ↦ by simp, fun _ w _ _ _ ↦ ?_,
    fun _ _ _ _ _ _ ↦ tendstoVaguelyOn_const Ω 0⟩
  have hzero : (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (kHessianOp k w x)) = 0 :=
    funext fun x ↦ by simp [kHessianOp_def, elemSymmMatrix_of_gt hk]
  rw [hzero, withDensity_zero, Measure.restrict_zero]

/-- Sharpness (under standard Lean axioms) counterexample for `trudingerWang_kHessianMeasure`
(necessity of $k \le N$):
on $B_1(0) \subseteq \mathbb{R}^1$, dropping $k \le N$ to $k = 2 > 1$ collapses
`IsTrudingerWangMeasureOp` to accept the trivial zero operator, whereas at $k = 1 \le 1$ it is
rejected. -/
theorem trudingerWang_kHessianMeasure_sharpness_gt_dim :
    IsTrudingerWangMeasureOp 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (fun _ ↦ 0) ∧
      ¬ IsTrudingerWangMeasureOp 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (fun _ ↦ 0) :=
  ⟨isTrudingerWangMeasureOp_zero_of_gt_dim (by decide) _,
    not_isTrudingerWangMeasureOp_zero le_rfl 0 one_pos⟩

/-! #### 2b. Witnesses and Sharpness for `labutin_phucVerbitsky_kHessianWolffBound` -/

/-- Base-case (under standard Lean axioms) witness 1 for `labutin_phucVerbitsky_kHessianWolffBound`:
$u \equiv 0$,
$\mu = 0$ on $B_R(0) \subseteq \mathbb{R}^N$ ($1 \le k \le N$, $R > 0$) satisfies the Wolff bound
with $K = 1$. -/
theorem zero_dirichletSol_le_truncatedWolffPotential_ball {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {R : ℝ} (hR : 0 < R)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) μOp) :
    IsKHessianDirichletSol k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) μOp 0 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (0 : EReal) ≤
          ((ENNReal.ofReal (1 : ℝ) *
            TauCeti.truncatedWolffPotential
              ((0 : Measure (EuclideanSpace ℝ (Fin N))).restrict
                (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R))
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
              (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) x : ℝ≥0∞) :
            EReal) :=
  ⟨isKHessianDirichletSol_zero hk1 hkN ⟨0, Metric.mem_ball_self hR⟩ hTW,
    fun _ _ ↦ EReal.coe_ennreal_nonneg _⟩

/-- Base-case (under standard Lean axioms) witness 2a for
  `labutin_phucVerbitsky_kHessianWolffBound`:
radial torsion
in dimension $N = 2$, $k = 1$. -/
theorem radialTorsion_le_truncatedWolffPotential_dim2 :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (R : ℝ), 0 < R →
        ContinuousNearBoundaryZero (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
          (radialTorsion R) ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          radialTorsion R x ≤
            ((ENNReal.ofReal K₀ * TauCeti.truncatedWolffPotential
              ((volume.withDensity fun _ ↦
                ENNReal.ofReal ((2 : ℝ) ^ 1 * (Nat.choose 2 1 : ℝ))).restrict
                (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
              (2 * (1 : ℝ) / ((1 : ℝ) + 1)) ((1 : ℝ) + 1) (2 : ℝ)
              (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) x : ℝ≥0∞) :
              EReal) := by
  obtain ⟨K₀, hK₀, hbound⟩ :=
    radialTorsion_le_middle_dim_truncatedWolffPotential (N := 2) (k := 1) le_rfl rfl
  refine ⟨K₀, hK₀, fun R hR ↦ ⟨continuousNearBoundaryZero_radialTorsion (by decide) hR,
    fun x hx ↦ ?_⟩⟩
  have h1 : (2 * (1 : ℝ) / ((1 : ℝ) + 1)) = 2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 2) := by
    norm_num
  have h2 : ((1 : ℝ) + 1) = (((2 : ℕ) : ℝ) + 2) / 2 := by norm_num
  rw [h1, h2]; exact hbound R hR x hx

/-- Base-case (under standard Lean axioms) witness 2b for
  `labutin_phucVerbitsky_kHessianWolffBound`:
radial torsion
in dimension $N = 4$, $k = 2$. -/
theorem radialTorsion_le_truncatedWolffPotential_dim4 :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (R : ℝ), 0 < R →
        ContinuousNearBoundaryZero (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R)
          (radialTorsion R) ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R,
          radialTorsion R x ≤
            ((ENNReal.ofReal K₀ * TauCeti.truncatedWolffPotential
              ((volume.withDensity fun _ ↦
                ENNReal.ofReal ((2 : ℝ) ^ 2 * (Nat.choose 4 2 : ℝ))).restrict
                (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R))
              (2 * (2 : ℝ) / ((2 : ℝ) + 1)) ((2 : ℝ) + 1) (4 : ℝ)
              (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R)) x : ℝ≥0∞) :
              EReal) := by
  obtain ⟨K₀, hK₀, hbound⟩ :=
    radialTorsion_le_middle_dim_truncatedWolffPotential (N := 4) (k := 2) (by decide) rfl
  refine ⟨K₀, hK₀, fun R hR ↦ ⟨continuousNearBoundaryZero_radialTorsion (by decide) hR,
    fun x hx ↦ ?_⟩⟩
  have h1 : (2 * (2 : ℝ) / ((2 : ℝ) + 1)) = 2 * ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 2) := by
    norm_num
  have h2 : ((2 : ℝ) + 1) = (((4 : ℕ) : ℝ) + 2) / 2 := by norm_num
  rw [h1, h2]; exact hbound R hR x hx

/-- Sharpness (under standard Lean axioms) counterexample for
`labutin_phucVerbitsky_kHessianWolffBound` (necessity of
`ContinuousNearBoundaryZero`): on $B_R(0) \subseteq \mathbb{R}^N$ ($1 \le k \le N$, $R > 0$),
$u \equiv 1$ solves $F_k[-u] = 0$ but fails boundary vanishing and violates the Wolff bound at $0$
for every $K \in \mathbb{R}$. -/
theorem labutin_phucVerbitsky_sharpness_no_boundary_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {R : ℝ} (hR : 0 < R) :
    let Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
    let u : EuclideanSpace ℝ (Fin N) → EReal := fun _ ↦ 1
    (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧
      (-u) ∈ PhiKSubharmonic k Ω ∧
      ¬ ContinuousNearBoundaryZero Ω u ∧
      (∀ μOp, IsTrudingerWangMeasureOp k Ω μOp →
        (μOp (-u)).restrict Ω = (0 : Measure (EuclideanSpace ℝ (Fin N))).restrict Ω) ∧
      ∀ K : ℝ, ¬ (u 0 ≤
        ((ENNReal.ofReal K *
          TauCeti.truncatedWolffPotential
            ((0 : Measure (EuclideanSpace ℝ (Fin N))).restrict Ω)
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
            (2 * Metric.diam Ω) 0 : ℝ≥0∞) : EReal)) := by
  have hN : 0 < N := by omega
  have : NeZero N := ⟨hN.ne'⟩
  dsimp only
  have hneg_eq : (-(fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : EReal))) =
      fun _ ↦ ((-1 : ℝ) : EReal) := funext fun _ ↦ rfl
  have hneg_phi : (-(fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : EReal))) ∈
      PhiKSubharmonic k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
    rw [hneg_eq, mem_phiKSubharmonic_iff]
    exact ⟨isKSubharmonicOn_const hkN (-1), 0, Metric.mem_ball_self hR, EReal.coe_ne_bot _⟩
  refine ⟨fun _ _ ↦ zero_le_one, hneg_phi, ?_, ?_, ?_⟩
  · intro hbdry
    rcases (continuousNearBoundaryZero_iff _ _).mp hbdry with ⟨_, _, _, _, _, hzero⟩
    let y : EuclideanSpace ℝ (Fin N) := R • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
    have hy : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) hR.ne', Metric.mem_sphere, dist_zero_right]
      simp [y, norm_smul, abs_of_pos hR]
    exact one_ne_zero (hzero y hy)
  · intro μOp hTW
    rw [hTW.classical_consistent (w := fun _ ↦ (-1 : ℝ)) hneg_phi contDiffOn_const
      (fun _ _ ↦ rfl),
      show (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (kHessianOp k (fun _ ↦ (-1 : ℝ)) x)) =
        0 from funext fun x ↦ by simp [kHessianOp_const hk1],
      withDensity_zero]
  · intro K hle
    have hp : (1 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]
    rw [Measure.restrict_zero, TauCeti.truncatedWolffPotential_zero _ hp, mul_zero] at hle
    exact not_lt_of_ge hle zero_lt_one

/-! #### 2c. Witnesses and Sharpness for `phucVerbitsky_kHessianComparison` -/

/-- Base-case (under standard Lean axioms) witness 1 for `phucVerbitsky_kHessianComparison`: $\mu =
\nu = 0, u = 0$
yields $w = 0$. -/
theorem exists_kHessianDirichletSol_add_zero_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Ω.Nonempty)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) :
    ∃ w, IsKHessianDirichletSol k Ω μOp (0 + 0) w ∧ ∀ x ∈ Ω, (0 : EReal) ≤ w x :=
  ⟨0, by simpa only [add_zero] using isKHessianDirichletSol_zero hk1 hkN hΩ hTW,
    fun _ _ ↦ le_rfl⟩

/-- Base-case (under standard Lean axioms) witness 2 for `phucVerbitsky_kHessianComparison`: $\nu =
0$ yields $w = u$.
-/
theorem exists_kHessianDirichletSol_add_zero_right {N k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKHessianDirichletSol k Ω μOp μ u) :
    ∃ w, IsKHessianDirichletSol k Ω μOp (μ + 0) w ∧ ∀ x ∈ Ω, u x ≤ w x :=
  ⟨u, by simpa only [add_zero] using hu, fun _ _ ↦ le_rfl⟩

/-- Sharpness (under standard Lean axioms) counterexample for `phucVerbitsky_kHessianComparison`
(necessity of finite
barrier-dominated $\nu$): on $B_R(0) \subseteq \mathbb{R}^N$ ($R > 0$), no Dirichlet solution
exists for $\mu + \infty \cdot \delta_0$. -/
theorem not_exists_kHessianDirichletSol_add_top_dirac {N k : ℕ} {R : ℝ} (hR : 0 < R)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) μOp)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    ¬ ∃ w, IsKHessianDirichletSol k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) μOp
      (μ + (⊤ : ℝ≥0∞) • Measure.dirac 0) w := by
  rintro ⟨w, hw⟩
  rcases (isKHessianDirichletSol_iff ..).mp hw with ⟨_, hw_phi, _, hw_eq⟩
  have hzero_lt : (μOp (-w)).restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) {0} < ⊤ := by
    rw [Measure.restrict_apply (measurableSet_singleton 0),
      inter_eq_left.mpr (singleton_subset_iff.mpr (Metric.mem_ball_self hR))]
    exact hTW.measure_compact_lt_top hw_phi isCompact_singleton
      (singleton_subset_iff.mpr (Metric.mem_ball_self hR))
  have hzero_top : (μ + (⊤ : ℝ≥0∞) • Measure.dirac 0).restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) {0} = ⊤ := by
    rw [Measure.restrict_apply (measurableSet_singleton 0),
      inter_eq_left.mpr (singleton_subset_iff.mpr (Metric.mem_ball_self hR)),
      FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' 0 (measurableSet_singleton 0),
      indicator_of_mem (mem_singleton 0), Pi.one_apply, mul_one, add_top]
  rw [hw_eq, hzero_top] at hzero_lt
  exact lt_irrefl ⊤ hzero_lt

/-! #### 2d. Witnesses and Sharpness for `trudingerWang_boundaryCollarContinuity` -/

/-- Base-case (under standard Lean axioms) witness 1 for `trudingerWang_boundaryCollarContinuity`:
the constant zero
sequence. -/
theorem continuousNearBoundaryZero_monotoneEnvelopeOn_zero {N : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω (fun _ ↦ 0)) := by
  have heq : monotoneEnvelopeOn Ω (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N) → EReal)) = 0 := by
    ext x; by_cases hx : x ∈ Ω
    · simp [monotoneEnvelopeOn_of_mem hx]
    · simp [monotoneEnvelopeOn_of_notMem hx]
  rw [heq]; exact continuousNearBoundaryZero_zero Ω

/-- Base-case (under standard Lean axioms) witness 2a for `trudingerWang_boundaryCollarContinuity`:
on an open set
$\Omega$, any constant sequence of a function satisfying `ContinuousNearBoundaryZero`. -/
theorem continuousNearBoundaryZero_monotoneEnvelopeOn_const {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : ContinuousNearBoundaryZero Ω u) :
    ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω (fun _ ↦ u)) := by
  rcases (continuousNearBoundaryZero_iff _ _).mp hu with ⟨_, _, _, _, _, hzero⟩
  have heq : EqOn (monotoneEnvelopeOn Ω (fun _ ↦ u)) u (closure Ω) := fun x hx ↦
    (eqOn_monotoneEnvelopeOn_iSup_closure hΩ (fun _ ↦ hzero) hx).trans ciSup_const
  exact (continuousNearBoundaryZero_congr_closure heq).mpr hu

/-- Base-case (under standard Lean axioms) witness 2b for `trudingerWang_boundaryCollarContinuity`:
constant radial
torsion sequence on $B_R(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $R > 0$). -/
theorem continuousNearBoundaryZero_monotoneEnvelopeOn_radialTorsion {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) :
    ContinuousNearBoundaryZero (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (monotoneEnvelopeOn (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
        (fun _ ↦ radialTorsion R)) :=
  continuousNearBoundaryZero_monotoneEnvelopeOn_const Metric.isOpen_ball
    (continuousNearBoundaryZero_radialTorsion hN hR)

/-- Sharpness (under standard Lean axioms) counterexample for
`trudingerWang_boundaryCollarContinuity` (necessity of
pointwise finiteness $\sup_m u_m(x_0) < +\infty$ and dominating measure $\bar{\nu}$): on
$B_R(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $R > 0$), $u_m(x) = m \cdot \max(0, R^2 - \|x\|^2)$
satisfies `ContinuousNearBoundaryZero` for every $m$, yet its monotone envelope blows up to
$+\infty$ everywhere in $B_R(0)$ and fails `ContinuousNearBoundaryZero`. -/
theorem not_continuousNearBoundaryZero_monotoneEnvelopeOn_mul_radialTorsion {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) :
    let Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
    let uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal :=
      fun m x ↦ (((m : ℝ) * radialTorsionReal R x : ℝ) : EReal)
    (∀ m, ContinuousNearBoundaryZero Ω (uSeq m)) ∧
      (∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) ∧
      (∀ x ∈ Ω, (⨆ m, uSeq m x) = ⊤) ∧
      ¬ ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω uSeq) := by
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨hN_pos.ne'⟩
  dsimp only
  have hcont : ∀ m : ℕ, ContinuousNearBoundaryZero (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (fun x ↦ (((m : ℝ) * radialTorsionReal R x : ℝ) : EReal)) := fun m ↦ by
    rw [continuousNearBoundaryZero_iff]
    refine ⟨Set.univ, isOpen_univ, subset_univ _,
      fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      (EReal.continuous_coe_iff.mpr
        (continuous_const.mul (continuous_radialTorsionReal R))).continuousOn, fun x hx ↦ ?_⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) hR.ne', Metric.mem_sphere, dist_zero_right]
      at hx
    simp [radialTorsionReal_def, hx]
  have hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      (((m : ℝ) * radialTorsionReal R x : ℝ) : EReal) ≤
        (((n : ℝ) * radialTorsionReal R x : ℝ) : EReal) := fun _ _ hmn x _ ↦
    EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (radialTorsionReal_nonneg R x))
  have htop : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      (⨆ m : ℕ, (((m : ℝ) * radialTorsionReal R x : ℝ) : EReal)) = ⊤ := fun x hx ↦ by
    have hnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hpos : 0 < radialTorsionReal R x := by
      rw [radialTorsionReal_def]
      exact lt_max_of_lt_right (by nlinarith [norm_nonneg x])
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    cases a with
    | bot => exact bot_le
    | top => exact absurd ha (lt_irrefl ⊤)
    | coe r =>
      obtain ⟨m, hm⟩ := exists_nat_gt (r / radialTorsionReal R x)
      exact (EReal.coe_le_coe_iff.mpr ((div_lt_iff₀ hpos).mp hm).le).trans
        (le_iSup (fun l : ℕ ↦ (((l : ℝ) * radialTorsionReal R x : ℝ) : EReal)) m)
  refine ⟨hcont, hmono, htop, fun hbdry ↦ ?_⟩
  rcases (continuousNearBoundaryZero_iff _ _).mp hbdry with ⟨V, hVo, hfr, hfin, _, _⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN_pos⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin N) := R • e₀
  have hy_fr : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) hR.ne', Metric.mem_sphere, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR, he₀, mul_one]
  obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hVo y (hfr hy_fr)
  set ε : ℝ := min (R / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hR) (half_pos hδ)
  have hε_lt_R : ε < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hε_lt_δ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let x : EuclideanSpace ℝ (Fin N) := (R - ε) • e₀
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hε_lt_R), he₀, mul_one]; linarith
  have hx_V : x ∈ V := hBδ <| by
    rw [Metric.mem_ball, dist_eq_norm, show x - y = (-ε) • e₀ by
      dsimp only [x, y]; rw [← sub_smul]; congr 1; ring,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, he₀, mul_one]
    exact hε_lt_δ
  have hnot_top := (hfin x ⟨hx_V, subset_closure hx_ball⟩).2
  rw [monotoneEnvelopeOn_of_mem hx_ball, htop x hx_ball] at hnot_top
  exact hnot_top rfl

end StandardAxiomsWitnesses

end TauCeti.PDE

end
