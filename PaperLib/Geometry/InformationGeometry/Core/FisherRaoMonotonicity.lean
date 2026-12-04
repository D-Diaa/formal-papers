module

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fisher–Rao Information Metric, Bartlett Identities, and Chentsov Monotonicity

Core information-geometric properties of the Fisher–Rao metric and Amari–Chentsov statistical
skewness tensor on parametric statistical models, built directly on the canonical score-operator,
Fisher-information, and exponential-family APIs in `InformationTheory`.

## Main declarations

- `Geometry.StatisticalManifold.fisherBilin_eq_covariance`,
  `Geometry.StatisticalManifold.fisherMatrix_eq_covariance`,
  `Geometry.StatisticalManifold.bartlett_second_deriv_identity_finite`, and
  `Geometry.StatisticalManifold.bartlett_second_deriv_identity_exponentialFamily`: score covariance
  identifications and Bartlett second-derivative identities.
- `Geometry.StatisticalManifold.fisherBilin_comp_le`,
  `Geometry.StatisticalManifold.posSemidef_fisherMatrix_sub_comp`,
  `Geometry.StatisticalManifold.fisherBilin_map_loss`,
  `Geometry.StatisticalManifold.fisherBilin_map_le`,
  `Geometry.StatisticalManifold.fisherBilin_map_eq_iff`, and
  `Geometry.StatisticalManifold.fisherRaoMetric_chentsov_markovMonotone`: Chentsov
  Markov-morphism monotonicity, Loewner-order contraction, exact Rao–Blackwell loss identity, and
  almost-everywhere sufficiency equality characterization.
- `Geometry.StatisticalManifold.amariChentsovSkewness`: Amari–Chentsov statistical skewness
  $3$-tensor with full symmetry, multi-slot homogeneity, `Integrable`-guarded multilinearity,
  finite-space and `MemLp 3` integrability bridges, and non-zero skewed exponential-family witness
  `Geometry.StatisticalManifold.exists_amariChentsovSkewness_ne_zero`.
- `Geometry.StatisticalManifold.exists_fisherRaoMetric_chentsov_strict_contraction`:
  non-degenerate strict contraction witness on a `Bool` exponential family.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

namespace Geometry.StatisticalManifold

section FisherRaoChentsov

variable {Ω 𝒴 𝒵 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_score_comp_le_of_hasDQMScoreAt {P₁ : ℝ → Measure Ω} {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (hP0 : P₁ 0 = P₀) {u : Lp ℝ 2 P₀}
    (hP : MeasureTheory.HasDQMScoreAt P₁ P₀ u)
    {κ : Kernel Ω 𝒴} [IsMarkovKernel κ] {v : Lp ℝ 2 (κ ∘ₘ P₀)}
    (hQ : MeasureTheory.HasDQMScoreAt (fun t ↦ κ ∘ₘ P₁ t) (κ ∘ₘ P₀) v) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  subst hP0
  have hP' : InformationTheory.HasScoreAt P₁ 0 u :=
    InformationTheory.hasScoreAt_iff_hasDQMScoreAt.mpr (by simpa only [zero_add] using hP)
  have hQ' : InformationTheory.HasScoreAt (fun t ↦ κ ∘ₘ P₁ t) 0 v :=
    InformationTheory.hasScoreAt_iff_hasDQMScoreAt.mpr (by simpa only [zero_add] using hQ)
  exact hP'.norm_score_comp_le hQ'

private theorem norm_sq_eq_add_norm_sq_map_of_hasDQMScoreAt {P₁ : ℝ → Measure Ω} {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (hP0 : P₁ 0 = P₀) {u : Lp ℝ 2 P₀}
    (hP : MeasureTheory.HasDQMScoreAt P₁ P₀ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 (P₀.map T)}
    (hQ : MeasureTheory.HasDQMScoreAt (fun t ↦ (P₁ t).map T) (P₀.map T) v) :
    ‖u‖ ^ 2 = ‖v‖ ^ 2 + ‖u - Lp.compMeasurePreserving T ⟨hT, rfl⟩ v‖ ^ 2 := by
  subst hP0
  have hP' : InformationTheory.HasScoreAt P₁ 0 u :=
    InformationTheory.hasScoreAt_iff_hasDQMScoreAt.mpr (by simpa only [zero_add] using hP)
  have hQ' : InformationTheory.HasScoreAt (fun t ↦ (P₁ t).map T) 0 v :=
    InformationTheory.hasScoreAt_iff_hasDQMScoreAt.mpr (by simpa only [zero_add] using hQ)
  exact hP'.norm_sq_eq_add_norm_sq_map hT hQ'

private theorem norm_sq_map_eq_iff_of_hasDQMScoreAt {P₁ : ℝ → Measure Ω} {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (hP0 : P₁ 0 = P₀) {u : Lp ℝ 2 P₀}
    (hP : MeasureTheory.HasDQMScoreAt P₁ P₀ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 (P₀.map T)}
    (hQ : MeasureTheory.HasDQMScoreAt (fun t ↦ (P₁ t).map T) (P₀.map T) v) :
    ‖v‖ ^ 2 = ‖u‖ ^ 2 ↔ (u : Ω → ℝ) =ᵐ[P₀] fun x ↦ v (T x) := by
  subst hP0
  have hP' : InformationTheory.HasScoreAt P₁ 0 u :=
    InformationTheory.hasScoreAt_iff_hasDQMScoreAt.mpr (by simpa only [zero_add] using hP)
  have hQ' : InformationTheory.HasScoreAt (fun t ↦ (P₁ t).map T) 0 v :=
    InformationTheory.hasScoreAt_iff_hasDQMScoreAt.mpr (by simpa only [zero_add] using hQ)
  have hiff := hP'.fisherInfo_map_eq_iff hT hQ'
  rwa [hQ'.fisherInfo_eq, hP'.fisherInfo_eq,
    ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at hiff

/-- The multivariate Fisher–Rao bilinear form equals the score covariance under `P θ`. -/
theorem fisherBilin_eq_covariance {P : E → Measure Ω} {θ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (hS : InformationTheory.HasLinearScoreOpAt P θ S) (v w : E) :
    InformationTheory.fisherBilin S v w = cov[S v, S w; P θ] := by
  have : IsProbabilityMeasure (P θ) := hS.isProbabilityMeasure
  rw [InformationTheory.fisherBilin_apply_eq_integral,
    covariance_eq_sub (Lp.memLp (S v)) (Lp.memLp (S w)),
    hS.integral_eq_zero v, hS.integral_eq_zero w, zero_mul, sub_zero]; rfl

/-- Coordinate Fisher information matrix entries equal the score covariances. -/
theorem fisherMatrix_eq_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hS : InformationTheory.HasLinearScoreOpAt P θ S) (i j : ι) :
    InformationTheory.fisherMatrix S i j =
      cov[S (Pi.single i 1), S (Pi.single j 1); P θ] := by
  have hbil := fisherBilin_eq_covariance hS (Pi.single i 1) (Pi.single j 1)
  rwa [InformationTheory.fisherBilin_apply, ← InformationTheory.fisherMatrix_apply] at hbil

/-- **Bartlett's second-derivative score identity** on any finite-state smooth parametric model:
`E_θ[(∂_v ℓ)(∂_w ℓ)] = -E_θ[∂_v ∂_w ℓ]`. -/
theorem bartlett_second_deriv_identity_finite {A : Type*} [Fintype A]
    {p : E → A → ℝ} {θ : E} (hp_pos : ∀ᶠ η in 𝓝 θ, ∀ x : A, 0 < p η x)
    (hp_sum : ∀ᶠ η in 𝓝 θ, ∑ x : A, p η x = 1)
    (hp_c2 : ∀ x : A, ContDiffAt ℝ 2 (fun η ↦ p η x) θ) (v w : E) :
    ∑ x : A, p θ x *
        (fderiv ℝ (fun η ↦ Real.log (p η x)) θ v * fderiv ℝ (fun η ↦ Real.log (p η x)) θ w) =
      -∑ x : A, p θ x *
        fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w) θ v := by
  have hlog_mul (η : E) (x : A) (hpos : 0 < p η x) (hd : DifferentiableAt ℝ (fun ζ ↦ p ζ x) η)
      (u : E) : p η x * fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η u = fderiv ℝ (fun ζ ↦ p ζ x) η u := by
    have hlogd : HasFDerivAt (fun ζ ↦ Real.log (p ζ x))
        ((p η x)⁻¹ • fderiv ℝ (fun ζ ↦ p ζ x) η) η := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt η hd.hasFDerivAt
    rw [hlogd.fderiv, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  have hlog_c2 (x : A) : ContDiffAt ℝ 2 (fun η ↦ Real.log (p η x)) θ := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_log.mpr (hp_pos.self_of_nhds x).ne').comp θ (hp_c2 x)
  have hdiff_all : ∀ᶠ η in 𝓝 θ, ∀ x : A, DifferentiableAt ℝ (fun ζ ↦ p ζ x) η :=
    Filter.eventually_all.mpr fun x ↦
      ((hp_c2 x).eventually (by norm_num)).mono fun η hη ↦ hη.differentiableAt (by norm_num)
  have hsum_zero : ∀ᶠ η in 𝓝 θ,
      ∑ x : A, p η x * fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w = 0 := by
    filter_upwards [hp_pos, hdiff_all, eventually_eventually_nhds.mpr hp_sum] with η hηpos hηd hηsum
    calc ∑ x : A, p η x * fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w
        = ∑ x : A, fderiv ℝ (fun ζ ↦ p ζ x) η w :=
          Finset.sum_congr rfl fun x _ ↦ hlog_mul η x (hηpos x) (hηd x) w
      _ = fderiv ℝ (fun ζ ↦ ∑ x : A, p ζ x) η w := by
          rw [fderiv_fun_sum fun x _ ↦ hηd x, sum_apply]
      _ = 0 := by rw [((hasFDerivAt_const (1 : ℝ) η).congr_of_eventuallyEq hηsum).fderiv]; rfl
  have hterm_d (x : A) : HasFDerivAt
      (fun η ↦ p η x * fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w)
      (p θ x • fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w) θ +
        (fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) θ w) • fderiv ℝ (fun η ↦ p η x) θ) θ := by
    have hdl : DifferentiableAt ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w) θ :=
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp θ
        (((hlog_c2 x).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt).differentiableAt
    exact ((hp_c2 x).differentiableAt (by norm_num)).hasFDerivAt.mul hdl.hasFDerivAt
  have heq_v := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) <|
    (HasFDerivAt.fun_sum fun x _ ↦ hterm_d x).unique
      ((hasFDerivAt_const (0 : ℝ) θ).congr_of_eventuallyEq hsum_zero)
  simp only [sum_apply, add_apply, smul_apply, zero_apply, smul_eq_mul] at heq_v
  have hsplit :
      (∑ x : A, p θ x * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (p ζ x)) η w) θ v) +
        ∑ x : A, p θ x *
          (fderiv ℝ (fun η ↦ Real.log (p η x)) θ v * fderiv ℝ (fun η ↦ Real.log (p η x)) θ w) =
        0 := by
    rw [← Finset.sum_add_distrib]; convert heq_v using 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← hlog_mul θ x (hp_pos.self_of_nhds x) ((hp_c2 x).differentiableAt (by norm_num)) v]; ring
  linarith

/-- **Bartlett identity for exponential families**: Fisher information equals score variance and
the second derivative of the cumulant-generating (log-partition) function. -/
theorem bartlett_second_deriv_identity_exponentialFamily {μ : Measure Ω} [NeZero μ] {X : Ω → ℝ}
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (InformationTheory.fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal =
        Var[X; μ.tilted (θ₀ * X ·)] ∧
      (InformationTheory.fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal =
        iteratedDeriv 2 (ProbabilityTheory.cgf X μ) θ₀ :=
  ⟨InformationTheory.toReal_fisherInfo_tilted_mul_eq_variance hθ₀,
    InformationTheory.toReal_fisherInfo_tilted_mul_eq_iteratedDeriv_two_cgf hθ₀⟩

/-- **Chentsov Markov-kernel contraction** for the multivariate Fisher–Rao quadratic form. -/
theorem fisherBilin_comp_le {P : E → Measure Ω} {θ : E}
    {S_P : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : InformationTheory.HasLinearScoreOpAt P θ S_P)
    {κ : Kernel Ω 𝒴} [IsMarkovKernel κ]
    {S_Q : E →L[ℝ] Lp ℝ 2 (κ ∘ₘ P θ)}
    (hQ : InformationTheory.HasLinearScoreOpAt (fun η ↦ κ ∘ₘ P η) θ S_Q) (v : E) :
    InformationTheory.fisherBilin S_Q v v ≤ InformationTheory.fisherBilin S_P v v := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have : IsProbabilityMeasure (κ ∘ₘ P θ) := hQ.isProbabilityMeasure
  rw [InformationTheory.fisherBilin_self_eq_norm_sq, InformationTheory.fisherBilin_self_eq_norm_sq]
  exact norm_score_comp_le_of_hasDQMScoreAt
    (by simp only [zero_smul, add_zero] : P (θ + (0 : ℝ) • v) = P θ)
    (InformationTheory.hasLinearScoreOpAt_iff.mp hP v).hasDQMScoreAt
    (InformationTheory.hasLinearScoreOpAt_iff.mp hQ v).hasDQMScoreAt

/-- **Loewner-order Chentsov monotonicity** for the coordinate Fisher information matrix. -/
theorem posSemidef_fisherMatrix_sub_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S_P : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : InformationTheory.HasLinearScoreOpAt P θ S_P)
    {κ : Kernel Ω 𝒴} [IsMarkovKernel κ]
    {S_Q : (ι → ℝ) →L[ℝ] Lp ℝ 2 (κ ∘ₘ P θ)}
    (hQ : InformationTheory.HasLinearScoreOpAt (fun η ↦ κ ∘ₘ P η) θ S_Q) :
    (InformationTheory.fisherMatrix S_P - InformationTheory.fisherMatrix S_Q).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(InformationTheory.isHermitian_fisherMatrix S_P).sub
      (InformationTheory.isHermitian_fisherMatrix S_Q), fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    InformationTheory.dotProduct_mulVec_fisherMatrix]
  exact sub_nonneg.mpr (fisherBilin_comp_le hP hQ v)

/-- **Exact Rao–Blackwell Fisher–Rao loss identity** under a measurable statistic `T : Ω → 𝒴`. -/
theorem fisherBilin_map_loss {P : E → Measure Ω} {θ : E}
    {S_P : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : InformationTheory.HasLinearScoreOpAt P θ S_P)
    {T : Ω → 𝒴} (hT : Measurable T)
    {S_Q : E →L[ℝ] Lp ℝ 2 ((P θ).map T)}
    (hQ : InformationTheory.HasLinearScoreOpAt (fun η ↦ (P η).map T) θ S_Q) (v : E) :
    InformationTheory.fisherBilin S_P v v =
      InformationTheory.fisherBilin S_Q v v +
        ‖S_P v - Lp.compMeasurePreserving T ⟨hT, rfl⟩ (S_Q v)‖ ^ 2 := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have : IsProbabilityMeasure ((P θ).map T) := hQ.isProbabilityMeasure
  rw [InformationTheory.fisherBilin_self_eq_norm_sq, InformationTheory.fisherBilin_self_eq_norm_sq]
  exact norm_sq_eq_add_norm_sq_map_of_hasDQMScoreAt
    (by simp only [zero_smul, add_zero] : P (θ + (0 : ℝ) • v) = P θ)
    (InformationTheory.hasLinearScoreOpAt_iff.mp hP v).hasDQMScoreAt hT
    (InformationTheory.hasLinearScoreOpAt_iff.mp hQ v).hasDQMScoreAt

/-- **Pushforward contraction** of the multivariate Fisher–Rao quadratic form under a measurable
statistic `T : Ω → 𝒴`. -/
theorem fisherBilin_map_le {P : E → Measure Ω} {θ : E}
    {S_P : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : InformationTheory.HasLinearScoreOpAt P θ S_P)
    {T : Ω → 𝒴} (hT : Measurable T)
    {S_Q : E →L[ℝ] Lp ℝ 2 ((P θ).map T)}
    (hQ : InformationTheory.HasLinearScoreOpAt (fun η ↦ (P η).map T) θ S_Q) (v : E) :
    InformationTheory.fisherBilin S_Q v v ≤ InformationTheory.fisherBilin S_P v v := by
  linarith [fisherBilin_map_loss hP hT hQ v,
    sq_nonneg ‖S_P v - Lp.compMeasurePreserving T ⟨hT, rfl⟩ (S_Q v)‖]

/-- **Sufficiency equality characterization** for the multivariate Fisher–Rao metric under `T`. -/
theorem fisherBilin_map_eq_iff {P : E → Measure Ω} {θ : E}
    {S_P : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : InformationTheory.HasLinearScoreOpAt P θ S_P)
    {T : Ω → 𝒴} (hT : Measurable T)
    {S_Q : E →L[ℝ] Lp ℝ 2 ((P θ).map T)}
    (hQ : InformationTheory.HasLinearScoreOpAt (fun η ↦ (P η).map T) θ S_Q) :
    (∀ v : E, InformationTheory.fisherBilin S_Q v v = InformationTheory.fisherBilin S_P v v) ↔
      ∀ v : E, (S_P v : Ω → ℝ) =ᵐ[P θ] fun x ↦ (S_Q v) (T x) := by
  refine forall_congr' fun v ↦ ?_
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have : IsProbabilityMeasure ((P θ).map T) := hQ.isProbabilityMeasure
  rw [InformationTheory.fisherBilin_self_eq_norm_sq, InformationTheory.fisherBilin_self_eq_norm_sq]
  exact norm_sq_map_eq_iff_of_hasDQMScoreAt
    (by simp only [zero_smul, add_zero] : P (θ + (0 : ℝ) • v) = P θ)
    (InformationTheory.hasLinearScoreOpAt_iff.mp hP v).hasDQMScoreAt hT
    (InformationTheory.hasLinearScoreOpAt_iff.mp hQ v).hasDQMScoreAt

/-- **Chentsov's Markov-morphism monotonicity theorem for the Fisher–Rao metric**:
score covariance identification, Markov-kernel contraction, pushforward contraction, and exact
sufficiency characterization of equality. -/
theorem fisherRaoMetric_chentsov_markovMonotone {P : E → Measure Ω} {θ : E}
    {S_P : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : InformationTheory.HasLinearScoreOpAt P θ S_P)
    {κ : Kernel Ω 𝒴} [IsMarkovKernel κ]
    {S_K : E →L[ℝ] Lp ℝ 2 (κ ∘ₘ P θ)}
    (hK : InformationTheory.HasLinearScoreOpAt (fun η ↦ κ ∘ₘ P η) θ S_K)
    {T : Ω → 𝒵} (hT : Measurable T)
    {S_T : E →L[ℝ] Lp ℝ 2 ((P θ).map T)}
    (hT_score : InformationTheory.HasLinearScoreOpAt (fun η ↦ (P η).map T) θ S_T) :
    (∀ v w : E, InformationTheory.fisherBilin S_P v w = cov[S_P v, S_P w; P θ]) ∧
      (∀ v : E, InformationTheory.fisherBilin S_K v v ≤ InformationTheory.fisherBilin S_P v v) ∧
      (∀ v : E, InformationTheory.fisherBilin S_T v v ≤ InformationTheory.fisherBilin S_P v v) ∧
      ((∀ v : E, InformationTheory.fisherBilin S_T v v = InformationTheory.fisherBilin S_P v v) ↔
        ∀ v : E, (S_P v : Ω → ℝ) =ᵐ[P θ] fun x ↦ (S_T v) (T x)) :=
  ⟨fisherBilin_eq_covariance hP, fisherBilin_comp_le hP hK, fisherBilin_map_le hP hT hT_score,
    fisherBilin_map_eq_iff hP hT hT_score⟩

end FisherRaoChentsov

section StatisticalSkewness

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Amari–Chentsov statistical skewness $3$-tensor `T(u, v, w) = ∫ (S u)(S v)(S w) dμ`. -/
def amariChentsovSkewness (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ) (u v w : E) : ℝ :=
  ∫ x, (S u) x * (S v) x * (S w) x ∂μ

/-- Definitional integral formula for `amariChentsovSkewness`. -/
theorem amariChentsovSkewness_def (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ) (u v w : E) :
    amariChentsovSkewness μ S u v w = ∫ x, (S u) x * (S v) x * (S w) x ∂μ := by
  rw [amariChentsovSkewness]

/-- Symmetry of `amariChentsovSkewness` in its first and second arguments. -/
theorem amariChentsovSkewness_swap_first_second (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    (u v w : E) : amariChentsovSkewness μ S u v w = amariChentsovSkewness μ S v u w := by
  simp only [amariChentsovSkewness_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Symmetry of `amariChentsovSkewness` in its second and third arguments. -/
theorem amariChentsovSkewness_swap_second_third (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    (u v w : E) : amariChentsovSkewness μ S u v w = amariChentsovSkewness μ S u w v := by
  simp only [amariChentsovSkewness_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Homogeneity of `amariChentsovSkewness` in its first argument. -/
theorem amariChentsovSkewness_smul_left (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    (c : ℝ) (u v w : E) :
    amariChentsovSkewness μ S (c • u) v w = c * amariChentsovSkewness μ S u v w := by
  rw [amariChentsovSkewness_def, amariChentsovSkewness_def, map_smul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (S u)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Homogeneity of `amariChentsovSkewness` in its second argument. -/
theorem amariChentsovSkewness_smul_mid (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    (c : ℝ) (u v w : E) :
    amariChentsovSkewness μ S u (c • v) w = c * amariChentsovSkewness μ S u v w := by
  rw [amariChentsovSkewness_swap_first_second, amariChentsovSkewness_smul_left,
    amariChentsovSkewness_swap_first_second]

/-- Homogeneity of `amariChentsovSkewness` in its third argument. -/
theorem amariChentsovSkewness_smul_right (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    (c : ℝ) (u v w : E) :
    amariChentsovSkewness μ S u v (c • w) = c * amariChentsovSkewness μ S u v w := by
  rw [amariChentsovSkewness_swap_second_third, amariChentsovSkewness_smul_mid,
    amariChentsovSkewness_swap_second_third]

/-- Integrability-guarded additivity of `amariChentsovSkewness` in its first argument. -/
theorem amariChentsovSkewness_add_left (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    {u₁ u₂ v w : E}
    (h₁ : Integrable (fun x ↦ (S u₁) x * (S v) x * (S w) x) μ)
    (h₂ : Integrable (fun x ↦ (S u₂) x * (S v) x * (S w) x) μ) :
    amariChentsovSkewness μ S (u₁ + u₂) v w =
      amariChentsovSkewness μ S u₁ v w + amariChentsovSkewness μ S u₂ v w := by
  rw [amariChentsovSkewness_def, amariChentsovSkewness_def, amariChentsovSkewness_def,
    map_add, ← integral_add h₁ h₂]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (S u₁) (S u₂)] with x hx
  rw [hx, Pi.add_apply]; ring

/-- Integrability-guarded additivity of `amariChentsovSkewness` in its second argument. -/
theorem amariChentsovSkewness_add_mid (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    {u v₁ v₂ w : E}
    (h₁ : Integrable (fun x ↦ (S u) x * (S v₁) x * (S w) x) μ)
    (h₂ : Integrable (fun x ↦ (S u) x * (S v₂) x * (S w) x) μ) :
    amariChentsovSkewness μ S u (v₁ + v₂) w =
      amariChentsovSkewness μ S u v₁ w + amariChentsovSkewness μ S u v₂ w := by
  rw [amariChentsovSkewness_swap_first_second,
    amariChentsovSkewness_add_left μ S
      (h₁.congr (ae_of_all _ fun _ ↦ by ring))
      (h₂.congr (ae_of_all _ fun _ ↦ by ring)),
    amariChentsovSkewness_swap_first_second μ S v₁ u w,
    amariChentsovSkewness_swap_first_second μ S v₂ u w]

/-- Integrability-guarded additivity of `amariChentsovSkewness` in its third argument. -/
theorem amariChentsovSkewness_add_right (μ : Measure Ω) (S : E →L[ℝ] Lp ℝ 2 μ)
    {u v w₁ w₂ : E}
    (h₁ : Integrable (fun x ↦ (S u) x * (S v) x * (S w₁) x) μ)
    (h₂ : Integrable (fun x ↦ (S u) x * (S v) x * (S w₂) x) μ) :
    amariChentsovSkewness μ S u v (w₁ + w₂) =
      amariChentsovSkewness μ S u v w₁ + amariChentsovSkewness μ S u v w₂ := by
  rw [amariChentsovSkewness_swap_second_third,
    amariChentsovSkewness_add_mid μ S
      (h₁.congr (ae_of_all _ fun _ ↦ by ring))
      (h₂.congr (ae_of_all _ fun _ ↦ by ring)),
    amariChentsovSkewness_swap_second_third μ S u w₁ v,
    amariChentsovSkewness_swap_second_third μ S u w₂ v]

/-- On a finite sample space with a finite measure, the triple product in `amariChentsovSkewness`
is always integrable. -/
theorem integrable_amariChentsovSkewness_of_finite [Finite Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : E →L[ℝ] Lp ℝ 2 μ) (u v w : E) :
    Integrable (fun x ↦ (S u) x * (S v) x * (S w) x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (S u) x * (S v) x * (S w) x) μ :=
    ((Lp.aestronglyMeasurable (S u)).mul (Lp.aestronglyMeasurable (S v))).mul
      (Lp.aestronglyMeasurable (S w))
  rcases isEmpty_or_nonempty Ω with hEmp | hNe
  · exact Integrable.of_bound hmeas 0 (ae_of_all _ fun x ↦ isEmptyElim x)
  · obtain ⟨C, hC⟩ := Finite.exists_le (fun x : Ω ↦ ‖(S u) x * (S v) x * (S w) x‖)
    exact Integrable.of_bound hmeas C (ae_of_all _ hC)

/-- If the three directional scores lie in `L^3(μ)`, then their triple product is integrable. -/
theorem integrable_amariChentsovSkewness_of_memLp_three {μ : Measure Ω}
    (S : E →L[ℝ] Lp ℝ 2 μ) {u v w : E}
    (hu : MemLp (S u) 3 μ) (hv : MemLp (S v) 3 μ) (hw : MemLp (S w) 3 μ) :
    Integrable (fun x ↦ (S u) x * (S v) x * (S w) x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (S u) x * (S v) x * (S w) x) μ :=
    ((Lp.aestronglyMeasurable (S u)).mul (Lp.aestronglyMeasurable (S v))).mul
      (Lp.aestronglyMeasurable (S w))
  have h3 (f : Ω → ℝ) (hf : MemLp f 3 μ) : Integrable (fun x ↦ ‖f x‖ ^ 3) μ := by
    have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h
  have hdom : Integrable (fun x ↦ ‖(S u) x‖ ^ 3 + ‖(S v) x‖ ^ 3 + ‖(S w) x‖ ^ 3) μ :=
    ((h3 _ hu).add (h3 _ hv)).add (h3 _ hw)
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  set a := ‖(S u) x‖; set b := ‖(S v) x‖; set c := ‖(S w) x‖
  have ha : 0 ≤ a := norm_nonneg _; have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  rw [norm_mul, norm_mul]
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, sq_nonneg a, sq_nonneg b, sq_nonneg c]
    · nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · rcases le_total a c with hac | hca
    · nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, sq_nonneg a, sq_nonneg b, sq_nonneg c]
    · nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- Non-degenerate witness for `amariChentsovSkewness`: an asymmetric `Bool` exponential family
with genuine linear score operator at `θ = 0` whose Amari–Chentsov skewness tensor is strictly
nonzero (`T(1, 1, 1) = 3 / 32 ≠ 0`). -/
theorem exists_amariChentsovSkewness_ne_zero :
    ∃ (P : ℝ → Measure Bool) (S_P : ℝ →L[ℝ] Lp ℝ 2 (P 0)),
      InformationTheory.HasLinearScoreOpAt P 0 S_P ∧
        amariChentsovSkewness (P 0) S_P 1 1 1 ≠ 0 := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have : NeZero μ := inferInstance
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hint_univ : ProbabilityTheory.integrableExpSet X μ = Set.univ := by
    ext θ; simp only [Set.mem_univ, iff_true, ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq]
    have hmeas : AEStronglyMeasurable (fun b : Bool ↦ Real.exp (θ * X b)) μ :=
      (measurable_of_finite _).aestronglyMeasurable
    obtain ⟨C, hC⟩ := Finite.exists_le (fun b : Bool ↦ ‖Real.exp (θ * X b)‖)
    exact Integrable.of_bound hmeas C (ae_of_all _ hC)
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
    rw [hint_univ, interior_univ]; trivial
  let P : ℝ → Measure Bool := fun θ ↦ μ.tilted (θ * X ·)
  have hP0_eq : P 0 = μ := by
    have h1 : P 0 = (μ {false, true})⁻¹ • μ := by simp [P]
    have huniv : ({false, true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
    rw [h1, huniv, hμ_univ, inv_one, one_smul]
  have hscore := InformationTheory.hasScoreAt_tilted_mul (X := X) (μ := μ) h0
  let S_P : ℝ →L[ℝ] Lp ℝ 2 (P 0) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (InformationTheory.tiltedScore X μ h0)
  have hlinP : InformationTheory.HasLinearScoreOpAt P 0 S_P :=
    InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦ by
      have hdir : InformationTheory.HasDirectionalScoreAt P 0 1
          (InformationTheory.tiltedScore X μ h0) := by
        rw [InformationTheory.hasDirectionalScoreAt_iff]
        rw [InformationTheory.hasScoreAt_iff] at hscore
        simpa only [zero_add, smul_eq_mul, mul_one] using hscore
      simpa [S_P] using hdir.smul v
  have hint_eval (f : Bool → ℝ) : ∫ b, f b ∂μ = (1 / 4 : ℝ) * f true + (3 / 4 : ℝ) * f false := by
    have hf1 : Integrable f (ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac true) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    have hf2 : Integrable f (ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac false) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    change ∫ b, f b ∂(ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac false) = _
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  set c := deriv (ProbabilityTheory.cgf X μ) 0
  have hae : (S_P 1 : Bool → ℝ) =ᵐ[P 0] fun b ↦ X b - c := by
    have h1 : S_P 1 = InformationTheory.tiltedScore X μ h0 := by
      simp only [S_P, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    rw [h1]
    exact InformationTheory.tiltedScore_ae_eq (X := X) (μ := μ) h0
  have hc_eq : c = 1 / 4 := by
    have hzero : ∫ b, (S_P 1) b ∂(P 0) = 0 := by
      have h1 : S_P 1 = InformationTheory.tiltedScore X μ h0 := by
        simp only [S_P, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      rw [h1]
      exact InformationTheory.integral_tiltedScore (X := X) (μ := μ) h0
    rw [integral_congr_ae hae, hP0_eq, hint_eval] at hzero
    simp only [X, ↓reduceIte, Bool.false_eq_true] at hzero
    linarith
  have hskew : amariChentsovSkewness (P 0) S_P 1 1 1 = 3 / 32 := by
    rw [amariChentsovSkewness_def]
    have hae3 : (fun b : Bool ↦ (S_P 1) b * (S_P 1) b * (S_P 1) b) =ᵐ[P 0]
        fun b ↦ (X b - c) * (X b - c) * (X b - c) := by
      filter_upwards [hae] with b hb; rw [hb]
    rw [integral_congr_ae hae3, hP0_eq, hint_eval, hc_eq]
    simp only [X, ↓reduceIte, Bool.false_eq_true]
    norm_num
  exact ⟨P, S_P, hlinP, by rw [hskew]; norm_num⟩

end StatisticalSkewness

/-- Non-degenerate witness for `fisherRaoMetric_chentsov_markovMonotone`: strict contraction of
Fisher information on a `Bool` exponential family when collapsing to `Unit`. -/
theorem exists_fisherRaoMetric_chentsov_strict_contraction :
    ∃ (P : ℝ → Measure Bool) (S_P : ℝ →L[ℝ] Lp ℝ 2 (P 0))
      (S_T : ℝ →L[ℝ] Lp ℝ 2 ((P 0).map (fun _ : Bool ↦ ()))),
      InformationTheory.HasLinearScoreOpAt P 0 S_P ∧
        InformationTheory.HasLinearScoreOpAt (fun θ ↦ (P θ).map (fun _ : Bool ↦ ())) 0 S_T ∧
        0 < InformationTheory.fisherBilin S_P 1 1 ∧
        InformationTheory.fisherBilin S_T 1 1 = 0 ∧
        InformationTheory.fisherBilin S_T 1 1 < InformationTheory.fisherBilin S_P 1 1 := by
  obtain ⟨μ, _, _, X, h0, _, hscore_ne, _, _⟩ :=
    InformationTheory.exists_pos_lt_top_fisherInfo_tilted_mul_bool
  let P : ℝ → Measure Bool := fun θ ↦ μ.tilted (θ * X ·)
  have hscore := InformationTheory.hasScoreAt_tilted_mul h0
  let S_P : ℝ →L[ℝ] Lp ℝ 2 (P 0) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (InformationTheory.tiltedScore X μ h0)
  have hlinP : InformationTheory.HasLinearScoreOpAt P 0 S_P :=
    InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦ by
      have hdir : InformationTheory.HasDirectionalScoreAt P 0 1
          (InformationTheory.tiltedScore X μ h0) := by
        rw [InformationTheory.hasDirectionalScoreAt_iff]
        rw [InformationTheory.hasScoreAt_iff] at hscore
        simpa only [zero_add, smul_eq_mul, mul_one] using hscore
      simpa [S_P] using hdir.smul v
  have hmap_const : ∀ᶠ θ in 𝓝 (0 : ℝ), (P θ).map (fun _ : Bool ↦ ()) = Measure.dirac () := by
    filter_upwards [hscore.eventually_nhds_isProbabilityMeasure] with θ hθ
    have : IsProbabilityMeasure (P θ) := hθ
    ext s hs; by_cases hmem : () ∈ s
    · rw [Measure.map_apply measurable_const hs,
        show (fun _ : Bool ↦ ()) ⁻¹' s = Set.univ by ext b; simp [hmem], measure_univ,
        Measure.dirac_apply' () hs, Set.indicator_of_mem hmem]; rfl
    · rw [Measure.map_apply measurable_const hs,
        show (fun _ : Bool ↦ ()) ⁻¹' s = ∅ by ext b; simp [hmem], measure_empty,
        Measure.dirac_apply' () hs, Set.indicator_of_notMem hmem]
  have hmap0 := hmap_const.self_of_nhds
  let S_T : ℝ →L[ℝ] Lp ℝ 2 ((P 0).map (fun _ : Bool ↦ ())) := 0
  have hlinT : InformationTheory.HasLinearScoreOpAt
      (fun θ ↦ (P θ).map (fun _ : Bool ↦ ())) 0 S_T :=
    InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦ by
      rw [InformationTheory.hasDirectionalScoreAt_iff]
      have hcont : ContinuousAt (fun t : ℝ ↦ (0 : ℝ) + t • v) 0 := by fun_prop
      have hconst_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          (P ((0 : ℝ) + t • v)).map (fun _ : Bool ↦ ()) = Measure.dirac () :=
        hcont.eventually (by simpa only [zero_smul, add_zero] using hmap_const)
      refine ⟨by rw [hmap0]; infer_instance,
        hconst_ev.mono fun t ht ↦ by rw [ht]; infer_instance, ?_⟩
      have hzero : (fun t : ℝ ↦ t⁻¹ ^ 2 *
          MeasureTheory.dqmRemainderSq ((P 0).map (fun _ : Bool ↦ ()))
            ((P (0 + t • v)).map (fun _ : Bool ↦ ())) t (S_T v)) =ᶠ[𝓝[≠] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds hconst_ev] with t ht
        rw [ht.trans hmap0.symm, show S_T v = 0 from rfl, MeasureTheory.dqmRemainderSq_def]
        have h0ae := Lp.coeFn_zero ℝ 2 ((P 0).map (fun _ : Bool ↦ ()))
        have h0ae2 : ((0 : Lp ℝ 2 ((P 0).map (fun _ : Bool ↦ ()))) : Unit → ℝ) =ᵐ[
            (P 0).map (fun _ : Bool ↦ ()) + (P 0).map (fun _ : Bool ↦ ())] 0 :=
          ae_iff.mpr (by rw [add_apply, ae_iff.mp h0ae, add_zero])
        rw [integral_eq_zero_of_ae (by
          filter_upwards [h0ae2] with y hy
          rw [hy, Pi.zero_apply]; simp only [mul_zero, zero_mul, sub_self, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]), mul_zero]
      exact tendsto_const_nhds.congr' hzero.symm
  have hPpos : 0 < InformationTheory.fisherBilin S_P 1 1 := by
    rw [InformationTheory.fisherBilin_self_eq_norm_sq,
      show S_P 1 = InformationTheory.tiltedScore X μ h0 by simp [S_P]]
    exact sq_pos_of_pos (norm_pos_iff.mpr hscore_ne)
  have hTzero : InformationTheory.fisherBilin S_T 1 1 = 0 := by
    rw [show S_T = 0 from rfl, InformationTheory.fisherBilin_zero]; rfl
  exact ⟨P, S_P, S_T, hlinP, hlinT, hPpos, hTzero, by linarith⟩

end Geometry.StatisticalManifold
