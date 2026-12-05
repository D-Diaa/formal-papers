module

public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import TauCeti.Analysis.MeanInequalities

/-!
# Schatten Norms, Weighted Dual Enorms, and Noncommutative Riemann–Lebesgue

Operator-norm bounds, left and right translation covariance, and $L^1$-convolution laws for
`TauCeti.IrrepModel.fourierOp`; the noncommutative Riemann–Lebesgue lemma along `Filter.cofinite`;
finite-dimensional Schatten $p$-norms `CompactHarmonic.schattenOpNorm` (`1 ≤ p ≤ ∞`) with
singular-value rank-one expansions, operator-norm domination, and the von Neumann / Schatten
Hölder trace inequality; and Peter–Weyl dimension-weighted $\ell^p(\widehat{G})$-enorms
`CompactHarmonic.schattenFamilyENorm` and tail enorms `CompactHarmonic.schattenTailENorm` with
Plancherel at $p = 2$.

## Main declarations

* `TauCeti.IrrepModel.norm_fourierOp_le`, `TauCeti.IrrepModel.enorm_fourierOp_le`,
  `TauCeti.IrrepModel.norm_fourierOp_lp_le`, `TauCeti.IrrepModel.fourierOpLp`,
  `TauCeti.IrrepModel.fourierOp_mul_left`, `TauCeti.IrrepModel.fourierOp_inv_mul_left`,
  `TauCeti.IrrepModel.fourierOp_leftTranslation`, `TauCeti.IrrepModel.fourierOp_mul_right`,
  `TauCeti.IrrepModel.fourierOp_compMeasurePreserving_mul_right`,
  `TauCeti.IrrepModel.fourierOp_convolutionL`, `TauCeti.IrrepModel.fourierOp_convolutionL_toL1`,
  `TauCeti.IrrepModel.fourierOp_convolutionCLM`: operator-norm bounds, translation covariance, and
  $L^1$-convolution anti-homomorphism identities.
* `CompactHarmonic.exists_finset_norm_fourierOp_lt`,
  `CompactHarmonic.tendsto_fourierOp_cofinite_zero`,
  `CompactHarmonic.tendsto_fourierOp_lp_cofinite_zero`,
  `CompactHarmonic.tendsto_fourierOp_irrepClass_cofinite_zero`: noncommutative Riemann–Lebesgue
  lemma.
* `CompactHarmonic.schattenOpNorm`, `CompactHarmonic.schattenOpNorm_le_finrank_rpow_mul_norm`,
  `CompactHarmonic.exists_orthonormal_eq_sum_singularValues_smul_rankOne_clm`,
  `CompactHarmonic.schattenOpNorm_sum_rankOne_orthonormal`,
  `CompactHarmonic.norm_trace_adjoint_comp_le_schattenOpNorm_mul`: finite-dimensional Schatten
  $p$-norms, singular-value rank-one expansion, and von Neumann / Schatten Hölder trace bound.
* `CompactHarmonic.schattenFamilyENorm`, `CompactHarmonic.schattenTailENorm`,
  `CompactHarmonic.schattenFamilyENorm_add_le`,
  `CompactHarmonic.schattenFamilyENorm_le_finset_add_tail`,
  `CompactHarmonic.schattenFamilyENorm_comp_left_le`,
  `CompactHarmonic.schattenFamilyENorm_comp_right_le`,
  `CompactHarmonic.schattenTailENorm_comp_left_le`,
  `CompactHarmonic.schattenFamilyENorm_finset_le_of_norm_le`,
  `CompactHarmonic.schattenFamilyENorm_lt_top_iff`,
  `CompactHarmonic.schattenFamilyENorm_lt_ofReal_iff`,
  `CompactHarmonic.schattenFamilyENorm_two_fourierOp`: dimension-weighted $\ell^p$-enorms, tail
  enorms, finite-block operator-norm bounds, and Plancherel at $p = 2$.
-/

public section

open Filter MeasureTheory Module TauCeti Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TauCeti.IrrepModel

/-! ### 1. Operator-norm bounds, translation covariance, and the $L^1$-convolution law -/

section FourierOpBoundsAndConvolution

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma norm_adjoint_rep_eq_one (m : IrrepModel ℂ G) (x : G) : ‖(m.rep x).adjoint‖ = 1 := by
  refine le_antisymm (m.isUnitary.adjoint_eq_inv x ▸ m.isUnitary.norm_le_one x⁻¹) ?_
  let e₀ := m.basis ⟨0, m.dim_pos⟩
  have he₀ : ‖e₀‖ = 1 := m.basis.norm_eq_one _
  calc (1 : ℝ) = ‖m.rep x⁻¹ e₀‖ := by rw [m.isUnitary.norm_map, he₀]
    _ = ‖(m.rep x).adjoint e₀‖ := by rw [m.isUnitary.adjoint_eq_inv]
    _ ≤ ‖(m.rep x).adjoint‖ * ‖e₀‖ := (m.rep x).adjoint.le_opNorm e₀
    _ = ‖(m.rep x).adjoint‖ := by rw [he₀, mul_one]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Operator-norm $L^1$-bound for `IrrepModel.fourierOp`.** -/
theorem norm_fourierOp_le (m : IrrepModel ℂ G) (f : G → ℂ) :
    ‖m.fourierOp f‖ ≤ ∫ x, ‖f x‖ ∂haarProb G := by
  rw [m.fourierOp_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae <| .of_forall fun x ↦ ?_)
  dsimp only; rw [norm_smul, norm_adjoint_rep_eq_one, mul_one]

/-- **Extended operator-norm $L^1$-bound for `IrrepModel.fourierOp`.** -/
theorem enorm_fourierOp_le (m : IrrepModel ℂ G) (f : G → ℂ) :
    ‖m.fourierOp f‖ₑ ≤ eLpNorm f 1 (haarProb G) := by
  rw [m.fourierOp_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ x, ‖f x • (m.rep x).adjoint‖ₑ ∂haarProb G
      = ∫⁻ x, ‖f x‖ₑ ∂haarProb G := lintegral_congr fun x ↦ by
        rw [eNorm_smul, ← ofReal_norm ((m.rep x).adjoint), norm_adjoint_rep_eq_one,
          ENNReal.ofReal_one, mul_one]
    _ ≤ eLpNorm f 1 (haarProb G) := lintegral_eNorm_le_eLpNorm_one

/-- **$L^p$ operator-norm bound for `IrrepModel.fourierOp`.** -/
theorem norm_fourierOp_lp_le (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (haarProb G)) : ‖m.fourierOp f‖ ≤ ‖f‖ := by
  have h1p : eLpNorm f 1 (haarProb G) ≤ eLpNorm f p (haarProb G) := by
    simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := haarProb G) (f := f) (Fact.out : 1 ≤ p)
  have hle : ‖m.fourierOp f‖ₑ ≤ ‖f‖ₑ :=
    MeasureTheory.Lp.eNorm_def f ▸ (m.enorm_fourierOp_le f).trans h1p
  simpa [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hle

/-- Bundled continuous linear map sending `f : Lp ℂ p (haarProb G)` to `m.fourierOp f`. -/
noncomputable def fourierOpLp (m : IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (haarProb G) →L[ℂ]
      (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :=
  LinearMap.mkContinuous
    { toFun f := m.fourierOp f
      map_add' f₁ f₂ := (m.fourierOp_congr_ae (Lp.coeFn_add f₁ f₂)).trans
        (m.fourierOp_add ((Lp.memLp f₁).integrable Fact.out) ((Lp.memLp f₂).integrable Fact.out))
      map_smul' c f := (m.fourierOp_congr_ae (Lp.coeFn_smul c f)).trans (m.fourierOp_smul c f) }
    1 fun f ↦ by simpa using m.norm_fourierOp_lp_le f

@[simp, grind =] theorem fourierOpLp_apply (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p (haarProb G)) : m.fourierOpLp p f = m.fourierOp f := by
  rw [IrrepModel.fourierOpLp]; rfl

/-- **Left-translation covariance of `IrrepModel.fourierOp`.** -/
theorem fourierOp_mul_left (m : IrrepModel ℂ G) {f : G → ℂ}
    (hf : Integrable f (haarProb G)) (y : G) :
    m.fourierOp (fun x ↦ f (y * x)) = m.fourierOp f ∘L m.rep y := by
  have hfy : Integrable (fun x ↦ f (y * x)) (haarProb G) :=
    (measurePreserving_mul_left (haarProb G) y).integrable_comp_of_integrable hf
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, m.inner_fourierOp_right hfy, m.inner_fourierOp_right hf,
    ← integral_mul_left_eq_self (μ := haarProb G) (fun x ↦ f (y * x) * ⟪m.rep x u, v⟫_ℂ) y⁻¹]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  have hrep : m.rep (y⁻¹ * x) u = (m.rep y).adjoint (m.rep x u) := by
    rw [m.isUnitary.adjoint_eq_inv, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  rw [mul_inv_cancel_left, hrep, ContinuousLinearMap.adjoint_inner_left]

/-- **Inverse-left-translation covariance of `IrrepModel.fourierOp`.** -/
theorem fourierOp_inv_mul_left (m : IrrepModel ℂ G) {f : G → ℂ}
    (hf : Integrable f (haarProb G)) (y : G) :
    m.fourierOp (fun x ↦ f (y⁻¹ * x)) = m.fourierOp f ∘L (m.rep y).adjoint := by
  rw [m.fourierOp_mul_left hf y⁻¹, m.isUnitary.adjoint_eq_inv]

/-- **$L^p$ left-translation covariance of `IrrepModel.fourierOp`.** -/
theorem fourierOp_leftTranslation (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (haarProb G)) (y : G) :
    m.fourierOp (Lp.leftTranslation (haarProb G) p ℂ y f) =
      m.fourierOp f ∘L (m.rep y).adjoint :=
  (m.fourierOp_congr_ae (Lp.coeFn_leftTranslation y f)).trans
    (m.fourierOp_inv_mul_left ((Lp.memLp f).integrable Fact.out) y)

/-- **Right-translation covariance of `IrrepModel.fourierOp`.** -/
theorem fourierOp_mul_right (m : IrrepModel ℂ G) {f : G → ℂ}
    (hf : Integrable f (haarProb G)) (y : G) :
    m.fourierOp (fun x ↦ f (x * y)) = m.rep y ∘L m.fourierOp f := by
  have hfy : Integrable (fun x ↦ f (x * y)) (haarProb G) :=
    (measurePreserving_mul_right (haarProb G) y).integrable_comp_of_integrable hf
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left (m.rep y),
    m.inner_fourierOp_right hfy, m.inner_fourierOp_right hf,
    ← integral_mul_right_eq_self (μ := haarProb G) (fun x ↦ f (x * y) * ⟪m.rep x u, v⟫_ℂ) y⁻¹]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  have hrep : m.rep (x * y⁻¹) u = m.rep x ((m.rep y).adjoint u) := by
    rw [m.isUnitary.adjoint_eq_inv, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  rw [inv_mul_cancel_right, hrep]

/-- **$L^p$ right-translation covariance of `IrrepModel.fourierOp`.** -/
theorem fourierOp_compMeasurePreserving_mul_right (m : IrrepModel ℂ G) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : Lp ℂ p (haarProb G)) (y : G) :
    m.fourierOp (Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f) =
      m.rep y ∘L m.fourierOp f :=
  (m.fourierOp_congr_ae
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right (haarProb G) y))).trans
    (m.fourierOp_mul_right ((Lp.memLp f).integrable Fact.out) y)

/-- **$L^1$-convolution anti-homomorphism law for `IrrepModel.fourierOp`.** -/
theorem fourierOp_convolutionL (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (h : Lp ℂ 1 (haarProb G)) (f : Lp ℂ p (haarProb G)) :
    m.fourierOp (Lp.convolutionL (haarProb G) p hp h f) = m.fourierOp f ∘L m.fourierOp h := by
  have hint_conv := Lp.integrable_smul_leftTranslation (𝕜 := ℂ) hp (L1.integrable_coeFn h) f
  rw [Lp.convolutionL_apply, ← m.fourierOpLp_apply p,
    ← (m.fourierOpLp p).integral_comp_comm hint_conv, m.fourierOp_def (h : G → ℂ)]
  let postComp := ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin m.dim))
    (EuclideanSpace ℂ (Fin m.dim)) (EuclideanSpace ℂ (Fin m.dim)) (m.fourierOp f)
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans
    (postComp.integral_comp_comm (m.integrable_smul_adjoint (L1.integrable_coeFn h)))
  change m.fourierOpLp p (h y • Lp.leftTranslation (haarProb G) p ℂ y f) =
    postComp (h y • (m.rep y).adjoint)
  rw [map_smul, m.fourierOpLp_apply, m.fourierOp_leftTranslation, map_smul]; rfl

/-- **$L^1$-convolution law for `Integrable` kernels via `Integrable.toL1`.** -/
theorem fourierOp_convolutionL_toL1 (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {h : G → ℂ} (hh : Integrable h (haarProb G)) (f : Lp ℂ p (haarProb G)) :
    m.fourierOp (Lp.convolutionL (haarProb G) p hp (hh.toL1 h) f) =
      m.fourierOp f ∘L m.fourierOp h := by
  rw [m.fourierOp_convolutionL hp (hh.toL1 h) f, m.fourierOp_congr_ae hh.coeFn_toL1]

/-- **Continuous-kernel convolution law for `TauCeti.convolutionCLM`.** -/
theorem fourierOp_convolutionCLM (m : IrrepModel ℂ G) (k : C(G, ℂ))
    (f : Lp ℂ 2 (haarProb G)) :
    m.fourierOp (convolutionCLM k f) = m.fourierOp f ∘L m.fourierOp k := by
  rw [← m.fourierOp_congr_ae (coeFn_convolutionOperator k f), ← m.fourierOpLp_apply 2,
    convolutionOperator_apply_eq_integral_leftRegularLp]
  have hint : Integrable (fun g : G ↦ k g • leftRegularLp ℂ G g f) (haarProb G) :=
    integrable_continuousMap G ⟨_, k.continuous.smul (continuous_leftRegularLp_apply f)⟩
  rw [← (m.fourierOpLp 2).integral_comp_comm hint, m.fourierOp_def (k : G → ℂ)]
  let postComp := ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin m.dim))
    (EuclideanSpace ℂ (Fin m.dim)) (EuclideanSpace ℂ (Fin m.dim)) (m.fourierOp f)
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans
    (postComp.integral_comp_comm (m.integrable_smul_adjoint (integrable_continuousMap G k)))
  change m.fourierOpLp 2 (k y • leftRegularLp ℂ G y f) = postComp (k y • (m.rep y).adjoint)
  rw [map_smul, m.fourierOpLp_apply, m.fourierOp_leftRegularLp, map_smul]; rfl
end FourierOpBoundsAndConvolution

end TauCeti.IrrepModel

namespace CompactHarmonic

/-! ### 2. The noncommutative Riemann–Lebesgue lemma on compact groups -/

section RiemannLebesgue

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma tendsto_norm_fourierOp_L2_cofinite {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (g : Lp ℂ 2 (haarProb G)) :
    Tendsto (fun i : ι ↦ ‖(models i).fourierOp g‖) cofinite (𝓝 0) := by
  have hsum := (summable_hilbertSchmidtNorm_sq_fourierOp h g).tendsto_cofinite_zero
  have hsq : Tendsto (fun i : ι ↦ ‖(models i).fourierOp g‖ ^ 2) cofinite (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ sq_nonneg _) fun i ↦ ?_
    let b := (models i).basis.toHilbertBasis
    have hfin : ((models i).fourierOp g).hilbertSchmidtEnergy b ≠ ∞ := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
      exact ENNReal.ofReal_ne_top
    have h1d : (1 : ℝ) ≤ ((models i).dim : ℝ) := by exact_mod_cast (models i).dim_pos
    calc ‖(models i).fourierOp g‖ ^ 2
        ≤ ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (((models i).fourierOp g).norm_le_hilbertSchmidtNorm b hfin) 2
      _ ≤ ((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right h1d (sq_nonneg _)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Finite-set form of the noncommutative Riemann–Lebesgue lemma.** -/
theorem exists_finset_norm_fourierOp_lt {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {f : G → ℂ} (hf : Integrable f (haarProb G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset ι, ∀ i ∉ A, ‖(models i).fourierOp f‖ < ε := by
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (p := 1) (haarProb G) ℂ ENNReal.one_ne_top
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp hdense (hf.toL1 f) (ε / 2) (half_pos hε)
  rw [dist_eq_norm, norm_sub_rev] at hφ
  let φ₁ : Lp ℂ 1 (haarProb G) := ContinuousMap.toLp 1 (haarProb G) ℂ φ
  let φ₂ : Lp ℂ 2 (haarProb G) := ContinuousMap.toLp 2 (haarProb G) ℂ φ
  have hφ' : ‖hf.toL1 f - φ₁‖ < ε / 2 := by simpa [φ₁, norm_sub_rev] using hφ
  have hfin : {i : ι | ε / 2 ≤ ‖(models i).fourierOp φ₂‖}.Finite := by
    have hev := (tendsto_order.mp (tendsto_norm_fourierOp_L2_cofinite h φ₂)).2 (ε / 2)
      (half_pos hε)
    exact (eventually_cofinite.mp hev).subset fun _ hi ↦ not_lt.mpr hi
  refine ⟨hfin.toFinset, fun i hi ↦ ?_⟩
  have hi' : ‖(models i).fourierOp φ₂‖ < ε / 2 :=
    lt_of_not_ge fun hge ↦ hi (hfin.mem_toFinset.mpr hge)
  have hf_eq : (models i).fourierOp f =
      (models i).fourierOp (hf.toL1 f - φ₁ : Lp ℂ 1 (haarProb G)) +
        (models i).fourierOp φ₂ := by
    have h1 := (models i).fourierOp_congr_ae hf.coeFn_toL1
    have hφ1 := (models i).fourierOp_congr_ae
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (haarProb G) (𝕜 := ℂ) φ)
    have hφ2 := (models i).fourierOp_congr_ae
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) φ)
    have hsub := ((models i).fourierOpLp 1).map_sub (hf.toL1 f) φ₁
    simp only [IrrepModel.fourierOpLp_apply, φ₁, h1, hφ1] at hsub
    rw [hsub, hφ2, sub_add_cancel]
  rw [hf_eq]
  calc ‖(models i).fourierOp (hf.toL1 f - φ₁ : Lp ℂ 1 (haarProb G)) + (models i).fourierOp φ₂‖
      ≤ ‖(models i).fourierOp (hf.toL1 f - φ₁ : Lp ℂ 1 (haarProb G))‖ +
          ‖(models i).fourierOp φ₂‖ := norm_add_le _ _
    _ ≤ ‖hf.toL1 f - φ₁‖ + ‖(models i).fourierOp φ₂‖ :=
          add_le_add ((models i).norm_fourierOp_lp_le _) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hφ' hi'
    _ = ε := add_halves ε

/-- **Noncommutative Riemann–Lebesgue lemma on compact groups.** -/
theorem tendsto_fourierOp_cofinite_zero {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {f : G → ℂ} (hf : Integrable f (haarProb G)) :
    Tendsto (fun i : ι ↦ ‖(models i).fourierOp f‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨A, hA⟩ := exists_finset_norm_fourierOp_lt h hf hε
  refine eventually_cofinite.mpr (A.finite_toSet.subset fun i hi ↦ ?_)
  by_contra hnotA
  exact hi (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hA i hnotA)

/-- **$L^p$ specialization of the noncommutative Riemann–Lebesgue lemma.** -/
theorem tendsto_fourierOp_lp_cofinite_zero {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (haarProb G)) :
    Tendsto (fun i : ι ↦ ‖(models i).fourierOp f‖) cofinite (𝓝 0) :=
  tendsto_fourierOp_cofinite_zero h ((Lp.memLp f).integrable Fact.out)

/-- **Canonical `IrrepClass` specialization of the noncommutative Riemann–Lebesgue lemma.** -/
theorem tendsto_fourierOp_irrepClass_cofinite_zero {f : G → ℂ} (hf : Integrable f (haarProb G)) :
    Tendsto (fun π : IrrepClass ℂ G ↦ ‖(IrrepClass.model π).fourierOp f‖) cofinite (𝓝 0) :=
  tendsto_fourierOp_cofinite_zero (isIrrepSkeleton_model ℂ G) hf
end RiemannLebesgue

/-! ### 3. Schatten $p$-norms and dimension-weighted $\ell^p(\widehat{G})$-enorms -/

section SchattenOpNorm

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- **Schatten `p`-norm of a continuous linear map** between finite-dimensional complex inner
product spaces, defined via `TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
noncomputable def schattenOpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) : ℝ :=
  UnitarilyInvariantSeminorm.schatten ℂ E F p T.toLinearMap

theorem schattenOpNorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    schattenOpNorm p T = UnitarilyInvariantSeminorm.schatten ℂ E F p T.toLinearMap := by
  rw [schattenOpNorm]

/-- Nonnegativity of `schattenOpNorm`. -/
theorem schattenOpNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    0 ≤ schattenOpNorm p T := by rw [schattenOpNorm_def]; exact apply_nonneg _ _

@[simp, grind =] theorem schattenOpNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    schattenOpNorm p (0 : E →L[ℂ] F) = 0 := by rw [schattenOpNorm_def]; exact map_zero _

@[simp] theorem schattenOpNorm_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : E →L[ℂ] F} :
    schattenOpNorm p T = 0 ↔ T = 0 := by
  rw [schattenOpNorm_def, UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x, fun h ↦ by simp [h]⟩

@[simp] theorem schattenOpNorm_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    schattenOpNorm p (-T) = schattenOpNorm p T := by
  rw [schattenOpNorm_def, schattenOpNorm_def]; exact map_neg_eq_map _ T.toLinearMap

@[simp] theorem schattenOpNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) (T : E →L[ℂ] F) :
    schattenOpNorm p (c • T) = ‖c‖ * schattenOpNorm p T := by
  rw [schattenOpNorm_def, schattenOpNorm_def]; exact map_smul_eq_mul _ c T.toLinearMap

/-- Subadditivity of `schattenOpNorm`. -/
theorem schattenOpNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (S T : E →L[ℂ] F) :
    schattenOpNorm p (S + T) ≤ schattenOpNorm p S + schattenOpNorm p T := by
  rw [schattenOpNorm_def, schattenOpNorm_def, schattenOpNorm_def]
  exact map_add_le_add _ S.toLinearMap T.toLinearMap

/-- Difference bound for `schattenOpNorm`. -/
theorem schattenOpNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (S T : E →L[ℂ] F) :
    schattenOpNorm p (S - T) ≤ schattenOpNorm p S + schattenOpNorm p T := by
  rw [schattenOpNorm_def, schattenOpNorm_def, schattenOpNorm_def]
  exact map_sub_le_add _ S.toLinearMap T.toLinearMap

@[simp] theorem schattenOpNorm_adjoint [CompleteSpace E] [CompleteSpace F] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (T : E →L[ℂ] F) : schattenOpNorm p T.adjoint = schattenOpNorm p T := by
  rw [schattenOpNorm_def, schattenOpNorm_def, ← ContinuousLinearMap.adjoint_toLinearMap,
    UnitarilyInvariantSeminorm.schatten_apply_adjoint]

/-- **Left operator-ideal inequality for `schattenOpNorm`.** -/
theorem schattenOpNorm_comp_left_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : F →L[ℂ] H) (T : E →L[ℂ] F) :
    schattenOpNorm p (C ∘L T) ≤ ‖C‖ * schattenOpNorm p T := by
  rw [schattenOpNorm_def, schattenOpNorm_def]
  exact UnitarilyInvariantSeminorm.schatten_comp_le_left p C.toLinearMap T.toLinearMap C.le_opNorm

/-- **Right operator-ideal inequality for `schattenOpNorm`.** -/
theorem schattenOpNorm_comp_right_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : F →L[ℂ] H) (C : E →L[ℂ] F) :
    schattenOpNorm p (T ∘L C) ≤ schattenOpNorm p T * ‖C‖ := by
  rw [schattenOpNorm_def, schattenOpNorm_def, mul_comm]
  exact UnitarilyInvariantSeminorm.schatten_comp_le_right p T.toLinearMap C.toLinearMap
    (norm_nonneg C) C.le_opNorm

/-- At `p = 1`, `schattenOpNorm 1 T` is the nuclear (trace) norm. -/
theorem schattenOpNorm_one (T : E →L[ℂ] F) :
    schattenOpNorm 1 T = UnitarilyInvariantSeminorm.nuclear ℂ E F T.toLinearMap := by
  rw [schattenOpNorm_def, UnitarilyInvariantSeminorm.schatten_one]

/-- At `p = 2`, `schattenOpNorm 2 T` coincides with `ContinuousLinearMap.hilbertSchmidtNorm`. -/
theorem schattenOpNorm_two_eq_hilbertSchmidtNorm (T : E →L[ℂ] F) :
    schattenOpNorm 2 T = T.hilbertSchmidtNorm := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let b := (stdOrthonormalBasis ℂ E).toHilbertBasis
  rw [schattenOpNorm_def, UnitarilyInvariantSeminorm.schatten_two, T.hilbertSchmidtNorm_eq_sqrt b,
    T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (apply_nonneg _ _)]

@[simp] theorem schattenOpNorm_top_eq_norm (T : E →L[ℂ] F) : schattenOpNorm ∞ T = ‖T‖ := by
  rw [schattenOpNorm_def, UnitarilyInvariantSeminorm.schatten_top,
    UnitarilyInvariantSeminorm.opNorm_apply]; rfl

/-- Every Schatten `p`-norm dominates the operator norm: `‖T‖ ≤ schattenOpNorm p T`. -/
theorem norm_le_schattenOpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    ‖T‖ ≤ schattenOpNorm p T := by
  rw [← schattenOpNorm_top_eq_norm, schattenOpNorm_def, schattenOpNorm_def,
    UnitarilyInvariantSeminorm.schatten_top]
  exact UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply p T.toLinearMap

private lemma singularValues_finrank_le_norm (T : E →L[ℂ] F) (i : Fin (finrank ℂ E)) :
    T.toLinearMap.singularValues i ≤ ‖T‖ := by
  have htop := (schattenOpNorm_top_eq_norm T).symm
  rw [schattenOpNorm_def, UnitarilyInvariantSeminorm.schatten_apply] at htop; rw [htop]
  simpa [Real.norm_of_nonneg (T.toLinearMap.singularValues_nonneg _)] using
    PiLp.norm_apply_le (WithLp.toLp ∞ fun j : Fin (finrank ℂ E) ↦ T.toLinearMap.singularValues j) i

/-- **Finite-dimensional domination of `schattenOpNorm` by the operator norm:** for `1 ≤ p < ∞`,
`schattenOpNorm p T ≤ (finrank ℂ E : ℝ) ^ (1 / p.toReal) * ‖T‖`. -/
theorem schattenOpNorm_le_finrank_rpow_mul_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : E →L[ℂ] F) :
    schattenOpNorm p T ≤ (finrank ℂ E : ℝ) ^ (1 / p.toReal) * ‖T‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [schattenOpNorm_def, UnitarilyInvariantSeminorm.schatten_apply, PiLp.norm_eq_sum hp0]
  have hterm (i : Fin (finrank ℂ E)) :
      ‖T.toLinearMap.singularValues i‖ ^ p.toReal ≤ ‖T‖ ^ p.toReal := by
    rw [Real.norm_of_nonneg (T.toLinearMap.singularValues_nonneg _)]
    exact Real.rpow_le_rpow (T.toLinearMap.singularValues_nonneg _)
      (singularValues_finrank_le_norm T i) hp0.le
  calc (∑ i : Fin (finrank ℂ E), ‖T.toLinearMap.singularValues i‖ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (∑ _ : Fin (finrank ℂ E), ‖T‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun i _ ↦ hterm i) (one_div_nonneg.mpr hp0.le)
    _ = ((finrank ℂ E : ℝ) * ‖T‖ ^ p.toReal) ^ (1 / p.toReal) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (finrank ℂ E : ℝ) ^ (1 / p.toReal) * ‖T‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

end SchattenOpNorm

section SchattenTraceHolder

private noncomputable def unitPhase (z : ℂ) : ℂ :=
  @ite ℂ (z = 0) (Classical.propDecidable _) 1 (z / (‖z‖ : ℂ))

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  dsimp only [unitPhase]; split_ifs with h0
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]

private lemma ofReal_norm_mul_unitPhase (z : ℂ) : (‖z‖ : ℂ) * unitPhase z = z := by
  dsimp only [unitPhase]; split_ifs with h0
  · simp [h0]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))

private lemma conj_unitPhase_mul (z : ℂ) : starRingEnd ℂ (unitPhase z) * z = (‖z‖ : ℂ) := by
  calc starRingEnd ℂ (unitPhase z) * z
      = starRingEnd ℂ (unitPhase z) * ((‖z‖ : ℂ) * unitPhase z) := by rw [ofReal_norm_mul_unitPhase]
    _ = (‖z‖ : ℂ) * (starRingEnd ℂ (unitPhase z) * unitPhase z) := by ring
    _ = (‖z‖ : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_unitPhase,
          one_pow, Complex.ofReal_one, mul_one]

private lemma orthonormal_phase_smul {d : ℕ} {w : Fin d → EuclideanSpace ℂ (Fin d)}
    (hw : Orthonormal ℂ w) {phase : Fin d → ℂ} (hph : ∀ k, ‖phase k‖ = 1) :
    Orthonormal ℂ (fun k ↦ phase k • w k) := by
  rw [orthonormal_iff_ite] at hw ⊢; intro i j
  simp only [inner_smul_left, inner_smul_right, hw i j]; split_ifs with hij
  · subst hij; rw [mul_one, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hph, one_pow, Complex.ofReal_one]
  · simp

/-- **Singular-value rank-one decomposition for continuous linear endomorphisms** on
`EuclideanSpace ℂ (Fin d)`. -/
theorem exists_orthonormal_eq_sum_singularValues_smul_rankOne_clm {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    ∃ (v w : Fin d → EuclideanSpace ℂ (Fin d)), Orthonormal ℂ v ∧ Orthonormal ℂ w ∧
      T = ∑ k : Fin d,
        (T.toLinearMap.singularValues k : ℂ) • InnerProductSpace.rankOne ℂ (w k) (v k) := by
  let E := EuclideanSpace ℂ (Fin d)
  have hfinE : finrank ℂ E = d := finrank_euclideanSpace_fin
  obtain ⟨v₀, w₀, hv₀, hw₀, hsvd⟩ :=
    T.toLinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let e : Fin d ≃ Fin (min (finrank ℂ E) (finrank ℂ E)) := (finCongr (by simp [hfinE])).symm
  refine ⟨v₀ ∘ e, w₀ ∘ e, hv₀.comp _ e.injective, hw₀.comp _ e.injective,
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  change T.toLinearMap x = _; conv_lhs => rw [hsvd]
  rw [LinearMap.sum_apply, sum_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- **Schatten `p`-norm of an orthogonal rank-one expansion** on `EuclideanSpace ℂ (Fin d)`. -/
theorem schattenOpNorm_sum_rankOne_orthonormal {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {v w : Fin d → EuclideanSpace ℂ (Fin d)}
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (c : Fin d → ℂ) :
    schattenOpNorm p (∑ k : Fin d, c k • InnerProductSpace.rankOne ℂ (w k) (v k)) =
      ‖WithLp.toLp p fun k : Fin d ↦ ‖c k‖‖ := by
  let E := EuclideanSpace ℂ (Fin d)
  let e : Fin (min (finrank ℂ E) (finrank ℂ E)) ≃ Fin d :=
    finCongr (by simp [E, finrank_euclideanSpace])
  let w' : Fin d → E := fun k ↦ unitPhase (c k) • w k
  have hw' : Orthonormal ℂ w' := orthonormal_phase_smul hw fun k ↦ norm_unitPhase (c k)
  have hlin : (∑ k : Fin d, c k • InnerProductSpace.rankOne ℂ (w k) (v k)).toLinearMap =
      ∑ i : Fin (min (finrank ℂ E) (finrank ℂ E)),
        ((‖c (e i)‖ : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ ((w' ∘ e) i) ((v ∘ e) i)).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ LinearMap.ext fun x ↦ ?_
    change (c (e i) • InnerProductSpace.rankOne ℂ (w (e i)) (v (e i))) x =
      ((‖c (e i)‖ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (w' (e i)) (v (e i)) x
    rw [smul_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      smul_smul, smul_smul]
    dsimp only [w']; rw [smul_smul]; congr 1
    calc c (e i) * ⟪v (e i), x⟫_ℂ
        = ((‖c (e i)‖ : ℝ) : ℂ) * unitPhase (c (e i)) * ⟪v (e i), x⟫_ℂ := by
            rw [ofReal_norm_mul_unitPhase]
      _ = ((‖c (e i)‖ : ℝ) : ℂ) * ⟪v (e i), x⟫_ℂ * unitPhase (c (e i)) := by ring
  let N := UnitarilyInvariantSeminorm.schatten ℂ E E p
  have hNgauge : N.gauge (fun i ↦ ‖c (e i)‖) =
      N (∑ i : Fin (min (finrank ℂ E) (finrank ℂ E)),
        ((‖c (e i)‖ : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ ((w' ∘ e) i) ((v ∘ e) i)).toLinearMap) :=
    N.gauge_apply (hv.comp _ e.injective) (hw'.comp _ e.injective) (fun i ↦ ‖c (e i)‖)
  rw [schattenOpNorm_def]
  change N (∑ k : Fin d, c k • InnerProductSpace.rankOne ℂ (w k) (v k)).toLinearMap = _
  rw [hlin, ← hNgauge]
  let gMin : Seminorm ℝ (Fin (min (finrank ℂ E) (finrank ℂ E)) → ℝ) :=
    (normSeminorm ℝ (PiLp p fun _ : Fin (min (finrank ℂ E) (finrank ℂ E)) ↦ ℝ)).comp
      (WithLp.linearEquiv p ℝ _).symm.toLinearMap
  have hN_eq : N = UnitarilyInvariantSeminorm.ofIsSymmetricGauge gMin
      (Seminorm.isSymmetricGauge_piLp p) := by
    ext A
    simp only [N, UnitarilyInvariantSeminorm.schatten_apply,
      UnitarilyInvariantSeminorm.ofIsSymmetricGauge_apply, gMin, Seminorm.comp_apply,
      coe_normSeminorm, LinearEquiv.coe_coe, WithLp.coe_symm_linearEquiv]
    let eMin := finCongr (min_self (finrank ℂ E))
    refine Eq.trans ?_ ((LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ eMin).norm_map
      (WithLp.toLp p fun i : Fin (min (finrank ℂ E) (finrank ℂ E)) ↦ A.singularValues i))
    congr 1
  rw [hN_eq, UnitarilyInvariantSeminorm.gauge_ofIsSymmetricGauge]
  simp only [gMin, Seminorm.comp_apply, coe_normSeminorm, LinearEquiv.coe_coe,
    WithLp.coe_symm_linearEquiv]
  refine ((LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ e).norm_map
    (WithLp.toLp p fun i : Fin (min (finrank ℂ E) (finrank ℂ E)) ↦ ‖c (e i)‖)).symm.trans ?_
  congr 1

/-- **Von Neumann trace inequality and Schatten Hölder bound** on `EuclideanSpace ℂ (Fin d)`. -/
theorem norm_trace_adjoint_comp_le_schattenOpNorm_mul {d : ℕ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (A B : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    ‖LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) (A.adjoint ∘L B).toLinearMap‖ ≤
      schattenOpNorm q A * schattenOpNorm p B := by
  let E := EuclideanSpace ℂ (Fin d)
  have hfinE : finrank ℂ E = d := finrank_euclideanSpace_fin
  obtain ⟨v, w, hv, hw, hBsvd⟩ := exists_orthonormal_eq_sum_singularValues_smul_rankOne_clm B
  let bv : OrthonormalBasis (Fin d) ℂ E := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin d).trans hfinE.symm)).ge
  have hBv (k : Fin d) : B (v k) = (B.toLinearMap.singularValues k : ℂ) • w k := by
    conv_lhs => rw [hBsvd]
    rw [sum_apply, Finset.sum_eq_single k]
    · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv.1 k]
    · intro j _ hjk; simp [InnerProductSpace.rankOne_apply, hv.2 hjk]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have htr : LinearMap.trace ℂ E (A.adjoint ∘L B).toLinearMap =
      ∑ k : Fin d, (B.toLinearMap.singularValues k : ℂ) * ⟪A (v k), w k⟫_ℂ := by
    rw [LinearMap.trace_eq_sum_inner _ bv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪bv k, A.adjoint (B (bv k))⟫_ℂ = _
    have hbv : bv k = v k := by simp [bv]
    rw [hbv, hBv k, map_smul, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  have hvon : ‖LinearMap.trace ℂ E (A.adjoint ∘L B).toLinearMap‖ ≤
      ∑ k : Fin d, B.toLinearMap.singularValues k * A.toLinearMap.singularValues k := by
    rw [htr]
    let u' : Fin d → E := fun k ↦ unitPhase ⟪w k, A (v k)⟫_ℂ • w k
    have hre (k : Fin d) : ‖⟪A (v k), w k⟫_ℂ‖ = RCLike.re ⟪u' k, A (v k)⟫_ℂ := by
      rw [norm_inner_symm]; dsimp only [u']; rw [inner_smul_left, conj_unitPhase_mul]
      exact (Complex.ofReal_re _).symm
    calc ‖∑ k : Fin d, (B.toLinearMap.singularValues k : ℂ) * ⟪A (v k), w k⟫_ℂ‖
        ≤ ∑ k : Fin d, B.toLinearMap.singularValues k * RCLike.re ⟪u' k, A (v k)⟫_ℂ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (B.toLinearMap.singularValues_nonneg _), hre k])
      _ ≤ ∑ k : Fin d, B.toLinearMap.singularValues k * A.toLinearMap.singularValues k :=
          A.toLinearMap.sum_antitone_mul_re_inner_le_sum_mul_singularValues u' v
            (orthonormal_phase_smul hw fun k ↦ norm_unitPhase _) hv
            (fun i _ ↦ B.toLinearMap.singularValues_antitone (Nat.le_succ i))
            (B.toLinearMap.singularValues_nonneg _)
  have hsv_le_norm (T : E →L[ℂ] E) (k : Fin d) : T.toLinearMap.singularValues k ≤ ‖T‖ :=
    singularValues_finrank_le_norm T ((finCongr hfinE).symm k)
  have _ : p.HolderConjugate q := hpq
  rcases eq_or_ne p ∞ with rfl | hp_ne
  · have hq1 : q = 1 := ENNReal.HolderConjugate.unique ∞ q 1
    subst hq1
    rw [schattenOpNorm_top_eq_norm, schattenOpNorm_one, UnitarilyInvariantSeminorm.nuclear_apply,
      show (A.toLinearMap.singularValues.sum fun _ s ↦ s) =
          ∑ k : Fin d, A.toLinearMap.singularValues k from by
        rw [← A.toLinearMap.sum_fin_singularValues (fun s ↦ s) rfl, ← (finCongr hfinE).sum_comp]
        rfl, Finset.sum_mul]
    exact hvon.trans (Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm _ ‖B‖]
      exact mul_le_mul_of_nonneg_right (hsv_le_norm B k) (A.toLinearMap.singularValues_nonneg k))
  · rcases eq_or_ne q ∞ with rfl | hq_ne
    · have _ : ∞.HolderConjugate p := hpq.symm
      have hp1 : p = 1 := ENNReal.HolderConjugate.unique ∞ p 1
      subst hp1
      rw [schattenOpNorm_top_eq_norm, schattenOpNorm_one, UnitarilyInvariantSeminorm.nuclear_apply,
        show (B.toLinearMap.singularValues.sum fun _ s ↦ s) =
            ∑ k : Fin d, B.toLinearMap.singularValues k from by
          rw [← B.toLinearMap.sum_fin_singularValues (fun s ↦ s) rfl, ← (finCongr hfinE).sum_comp]
          rfl, Finset.mul_sum]
      exact hvon.trans (Finset.sum_le_sum fun k _ ↦ by
        rw [mul_comm ‖A‖]
        exact mul_le_mul_of_nonneg_left (hsv_le_norm A k) (B.toLinearMap.singularValues_nonneg k))
    · have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
      have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
      have hpq_r := ENNReal.HolderConjugate.toReal_of_ne_top hp_ne hq_ne
      rw [schattenOpNorm_def, schattenOpNorm_def,
        UnitarilyInvariantSeminorm.schatten_apply_of_ne_top q hq_ne,
        UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp_ne,
        show (A.toLinearMap.singularValues.sum fun _ s ↦ s ^ q.toReal) =
            ∑ k : Fin d, A.toLinearMap.singularValues k ^ q.toReal from by
          rw [← A.toLinearMap.sum_fin_singularValues (fun s ↦ s ^ q.toReal)
            (Real.zero_rpow (ENNReal.toReal_pos hq0.ne' hq_ne).ne'), ← (finCongr hfinE).sum_comp]
          rfl,
        show (B.toLinearMap.singularValues.sum fun _ s ↦ s ^ p.toReal) =
            ∑ k : Fin d, B.toLinearMap.singularValues k ^ p.toReal from by
          rw [← B.toLinearMap.sum_fin_singularValues (fun s ↦ s ^ p.toReal)
            (Real.zero_rpow (ENNReal.toReal_pos hp0.ne' hp_ne).ne'), ← (finCongr hfinE).sum_comp]
          rfl, mul_comm]
      have hhold := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun k : Fin d ↦ B.toLinearMap.singularValues k)
        (fun k : Fin d ↦ A.toLinearMap.singularValues k) hpq_r
      simp only [abs_of_nonneg (B.toLinearMap.singularValues_nonneg _),
        abs_of_nonneg (A.toLinearMap.singularValues_nonneg _)] at hhold
      exact hvon.trans hhold

end SchattenTraceHolder

section SchattenFamilyENorm

variable {G ι : Type*} [Group G] [TopologicalSpace G]

local notation "EndModel " m =>
  EuclideanSpace ℂ (Fin (IrrepModel.dim m)) →L[ℂ] EuclideanSpace ℂ (Fin (IrrepModel.dim m))

/-- **Dimension-weighted Schatten `ℓ^p`-enorm** of an operator family `F` over `models`. -/
noncomputable def schattenFamilyENorm (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : ∀ i, EndModel (models i)) : ℝ≥0∞ :=
  if p = ∞ then ⨆ i : ι, ENNReal.ofReal ‖F i‖
  else (∑' i : ι, ((models i).dim : ℝ≥0∞) *
    ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal) ^ (1 / p.toReal)

theorem schattenFamilyENorm_def (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p F =
      if p = ∞ then ⨆ i : ι, ENNReal.ofReal ‖F i‖
      else (∑' i : ι, ((models i).dim : ℝ≥0∞) *
        ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [schattenFamilyENorm]

/-- Formula for `schattenFamilyENorm` at finite exponents `p ≠ ∞`. -/
theorem schattenFamilyENorm_of_ne_top (models : ι → IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p F =
      (∑' i : ι, ((models i).dim : ℝ≥0∞) *
        ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [schattenFamilyENorm_def, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]

@[simp] theorem schattenFamilyENorm_top (models : ι → IrrepModel ℂ G)
    (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models ∞ F = ⨆ i : ι, ENNReal.ofReal ‖F i‖ := by
  rw [schattenFamilyENorm_def]; simp

/-- **Tail Schatten `ℓ^p`-enorm** outside a finite subset `A : Finset ι`. -/
noncomputable def schattenTailENorm (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Finset ι) (F : ∀ i, EndModel (models i)) : ℝ≥0∞ :=
  schattenFamilyENorm (fun i : {i : ι // i ∉ A} ↦ models i.1) p (fun i ↦ F i.1)

theorem schattenTailENorm_def (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Finset ι) (F : ∀ i, EndModel (models i)) :
    schattenTailENorm models p A F =
      schattenFamilyENorm (fun i : {i : ι // i ∉ A} ↦ models i.1) p (fun i ↦ F i.1) := by
  rw [schattenTailENorm]

/-- Formula for `schattenTailENorm` at finite exponents `p ≠ ∞`. -/
theorem schattenTailENorm_of_ne_top (models : ι → IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (A : Finset ι) (F : ∀ i, EndModel (models i)) :
    schattenTailENorm models p A F =
      (∑' i : {i : ι // i ∉ A}, ((models i.1).dim : ℝ≥0∞) *
        ENNReal.ofReal (schattenOpNorm p (F i.1)) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [schattenTailENorm_def, schattenFamilyENorm_of_ne_top _ hp]

@[simp] theorem schattenTailENorm_top (models : ι → IrrepModel ℂ G) (A : Finset ι)
    (F : ∀ i, EndModel (models i)) :
    schattenTailENorm models ∞ A F = ⨆ i : {i : ι // i ∉ A}, ENNReal.ofReal ‖F i.1‖ := by
  rw [schattenTailENorm_def, schattenFamilyENorm_top]

@[simp, grind =] theorem schattenFamilyENorm_zero (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : schattenFamilyENorm models p 0 = 0 := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [schattenFamilyENorm_of_ne_top models hp]; simp [ENNReal.zero_rpow_of_pos hp0, hp0]

@[simp, grind =] theorem schattenTailENorm_zero (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (A : Finset ι) : schattenTailENorm models p A 0 = 0 := by
  rw [schattenTailENorm_def]; exact schattenFamilyENorm_zero _ p

@[simp] theorem schattenFamilyENorm_eq_zero_iff (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {F : ∀ i, EndModel (models i)} :
    schattenFamilyENorm models p F = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun h0 ↦ h0 ▸ schattenFamilyENorm_zero models p⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenFamilyENorm_top] at h0
    exact norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp
      (le_antisymm ((le_iSup (fun j : ι ↦ ENNReal.ofReal ‖F j‖) i).trans_eq h0) bot_le))
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [schattenFamilyENorm_of_ne_top models hp, ENNReal.rpow_eq_zero_iff] at h0
    have htsum : ∑' j : ι, ((models j).dim : ℝ≥0∞) *
        ENNReal.ofReal (schattenOpNorm p (F j)) ^ p.toReal = 0 := by
      rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_lt_of_ge (one_div_nonneg.mpr hp0.le))
    have hd_ne : ((models i).dim : ℝ≥0∞) ≠ 0 := by exact_mod_cast (models i).dim_pos.ne'
    have hpow0 := (mul_eq_zero.mp ((tsum_eq_zero_iff.mp htsum) i)).resolve_left hd_ne
    have hof0 : ENNReal.ofReal (schattenOpNorm p (F i)) = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp hpow0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_lt_of_ge hp0.le)
    exact (schattenOpNorm_eq_zero_iff p).mp
      (le_antisymm (ENNReal.ofReal_eq_zero.mp hof0) (schattenOpNorm_nonneg p (F i)))

@[simp] theorem schattenFamilyENorm_neg (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (-F) = schattenFamilyENorm models p F := by
  rcases eq_or_ne p ∞ with rfl | hp <;> simp [schattenFamilyENorm_of_ne_top, *]

@[simp] theorem schattenTailENorm_neg (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Finset ι) (F : ∀ i, EndModel (models i)) :
    schattenTailENorm models p A (-F) = schattenTailENorm models p A F := by
  rw [schattenTailENorm_def, schattenTailENorm_def]; exact schattenFamilyENorm_neg _ p _

@[simp] theorem schattenFamilyENorm_smul (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (c • F) = ENNReal.ofReal ‖c‖ * schattenFamilyENorm models p F := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [schattenFamilyENorm_top, Pi.smul_apply, norm_smul,
      ENNReal.ofReal_mul (norm_nonneg c), ENNReal.mul_iSup]
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [schattenFamilyENorm_of_ne_top models hp, schattenFamilyENorm_of_ne_top models hp]
    have hterm (i : ι) :
        ((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (c • F i)) ^ p.toReal =
          ENNReal.ofReal ‖c‖ ^ p.toReal *
            (((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal) := by
      rw [schattenOpNorm_smul, ENNReal.ofReal_mul (norm_nonneg c),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ring
    simp_rw [Pi.smul_apply, hterm, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Triangle inequality for `schattenFamilyENorm`.** -/
theorem schattenFamilyENorm_add_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₁ F₂ : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (F₁ + F₂) ≤
      schattenFamilyENorm models p F₁ + schattenFamilyENorm models p F₂ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenFamilyENorm_top, schattenFamilyENorm_top, schattenFamilyENorm_top]
    refine iSup_le fun i ↦ (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact add_le_add (le_iSup (fun j ↦ ENNReal.ofReal ‖F₁ j‖) i)
      (le_iSup (fun j ↦ ENNReal.ofReal ‖F₂ j‖) i)
  · have hp1 : 1 ≤ p.toReal := by
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [schattenFamilyENorm_of_ne_top models hp, schattenFamilyENorm_of_ne_top models hp,
      schattenFamilyENorm_of_ne_top models hp]
    let w : ι → ℝ≥0∞ := fun i ↦ ((models i).dim : ℝ≥0∞) ^ (1 / p.toReal)
    have hw (i : ι) (x : ℝ≥0∞) :
        ((models i).dim : ℝ≥0∞) * x ^ p.toReal = (w i * x) ^ p.toReal := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    simp_rw [Pi.add_apply, hw]
    refine le_trans ?_ (ENNReal.Lp_add_le_tsum
      (fun i ↦ w i * ENNReal.ofReal (schattenOpNorm p (F₁ i)))
      (fun i ↦ w i * ENNReal.ofReal (schattenOpNorm p (F₂ i))) hp1)
    gcongr with i
    rw [← mul_add, ← ENNReal.ofReal_add (schattenOpNorm_nonneg p _) (schattenOpNorm_nonneg p _)]
    gcongr; exact schattenOpNorm_add_le p (F₁ i) (F₂ i)

/-- Difference bound for `schattenFamilyENorm`. -/
theorem schattenFamilyENorm_sub_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₁ F₂ : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (F₁ - F₂) ≤
      schattenFamilyENorm models p F₁ + schattenFamilyENorm models p F₂ := by
  rw [sub_eq_add_neg, ← schattenFamilyENorm_neg models p F₂]
  exact schattenFamilyENorm_add_le models p F₁ (-F₂)

/-- **Triangle inequality for `schattenTailENorm`.** -/
theorem schattenTailENorm_add_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Finset ι) (F₁ F₂ : ∀ i, EndModel (models i)) :
    schattenTailENorm models p A (F₁ + F₂) ≤
      schattenTailENorm models p A F₁ + schattenTailENorm models p A F₂ := by
  rw [schattenTailENorm_def, schattenTailENorm_def, schattenTailENorm_def]
  exact schattenFamilyENorm_add_le _ p _ _

/-- The tail enorm outside `A` is bounded by the full `schattenFamilyENorm`. -/
theorem schattenTailENorm_le_schattenFamilyENorm (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (A : Finset ι) (F : ∀ i, EndModel (models i)) :
    schattenTailENorm models p A F ≤ schattenFamilyENorm models p F := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenTailENorm_top, schattenFamilyENorm_top]
    exact iSup_le fun i ↦ le_iSup (fun j : ι ↦ ENNReal.ofReal ‖F j‖) i.1
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [schattenTailENorm_of_ne_top models hp, schattenFamilyENorm_of_ne_top models hp]
    gcongr
    exact tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun i : ι ↦ ((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal)

private lemma schattenFamilyENorm_indicator_eq (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (P : ι → Prop) [DecidablePred P] (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (fun i ↦ if P i then F i else 0) =
      schattenFamilyENorm (fun i : {i : ι // P i} ↦ models i.1) p (fun i ↦ F i.1) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenFamilyENorm_top, schattenFamilyENorm_top]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
    · by_cases hi : P i
      · simpa [hi] using le_iSup (fun j : {j : ι // P j} ↦ ENNReal.ofReal ‖F j.1‖) ⟨i, hi⟩
      · simp [hi]
    · simpa [i.2] using le_iSup (fun j : ι ↦ ENNReal.ofReal ‖if P j then F j else 0‖) i.1
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [schattenFamilyENorm_of_ne_top models hp, schattenFamilyENorm_of_ne_top _ hp]
    congr 1
    have hsub := tsum_subtype {i : ι | P i} (fun i : ι ↦ ((models i).dim : ℝ≥0∞) *
      ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal)
    refine (tsum_congr fun i ↦ ?_).trans hsub.symm
    by_cases hi : P i
    · simp [hi, Set.indicator]
    · simp only [hi, ↓reduceIte, schattenOpNorm_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp0, mul_zero, Set.indicator, Set.mem_ofPred_eq]

/-- **Finite-plus-tail split inequality** for `schattenFamilyENorm`. -/
theorem schattenFamilyENorm_le_finset_add_tail (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (A : Finset ι) (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p F ≤
      schattenFamilyENorm (fun i : A ↦ models i.1) p (fun i ↦ F i.1) +
        schattenTailENorm models p A F := by
  classical
  have hF : F = (fun i ↦ if i ∈ A then F i else 0) + (fun i ↦ if i ∉ A then F i else 0) :=
    funext fun i ↦ by simp only [Pi.add_apply]; by_cases hi : i ∈ A <;> simp [hi]
  rw [← schattenFamilyENorm_indicator_eq models p (· ∈ A) F, schattenTailENorm_def,
    ← schattenFamilyENorm_indicator_eq models p (· ∉ A) F]
  conv_lhs => rw [hF]
  exact schattenFamilyENorm_add_le models p _ _

private lemma schattenFamilyENorm_le_of_mul_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (G₁ F : ∀ i, EndModel (models i)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hle : ∀ i, schattenOpNorm p (G₁ i) ≤ c i * schattenOpNorm p (F i)) :
    schattenFamilyENorm models p G₁ ≤
      (⨆ i : ι, ENNReal.ofReal (c i)) * schattenFamilyENorm models p F := by
  by_cases hF0 : schattenFamilyENorm models p F = 0
  · have hF_eq : F = 0 := (schattenFamilyENorm_eq_zero_iff models p).mp hF0
    have hG0 : G₁ = 0 := funext fun i ↦ (schattenOpNorm_eq_zero_iff p).mp <|
      le_antisymm (by simpa [hF_eq] using hle i) (schattenOpNorm_nonneg p _)
    rw [hG0, schattenFamilyENorm_zero]; exact bot_le
  set K : ℝ≥0∞ := ⨆ i : ι, ENNReal.ofReal (c i)
  rcases eq_or_ne K ∞ with hK | hK
  · rw [hK, ENNReal.top_mul hF0]; exact le_top
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenFamilyENorm_top, schattenFamilyENorm_top, ENNReal.mul_iSup]
    refine iSup_le fun i ↦ ?_
    have hi := hle i; simp only [schattenOpNorm_top_eq_norm] at hi
    calc ENNReal.ofReal ‖G₁ i‖
        ≤ ENNReal.ofReal (c i * ‖F i‖) := ENNReal.ofReal_le_ofReal hi
      _ = ENNReal.ofReal (c i) * ENNReal.ofReal ‖F i‖ := ENNReal.ofReal_mul (hc i)
      _ ≤ K * ENNReal.ofReal ‖F i‖ :=
          mul_le_mul_left (le_iSup (fun j : ι ↦ ENNReal.ofReal (c j)) i) _
      _ ≤ ⨆ j : ι, K * ENNReal.ofReal ‖F j‖ := le_iSup (fun j : ι ↦ K * ENNReal.ofReal ‖F j‖) i
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [schattenFamilyENorm_of_ne_top models hp, schattenFamilyENorm_of_ne_top models hp]
    have hK_id : K = (K ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    conv_rhs => rw [hK_id, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ ?_) (one_div_nonneg.mpr hp0.le)
    calc ((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (G₁ i)) ^ p.toReal
        ≤ ((models i).dim : ℝ≥0∞) *
            ENNReal.ofReal (c i * schattenOpNorm p (F i)) ^ p.toReal := by gcongr; exact hle i
      _ = ENNReal.ofReal (c i) ^ p.toReal *
            (((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal) := by
          rw [ENNReal.ofReal_mul (hc i), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ring
      _ ≤ K ^ p.toReal *
            (((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal) := by
          gcongr; exact le_iSup (fun j : ι ↦ ENNReal.ofReal (c j)) i

/-- **Left operator-multiplier bound for `schattenFamilyENorm`.** -/
theorem schattenFamilyENorm_comp_left_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (fun i ↦ M i ∘L F i) ≤
      (⨆ i : ι, ENNReal.ofReal ‖M i‖) * schattenFamilyENorm models p F :=
  schattenFamilyENorm_le_of_mul_le models p _ F (fun i ↦ ‖M i‖) (fun _ ↦ norm_nonneg _)
    (fun i ↦ schattenOpNorm_comp_left_le p (M i) (F i))

/-- **Right operator-multiplier bound for `schattenFamilyENorm`.** -/
theorem schattenFamilyENorm_comp_right_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F M : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p (fun i ↦ F i ∘L M i) ≤
      schattenFamilyENorm models p F * (⨆ i : ι, ENNReal.ofReal ‖M i‖) := by
  rw [mul_comm]
  exact schattenFamilyENorm_le_of_mul_le models p _ F (fun i ↦ ‖M i‖) (fun _ ↦ norm_nonneg _)
    (fun i ↦ by rw [mul_comm]; exact schattenOpNorm_comp_right_le p (F i) (M i))

/-- **Left operator-multiplier bound for `schattenTailENorm`.** -/
theorem schattenTailENorm_comp_left_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Finset ι) (M F : ∀ i, EndModel (models i)) :
    schattenTailENorm models p A (fun i ↦ M i ∘L F i) ≤
      (⨆ i : {i : ι // i ∉ A}, ENNReal.ofReal ‖M i.1‖) * schattenTailENorm models p A F := by
  rw [schattenTailENorm_def, schattenTailENorm_def]
  exact schattenFamilyENorm_comp_left_le _ p _ _

/-- **Finite-block operator-norm domination for `schattenFamilyENorm`:** if `‖F i‖ ≤ B` for all
`i ∈ A`, then the finite-block `schattenFamilyENorm` over `A` is bounded by `ENNReal.ofReal B` at
`p = ∞` and by `ENNReal.ofReal (((∑ i ∈ A, (models i).dim ^ 2 : ℕ) : ℝ) ^ (1 / p.toReal) * B)`
for `1 ≤ p < ∞`. -/
theorem schattenFamilyENorm_finset_le_of_norm_le (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (A : Finset ι) (F : ∀ i, EndModel (models i)) {B : ℝ} (hF : ∀ i ∈ A, ‖F i‖ ≤ B) :
    schattenFamilyENorm (fun i : A ↦ models i.1) p (fun i ↦ F i.1) ≤
      ENNReal.ofReal
        ((if p = ∞ then 1
          else ((∑ i ∈ A, (models i).dim ^ 2 : ℕ) : ℝ) ^ (1 / p.toReal)) * B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · rcases eq_or_ne p ∞ with rfl | hp
    · simp
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      rw [schattenFamilyENorm_of_ne_top _ hp]
      simpa [tsum_empty] using (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)).trans_le bot_le
  · have hB : 0 ≤ B := (norm_nonneg (F i₀)).trans (hF i₀ hi₀)
    rcases eq_or_ne p ∞ with rfl | hp
    · rw [schattenFamilyENorm_top]; simp only [↓reduceIte, one_mul]
      exact iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hF i.1 i.2)
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      simp only [hp, ↓reduceIte]; rw [schattenFamilyENorm_of_ne_top _ hp, tsum_fintype]
      have hterm (i : A) :
          ((models i.1).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i.1)) ^ p.toReal ≤
            ENNReal.ofReal ((((models i.1).dim ^ 2 : ℕ) : ℝ) * B ^ p.toReal) := by
        have hsch : schattenOpNorm p (F i.1) ≤ ((models i.1).dim : ℝ) ^ (1 / p.toReal) * B := by
          have h1 := schattenOpNorm_le_finrank_rpow_mul_norm hp (F i.1)
          rw [finrank_euclideanSpace_fin] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (hF i.1 i.2)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        calc ((models i.1).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i.1)) ^ p.toReal
            ≤ ((models i.1).dim : ℝ≥0∞) *
                ENNReal.ofReal (((models i.1).dim : ℝ) ^ (1 / p.toReal) * B) ^ p.toReal := by
              gcongr
          _ = ENNReal.ofReal ((((models i.1).dim ^ 2 : ℕ) : ℝ) * B ^ p.toReal) := by
              rw [ENNReal.ofReal_rpow_of_nonneg
                  (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB) hp0.le,
                ← ENNReal.ofReal_natCast ((models i.1).dim),
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1
              rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB,
                ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
              push_cast; ring
      calc (∑ i : A, ((models i.1).dim : ℝ≥0∞) *
              ENNReal.ofReal (schattenOpNorm p (F i.1)) ^ p.toReal) ^ (1 / p.toReal)
          ≤ (∑ i : A, ENNReal.ofReal
              ((((models i.1).dim ^ 2 : ℕ) : ℝ) * B ^ p.toReal)) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hterm i) (one_div_nonneg.mpr hp0.le)
        _ = ENNReal.ofReal (((∑ i ∈ A, (models i).dim ^ 2 : ℕ) : ℝ) ^ (1 / p.toReal) * B) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
                mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hB _),
              ← Finset.sum_mul, Finset.sum_coe_sort A (fun j ↦ (((models j).dim ^ 2 : ℕ) : ℝ)),
              ← Nat.cast_sum, ENNReal.ofReal_rpow_of_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hB _))
                (one_div_nonneg.mpr hp0.le),
              Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hB _),
              ← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- For `1 ≤ p < ∞`, `schattenFamilyENorm models p F < ∞` iff the weighted Schatten series is
summable in `ℝ`. -/
theorem schattenFamilyENorm_lt_top_iff (models : ι → IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p F < ∞ ↔
      Summable fun i : ι ↦ ((models i).dim : ℝ) * schattenOpNorm p (F i) ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [schattenFamilyENorm_of_ne_top models hp]
  let g : ι → NNReal := fun i ↦ ⟨((models i).dim : ℝ) * schattenOpNorm p (F i) ^ p.toReal,
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (schattenOpNorm_nonneg p _) _)⟩
  have hterm (i : ι) : ((models i).dim : ℝ≥0∞) *
      ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal = (g i : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (schattenOpNorm_nonneg p _) hp0.le,
      ← ENNReal.ofReal_natCast ((models i).dim), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_eq_coe_nnreal _
  simp_rw [hterm]
  refine ⟨fun hlt ↦ ?_, fun hsum ↦ ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
    (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum))⟩
  have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt.ne
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hpow.ne)

/-- **Real-series characterization of `schattenFamilyENorm < ENNReal.ofReal ε`** for `p ≠ ∞`. -/
theorem schattenFamilyENorm_lt_ofReal_iff (models : ι → IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) (F : ∀ i, EndModel (models i)) :
    schattenFamilyENorm models p F < ENNReal.ofReal ε ↔
      Summable (fun i : ι ↦ ((models i).dim : ℝ) * schattenOpNorm p (F i) ^ p.toReal) ∧
        (∑' i : ι, ((models i).dim : ℝ) * schattenOpNorm p (F i) ^ p.toReal) ^
          (1 / p.toReal) < ε := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hg0 (i : ι) : 0 ≤ ((models i).dim : ℝ) * schattenOpNorm p (F i) ^ p.toReal :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (schattenOpNorm_nonneg p _) _)
  have hterm (i : ι) :
      ((models i).dim : ℝ≥0∞) * ENNReal.ofReal (schattenOpNorm p (F i)) ^ p.toReal =
        ENNReal.ofReal (((models i).dim : ℝ) * schattenOpNorm p (F i) ^ p.toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (schattenOpNorm_nonneg p _) hp0.le]
  refine ⟨fun hlt ↦ ?_, fun ⟨hsum, hlt⟩ ↦ ?_⟩
  · have hsum := (schattenFamilyENorm_lt_top_iff models hp F).mp (hlt.trans ENNReal.ofReal_lt_top)
    refine ⟨hsum, ?_⟩
    rw [schattenFamilyENorm_of_ne_top models hp] at hlt; simp_rw [hterm] at hlt
    rwa [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hg0) (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  · rw [schattenFamilyENorm_of_ne_top models hp]; simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hg0) (one_div_nonneg.mpr hp0.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt
end SchattenFamilyENorm
section SchattenPlancherel
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
/-- **Plancherel identity in terms of `schattenFamilyENorm` at `p = 2`.** -/
theorem schattenFamilyENorm_two_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp ℂ 2 (haarProb G)) :
    schattenFamilyENorm models 2 (fun i ↦ (models i).fourierOp f) = eLpNorm f 2 (haarProb G) := by
  rw [schattenFamilyENorm_of_ne_top models (by simp : (2 : ℝ≥0∞) ≠ ∞)]
  simp only [ENNReal.toReal_ofNat]
  have hterm (i : ι) :
      ((models i).dim : ℝ≥0∞) *
          ENNReal.ofReal (schattenOpNorm 2 ((models i).fourierOp f)) ^ (2 : ℝ) =
        ENNReal.ofReal
          (((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2) := by
    rw [schattenOpNorm_two_eq_hilbertSchmidtNorm, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.rpow_two,
      ENNReal.ofReal_pow (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (summable_hilbertSchmidtNorm_sq_fourierOp h f),
    tsum_hilbertSchmidtNorm_sq_fourierOp h f,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f), ofReal_norm, MeasureTheory.Lp.eNorm_def]
end SchattenPlancherel
end CompactHarmonic
