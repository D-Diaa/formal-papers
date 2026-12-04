module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lions Differentiability on Quadratic Wasserstein Space

This module develops Lions' $L^2$-lifting calculus on the quadratic Wasserstein space
`TauCeti.WassersteinSpace 2 E` ($\mathcal{P}_2(E)$), building directly on `TauCeti`'s canonical
Wasserstein distance, pushforward contraction, and Kantorovich duality infrastructure without
introducing any surrogate carriers:

1. **$L^2$-to-$\mathcal{P}_2$ Law Lift (`MeasureTheory.lawToWassersteinSpace` and
   `MeasureTheory.lionsLift`)**: on a probability space $(\Omega, P)$ and a Borel real normed
   space $E$, every $Z \in L^2(\Omega, P; E)$ has a finite-second-moment law
   $\mathcal{L}(Z) = P_\# Z \in \mathcal{P}_2(E)$, with the raw coupling contraction
   $W_2(P_\# Z_1, P_\# Z_2) \le \lVert Z_1 - Z_2 \rVert_{L^2(P)}$ and, when $E$ is second-countable
   and standard Borel, $1$-Lipschitzness of
   `lawToWassersteinSpace : Lp E 2 P → TauCeti.WassersteinSpace 2 E`. Every functional
   $f : \mathcal{P}_2(E) \to \mathbb{R}$ lifts to $\tilde{f}(Z) = f(\mathcal{L}(Z))$ on
   $L^2(\Omega, P; E)$.
2. **Lions Differentiability and $\mathbb{C}_b^{1,1}(\mathcal{P}_2(E))$
   (`MeasureTheory.HasLionsDerivAt` and `MeasureTheory.IsLionsC11b`)**: for a real inner product
   space $E$, a functional $f : \mathcal{P}_2(E) \to \mathbb{R}$ has Lions derivative
   $h : E \to E$ at $Z_0 \in L^2(P; E)$ when $\tilde{f}$ is Fréchet differentiable at $Z_0$ with
   derivative represented by $h \circ Z_0 \in L^2(P; E)$ via
   $D\tilde{f}(Z_0)(\xi) = \int \langle h(Z_0(\omega)), \xi(\omega) \rangle \, dP(\omega)$. We
   establish directional Gâteaux differentiation, Riesz almost-sure uniqueness (both under $P$ and
   under $P_\# Z_0$), linear algebra rules (`const`, `add`, `sub`, `neg`, `const_mul`), the exact
   chain rule along $L^2$-differentiable one-sided curves (`tendsto_slope_of_tendsto_L2`), and the
   global bounded-Lipschitz Lions class `MeasureTheory.IsLionsC11b`.
3. **Concrete Lions Derivatives and Variational Envelopes on $\mathcal{P}_2(\mathbb{R})$**:
   mean (`wassersteinMean`), second moment (`wassersteinSecondMoment`), variance
   (`wassersteinVariance`), and linear potential functionals (`wassersteinLinearFunctional`) on
   `TauCeti.WassersteinSpace 2 ℝ`, their law-lift identities including equality with
   `ProbabilityTheory.variance`, exact Fréchet Lions derivatives for the mean, second moment,
   half-variance, smooth linear functionals with bounded Lipschitz derivative, and the combined
   mean-variance plus linear potential functional, together with the Kantorovich dual
   lower-envelope inequality and exact Gâteaux variation formula for quadratic Wasserstein
   penalties.
4. **Nontrivial Witnesses**: on the two-point uniform probability space over `Bool`, explicit
   active positive witnesses showing nonvanishing Lions derivative of `wassersteinVariance` and
   `IsLionsC11b` of `wassersteinMean`, alongside a negative witness proving that
   `wassersteinVariance` does not belong to `IsLionsC11b` because its Lions derivative is
   unbounded.

## Main declarations

- `MeasureTheory.hasFiniteMoment_two_map_Lp`, `MeasureTheory.lawToWassersteinSpace`,
  `MeasureTheory.lawToWassersteinSpace_def`, `MeasureTheory.coe_lawToWassersteinSpace`,
  `MeasureTheory.lawToWassersteinSpace_eq_of_map_eq`,
  `MeasureTheory.wassersteinEDist_map_Lp_le`,
  `MeasureTheory.dist_lawToWassersteinSpace_le`,
  `MeasureTheory.lipschitzWith_lawToWassersteinSpace`,
  `MeasureTheory.lionsLift`, `MeasureTheory.lionsLift_def`, `MeasureTheory.lionsLift_apply`,
  `MeasureTheory.lionsLift_eq_of_map_eq`.
- `MeasureTheory.HasLionsDerivAt`, `MeasureTheory.hasLionsDerivAt_def`,
  `MeasureTheory.hasLionsDerivAt_iff`,
  `MeasureTheory.HasLionsDerivAt.hasDerivAt_comp_add_smul`,
  `MeasureTheory.HasLionsDerivAt.ae_eq`,
  `MeasureTheory.HasLionsDerivAt.ae_eq_map`,
  `MeasureTheory.hasLionsDerivAt_const`, `MeasureTheory.HasLionsDerivAt.add`,
  `MeasureTheory.HasLionsDerivAt.sub`, `MeasureTheory.HasLionsDerivAt.neg`,
  `MeasureTheory.HasLionsDerivAt.const_mul`,
  `MeasureTheory.HasLionsDerivAt.hasDerivWithinAt_comp`,
  `MeasureTheory.HasLionsDerivAt.hasDerivAt_comp`,
  `MeasureTheory.HasLionsDerivAt.tendsto_slope_of_tendsto_L2`,
  `MeasureTheory.IsLionsC11b`, `MeasureTheory.isLionsC11b_def`,
  `MeasureTheory.isLionsC11b_iff`, `MeasureTheory.IsLionsC11b.lipschitz_deriv_x`.
- `MeasureTheory.diracWasserstein`, `MeasureTheory.diracWasserstein_def`,
  `MeasureTheory.coe_diracWasserstein`,
  `MeasureTheory.dist_diracWasserstein_diracWasserstein`,
  `MeasureTheory.dist_diracWasserstein_zero_eq_sqrt_secondMoment`,
  `MeasureTheory.wassersteinMean`, `MeasureTheory.wassersteinSecondMoment`,
  `MeasureTheory.wassersteinVariance`, `MeasureTheory.wassersteinLinearFunctional`,
  `MeasureTheory.wassersteinMean_lawToWassersteinSpace`,
  `MeasureTheory.wassersteinSecondMoment_lawToWassersteinSpace`,
  `MeasureTheory.wassersteinVariance_lawToWassersteinSpace`,
  `MeasureTheory.wassersteinVariance_lawToWassersteinSpace_eq_variance`,
  `MeasureTheory.wassersteinVariance_nonneg`,
  `MeasureTheory.wassersteinLinearFunctional_lawToWassersteinSpace`,
  `MeasureTheory.hasLionsDerivAt_wassersteinMean`,
  `MeasureTheory.isLionsC11b_wassersteinMean`,
  `MeasureTheory.hasLionsDerivAt_wassersteinSecondMoment`,
  `MeasureTheory.hasLionsDerivAt_half_wassersteinVariance`,
  `MeasureTheory.hasLionsDerivAt_wassersteinVariance`,
  `MeasureTheory.hasLionsDerivAt_wassersteinLinearFunctional`,
  `MeasureTheory.isLionsC11b_wassersteinLinearFunctional`,
  `MeasureTheory.hasLionsDerivAt_mvLinearCost`,
  `MeasureTheory.kantorovich_lower_envelope_wassersteinDist_sq`,
  `MeasureTheory.mv_wasserstein_lower_envelope`,
  `MeasureTheory.hasLionsDerivAt_mvWassersteinCost`,
  `MeasureTheory.tendsto_slope_mvWassersteinCost_of_tendsto_L2`.
- `MeasureTheory.lionsBoolMeasure`,
  `MeasureTheory.exists_hasLionsDerivAt_wassersteinVariance_ne_zero`,
  `MeasureTheory.exists_isLionsC11b_witness`,
  `MeasureTheory.not_isLionsC11b_wassersteinVariance`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: $L^2$-to-$\mathcal{P}_2$ Law Lift -/

section LawLift

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The pushforward law of any square-integrable random vector $Z \in L^2(\Omega, P; E)$ has finite
second moment. -/
theorem hasFiniteMoment_two_map_Lp (Z : Lp E 2 P) :
    TauCeti.HasFiniteMoment 2 (P.map Z) := by
  have hZm : AEMeasurable Z P := (Lp.aestronglyMeasurable Z).aemeasurable
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hZm (0 : E)]
  refine (memLp_congr_eNorm (Lp.aestronglyMeasurable Z)
    (measurable_edist_left.comp_aemeasurable hZm).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)).1 (Lp.memLp Z)
  simp [eDist_eq_eNorm_sub]

/-- The canonical law map $L^2(\Omega, P; E) \to \mathcal{P}_2(E)$ sending a square-integrable
random vector $Z$ to its distribution $P_\# Z$ in `TauCeti.WassersteinSpace 2 E`. -/
def lawToWassersteinSpace (Z : Lp E 2 P) : TauCeti.WassersteinSpace 2 E :=
  let Pprob : ProbabilityMeasure E := (P.toProbabilityMeasure).map Z
  TauCeti.WassersteinSpace.mk Pprob (by
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact hasFiniteMoment_two_map_Lp Z)

/-- Definitional formula for the underlying measure of `lawToWassersteinSpace Z`. -/
theorem lawToWassersteinSpace_def (Z : Lp E 2 P) :
    ((lawToWassersteinSpace Z : ProbabilityMeasure E) : Measure E) = P.map Z := by
  unfold lawToWassersteinSpace
  dsimp only
  rw [TauCeti.WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]

@[simp]
theorem coe_lawToWassersteinSpace (Z : Lp E 2 P) :
    ((lawToWassersteinSpace Z : ProbabilityMeasure E) : Measure E) = P.map Z :=
  lawToWassersteinSpace_def Z

/-- Two square-integrable random vectors with the same pushforward law map to the same point of
`TauCeti.WassersteinSpace 2 E`. -/
theorem lawToWassersteinSpace_eq_of_map_eq {Z₁ Z₂ : Lp E 2 P} (h : P.map Z₁ = P.map Z₂) :
    lawToWassersteinSpace Z₁ = lawToWassersteinSpace Z₂ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [coe_lawToWassersteinSpace] using h

end LawLift

section LawLiftRaw

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **Raw $W_2$ contraction on $L^2(\Omega, P; E)$**: the extended $2$-Wasserstein distance between
the laws of $Z_1, Z_2 \in L^2(\Omega, P; E)$ is bounded by the $L^2(P)$ seminorm of $Z_1 - Z_2$.
No probability or `StandardBorelSpace` hypothesis is required. -/
theorem wassersteinEDist_map_Lp_le (Z₁ Z₂ : Lp E 2 P) :
    TauCeti.wassersteinEDist 2 (P.map Z₁) (P.map Z₂) ≤ eLpNorm (Z₁ - Z₂) 2 P := by
  have hdiag : TauCeti.IsCoupling (TauCeti.graphPlan id P) P P :=
    TauCeti.isCoupling_graphPlan_id P
  have hW := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) hdiag
    (Lp.aestronglyMeasurable Z₁) (Lp.aestronglyMeasurable Z₂)
  refine hW.trans_eq ?_
  have hpair : AEMeasurable (fun ω : Ω ↦ (ω, id ω)) P :=
    (measurable_id.prodMk measurable_id).aemeasurable
  have hed : AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (Z₁ q.1) (Z₂ q.2))
      (TauCeti.graphPlan id P) :=
    continuous_edist.comp_aestronglyMeasurable₂
      ((Lp.aestronglyMeasurable Z₁).comp_quasiMeasurePreserving
        hdiag.measurePreserving_fst.quasiMeasurePreserving)
      ((Lp.aestronglyMeasurable Z₂).comp_quasiMeasurePreserving
        hdiag.measurePreserving_snd.quasiMeasurePreserving)
  rw [TauCeti.graphPlan_def] at hed ⊢
  rw [eLpNorm_map_measure hed hpair]
  have hcomp_meas :
      AEStronglyMeasurable ((fun q : Ω × Ω ↦ edist (Z₁ q.1) (Z₂ q.2)) ∘ fun ω : Ω ↦ (ω, id ω)) P :=
    hed.comp_aemeasurable hpair
  refine eLpNorm_congr_eNorm_ae hcomp_meas (Lp.aestronglyMeasurable (Z₁ - Z₂)) ?_
  filter_upwards [Lp.coeFn_sub Z₁ Z₂] with ω hω
  simp only [Function.comp_apply, id_eq, Pi.sub_apply, eNorm_eq_self, hω, eDist_eq_eNorm_sub]

end LawLiftRaw

section LawLiftMetric

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **$W_2$ contraction on `TauCeti.WassersteinSpace 2 E`**: when $E$ is second-countable and
standard Borel,
$\mathrm{dist}(\mathcal{L}(Z_1), \mathcal{L}(Z_2)) \le \lVert Z_1 - Z_2 \rVert_{L^2(P)}$. -/
theorem dist_lawToWassersteinSpace_le [SecondCountableTopology E] [StandardBorelSpace E]
    (Z₁ Z₂ : Lp E 2 P) :
    dist (lawToWassersteinSpace Z₁) (lawToWassersteinSpace Z₂) ≤ ‖Z₁ - Z₂‖ := by
  rw [TauCeti.WassersteinSpace.dist_def, coe_lawToWassersteinSpace, coe_lawToWassersteinSpace,
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (Z₁ - Z₂)) (wassersteinEDist_map_Lp_le Z₁ Z₂)

/-- The law map `lawToWassersteinSpace : Lp E 2 P → TauCeti.WassersteinSpace 2 E` is $1$-Lipschitz
whenever $E$ is second-countable and standard Borel. -/
theorem lipschitzWith_lawToWassersteinSpace [SecondCountableTopology E] [StandardBorelSpace E] :
    LipschitzWith 1 (lawToWassersteinSpace (P := P) (E := E)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro Z₁ Z₂
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using dist_lawToWassersteinSpace_le Z₁ Z₂

variable (P) in
/-- The Lions $L^2$-lift of a functional $f : \mathcal{P}_2(E) \to \mathbb{R}$ to
$L^2(\Omega, P; E)$, defined by $\tilde{f}(Z) = f(\mathcal{L}(Z))$. -/
def lionsLift (f : TauCeti.WassersteinSpace 2 E → ℝ) (Z : Lp E 2 P) : ℝ :=
  f (lawToWassersteinSpace Z)

/-- Definitional unfolding of `lionsLift`. -/
theorem lionsLift_def (f : TauCeti.WassersteinSpace 2 E → ℝ) (Z : Lp E 2 P) :
    lionsLift P f Z = f (lawToWassersteinSpace Z) := by
  unfold lionsLift
  rfl

@[simp]
theorem lionsLift_apply (f : TauCeti.WassersteinSpace 2 E → ℝ) (Z : Lp E 2 P) :
    lionsLift P f Z = f (lawToWassersteinSpace Z) :=
  lionsLift_def f Z

/-- The Lions lift is law-invariant: random vectors with the same distribution have the same
lifted value. -/
theorem lionsLift_eq_of_map_eq (f : TauCeti.WassersteinSpace 2 E → ℝ) {Z₁ Z₂ : Lp E 2 P}
    (h : P.map Z₁ = P.map Z₂) :
    lionsLift P f Z₁ = lionsLift P f Z₂ := by
  simp only [lionsLift_apply, lawToWassersteinSpace_eq_of_map_eq h]

end LawLiftMetric

/-! ### Section 2: Lions Differentiability and $\mathbb{C}_b^{1,1}(\mathcal{P}_2(E))$ -/

section LionsCalculus

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (P) in
/-- A functional $f : \mathcal{P}_2(E) \to \mathbb{R}$ has **Lions derivative** $h : E \to E$ at
$Z_0 \in L^2(\Omega, P; E)$ if its $L^2$-lift `lionsLift P f` is Fréchet differentiable at $Z_0$
with derivative represented by $h \circ Z_0 \in L^2(P; E)$ via
$D\tilde{f}(Z_0)(\xi) = \int \langle h(Z_0(\omega)), \xi(\omega) \rangle \, dP(\omega)$. -/
def HasLionsDerivAt (f : TauCeti.WassersteinSpace 2 E → ℝ) (Z₀ : Lp E 2 P) (h : E → E) : Prop :=
  ∃ (D : Lp E 2 P →L[ℝ] ℝ), HasFDerivAt (lionsLift P f) D Z₀ ∧
    MemLp (fun ω ↦ h (Z₀ ω)) 2 P ∧ ∀ ξ : Lp E 2 P, D ξ = ∫ ω, ⟪h (Z₀ ω), ξ ω⟫ ∂P

/-- Definitional characterization of `HasLionsDerivAt`. -/
theorem hasLionsDerivAt_def {f : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P} {h : E → E} :
    HasLionsDerivAt P f Z₀ h ↔
      ∃ (D : Lp E 2 P →L[ℝ] ℝ), HasFDerivAt (lionsLift P f) D Z₀ ∧
        MemLp (fun ω ↦ h (Z₀ ω)) 2 P ∧ ∀ ξ : Lp E 2 P, D ξ = ∫ ω, ⟪h (Z₀ ω), ξ ω⟫ ∂P := by
  unfold HasLionsDerivAt
  rfl

/-- Characterization of `HasLionsDerivAt` directly in terms of the Riesz functional
`innerSL ℝ (hmem.toLp _)` on $L^2(\Omega, P; E)$. -/
theorem hasLionsDerivAt_iff {f : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P} {h : E → E} :
    HasLionsDerivAt P f Z₀ h ↔
      ∃ (hmem : MemLp (fun ω ↦ h (Z₀ ω)) 2 P),
        HasFDerivAt (lionsLift P f) (innerSL ℝ (hmem.toLp (fun ω ↦ h (Z₀ ω)))) Z₀ := by
  constructor
  · rintro ⟨D, hD, hmem, hrep⟩
    refine ⟨hmem, ?_⟩
    have hDeq : D = innerSL ℝ (hmem.toLp (fun ω ↦ h (Z₀ ω))) := by
      ext ξ
      rw [hrep ξ, innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with ω hω
      rw [hω]
    exact hDeq ▸ hD
  · rintro ⟨hmem, hD⟩
    refine ⟨innerSL ℝ (hmem.toLp (fun ω ↦ h (Z₀ ω))), hD, hmem, fun ξ ↦ ?_⟩
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ω hω
    rw [hω]

/-- Directional Gâteaux derivative of the Lions lift along $Z_0 + \varepsilon \xi$. -/
theorem HasLionsDerivAt.hasDerivAt_comp_add_smul {f : TauCeti.WassersteinSpace 2 E → ℝ}
    {Z₀ : Lp E 2 P} {h : E → E} (hf : HasLionsDerivAt P f Z₀ h) (ξ : Lp E 2 P) :
    HasDerivAt (fun ε : ℝ ↦ lionsLift P f (Z₀ + ε • ξ)) (∫ ω, ⟪h (Z₀ ω), ξ ω⟫ ∂P) 0 := by
  obtain ⟨D, hD, -, hrep⟩ := hf
  have hline : HasDerivAt (fun ε : ℝ ↦ Z₀ + ε • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add Z₀
  have hcomp := hD.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  simpa only [Function.comp_def, hrep ξ] using hcomp

/-- **Riesz almost-sure uniqueness of the Lions derivative under $P$**: any two Lions derivatives
of $f$ at $Z_0$ agree $P$-almost surely along $Z_0$. -/
theorem HasLionsDerivAt.ae_eq {f : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P}
    {h₁ h₂ : E → E} (hf₁ : HasLionsDerivAt P f Z₀ h₁) (hf₂ : HasLionsDerivAt P f Z₀ h₂) :
    (fun ω ↦ h₁ (Z₀ ω)) =ᵐ[P] (fun ω ↦ h₂ (Z₀ ω)) := by
  obtain ⟨hmem₁, hD₁⟩ := hasLionsDerivAt_iff.mp hf₁
  obtain ⟨hmem₂, hD₂⟩ := hasLionsDerivAt_iff.mp hf₂
  have hDeq : innerSL ℝ (hmem₁.toLp (fun ω ↦ h₁ (Z₀ ω))) =
      innerSL ℝ (hmem₂.toLp (fun ω ↦ h₂ (Z₀ ω))) := hD₁.unique hD₂
  let u₁ : Lp E 2 P := hmem₁.toLp (fun ω ↦ h₁ (Z₀ ω))
  let u₂ : Lp E 2 P := hmem₂.toLp (fun ω ↦ h₂ (Z₀ ω))
  have hsub : ⟪u₁ - u₂, u₁ - u₂⟫ = 0 := by
    rw [inner_sub_left]
    have h12 := DFunLike.congr_fun hDeq (u₁ - u₂)
    simp only [innerSL_apply_apply] at h12
    linarith
  have hu : u₁ = u₂ := sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
  filter_upwards [hmem₁.coeFn_toLp, hmem₂.coeFn_toLp, Lp.ext_iff.mp hu] with ω hω₁ hω₂ hω
  exact hω₁.symm.trans (hω.trans hω₂)

/-- **Pushforward almost-sure uniqueness of the Lions derivative under $P_\# Z_0$**: if $h_1, h_2$
are measurable and both are Lions derivatives of $f$ at $Z_0$, then $h_1 = h_2$ almost everywhere
with respect to the law $P_\# Z_0$. -/
theorem HasLionsDerivAt.ae_eq_map [SecondCountableTopology E]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P}
    {h₁ h₂ : E → E} (hf₁ : HasLionsDerivAt P f Z₀ h₁) (hf₂ : HasLionsDerivAt P f Z₀ h₂)
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) :
    h₁ =ᵐ[P.map Z₀] h₂ := by
  have hZ₀ : AEMeasurable Z₀ P := (Lp.aestronglyMeasurable Z₀).aemeasurable
  have hs : MeasurableSet {x : E | h₁ x = h₂ x} := measurableSet_eq_fun hm₁ hm₂
  rw [EventuallyEq, ae_iff]
  change P.map Z₀ ({x : E | h₁ x = h₂ x}ᶜ) = 0
  rw [Measure.map_apply_of_aemeasurable hZ₀ hs.compl]
  have hae := hf₁.ae_eq hf₂
  rw [EventuallyEq, ae_iff] at hae
  exact hae

/-- Constant functionals have Lions derivative $0$. -/
theorem hasLionsDerivAt_const (c : ℝ) (Z₀ : Lp E 2 P) :
    HasLionsDerivAt P (fun _ ↦ c) Z₀ (fun _ ↦ 0) := by
  refine ⟨0, hasFDerivAt_const c Z₀, memLp_const (0 : E), fun ξ ↦ ?_⟩
  simp

/-- Sum rule for Lions derivatives. -/
theorem HasLionsDerivAt.add {f₁ f₂ : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P}
    {h₁ h₂ : E → E} (hf₁ : HasLionsDerivAt P f₁ Z₀ h₁) (hf₂ : HasLionsDerivAt P f₂ Z₀ h₂) :
    HasLionsDerivAt P (fun μ ↦ f₁ μ + f₂ μ) Z₀ (fun x ↦ h₁ x + h₂ x) := by
  obtain ⟨D₁, hD₁, hm₁, hrep₁⟩ := hf₁
  obtain ⟨D₂, hD₂, hm₂, hrep₂⟩ := hf₂
  refine ⟨D₁ + D₂, hD₁.add hD₂, hm₁.add hm₂, fun ξ ↦ ?_⟩
  have hint₁ : Integrable (fun ω ↦ ⟪h₁ (Z₀ ω), ξ ω⟫) P := by
    refine (L2.integrable_inner (hm₁.toLp _) ξ).congr ?_
    filter_upwards [hm₁.coeFn_toLp] with ω hω
    rw [hω]
  have hint₂ : Integrable (fun ω ↦ ⟪h₂ (Z₀ ω), ξ ω⟫) P := by
    refine (L2.integrable_inner (hm₂.toLp _) ξ).congr ?_
    filter_upwards [hm₂.coeFn_toLp] with ω hω
    rw [hω]
  simp only [add_apply, hrep₁ ξ, hrep₂ ξ, inner_add_left]
  exact (integral_add hint₁ hint₂).symm

/-- Negation rule for Lions derivatives. -/
theorem HasLionsDerivAt.neg {f : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P}
    {h : E → E} (hf : HasLionsDerivAt P f Z₀ h) :
    HasLionsDerivAt P (fun μ ↦ -f μ) Z₀ (fun x ↦ -h x) := by
  obtain ⟨D, hD, hm, hrep⟩ := hf
  refine ⟨-D, hD.neg, hm.neg, fun ξ ↦ ?_⟩
  simp only [neg_apply, hrep ξ, inner_neg_left, integral_neg]

/-- Difference rule for Lions derivatives. -/
theorem HasLionsDerivAt.sub {f₁ f₂ : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P}
    {h₁ h₂ : E → E} (hf₁ : HasLionsDerivAt P f₁ Z₀ h₁) (hf₂ : HasLionsDerivAt P f₂ Z₀ h₂) :
    HasLionsDerivAt P (fun μ ↦ f₁ μ - f₂ μ) Z₀ (fun x ↦ h₁ x - h₂ x) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Constant scalar-multiplication rule for Lions derivatives. -/
theorem HasLionsDerivAt.const_mul {f : TauCeti.WassersteinSpace 2 E → ℝ} {Z₀ : Lp E 2 P}
    {h : E → E} (hf : HasLionsDerivAt P f Z₀ h) (c : ℝ) :
    HasLionsDerivAt P (fun μ ↦ c * f μ) Z₀ (fun x ↦ c • h x) := by
  obtain ⟨D, hD, hm, hrep⟩ := hf
  refine ⟨c • D, hD.const_mul c, hm.const_smul c, fun ξ ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul, hrep ξ, real_inner_smul_left, integral_const_mul]

/-- **Chain rule along a curve differentiable within a subset $s \subseteq \mathbb{R}$**: if $f$
has Lions derivative $h$ at $Z_0 = X(t_0)$ and $X : \mathbb{R} \to L^2(P; E)$ has derivative $Y$
within $s$ at $t_0$, then $t \mapsto f(\mathcal{L}(X(t)))$ has derivative
$\int \langle h(Z_0(\omega)), Y(\omega) \rangle \, dP(\omega)$ within $s$ at $t_0$. -/
theorem HasLionsDerivAt.hasDerivWithinAt_comp {f : TauCeti.WassersteinSpace 2 E → ℝ}
    {Z₀ Y : Lp E 2 P} {h : E → E} {X : ℝ → Lp E 2 P} {s : Set ℝ} {t₀ : ℝ}
    (hf : HasLionsDerivAt P f Z₀ h) (hX : HasDerivWithinAt X Y s t₀) (hX₀ : X t₀ = Z₀) :
    HasDerivWithinAt (fun t ↦ f (lawToWassersteinSpace (X t)))
      (∫ ω, ⟪h (Z₀ ω), Y ω⟫ ∂P) s t₀ := by
  obtain ⟨D, hD, -, hrep⟩ := hf
  have hcomp := hD.comp_hasDerivWithinAt_of_eq t₀ hX hX₀.symm
  simpa only [Function.comp_def, lionsLift_apply, hrep Y] using hcomp

/-- **Two-sided chain rule along an $L^2$-differentiable curve**. -/
theorem HasLionsDerivAt.hasDerivAt_comp {f : TauCeti.WassersteinSpace 2 E → ℝ}
    {Z₀ Y : Lp E 2 P} {h : E → E} {X : ℝ → Lp E 2 P} {t₀ : ℝ}
    (hf : HasLionsDerivAt P f Z₀ h) (hX : HasDerivAt X Y t₀) (hX₀ : X t₀ = Z₀) :
    HasDerivAt (fun t ↦ f (lawToWassersteinSpace (X t)))
      (∫ ω, ⟪h (Z₀ ω), Y ω⟫ ∂P) t₀ := by
  obtain ⟨D, hD, -, hrep⟩ := hf
  have hcomp := hD.comp_hasDerivAt_of_eq t₀ hX hX₀.symm
  simpa only [Function.comp_def, lionsLift_apply, hrep Y] using hcomp

/-- **Gâteaux variation formula along one-sided $L^2$-differentiable curves**: if $f$ has Lions
derivative $h$ at $Z_0$ and $\varepsilon^{-1} (X(\varepsilon) - Z_0) \to Y$ in $L^2(P; E)$ as
$\varepsilon \to 0^+$, then
$\varepsilon^{-1}(f(\mathcal{L}(X(\varepsilon))) - f(\mathcal{L}(Z_0))) \to
\int \langle h(Z_0(\omega)), Y(\omega) \rangle \, dP(\omega)$ as $\varepsilon \to 0^+$. -/
theorem HasLionsDerivAt.tendsto_slope_of_tendsto_L2 {f : TauCeti.WassersteinSpace 2 E → ℝ}
    {Z₀ Y : Lp E 2 P} {h : E → E} {X : ℝ → Lp E 2 P}
    (hf : HasLionsDerivAt P f Z₀ h)
    (hX : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (X ε - Z₀)) (𝓝[>] 0) (𝓝 Y)) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * (f (lawToWassersteinSpace (X ε)) -
        f (lawToWassersteinSpace Z₀))) (𝓝[>] 0) (𝓝 (∫ ω, ⟪h (Z₀ ω), Y ω⟫ ∂P)) := by
  let X' : ℝ → Lp E 2 P := Function.update X 0 Z₀
  have h0not : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := by simp
  have hslope : Tendsto (slope X' 0) (𝓝[Set.Ioi 0] 0) (𝓝 Y) := by
    refine hX.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    simp [slope, X', hεne]
  have hderivX' : HasDerivWithinAt X' Y (Set.Ioi 0) 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' h0not).mpr hslope
  have hderivComp : HasDerivWithinAt (fun t ↦ f (lawToWassersteinSpace (X' t)))
      (∫ ω, ⟪h (Z₀ ω), Y ω⟫ ∂P) (Set.Ioi 0) 0 :=
    hf.hasDerivWithinAt_comp hderivX' (by simp [X'])
  have htend := (hasDerivWithinAt_iff_tendsto_slope' h0not).mp hderivComp
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεne : ε ≠ 0 := ne_of_gt hε
  simp [slope, X', hεne, smul_eq_mul]

section C11b

variable [SecondCountableTopology E] [StandardBorelSpace E]

variable (P) in
/-- The bounded Lipschitz Lions-differentiable class $\mathbb{C}_b^{1,1}(\mathcal{P}_2(E))$:
a functional $f : \mathcal{P}_2(E) \to \mathbb{R}$ with Lions derivative field
$\partial f : \mathcal{P}_2(E) \to E \to E$ is in $\mathbb{C}_b^{1,1}(\mathcal{P}_2(E))$ if
$\partial f(\mathcal{L}(Z))$ is a Lions derivative of $f$ at every $Z \in L^2(\Omega, P; E)$ and
there exists a uniform constant $C \ge 0$ bounding both $\lVert \partial f(\mu, x) \rVert \le C$
and the joint Lipschitz modulus
$\lVert \partial f(\mu_1, x_1) - \partial f(\mu_2, x_2) \rVert \le
C (\mathrm{dist}(\mu_1, \mu_2) + \lVert x_1 - x_2 \rVert)$. -/
def IsLionsC11b (f : TauCeti.WassersteinSpace 2 E → ℝ)
    (df : TauCeti.WassersteinSpace 2 E → E → E) : Prop :=
  (∀ Z : Lp E 2 P, HasLionsDerivAt P f Z (df (lawToWassersteinSpace Z))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (∀ μ x, ‖df μ x‖ ≤ C) ∧
      (∀ μ₁ μ₂ x₁ x₂, ‖df μ₁ x₁ - df μ₂ x₂‖ ≤ C * (dist μ₁ μ₂ + ‖x₁ - x₂‖))

/-- Definitional unfolding of `IsLionsC11b`. -/
theorem isLionsC11b_def {f : TauCeti.WassersteinSpace 2 E → ℝ}
    {df : TauCeti.WassersteinSpace 2 E → E → E} :
    IsLionsC11b P f df ↔
      (∀ Z : Lp E 2 P, HasLionsDerivAt P f Z (df (lawToWassersteinSpace Z))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ (∀ μ x, ‖df μ x‖ ≤ C) ∧
          (∀ μ₁ μ₂ x₁ x₂, ‖df μ₁ x₁ - df μ₂ x₂‖ ≤ C * (dist μ₁ μ₂ + ‖x₁ - x₂‖)) := by
  unfold IsLionsC11b
  rfl

/-- Characterization of `IsLionsC11b` (identical to its definition). -/
theorem isLionsC11b_iff {f : TauCeti.WassersteinSpace 2 E → ℝ}
    {df : TauCeti.WassersteinSpace 2 E → E → E} :
    IsLionsC11b P f df ↔
      (∀ Z : Lp E 2 P, HasLionsDerivAt P f Z (df (lawToWassersteinSpace Z))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ (∀ μ x, ‖df μ x‖ ≤ C) ∧
          (∀ μ₁ μ₂ x₁ x₂, ‖df μ₁ x₁ - df μ₂ x₂‖ ≤ C * (dist μ₁ μ₂ + ‖x₁ - x₂‖)) :=
  isLionsC11b_def

/-- For any functional in $\mathbb{C}_b^{1,1}(\mathcal{P}_2(E))$, the spatial section
$x \mapsto \partial f(\mu, x)$ is globally Lipschitz with a constant independent of $\mu$. -/
theorem IsLionsC11b.lipschitz_deriv_x
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : IsLionsC11b P f df) :
    ∃ K : ℝ≥0, ∀ μ : TauCeti.WassersteinSpace 2 E, LipschitzWith K (df μ) := by
  obtain ⟨-, C, hC, -, hlip⟩ := hf
  refine ⟨⟨C, hC⟩, fun μ ↦ LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  have h := hlip μ μ x₁ x₂
  simp only [dist_self, zero_add] at h
  rw [dist_eq_norm, dist_eq_norm]
  exact h

end C11b

end LionsCalculus

/-! ### Section 3: Concrete Lions Derivatives on $\mathcal{P}_2(\mathbb{R})$ -/

section RealFunctionals

/-- Mean functional $\mu \mapsto \int_{\mathbb{R}} x \, d\mu(x)$ on $\mathcal{P}_2(\mathbb{R})$. -/
def wassersteinMean (μ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  ∫ x, x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)

/-- Second-moment functional $\mu \mapsto \int_{\mathbb{R}} x^2 \, d\mu(x)$ on
$\mathcal{P}_2(\mathbb{R})$. -/
def wassersteinSecondMoment (μ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  ∫ x, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)

/-- Variance functional $\mu \mapsto \int x^2 \, d\mu - (\int x \, d\mu)^2$ on
$\mathcal{P}_2(\mathbb{R})$. -/
def wassersteinVariance (μ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  wassersteinSecondMoment μ - (wassersteinMean μ) ^ 2

/-- Linear potential functional $\mu \mapsto \int_{\mathbb{R}} \varphi(x) \, d\mu(x)$ on
$\mathcal{P}_2(\mathbb{R})$. -/
def wassersteinLinearFunctional (φ : ℝ → ℝ) (μ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  ∫ x, φ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)

theorem wassersteinMean_def (μ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinMean μ = ∫ x, x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  unfold wassersteinMean
  rfl

theorem wassersteinSecondMoment_def (μ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinSecondMoment μ = ∫ x, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  unfold wassersteinSecondMoment
  rfl

theorem wassersteinVariance_def (μ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinVariance μ = wassersteinSecondMoment μ - (wassersteinMean μ) ^ 2 := by
  unfold wassersteinVariance
  rfl

theorem wassersteinLinearFunctional_def (φ : ℝ → ℝ) (μ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinLinearFunctional φ μ = ∫ x, φ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  unfold wassersteinLinearFunctional
  rfl

/-- Variance on $\mathcal{P}_2(\mathbb{R})$ equals `ProbabilityTheory.variance id μ`. -/
theorem wassersteinVariance_eq_variance (μ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinVariance μ =
      ProbabilityTheory.variance id ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    μ.hasFiniteMoment.memLp_id
  rw [ProbabilityTheory.variance_eq_sub hmem, wassersteinVariance_def,
    wassersteinSecondMoment_def, wassersteinMean_def]
  rfl

/-- Variance on $\mathcal{P}_2(\mathbb{R})$ is always nonnegative. -/
theorem wassersteinVariance_nonneg (μ : TauCeti.WassersteinSpace 2 ℝ) :
    0 ≤ wassersteinVariance μ := by
  rw [wassersteinVariance_eq_variance]
  exact ProbabilityTheory.variance_nonneg id _

/-- The underlying measure of `diracProba x` is `Measure.dirac x`. -/
@[simp]
theorem diracProba_toMeasure_eq {X : Type*} [MeasurableSpace X]
    (x : X) : ((diracProba x : ProbabilityMeasure X) : Measure X) = Measure.dirac x := by
  ext s hs
  rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]

/-- Canonical Dirac point mass $\delta_x$ in `TauCeti.WassersteinSpace 2 ℝ`. -/
def diracWasserstein (x : ℝ) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk (diracProba x)
    (by rw [diracProba_toMeasure_eq]; exact TauCeti.hasFiniteMoment_dirac 2 x)

/-- The underlying probability measure of `diracWasserstein x` is `diracProba x`. -/
@[simp]
theorem diracWasserstein_toProbabilityMeasure (x : ℝ) :
    (diracWasserstein x : ProbabilityMeasure ℝ) = diracProba x := by
  rw [diracWasserstein, TauCeti.WassersteinSpace.coe_mk]

/-- Constructor representation for `diracWasserstein`. -/
theorem diracWasserstein_def (x : ℝ) :
    diracWasserstein x =
      TauCeti.WassersteinSpace.mk (diracProba x)
        ((diracProba_toMeasure_eq x).symm ▸ TauCeti.hasFiniteMoment_dirac 2 x) := by
  apply TauCeti.WassersteinSpace.ext
  rw [diracWasserstein_toProbabilityMeasure, TauCeti.WassersteinSpace.coe_mk]

/-- The underlying measure of `diracWasserstein x` is `Measure.dirac x`. -/
theorem coe_diracWasserstein (x : ℝ) :
    ((diracWasserstein x : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac x := by
  rw [diracWasserstein_toProbabilityMeasure, diracProba_toMeasure_eq]

/-- Evaluation of `wassersteinMean` on `diracWasserstein x`. -/
@[simp]
theorem wassersteinMean_diracWasserstein (x : ℝ) :
    wassersteinMean (diracWasserstein x) = x := by
  rw [wassersteinMean_def, coe_diracWasserstein, integral_dirac]

/-- Evaluation of `wassersteinSecondMoment` on `diracWasserstein x`. -/
@[simp]
theorem wassersteinSecondMoment_diracWasserstein (x : ℝ) :
    wassersteinSecondMoment (diracWasserstein x) = x ^ 2 := by
  rw [wassersteinSecondMoment_def, coe_diracWasserstein, integral_dirac]

/-- Evaluation of `wassersteinVariance` on `diracWasserstein x`. -/
@[simp]
theorem wassersteinVariance_diracWasserstein (x : ℝ) :
    wassersteinVariance (diracWasserstein x) = 0 := by
  rw [wassersteinVariance_def, wassersteinSecondMoment_diracWasserstein,
    wassersteinMean_diracWasserstein, sub_self]

/-- Distance between two Dirac masses in `TauCeti.WassersteinSpace 2 ℝ` equals `|a - b|`. -/
theorem dist_diracWasserstein_diracWasserstein (a b : ℝ) :
    dist (diracWasserstein a) (diracWasserstein b) = |a - b| := by
  rw [TauCeti.WassersteinSpace.dist_def, coe_diracWasserstein, coe_diracWasserstein,
    TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Distance from $\mu \in \mathcal{P}_2(\mathbb{R})$ to $\delta_0$ equals
$\sqrt{\int x^2 \, d\mu(x)}$. -/
theorem dist_diracWasserstein_zero_eq_sqrt_secondMoment (μ : TauCeti.WassersteinSpace 2 ℝ) :
    dist μ (diracWasserstein 0) = Real.sqrt (wassersteinSecondMoment μ) := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    μ.hasFiniteMoment.memLp_id
  have h1 : TauCeti.wassersteinEDist 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Measure.dirac 0) =
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hEq : eLpNorm (fun x : ℝ ↦ edist x (0 : ℝ)) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        eLpNorm (fun x : ℝ ↦ x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
      refine eLpNorm_congr_eNorm_ae
        (measurable_edist_left.aemeasurable.aestronglyMeasurable) hmem.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      simp [eDist_eq_eNorm_sub]
    rw [hEq]
    simpa only [ENNReal.toReal_ofNat] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        hmem.aestronglyMeasurable
  have h2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (wassersteinSecondMoment μ) := by
    rw [wassersteinSecondMoment_def,
      ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hm2_nonneg : 0 ≤ wassersteinSecondMoment μ := by
    rw [wassersteinSecondMoment_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [TauCeti.WassersteinSpace.dist_def, coe_diracWasserstein, h1, h2, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hm2_nonneg, Real.sqrt_eq_rpow]

section RealLions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Lions lift of `wassersteinMean` evaluates to the expectation $\int Z \, dP$. -/
@[simp]
theorem wassersteinMean_lawToWassersteinSpace (Z : Lp ℝ 2 P) :
    wassersteinMean (lawToWassersteinSpace Z) = ∫ ω, Z ω ∂P := by
  rw [wassersteinMean_def, coe_lawToWassersteinSpace]
  exact integral_map (Lp.aestronglyMeasurable Z).aemeasurable aestronglyMeasurable_id

/-- The Lions lift of `wassersteinSecondMoment` evaluates to $\int Z^2 \, dP$. -/
@[simp]
theorem wassersteinSecondMoment_lawToWassersteinSpace (Z : Lp ℝ 2 P) :
    wassersteinSecondMoment (lawToWassersteinSpace Z) = ∫ ω, Z ω ^ 2 ∂P := by
  rw [wassersteinSecondMoment_def, coe_lawToWassersteinSpace,
    integral_map (Lp.aestronglyMeasurable Z).aemeasurable (by fun_prop)]

/-- The Lions lift of `wassersteinVariance` coincides with `ProbabilityTheory.variance Z P`. -/
@[simp]
theorem wassersteinVariance_lawToWassersteinSpace_eq_variance (Z : Lp ℝ 2 P) :
    wassersteinVariance (lawToWassersteinSpace Z) = ProbabilityTheory.variance Z P := by
  rw [wassersteinVariance_def, wassersteinSecondMoment_lawToWassersteinSpace,
    wassersteinMean_lawToWassersteinSpace, ProbabilityTheory.variance_eq_sub (Lp.memLp Z)]
  rfl

/-- The Lions lift of `wassersteinVariance` equals the centered second moment
$\int (Z(\omega) - \int Z \, dP)^2 \, dP(\omega)$. -/
theorem wassersteinVariance_lawToWassersteinSpace (Z : Lp ℝ 2 P) :
    wassersteinVariance (lawToWassersteinSpace Z) = ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P := by
  rw [wassersteinVariance_lawToWassersteinSpace_eq_variance,
    ProbabilityTheory.variance_eq_integral (Lp.aestronglyMeasurable Z).aemeasurable]

/-- The Lions lift of `wassersteinLinearFunctional φ` evaluates to $\int \varphi(Z(\omega)) \, dP$
whenever $\varphi$ is strongly measurable with respect to the law of $Z$. -/
theorem wassersteinLinearFunctional_lawToWassersteinSpace {φ : ℝ → ℝ} (Z : Lp ℝ 2 P)
    (hφ : AEStronglyMeasurable φ (P.map Z)) :
    wassersteinLinearFunctional φ (lawToWassersteinSpace Z) = ∫ ω, φ (Z ω) ∂P := by
  rw [wassersteinLinearFunctional_def, coe_lawToWassersteinSpace,
    integral_map (Lp.aestronglyMeasurable Z).aemeasurable hφ]

variable (P) in
/-- Continuous linear functional on $L^2(\Omega, P; \mathbb{R})$ computing
$\xi \mapsto \int \xi \, dP$, constructed as the inner product with the constant $1$ function. -/
private def meanCLM : Lp ℝ 2 P →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)))

private lemma meanCLM_apply (ξ : Lp ℝ 2 P) : meanCLM P ξ = ∫ ω, ξ ω ∂P := by
  rw [meanCLM, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω hω
  rw [hω, Real.inner_apply, one_mul]

/-- Exact Fréchet Lions derivative of `wassersteinMean`:
$\partial_\mu (\mathrm{mean})(\mu, x) = 1$. -/
theorem hasLionsDerivAt_wassersteinMean (Z₀ : Lp ℝ 2 P) :
    HasLionsDerivAt P wassersteinMean Z₀ (fun _ ↦ 1) := by
  refine ⟨meanCLM P, ?_, memLp_const (1 : ℝ), fun ξ ↦ ?_⟩
  · have hEq : lionsLift P wassersteinMean = meanCLM P := by
      ext Z
      rw [lionsLift_apply, wassersteinMean_lawToWassersteinSpace, meanCLM_apply]
    rw [hEq]
    exact (meanCLM P).hasFDerivAt
  · rw [meanCLM_apply]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.inner_apply, one_mul]

/-- `wassersteinMean` belongs to $\mathbb{C}_b^{1,1}(\mathcal{P}_2(\mathbb{R}))$ with constant
Lions derivative $1$. -/
theorem isLionsC11b_wassersteinMean :
    IsLionsC11b P wassersteinMean (fun _ _ ↦ (1 : ℝ)) := by
  refine ⟨fun Z ↦ hasLionsDerivAt_wassersteinMean Z, 1, zero_le_one, fun _ _ ↦ by simp,
    fun μ₁ μ₂ x₁ x₂ ↦ ?_⟩
  simp only [sub_self, norm_zero, one_mul]
  exact add_nonneg dist_nonneg (norm_nonneg _)

/-- Exact Fréchet Lions derivative of `wassersteinSecondMoment`:
$\partial_\mu (\int x^2 \, d\mu)(\mu, x) = 2x$. -/
theorem hasLionsDerivAt_wassersteinSecondMoment (Z₀ : Lp ℝ 2 P) :
    HasLionsDerivAt P wassersteinSecondMoment Z₀ (fun x ↦ 2 * x) := by
  have hnorm : HasFDerivAt (fun Z : Lp ℝ 2 P ↦ ‖Z‖ ^ 2) (2 • innerSL ℝ Z₀) Z₀ :=
    (hasStrictFDerivAt_norm_sq Z₀).hasFDerivAt
  have hEq : lionsLift P wassersteinSecondMoment = fun Z : Lp ℝ 2 P ↦ ‖Z‖ ^ 2 := by
    ext Z
    rw [lionsLift_apply, wassersteinSecondMoment_lawToWassersteinSpace,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.inner_apply, sq]
  refine ⟨2 • innerSL ℝ Z₀, hEq ▸ hnorm, (Lp.memLp Z₀).const_mul 2, fun ξ ↦ ?_⟩
  rw [smul_apply, innerSL_apply_apply, L2.inner_def, nsmul_eq_mul, Nat.cast_ofNat,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.inner_apply, Real.inner_apply]
  ring

/-- Exact Fréchet Lions derivative of `wassersteinVariance`:
$\partial_\mu \mathrm{Var}(\mu, x) = 2(x - \mathrm{mean}(\mu))$. -/
theorem hasLionsDerivAt_wassersteinVariance (Z₀ : Lp ℝ 2 P) :
    HasLionsDerivAt P wassersteinVariance Z₀
      (fun x ↦ 2 * (x - wassersteinMean (lawToWassersteinSpace Z₀))) := by
  have hsq := hasLionsDerivAt_wassersteinSecondMoment (P := P) Z₀
  have hm := hasLionsDerivAt_wassersteinMean (P := P) Z₀
  obtain ⟨D₂, hD₂, hm₂, hrep₂⟩ := hsq
  obtain ⟨D₁, hD₁, -, hrep₁⟩ := hm
  let m₀ : ℝ := wassersteinMean (lawToWassersteinSpace Z₀)
  have hpow : HasFDerivAt (fun Z : Lp ℝ 2 P ↦ (lionsLift P wassersteinMean Z) ^ 2)
      ((2 * m₀) • D₁) Z₀ := by
    have h := (hasDerivAt_pow 2 m₀).comp_hasFDerivAt_of_eq Z₀ hD₁ rfl
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h
  have hvarEq : lionsLift P wassersteinVariance =
      fun Z : Lp ℝ 2 P ↦ lionsLift P wassersteinSecondMoment Z -
        (lionsLift P wassersteinMean Z) ^ 2 := by
    ext Z
    simp [lionsLift_apply, wassersteinVariance_def]
  refine ⟨D₂ - (2 * m₀) • D₁, hvarEq ▸ hD₂.sub hpow, ?_, fun ξ ↦ ?_⟩
  · have hmem : MemLp (fun ω ↦ 2 * Z₀ ω - 2 * m₀) 2 P :=
      ((Lp.memLp Z₀).const_mul 2).sub (memLp_const (2 * m₀))
    exact hmem.ae_eq (.of_forall fun ω ↦ by dsimp; ring)
  · have hint₁ : Integrable (fun ω ↦ ⟪2 * Z₀ ω, ξ ω⟫) P := by
      refine (L2.integrable_inner (hm₂.toLp _) ξ).congr ?_
      filter_upwards [hm₂.coeFn_toLp] with ω hω
      rw [hω]
    have hint₂ : Integrable (fun ω ↦ (2 * m₀) * ⟪(1 : ℝ), ξ ω⟫) P :=
      ((Lp.memLp ξ).integrable one_le_two |>.const_inner (1 : ℝ)).const_mul (2 * m₀)
    rw [sub_apply, smul_apply, smul_eq_mul,
      hrep₂ ξ, hrep₁ ξ, ← integral_const_mul, ← integral_sub hint₁ hint₂]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.inner_apply, Real.inner_apply, Real.inner_apply]
    ring

/-- Exact Fréchet Lions derivative of the half-variance functional
$\mu \mapsto \frac{1}{2} \mathrm{Var}(\mu)$:
$\partial_\mu (\frac{1}{2} \mathrm{Var})(\mu, x) = x - \mathrm{mean}(\mu)$. -/
theorem hasLionsDerivAt_half_wassersteinVariance (Z₀ : Lp ℝ 2 P) :
    HasLionsDerivAt P (fun μ ↦ (1 / 2 : ℝ) * wassersteinVariance μ) Z₀
      (fun x ↦ x - wassersteinMean (lawToWassersteinSpace Z₀)) := by
  have h := (hasLionsDerivAt_wassersteinVariance (P := P) Z₀).const_mul (1 / 2 : ℝ)
  have hfn :
      (fun x : ℝ ↦ (1 / 2 : ℝ) • (2 * (x - wassersteinMean (lawToWassersteinSpace Z₀)))) =
      fun x : ℝ ↦ x - wassersteinMean (lawToWassersteinSpace Z₀) := by
    ext x
    simp only [smul_eq_mul]
    ring
  rwa [hfn] at h

/-- Pointwise quadratic Taylor remainder bound for a differentiable real function with
$K$-Lipschitz derivative. -/
private lemma abs_sub_sub_mul_le_of_lipschitzWith_deriv {φ φ' : ℝ → ℝ} {K : ℝ≥0}
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) (hlip : LipschitzWith K φ') (x y : ℝ) :
    |φ (x + y) - φ x - φ' x * y| ≤ (K : ℝ) * y ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ t - φ' x * t
  have hgderiv :
      ∀ t ∈ Set.uIcc x (x + y), HasDerivWithinAt g (φ' t - φ' x) (Set.uIcc x (x + y)) t :=
    fun t _ ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ φ' x * s) (φ' x) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (φ' x)
      exact ((hderiv t).sub hm).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc x (x + y), ‖φ' t - φ' x‖ ≤ (K : ℝ) * |y| := by
    intro t ht
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    have hdt := hlip.dist_le_mul t x
    refine hdt.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [Real.dist_eq]
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have hmvt := (convex_uIcc x (x + y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hgderiv hbound Set.left_mem_uIcc Set.right_mem_uIcc
  have hdiff : g (x + y) - g x = φ (x + y) - φ x - φ' x * y := by
    simp only [g]
    ring
  rw [hdiff, Real.norm_eq_abs, add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]
    at hmvt
  exact hmvt

/-- Exact Fréchet Lions derivative of a linear potential functional
$\mu \mapsto \int \varphi(x) \, d\mu(x)$ whenever $\varphi : \mathbb{R} \to \mathbb{R}$ has a
bounded globally Lipschitz derivative $\varphi'$. -/
theorem hasLionsDerivAt_wassersteinLinearFunctional {φ φ' : ℝ → ℝ} {K : ℝ≥0} {M : ℝ}
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) (hlip : LipschitzWith K φ')
    (hbound : ∀ x, |φ' x| ≤ M) (Z₀ : Lp ℝ 2 P) :
    HasLionsDerivAt P (wassersteinLinearFunctional φ) Z₀ φ' := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound 0)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hφ_lip : LipschitzWith ⟨M, hM⟩ φ :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ by
      rw [(hderiv x).deriv]
      exact mod_cast hbound x
  have hφ_int (Z : Lp ℝ 2 P) : Integrable (fun ω ↦ φ (Z ω)) P := by
    have hZ₁ : Integrable (fun ω ↦ |Z ω|) P := ((Lp.memLp Z).integrable one_le_two).abs
    refine ((integrable_const |φ 0|).add (hZ₁.const_mul M)).mono'
      (hφ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Z)) (.of_forall fun ω ↦ ?_)
    have hdist : |φ (Z ω) - φ 0| ≤ M * |Z ω| := by
      have hd := hφ_lip.dist_le_mul (Z ω) 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
      exact hd
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith [abs_sub_abs_le_abs_sub (φ (Z ω)) (φ 0), hdist]
  have hφ'mem : MemLp (fun ω ↦ φ' (Z₀ ω)) 2 P :=
    MemLp.of_bound (hlip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Z₀)) M
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbound (Z₀ ω))
  let D : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (hφ'mem.toLp (fun ω ↦ φ' (Z₀ ω)))
  have hDrep (ξ : Lp ℝ 2 P) : D ξ = ∫ ω, φ' (Z₀ ω) * ξ ω ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ'mem.coeFn_toLp] with ω hω
    rw [hω, Real.inner_apply]
  have hFDeriv : HasFDerivAt (lionsLift P (wassersteinLinearFunctional φ)) D Z₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < c / ((K : ℝ) + 1) := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 P) hpos] with ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    have hlift (Z : Lp ℝ 2 P) :
        lionsLift P (wassersteinLinearFunctional φ) Z = ∫ ω, φ (Z ω) ∂P := by
      rw [lionsLift_apply, wassersteinLinearFunctional_lawToWassersteinSpace Z
        hφ_cont.aestronglyMeasurable]
    rw [hlift (Z₀ + ξ), hlift Z₀, hDrep ξ]
    have hint_lin : Integrable (fun ω ↦ φ' (Z₀ ω) * ξ ω) P := by
      refine (L2.integrable_inner (hφ'mem.toLp _) ξ).congr ?_
      filter_upwards [hφ'mem.coeFn_toLp] with ω hω
      rw [hω, Real.inner_apply]
    have hdiff : ∫ ω, φ ((Z₀ + ξ) ω) ∂P - ∫ ω, φ (Z₀ ω) ∂P - ∫ ω, φ' (Z₀ ω) * ξ ω ∂P =
        ∫ ω, (φ (Z₀ ω + ξ ω) - φ (Z₀ ω) - φ' (Z₀ ω) * ξ ω) ∂P := by
      have hsub_int : Integrable (fun ω ↦ φ ((Z₀ + ξ) ω) - φ (Z₀ ω)) P :=
        (hφ_int (Z₀ + ξ)).sub (hφ_int Z₀)
      rw [← integral_sub (hφ_int (Z₀ + ξ)) (hφ_int Z₀),
        ← integral_sub hsub_int hint_lin]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add Z₀ ξ] with ω hω
      rw [hω, Pi.add_apply]
    rw [hdiff]
    have hξ_sq : ∫ ω, (ξ ω) ^ 2 ∂P = ‖ξ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.inner_apply, sq]
    have hnorm_le : ‖∫ ω, (φ (Z₀ ω + ξ ω) - φ (Z₀ ω) - φ' (Z₀ ω) * ξ ω) ∂P‖ ≤
        (K : ℝ) * ‖ξ‖ ^ 2 := by
      calc ‖∫ ω, (φ (Z₀ ω + ξ ω) - φ (Z₀ ω) - φ' (Z₀ ω) * ξ ω) ∂P‖
          ≤ ∫ ω, ‖φ (Z₀ ω + ξ ω) - φ (Z₀ ω) - φ' (Z₀ ω) * ξ ω‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (K : ℝ) * (ξ ω) ^ 2 ∂P := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((Lp.memLp ξ).integrable_sq.const_mul (K : ℝ)) (.of_forall fun ω ↦ ?_)
            simpa only [Real.norm_eq_abs] using
              abs_sub_sub_mul_le_of_lipschitzWith_deriv hderiv hlip (Z₀ ω) (ξ ω)
        _ = (K : ℝ) * ∫ ω, (ξ ω) ^ 2 ∂P := integral_const_mul _ _
        _ = (K : ℝ) * ‖ξ‖ ^ 2 := by rw [hξ_sq]
    refine hnorm_le.trans ?_
    have hK_le : (K : ℝ) * ‖ξ‖ ≤ c := by
      have h1 : ‖ξ‖ * ((K : ℝ) + 1) ≤ c := ((lt_div_iff₀ (by positivity)).mp hξ).le
      nlinarith [norm_nonneg ξ]
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK_le (norm_nonneg ξ)
  refine ⟨D, hFDeriv, hφ'mem, fun ξ ↦ ?_⟩
  rw [hDrep ξ]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.inner_apply]

/-- A linear potential functional with bounded globally Lipschitz derivative belongs to
$\mathbb{C}_b^{1,1}(\mathcal{P}_2(\mathbb{R}))$. -/
theorem isLionsC11b_wassersteinLinearFunctional {φ φ' : ℝ → ℝ} {K : ℝ≥0} {M : ℝ}
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) (hlip : LipschitzWith K φ')
    (hbound : ∀ x, |φ' x| ≤ M) :
    IsLionsC11b P (wassersteinLinearFunctional φ) (fun _ x ↦ φ' x) := by
  refine ⟨fun Z ↦ hasLionsDerivAt_wassersteinLinearFunctional hderiv hlip hbound Z,
    max M (K : ℝ), le_max_of_le_right K.coe_nonneg,
    fun _ x ↦ by
      rw [Real.norm_eq_abs]
      exact (hbound x).trans (le_max_left _ _),
    fun μ₁ μ₂ x₁ x₂ ↦ ?_⟩
  rw [Real.norm_eq_abs, ← Real.dist_eq]
  calc dist (φ' x₁) (φ' x₂) ≤ (K : ℝ) * dist x₁ x₂ := hlip.dist_le_mul x₁ x₂
    _ = (K : ℝ) * ‖x₁ - x₂‖ := by rw [dist_eq_norm]
    _ ≤ max M (K : ℝ) * ‖x₁ - x₂‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    _ ≤ max M (K : ℝ) * (dist μ₁ μ₂ + ‖x₁ - x₂‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg)
        (le_max_of_le_right K.coe_nonneg)

/-- **Combined mean-variance plus linear potential Lions derivative**: for any
$\lambda \in \mathbb{R}$ and differentiable $\varphi : \mathbb{R} \to \mathbb{R}$ with bounded
globally Lipschitz derivative $\varphi'$, the functional
$\mu \mapsto \frac{\lambda}{2} \mathrm{Var}(\mu) - \mathrm{mean}(\mu) + \int \varphi \, d\mu$
has exact Fréchet Lions derivative
$x \mapsto \lambda (x - \mathrm{mean}(\mathcal{L}(Z_0))) - 1 + \varphi'(x)$. -/
theorem hasLionsDerivAt_mvLinearCost (lam : ℝ) {φ φ' : ℝ → ℝ} {K : ℝ≥0} {M : ℝ}
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) (hlip : LipschitzWith K φ')
    (hbound : ∀ x, |φ' x| ≤ M) (Z₀ : Lp ℝ 2 P) :
    HasLionsDerivAt P
      (fun μ ↦ (lam / 2) * wassersteinVariance μ - wassersteinMean μ +
        wassersteinLinearFunctional φ μ) Z₀
      (fun x ↦ lam * (x - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 + φ' x) := by
  have h1 := (hasLionsDerivAt_half_wassersteinVariance (P := P) Z₀).const_mul lam
  have h2 := hasLionsDerivAt_wassersteinMean (P := P) Z₀
  have h3 := hasLionsDerivAt_wassersteinLinearFunctional (P := P) hderiv hlip hbound Z₀
  have hcomb := (h1.sub h2).add h3
  have hfun : (fun μ ↦ lam * ((1 / 2 : ℝ) * wassersteinVariance μ) - wassersteinMean μ +
      wassersteinLinearFunctional φ μ) =
      (fun μ ↦ (lam / 2) * wassersteinVariance μ - wassersteinMean μ +
        wassersteinLinearFunctional φ μ) := by
    ext μ
    ring
  have hder :
      (fun x : ℝ ↦ lam • (x - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 + φ' x) =
      (fun x : ℝ ↦ lam * (x - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 + φ' x) := by
    ext x
    simp [smul_eq_mul]
  rwa [hfun, hder] at hcomb

/-- **Kantorovich dual lower envelope for $W_2^2$**: if $(\varphi, \psi)$ is dual-feasible for the
quadratic cost $(x - y)^2$ on $\mathbb{R} \times \mathbb{R}$, then for every
$\mu, \mu_A \in \mathcal{P}_2(\mathbb{R})$ against which $\varphi$ and $\psi$ are integrable,
$\int \varphi \, d\mu + \int \psi \, d\mu_A \le \mathrm{dist}(\mu, \mu_A)^2$. -/
theorem kantorovich_lower_envelope_wassersteinDist_sq
    {φ ψ : ℝ → ℝ} (hfeas : ∀ x y : ℝ, φ x + ψ y ≤ (x - y) ^ 2)
    (μ μA : TauCeti.WassersteinSpace 2 ℝ)
    (hφ : Integrable φ ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hψ : Integrable ψ ((μA : ProbabilityMeasure ℝ) : Measure ℝ)) :
    wassersteinLinearFunctional φ μ + wassersteinLinearFunctional ψ μA ≤ dist μ μA ^ 2 := by
  have hcost : ∀ z : ℝ × ℝ,
      ENNReal.ofReal ((z.1 - z.2) ^ 2) = edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := fun z ↦ by
    rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  have hdf : TauCeti.DualFeasible
      (fun z : ℝ × ℝ ↦ ((edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal : ℝ≥0∞) : EReal)) φ ψ := by
    refine TauCeti.dualFeasible_iff_ofReal_add_le.mpr fun x y ↦ ?_
    rw [← hcost (x, y)]
    exact ENNReal.ofReal_le_ofReal (hfeas x y)
  have hbridge := TauCeti.wassersteinEDist_rpow_eq_transportCost (X := ℝ) (p := 2)
    measurable_edist two_ne_zero ENNReal.ofNat_ne_top
    ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ((μA : ProbabilityMeasure ℝ) : Measure ℝ)
  have hne : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal)
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ((μA : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ := by
    rw [← hbridge]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ μA)
  have hle := hdf.kantorovichDualValue_le_toReal_transportCost hne hφ hψ
  rw [TauCeti.kantorovichDualValue_def, ← hbridge, ENNReal.toReal_ofNat, ENNReal.rpow_two,
    ENNReal.toReal_pow] at hle
  simpa only [wassersteinLinearFunctional_def, TauCeti.WassersteinSpace.dist_def] using hle

/-- **Variational lower-envelope comparison for mean-variance + $W_2^2$**: if $(\varphi, \psi)$ is
quadratic-cost feasible and attains
$W_2(\mu_0, \mu_A)^2 = \int \varphi \, d\mu_0 + \int \psi \, d\mu_A$, then the linearized
functional $g_{\mathrm{lin}}(\mu) = \frac{\lambda}{2} \mathrm{Var}(\mu) -
\mathrm{mean}(\mu) + \int \varphi \, d\mu$ lies below
$g_A(\mu) = \frac{\lambda}{2} \mathrm{Var}(\mu) - \mathrm{mean}(\mu) + W_2(\mu, \mu_A)^2$ in
increments from $\mu_0$:
$g_{\mathrm{lin}}(\mu) - g_{\mathrm{lin}}(\mu_0) \le g_A(\mu) - g_A(\mu_0)$. -/
theorem mv_wasserstein_lower_envelope (lam : ℝ) {φ ψ : ℝ → ℝ}
    (hfeas : ∀ x y : ℝ, φ x + ψ y ≤ (x - y) ^ 2)
    {μ₀ μ μA : TauCeti.WassersteinSpace 2 ℝ}
    (hφ : Integrable φ ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hψ : Integrable ψ ((μA : ProbabilityMeasure ℝ) : Measure ℝ))
    (hattain : wassersteinLinearFunctional φ μ₀ + wassersteinLinearFunctional ψ μA =
      dist μ₀ μA ^ 2) :
    ((lam / 2) * wassersteinVariance μ - wassersteinMean μ + wassersteinLinearFunctional φ μ) -
      ((lam / 2) * wassersteinVariance μ₀ - wassersteinMean μ₀ +
        wassersteinLinearFunctional φ μ₀) ≤
    ((lam / 2) * wassersteinVariance μ - wassersteinMean μ + dist μ μA ^ 2) -
      ((lam / 2) * wassersteinVariance μ₀ - wassersteinMean μ₀ + dist μ₀ μA ^ 2) := by
  have hlow := kantorovich_lower_envelope_wassersteinDist_sq hfeas μ μA hφ hψ
  linarith

/-- **Exact Lions derivative of the mean-variance plus $W_2^2$ objective**: whenever
$\mu \mapsto W_2(\mu, \mu_A)^2$ has Lions derivative $\varphi'$ at $Z_0$, the combined functional
$g_A(\mu) = \frac{\lambda}{2} \mathrm{Var}(\mu) - \mathrm{mean}(\mu) + W_2(\mu, \mu_A)^2$ has
Lions derivative $x \mapsto \lambda (x - \mathrm{mean}(\mathcal{L}(Z_0))) - 1 + \varphi'(x)$. -/
theorem hasLionsDerivAt_mvWassersteinCost (lam : ℝ) (μA : TauCeti.WassersteinSpace 2 ℝ)
    {Z₀ : Lp ℝ 2 P} {φ' : ℝ → ℝ}
    (hW : HasLionsDerivAt P (fun μ : TauCeti.WassersteinSpace 2 ℝ ↦ dist μ μA ^ 2) Z₀ φ') :
    HasLionsDerivAt P
      (fun μ ↦ (lam / 2) * wassersteinVariance μ - wassersteinMean μ + dist μ μA ^ 2) Z₀
      (fun x ↦ lam * (x - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 + φ' x) := by
  have h1 := (hasLionsDerivAt_half_wassersteinVariance (P := P) Z₀).const_mul lam
  have h2 := hasLionsDerivAt_wassersteinMean (P := P) Z₀
  have hcomb := (h1.sub h2).add hW
  have hfun : (fun μ ↦ lam * ((1 / 2 : ℝ) * wassersteinVariance μ) - wassersteinMean μ +
      dist μ μA ^ 2) =
      (fun μ ↦ (lam / 2) * wassersteinVariance μ - wassersteinMean μ + dist μ μA ^ 2) := by
    ext μ
    ring
  have hder :
      (fun x : ℝ ↦ lam • (x - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 + φ' x) =
      (fun x : ℝ ↦ lam * (x - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 + φ' x) := by
    ext x
    simp [smul_eq_mul]
  rwa [hfun, hder] at hcomb

/-- **Exact Gâteaux variation of the mean-variance plus $W_2^2$ objective along an
$L^2$-differentiable curve**: under `HasLionsDerivAt` of $W_2(\cdot, \mu_A)^2$ with derivative
$\varphi'$ at $Z_0$, for any curve $X : \mathbb{R} \to L^2(P; \mathbb{R})$ with
$\varepsilon^{-1}(X(\varepsilon) - Z_0) \to Y$ in $L^2(P)$ as $\varepsilon \to 0^+$, the right
difference quotient of $g_A(\mathcal{L}(X(\varepsilon)))$ converges to the $L^2(P)$ pairing
$\int (\lambda (Z_0(\omega) - \mathbb{E}[Z_0]) - 1 + \varphi'(Z_0(\omega))) Y(\omega) \, dP$. -/
theorem tendsto_slope_mvWassersteinCost_of_tendsto_L2 (lam : ℝ)
    (μA : TauCeti.WassersteinSpace 2 ℝ) {Z₀ Y : Lp ℝ 2 P} {φ' : ℝ → ℝ}
    {X : ℝ → Lp ℝ 2 P}
    (hW : HasLionsDerivAt P (fun μ : TauCeti.WassersteinSpace 2 ℝ ↦ dist μ μA ^ 2) Z₀ φ')
    (hX : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (X ε - Z₀)) (𝓝[>] 0) (𝓝 Y)) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ *
        (((lam / 2) * wassersteinVariance (lawToWassersteinSpace (X ε)) -
            wassersteinMean (lawToWassersteinSpace (X ε)) +
            dist (lawToWassersteinSpace (X ε)) μA ^ 2) -
          ((lam / 2) * wassersteinVariance (lawToWassersteinSpace Z₀) -
            wassersteinMean (lawToWassersteinSpace Z₀) +
            dist (lawToWassersteinSpace Z₀) μA ^ 2)))
      (𝓝[>] 0)
      (𝓝 (∫ ω, (lam * (Z₀ ω - ∫ ω', Z₀ ω' ∂P) - 1 + φ' (Z₀ ω)) * Y ω ∂P)) := by
  have hL := (hasLionsDerivAt_mvWassersteinCost lam μA hW).tendsto_slope_of_tendsto_L2 hX
  have heq : (∫ ω, ⟪lam * (Z₀ ω - wassersteinMean (lawToWassersteinSpace Z₀)) - 1 +
      φ' (Z₀ ω), Y ω⟫ ∂P) =
      ∫ ω, (lam * (Z₀ ω - ∫ ω', Z₀ ω' ∂P) - 1 + φ' (Z₀ ω)) * Y ω ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [wassersteinMean_lawToWassersteinSpace, Real.inner_apply]
  rwa [heq] at hL

end RealLions

end RealFunctionals

/-! ### Section 4: Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Uniform probability measure $\frac{1}{2} \delta_{\mathrm{false}} +
\frac{1}{2} \delta_{\mathrm{true}}$ on the two-point space `Bool`. -/
def lionsBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance instIsProbabilityMeasureLionsBool : IsProbabilityMeasure lionsBoolMeasure := by
  refine ⟨?_⟩
  simp only [lionsBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_boolUniformMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂lionsBoolMeasure = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hint_f : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false) :=
    (integrable_dirac (by simp : ‖f false‖ₑ < ∞)).smul_measure
      (ENNReal.inv_ne_top.mpr two_ne_zero)
  have hint_t : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac true) :=
    (integrable_dirac (by simp : ‖f true‖ₑ < ∞)).smul_measure
      (ENNReal.inv_ne_top.mpr two_ne_zero)
  rw [lionsBoolMeasure, integral_add_measure hint_f hint_t, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma boolUniformMeasure_singleton_true_ne_zero :
    lionsBoolMeasure {true} ≠ 0 := by
  rw [lionsBoolMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]
  have hft : false ∉ ({true} : Set Bool) := by decide
  have htt : true ∈ ({true} : Set Bool) := Set.mem_singleton true
  rw [Set.indicator_of_notMem hft, Set.indicator_of_mem htt, Pi.one_apply, mul_zero, zero_add,
    mul_one]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

private def rademacherScaled (R : ℝ) (b : Bool) : ℝ :=
  if b then R else -R

private lemma memLp_rademacherScaled {R : ℝ} (hR : 0 ≤ R) :
    MemLp (rademacherScaled R) 2 lionsBoolMeasure :=
  MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) R (.of_forall fun b ↦ by
    cases b
    · simp only [rademacherScaled, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg hR, le_rfl]
    · simp only [rademacherScaled, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg hR, le_rfl])

private def rademacherLp {R : ℝ} (hR : 0 ≤ R) : Lp ℝ 2 lionsBoolMeasure :=
  (memLp_rademacherScaled hR).toLp (rademacherScaled R)

private lemma coeFn_rademacherLp {R : ℝ} (hR : 0 ≤ R) :
    (rademacherLp hR : Bool → ℝ) =ᵐ[lionsBoolMeasure] rademacherScaled R :=
  (memLp_rademacherScaled hR).coeFn_toLp

private lemma wassersteinMean_rademacherLp {R : ℝ} (hR : 0 ≤ R) :
    wassersteinMean (lawToWassersteinSpace (rademacherLp hR)) = 0 := by
  rw [wassersteinMean_lawToWassersteinSpace, integral_congr_ae (coeFn_rademacherLp hR),
    integral_boolUniformMeasure, rademacherScaled, rademacherScaled]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private lemma ae_boolUniformMeasure_true {p : Bool → Prop}
    (hp : ∀ᵐ b ∂lionsBoolMeasure, p b) : p true := by
  by_contra hnot
  have hsub : {true} ⊆ {b : Bool | ¬ p b} := by
    intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    exact hnot
  exact boolUniformMeasure_singleton_true_ne_zero (measure_mono_null hsub (ae_iff.mp hp))

/-- **Active positive witness**: on the nontrivial two-point uniform probability space
`(Bool, lionsBoolMeasure)`, the Rademacher random variable $Z_0(\mathrm{false}) = -1$,
$Z_0(\mathrm{true}) = 1$ has variance $1$ and an explicit nonvanishing Lions derivative
$\partial_\mu \mathrm{Var}(\mathcal{L}(Z_0), x) = 2x$ with nonzero directional variation
$\int \langle 2 Z_0, Z_0 \rangle \, dP = 2 \ne 0$. -/
theorem exists_hasLionsDerivAt_wassersteinVariance_ne_zero :
    ∃ (Z₀ : Lp ℝ 2 lionsBoolMeasure) (h : ℝ → ℝ),
      HasLionsDerivAt lionsBoolMeasure wassersteinVariance Z₀ h ∧
      wassersteinVariance (lawToWassersteinSpace Z₀) = 1 ∧
      ∫ b, ⟪h (Z₀ b), Z₀ b⟫ ∂lionsBoolMeasure = 2 := by
  have hZ₀_ae := coeFn_rademacherLp zero_le_one
  have hmean := wassersteinMean_rademacherLp zero_le_one
  have hsq : wassersteinSecondMoment (lawToWassersteinSpace (rademacherLp zero_le_one)) = 1 := by
    rw [wassersteinSecondMoment_lawToWassersteinSpace,
      integral_congr_ae (hZ₀_ae.mono fun b hb ↦ by rw [hb]), integral_boolUniformMeasure]
    norm_num [rademacherScaled]
  have hvar : wassersteinVariance (lawToWassersteinSpace (rademacherLp zero_le_one)) = 1 := by
    rw [wassersteinVariance_def, hsq, hmean]
    norm_num
  have hL := hasLionsDerivAt_wassersteinVariance (P := lionsBoolMeasure)
    (rademacherLp zero_le_one)
  have hder :
      (fun x : ℝ ↦ 2 * (x - wassersteinMean (lawToWassersteinSpace (rademacherLp zero_le_one)))) =
      fun x : ℝ ↦ 2 * x := by
    ext x
    rw [hmean, sub_zero]
  rw [hder] at hL
  refine ⟨rademacherLp zero_le_one, fun x ↦ 2 * x, hL, hvar, ?_⟩
  have hint_eq : (fun b ↦ ⟪2 * rademacherLp zero_le_one b, rademacherLp zero_le_one b⟫)
      =ᵐ[lionsBoolMeasure]
      fun b ↦ 2 * rademacherScaled 1 b * rademacherScaled 1 b := by
    filter_upwards [hZ₀_ae] with b hb
    rw [Real.inner_apply, hb]
  rw [integral_congr_ae hint_eq, integral_boolUniformMeasure]
  norm_num [rademacherScaled]

/-- **Positive witness for `IsLionsC11b`**: `wassersteinMean` belongs to
$\mathbb{C}_b^{1,1}(\mathcal{P}_2(\mathbb{R}))$ on `(Bool, lionsBoolMeasure)`. -/
theorem exists_isLionsC11b_witness :
    ∃ (f : TauCeti.WassersteinSpace 2 ℝ → ℝ) (df : TauCeti.WassersteinSpace 2 ℝ → ℝ → ℝ),
      IsLionsC11b lionsBoolMeasure f df :=
  ⟨wassersteinMean, fun _ _ ↦ 1, isLionsC11b_wassersteinMean⟩

private lemma eval_true_of_hasLionsDerivAt_wassersteinVariance
    {df : TauCeti.WassersteinSpace 2 ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hL : HasLionsDerivAt (E := ℝ) lionsBoolMeasure wassersteinVariance (rademacherLp hR)
      (df (lawToWassersteinSpace (rademacherLp hR)))) :
    df (lawToWassersteinSpace (rademacherLp hR)) (rademacherLp hR true) = 2 * R := by
  have hae := HasLionsDerivAt.ae_eq (E := ℝ) hL
    (hasLionsDerivAt_wassersteinVariance (P := lionsBoolMeasure) (rademacherLp hR))
  have htrue₁ := ae_boolUniformMeasure_true hae
  dsimp only at htrue₁
  have htrue₂ := ae_boolUniformMeasure_true (coeFn_rademacherLp hR)
  rw [htrue₁, htrue₂, wassersteinMean_rademacherLp hR, sub_zero, rademacherScaled]
  simp only [↓reduceIte]

/-- **Negative witness for `IsLionsC11b`**: `wassersteinVariance` does NOT belong to
$\mathbb{C}_b^{1,1}(\mathcal{P}_2(\mathbb{R}))$ on `(Bool, lionsBoolMeasure)`, because along a
Rademacher law $\frac{1}{2} \delta_{-R} + \frac{1}{2} \delta_{R}$ its Lions derivative takes
values $\pm 2 R$, violating uniform boundedness. -/
theorem not_isLionsC11b_wassersteinVariance :
    ¬ ∃ (df : TauCeti.WassersteinSpace 2 ℝ → ℝ → ℝ),
      IsLionsC11b lionsBoolMeasure wassersteinVariance df := by
  rintro ⟨df, hLions, C, hC, hbound, -⟩
  have hR : 0 ≤ C + 1 := add_nonneg hC zero_le_one
  have hval := eval_true_of_hasLionsDerivAt_wassersteinVariance hR (hLions (rademacherLp hR))
  have hle : ‖2 * (C + 1)‖ ≤ C := by
    rw [← hval]
    exact hbound (lawToWassersteinSpace (rademacherLp hR)) (rademacherLp hR true)
  have h2R_nonneg : 0 ≤ 2 * (C + 1) := mul_nonneg zero_le_two hR
  rw [Real.norm_eq_abs, abs_of_nonneg h2R_nonneg] at hle
  have hlt : C < 2 * (C + 1) := calc
    C < C + 1 := lt_add_one C
    _ = 1 * (C + 1) := (one_mul _).symm
    _ ≤ 2 * (C + 1) := mul_le_mul_of_nonneg_right one_le_two hR
  exact hlt.not_ge hle

end Witnesses

end MeasureTheory
