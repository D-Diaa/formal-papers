module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Structural and Group-Equivariant Functional Models, Fraser's Theorem, and Orbit Ancillaries

This module develops the group-theoretic and measure-theoretic theory of structural and
group-equivariant statistical models under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) following Fraser (1961, 1968), Dawid and Stone (1982), and Dawid (2020):

1. **Exact actions, equivariant families, and simple group models**: exactness via trivial
   stabilizers and unique orbit transports; group-equivariant sampling families; structural models
   $X = \theta \cdot E$; and simple group pivotality ($\Theta^{-1} X \sim P_1$) and fiducial
   measures (`PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure`).
2. **Fraser's Right-Haar Bayes–Fiducial Coincidence Theorem**: for any locally compact
   second-countable Borel group $G$ (not necessarily unimodular), left Haar $\mu_L$, right Haar
   $\mu_R$, and probability density $f_0$ w.r.t. $\mu_L$, the right-Haar Bayesian posterior has
   positive finite normalizing constant and coincides with
   `PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure`.
3. **Non-transitive group models, orbit ancillaries, and subgroup reductions**: ancillarity of
   `PaperLib.ProbabilityTheory.groupOrbitLabel`, equivariant coordinates
   `PaperLib.ProbabilityTheory.orbitGroupCoord` and bijection
   `PaperLib.ProbabilityTheory.orbitCoordEquiv`, orbit-conditioned pivotality, section invariance,
   and subgroup maximal-invariant reductions
   (`PaperLib.ProbabilityTheory.subgroupOrbitReductionMap`).
4. **Concrete non-degenerate witnesses**: exact transitive `Multiplicative ℝ` location action on
   `ℝ`, Fraser's theorem with `gaussianReal 0 1`, and non-transitive action on `Fin 2 → ℝ`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsExactAction`,
  `PaperLib.ProbabilityTheory.IsGroupEquivariantFamily`,
  `PaperLib.ProbabilityTheory.structuralSamplingMeasure`,
  `PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure`,
  `PaperLib.ProbabilityTheory.eq_map_mul_one_of_isGroupEquivariantFamily`,
  `PaperLib.ProbabilityTheory.map_inv_mul_eq_one_of_isGroupEquivariantFamily`
- `PaperLib.ProbabilityTheory.groupBayesUnnormPosterior`,
  `PaperLib.ProbabilityTheory.groupBayesPosterior`,
  `PaperLib.ProbabilityTheory.map_mul_withDensity_leftHaar`,
  `PaperLib.ProbabilityTheory.groupBayesPosterior_eq_simpleGroupFiducialMeasure`,
  `PaperLib.ProbabilityTheory.groupBayesPosterior_inv_leftHaar_eq_simpleGroupFiducialMeasure`
- `PaperLib.ProbabilityTheory.groupOrbitLabel`,
  `PaperLib.ProbabilityTheory.map_groupOrbitLabel_eq_one`,
  `PaperLib.ProbabilityTheory.orbitGroupCoord`, `PaperLib.ProbabilityTheory.orbitCoordEquiv`,
  `PaperLib.ProbabilityTheory.map_inv_mul_orbitGroupCoord_eq_one`,
  `PaperLib.ProbabilityTheory.map_inv_mul_orbitGroupCoord_restrict_eq_one`,
  `PaperLib.ProbabilityTheory.map_inv_mul_orbitGroupCoord_cond_eq_one`,
  `PaperLib.ProbabilityTheory.orbitGroupCoord_change_rep`,
  `PaperLib.ProbabilityTheory.orbitGroupCoord_mul_inv_eq_of_same_orbit`,
  `PaperLib.ProbabilityTheory.map_orbitGroupCoord_mul_inv_eq_of_ae_orbit`,
  `PaperLib.ProbabilityTheory.smul_orbitRel_subgroup`,
  `PaperLib.ProbabilityTheory.subgroupOrbitReductionMap`
- `PaperLib.ProbabilityTheory.isExactAction_multiplicative_real`,
  `PaperLib.ProbabilityTheory.isPretransitive_multiplicative_real`,
  `PaperLib.ProbabilityTheory.isExactAction_multiplicative_real_finTwo`,
  `PaperLib.ProbabilityTheory.not_isPretransitive_multiplicative_real_finTwo`,
  `PaperLib.ProbabilityTheory.groupOrbitLabel_finTwo_zero_ne_one`

## References

- D. A. S. Fraser, *The Fiducial Method and Invariance* (1961), Biometrika 48 (3/4), 261–280,
  doi:10.1093/biomet/48.3-4.261.
- D. A. S. Fraser, *The Structure of Inference* (1968), John Wiley & Sons, New York.
- A. P. Dawid and M. Stone, *The Functional-Model Basis of Fiducial Inference* (1982),
  The Annals of Statistics 10 (4), 1054–1067, doi:10.1214/aos/1176345970.
- A. P. Dawid, *Fiducial Inference and Functional Models* (2020), Phil. Trans. R. Soc. A.
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Exact group actions, equivariant families, and simple group models -/

section ExactAndEquivariant

section GroupAction

/-- A group action of $G$ on `Sample` is *exact* (free) if $g_1 \cdot x = g_2 \cdot x$ implies
$g_1 = g_2$ for all $x \in \mathrm{Sample}$ and $g_1, g_2 \in G$. -/
@[expose]
def IsExactAction (G Sample : Type*) [Group G] [MulAction G Sample] : Prop :=
  ∀ (x : Sample) (g₁ g₂ : G), g₁ • x = g₂ • x → g₁ = g₂

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsExactAction`. -/
lemma isExactAction_def (G Sample : Type*) [Group G] [MulAction G Sample] :
    IsExactAction G Sample = ∀ (x : Sample) (g₁ g₂ : G), g₁ • x = g₂ • x → g₁ = g₂ :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsExactAction`. -/
@[grind =]
lemma isExactAction_iff (G Sample : Type*) [Group G] [MulAction G Sample] :
    IsExactAction G Sample ↔ ∀ (x : Sample) (g₁ g₂ : G), g₁ • x = g₂ • x → g₁ = g₂ :=
  Iff.rfl

/-- An action of $G$ on `Sample` is exact if and only if every point stabilizer
`MulAction.stabilizer G x` is trivial (`⊥`). -/
theorem isExactAction_iff_stabilizer_eq_bot (G Sample : Type*) [Group G] [MulAction G Sample] :
    IsExactAction G Sample ↔ ∀ x : Sample, MulAction.stabilizer G x = ⊥ := by
  refine ⟨fun h x ↦ Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg ↦ ?_,
    fun h x g₁ g₂ hgx ↦ ?_⟩
  · exact h x g 1 (by simpa [MulAction.mem_stabilizer_iff] using hg)
  · have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hgx, inv_smul_smul]
    rw [h x, Subgroup.mem_bot] at hmem
    exact (eq_of_inv_mul_eq_one hmem).symm

/-- An action of $G$ on `Sample` is exact if and only if every pair of points in the same
$G$-orbit is connected by a unique group element. -/
theorem isExactAction_iff_unique_smul (G Sample : Type*) [Group G] [MulAction G Sample] :
    IsExactAction G Sample ↔
      ∀ x y : Sample, y ∈ MulAction.orbit G x → ∃! g : G, g • x = y := by
  refine ⟨fun h x y ⟨g, hg⟩ ↦ ⟨g, hg, fun g' hg' ↦ h x g' g (hg'.trans hg.symm)⟩,
    fun h x g₁ g₂ hgx ↦ ?_⟩
  obtain ⟨g, _, huniq⟩ := h x (g₂ • x) (MulAction.mem_orbit x g₂)
  exact (huniq g₁ hgx).trans (huniq g₂ rfl).symm

/-- For an exact action, any point $y$ in the orbit of $x$ determines a unique element $g \in G$
with $g \cdot x = y$. -/
theorem IsExactAction.existsUnique_smul_of_mem_orbit {G Sample : Type*} [Group G]
    [MulAction G Sample] (hExact : IsExactAction G Sample)
    {x y : Sample} (hy : y ∈ MulAction.orbit G x) : ∃! g : G, g • x = y :=
  (isExactAction_iff_unique_smul G Sample).mp hExact x y hy

/-- For a pretransitive group action, exactness is equivalent to existence and uniqueness of a
group element transporting any $x$ to any $y$ (`∀ x y, ∃! g, g • x = y`). -/
theorem isExactAction_iff_existsUnique_smul_of_isPretransitive (G Sample : Type*) [Group G]
    [MulAction G Sample] [MulAction.IsPretransitive G Sample] :
    IsExactAction G Sample ↔ ∀ x y : Sample, ∃! g : G, g • x = y := by
  rw [isExactAction_iff_unique_smul]
  exact ⟨fun h x y ↦ h x y (MulAction.orbit_eq_univ G x ▸ Set.mem_univ y), fun h x y _ ↦ h x y⟩

/-- Left multiplication of any group $G$ on itself is an exact action. -/
theorem isExactAction_self (G : Type*) [Group G] : IsExactAction G G :=
  fun _ _ _ h ↦ mul_right_cancel h

variable {G Sample : Type*} [Group G] [MulAction G Sample] [MeasurableSpace Sample]

/-- A parametric family $P : G \to \mathrm{Measure}(\mathrm{Sample})$ is $G$-equivariant if
pushing $P_\theta$ forward along the action of $g \in G$ equals $P_{g \theta}$ for all
$g, \theta \in G$. -/
@[expose]
def IsGroupEquivariantFamily (P : G → Measure Sample) : Prop :=
  ∀ (g θ : G), (P θ).map (g • ·) = P (g * θ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsGroupEquivariantFamily`. -/
lemma isGroupEquivariantFamily_def (P : G → Measure Sample) :
    IsGroupEquivariantFamily P = ∀ (g θ : G), (P θ).map (g • ·) = P (g * θ) :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsGroupEquivariantFamily`. -/
@[grind =]
lemma isGroupEquivariantFamily_iff {P : G → Measure Sample} :
    IsGroupEquivariantFamily P ↔ ∀ (g θ : G), (P θ).map (g • ·) = P (g * θ) :=
  Iff.rfl

/-- The structural sampling measure at parameter $\theta \in G$ induced by error law $P_0$ under
$X = \theta \cdot E$, defined as the pushforward $P_0 \circ (\theta \cdot)^{-1}$. -/
@[expose]
noncomputable def structuralSamplingMeasure (P₀ : Measure Sample) (θ : G) : Measure Sample :=
  P₀.map (θ • ·)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.structuralSamplingMeasure`. -/
lemma structuralSamplingMeasure_def (P₀ : Measure Sample) (θ : G) :
    structuralSamplingMeasure P₀ θ = P₀.map (θ • ·) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.structuralSamplingMeasure` on a measurable set. -/
@[simp, grind =]
lemma structuralSamplingMeasure_apply [MeasurableConstSMul G Sample] (P₀ : Measure Sample) (θ : G)
    {s : Set Sample} (hs : MeasurableSet s) :
    structuralSamplingMeasure P₀ θ s = P₀ ((θ • ·) ⁻¹' s) :=
  Measure.map_apply (measurable_const_smul θ) hs

/-- At the identity element $\theta = 1$, the structural sampling measure recovers the baseline
error law $P_0$. -/
@[simp, grind =]
lemma structuralSamplingMeasure_one (P₀ : Measure Sample) :
    structuralSamplingMeasure P₀ (1 : G) = P₀ := by
  rw [structuralSamplingMeasure_def]; simp only [one_smul]; exact Measure.map_id

/-- The structural sampling measure induced by a probability error law is a probability measure. -/
lemma isProbabilityMeasure_structuralSamplingMeasure [MeasurableConstSMul G Sample]
    (P₀ : Measure Sample) [IsProbabilityMeasure P₀] (θ : G) :
    IsProbabilityMeasure (structuralSamplingMeasure P₀ θ) := by
  rw [structuralSamplingMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul θ).aemeasurable).mpr
    inferInstance

/-- The structural sampling family $\theta \mapsto P_0 \circ (\theta \cdot)^{-1}$ is
$G$-equivariant. -/
theorem isGroupEquivariantFamily_structuralSamplingMeasure [MeasurableConstSMul G Sample]
    (P₀ : Measure Sample) :
    IsGroupEquivariantFamily (structuralSamplingMeasure (G := G) P₀) := by
  intro g θ
  rw [structuralSamplingMeasure_def, structuralSamplingMeasure_def,
    Measure.map_map (measurable_const_smul g) (measurable_const_smul θ)]
  congr 1; ext x; exact (mul_smul g θ x).symm

end GroupAction

section SimpleGroup

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- In a simple group model (`Sample = G`), every member $P_\theta$ of a $G$-equivariant family
is the left-translate pushforward $(P_1). \mathrm{map}\,(\theta \cdot)$. -/
theorem eq_map_mul_one_of_isGroupEquivariantFamily {P : G → Measure G}
    (hP : IsGroupEquivariantFamily P) (θ : G) :
    P θ = (P 1).map (θ * ·) := by
  simpa [smul_eq_mul] using (hP θ 1).symm

/-- In a simple group model (`Sample = G`), the quantity $\Theta^{-1} X$ is an exact pivot with
distribution $P_1$ for every parameter value $\theta \in G$: $(P_\theta).\mathrm{map}\,
(\theta^{-1} \cdot) = P_1$. -/
theorem map_inv_mul_eq_one_of_isGroupEquivariantFamily {P : G → Measure G}
    (hP : IsGroupEquivariantFamily P) (θ : G) :
    (P θ).map (fun x ↦ θ⁻¹ * x) = P 1 := by
  simpa [smul_eq_mul] using hP θ⁻¹ θ

/-- The simple-group fiducial measure given observation $x \in G$, defined as the pushforward of
the error law $P_0$ under $e \mapsto x e^{-1}$. -/
@[expose]
noncomputable def simpleGroupFiducialMeasure (P₀ : Measure G) (x : G) : Measure G :=
  P₀.map (fun e ↦ x * e⁻¹)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure`. -/
lemma simpleGroupFiducialMeasure_def (P₀ : Measure G) (x : G) :
    simpleGroupFiducialMeasure P₀ x = P₀.map (fun e ↦ x * e⁻¹) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure` on a measurable set. -/
@[simp, grind =]
lemma simpleGroupFiducialMeasure_apply [MeasurableMul G] [MeasurableInv G] (P₀ : Measure G)
    (x : G) {s : Set G} (hs : MeasurableSet s) :
    simpleGroupFiducialMeasure P₀ x s = P₀ ((fun e ↦ x * e⁻¹) ⁻¹' s) :=
  Measure.map_apply (measurable_inv.const_mul x) hs

/-- When $P_0$ is a probability measure on $G$, the simple-group fiducial distribution
`PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure P₀ x` is a probability measure for every
$x \in G$. -/
lemma isProbabilityMeasure_simpleGroupFiducialMeasure
    (P₀ : Measure G) [IsProbabilityMeasure P₀] (x : G) :
    IsProbabilityMeasure (simpleGroupFiducialMeasure P₀ x) := by
  rw [simpleGroupFiducialMeasure_def]; infer_instance

/-- Left equivariance of the simple-group fiducial measure: observing $g x$ pushes the fiducial
distribution at $x$ forward by left multiplication by $g$. -/
theorem simpleGroupFiducialMeasure_mul [MeasurableMul G] [MeasurableInv G] (P₀ : Measure G)
    (g x : G) :
    simpleGroupFiducialMeasure P₀ (g * x) = (simpleGroupFiducialMeasure P₀ x).map (g * ·) := by
  rw [simpleGroupFiducialMeasure_def, simpleGroupFiducialMeasure_def,
    Measure.map_map (measurable_const_mul g) (measurable_inv.const_mul x)]
  congr 1; ext e; simp [mul_assoc]

/-- The simple-group fiducial family `simpleGroupFiducialMeasure P₀` is $G$-equivariant. -/
theorem isGroupEquivariantFamily_simpleGroupFiducialMeasure [MeasurableMul G] [MeasurableInv G]
    (P₀ : Measure G) :
    IsGroupEquivariantFamily (simpleGroupFiducialMeasure P₀) :=
  fun g x ↦ (simpleGroupFiducialMeasure_mul P₀ g x).symm

end SimpleGroup

end ExactAndEquivariant

/-! ### Fraser's Right-Haar Bayes–Fiducial Coincidence Theorem -/

section FraserRightHaarBayesFiducial

/-- Helper transport of a density along a measurable equivalence without requiring measurability of
the weight function. -/
private lemma measurableEquiv_map_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y ↦ f (e.symm y)) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), Measure.restrict_map e.measurable hs,
    lintegral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- Unnormalized formal Bayesian posterior on $G$ for right-invariant prior $\mu_R$, likelihood
reference density $f_0$, and observation $x$: the measure with density
$\theta \mapsto f_0(\theta^{-1} x)$ against $\mu_R$. -/
@[expose]
noncomputable def groupBayesUnnormPosterior {G : Type*} [Group G] [MeasurableSpace G]
    (μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G) : Measure G :=
  μ_R.withDensity (fun θ ↦ f₀ (θ⁻¹ * x))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.groupBayesUnnormPosterior`. -/
lemma groupBayesUnnormPosterior_def {G : Type*} [Group G] [MeasurableSpace G]
    (μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G) :
    groupBayesUnnormPosterior μ_R f₀ x = μ_R.withDensity (fun θ ↦ f₀ (θ⁻¹ * x)) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.groupBayesUnnormPosterior` on a measurable set. -/
@[simp, grind =]
lemma groupBayesUnnormPosterior_apply {G : Type*} [Group G] [MeasurableSpace G]
    (μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G) {s : Set G} (hs : MeasurableSet s) :
    groupBayesUnnormPosterior μ_R f₀ x s = ∫⁻ θ in s, f₀ (θ⁻¹ * x) ∂μ_R :=
  withDensity_apply _ hs

/-- Normalized formal Bayesian posterior on $G$ obtained by dividing
`PaperLib.ProbabilityTheory.groupBayesUnnormPosterior μ_R f₀ x` by its total mass on `Set.univ`. -/
@[expose]
noncomputable def groupBayesPosterior {G : Type*} [Group G] [MeasurableSpace G]
    (μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G) : Measure G :=
  (groupBayesUnnormPosterior μ_R f₀ x Set.univ)⁻¹ • groupBayesUnnormPosterior μ_R f₀ x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.groupBayesPosterior`. -/
lemma groupBayesPosterior_def {G : Type*} [Group G] [MeasurableSpace G]
    (μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G) :
    groupBayesPosterior μ_R f₀ x =
      (groupBayesUnnormPosterior μ_R f₀ x Set.univ)⁻¹ • groupBayesUnnormPosterior μ_R f₀ x :=
  rfl

/-- Pointwise set evaluation of `PaperLib.ProbabilityTheory.groupBayesPosterior`. -/
@[simp, grind =]
lemma groupBayesPosterior_apply {G : Type*} [Group G] [MeasurableSpace G]
    (μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G) (s : Set G) :
    groupBayesPosterior μ_R f₀ x s =
      (groupBayesUnnormPosterior μ_R f₀ x Set.univ)⁻¹ * groupBayesUnnormPosterior μ_R f₀ x s :=
  rfl

/-- Left translation of a left-invariant weighted measure `μ_L.withDensity f₀` shifts the density
argument to $x \mapsto f_0(\theta^{-1} x)$. -/
theorem map_mul_withDensity_leftHaar {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ_L : Measure G) [μ_L.IsMulLeftInvariant] (f₀ : G → ℝ≥0∞) (θ : G) :
    (μ_L.withDensity f₀).map (θ * ·) = μ_L.withDensity (fun x ↦ f₀ (θ⁻¹ * x)) := by
  have h := measurableEquiv_map_withDensity (MeasurableEquiv.mulLeft θ) μ_L f₀
  simp only [MeasurableEquiv.coe_mulLeft, map_mul_left_eq_self, MeasurableEquiv.symm_mulLeft,
    MeasurableEquiv.coe_mulLeft] at h
  exact h

private noncomputable def fiducialMeasurableEquiv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] (x : G) : G ≃ᵐ G where
  toFun e := x * e⁻¹
  invFun θ := θ⁻¹ * x
  left_inv e := by simp
  right_inv θ := by simp
  measurable_toFun := measurable_inv.const_mul x
  measurable_invFun := measurable_inv.mul_const x

private lemma simpleGroupFiducialMeasure_withDensity_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] (μ_L : Measure G) (f₀ : G → ℝ≥0∞) (x : G) :
    simpleGroupFiducialMeasure (μ_L.withDensity f₀) x =
      (μ_L.map (fun e ↦ x * e⁻¹)).withDensity (fun θ ↦ f₀ (θ⁻¹ * x)) := by
  rw [simpleGroupFiducialMeasure_def]
  exact measurableEquiv_map_withDensity (fiducialMeasurableEquiv x) μ_L f₀

private lemma map_inv_mul_left_eq {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] (μ_L : Measure G) (x : G) :
    μ_L.map (fun e ↦ x * e⁻¹) = (μ_L.map (· * x⁻¹)).map Inv.inv := by
  rw [Measure.map_map measurable_inv (measurable_mul_const x⁻¹)]
  congr 1
  ext e
  simp

private lemma normalize_smul_eq_of_isProbabilityMeasure {G : Type*} [MeasurableSpace G]
    (ν P : Measure G) [IsProbabilityMeasure P] {a : ℝ≥0∞} (ha0 : a ≠ 0) (haTop : a ≠ ⊤)
    (hν : ν = a • P) :
    ν Set.univ ≠ 0 ∧ ν Set.univ ≠ ⊤ ∧ (ν Set.univ)⁻¹ • ν = P := by
  have huniv : ν Set.univ = a := by simp [hν]
  refine ⟨huniv ▸ ha0, huniv ▸ haTop, ?_⟩
  rw [huniv, hν, smul_smul, ENNReal.inv_mul_cancel ha0 haTop, one_smul]

private lemma bayes_fiducial_of_exists_smul {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] (μ_L μ_R : Measure G) (f₀ : G → ℝ≥0∞) (x : G)
    [IsProbabilityMeasure (μ_L.withDensity f₀)]
    (hright : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ_L.map (· * x) = c • μ_L)
    (hinv : ∃ d : ℝ≥0∞, d ≠ 0 ∧ d ≠ ⊤ ∧ μ_R.map Inv.inv = d • μ_L) :
    groupBayesUnnormPosterior μ_R f₀ x Set.univ ≠ 0 ∧
      groupBayesUnnormPosterior μ_R f₀ x Set.univ ≠ ⊤ ∧
      groupBayesPosterior μ_R f₀ x = simpleGroupFiducialMeasure (μ_L.withDensity f₀) x := by
  obtain ⟨c, hc0, hcTop, hcx⟩ := hright
  obtain ⟨d, hd0, hdTop, hdinv⟩ := hinv
  have hμR : μ_R = d • μ_L.map Inv.inv := by
    calc
      μ_R = (μ_R.map Inv.inv).map Inv.inv := by
        rw [Measure.map_map measurable_inv measurable_inv,
          show Inv.inv ∘ (Inv.inv : G → G) = id from funext inv_inv, Measure.map_id]
      _ = (d • μ_L).map Inv.inv := by rw [hdinv]
      _ = d • μ_L.map Inv.inv := Measure.map_smul d measurable_inv.aemeasurable
  have hμL_inv_x : μ_L = c • μ_L.map (· * x⁻¹) := by
    calc
      μ_L = (μ_L.map (· * x)).map (· * x⁻¹) := by
        rw [Measure.map_map (measurable_mul_const x⁻¹) (measurable_mul_const x)]
        simp [Function.comp_def, mul_assoc]
      _ = (c • μ_L).map (· * x⁻¹) := by rw [hcx]
      _ = c • μ_L.map (· * x⁻¹) := Measure.map_smul c (measurable_mul_const x⁻¹).aemeasurable
  have hμL_inv : μ_L.map Inv.inv = c • μ_L.map (fun e ↦ x * e⁻¹) := by
    calc
      μ_L.map Inv.inv = (c • μ_L.map (· * x⁻¹)).map Inv.inv := by rw [← hμL_inv_x]
      _ = c • (μ_L.map (· * x⁻¹)).map Inv.inv := Measure.map_smul c measurable_inv.aemeasurable
      _ = c • μ_L.map (fun e ↦ x * e⁻¹) := by rw [map_inv_mul_left_eq]
  have hbayes : groupBayesUnnormPosterior μ_R f₀ x =
      (d * c) • simpleGroupFiducialMeasure (μ_L.withDensity f₀) x := by
    rw [groupBayesUnnormPosterior_def, hμR, hμL_inv, smul_smul, withDensity_smul_measure,
      simpleGroupFiducialMeasure_withDensity_eq]
  have : IsProbabilityMeasure (simpleGroupFiducialMeasure (μ_L.withDensity f₀) x) :=
    isProbabilityMeasure_simpleGroupFiducialMeasure (μ_L.withDensity f₀) x
  exact normalize_smul_eq_of_isProbabilityMeasure _ _ (mul_ne_zero hd0 hc0)
    (ENNReal.mul_ne_top hdTop hcTop) hbayes

/-- **Fraser's theorem (direct $\mu_L \circ (\cdot)^{-1}$ form)**: when $\mu_R = \mu_L \circ
(\cdot)^{-1}$ and right multiplication by $x^{-1}$ rescales $\mu_L$ by a finite nonzero factor
$c \in (0, \infty)$, the unnormalized right-Haar Bayesian posterior has positive finite normalizing
constant and its normalization equals `PaperLib.ProbabilityTheory.simpleGroupFiducialMeasure`. Works
cleanly for non-unimodular groups without requiring topological Haar uniqueness. -/
theorem groupBayesPosterior_inv_leftHaar_eq_simpleGroupFiducialMeasure
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    (μ_L : Measure G) (f₀ : G → ℝ≥0∞) (x : G) [IsProbabilityMeasure (μ_L.withDensity f₀)]
    (hright : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ_L.map (· * x⁻¹) = c • μ_L) :
    groupBayesUnnormPosterior (μ_L.map Inv.inv) f₀ x Set.univ ≠ 0 ∧
      groupBayesUnnormPosterior (μ_L.map Inv.inv) f₀ x Set.univ ≠ ⊤ ∧
      groupBayesPosterior (μ_L.map Inv.inv) f₀ x =
        simpleGroupFiducialMeasure (μ_L.withDensity f₀) x := by
  obtain ⟨c, hc0, hcTop, hcx⟩ := hright
  have hfid : simpleGroupFiducialMeasure (μ_L.withDensity f₀) x =
      c • groupBayesUnnormPosterior (μ_L.map Inv.inv) f₀ x := by
    rw [simpleGroupFiducialMeasure_withDensity_eq, map_inv_mul_left_eq, hcx,
      Measure.map_smul c measurable_inv.aemeasurable, withDensity_smul_measure,
      groupBayesUnnormPosterior_def]
  have : IsProbabilityMeasure (simpleGroupFiducialMeasure (μ_L.withDensity f₀) x) :=
    isProbabilityMeasure_simpleGroupFiducialMeasure (μ_L.withDensity f₀) x
  have hbayes : groupBayesUnnormPosterior (μ_L.map Inv.inv) f₀ x =
      c⁻¹ • simpleGroupFiducialMeasure (μ_L.withDensity f₀) x := by
    rw [hfid, smul_smul, ENNReal.inv_mul_cancel hc0 hcTop, one_smul]
  exact normalize_smul_eq_of_isProbabilityMeasure _ _
    (ENNReal.inv_ne_zero.mpr hcTop) (ENNReal.inv_ne_top.mpr hc0) hbayes

private lemma fraser_rightHaar_pos_finite_and_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ_L μ_R : Measure G) [μ_L.IsHaarMeasure]
    [μ_R.IsMulRightInvariant] [μ_R.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ_R]
    (f₀ : G → ℝ≥0∞) [IsProbabilityMeasure (μ_L.withDensity f₀)] (x : G) :
    groupBayesUnnormPosterior μ_R f₀ x Set.univ ≠ 0 ∧
      groupBayesUnnormPosterior μ_R f₀ x Set.univ ≠ ⊤ ∧
      groupBayesPosterior μ_R f₀ x = simpleGroupFiducialMeasure (μ_L.withDensity f₀) x := by
  have : μ_R.inv.IsHaarMeasure := {}
  have hd_pos : (0 : ℝ≥0∞) < Measure.haarScalarFactor μ_R.inv μ_L := by
    exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure μ_R.inv μ_L
  have hc_pos : (0 : ℝ≥0∞) < Measure.haarScalarFactor (μ_L.map (· * x)) μ_L := by
    exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure (μ_L.map (· * x)) μ_L
  have hright : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ_L.map (· * x) = c • μ_L := by
    refine ⟨Measure.haarScalarFactor (μ_L.map (· * x)) μ_L, hc_pos.ne', ENNReal.coe_ne_top, ?_⟩
    simpa only [Measure.coe_nnreal_smul] using
      Measure.isMulLeftInvariant_eq_smul (μ_L.map (· * x)) μ_L
  have hinv : ∃ d : ℝ≥0∞, d ≠ 0 ∧ d ≠ ⊤ ∧ μ_R.map Inv.inv = d • μ_L := by
    refine ⟨Measure.haarScalarFactor μ_R.inv μ_L, hd_pos.ne', ENNReal.coe_ne_top, ?_⟩
    simpa only [Measure.inv_def, Measure.coe_nnreal_smul] using
      Measure.isMulLeftInvariant_eq_smul μ_R.inv μ_L
  exact bayes_fiducial_of_exists_smul μ_L μ_R f₀ x hright hinv

/-- **Fraser's Right-Haar Theorem (positivity of normalizing constant)**: under any left Haar
measure $\mu_L$, right Haar measure $\mu_R$, and baseline probability density $f_0$, the
unnormalized right-Haar Bayesian posterior assigns nonzero total mass. -/
theorem groupBayesUnnormPosterior_univ_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ_L μ_R : Measure G) [μ_L.IsHaarMeasure]
    [μ_R.IsMulRightInvariant] [μ_R.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ_R]
    (f₀ : G → ℝ≥0∞) [IsProbabilityMeasure (μ_L.withDensity f₀)] (x : G) :
    groupBayesUnnormPosterior μ_R f₀ x Set.univ ≠ 0 :=
  (fraser_rightHaar_pos_finite_and_eq μ_L μ_R f₀ x).1

/-- **Fraser's Right-Haar Theorem (finiteness of normalizing constant)**: under any left Haar
measure $\mu_L$, right Haar measure $\mu_R$, and baseline probability density $f_0$, the
unnormalized right-Haar Bayesian posterior has finite total mass. -/
theorem groupBayesUnnormPosterior_univ_ne_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ_L μ_R : Measure G) [μ_L.IsHaarMeasure]
    [μ_R.IsMulRightInvariant] [μ_R.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ_R]
    (f₀ : G → ℝ≥0∞) [IsProbabilityMeasure (μ_L.withDensity f₀)] (x : G) :
    groupBayesUnnormPosterior μ_R f₀ x Set.univ ≠ ⊤ :=
  (fraser_rightHaar_pos_finite_and_eq μ_L μ_R f₀ x).2.1

/-- **Fraser's Right-Haar Bayes–Fiducial Coincidence Theorem**: for any left Haar measure $\mu_L$,
any right Haar measure $\mu_R$, and any probability density $f_0$ with respect to $\mu_L$, the
normalized formal Bayesian posterior under $\mu_R$ equals the simple-group fiducial distribution
induced by $P_0 = \mu_L.\mathrm{withDensity}\,f_0$. Holds for non-unimodular groups as well. -/
theorem groupBayesPosterior_eq_simpleGroupFiducialMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ_L μ_R : Measure G) [μ_L.IsHaarMeasure]
    [μ_R.IsMulRightInvariant] [μ_R.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ_R]
    (f₀ : G → ℝ≥0∞) [IsProbabilityMeasure (μ_L.withDensity f₀)] (x : G) :
    groupBayesPosterior μ_R f₀ x = simpleGroupFiducialMeasure (μ_L.withDensity f₀) x :=
  (fraser_rightHaar_pos_finite_and_eq μ_L μ_R f₀ x).2.2

/-- The normalized right-Haar Bayesian posterior is a probability measure. -/
lemma isProbabilityMeasure_groupBayesPosterior {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ_L μ_R : Measure G) [μ_L.IsHaarMeasure]
    [μ_R.IsMulRightInvariant] [μ_R.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ_R]
    (f₀ : G → ℝ≥0∞) [IsProbabilityMeasure (μ_L.withDensity f₀)] (x : G) :
    IsProbabilityMeasure (groupBayesPosterior μ_R f₀ x) := by
  rw [groupBayesPosterior_eq_simpleGroupFiducialMeasure μ_L μ_R f₀ x]
  exact isProbabilityMeasure_simpleGroupFiducialMeasure (μ_L.withDensity f₀) x

end FraserRightHaarBayesFiducial

/-! ### Non-transitive group models, orbit ancillaries, and subgroup reductions -/

section NonTransitiveOrbitsAndReductions

/-- The orbit label map $x \mapsto [x] \in \mathrm{MulAction.orbitRel.Quotient}\, G\,
\mathrm{Sample}$ sending each sample point to its $G$-orbit. -/
@[expose]
def groupOrbitLabel (G : Type*) {Sample : Type*} [Group G] [MulAction G Sample] :
    Sample → MulAction.orbitRel.Quotient G Sample :=
  Quotient.mk (MulAction.orbitRel G Sample)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.groupOrbitLabel`. -/
lemma groupOrbitLabel_def (G : Type*) {Sample : Type*} [Group G] [MulAction G Sample] :
    groupOrbitLabel G (Sample := Sample) = Quotient.mk (MulAction.orbitRel G Sample) :=
  rfl

/-- The orbit label is $G$-invariant: `groupOrbitLabel G (g • x) = groupOrbitLabel G x`. -/
@[simp, grind =]
lemma groupOrbitLabel_smul {G Sample : Type*} [Group G] [MulAction G Sample] (g : G)
    (x : Sample) :
    groupOrbitLabel G (g • x) = groupOrbitLabel G x :=
  Quotient.sound ⟨g, rfl⟩

/-- Two sample points share the same orbit label if and only if they lie in the same $G$-orbit. -/
@[simp, grind =]
lemma groupOrbitLabel_eq_iff {G Sample : Type*} [Group G] [MulAction G Sample] (x y : Sample) :
    groupOrbitLabel G x = groupOrbitLabel G y ↔ x ∈ MulAction.orbit G y :=
  Quotient.eq

/-- The orbit label map is surjective onto the quotient of orbits. -/
lemma groupOrbitLabel_surjective (G : Type*) {Sample : Type*} [Group G] [MulAction G Sample] :
    Function.Surjective (groupOrbitLabel G (Sample := Sample)) :=
  Quotient.mk_surjective

/-- **Ancillarity of the group orbit label**: for every $G$-equivariant sampling family
$P : G \to \mathrm{Measure}(\mathrm{Sample})$ and every measurable space on the orbit quotient
making `groupOrbitLabel G` measurable, the pushforward distribution of the orbit label under
$P_\theta$ is independent of $\theta$ and equals
$(P_1).\mathrm{map}\,(\mathrm{groupOrbitLabel}\,G)$. -/
theorem map_groupOrbitLabel_eq_one {G Sample : Type*} [Group G] [MulAction G Sample]
    [MeasurableSpace Sample] [MeasurableConstSMul G Sample]
    [MeasurableSpace (MulAction.orbitRel.Quotient G Sample)]
    (hm : Measurable (groupOrbitLabel G (Sample := Sample)))
    {P : G → Measure Sample} (hP : IsGroupEquivariantFamily P) (θ : G) :
    (P θ).map (groupOrbitLabel G) = (P 1).map (groupOrbitLabel G) := by
  have hθ : P θ = (P 1).map (θ • ·) := by simpa using (hP θ 1).symm
  rw [hθ, Measure.map_map hm (measurable_const_smul θ)]
  congr 1
  ext x
  exact groupOrbitLabel_smul θ x

/-- Corollary of `PaperLib.ProbabilityTheory.map_groupOrbitLabel_eq_one` for the coinduced
measurable space on `MulAction.orbitRel.Quotient G Sample`. -/
theorem map_groupOrbitLabel_coinduced_eq_one {G Sample : Type*} [Group G] [MulAction G Sample]
    [MeasurableSpace Sample] [MeasurableConstSMul G Sample]
    {P : G → Measure Sample} (hP : IsGroupEquivariantFamily P) (θ : G) :
    @Measure.map _ _ _ (MeasurableSpace.map (groupOrbitLabel G) inferInstance)
      (groupOrbitLabel G) (P θ) =
    @Measure.map _ _ _ (MeasurableSpace.map (groupOrbitLabel G) inferInstance)
      (groupOrbitLabel G) (P 1) :=
  let mQ := MeasurableSpace.map (groupOrbitLabel G (Sample := Sample)) inferInstance
  @map_groupOrbitLabel_eq_one G Sample _ _ _ _ mQ (Measurable.of_le_map le_rfl) P hP θ

section OrbitCoordinates

variable {G Sample : Type*} [Group G] [MulAction G Sample]

/-- Existence and uniqueness of the group element transporting `rep (groupOrbitLabel G x)` to `x`
under an exact group action. -/
lemma existsUnique_smul_rep (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (x : Sample) :
    ∃! g : G, g • rep (groupOrbitLabel G x) = x := by
  have hmem : x ∈ MulAction.orbit G (rep (groupOrbitLabel G x)) := by
    rw [← groupOrbitLabel_eq_iff, hrep (groupOrbitLabel G x)]
  exact hExact.existsUnique_smul_of_mem_orbit hmem

/-- Given an exact action of $G$ on `Sample` and an orbit section `rep` (`∀ q, groupOrbitLabel G
(rep q) = q`), `orbitGroupCoord` returns the unique $g \in G$ transporting the orbit representative
`rep (groupOrbitLabel G x)` to $x$. -/
@[expose]
noncomputable def orbitGroupCoord (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (x : Sample) : G :=
  (existsUnique_smul_rep hExact rep hrep x).exists.choose

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.orbitGroupCoord`. -/
lemma orbitGroupCoord_def (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (x : Sample) :
    orbitGroupCoord hExact rep hrep x = (existsUnique_smul_rep hExact rep hrep x).exists.choose :=
  rfl

/-- Reconstructing a point from its orbit label and equivariant within-orbit group coordinate:
`orbitGroupCoord hExact rep hrep x • rep (groupOrbitLabel G x) = x`. -/
@[simp, grind =]
lemma orbitGroupCoord_smul_rep (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (x : Sample) :
    orbitGroupCoord hExact rep hrep x • rep (groupOrbitLabel G x) = x :=
  (existsUnique_smul_rep hExact rep hrep x).exists.choose_spec

/-- Uniqueness characterization of `PaperLib.ProbabilityTheory.orbitGroupCoord`:
`orbitGroupCoord ... x = g` if and only if `g • rep (groupOrbitLabel G x) = x`. -/
lemma orbitGroupCoord_eq_iff (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (x : Sample) (g : G) :
    orbitGroupCoord hExact rep hrep x = g ↔ g • rep (groupOrbitLabel G x) = x := by
  refine ⟨fun h ↦ h ▸ orbitGroupCoord_smul_rep hExact rep hrep x, fun h ↦ ?_⟩
  exact hExact _ _ _ ((orbitGroupCoord_smul_rep hExact rep hrep x).trans h.symm)

/-- Left equivariance of the within-orbit coordinate:
`orbitGroupCoord hExact rep hrep (g • x) = g * orbitGroupCoord hExact rep hrep x`. -/
@[simp, grind =]
lemma orbitGroupCoord_smul (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (g : G) (x : Sample) :
    orbitGroupCoord hExact rep hrep (g • x) = g * orbitGroupCoord hExact rep hrep x := by
  rw [orbitGroupCoord_eq_iff, groupOrbitLabel_smul, mul_smul, orbitGroupCoord_smul_rep]

/-- Every orbit representative has within-orbit coordinate `1`:
`orbitGroupCoord hExact rep hrep (rep q) = 1`. -/
@[simp]
lemma orbitGroupCoord_rep_eq_one (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (q : MulAction.orbitRel.Quotient G Sample) :
    orbitGroupCoord hExact rep hrep (rep q) = 1 := by
  rw [orbitGroupCoord_eq_iff, hrep q, one_smul]

/-- Explicit bijection `Sample ≃ MulAction.orbitRel.Quotient G Sample × G` decomposing each sample
point into its invariant orbit label and its equivariant within-orbit group coordinate. -/
@[expose]
noncomputable def orbitCoordEquiv (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) :
    Sample ≃ MulAction.orbitRel.Quotient G Sample × G where
  toFun x := (groupOrbitLabel G x, orbitGroupCoord hExact rep hrep x)
  invFun p := p.2 • rep p.1
  left_inv x := orbitGroupCoord_smul_rep hExact rep hrep x
  right_inv p := by ext <;> simp [hrep p.1]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.orbitCoordEquiv`. -/
lemma orbitCoordEquiv_def (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) :
    orbitCoordEquiv hExact rep hrep =
      { toFun := fun x ↦ (groupOrbitLabel G x, orbitGroupCoord hExact rep hrep x)
        invFun := fun p ↦ p.2 • rep p.1
        left_inv := orbitGroupCoord_smul_rep hExact rep hrep
        right_inv := fun p ↦ by ext <;> simp [hrep p.1] } :=
  rfl

/-- Pointwise forward evaluation of `PaperLib.ProbabilityTheory.orbitCoordEquiv`. -/
@[simp, grind =]
lemma orbitCoordEquiv_apply (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q) (x : Sample) :
    orbitCoordEquiv hExact rep hrep x =
      (groupOrbitLabel G x, orbitGroupCoord hExact rep hrep x) :=
  rfl

/-- Pointwise inverse evaluation of `PaperLib.ProbabilityTheory.orbitCoordEquiv`. -/
@[simp, grind =]
lemma orbitCoordEquiv_symm_apply (hExact : IsExactAction G Sample)
    (rep : MulAction.orbitRel.Quotient G Sample → Sample)
    (hrep : ∀ q, groupOrbitLabel G (rep q) = q)
    (p : MulAction.orbitRel.Quotient G Sample × G) :
    (orbitCoordEquiv hExact rep hrep).symm p = p.2 • rep p.1 :=
  rfl

variable (hExact : IsExactAction G Sample) (rep : MulAction.orbitRel.Quotient G Sample → Sample)
  (hrep : ∀ q, groupOrbitLabel G (rep q) = q)

private lemma preimage_smul_groupOrbitLabel_preimage (θ : G)
    (B : Set (MulAction.orbitRel.Quotient G Sample)) :
    (θ • ·) ⁻¹' (groupOrbitLabel G ⁻¹' B) = groupOrbitLabel G ⁻¹' B := by
  ext x; simp

/-- **Unconditional pivotality of `θ⁻¹ * orbitGroupCoord`**: for any $G$-equivariant sampling
family $P$ and measurable within-orbit coordinate, $\Theta^{-1} T(X)$ has pushforward distribution
`(P 1).map (orbitGroupCoord hExact rep hrep)` independent of $\theta$. -/
theorem map_inv_mul_orbitGroupCoord_eq_one [MeasurableSpace Sample] [MeasurableConstSMul G Sample]
    [MeasurableSpace G] [MeasurableMul G] (hT : Measurable (orbitGroupCoord hExact rep hrep))
    {P : G → Measure Sample} (hP : IsGroupEquivariantFamily P) (θ : G) :
    (P θ).map (fun x ↦ θ⁻¹ * orbitGroupCoord hExact rep hrep x) =
      (P 1).map (orbitGroupCoord hExact rep hrep) := by
  have hθ : P θ = (P 1).map (θ • ·) := by simpa using (hP θ 1).symm
  rw [hθ, Measure.map_map (hT.const_mul θ⁻¹) (measurable_const_smul θ)]
  congr 1; ext x; simp

/-- **Orbit-restricted pivotality of `θ⁻¹ * orbitGroupCoord`**: restricting $P_\theta$ to any
measurable orbit-saturated event `groupOrbitLabel G ⁻¹' B` preserves the distribution of
$\Theta^{-1} T(X)$ independently of $\theta$. -/
theorem map_inv_mul_orbitGroupCoord_restrict_eq_one [MeasurableSpace Sample]
    [MeasurableConstSMul G Sample] [MeasurableSpace G] [MeasurableMul G]
    (hT : Measurable (orbitGroupCoord hExact rep hrep)) {P : G → Measure Sample}
    (hP : IsGroupEquivariantFamily P) {B : Set (MulAction.orbitRel.Quotient G Sample)}
    (hB : MeasurableSet (groupOrbitLabel G ⁻¹' B)) (θ : G) :
    ((P θ).restrict (groupOrbitLabel G ⁻¹' B)).map
        (fun x ↦ θ⁻¹ * orbitGroupCoord hExact rep hrep x) =
      ((P 1).restrict (groupOrbitLabel G ⁻¹' B)).map (orbitGroupCoord hExact rep hrep) := by
  have hθ : P θ = (P 1).map (θ • ·) := by simpa using (hP θ 1).symm
  rw [hθ, Measure.restrict_map (measurable_const_smul θ) hB,
    preimage_smul_groupOrbitLabel_preimage,
    Measure.map_map (hT.const_mul θ⁻¹) (measurable_const_smul θ)]
  congr 1; ext x; simp

/-- **Orbit-conditioned pivotality of `θ⁻¹ * orbitGroupCoord`**: conditioning $P_\theta$ on any
measurable orbit-saturated event `groupOrbitLabel G ⁻¹' B` leaves the conditional law of
$\Theta^{-1} T(X)$ independent of $\theta$. -/
theorem map_inv_mul_orbitGroupCoord_cond_eq_one [MeasurableSpace Sample]
    [MeasurableConstSMul G Sample] [MeasurableSpace G] [MeasurableMul G]
    (hT : Measurable (orbitGroupCoord hExact rep hrep)) {P : G → Measure Sample}
    (hP : IsGroupEquivariantFamily P) {B : Set (MulAction.orbitRel.Quotient G Sample)}
    (hB : MeasurableSet (groupOrbitLabel G ⁻¹' B)) (θ : G) :
    ((P θ)[|groupOrbitLabel G ⁻¹' B]).map
        (fun x ↦ θ⁻¹ * orbitGroupCoord hExact rep hrep x) =
      ((P 1)[|groupOrbitLabel G ⁻¹' B]).map (orbitGroupCoord hExact rep hrep) := by
  have hθ : P θ = (P 1).map (θ • ·) := by simpa using (hP θ 1).symm
  have hmass : P θ (groupOrbitLabel G ⁻¹' B) = P 1 (groupOrbitLabel G ⁻¹' B) := by
    rw [hθ, Measure.map_apply (measurable_const_smul θ) hB,
      preimage_smul_groupOrbitLabel_preimage]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hmass,
    Measure.map_smul _ (hT.const_mul θ⁻¹).aemeasurable, Measure.map_smul _ hT.aemeasurable,
    map_inv_mul_orbitGroupCoord_restrict_eq_one hExact rep hrep hT hP hB θ]

/-- When $e$ and $x$ lie in the same $G$-orbit, the quotient `orbitGroupCoord ... x *
(orbitGroupCoord ... e)⁻¹` transports $e$ to $x$. -/
theorem orbitGroupCoord_mul_inv_smul {e x : Sample}
    (he : groupOrbitLabel G e = groupOrbitLabel G x) :
    (orbitGroupCoord hExact rep hrep x * (orbitGroupCoord hExact rep hrep e)⁻¹) • e = x :=
  calc
    (orbitGroupCoord hExact rep hrep x * (orbitGroupCoord hExact rep hrep e)⁻¹) • e
      = orbitGroupCoord hExact rep hrep x •
          ((orbitGroupCoord hExact rep hrep e)⁻¹ •
            (orbitGroupCoord hExact rep hrep e • rep (groupOrbitLabel G e))) := by
          rw [mul_smul, orbitGroupCoord_smul_rep]
    _ = orbitGroupCoord hExact rep hrep x • rep (groupOrbitLabel G x) := by
          rw [inv_smul_smul, he]
    _ = x := orbitGroupCoord_smul_rep hExact rep hrep x

/-- Exact characterization of the structural equation `θ • e = x` in terms of orbit compatibility
and the fiducial quotient `orbitGroupCoord ... x * (orbitGroupCoord ... e)⁻¹`. -/
theorem smul_eq_iff_orbitGroupCoord_mul_inv {θ : G} {e x : Sample} :
    θ • e = x ↔ groupOrbitLabel G e = groupOrbitLabel G x ∧
      θ = orbitGroupCoord hExact rep hrep x * (orbitGroupCoord hExact rep hrep e)⁻¹ := by
  refine ⟨fun h ↦ ?_, fun ⟨he, hθ⟩ ↦ hθ ▸ orbitGroupCoord_mul_inv_smul hExact rep hrep he⟩
  refine ⟨by rw [← h, groupOrbitLabel_smul], ?_⟩
  exact hExact e θ _ (h.trans (orbitGroupCoord_mul_inv_smul hExact rep hrep
    (by rw [← h, groupOrbitLabel_smul])).symm)

end OrbitCoordinates

section OrbitInvariance

variable {G Sample : Type*} [Group G] [MulAction G Sample] (hExact : IsExactAction G Sample)
  (rep₁ rep₂ : MulAction.orbitRel.Quotient G Sample → Sample)
  (hrep₁ : ∀ q, groupOrbitLabel G (rep₁ q) = q)
  (hrep₂ : ∀ q, groupOrbitLabel G (rep₂ q) = q)

/-- **Change of orbit representative formula**: if `rep₂ q = h q • rep₁ q`, then the within-orbit
coordinate transforms by right multiplication by `(h (groupOrbitLabel G x))⁻¹`. -/
theorem orbitGroupCoord_change_rep (h : MulAction.orbitRel.Quotient G Sample → G)
    (hh : ∀ q, rep₂ q = h q • rep₁ q) (x : Sample) :
    orbitGroupCoord hExact rep₂ hrep₂ x =
      orbitGroupCoord hExact rep₁ hrep₁ x * (h (groupOrbitLabel G x))⁻¹ := by
  rw [orbitGroupCoord_eq_iff, hh (groupOrbitLabel G x), mul_smul, inv_smul_smul,
    orbitGroupCoord_smul_rep]

/-- **Pointwise invariance of the conditional fiducial quotient**: for any two orbit sections
`rep₁, rep₂` and any $e, x \in \mathrm{Sample}$ lying in the same $G$-orbit
(`groupOrbitLabel G e = groupOrbitLabel G x`), the fiducial ratio $T(x) T(e)^{-1}$ is
completely independent of the choice of orbit representative. -/
theorem orbitGroupCoord_mul_inv_eq_of_same_orbit {e x : Sample}
    (he : groupOrbitLabel G e = groupOrbitLabel G x) :
    orbitGroupCoord hExact rep₂ hrep₂ x * (orbitGroupCoord hExact rep₂ hrep₂ e)⁻¹ =
      orbitGroupCoord hExact rep₁ hrep₁ x * (orbitGroupCoord hExact rep₁ hrep₁ e)⁻¹ := by
  have horb : ∀ q, ∃ g : G, rep₂ q = g • rep₁ q := fun q ↦ by
    have hq : groupOrbitLabel G (rep₂ q) = groupOrbitLabel G (rep₁ q) := by
      rw [hrep₂ q, hrep₁ q]
    obtain ⟨g, hg⟩ := (groupOrbitLabel_eq_iff (rep₂ q) (rep₁ q)).mp hq
    exact ⟨g, hg.symm⟩
  choose h hh using horb
  rw [orbitGroupCoord_change_rep hExact rep₁ rep₂ hrep₁ hrep₂ h hh x,
    orbitGroupCoord_change_rep hExact rep₁ rep₂ hrep₁ hrep₂ h hh e, he]
  group

/-- **Invariance of the induced conditional fiducial measure**: for any measure `μ` supported
almost everywhere on the orbit of `x`, the pushforward fiducial measure along
`e ↦ orbitGroupCoord ... x * (orbitGroupCoord ... e)⁻¹` is invariant under changing the orbit
section from `rep₁` to `rep₂`. -/
theorem map_orbitGroupCoord_mul_inv_eq_of_ae_orbit [MeasurableSpace Sample] [MeasurableSpace G]
    {μ : Measure Sample} {x : Sample} (hμ : ∀ᵐ e ∂μ, groupOrbitLabel G e = groupOrbitLabel G x) :
    μ.map (fun e ↦ orbitGroupCoord hExact rep₂ hrep₂ x *
        (orbitGroupCoord hExact rep₂ hrep₂ e)⁻¹) =
      μ.map (fun e ↦ orbitGroupCoord hExact rep₁ hrep₁ x *
        (orbitGroupCoord hExact rep₁ hrep₁ e)⁻¹) :=
  Measure.map_congr (hμ.mono fun _ he ↦
    orbitGroupCoord_mul_inv_eq_of_same_orbit hExact rep₁ rep₂ hrep₁ hrep₂ he)

/-- Invariance of the orbit-restricted fiducial measure under change of orbit section `rep₁` to
`rep₂`. -/
theorem map_orbitGroupCoord_mul_inv_restrict_eq [MeasurableSpace Sample] [MeasurableSpace G]
    (P₀ : Measure Sample) (x : Sample)
    (hs : MeasurableSet (groupOrbitLabel G ⁻¹' {groupOrbitLabel G x})) :
    (P₀.restrict (groupOrbitLabel G ⁻¹' {groupOrbitLabel G x})).map
        (fun e ↦ orbitGroupCoord hExact rep₂ hrep₂ x *
          (orbitGroupCoord hExact rep₂ hrep₂ e)⁻¹) =
      (P₀.restrict (groupOrbitLabel G ⁻¹' {groupOrbitLabel G x})).map
        (fun e ↦ orbitGroupCoord hExact rep₁ hrep₁ x *
          (orbitGroupCoord hExact rep₁ hrep₁ e)⁻¹) :=
  map_orbitGroupCoord_mul_inv_eq_of_ae_orbit hExact rep₁ rep₂ hrep₁ hrep₂ (ae_restrict_mem hs)

/-- Invariance of the orbit-conditioned fiducial measure under change of orbit section `rep₁` to
`rep₂`. -/
theorem map_orbitGroupCoord_mul_inv_cond_eq [MeasurableSpace Sample] [MeasurableSpace G]
    (P₀ : Measure Sample) (x : Sample)
    (hs : MeasurableSet (groupOrbitLabel G ⁻¹' {groupOrbitLabel G x})) :
    (P₀[|groupOrbitLabel G ⁻¹' {groupOrbitLabel G x}]).map
        (fun e ↦ orbitGroupCoord hExact rep₂ hrep₂ x *
          (orbitGroupCoord hExact rep₂ hrep₂ e)⁻¹) =
      (P₀[|groupOrbitLabel G ⁻¹' {groupOrbitLabel G x}]).map
        (fun e ↦ orbitGroupCoord hExact rep₁ hrep₁ x *
          (orbitGroupCoord hExact rep₁ hrep₁ e)⁻¹) :=
  map_orbitGroupCoord_mul_inv_eq_of_ae_orbit hExact rep₁ rep₂ hrep₁ hrep₂
    (by rw [ProbabilityTheory.cond]
        exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hs))

end OrbitInvariance

/-- **Subgroup maximal-invariant compatibility**: for any subgroup $K \le G$, if $\theta_1, \theta_2
\in G$ lie in the same left $K$-orbit ($\exists k \in K,\, k \theta_1 = \theta_2$), then
$\theta_1 \cdot e$ and $\theta_2 \cdot e$ lie in the same $K$-orbit in `Sample` for every
$e \in \mathrm{Sample}$. -/
theorem smul_orbitRel_subgroup {G Sample : Type*} [Group G] [MulAction G Sample]
    (K : Subgroup G) {θ₁ θ₂ : G} (hθ : ∃ k : K, (k : G) * θ₁ = θ₂) (e : Sample) :
    groupOrbitLabel K (θ₁ • e) = groupOrbitLabel K (θ₂ • e) := by
  obtain ⟨k, rfl⟩ := hθ
  rw [mul_smul]
  exact (groupOrbitLabel_smul k (θ₁ • e)).symm

/-- Variant of `PaperLib.ProbabilityTheory.smul_orbitRel_subgroup` taking equality of $K$-orbit
labels on $G$. -/
theorem smul_orbitRel_subgroup_of_groupOrbitLabel {G Sample : Type*} [Group G] [MulAction G Sample]
    (K : Subgroup G) {θ₁ θ₂ : G} (hθ : groupOrbitLabel K θ₁ = groupOrbitLabel K θ₂) (e : Sample) :
    groupOrbitLabel K (θ₁ • e) = groupOrbitLabel K (θ₂ • e) := by
  obtain ⟨k, hk⟩ := (groupOrbitLabel_eq_iff θ₁ θ₂).mp hθ
  exact (smul_orbitRel_subgroup K ⟨k, hk⟩ e).symm

/-- Reduced functional-model map `(ω, e) ↦ ω * e` induced by a subgroup $K \le G$: descends
`(θ, e) ↦ groupOrbitLabel K (θ • e)` to the maximal-invariant parameter quotient
`MulAction.orbitRel.Quotient K G`. -/
@[expose]
def subgroupOrbitReductionMap {G Sample : Type*} [Group G] [MulAction G Sample] (K : Subgroup G) :
    MulAction.orbitRel.Quotient K G → Sample → MulAction.orbitRel.Quotient K Sample :=
  Quotient.lift (fun θ e ↦ groupOrbitLabel K (θ • e)) fun _ _ hθ ↦ funext fun e ↦
    smul_orbitRel_subgroup_of_groupOrbitLabel K (Quotient.sound hθ) e

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.subgroupOrbitReductionMap`. -/
lemma subgroupOrbitReductionMap_def {G Sample : Type*} [Group G] [MulAction G Sample]
    (K : Subgroup G) :
    subgroupOrbitReductionMap (Sample := Sample) K =
      Quotient.lift (fun θ e ↦ groupOrbitLabel K (θ • e)) fun _ _ hθ ↦ funext fun e ↦
        smul_orbitRel_subgroup_of_groupOrbitLabel K (Quotient.sound hθ) e :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.subgroupOrbitReductionMap` on a $K$-orbit class
`groupOrbitLabel K θ`. -/
@[simp, grind =]
lemma subgroupOrbitReductionMap_mk {G Sample : Type*} [Group G] [MulAction G Sample]
    (K : Subgroup G) (θ : G) (e : Sample) :
    subgroupOrbitReductionMap K (groupOrbitLabel K θ) e = groupOrbitLabel K (θ • e) :=
  rfl

/-- Under an exact action of $G$ on `Sample`, for every error point $e$, the subgroup-reduced map
$q \mapsto \mathrm{subgroupOrbitReductionMap}\,K\,q\,e$ is injective on $K$-orbit parameters. -/
theorem injective_subgroupOrbitReductionMap_of_isExactAction {G Sample : Type*} [Group G]
    [MulAction G Sample] (hExact : IsExactAction G Sample) (K : Subgroup G) (e : Sample) :
    Function.Injective (fun q : MulAction.orbitRel.Quotient K G ↦
      subgroupOrbitReductionMap K q e) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn' with | h θ₁ =>
  induction q₂ using Quotient.inductionOn' with | h θ₂ =>
  change groupOrbitLabel K (θ₁ • e) = groupOrbitLabel K (θ₂ • e) at hq
  obtain ⟨k, hk⟩ := (groupOrbitLabel_eq_iff (θ₁ • e) (θ₂ • e)).mp hq
  have hk' : ((k : G) * θ₂) • e = θ₁ • e := by
    rwa [mul_smul, ← MulAction.subgroup_smul_def]
  have hθ : (k : G) * θ₂ = θ₁ := hExact e ((k : G) * θ₂) θ₁ hk'
  exact Quotient.sound ⟨k, hθ⟩

/-- For an exact and pretransitive action of $G$ on `Sample`, the subgroup maximal-invariant
reduction `fun q ↦ subgroupOrbitReductionMap K q e` is bijective for every $e \in \mathrm{Sample}$,
confirming that the reduced model remains a simple functional model. -/
theorem bijective_subgroupOrbitReductionMap {G Sample : Type*} [Group G] [MulAction G Sample]
    (hExact : IsExactAction G Sample) [MulAction.IsPretransitive G Sample] (K : Subgroup G)
    (e : Sample) :
    Function.Bijective (fun q : MulAction.orbitRel.Quotient K G ↦
      subgroupOrbitReductionMap K q e) := by
  refine ⟨injective_subgroupOrbitReductionMap_of_isExactAction hExact K e, fun w ↦ ?_⟩
  induction w using Quotient.inductionOn with | h x =>
  obtain ⟨θ, hθ⟩ := MulAction.exists_smul_eq G e x
  exact ⟨groupOrbitLabel K θ, by dsimp only; rw [subgroupOrbitReductionMap_mk, hθ]; rfl⟩

end NonTransitiveOrbitsAndReductions

/-! ### Concrete non-degenerate witnesses -/

section ConcreteWitnesses

/-- The additive location action of `Multiplicative ℝ` on `ℝ` is exact. -/
theorem isExactAction_multiplicative_real : IsExactAction (Multiplicative ℝ) ℝ := by
  intro x g₁ g₂ h
  change g₁.toAdd + x = g₂.toAdd + x at h
  exact Multiplicative.toAdd.injective (add_right_cancel h)

/-- The additive location action of `Multiplicative ℝ` on `ℝ` is pretransitive. -/
theorem isPretransitive_multiplicative_real : MulAction.IsPretransitive (Multiplicative ℝ) ℝ :=
  inferInstance

/-- **Concrete Fraser witness with standard normal error law**: on the location group
`G = Multiplicative ℝ` with flat Haar measure `volume` and baseline law `gaussianReal 0 1`, the
unnormalized right-Haar Bayesian posterior has positive finite normalizing constant, the normalized
Bayesian posterior equals `simpleGroupFiducialMeasure (gaussianReal 0 1) x`, and both coincide
with `gaussianReal x.toAdd 1`. -/
example (x : Multiplicative ℝ) :
    groupBayesUnnormPosterior ((volume : Measure ℝ).map Multiplicative.ofAdd)
        (fun e ↦ gaussianPDF 0 1 e.toAdd) x Set.univ ≠ 0 ∧
      groupBayesUnnormPosterior ((volume : Measure ℝ).map Multiplicative.ofAdd)
          (fun e ↦ gaussianPDF 0 1 e.toAdd) x Set.univ ≠ ⊤ ∧
      groupBayesPosterior ((volume : Measure ℝ).map Multiplicative.ofAdd)
          (fun e ↦ gaussianPDF 0 1 e.toAdd) x =
        simpleGroupFiducialMeasure ((gaussianReal 0 1).map Multiplicative.ofAdd) x ∧
      simpleGroupFiducialMeasure ((gaussianReal 0 1).map Multiplicative.ofAdd) x =
        (gaussianReal x.toAdd 1).map Multiplicative.ofAdd := by
  have : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  let μ₀ : Measure (Multiplicative ℝ) := (volume : Measure ℝ).map Multiplicative.ofAdd
  have hμ₀ : μ₀ = (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply continuous_ofAdd.measurable hs]
    rfl
  have : μ₀.IsHaarMeasure := by
    rw [hμ₀]
    exact TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hgauss : μ₀.withDensity (fun e : Multiplicative ℝ ↦ gaussianPDF 0 1 e.toAdd) =
      (gaussianReal 0 1).map Multiplicative.ofAdd := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply continuous_ofAdd.measurable hs,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (continuous_ofAdd.measurable hs), hμ₀]
    rfl
  have : IsProbabilityMeasure
      (μ₀.withDensity (fun e : Multiplicative ℝ ↦ gaussianPDF 0 1 e.toAdd)) := by
    rw [hgauss]
    infer_instance
  have hne0 := groupBayesUnnormPosterior_univ_ne_zero μ₀ μ₀
    (fun e ↦ gaussianPDF 0 1 e.toAdd) x
  have hneTop := groupBayesUnnormPosterior_univ_ne_top μ₀ μ₀
    (fun e ↦ gaussianPDF 0 1 e.toAdd) x
  have hpost := groupBayesPosterior_eq_simpleGroupFiducialMeasure μ₀ μ₀
    (fun e ↦ gaussianPDF 0 1 e.toAdd) x
  rw [hgauss] at hpost
  have hfid : simpleGroupFiducialMeasure ((gaussianReal 0 1).map Multiplicative.ofAdd) x =
      (gaussianReal x.toAdd 1).map Multiplicative.ofAdd := by
    rw [simpleGroupFiducialMeasure_def,
      Measure.map_map (measurable_inv.const_mul x) continuous_ofAdd.measurable]
    have hcomp : (fun e : Multiplicative ℝ ↦ x * e⁻¹) ∘ Multiplicative.ofAdd =
        Multiplicative.ofAdd ∘ (fun e : ℝ ↦ x.toAdd - e) := by
      ext e
      simp [sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map continuous_ofAdd.measurable (measurable_const_sub _),
      gaussianReal_map_const_sub, sub_zero]
  exact ⟨hne0, hneTop, hpost, hfid⟩

/-- The diagonal location action of `Multiplicative ℝ` on `Fin 2 → ℝ` is exact. -/
theorem isExactAction_multiplicative_real_finTwo :
    IsExactAction (Multiplicative ℝ) (Fin 2 → ℝ) := by
  intro x g₁ g₂ h
  have h0 : g₁.toAdd + x 0 = g₂.toAdd + x 0 := congrFun h 0
  exact Multiplicative.toAdd.injective (add_right_cancel h0)

/-- The diagonal location action of `Multiplicative ℝ` on `Fin 2 → ℝ` is not pretransitive. -/
theorem not_isPretransitive_multiplicative_real_finTwo :
    ¬ MulAction.IsPretransitive (Multiplicative ℝ) (Fin 2 → ℝ) := by
  intro htrans
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Multiplicative ℝ) (![(0 : ℝ), 0]) ![0, 1]
  have h0 : g.toAdd + 0 = 0 := congrFun hg 0
  have h1 : g.toAdd + 0 = 1 := congrFun hg 1
  linarith

/-- Explicit orbit separation in `Fin 2 → ℝ`: `![0, 0]` and `![0, 1]` have distinct orbit labels
under the location action of `Multiplicative ℝ`. -/
theorem groupOrbitLabel_finTwo_zero_ne_one :
    groupOrbitLabel (Multiplicative ℝ) (![(0 : ℝ), 0]) ≠
      groupOrbitLabel (Multiplicative ℝ) (![(0 : ℝ), 1]) := by
  intro h
  obtain ⟨g, hg⟩ := (groupOrbitLabel_eq_iff _ _).mp h
  have h0 : g.toAdd + 0 = 0 := congrFun hg 0
  have h1 : g.toAdd + 1 = 0 := congrFun hg 1
  linarith

end ConcreteWitnesses

end PaperLib.ProbabilityTheory
