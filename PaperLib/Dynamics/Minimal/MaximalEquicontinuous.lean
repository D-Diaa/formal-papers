module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import PaperLib.Dynamics.Minimal.ODiagram
public import PaperLib.Dynamics.Minimal.RegionallyProximal
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace

import PaperLib.Dynamics.Ergodic.CommutingInvariantMeasure
import PaperLib.Dynamics.Minimal.Equicontinuous.Coalescence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UrysohnsLemma

/-!
# Equicontinuous Structure Relation and Maximal Equicontinuous Factors

This module develops continuous $G$-invariant pseudometrics, the equicontinuous structure relation,
the Baire-category $L^1(\mu)$ separation theorem for minimal compact metric systems admitting an
invariant Borel probability measure, the maximal equicontinuous factor with its universal property
and compact abelian topological group rotation conjugacy, and invariance of the maximal
equicontinuous factor under proximal and almost one-to-one extensions.

## Main declarations

- `AddAction.IsInvariantPseudometric`, `AddAction.EquicStructureRel`,
  `AddAction.equivalence_equicStructureRel`, `AddAction.isClosed_equicStructureRel`,
  `AddAction.equicStructureSetoid`, `AddAction.IsClassicalRP.equicStructureRel`,
  `AddAction.eq_of_equicStructureRel_of_isUniformEquicontinuous`.
- `AddAction.equicStructureRel_iff_isClassicalRP_of_invariantMeasure`,
  `AddAction.equivalence_isClassicalRP_of_invariantMeasure`,
  `AddAction.equivalence_regionallyProximal_top_of_invariantMeasure`,
  `AddAction.equicStructureRel_iff_isClassicalRP_fin_int`,
  `AddAction.equicStructureRel_iff_regionallyProximal_top_fin_int`,
  `AddAction.equivalence_isClassicalRP_fin_int`,
  `AddAction.equivalence_regionallyProximal_top_fin_int`.
- `AddAction.exists_isInvariantPseudometric_eq_zero_iff`,
  `AddAction.canonicalInvariantPseudometric`, `AddAction.MaximalEquicontinuousFactor`,
  `AddAction.maximalEquicontinuousProj`, `AddAction.isometry_vadd_maximalEquicontinuousFactor`,
  `AddAction.isFactorMap_maximalEquicontinuousProj`,
  `AddAction.isMinimal_maximalEquicontinuousFactor`,
  `AddAction.existsUnique_factor_through_maximalEquicontinuousFactor`,
  `AddAction.exists_compactAddCommGroup_rotation_conjugacy_maximalEquicontinuousFactor`,
  `AddAction.maximalEquicontinuousProj_eq_iff_regionallyProximal_top_fin_int`.
- `AddAction.maximalEquicontinuousFactorHomeomorphOfProximalExtension`,
  `AddAction.maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne`,
  `AddAction.regionallyProximal_top_of_proximalExtension_and_maximalEquicontinuousProj_eq`,
  `AddAction.regionallyProximal_top_of_isAlmostOneToOne_proj_eq_fin_int`.
- `AddAction.equicStructureRel_zmodShift_two_iff`,
  `AddAction.nontrivial_maximalEquicontinuousFactor_zmodShift_two`,
  `AddAction.equicStructureRel_sqIccOne_zero_half`,
  `AddAction.maximalEquicontinuousProj_sqIccOne_zero_eq_half`,
  `AddAction.exists_nontrivial_ne_and_equicStructureRel`,
  `AddAction.exists_nontrivial_not_equicStructureRel`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology UniformSpace
open scoped ENNReal Pointwise Topology Uniformity

universe u

namespace AddAction

/-! ### Section 1: Continuous $G$-Invariant Pseudometrics and Equicontinuous Structure Relation -/

section InvariantPseudometric

/-- A function $D : X \times X \to \mathbb{R}$ is a *continuous $G$-invariant pseudometric* on a
topological $G$-space $X$ if $D$ is jointly continuous, vanishes on the diagonal, is symmetric,
satisfies the triangle inequality, and is invariant under simultaneous $G$-translation. -/
def IsInvariantPseudometric (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X]
    (D : X → X → ℝ) : Prop :=
  Continuous (Function.uncurry D) ∧ (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x) ∧
    (∀ x y z, D x z ≤ D x y + D y z) ∧ (∀ g : G, ∀ x y, D (g +ᵥ x) (g +ᵥ y) = D x y)

/-- Definitional unfolding of `AddAction.IsInvariantPseudometric`. -/
lemma isInvariantPseudometric_def (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X]
    (D : X → X → ℝ) :
    IsInvariantPseudometric G D =
      (Continuous (Function.uncurry D) ∧ (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x) ∧
        (∀ x y z, D x z ≤ D x y + D y z) ∧ (∀ g : G, ∀ x y, D (g +ᵥ x) (g +ᵥ y) = D x y)) :=
  rfl

private lemma pseudometric_abs_sub_le {X : Type*} {D : X → X → ℝ}
    (hsymm : ∀ x y, D x y = D y x) (htri : ∀ x y z, D x z ≤ D x y + D y z) (x y x' y' : X) :
    |D x y - D x' y'| ≤ D x x' + D y y' := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [htri x x' y, htri x' y' y, hsymm y' y],
    by linarith [htri x' x y', htri x y y', hsymm x' x]⟩

section InvariantPseudometricBasic

variable {G X : Type*} [TopologicalSpace X] [VAdd G X] {D : X → X → ℝ}

lemma isInvariantPseudometric_iff :
    IsInvariantPseudometric G D ↔
      Continuous (Function.uncurry D) ∧ (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x) ∧
        (∀ x y z, D x z ≤ D x y + D y z) ∧ (∀ g : G, ∀ x y, D (g +ᵥ x) (g +ᵥ y) = D x y) :=
  Iff.rfl

/-- Every continuous $G$-invariant pseudometric is jointly continuous on $X \times X$. -/
theorem IsInvariantPseudometric.continuous (hD : IsInvariantPseudometric G D) :
    Continuous (Function.uncurry D) := hD.1

/-- Every continuous $G$-invariant pseudometric vanishes on the diagonal. -/
theorem IsInvariantPseudometric.self (hD : IsInvariantPseudometric G D) (x : X) :
    D x x = 0 := hD.2.1 x

/-- Every continuous $G$-invariant pseudometric is symmetric. -/
theorem IsInvariantPseudometric.symm (hD : IsInvariantPseudometric G D) (x y : X) :
    D x y = D y x := hD.2.2.1 x y

/-- Every continuous $G$-invariant pseudometric satisfies the triangle inequality. -/
theorem IsInvariantPseudometric.triangle (hD : IsInvariantPseudometric G D) (x y z : X) :
    D x z ≤ D x y + D y z := hD.2.2.2.1 x y z

/-- Every continuous $G$-invariant pseudometric is invariant under $G$-translations. -/
theorem IsInvariantPseudometric.vadd (hD : IsInvariantPseudometric G D) (g : G) (x y : X) :
    D (g +ᵥ x) (g +ᵥ y) = D x y := hD.2.2.2.2 g x y

/-- Every continuous $G$-invariant pseudometric is nonnegative everywhere. -/
theorem IsInvariantPseudometric.nonneg (hD : IsInvariantPseudometric G D) (x y : X) :
    0 ≤ D x y := by
  linarith [hD.triangle x y x, hD.self x, hD.symm y x]

/-- Four-point Lipschitz bound $|D(x, y) - D(x', y')| \le D(x, x') + D(y, y')$. -/
theorem IsInvariantPseudometric.abs_sub_le (hD : IsInvariantPseudometric G D) (x y x' y' : X) :
    |D x y - D x' y'| ≤ D x x' + D y y' :=
  pseudometric_abs_sub_le hD.symm hD.triangle x y x' y'

/-- Truncating a continuous $G$-invariant pseudometric at $1$ preserves all axioms. -/
theorem IsInvariantPseudometric.min_one (hD : IsInvariantPseudometric G D) :
    IsInvariantPseudometric G (fun x y ↦ min (D x y) 1) := by
  refine ⟨hD.continuous.min continuous_const, fun x ↦ by simp [hD.self x],
    fun x y ↦ by dsimp only; rw [hD.symm x y], fun x y z ↦ ?_,
    fun g x y ↦ by dsimp only; rw [hD.vadd g x y]⟩
  dsimp only
  by_cases hxy : 1 ≤ D x y
  · linarith [min_le_right (D x z) 1, min_eq_right hxy, le_min (hD.nonneg y z) zero_le_one]
  · by_cases hyz : 1 ≤ D y z
    · linarith [min_le_right (D x z) 1, min_eq_right hyz, le_min (hD.nonneg x y) zero_le_one]
    · push Not at hxy hyz
      rw [min_eq_left hxy.le, min_eq_left hyz.le]
      exact (min_le_left _ _).trans (hD.triangle x y z)

/-- Pulling back a continuous $G$-invariant pseudometric along a continuous $G$-equivariant map
yields a continuous $G$-invariant pseudometric on the domain. -/
theorem IsInvariantPseudometric.comp {Y : Type*} [TopologicalSpace Y] [VAdd G Y]
    {D : Y → Y → ℝ} (hD : IsInvariantPseudometric G D) {f : X → Y} (hfc : Continuous f)
    (heq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) :
    IsInvariantPseudometric G (fun x y ↦ D (f x) (f y)) :=
  ⟨hD.continuous.comp (hfc.prodMap hfc), fun x ↦ hD.self (f x), fun x y ↦ hD.symm (f x) (f y),
    fun x y z ↦ hD.triangle (f x) (f y) (f z),
    fun g x y ↦ by dsimp only; rw [heq, heq, hD.vadd]⟩

end InvariantPseudometricBasic

/-- The identically zero function is a continuous $G$-invariant pseudometric. -/
theorem isInvariantPseudometric_zero (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    IsInvariantPseudometric G (fun _ _ : X ↦ (0 : ℝ)) :=
  ⟨continuous_const, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ rfl⟩

/-- The *equicontinuous structure relation* on a topological $G$-space $X$: two points $x, y \in X$
are related if they cannot be separated by any continuous $G$-invariant pseudometric on $X$. -/
def EquicStructureRel (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X] (x y : X) : Prop :=
  ∀ D : X → X → ℝ, IsInvariantPseudometric G D → D x y = 0

/-- Definitional unfolding of `AddAction.EquicStructureRel`. -/
lemma equicStructureRel_def (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X] (x y : X) :
    EquicStructureRel G x y = (∀ D : X → X → ℝ, IsInvariantPseudometric G D → D x y = 0) :=
  rfl

section EquicStructureRelBasic

variable {G X : Type*} [TopologicalSpace X] [VAdd G X]

lemma equicStructureRel_iff {x y : X} :
    EquicStructureRel G x y ↔ ∀ D : X → X → ℝ, IsInvariantPseudometric G D → D x y = 0 :=
  Iff.rfl

/-- Reflexivity of `AddAction.EquicStructureRel`. -/
theorem equicStructureRel_refl (x : X) : EquicStructureRel G x x :=
  fun _ hD ↦ hD.self x

/-- Symmetry of `AddAction.EquicStructureRel`. -/
theorem EquicStructureRel.symm {x y : X} (h : EquicStructureRel G x y) :
    EquicStructureRel G y x :=
  fun D hD ↦ (hD.symm y x).trans (h D hD)

/-- Transitivity of `AddAction.EquicStructureRel`. -/
theorem EquicStructureRel.trans {x y z : X} (hxy : EquicStructureRel G x y)
    (hyz : EquicStructureRel G y z) : EquicStructureRel G x z := fun D hD ↦ by
  have hle := hD.triangle x y z
  rw [hxy D hD, hyz D hD, add_zero] at hle
  exact le_antisymm hle (hD.nonneg x z)

/-- Simultaneous $G$-translation invariance of `AddAction.EquicStructureRel`. -/
theorem EquicStructureRel.vadd (g : G) {x y : X} (h : EquicStructureRel G x y) :
    EquicStructureRel G (g +ᵥ x) (g +ᵥ y) :=
  fun D hD ↦ (hD.vadd g x y).trans (h D hD)

/-- Continuous $G$-equivariant maps preserve `AddAction.EquicStructureRel G`. -/
theorem EquicStructureRel.map {Y : Type*} [TopologicalSpace Y] [VAdd G Y] {f : X → Y}
    (hfc : Continuous f) (heq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) {x y : X}
    (h : EquicStructureRel G x y) : EquicStructureRel G (f x) (f y) :=
  fun _ hD ↦ h _ (hD.comp hfc heq)

end EquicStructureRelBasic

/-- `AddAction.EquicStructureRel G` is unconditionally an equivalence relation on $X$. -/
theorem equivalence_equicStructureRel (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    Equivalence (EquicStructureRel G (X := X)) :=
  ⟨equicStructureRel_refl, EquicStructureRel.symm, EquicStructureRel.trans⟩

/-- On an additive group action, `EquicStructureRel G (g +ᵥ x) (g +ᵥ y)` is equivalent to
`EquicStructureRel G x y`. -/
theorem equicStructureRel_vadd_iff {G X : Type*} [AddGroup G] [TopologicalSpace X] [AddAction G X]
    (g : G) {x y : X} : EquicStructureRel G (g +ᵥ x) (g +ᵥ y) ↔ EquicStructureRel G x y :=
  ⟨fun h ↦ by simpa only [neg_vadd_vadd] using h.vadd (-g), EquicStructureRel.vadd g⟩

/-- The graph `{(x, y) | EquicStructureRel G x y}` is unconditionally closed in $X \times X$. -/
theorem isClosed_equicStructureRel (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    IsClosed {p : X × X | EquicStructureRel G p.1 p.2} := by
  have heq : {p : X × X | EquicStructureRel G p.1 p.2} =
      ⋂ D : {D : X → X → ℝ // IsInvariantPseudometric G D}, Function.uncurry D.1 ⁻¹' {0} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Function.uncurry_apply_pair, equicStructureRel_iff, Subtype.forall]
  rw [heq]
  exact isClosed_iInter fun D ↦ isClosed_singleton.preimage D.2.continuous

/-- The `Setoid X` defined by `AddAction.EquicStructureRel`. -/
def equicStructureSetoid (G X : Type*) [TopologicalSpace X] [VAdd G X] : Setoid X where
  r := EquicStructureRel G
  iseqv := equivalence_equicStructureRel G X

@[simp]
lemma equicStructureSetoid_r {G X : Type*} [TopologicalSpace X] [VAdd G X] {x y : X} :
    (equicStructureSetoid G X).r x y ↔ EquicStructureRel G x y :=
  Iff.rfl

/-- On a compact uniform space, every classically regionally proximal pair belongs to the
equicontinuous structure relation `AddAction.EquicStructureRel G`. -/
theorem IsClassicalRP.equicStructureRel {G X : Type*} [UniformSpace X] [CompactSpace X] [VAdd G X]
    {x y : X} (hRP : IsClassicalRP G x y) : EquicStructureRel G x y := by
  intro D hD
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hD.nonneg x y)
  rw [zero_add]
  have huc : UniformContinuous (Function.uncurry D) :=
    CompactSpace.uniformContinuous_of_continuous hD.continuous
  have hmem : {a : (X × X) × (X × X) | |Function.uncurry D a.1 - Function.uncurry D a.2| < ε / 3} ∈
      𝓤 (X × X) := by
    have hpre := Filter.mem_map.mp
      (huc (Metric.dist_mem_uniformity (show 0 < ε / 3 by positivity)))
    simpa only [Set.preimage_ofPred_eq, Prod.map_apply, Real.dist_eq] using hpre
  rw [uniformity_prod, Filter.mem_inf_iff] at hmem
  rcases hmem with ⟨t₁, ⟨U₁, hU₁, ht₁⟩, t₂, ⟨U₂, hU₂, ht₂⟩, hsub⟩
  have hsmall : ∀ {a b : X}, (a, b) ∈ U₁ ∩ U₂ → D a b < ε / 3 := fun {a b} hab ↦ by
    have hlt : ((a, a), (a, b)) ∈ {q : (X × X) × (X × X) |
        |Function.uncurry D q.1 - Function.uncurry D q.2| < ε / 3} :=
      hsub ▸ ⟨ht₁ (refl_mem_uniformity hU₁), ht₂ hab.2⟩
    simpa only [Set.mem_ofPred_eq, Function.uncurry_apply_pair, hD.self a, zero_sub, abs_neg,
      abs_of_nonneg (hD.nonneg a b)] using hlt
  obtain ⟨x', y', g, hx', hy', hg⟩ := hRP (U₁ ∩ U₂) (Filter.inter_mem hU₁ hU₂)
  have h1 : D x x' < ε / 3 := hsmall hx'
  have h2 : D y' y < ε / 3 := by rw [hD.symm y' y]; exact hsmall hy'
  have h3 : D x' y' < ε / 3 := by rw [← hD.vadd g x' y']; exact hsmall hg
  linarith [hD.triangle x x' y, hD.triangle x' y' y]

/-- On a compact Hausdorff uniformly equicontinuous $G$-space $Z$, every pair of distinct points is
separated by a continuous $G$-invariant pseudometric on $Z$. -/
theorem exists_isInvariantPseudometric_pos_of_isUniformEquicontinuous {G Z : Type*} [AddGroup G]
    [UniformSpace Z] [CompactSpace Z] [T2Space Z] [AddAction G Z]
    [AddAction.IsUniformEquicontinuous G Z] {z₁ z₂ : Z} (hne : z₁ ≠ z₂) :
    ∃ D : Z → Z → ℝ, IsInvariantPseudometric G D ∧ 0 < D z₁ z₂ := by
  obtain ⟨φ, hφ0, hφ1, hφIcc⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := z₁)) (isClosed_singleton (x := z₂))
    (Set.disjoint_singleton.mpr hne)
  let D : Z → Z → ℝ := fun u v ↦ ⨆ g : G, |φ (g +ᵥ u) - φ (g +ᵥ v)|
  have hbd : ∀ u v : Z, BddAbove (Set.range fun g : G ↦ |φ (g +ᵥ u) - φ (g +ᵥ v)|) := by
    intro u v
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact abs_le.mpr ⟨by linarith [(hφIcc (g +ᵥ u)).1, (hφIcc (g +ᵥ v)).2],
      by linarith [(hφIcc (g +ᵥ u)).2, (hφIcc (g +ᵥ v)).1]⟩
  have hself : ∀ u : Z, D u u = 0 := fun u ↦ by simp [D]
  have hsymm : ∀ u v : Z, D u v = D v u := fun u v ↦ by simp only [D, abs_sub_comm]
  have htri : ∀ u v w : Z, D u w ≤ D u v + D v w := fun u v w ↦
    ciSup_le fun g ↦ (abs_sub_le (φ (g +ᵥ u)) (φ (g +ᵥ v)) (φ (g +ᵥ w))).trans
      (add_le_add (le_ciSup (hbd u v) g) (le_ciSup (hbd v w) g))
  have hvadd : ∀ (h : G) (u v : Z), D (h +ᵥ u) (h +ᵥ v) = D u v := fun h u v ↦ by
    change (⨆ g : G, |φ (g +ᵥ (h +ᵥ u)) - φ (g +ᵥ (h +ᵥ v))|) =
      ⨆ g : G, |φ (g +ᵥ u) - φ (g +ᵥ v)|
    simp_rw [vadd_vadd]
    exact (Equiv.addRight h).iSup_comp (g := fun k : G ↦ |φ (k +ᵥ u) - φ (k +ᵥ v)|)
  have hcont : Continuous (Function.uncurry D) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u₀, v₀⟩
    rw [Metric.continuousAt_iff']
    intro ε hε
    have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
    obtain ⟨V, hV, hVlt⟩ : ∃ V ∈ 𝓤 Z, ∀ ⦃a b : Z⦄, (a, b) ∈ V → |φ a - φ b| < ε / 3 := by
      refine ⟨{p : Z × Z | |φ p.1 - φ p.2| < ε / 3}, ?_, fun _ _ h ↦ h⟩
      have hpre := Filter.mem_map.mp
        (huc (Metric.dist_mem_uniformity (show 0 < ε / 3 by positivity)))
      simpa only [Set.preimage_ofPred_eq, Prod.map_apply, Real.dist_eq] using hpre
    obtain ⟨U, hU, hUV⟩ := isUniformEquicontinuous_iff_entourage.mp ‹_› V hV
    have hsmall : ∀ {a b : Z}, (a, b) ∈ U → D a b ≤ ε / 3 := fun hab ↦
      ciSup_le fun g ↦ (hVlt (hUV hab g)).le
    filter_upwards [prod_mem_nhds (mem_nhds_left u₀ hU) (mem_nhds_left v₀ hU)] with ⟨u, v⟩ ⟨hu, hv⟩
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
    have h1 : D u u₀ ≤ ε / 3 := by rw [hsymm u u₀]; exact hsmall hu
    have h2 : D v v₀ ≤ ε / 3 := by rw [hsymm v v₀]; exact hsmall hv
    linarith [pseudometric_abs_sub_le hsymm htri u v u₀ v₀]
  refine ⟨D, ⟨hcont, hself, hsymm, htri, hvadd⟩, ?_⟩
  have h0 : |φ ((0 : G) +ᵥ z₁) - φ ((0 : G) +ᵥ z₂)| ≤ D z₁ z₂ := le_ciSup (hbd z₁ z₂) 0
  rw [zero_vadd, zero_vadd, hφ0 rfl, hφ1 rfl] at h0
  norm_num at h0
  linarith

/-- Any continuous $G$-equivariant map $f : X \to Z$ into a compact Hausdorff uniformly
equicontinuous $G$-space $Z$ identifies every pair in `AddAction.EquicStructureRel G`. -/
theorem eq_of_equicStructureRel_of_isUniformEquicontinuous {G X Z : Type*} [AddGroup G]
    [TopologicalSpace X] [VAdd G X] [UniformSpace Z] [CompactSpace Z] [T2Space Z]
    [AddAction G Z] [AddAction.IsUniformEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (heq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) {x y : X}
    (hrel : EquicStructureRel G x y) : f x = f y := by
  by_contra hne
  obtain ⟨D, hD, hpos⟩ := exists_isInvariantPseudometric_pos_of_isUniformEquicontinuous (G := G) hne
  linarith [hrel (fun a b ↦ D (f a) (f b)) (hD.comp hfc heq)]

end InvariantPseudometric

/-! ### Section 2: Baire-Category $L^1(\mu)$ Separation Theorem -/

section BaireL1Separation

private noncomputable def orbitInfDist (G : Type*) {X : Type*} [MetricSpace X] [VAdd G X]
    (x z : X) : ℝ :=
  ⨅ g : G, dist (g +ᵥ x) (g +ᵥ z)

variable {G X : Type*} [AddGroup G] [MetricSpace X] [AddAction G X]

private def finOrbitInfDist (e : ℕ → G) : ℕ → X → X → ℝ
  | 0, x, z => dist (e 0 +ᵥ x) (e 0 +ᵥ z)
  | n + 1, x, z => min (finOrbitInfDist e n x z) (dist (e (n + 1) +ᵥ x) (e (n + 1) +ᵥ z))

private lemma finOrbitInfDist_nonneg (e : ℕ → G) :
    ∀ (N : ℕ) (x z : X), 0 ≤ finOrbitInfDist e N x z
  | 0, _, _ => dist_nonneg
  | n + 1, x, z => le_min (finOrbitInfDist_nonneg e n x z) dist_nonneg

private lemma finOrbitInfDist_le_dist_apply (e : ℕ → G) :
    ∀ {N k : ℕ}, k ≤ N → ∀ x z : X, finOrbitInfDist e N x z ≤ dist (e k +ᵥ x) (e k +ᵥ z)
  | 0, 0, _, _, _ => le_rfl
  | n + 1, k, hk, x, z => by
    rcases Nat.le_succ_iff.mp hk with hkn | rfl
    · exact (min_le_left _ _).trans (finOrbitInfDist_le_dist_apply e hkn x z)
    · exact min_le_right _ _

private lemma le_finOrbitInfDist_iff (e : ℕ → G) {c : ℝ} {x z : X} :
    ∀ N : ℕ, c ≤ finOrbitInfDist e N x z ↔ ∀ k ≤ N, c ≤ dist (e k +ᵥ x) (e k +ᵥ z)
  | 0 => ⟨fun h k hk ↦ Nat.le_zero.mp hk ▸ h, fun h ↦ h 0 le_rfl⟩
  | n + 1 => by
    simp only [finOrbitInfDist, le_min_iff, le_finOrbitInfDist_iff e n]
    refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_,
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl⟩⟩
    rcases Nat.le_succ_iff.mp hk with hkn | rfl
    · exact h1 k hkn
    · exact h2

private lemma continuous_finOrbitInfDist [ContinuousConstVAdd G X] (e : ℕ → G) :
    ∀ N : ℕ, Continuous (Function.uncurry (finOrbitInfDist (X := X) e N))
  | 0 => continuous_dist.comp
      (((continuous_const_vadd (e 0)).comp continuous_fst).prodMk
        ((continuous_const_vadd (e 0)).comp continuous_snd))
  | n + 1 => (continuous_finOrbitInfDist e n).min <| continuous_dist.comp
      (((continuous_const_vadd (e (n + 1))).comp continuous_fst).prodMk
        ((continuous_const_vadd (e (n + 1))).comp continuous_snd))

private lemma orbitInfDist_le_dist_vadd (g : G) (x z : X) :
    orbitInfDist G x z ≤ dist (g +ᵥ x) (g +ᵥ z) :=
  ciInf_le ⟨0, by rintro _ ⟨h, rfl⟩; exact dist_nonneg⟩ g

private lemma orbitInfDist_le_finOrbitInfDist (e : ℕ → G) (N : ℕ) (x z : X) :
    orbitInfDist G x z ≤ finOrbitInfDist e N x z :=
  (le_finOrbitInfDist_iff e N).mpr fun k _ ↦ orbitInfDist_le_dist_vadd (e k) x z

private lemma orbitInfDist_vadd (h : G) (x z : X) :
    orbitInfDist G (h +ᵥ x) (h +ᵥ z) = orbitInfDist G x z := by
  change (⨅ k : G, dist (k +ᵥ (h +ᵥ x)) (k +ᵥ (h +ᵥ z))) =
    ⨅ k : G, dist (k +ᵥ x) (k +ᵥ z)
  simp_rw [vadd_vadd]
  exact (Equiv.addRight h).iInf_comp (g := fun k : G ↦ dist (k +ᵥ x) (k +ᵥ z))

private lemma orbitInfDist_vadd_left (g : G) (x z : X) :
    orbitInfDist G (g +ᵥ x) z = orbitInfDist G x ((-g) +ᵥ z) := by
  rw [← orbitInfDist_vadd (-g) (g +ᵥ x) z, neg_vadd_vadd]

private lemma tendsto_finOrbitInfDist {e : ℕ → G} (he : Function.Surjective e) (x z : X) :
    Tendsto (fun N : ℕ ↦ finOrbitInfDist e N x z) atTop (𝓝 (orbitInfDist G x z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (orbitInfDist G x z) hε)
  obtain ⟨N, rfl⟩ := he g
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (orbitInfDist_le_finOrbitInfDist e n x z))]
  have h1 : finOrbitInfDist e n x z ≤ finOrbitInfDist e N x z :=
    (antitone_nat_of_succ_le (f := fun k ↦ finOrbitInfDist e k x z) fun _ ↦ min_le_left _ _) hn
  linarith [finOrbitInfDist_le_dist_apply e (N := N) le_rfl x z]

private lemma integrable_orbitInfDist [Countable G] [CompactSpace X] [ContinuousConstVAdd G X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    Integrable (fun z : X ↦ orbitInfDist G x z) μ := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have hmeas : Measurable (fun z : X ↦ orbitInfDist G x z) :=
    measurable_of_tendsto_metrizable
      (fun N ↦ ((continuous_finOrbitInfDist e N).comp
        (continuous_const.prodMk continuous_id)).measurable)
      (tendsto_pi_nhds.mpr fun z ↦ tendsto_finOrbitInfDist he x z)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Metric.diam (Set.univ : Set X)) (Eventually.of_forall fun z ↦ ?_)
  have hnn : 0 ≤ orbitInfDist G x z := le_ciInf fun _ ↦ dist_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h0 : orbitInfDist G x z ≤ dist x z := by
    simpa only [zero_vadd] using orbitInfDist_le_dist_vadd (G := G) 0 x z
  exact h0.trans
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ z))

private lemma integrable_finOrbitInfDist [CompactSpace X] [ContinuousConstVAdd G X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : ℕ → G) (N : ℕ) (x : X) :
    Integrable (fun z : X ↦ finOrbitInfDist e N x z) μ :=
  ((continuous_finOrbitInfDist e N).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma tendsto_integral_finOrbitInfDist [CompactSpace X]
    [ContinuousConstVAdd G X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {e : ℕ → G} (he : Function.Surjective e) (x : X) :
    Tendsto (fun N : ℕ ↦ ∫ z, finOrbitInfDist e N x z ∂μ) atTop
      (𝓝 (∫ z, orbitInfDist G x z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ : X ↦ Metric.diam (Set.univ : Set X))
    (fun N ↦ ((continuous_finOrbitInfDist e N).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun N ↦ Eventually.of_forall fun z ↦ ?_)
    (Eventually.of_forall fun z ↦ tendsto_finOrbitInfDist he x z)
  rw [Real.norm_eq_abs, abs_of_nonneg (finOrbitInfDist_nonneg e N x z)]
  exact (finOrbitInfDist_le_dist_apply e (Nat.zero_le N) x z).trans
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))

private lemma continuous_integral_uncurry [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {H : X × X → ℝ} (hH : Continuous H) :
    Continuous (fun x : X ↦ ∫ z, H (x, z) ∂μ) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨δ, hδ, hδlt⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hH) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hI : ∀ a : X, Integrable (fun z ↦ H (a, z)) μ := fun a ↦
    (hH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hI x) (hI x₀)]
  have hle : |∫ z, (H (x, z) - H (x₀, z)) ∂μ| ≤ ∫ _ : X, (ε / 2 : ℝ) ∂μ :=
    abs_integral_le_integral_abs.trans <|
      integral_mono ((hI x).sub (hI x₀)).abs (integrable_const _) fun z ↦ by
        have hpd : dist (x, z) (x₀, z) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx
        exact (Real.dist_eq (H (x, z)) (H (x₀, z)) ▸ hδlt hpd).le
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

private lemma isInvariantPseudometric_l1OrbitInfDist [Countable G] [CompactSpace X] [Nonempty X]
    [ContinuousConstVAdd G X] [AddAction.IsMinimal G X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) :
    IsInvariantPseudometric G
      (fun x y : X ↦ ∫ z, |orbitInfDist G x z - orbitInfDist G y z| ∂μ) := by
  let Φ : X → X → ℝ := fun x y ↦ ∫ z, |orbitInfDist G x z - orbitInfDist G y z| ∂μ
  have hInt : ∀ x y : X, Integrable (fun z ↦ |orbitInfDist G x z - orbitInfDist G y z|) μ :=
    fun x y ↦ ((integrable_orbitInfDist (G := G) μ x).sub
      (integrable_orbitInfDist (G := G) μ y)).abs
  have hself : ∀ x : X, Φ x x = 0 := fun x ↦ by simp [Φ]
  have hsymm : ∀ x y : X, Φ x y = Φ y x := fun x y ↦ by simp only [Φ, abs_sub_comm]
  have htri : ∀ x y w : X, Φ x w ≤ Φ x y + Φ y w := fun x y w ↦ by
    rw [← integral_add (hInt x y) (hInt y w)]
    exact integral_mono (hInt x w) ((hInt x y).add (hInt y w))
      fun z ↦ abs_sub_le (orbitInfDist G x z) (orbitInfDist G y z) (orbitInfDist G w z)
  have hvadd : ∀ (g : G) (x y : X), Φ (g +ᵥ x) (g +ᵥ y) = Φ x y := fun g x y ↦ by
    change (∫ z, |orbitInfDist G (g +ᵥ x) z - orbitInfDist G (g +ᵥ y) z| ∂μ) =
      ∫ z, |orbitInfDist G x z - orbitInfDist G y z| ∂μ
    simp_rw [orbitInfDist_vadd_left g]
    let e : X ≃ᵐ X := (Homeomorph.vadd (-g)).toMeasurableEquiv
    exact (hinv (-g)).integral_comp' (f := e) (fun z ↦ |orbitInfDist G x z - orbitInfDist G y z|)
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have hsmall_nbhd : ∀ {r : ℝ}, 0 < r → ∀ x : X,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, Φ u x < r := by
    intro r hr
    let A : ℕ → Set X := fun N ↦
      {x : X | ∀ m ≥ N, ∫ z, (finOrbitInfDist e N x z - finOrbitInfDist e m x z) ∂μ ≤ r / 6}
    have hAcl : ∀ N : ℕ, IsClosed (A N) := fun N ↦ by
      have heq : A N = ⋂ (m : ℕ) (_ : N ≤ m),
          (fun x : X ↦ ∫ z, (finOrbitInfDist e N x z - finOrbitInfDist e m x z) ∂μ) ⁻¹'
            Set.Iic (r / 6) := by ext x; simp [A]
      rw [heq]
      exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
        isClosed_Iic.preimage (continuous_integral_uncurry μ
          ((continuous_finOrbitInfDist e N).sub (continuous_finOrbitInfDist e m)))
    have hAcov : ⋃ N : ℕ, A N = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_integral_finOrbitInfDist (G := G) μ he x)
        (r / 6) (by positivity)
      refine Set.mem_iUnion.mpr ⟨N, fun m hm ↦ ?_⟩
      have hIntN := integrable_finOrbitInfDist (G := G) μ e N x
      have hIntm := integrable_finOrbitInfDist (G := G) μ e m x
      rw [integral_sub hIntN hIntm]
      have hFm : ∫ z, orbitInfDist G x z ∂μ ≤ ∫ z, finOrbitInfDist e m x z ∂μ :=
        integral_mono (integrable_orbitInfDist (G := G) μ x) hIntm
          fun z ↦ orbitInfDist_le_finOrbitInfDist e m x z
      have hFN : |(∫ z, finOrbitInfDist e N x z ∂μ) - ∫ z, orbitInfDist G x z ∂μ| < r / 6 := by
        simpa only [Real.dist_eq] using hN N le_rfl
      linarith [(abs_lt.mp hFN).2]
    obtain ⟨N₀, x₁, hx₁⟩ := nonempty_interior_of_iUnion_of_closed hAcl hAcov
    have hA_lim : ∀ u ∈ interior (A N₀),
        ∫ z, (finOrbitInfDist e N₀ u z - orbitInfDist G u z) ∂μ ≤ r / 6 := fun u hu ↦ by
      have hIntN := integrable_finOrbitInfDist (G := G) μ e N₀ u
      rw [integral_sub hIntN (integrable_orbitInfDist (G := G) μ u)]
      refine le_of_tendsto
        (tendsto_const_nhds.sub (tendsto_integral_finOrbitInfDist (G := G) μ he u))
        (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)
      rw [← integral_sub hIntN (integrable_finOrbitInfDist (G := G) μ e m u)]
      exact interior_subset hu m hm
    obtain ⟨δ, hδ, hδlt⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_finOrbitInfDist (X := X) e N₀))
      (r / 3) (by positivity)
    let W : Set X := interior (A N₀) ∩ Metric.ball x₁ (δ / 2)
    have hWbound : ∀ u ∈ W, ∀ v ∈ W, Φ u v < r := fun u hu v hv ↦ by
      have hduv : dist u v < δ := by
        have h1 : dist u x₁ < δ / 2 := Metric.mem_ball.mp hu.2
        have h2 : dist x₁ v < δ / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv.2
        linarith [dist_triangle u x₁ v]
      let du : X → ℝ := fun z ↦ finOrbitInfDist e N₀ u z - orbitInfDist G u z
      let dv : X → ℝ := fun z ↦ finOrbitInfDist e N₀ v z - orbitInfDist G v z
      have hIntDu : Integrable du μ :=
        (integrable_finOrbitInfDist (G := G) μ e N₀ u).sub (integrable_orbitInfDist (G := G) μ u)
      have hIntDv : Integrable dv μ :=
        (integrable_finOrbitInfDist (G := G) μ e N₀ v).sub (integrable_orbitInfDist (G := G) μ v)
      have hmono : Φ u v ≤ ∫ z, (du z + r / 3 + dv z) ∂μ :=
        integral_mono (hInt u v) ((hIntDu.add (integrable_const _)).add hIntDv) fun z ↦ by
          have hpd : dist (u, z) (v, z) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hduv
          have hmid : |finOrbitInfDist e N₀ u z - finOrbitInfDist e N₀ v z| < r / 3 := by
            simpa only [Function.uncurry_apply_pair, Real.dist_eq] using hδlt hpd
          have h1 : |orbitInfDist G u z - finOrbitInfDist e N₀ u z| = du z := by
            rw [abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (orbitInfDist_le_finOrbitInfDist e N₀ u z))]
          have h2 : |finOrbitInfDist e N₀ v z - orbitInfDist G v z| = dv z :=
            abs_of_nonneg (sub_nonneg.mpr (orbitInfDist_le_finOrbitInfDist e N₀ v z))
          linarith [abs_sub_le (orbitInfDist G u z) (finOrbitInfDist e N₀ u z) (orbitInfDist G v z),
            abs_sub_le (finOrbitInfDist e N₀ u z) (finOrbitInfDist e N₀ v z) (orbitInfDist G v z)]
      have h1 := integral_add (hIntDu.add (integrable_const (r / 3))) hIntDv
      have h2 := integral_add hIntDu (integrable_const (r / 3))
      simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at h1 h2
      linarith [hA_lim u hu.1, hA_lim v hv.1]
    intro x
    obtain ⟨_, ⟨hxW, g, rfl⟩⟩ := (AddAction.dense_orbit G x).inter_open_nonempty W
      (isOpen_interior.inter Metric.isOpen_ball) ⟨x₁, hx₁, Metric.mem_ball_self (by positivity)⟩
    refine ⟨(g +ᵥ ·) ⁻¹' W, (isOpen_interior.inter Metric.isOpen_ball).preimage
      (continuous_const_vadd g), hxW, fun u hu ↦ ?_⟩
    rw [← hvadd g u x]
    exact hWbound (g +ᵥ u) hu (g +ᵥ x) hxW
  refine ⟨?_, hself, hsymm, htri, hvadd⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨Ux, hUxo, hxUx, hUx⟩ := hsmall_nbhd (show 0 < ε / 2 by positivity) x
  obtain ⟨Uy, hUyo, hyUy, hUy⟩ := hsmall_nbhd (show 0 < ε / 2 by positivity) y
  filter_upwards [(hUxo.prod hUyo).mem_nhds ⟨hxUx, hyUy⟩] with ⟨u, v⟩ ⟨hu, hv⟩
  rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
  linarith [pseudometric_abs_sub_le hsymm htri u v x y, hUx u hu, hUy v hv]

/-- **Baire-category $L^1(\mu)$ separation theorem**: on a compact metric space with a minimal
pointwise continuous action of a countable additive group $G$ preserving a Borel probability
measure $\mu$, the equicontinuous structure relation coincides with classical uniform regional
proximality. -/
theorem equicStructureRel_iff_isClassicalRP_of_invariantMeasure [Countable G] [CompactSpace X]
    [ContinuousConstVAdd G X] [AddAction.IsMinimal G X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ)
    {x y : X} : EquicStructureRel G x y ↔ IsClassicalRP G x y := by
  have : Nonempty X := ⟨x⟩
  refine ⟨fun hrel ↦ ?_, IsClassicalRP.equicStructureRel⟩
  by_contra hnotRP
  rw [isClassicalRP_iff_forall_pos_exists_dist_lt] at hnotRP
  push Not at hnotRP
  obtain ⟨ε, hε, hsep⟩ := hnotRP
  let Φ : X → X → ℝ := fun a b ↦ ∫ z, |orbitInfDist G a z - orbitInfDist G b z| ∂μ
  have hΦ0 : Φ x y = 0 := hrel Φ (isInvariantPseudometric_l1OrbitInfDist hinv)
  let W : Set X := Metric.ball y (ε / 2)
  have hμpos : 0 < μ W :=
    MeasureTheory.measure_pos_of_isOpen_of_isMinimal (IsProbabilityMeasure.ne_zero μ) hinv
      Metric.isOpen_ball ⟨y, Metric.mem_ball_self (by positivity)⟩
  have hμreal : 0 < μ.real W := ENNReal.toReal_pos hμpos.ne' (measure_ne_top μ W)
  have hInt : Integrable (fun z ↦ |orbitInfDist G x z - orbitInfDist G y z|) μ :=
    ((integrable_orbitInfDist (G := G) μ x).sub (integrable_orbitInfDist (G := G) μ y)).abs
  have hlow : ∫ z, W.indicator (fun _ ↦ ε / 2) z ∂μ ≤ Φ x y :=
    integral_mono ((integrable_const (ε / 2)).indicator Metric.isOpen_ball.measurableSet)
      hInt fun z ↦ by
        by_cases hz : z ∈ W
        · rw [Set.indicator_of_mem hz]
          have hyz : dist y z < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hz
          have hFx : ε ≤ orbitInfDist G x z :=
            le_ciInf fun g ↦ hsep x z g (by simpa using hε) (by linarith)
          have hFy0 : orbitInfDist G y z ≤ dist y z := by
            simpa only [zero_vadd] using orbitInfDist_le_dist_vadd (G := G) 0 y z
          have hFy : orbitInfDist G y z ≤ ε / 2 := hFy0.trans hyz.le
          exact (by linarith : ε / 2 ≤ orbitInfDist G x z - orbitInfDist G y z).trans
            (le_abs_self _)
        · rw [Set.indicator_of_notMem hz]; exact abs_nonneg _
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, hΦ0] at hlow
  linarith [mul_pos hμreal (show 0 < ε / 2 by positivity)]

/-- On a compact metric space with a minimal pointwise continuous action of a countable additive
group $G$ preserving a Borel probability measure $\mu$, `AddAction.IsClassicalRP G` is an
equivalence relation. -/
theorem equivalence_isClassicalRP_of_invariantMeasure [Countable G] [CompactSpace X]
    [ContinuousConstVAdd G X] [AddAction.IsMinimal G X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) :
    Equivalence (IsClassicalRP G (X := X)) := by
  have heq : IsClassicalRP G (X := X) = EquicStructureRel G (X := X) :=
    funext fun _ ↦ funext fun _ ↦
      propext (equicStructureRel_iff_isClassicalRP_of_invariantMeasure hinv).symm
  rw [heq]
  exact equivalence_equicStructureRel G X

/-- On a compact metric space with a minimal pointwise continuous action of a countable additive
group $G$ preserving a Borel probability measure $\mu$, `AddAction.RegionallyProximal ⊤ ⊤` is an
equivalence relation. -/
theorem equivalence_regionallyProximal_top_of_invariantMeasure [Countable G] [CompactSpace X]
    [ContinuousConstVAdd G X] [AddAction.IsMinimal G X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) :
    Equivalence (RegionallyProximal (⊤ : AddSubgroup G) ⊤ (X := X)) := by
  have heq : RegionallyProximal (⊤ : AddSubgroup G) ⊤ (X := X) = IsClassicalRP G (X := X) :=
    funext fun _ ↦ funext fun _ ↦ propext regionallyProximal_top_iff_isClassicalRP
  rw [heq]
  exact equivalence_isClassicalRP_of_invariantMeasure hinv

end BaireL1Separation

section BaireL1FinInt

variable {k : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
  [AddAction.IsMinimal (Fin k → ℤ) X]

/-- For a minimal pointwise continuous `(Fin k → ℤ)`-action on a compact metric space, the
equicontinuous structure relation coincides with classical uniform regional proximality. -/
theorem equicStructureRel_iff_isClassicalRP_fin_int {x y : X} :
    EquicStructureRel (Fin k → ℤ) x y ↔ IsClassicalRP (Fin k → ℤ) x y := by
  have : Nonempty X := ⟨x⟩
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, _, _, hinv⟩ :=
    MeasureTheory.exists_vaddInvariant_probabilityMeasure_fin_int (k := k) (X := X)
  exact equicStructureRel_iff_isClassicalRP_of_invariantMeasure hinv

/-- For a minimal pointwise continuous `(Fin k → ℤ)`-action on a compact metric space, the
equicontinuous structure relation coincides with `AddAction.RegionallyProximal ⊤ ⊤`. -/
theorem equicStructureRel_iff_regionallyProximal_top_fin_int {x y : X} :
    EquicStructureRel (Fin k → ℤ) x y ↔
      RegionallyProximal (⊤ : AddSubgroup (Fin k → ℤ)) ⊤ x y :=
  equicStructureRel_iff_isClassicalRP_fin_int.trans regionallyProximal_top_iff_isClassicalRP.symm

/-- For a minimal pointwise continuous `(Fin k → ℤ)`-action on a compact metric space, classical
uniform regional proximality is an equivalence relation. -/
theorem equivalence_isClassicalRP_fin_int :
    Equivalence (IsClassicalRP (Fin k → ℤ) (X := X)) := by
  have heq : IsClassicalRP (Fin k → ℤ) (X := X) = EquicStructureRel (Fin k → ℤ) (X := X) :=
    funext fun _ ↦ funext fun _ ↦ propext equicStructureRel_iff_isClassicalRP_fin_int.symm
  rw [heq]
  exact equivalence_equicStructureRel (Fin k → ℤ) X

/-- For a minimal pointwise continuous `(Fin k → ℤ)`-action on a compact metric space, cube regional
proximality `AddAction.RegionallyProximal ⊤ ⊤` is an equivalence relation. -/
theorem equivalence_regionallyProximal_top_fin_int :
    Equivalence (RegionallyProximal (⊤ : AddSubgroup (Fin k → ℤ)) ⊤ (X := X)) := by
  have heq : RegionallyProximal (⊤ : AddSubgroup (Fin k → ℤ)) ⊤ (X := X) =
      EquicStructureRel (Fin k → ℤ) (X := X) :=
    funext fun _ ↦ funext fun _ ↦ propext equicStructureRel_iff_regionallyProximal_top_fin_int.symm
  rw [heq]
  exact equivalence_equicStructureRel (Fin k → ℤ) X

end BaireL1FinInt

/-! ### Section 3: Maximal Equicontinuous Factor and Rotation Conjugacy -/

section MaximalEquicontinuousFactor

/-- On any second-countable topological $G$-space $X$, there exists a single continuous
$G$-invariant pseudometric $D^*$ whose zero set is precisely `AddAction.EquicStructureRel G`. -/
theorem exists_isInvariantPseudometric_eq_zero_iff (G X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [VAdd G X] :
    ∃ D : X → X → ℝ, IsInvariantPseudometric G D ∧
      ∀ x y : X, D x y = 0 ↔ EquicStructureRel G x y := by
  classical
  let U : Set (X × X) := {p : X × X | ¬ EquicStructureRel G p.1 p.2}
  have hsep : ∀ p : U, ∃ D : X → X → ℝ, IsInvariantPseudometric G D ∧ 0 < D p.1.1 p.1.2 := by
    rintro ⟨⟨x, y⟩, hnot⟩
    rw [Set.mem_ofPred_eq, equicStructureRel_iff] at hnot
    push Not at hnot
    obtain ⟨D, hD, hne⟩ := hnot
    exact ⟨D, hD, lt_of_le_of_ne (hD.nonneg x y) hne.symm⟩
  choose Dp hDp hDp_pos using hsep
  let V : U → Set (X × X) := fun p ↦ {q : X × X | 0 < Dp p q.1 q.2}
  obtain ⟨T, hTcnt, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable V
    fun p ↦ isOpen_Ioi.preimage (hDp p).continuous
  have hseq : ∃ f : ℕ → X → X → ℝ, (∀ n, IsInvariantPseudometric G (f n)) ∧
      ∀ x y : X, ¬ EquicStructureRel G x y → ∃ n : ℕ, 0 < f n x y := by
    by_cases hTne : T.Nonempty
    · obtain ⟨g, hg⟩ := hTcnt.exists_surjective hTne
      refine ⟨fun n ↦ Dp (g n).1, fun n ↦ hDp (g n).1, fun x y hnot ↦ ?_⟩
      have hmem : (x, y) ∈ ⋃ p ∈ T, V p :=
        hTcov.symm ▸ Set.mem_iUnion.mpr ⟨⟨(x, y), hnot⟩, hDp_pos ⟨(x, y), hnot⟩⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨p, hpT, hpV⟩
      obtain ⟨n, hn⟩ := hg ⟨p, hpT⟩
      have hpos : 0 < Dp p x y := hpV
      exact ⟨n, by simpa only [hn] using hpos⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hTne
      refine ⟨fun _ _ _ ↦ 0, fun _ ↦ isInvariantPseudometric_zero G X, fun x y hnot ↦ ?_⟩
      have hmem : (x, y) ∈ ⋃ p ∈ T, V p :=
        hTcov.symm ▸ Set.mem_iUnion.mpr ⟨⟨(x, y), hnot⟩, hDp_pos ⟨(x, y), hnot⟩⟩
      simp [hTne] at hmem
  obtain ⟨f, hf, hfsep⟩ := hseq
  let term : ℕ → X → X → ℝ := fun n x y ↦ (1 / 2 : ℝ) ^ n * min (f n x y) 1
  let D : X → X → ℝ := fun x y ↦ ∑' n : ℕ, term n x y
  have hterm_nonneg : ∀ n x y, 0 ≤ term n x y := fun n x y ↦
    mul_nonneg (by positivity) (le_min ((hf n).nonneg x y) zero_le_one)
  have hterm_le : ∀ n x y, term n x y ≤ (1 / 2 : ℝ) ^ n := fun n x y ↦ by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_right (f n x y) 1)
      (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity)
  have hsumm : ∀ x y : X, Summable (fun n ↦ term n x y) := fun x y ↦
    Summable.of_nonneg_of_le (fun n ↦ hterm_nonneg n x y) (fun n ↦ hterm_le n x y)
      summable_geometric_two
  have hD : IsInvariantPseudometric G D := by
    refine ⟨continuous_tsum (fun n ↦ continuous_const.mul ((hf n).continuous.min continuous_const))
      summable_geometric_two (fun n p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg n p.1 p.2)]; exact hterm_le n p.1 p.2),
      fun x ↦ by simp [D, term, (hf _).self x],
      fun x y ↦ tsum_congr fun n ↦ by simp only [term, (hf n).symm x y], fun x y z ↦ ?_,
      fun g x y ↦ tsum_congr fun n ↦ by simp only [term, (hf n).vadd g x y]⟩
    rw [← (hsumm x y).tsum_add (hsumm y z)]
    refine (hsumm x z).tsum_le_tsum (fun n ↦ ?_) ((hsumm x y).add (hsumm y z))
    simp only [term, ← mul_add]
    exact mul_le_mul_of_nonneg_left (((hf n).min_one).triangle x y z) (by positivity)
  refine ⟨D, hD, fun x y ↦ ⟨fun hD0 ↦ ?_, fun hrel ↦ hrel D hD⟩⟩
  by_contra hnot
  obtain ⟨n, hpos⟩ := hfsep x y hnot
  linarith [mul_pos (show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity) (lt_min hpos zero_lt_one),
    (hsumm x y).le_tsum n (fun m _ ↦ hterm_nonneg m x y)]

/-- A canonical separating continuous $G$-invariant pseudometric on a second-countable $G$-space
$X$ whose zero locus equals `AddAction.EquicStructureRel G`. -/
noncomputable def canonicalInvariantPseudometric (G X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [VAdd G X] : X → X → ℝ :=
  Classical.choose (exists_isInvariantPseudometric_eq_zero_iff G X)

/-- `AddAction.canonicalInvariantPseudometric G X` is a continuous $G$-invariant pseudometric. -/
theorem isInvariantPseudometric_canonicalInvariantPseudometric (G X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [VAdd G X] :
    IsInvariantPseudometric G (canonicalInvariantPseudometric G X) :=
  (Classical.choose_spec (exists_isInvariantPseudometric_eq_zero_iff G X)).1

/-- The zero locus of `AddAction.canonicalInvariantPseudometric G X` is
`AddAction.EquicStructureRel G`. -/
@[simp, grind =]
theorem canonicalInvariantPseudometric_eq_zero_iff {G X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [VAdd G X] {x y : X} :
    canonicalInvariantPseudometric G X x y = 0 ↔ EquicStructureRel G x y :=
  (Classical.choose_spec (exists_isInvariantPseudometric_eq_zero_iff G X)).2 x y

/-- The *maximal equicontinuous factor* of a topological $G$-space $X$, defined as the quotient of
$X$ by the equicontinuous structure relation `AddAction.EquicStructureRel G`. -/
@[ext]
structure MaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X] [VAdd G X] where
  /-- The underlying equivalence class modulo `AddAction.EquicStructureRel G`. -/
  toQuotient : Quotient (equicStructureSetoid G X)

/-- The canonical projection onto `AddAction.MaximalEquicontinuousFactor G X`. -/
def maximalEquicontinuousProj (G X : Type*) [TopologicalSpace X] [VAdd G X] (x : X) :
    MaximalEquicontinuousFactor G X :=
  ⟨Quotient.mk (equicStructureSetoid G X) x⟩

/-- Definitional unfolding of `AddAction.maximalEquicontinuousProj`. -/
lemma maximalEquicontinuousProj_def (G X : Type*) [TopologicalSpace X] [VAdd G X] (x : X) :
    maximalEquicontinuousProj G X x = ⟨Quotient.mk (equicStructureSetoid G X) x⟩ :=
  rfl

/-- `AddAction.maximalEquicontinuousProj G X` is surjective. -/
theorem maximalEquicontinuousProj_surjective (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    Function.Surjective (maximalEquicontinuousProj G X) := by
  rintro ⟨q⟩; induction q using Quotient.ind with | _ x => exact ⟨x, rfl⟩

/-- Two points have the same image under `maximalEquicontinuousProj G X` if and only if they are
related by `AddAction.EquicStructureRel G`. -/
@[simp, grind =]
theorem maximalEquicontinuousProj_eq_iff {G X : Type*} [TopologicalSpace X] [VAdd G X] {x y : X} :
    maximalEquicontinuousProj G X x = maximalEquicontinuousProj G X y ↔
      EquicStructureRel G x y :=
  ⟨fun h ↦ Quotient.exact (congrArg MaximalEquicontinuousFactor.toQuotient h),
    fun h ↦ MaximalEquicontinuousFactor.ext (Quotient.sound h)⟩

/-- Quotient topology on `AddAction.MaximalEquicontinuousFactor G X`. -/
instance instTopologicalSpaceMaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X]
    [VAdd G X] : TopologicalSpace (MaximalEquicontinuousFactor G X) :=
  TopologicalSpace.coinduced (maximalEquicontinuousProj G X) ‹TopologicalSpace X›

/-- `AddAction.maximalEquicontinuousProj G X` is a topological quotient map. -/
theorem isQuotientMap_maximalEquicontinuousProj (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    IsQuotientMap (maximalEquicontinuousProj G X) :=
  ⟨⟨rfl⟩, maximalEquicontinuousProj_surjective G X⟩

/-- `AddAction.maximalEquicontinuousProj G X` is continuous. -/
@[continuity, fun_prop]
theorem continuous_maximalEquicontinuousProj (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    Continuous (maximalEquicontinuousProj G X) :=
  (isQuotientMap_maximalEquicontinuousProj G X).continuous

/-- Compactness descends to `AddAction.MaximalEquicontinuousFactor G X`. -/
instance instCompactSpaceMaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X]
    [CompactSpace X] [VAdd G X] : CompactSpace (MaximalEquicontinuousFactor G X) :=
  ⟨by
    have h := isCompact_univ.image (continuous_maximalEquicontinuousProj G X)
    rwa [Set.image_univ, (maximalEquicontinuousProj_surjective G X).range_eq] at h⟩

/-- Nonemptiness descends to `AddAction.MaximalEquicontinuousFactor G X`. -/
instance instNonemptyMaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X] [Nonempty X]
    [VAdd G X] : Nonempty (MaximalEquicontinuousFactor G X) :=
  Nonempty.map (maximalEquicontinuousProj G X) ‹Nonempty X›

/-- Induced $G$-action on `AddAction.MaximalEquicontinuousFactor G X`. -/
instance instVAddMaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    VAdd G (MaximalEquicontinuousFactor G X) where
  vadd g q :=
    ⟨Quotient.lift (fun x ↦ Quotient.mk (equicStructureSetoid G X) (g +ᵥ x))
      (fun _ _ h ↦ Quotient.sound (EquicStructureRel.vadd g h)) q.toQuotient⟩

/-- Equivariance of `AddAction.maximalEquicontinuousProj G X`. -/
@[simp, grind =]
theorem maximalEquicontinuousProj_vadd {G X : Type*} [TopologicalSpace X] [VAdd G X]
    (g : G) (x : X) :
    maximalEquicontinuousProj G X (g +ᵥ x) = g +ᵥ maximalEquicontinuousProj G X x :=
  rfl

/-- `AddAction G` instance on `AddAction.MaximalEquicontinuousFactor G X`. -/
instance instAddActionMaximalEquicontinuousFactor (G X : Type*) [AddMonoid G] [TopologicalSpace X]
    [AddAction G X] : AddAction G (MaximalEquicontinuousFactor G X) where
  zero_vadd q := by
    obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q
    rw [← maximalEquicontinuousProj_vadd, zero_vadd]
  add_vadd g h q := by
    obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q
    rw [← maximalEquicontinuousProj_vadd, ← maximalEquicontinuousProj_vadd,
      ← maximalEquicontinuousProj_vadd, add_vadd]

/-- Pointwise continuity of the $G$-action on `AddAction.MaximalEquicontinuousFactor G X`. -/
instance instContinuousConstVAddMaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X]
    [VAdd G X] [ContinuousConstVAdd G X] :
    ContinuousConstVAdd G (MaximalEquicontinuousFactor G X) where
  continuous_const_vadd g := by
    rw [(isQuotientMap_maximalEquicontinuousProj G X).continuous_iff]
    exact (continuous_maximalEquicontinuousProj G X).comp (continuous_const_vadd g)

/-- `AddAction.maximalEquicontinuousProj G X` is a $G$-factor map. -/
theorem isFactorMap_maximalEquicontinuousProj (G X : Type*) [TopologicalSpace X] [VAdd G X] :
    IsFactorMap G (maximalEquicontinuousProj G X) :=
  ⟨continuous_maximalEquicontinuousProj G X, maximalEquicontinuousProj_surjective G X,
    maximalEquicontinuousProj_vadd⟩

/-- Minimality descends to `AddAction.MaximalEquicontinuousFactor G X`. -/
theorem isMinimal_maximalEquicontinuousFactor (G X : Type*) [AddMonoid G] [TopologicalSpace X]
    [AddAction G X] [AddAction.IsMinimal G X] :
    AddAction.IsMinimal G (MaximalEquicontinuousFactor G X) :=
  (isFactorMap_maximalEquicontinuousProj G X).isMinimal

/-- Quotient metric descended from `AddAction.canonicalInvariantPseudometric G X`. -/
noncomputable def maximalEquicontinuousDist (G X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [VAdd G X] (q₁ q₂ : MaximalEquicontinuousFactor G X) : ℝ :=
  Quotient.lift₂ (canonicalInvariantPseudometric G X)
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have habs := (isInvariantPseudometric_canonicalInvariantPseudometric G X).abs_sub_le
        a₁ b₁ a₂ b₂
      rw [canonicalInvariantPseudometric_eq_zero_iff.mpr ha,
        canonicalInvariantPseudometric_eq_zero_iff.mpr hb, add_zero] at habs
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs))
    q₁.toQuotient q₂.toQuotient

/-- Evaluation of `maximalEquicontinuousDist G X` on projected points. -/
@[simp, grind =]
theorem maximalEquicontinuousDist_proj {G X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [VAdd G X] (x y : X) :
    maximalEquicontinuousDist G X (maximalEquicontinuousProj G X x)
      (maximalEquicontinuousProj G X y) = canonicalInvariantPseudometric G X x y :=
  rfl

/-- Canonical $G$-invariant `MetricSpace` structure on `AddAction.MaximalEquicontinuousFactor G X`
for any compact second-countable (in particular compact metric) $G$-space $X$, whose underlying
topology agrees definitionally with the quotient topology. -/
noncomputable instance instMetricSpaceMaximalEquicontinuousFactor (G X : Type*)
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [VAdd G X] :
    MetricSpace (MaximalEquicontinuousFactor G X) := by
  let d := maximalEquicontinuousDist G X
  have hD := isInvariantPseudometric_canonicalInvariantPseudometric G X
  have hd_self : ∀ q, d q q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q; exact hD.self x
  have hd_comm : ∀ q₁ q₂, d q₁ q₂ = d q₂ q₁ := fun q₁ q₂ ↦ by
    obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q₁
    obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q₂; exact hD.symm x y
  have hd_tri : ∀ q₁ q₂ q₃, d q₁ q₃ ≤ d q₁ q₂ + d q₂ q₃ := fun q₁ q₂ q₃ ↦ by
    obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q₁
    obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q₂
    obtain ⟨z, rfl⟩ := maximalEquicontinuousProj_surjective G X q₃; exact hD.triangle x y z
  have hd_eq : ∀ q₁ q₂, d q₁ q₂ = 0 → q₁ = q₂ := fun q₁ q₂ h0 ↦ by
    obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q₁
    obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q₂
    exact maximalEquicontinuousProj_eq_iff.mpr (canonicalInvariantPseudometric_eq_zero_iff.mp h0)
  have hopen : ∀ s : Set (MaximalEquicontinuousFactor G X),
      IsOpen s ↔ ∀ q ∈ s, ∃ ε > 0, ∀ q', d q q' < ε → q' ∈ s := fun s ↦ by
    rw [(isQuotientMap_maximalEquicontinuousProj G X).isOpen_preimage.symm]
    refine ⟨fun hso q hqs ↦ ?_, fun hball ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q
      let K : Set X := (maximalEquicontinuousProj G X ⁻¹' s)ᶜ
      by_cases hKne : K.Nonempty
      · have hcont_x : Continuous (fun y : X ↦ canonicalInvariantPseudometric G X x y) :=
          hD.continuous.comp (continuous_const.prodMk continuous_id)
        obtain ⟨y₀, hy₀K, hmin⟩ := hso.isClosed_compl.isCompact.exists_isMinOn hKne
          hcont_x.continuousOn
        have hpos : 0 < canonicalInvariantPseudometric G X x y₀ :=
          lt_of_le_of_ne (hD.nonneg x y₀) fun h0 ↦ hy₀K <| by
            change maximalEquicontinuousProj G X y₀ ∈ s
            rwa [← maximalEquicontinuousProj_eq_iff.mpr
              (canonicalInvariantPseudometric_eq_zero_iff.mp h0.symm)]
        refine ⟨canonicalInvariantPseudometric G X x y₀, hpos, fun q' hlt ↦ ?_⟩
        obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q'
        by_contra hy_not
        exact not_lt_of_ge (hmin hy_not) hlt
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨1, zero_lt_one, fun q' _ ↦ ?_⟩
        obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q'
        by_contra hy_not
        have hyK : y ∈ K := hy_not
        rw [hKne] at hyK; exact hyK
    · obtain ⟨ε, hε, hsub⟩ := hball (maximalEquicontinuousProj G X x) hx
      refine ⟨{y : X | canonicalInvariantPseudometric G X x y < ε}, fun y hy ↦ hsub _ hy,
        isOpen_Iio.preimage (hD.continuous.comp (continuous_const.prodMk continuous_id)),
        by simpa only [Set.mem_ofPred_eq, hD.self x] using hε⟩
  exact MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hopen hd_eq

/-- Distance on `AddAction.MaximalEquicontinuousFactor G X` between projected points agrees with
`AddAction.canonicalInvariantPseudometric G X`. -/
@[simp, grind =]
theorem dist_maximalEquicontinuousProj {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [VAdd G X] (x y : X) :
    dist (maximalEquicontinuousProj G X x) (maximalEquicontinuousProj G X y) =
      canonicalInvariantPseudometric G X x y :=
  rfl

/-- Every element $g \in G$ acts by an isometry on `AddAction.MaximalEquicontinuousFactor G X`. -/
theorem isometry_vadd_maximalEquicontinuousFactor {G X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [VAdd G X] (g : G) :
    Isometry (g +ᵥ · : MaximalEquicontinuousFactor G X → MaximalEquicontinuousFactor G X) := by
  rw [isometry_iff_dist_eq]
  intro q₁ q₂
  obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q₁
  obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q₂
  exact (isInvariantPseudometric_canonicalInvariantPseudometric G X).vadd g x y

/-- The $G$-action on `AddAction.MaximalEquicontinuousFactor G X` is uniformly equicontinuous. -/
instance instIsUniformEquicontinuousMaximalEquicontinuousFactor (G X : Type*) [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [VAdd G X] :
    AddAction.IsUniformEquicontinuous G (MaximalEquicontinuousFactor G X) :=
  AddAction.isUniformEquicontinuous_of_isometry fun g ↦
    isometry_vadd_maximalEquicontinuousFactor g

/-- **Universal property of the maximal equicontinuous factor**: every $G$-factor map $f : X \to Z$
onto a compact Hausdorff uniformly equicontinuous $G$-space $Z$ factors uniquely through
`AddAction.maximalEquicontinuousProj G X` as $f = \bar{f} \circ \pi_{\mathrm{eq}}$ for a
$G$-factor map $\bar{f}$. -/
theorem existsUnique_factor_through_maximalEquicontinuousFactor {G X Z : Type*} [AddGroup G]
    [TopologicalSpace X] [VAdd G X] [UniformSpace Z] [CompactSpace Z] [T2Space Z]
    [AddAction G Z] [AddAction.IsUniformEquicontinuous G Z] {f : X → Z} (hf : IsFactorMap G f) :
    ∃! fbar : MaximalEquicontinuousFactor G X → Z,
      IsFactorMap G fbar ∧ fbar ∘ maximalEquicontinuousProj G X = f := by
  let fbar : MaximalEquicontinuousFactor G X → Z := fun q ↦
    Quotient.lift f (fun _ _ h ↦ eq_of_equicStructureRel_of_isUniformEquicontinuous
      hf.continuous hf.equivariant h) q.toQuotient
  have hfbar : IsFactorMap G fbar :=
    ⟨(isQuotientMap_maximalEquicontinuousProj G X).continuous_iff.mpr hf.continuous,
      fun z ↦ let ⟨x, hx⟩ := hf.surjective z; ⟨maximalEquicontinuousProj G X x, hx⟩,
      fun g q ↦ by
        obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q; exact hf.equivariant g x⟩
  refine ⟨fbar, ⟨hfbar, rfl⟩, fun fbar' ⟨_, hcomp'⟩ ↦ funext fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := maximalEquicontinuousProj_surjective G X q
  exact congrFun hcomp' x

/-- **Rotation conjugacy of the maximal equicontinuous factor**: for a minimal pointwise continuous
action of an abelian group $G$ on a nonempty compact second-countable (in particular compact
metric) space $X$, `AddAction.MaximalEquicontinuousFactor G X` is topologically conjugate to a
minimal translation on a compact Hausdorff abelian topological group $A$ in the same universe as
$X$. -/
theorem exists_compactAddCommGroup_rotation_conjugacy_maximalEquicontinuousFactor {G : Type*}
    {X : Type u} [AddCommGroup G] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X] [AddAction G X] [ContinuousConstVAdd G X]
    [AddAction.IsMinimal G X] :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : TopologicalSpace A) (_ : CompactSpace A)
      (_ : T2Space A) (_ : IsTopologicalAddGroup A) (α : G →+ A)
      (e : A ≃ₜ MaximalEquicontinuousFactor G X),
      DenseRange α ∧ ∀ (g : G) (a : A), e (α g + a) = g +ᵥ e a := by
  let Y := MaximalEquicontinuousFactor G X
  have _ : AddAction.IsMinimal G Y := isMinimal_maximalEquicontinuousFactor G X
  have _ : MulAction.IsMinimal (Multiplicative G) Y :=
    MulAction.isMinimal_multiplicative_iff.mpr inferInstance
  let E := MulAction.EllisSemigroup (Multiplicative G) Y
  let A : Type u := Additive E
  let hEqA : A ≃ₜ E :=
    { toEquiv := Additive.toMul, continuous_toFun := continuous_id,
      continuous_invFun := continuous_id }
  have hAcompact : CompactSpace A := hEqA.symm.compactSpace
  have hAt2 : T2Space A := ⟨fun x y hxy ↦
    t2_separation (x := Additive.toMul x) (y := Additive.toMul y) hxy⟩
  have hAtopGrp : IsTopologicalAddGroup A := {}
  let α : G →+ A :=
    { toFun := fun g ↦ Additive.ofMul (MulAction.EllisSemigroup.toEllisSemigroup
        (M := Multiplicative G) (X := Y) (Multiplicative.ofAdd g))
      map_zero' := by
        change Additive.ofMul (MulAction.EllisSemigroup.toEllisSemigroup
          (M := Multiplicative G) (X := Y) 1) = 0
        rw [MulAction.EllisSemigroup.toEllisSemigroup_one]; rfl
      map_add' := fun g₁ g₂ ↦ by
        change Additive.ofMul (MulAction.EllisSemigroup.toEllisSemigroup
          (M := Multiplicative G) (X := Y) (Multiplicative.ofAdd g₁ * Multiplicative.ofAdd g₂)) =
          Additive.ofMul (MulAction.EllisSemigroup.toEllisSemigroup
            (M := Multiplicative G) (X := Y) (Multiplicative.ofAdd g₁)) +
          Additive.ofMul (MulAction.EllisSemigroup.toEllisSemigroup
            (M := Multiplicative G) (X := Y) (Multiplicative.ofAdd g₂))
        rw [MulAction.EllisSemigroup.toEllisSemigroup_mul]; rfl }
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let y₀ : Y := maximalEquicontinuousProj G X x₀
  let e : A ≃ₜ Y := hEqA.trans (MulAction.EllisSemigroup.evalHomeomorph (Multiplicative G) y₀)
  have hα_dense : DenseRange α :=
    MulAction.EllisSemigroup.denseRange_toEllisSemigroup.mono (by
      rintro _ ⟨g, rfl⟩; exact ⟨Multiplicative.toAdd g, rfl⟩)
  refine ⟨A, inferInstance, inferInstance, hAcompact, hAt2, hAtopGrp, α, e, hα_dense, fun g a ↦ ?_⟩
  exact MulAction.EllisSemigroup.evalHomeomorph_toEllisSemigroup_mul y₀
    (Multiplicative.ofAdd g) (Additive.toMul a)

/-- For a minimal pointwise continuous `(Fin k → ℤ)`-action on a compact metric space, two points
have the same projection onto `MaximalEquicontinuousFactor (Fin k → ℤ) X` if and only if they are
$(\top, \top)$-regionally proximal. -/
theorem maximalEquicontinuousProj_eq_iff_regionallyProximal_top_fin_int {k : ℕ} {X : Type*}
    [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X] [AddAction.IsMinimal (Fin k → ℤ) X] {x y : X} :
    maximalEquicontinuousProj (Fin k → ℤ) X x = maximalEquicontinuousProj (Fin k → ℤ) X y ↔
      RegionallyProximal (⊤ : AddSubgroup (Fin k → ℤ)) ⊤ x y :=
  maximalEquicontinuousProj_eq_iff.trans equicStructureRel_iff_regionallyProximal_top_fin_int

end MaximalEquicontinuousFactor

/-! ### Section 4: Invariance Under Proximal and Almost One-to-One Extensions -/

section ProximalExtensionInvariance

section ProximalHomeomorph

variable {G X' X : Type*} [AddGroup G] [UniformSpace X'] [CompactSpace X']
  [SecondCountableTopology X'] [TopologicalSpace X] [T2Space X] [AddAction G X'] [AddAction G X]

/-- **Proximal invariance of the maximal equicontinuous factor**: every proximal $G$-factor map
$\sigma : X' \to X$ from a compact second-countable uniform $G$-space onto a Hausdorff $G$-space
induces a canonical $G$-equivariant homeomorphism between their maximal equicontinuous factors. -/
noncomputable def maximalEquicontinuousFactorHomeomorphOfProximalExtension {σ : X' → X}
    (hσ : IsFactorMap G σ) (hprox : IsProximalExtension G σ) :
    MaximalEquicontinuousFactor G X' ≃ₜ MaximalEquicontinuousFactor G X := by
  have hcomp : ∀ x' : X',
      maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective (σ x')) =
        maximalEquicontinuousProj G X' x' := fun x' ↦
    maximalEquicontinuousProj_eq_iff.mpr
      (hprox (Function.surjInv_eq hσ.surjective (σ x'))).isClassicalRP.equicStructureRel
  have hcont_b : Continuous (fun y : X ↦
      maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective y)) := by
    have hq : IsQuotientMap σ :=
      hσ.continuous.isClosedMap.isQuotientMap hσ.continuous hσ.surjective
    rw [hq.continuous_iff]
    have heq : (fun y : X ↦ maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective y)) ∘ σ =
        maximalEquicontinuousProj G X' := funext hcomp
    rw [heq]
    exact continuous_maximalEquicontinuousProj G X'
  have hvadd_b : ∀ (g : G) (y : X),
      maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective (g +ᵥ y)) =
        g +ᵥ maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective y) := fun g y ↦ by
    obtain ⟨x', rfl⟩ := hσ.surjective y
    rw [← hσ.equivariant g x', hcomp (g +ᵥ x'), hcomp x', maximalEquicontinuousProj_vadd]
  exact
    { toFun := fun q' ↦
        Quotient.lift (fun x' ↦ maximalEquicontinuousProj G X (σ x'))
          (fun _ _ h ↦ maximalEquicontinuousProj_eq_iff.mpr
            (EquicStructureRel.map hσ.continuous hσ.equivariant h))
          q'.toQuotient
      invFun := fun q ↦
        Quotient.lift (fun y ↦ maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective y))
          (fun _ _ h ↦ eq_of_equicStructureRel_of_isUniformEquicontinuous hcont_b hvadd_b h)
          q.toQuotient
      left_inv := fun q' ↦ by
        obtain ⟨x', rfl⟩ := maximalEquicontinuousProj_surjective G X' q'
        exact hcomp x'
      right_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := maximalEquicontinuousProj_surjective G X q
        obtain ⟨x', rfl⟩ := hσ.surjective y
        change Quotient.lift (fun a ↦ maximalEquicontinuousProj G X (σ a)) _
          (maximalEquicontinuousProj G X' (Function.surjInv hσ.surjective (σ x'))).toQuotient =
          maximalEquicontinuousProj G X (σ x')
        rw [hcomp x']; rfl
      continuous_toFun := by
        rw [(isQuotientMap_maximalEquicontinuousProj G X').continuous_iff]
        exact (continuous_maximalEquicontinuousProj G X).comp hσ.continuous
      continuous_invFun := by
        rw [(isQuotientMap_maximalEquicontinuousProj G X).continuous_iff]
        exact hcont_b }

/-- Intertwining of `maximalEquicontinuousFactorHomeomorphOfProximalExtension` with projections. -/
@[simp, grind =]
theorem maximalEquicontinuousFactorHomeomorphOfProximalExtension_proj {σ : X' → X}
    (hσ : IsFactorMap G σ) (hprox : IsProximalExtension G σ) (x' : X') :
    maximalEquicontinuousFactorHomeomorphOfProximalExtension hσ hprox
      (maximalEquicontinuousProj G X' x') = maximalEquicontinuousProj G X (σ x') :=
  rfl

/-- $G$-equivariance of `maximalEquicontinuousFactorHomeomorphOfProximalExtension`. -/
theorem maximalEquicontinuousFactorHomeomorphOfProximalExtension_vadd {σ : X' → X}
    (hσ : IsFactorMap G σ) (hprox : IsProximalExtension G σ) (g : G)
    (q' : MaximalEquicontinuousFactor G X') :
    maximalEquicontinuousFactorHomeomorphOfProximalExtension hσ hprox (g +ᵥ q') =
      g +ᵥ maximalEquicontinuousFactorHomeomorphOfProximalExtension hσ hprox q' := by
  obtain ⟨x', rfl⟩ := maximalEquicontinuousProj_surjective G X' q'
  rw [← maximalEquicontinuousProj_vadd,
    maximalEquicontinuousFactorHomeomorphOfProximalExtension_proj, hσ.equivariant,
    maximalEquicontinuousProj_vadd,
    maximalEquicontinuousFactorHomeomorphOfProximalExtension_proj]

/-- Across a proximal $G$-factor map $\sigma : X' \to X$, two points $x_1, x_2 \in X'$ are
equivalent under `AddAction.EquicStructureRel G` if and only if $\sigma(x_1)$ and $\sigma(x_2)$
project to the same point of `AddAction.MaximalEquicontinuousFactor G X`. -/
theorem equicStructureRel_iff_maximalEquicontinuousProj_eq_of_isProximalExtension {σ : X' → X}
    (hσ : IsFactorMap G σ) (hprox : IsProximalExtension G σ) {x₁ x₂ : X'} :
    EquicStructureRel G x₁ x₂ ↔
      maximalEquicontinuousProj G X (σ x₁) = maximalEquicontinuousProj G X (σ x₂) := by
  let e := maximalEquicontinuousFactorHomeomorphOfProximalExtension hσ hprox
  rw [← maximalEquicontinuousProj_eq_iff, ← e.injective.eq_iff]
  rfl

/-- **Almost one-to-one invariance of the maximal equicontinuous factor**: every almost one-to-one
$G$-factor map $\sigma : X' \to X$ from a nonempty minimal compact Hausdorff second-countable
uniform $G$-space onto a Hausdorff $G$-space induces a $G$-equivariant homeomorphism of maximal
equicontinuous factors. -/
noncomputable def maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne [T2Space X'] [Nonempty X']
    [AddAction.IsMinimal G X'] {σ : X' → X} (hσ : IsFactorMap G σ) (ha : IsAlmostOneToOne σ) :
    MaximalEquicontinuousFactor G X' ≃ₜ MaximalEquicontinuousFactor G X :=
  maximalEquicontinuousFactorHomeomorphOfProximalExtension hσ (ha.isProximalExtension hσ)

/-- Intertwining of `maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne` with projections. -/
@[simp, grind =]
theorem maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne_proj [T2Space X'] [Nonempty X']
    [AddAction.IsMinimal G X'] {σ : X' → X} (hσ : IsFactorMap G σ) (ha : IsAlmostOneToOne σ)
    (x' : X') :
    maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne hσ ha
      (maximalEquicontinuousProj G X' x') = maximalEquicontinuousProj G X (σ x') :=
  rfl

/-- $G$-equivariance of `maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne`. -/
theorem maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne_vadd [T2Space X'] [Nonempty X']
    [AddAction.IsMinimal G X'] {σ : X' → X} (hσ : IsFactorMap G σ) (ha : IsAlmostOneToOne σ)
    (g : G) (q' : MaximalEquicontinuousFactor G X') :
    maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne hσ ha (g +ᵥ q') =
      g +ᵥ maximalEquicontinuousFactorHomeomorphOfAlmostOneToOne hσ ha q' :=
  maximalEquicontinuousFactorHomeomorphOfProximalExtension_vadd hσ (ha.isProximalExtension hσ) g q'

end ProximalHomeomorph

/-- Across a proximal $G$-factor map $\sigma : X' \to X$ from a minimal compact metric $G$-system
admitting a $G$-invariant Borel probability measure (with $G$ countable), if $\sigma(x_1)$ and
$\sigma(x_2)$ have the same image in `MaximalEquicontinuousFactor G X`, then $x_1$ and $x_2$ are
$(\top, \top)$-regionally proximal in $X'$. -/
theorem regionallyProximal_top_of_proximalExtension_and_maximalEquicontinuousProj_eq
    {G X' X : Type*} [AddGroup G] [Countable G] [MetricSpace X'] [CompactSpace X']
    [TopologicalSpace X] [T2Space X] [AddAction G X'] [ContinuousConstVAdd G X']
    [AddAction.IsMinimal G X'] [AddAction G X] [MeasurableSpace X'] [BorelSpace X']
    {μ : Measure X'} [IsProbabilityMeasure μ] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ)
    {σ : X' → X} (hσ : IsFactorMap G σ) (hprox : IsProximalExtension G σ) {x₁ x₂ : X'}
    (hproj : maximalEquicontinuousProj G X (σ x₁) = maximalEquicontinuousProj G X (σ x₂)) :
    RegionallyProximal (⊤ : AddSubgroup G) ⊤ x₁ x₂ :=
  ((equicStructureRel_iff_isClassicalRP_of_invariantMeasure hinv).mp
    ((equicStructureRel_iff_maximalEquicontinuousProj_eq_of_isProximalExtension hσ hprox).mpr
      hproj)).regionallyProximal_of_isMinimal

/-- Across an almost one-to-one `(Fin k → ℤ)`-factor map $\sigma : X' \to X$ from a minimal compact
metric system onto a Hausdorff system, if $\sigma(x_1)$ and $\sigma(x_2)$ have the same image in
`MaximalEquicontinuousFactor (Fin k → ℤ) X`, then $x_1$ and $x_2$ are $(\top, \top)$-regionally
proximal in $X'$. -/
theorem regionallyProximal_top_of_isAlmostOneToOne_proj_eq_fin_int {k : ℕ} {X' X : Type*}
    [MetricSpace X'] [CompactSpace X'] [TopologicalSpace X] [T2Space X]
    [AddAction (Fin k → ℤ) X'] [ContinuousConstVAdd (Fin k → ℤ) X']
    [AddAction.IsMinimal (Fin k → ℤ) X'] [AddAction (Fin k → ℤ) X]
    {σ : X' → X} (hσ : IsFactorMap (Fin k → ℤ) σ) (ha : IsAlmostOneToOne σ) {x₁ x₂ : X'}
    (hproj : maximalEquicontinuousProj (Fin k → ℤ) X (σ x₁) =
      maximalEquicontinuousProj (Fin k → ℤ) X (σ x₂)) :
    RegionallyProximal (⊤ : AddSubgroup (Fin k → ℤ)) ⊤ x₁ x₂ := by
  have : Nonempty X' := ⟨x₁⟩
  exact equicStructureRel_iff_regionallyProximal_top_fin_int.mp <|
    (equicStructureRel_iff_maximalEquicontinuousProj_eq_of_isProximalExtension hσ
      (ha.isProximalExtension hσ)).mpr hproj

end ProximalExtensionInvariance

/-! ### Section 5: Concrete `[Nontrivial]` Separation and Collapsing Witnesses -/

section Witnesses

/-- Under the minimal $\mathbb{Z}$-shift action on discrete $\mathrm{ZMod}\,2$, the equicontinuous
structure relation is equality. -/
theorem equicStructureRel_zmodShift_two_iff (x y : ZMod 2) :
    @AddAction.EquicStructureRel ℤ (ZMod 2) _ (zmodShiftAddAction 2).toVAdd x y ↔ x = y := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  refine ⟨fun hrel ↦ ?_, fun h ↦ h ▸ equicStructureRel_refl x⟩
  let D : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ if a = b then 0 else 1
  have hD : IsInvariantPseudometric ℤ D := by
    refine ⟨continuous_of_discreteTopology, fun a ↦ by simp [D],
      fun a b ↦ by by_cases hab : a = b <;> simp [D, hab, eq_comm], fun a b c ↦ ?_,
      fun g a b ↦ ?_⟩
    · by_cases hab : a = b
      · subst hab; simp [D]
      · simp only [D, hab, ↓reduceIte]; split_ifs <;> norm_num
    · have hinj : (g +ᵥ a = g +ᵥ b) ↔ a = b :=
        ⟨fun h ↦ by simpa only [neg_vadd_vadd] using congrArg ((-g) +ᵥ ·) h, fun h ↦ h ▸ rfl⟩
      simp only [D, hinj]
  have h0 : D x y = 0 := hrel D hD
  by_contra hne
  simp [D, hne] at h0

/-- The maximal equicontinuous factor of the minimal $\mathbb{Z}$-shift on $\mathrm{ZMod}\,2$ is
nontrivial. -/
theorem nontrivial_maximalEquicontinuousFactor_zmodShift_two :
    Nontrivial (@AddAction.MaximalEquicontinuousFactor ℤ (ZMod 2) _
      (zmodShiftAddAction 2).toVAdd) := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  refine ⟨⟨maximalEquicontinuousProj ℤ (ZMod 2) 0, maximalEquicontinuousProj ℤ (ZMod 2) 1,
    fun h ↦ ?_⟩⟩
  have h01 : (0 : ZMod 2) = 1 :=
    (equicStructureRel_zmodShift_two_iff 0 1).mp (maximalEquicontinuousProj_eq_iff.mp h)
  revert h01; decide

/-- Under `Dynamics.sqIccOneIntAddAction` on $[0, 1]$, the distinct points $0$ and $1 / 2$ belong to
`AddAction.EquicStructureRel ℤ`. -/
theorem equicStructureRel_sqIccOne_zero_half :
    @AddAction.EquicStructureRel ℤ (Set.Icc (0 : ℝ) 1) _ Dynamics.sqIccOneIntAddAction.toVAdd
      ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) := Dynamics.sqIccOneIntAddAction
  exact Dynamics.isClassicalRP_int_sqIccOne_zero_half.equicStructureRel

/-- Collapsing witness: under `Dynamics.sqIccOneIntAddAction` on $[0, 1]$, the canonical
projection to `MaximalEquicontinuousFactor` identifies the distinct points $0$ and $1 / 2$. -/
theorem maximalEquicontinuousProj_sqIccOne_zero_eq_half :
    @AddAction.maximalEquicontinuousProj ℤ (Set.Icc (0 : ℝ) 1) _
      Dynamics.sqIccOneIntAddAction.toVAdd ⟨0, by norm_num⟩ =
    @AddAction.maximalEquicontinuousProj ℤ (Set.Icc (0 : ℝ) 1) _
      Dynamics.sqIccOneIntAddAction.toVAdd ⟨1 / 2, by norm_num⟩ := by
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) := Dynamics.sqIccOneIntAddAction
  exact maximalEquicontinuousProj_eq_iff.mpr equicStructureRel_sqIccOne_zero_half

/-- Positive `[Nontrivial]` collapsing witness for `AddAction.EquicStructureRel`: a compact metric
$\mathbb{Z}$-system with two distinct points identified by `EquicStructureRel`. -/
theorem exists_nontrivial_ne_and_equicStructureRel :
    ∃ (G X : Type) (_ : AddCommGroup G) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X) (x y : X),
        x ≠ y ∧ EquicStructureRel G x y := by
  have hcc : @ContinuousConstVAdd ℤ (Set.Icc (0 : ℝ) 1) _ Dynamics.sqIccOneIntAddAction.toVAdd := by
    let _ : VAdd ℤ (Set.Icc (0 : ℝ) 1) := Dynamics.sqIccOneIntAddAction.toVAdd
    exact ⟨fun g ↦ (Dynamics.sqIccOneHomeomorph ^ g).continuous⟩
  exact ⟨ℤ, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    Dynamics.sqIccOneIntAddAction, hcc, ⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
    fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv,
    equicStructureRel_sqIccOne_zero_half⟩

/-- Negative `[Nontrivial]` separation witness for `AddAction.EquicStructureRel`: a minimal compact
metric $\mathbb{Z}$-system with two distinct points separated by `EquicStructureRel`. -/
theorem exists_nontrivial_not_equicStructureRel :
    ∃ (G X : Type) (_ : AddCommGroup G) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X) (_ : AddAction.IsMinimal G X) (x y : X),
        x ≠ y ∧ ¬ EquicStructureRel G x y := by
  let d : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ if a = b then 0 else 1
  let m : MetricSpace (ZMod 2) :=
    MetricSpace.ofDistTopology d (fun a ↦ by simp [d])
      (fun a b ↦ by by_cases hab : a = b <;> simp [d, hab, eq_comm])
      (fun a b c ↦ by
        by_cases hab : a = b
        · subst hab; simp [d]
        · simp only [d, hab, ↓reduceIte]; split_ifs <;> norm_num)
      (fun s ↦ ⟨fun _ a ha ↦ ⟨1, zero_lt_one, fun b hlt ↦ by
          by_cases hab : a = b
          · exact hab ▸ ha
          · simp [d, hab] at hlt⟩, fun _ ↦ isOpen_discrete s⟩)
      (fun a b h0 ↦ by by_contra hne; simp [d, hne] at h0)
  have hcc : @ContinuousConstVAdd ℤ (ZMod 2) _ (zmodShiftAddAction 2).toVAdd :=
    @ContinuousConstVAdd.mk ℤ (ZMod 2) _ (zmodShiftAddAction 2).toVAdd
      fun _ ↦ continuous_of_discreteTopology
  refine ⟨ℤ, ZMod 2, inferInstance, m, inferInstance, inferInstance,
    zmodShiftAddAction 2, hcc, isMinimal_int_zmod 2, (0 : ZMod 2), (1 : ZMod 2),
    by decide, fun h ↦ ?_⟩
  have h01 : (0 : ZMod 2) = 1 := (equicStructureRel_zmodShift_two_iff 0 1).mp h
  revert h01; decide

end Witnesses

end AddAction

end
