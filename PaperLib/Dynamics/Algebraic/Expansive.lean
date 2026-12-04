module

public import PaperLib.Dynamics.Algebraic.Surjunctivity
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Expansive Dynamics, Periodic Points, $\mathbb{Z}^d$ Topological Entropy, and Counterexamples

Uniform and metric expansivity of group actions, $\Gamma$-periodic points, surjunctivity from
expansivity and dense periodic points, Bowen–Dinaburg $\mathbb{Z}^d$ topological entropy
(across all dimensions $d \in \mathbb{N}$), and base-case and hypothesis-sharpness (under standard
Lean axioms)
counterexamples ($d = 0$ periodic density and $S_3^{\mathbb{Z}}$ non-abelian disconnectedness
sharpness for Lam's commutativity theorem).

## Main declarations

- `Dynamics.IsExpansive`, `Dynamics.IsUniformlyExpansive`, `Dynamics.isExpansive_iff_of_compact`,
  `Dynamics.ShiftSpace.isUniformlyExpansive_iff_finite`,
  `Dynamics.ShiftSpace.isExpansive_iff_finite`: metric and uniform expansivity and finiteness
  characterizations for full shifts.
- `Dynamics.IsPeriodicPt`, `Dynamics.periodicPts`, `Dynamics.fixedBySubgroup`,
  `Dynamics.IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts`,
  `Dynamics.ShiftSpace.dense_periodicPts_zd`, `Dynamics.ShiftSpace.isSurjunctive_zd_of_finite`:
  $\Gamma$-periodic points, surjunctivity from expansivity with dense periodic points, and periodic
  density on $\mathbb{Z}^d$-shifts.
- `Dynamics.zdCube`, `Dynamics.zdDynEntourage`, `Dynamics.IsZdDynCoverOf`,
  `Dynamics.zdCoverMincard`, `Dynamics.zdCoverEntropyEntourage`, `Dynamics.zdTopologicalEntropy`,
  `Dynamics.HasFiniteTopologicalEntropy`, `Dynamics.HasFiniteTopologicalEntropy.of_finite`,
  `Dynamics.hasFiniteTopologicalEntropy_zero_iff`,
  `Dynamics.zdTopologicalEntropy_shiftSpace_unitAddCircle`: Bowen–Dinaburg $\mathbb{Z}^d$
  topological entropy, dimension-$0$ finiteness equivalence, and infinite entropy of
  $(\mathbb{T}^{\mathbb{Z}^d}, \mathbb{Z}^d)$.
- `Dynamics.periodicPts_zd_zero_eq_univ`, `Dynamics.dense_periodicPts_zd_zero`,
  `Dynamics.not_mul_comm_shiftSpace_perm_fin3`: standard Lean axioms $d = 0$ periodic-density base
  case and
  disconnectedness sharpness counterexample $S_3^{\mathbb{Z}}$ for Lam's theorem.
-/

@[expose] public section

open Filter Function Set UniformSpace
open scoped ENNReal Topology Uniformity

namespace Dynamics

section Expansivity

variable (Γ X : Type*)

/-- A dynamical system $(X, \Gamma)$ on a pseudo-metric space is *expansive* if some $\delta > 0$
separates every pair of distinct points along the $\Gamma$-action. -/
def IsExpansive [PseudoMetricSpace X] [SMul Γ X] : Prop :=
  ∃ δ > 0, ∀ x y : X, (∀ γ : Γ, dist (γ • x) (γ • y) < δ) → x = y

/-- Definitional unfolding of `Dynamics.IsExpansive`. -/
theorem isExpansive_def [PseudoMetricSpace X] [SMul Γ X] :
    IsExpansive Γ X = ∃ δ > 0, ∀ x y : X, (∀ γ : Γ, dist (γ • x) (γ • y) < δ) → x = y := rfl

/-- A dynamical system $(X, \Gamma)$ on a uniform space is *uniformly expansive* if some entourage
$U \in \mathcal{U}(X)$ separates every pair of distinct points along the $\Gamma$-action. -/
def IsUniformlyExpansive [UniformSpace X] [SMul Γ X] : Prop :=
  ∃ U ∈ 𝓤 X, ∀ x y : X, (∀ γ : Γ, (γ • x, γ • y) ∈ U) → x = y

/-- Definitional unfolding of `Dynamics.IsUniformlyExpansive`. -/
theorem isUniformlyExpansive_def [UniformSpace X] [SMul Γ X] :
    IsUniformlyExpansive Γ X =
      ∃ U ∈ 𝓤 X, ∀ x y : X, (∀ γ : Γ, (γ • x, γ • y) ∈ U) → x = y := rfl

variable {Γ X}

@[simp, grind =] lemma isExpansive_iff [PseudoMetricSpace X] [SMul Γ X] :
    IsExpansive Γ X ↔ ∃ δ > 0, ∀ x y : X, (∀ γ : Γ, dist (γ • x) (γ • y) < δ) → x = y := Iff.rfl

@[simp, grind =] lemma isUniformlyExpansive_iff [UniformSpace X] [SMul Γ X] :
    IsUniformlyExpansive Γ X ↔
      ∃ U ∈ 𝓤 X, ∀ x y : X, (∀ γ : Γ, (γ • x, γ • y) ∈ U) → x = y := Iff.rfl

/-- Contrapositive characterization of expansivity: some $\delta > 0$ satisfies
$\mathrm{dist}(\gamma \cdot x, \gamma \cdot y) \ge \delta$ for some $\gamma$ whenever $x \ne y$. -/
theorem isExpansive_iff_exists_le_dist [PseudoMetricSpace X] [SMul Γ X] :
    IsExpansive Γ X ↔ ∃ δ > 0, ∀ x y : X, x ≠ y → ∃ γ : Γ, δ ≤ dist (γ • x) (γ • y) := by
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  rw [← not_imp_not]; push Not; rfl

/-- On any pseudo-metric space, metric expansivity is equivalent to uniform expansivity. -/
theorem isExpansive_iff_isUniformlyExpansive [PseudoMetricSpace X] [SMul Γ X] :
    IsExpansive Γ X ↔ IsUniformlyExpansive Γ X :=
  ⟨fun ⟨δ, hδ, hexp⟩ ↦ ⟨{p : X × X | dist p.1 p.2 < δ}, Metric.dist_mem_uniformity hδ, hexp⟩,
    fun ⟨U, hU, hexp⟩ ↦ let ⟨δ, hδ, hδU⟩ := (Metric.mem_uniformity_dist (s := U)).mp hU
      ⟨δ, hδ, fun x y hxy ↦ hexp x y fun γ ↦ hδU (hxy γ)⟩⟩

/-- On a compact space, uniform expansivity is independent of the compatible uniformity. -/
theorem isUniformlyExpansive_iff_of_compact [t : TopologicalSpace X] [CompactSpace X] [SMul Γ X]
    (u₁ u₂ : UniformSpace X) (h₁ : u₁.toTopologicalSpace = t) (h₂ : u₂.toTopologicalSpace = t) :
    @IsUniformlyExpansive Γ X u₁ _ ↔ @IsUniformlyExpansive Γ X u₂ _ := by
  have hu : u₁ = u₂ := unique_uniformity_of_compact h₁ h₂; subst hu; rfl

/-- On a compact space, metric expansivity is independent of the compatible pseudo-metric. -/
theorem isExpansive_iff_of_compact [t : TopologicalSpace X] [CompactSpace X] [SMul Γ X]
    (m₁ m₂ : PseudoMetricSpace X) (h₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (h₂ : m₂.toUniformSpace.toTopologicalSpace = t) :
    @IsExpansive Γ X m₁ _ ↔ @IsExpansive Γ X m₂ _ := by
  rw [@isExpansive_iff_isUniformlyExpansive Γ X m₁ _,
    @isExpansive_iff_isUniformlyExpansive Γ X m₂ _]
  exact isUniformlyExpansive_iff_of_compact m₁.toUniformSpace m₂.toUniformSpace h₁ h₂

/-- Uniform expansivity is hereditary to subsystems. -/
theorem IsUniformlyExpansive.subtype [UniformSpace X] [SMul Γ X] {s : Set X} [SMul Γ s]
    (hequiv : IsEquivariant Γ (Subtype.val : s → X)) (h : IsUniformlyExpansive Γ X) :
    IsUniformlyExpansive Γ s := by
  rcases h with ⟨U, hU, hexp⟩
  exact ⟨(fun p : s × s ↦ (p.1.1, p.2.1)) ⁻¹' U, uniformContinuous_subtype_val hU,
    fun x y hxy ↦ Subtype.ext (hexp x.1 y.1 fun γ ↦ by
      rw [← hequiv γ x, ← hequiv γ y]; exact hxy γ)⟩

/-- Metric expansivity is hereditary to subsystems. -/
theorem IsExpansive.subtype [PseudoMetricSpace X] [SMul Γ X] {s : Set X} [SMul Γ s]
    (hequiv : IsEquivariant Γ (Subtype.val : s → X)) (h : IsExpansive Γ X) : IsExpansive Γ s := by
  rcases h with ⟨δ, hδ, hexp⟩
  exact ⟨δ, hδ, fun x y hxy ↦ Subtype.ext (hexp x.1 y.1 fun γ ↦ by
    have hγ := hxy γ; rw [Subtype.dist_eq, hequiv γ x, hequiv γ y] at hγ; exact hγ)⟩

namespace ShiftSpace

variable {S : Type*}

/-- If $S$ is a finite Hausdorff uniform space, then $(S^\Gamma, \Gamma)$ is uniformly expansive. -/
theorem isUniformlyExpansive_of_finite [Group Γ] [UniformSpace S] [T2Space S] [Finite S] :
    IsUniformlyExpansive Γ (ShiftSpace Γ S) := by
  have : DiscreteTopology S := Finite.instDiscreteTopology
  have : CompactSpace S := Finite.compactSpace
  have hdiag : diagonal S ∈ 𝓤 S := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact (isOpen_discrete (diagonal S)).mem_nhdsSet.mpr Subset.rfl
  refine ⟨(fun p : ShiftSpace Γ S × ShiftSpace Γ S ↦ (p.1 1, p.2 1)) ⁻¹' diagonal S,
    uniformContinuous_eval 1 hdiag, fun x y hxy ↦ ext fun γ ↦ ?_⟩
  simpa only [mem_preimage, mem_diagonal_iff, smul_apply, inv_inv, mul_one] using hxy γ⁻¹

/-- For a compact Hausdorff uniform alphabet $S$, $(S^\Gamma, \Gamma)$ is uniformly expansive iff
$S$ is finite. -/
theorem isUniformlyExpansive_iff_finite [Group Γ] [UniformSpace S] [CompactSpace S] [T2Space S] :
    IsUniformlyExpansive Γ (ShiftSpace Γ S) ↔ Finite S := by
  refine ⟨fun ⟨U, hU, hexp⟩ ↦ ?_, fun _ ↦ isUniformlyExpansive_of_finite⟩
  have hsub : (fun p : S × S ↦ (const (Γ := Γ) p.1, const (Γ := Γ) p.2)) ⁻¹' U ⊆ diagonal S :=
    fun ⟨a, b⟩ hab ↦ const_injective (Γ := Γ) (hexp (const a) (const b) fun _ ↦ hab)
  have hdiag : diagonal S ∈ 𝓤 S := Filter.mem_of_superset (uniformContinuous_const hU) hsub
  have : DiscreteTopology S := discreteTopology_iff_singleton_mem_nhds.mpr fun s ↦ by
    rw [← show SetRel.ball (diagonal S) s = {s} by ext t; simp [SetRel.mem_ball]]
    exact SetRel.ball_mem_nhds s hdiag
  exact finite_of_compact_of_discrete

/-- For a countable group $\Gamma$ and a compact metrizable alphabet $S$, $(S^\Gamma, \Gamma)$
equipped with a compatible metric is expansive iff $S$ is finite. -/
theorem isExpansive_iff_finite [Group Γ] [Countable Γ] [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace.MetrizableSpace S] :
    @IsExpansive Γ (ShiftSpace Γ S)
      (TopologicalSpace.metrizableSpaceMetric (ShiftSpace Γ S)).toPseudoMetricSpace _ ↔
      Finite S := by
  let _ : UniformSpace S := TopologicalSpace.pseudoMetrizableSpaceUniformity S
  rw [@isExpansive_iff_isUniformlyExpansive Γ (ShiftSpace Γ S)
      (TopologicalSpace.metrizableSpaceMetric (ShiftSpace Γ S)).toPseudoMetricSpace _,
    isUniformlyExpansive_iff_of_compact
      (TopologicalSpace.metrizableSpaceMetric (ShiftSpace Γ S)).toUniformSpace
      ShiftSpace.instUniformSpace rfl rfl,
    isUniformlyExpansive_iff_finite]

end ShiftSpace

end Expansivity

section PeriodicPoints

variable (Γ : Type*) {X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

/-- A point $x \in X$ is *$\Gamma$-periodic* if its orbit $\Gamma x$ is finite. -/
def IsPeriodicPt (x : X) : Prop := (MulAction.orbit Γ x).Finite

/-- Definitional unfolding of `Dynamics.IsPeriodicPt`. -/
theorem isPeriodicPt_def (x : X) : IsPeriodicPt Γ x = (MulAction.orbit Γ x).Finite := rfl

variable (X) in
/-- The set of all $\Gamma$-periodic points of $(X, \Gamma)$. -/
def periodicPts : Set X := {x : X | IsPeriodicPt Γ x}

variable {Γ}

@[simp, grind =] lemma isPeriodicPt_iff {x : X} :
    IsPeriodicPt Γ x ↔ (MulAction.orbit Γ x).Finite := Iff.rfl

@[simp, grind =] lemma mem_periodicPts {x : X} : x ∈ periodicPts Γ X ↔ IsPeriodicPt Γ x := Iff.rfl

lemma IsPeriodicPt.of_finite [Finite X] (x : X) : IsPeriodicPt Γ x :=
  (MulAction.orbit Γ x).toFinite

lemma IsPeriodicPt.of_finite_group [Finite Γ] (x : X) : IsPeriodicPt Γ x :=
  (Set.finite_range fun γ : Γ ↦ γ • x).subset fun _ ⟨γ, hγ⟩ ↦ ⟨γ, hγ⟩

lemma IsPeriodicPt.map {τ : X → Y} (hequiv : IsEquivariant Γ τ) {x : X}
    (hx : IsPeriodicPt Γ x) : IsPeriodicPt Γ (τ x) :=
  (hx.image τ).subset fun _ ⟨γ, hγ⟩ ↦ ⟨γ • x, ⟨γ, rfl⟩, hγ ▸ hequiv γ x⟩

lemma isPeriodicPt_iff_finite_quotient_stabilizer {x : X} :
    IsPeriodicPt Γ x ↔ Finite (Γ ⧸ MulAction.stabilizer Γ x) :=
  Set.finite_coe_iff.symm.trans (Equiv.finite_iff (MulAction.orbitEquivQuotientStabilizer Γ x))

/-- A point $x \in X$ is $\Gamma$-periodic iff it is fixed by a finite-index subgroup of
$\Gamma$. -/
theorem isPeriodicPt_iff_exists_finiteIndex_subgroup {x : X} :
    IsPeriodicPt Γ x ↔ ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ h ∈ H, h • x = x := by
  refine ⟨fun hx ↦ ⟨MulAction.stabilizer Γ x, Subgroup.finiteIndex_iff_finite_quotient.mpr
      (isPeriodicPt_iff_finite_quotient_stabilizer.mp hx), fun _ hh ↦ hh⟩, ?_⟩
  rintro ⟨H, hH, hfix⟩
  have : Finite (Γ ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp hH
  let f : Γ ⧸ H → X := Quotient.lift (fun g : Γ ↦ g • x) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    calc g₁ • x = g₁ • ((g₁⁻¹ * g₂) • x) := by rw [hfix _ hmem]
      _ = g₂ • x := by rw [← mul_smul, mul_inv_cancel_left]
  exact (Set.finite_range f).subset fun _ ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩

/-- The set of points in $X$ fixed by every element of a subgroup $H \le \Gamma$. -/
def fixedBySubgroup (H : Subgroup Γ) (α : Type*) [SMul Γ α] : Set α :=
  {y : α | ∀ h ∈ H, h • y = y}

@[simp, grind =] lemma mem_fixedBySubgroup {H : Subgroup Γ} {α : Type*} [SMul Γ α] {y : α} :
    y ∈ fixedBySubgroup H α ↔ ∀ h ∈ H, h • y = y := Iff.rfl

lemma isClosed_fixedBySubgroup [TopologicalSpace X] [T2Space X] [ContinuousConstSMul Γ X]
    (H : Subgroup Γ) : IsClosed (fixedBySubgroup H X) := by
  rw [show fixedBySubgroup H X = ⋂ h : H, {y : X | (h : Γ) • y = y} by
    ext y; simp only [mem_fixedBySubgroup, mem_iInter, Subtype.forall, mem_ofPred_eq]]
  exact isClosed_iInter fun h ↦ isClosed_eq (continuous_const_smul (h : Γ)) continuous_id

/-- In a compact Hausdorff uniformly expansive dynamical system $(X, \Gamma)$, the fixed-point set
`fixedBySubgroup H X` of any finite-index subgroup $H \le \Gamma$ is finite. -/
theorem finite_fixedBySubgroup_of_isUniformlyExpansive [UniformSpace X] [CompactSpace X] [T2Space X]
    [ContinuousConstSMul Γ X] (H : Subgroup Γ) [H.FiniteIndex] (hexp : IsUniformlyExpansive Γ X) :
    (fixedBySubgroup H X).Finite := by
  rcases hexp with ⟨U, hU, hU_exp⟩
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let rep : Γ ⧸ H → Γ := Function.surjInv QuotientGroup.mk_surjective
  have hrep : ∀ {y : X}, y ∈ fixedBySubgroup H X → ∀ γ : Γ,
      γ • y = rep (QuotientGroup.mk (s := H) γ) • y := fun {y} hy γ ↦ by
    have hmem : (rep (QuotientGroup.mk (s := H) γ))⁻¹ * γ ∈ H :=
      QuotientGroup.eq.mp (Function.surjInv_eq QuotientGroup.mk_surjective _)
    calc γ • y = (rep _ * ((rep _)⁻¹ * γ)) • y := by rw [mul_inv_cancel_left]
      _ = rep _ • y := by rw [mul_smul, hy _ hmem]
  have hV : (⋂ c : Γ ⧸ H, (fun p : X × X ↦ (rep c • p.1, rep c • p.2)) ⁻¹' U) ∈ 𝓤 X :=
    Filter.iInter_mem.mpr fun c ↦
      (CompactSpace.uniformContinuous_of_continuous (continuous_const_smul (rep c))) hU
  have : DiscreteTopology (fixedBySubgroup H X) :=
    discreteTopology_iff_singleton_mem_nhds.mpr fun ⟨y, hy⟩ ↦
      Filter.mem_of_superset (SetRel.ball_mem_nhds _ (uniformContinuous_subtype_val hV))
        fun ⟨z, hz⟩ hyz ↦ Subtype.ext (hU_exp z y fun γ ↦ by
          rw [hrep hz γ, hrep hy γ]; exact mem_iInter.mp hyz (QuotientGroup.mk (s := H) γ))
  exact (isClosed_fixedBySubgroup H).isCompact.finite DiscreteTopology.isDiscrete

/-- In a compact Hausdorff uniformly expansive dynamical system $(X, \Gamma)$, every
$\Gamma$-periodic point lies in the range of every injective $\Gamma$-equivariant self-map. -/
theorem periodicPts_subset_range_of_isUniformlyExpansive [UniformSpace X] [CompactSpace X]
    [T2Space X] [ContinuousConstSMul Γ X] {τ : X → X} (hequiv : IsEquivariant Γ τ)
    (hinj : Function.Injective τ) (hexp : IsUniformlyExpansive Γ X) :
    periodicPts Γ X ⊆ Set.range τ := by
  intro x hx
  let H := MulAction.stabilizer Γ x
  have : H.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (isPeriodicPt_iff_finite_quotient_stabilizer.mp hx)
  have : Finite (fixedBySubgroup H X) :=
    (finite_fixedBySubgroup_of_isUniformlyExpansive H hexp).to_subtype
  have hmaps : Set.MapsTo τ (fixedBySubgroup H X) (fixedBySubgroup H X) :=
    fun y hy h hh ↦ by rw [← hequiv h y, hy h hh]
  obtain ⟨⟨y, _⟩, hy⟩ := Finite.surjective_of_injective (f := hmaps.restrict τ _ _)
    (fun _ _ hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))) ⟨x, fun _ hh ↦ hh⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Every compact Hausdorff uniformly expansive dynamical system $(X, \Gamma)$ with dense
$\Gamma$-periodic points is surjunctive. -/
theorem IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts [UniformSpace X] [CompactSpace X]
    [T2Space X] [ContinuousConstSMul Γ X] (hexp : IsUniformlyExpansive Γ X)
    (hdense : Dense (periodicPts Γ X)) : IsSurjunctive Γ X := fun _ hcont hequiv hinj ↦ by
  rw [← range_eq_univ, ← (isCompact_range hcont).isClosed.closure_eq, ← univ_subset_iff,
    ← hdense.closure_eq]
  exact closure_mono (periodicPts_subset_range_of_isUniformlyExpansive hequiv hinj hexp)

/-- Every compact metric expansive dynamical system $(X, \Gamma)$ with dense $\Gamma$-periodic
points is surjunctive. -/
theorem IsSurjunctive.of_isExpansive_of_dense_periodicPts [MetricSpace X] [CompactSpace X]
    [ContinuousConstSMul Γ X] (hexp : IsExpansive Γ X) (hdense : Dense (periodicPts Γ X)) :
    IsSurjunctive Γ X :=
  IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts
    (isExpansive_iff_isUniformlyExpansive.mp hexp) hdense

/-- **Dimension $d = 0$ periodic-point base case**: for any action of $\mathbb{Z}^0$ on a space $X$,
every point is $\mathbb{Z}^0$-periodic ($\mathrm{Per}_{\mathbb{Z}^0}(X) = X$). -/
theorem periodicPts_zd_zero_eq_univ (X : Type*) [MulAction (Multiplicative (Fin 0 → ℤ)) X] :
    periodicPts (Multiplicative (Fin 0 → ℤ)) X = Set.univ := by
  have : Subsingleton (Multiplicative (Fin 0 → ℤ)) :=
    ⟨fun a b ↦ Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
  have : Finite (Multiplicative (Fin 0 → ℤ)) := Finite.of_subsingleton
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ IsPeriodicPt.of_finite_group x⟩

/-- **Dimension $d = 0$ periodic-point density**: on any topological space $X$ carrying an action of
$\mathbb{Z}^0$, the set of $\mathbb{Z}^0$-periodic points is dense in $X$. -/
theorem dense_periodicPts_zd_zero (X : Type*) [TopologicalSpace X]
    [MulAction (Multiplicative (Fin 0 → ℤ)) X] :
    Dense (periodicPts (Multiplicative (Fin 0 → ℤ)) X) := by
  rw [periodicPts_zd_zero_eq_univ]
  exact dense_univ

namespace ShiftSpace

variable {S : Type*}

private def periodicApproxZd {d : ℕ} (x : ShiftSpace (Multiplicative (Fin d → ℤ)) S) (N : ℕ) :
    ShiftSpace (Multiplicative (Fin d → ℤ)) S :=
  ofFun fun g ↦ x (Multiplicative.ofAdd fun i ↦
    (Multiplicative.toAdd g i + (N : ℤ)) % (2 * (N : ℤ) + 1) - (N : ℤ))

private lemma isPeriodicPt_periodicApproxZd {d : ℕ}
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) S) (N : ℕ) :
    IsPeriodicPt (Multiplicative (Fin d → ℤ)) (periodicApproxZd x N) := by
  let P : ℤ := 2 * (N : ℤ) + 1; have hP : 0 < P := by omega
  have hbox : (Multiplicative.ofAdd '' (Set.univ.pi fun _ : Fin d ↦ Set.Ico 0 P)).Finite :=
    (Set.Finite.pi fun _ ↦ Set.finite_Ico 0 P).image Multiplicative.ofAdd
  refine (hbox.image (fun r ↦ r • periodicApproxZd x N)).subset ?_
  rintro _ ⟨g, rfl⟩
  let r : Fin d → ℤ := fun i ↦ Multiplicative.toAdd g i % P
  refine ⟨Multiplicative.ofAdd r,
    ⟨r, fun i _ ↦ ⟨Int.emod_nonneg _ (ne_of_gt hP), Int.emod_lt_of_pos _ hP⟩, rfl⟩, ext fun g' ↦ ?_⟩
  change x (Multiplicative.ofAdd _) = x (Multiplicative.ofAdd _)
  congr 1; apply congrArg Multiplicative.ofAdd; funext i
  have hsub : ∀ a : Multiplicative (Fin d → ℤ), Multiplicative.toAdd (a⁻¹ * g') i + (N : ℤ) =
      (Multiplicative.toAdd g' i + (N : ℤ)) - Multiplicative.toAdd a i := fun a ↦ by
    simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]; omega
  rw [hsub g, hsub (Multiplicative.ofAdd r), toAdd_ofAdd, Int.sub_emod]
  dsimp only [r]; rw [Int.emod_emod, ← Int.sub_emod]

/-- For any topological alphabet $S$ and $d \in \mathbb{N}$, $\mathbb{Z}^d$-periodic configurations
are dense in `ShiftSpace (Multiplicative (Fin d → ℤ)) S`. -/
theorem dense_periodicPts_zd {d : ℕ} [TopologicalSpace S] :
    Dense (periodicPts (Multiplicative (Fin d → ℤ))
      (ShiftSpace (Multiplicative (Fin d → ℤ)) S)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨x, hxU⟩
  have hnhds : (ofFun ⁻¹' U : Set (Multiplicative (Fin d → ℤ) → S)) ∈ 𝓝 (toFun x) := hU.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi] at hnhds; rcases hnhds with ⟨I, hI_fin, V, hV_nhds, hIV_sub⟩
  lift I to Finset (Multiplicative (Fin d → ℤ)) using hI_fin
  let N : ℕ := I.sup fun g ↦ Finset.univ.sup fun i : Fin d ↦ (Multiplicative.toAdd g i).natAbs
  refine ⟨periodicApproxZd x N, hIV_sub fun g hgI ↦ ?_,
    mem_periodicPts.mpr (isPeriodicPt_periodicApproxZd x N)⟩
  have hfun : (fun i : Fin d ↦ (Multiplicative.toAdd g i + (N : ℤ)) % (2 * (N : ℤ) + 1) - (N : ℤ)) =
      Multiplicative.toAdd g := funext fun i ↦ by
    have hle : (Multiplicative.toAdd g i).natAbs ≤ N :=
      (Finset.le_sup (f := fun j : Fin d ↦ (Multiplicative.toAdd g j).natAbs) (Finset.mem_univ i))
        |>.trans (Finset.le_sup
          (f := fun h ↦ Finset.univ.sup fun j : Fin d ↦ (Multiplicative.toAdd h j).natAbs) hgI)
    have := abs_le.mp (show |Multiplicative.toAdd g i| ≤ (N : ℤ) by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle)
    have := Int.emod_eq_of_lt (a := Multiplicative.toAdd g i + (N : ℤ))
      (b := 2 * (N : ℤ) + 1) (by omega) (by omega)
    omega
  rw [show periodicApproxZd x N g = x g by
    change x (Multiplicative.ofAdd _) = x g; rw [hfun, ofAdd_toAdd]]
  exact mem_of_mem_nhds (hV_nhds g)

/-- For every $d \in \mathbb{N}$ and finite discrete alphabet $S$, the $\mathbb{Z}^d$-shift
$(S^{\mathbb{Z}^d}, \mathbb{Z}^d)$ is surjunctive. -/
theorem isSurjunctive_zd_of_finite {d : ℕ} [Finite S] [t : TopologicalSpace S]
    [DiscreteTopology S] :
    IsSurjunctive (Multiplicative (Fin d → ℤ)) (ShiftSpace (Multiplicative (Fin d → ℤ)) S) := by
  have ht : t = ⊥ := DiscreteTopology.eq_bot; subst ht; let _ : UniformSpace S := ⊥
  exact IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts
    (isUniformlyExpansive_of_finite (S := S)) dense_periodicPts_zd

/-- For any topological alphabet $S$, $\mathbb{Z}$-periodic configurations are dense in
`ShiftSpace (Multiplicative ℤ) S`. -/
theorem dense_periodicPts_int [TopologicalSpace S] :
    Dense (periodicPts (Multiplicative ℤ) (ShiftSpace (Multiplicative ℤ) S)) := by
  let e : Multiplicative ℤ ≃* Multiplicative (Fin 1 → ℤ) :=
    { toFun := fun g ↦ Multiplicative.ofAdd fun _ ↦ Multiplicative.toAdd g
      invFun := fun g ↦ Multiplicative.ofAdd (Multiplicative.toAdd g 0)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ Multiplicative.toAdd.injective (funext fun i ↦ by
        rw [Fin.eq_zero i]; simp)
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (funext fun _ ↦ by simp) }
  let φ : ShiftSpace (Multiplicative (Fin 1 → ℤ)) S → ShiftSpace (Multiplicative ℤ) S :=
    fun x ↦ ofFun fun g ↦ x (e g)
  rw [dense_iff_inter_open]; intro U hU ⟨y, hyU⟩
  have hpre : φ (ofFun fun g ↦ y (e.symm g)) = y := ext fun g ↦ by simp [φ]
  obtain ⟨z, hzU, hzper⟩ := dense_iff_inter_open.mp (dense_periodicPts_zd (d := 1) (S := S))
    (φ ⁻¹' U) (hU.preimage (continuous_pi fun g ↦ continuous_eval (e g)))
    ⟨ofFun fun g ↦ y (e.symm g), by simpa [hpre] using hyU⟩
  exact ⟨φ z, hzU, (hzper.image φ).subset fun _ ⟨γ, hγ⟩ ↦ ⟨e γ • z, ⟨e γ, rfl⟩,
    hγ ▸ ext fun g ↦ by change z ((e γ)⁻¹ * e g) = z (e (γ⁻¹ * g)); rw [map_mul, map_inv]⟩⟩

/-- The full $\mathbb{Z}$-shift $(\{0, 1\}^{\mathbb{Z}}, \mathbb{Z})$ is surjunctive. -/
theorem isSurjunctive_int_bool :
    IsSurjunctive (Multiplicative ℤ) (ShiftSpace (Multiplicative ℤ) Bool) :=
  IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts
    isUniformlyExpansive_of_finite dense_periodicPts_int

end ShiftSpace

end PeriodicPoints

section TopologicalEntropy

private lemma natCast_nonneg_ereal (k : ℕ) : (0 : EReal) ≤ (k : EReal) := by
  rw [← EReal.coe_natCast]; exact EReal.coe_nonneg.mpr (Nat.cast_nonneg k)

/-- The $d$-dimensional discrete box $[0, n)^d \subset \mathbb{Z}^d$. -/
def zdCube (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) n

@[simp] lemma mem_zdCube {d n : ℕ} {g : Fin d → ℤ} :
    g ∈ zdCube d n ↔ ∀ i : Fin d, 0 ≤ g i ∧ g i < n := by simp [zdCube]

@[simp] lemma card_zdCube (d n : ℕ) : (zdCube d n).card = n ^ d := by
  simp [zdCube, Fintype.card_piFinset]

lemma zdCube_mono {d m n : ℕ} (h : m ≤ n) : zdCube d m ⊆ zdCube d n := fun _ hg ↦
  mem_zdCube.mpr fun i ↦
    ⟨(mem_zdCube.mp hg i).1, lt_of_lt_of_le (mem_zdCube.mp hg i).2 (Int.ofNat_le.mpr h)⟩

section EntropyDefs
variable {d : ℕ} {X : Type*} [SMul (Multiplicative (Fin d → ℤ)) X]

variable (d) in
/-- The $(U, n)$-Bowen dynamical entourage on a $\mathbb{Z}^d$-system. -/
def zdDynEntourage (U : Set (X × X)) (n : ℕ) : Set (X × X) :=
  {p : X × X | ∀ g ∈ zdCube d n,
    (Multiplicative.ofAdd g • p.1, Multiplicative.ofAdd g • p.2) ∈ U}

@[simp] lemma mem_zdDynEntourage {U : Set (X × X)} {n : ℕ} {p : X × X} :
    p ∈ zdDynEntourage d U n ↔
      ∀ g ∈ zdCube d n, (Multiplicative.ofAdd g • p.1, Multiplicative.ofAdd g • p.2) ∈ U := Iff.rfl

lemma zdDynEntourage_mono {U V : Set (X × X)} (hUV : U ⊆ V) (n : ℕ) :
    zdDynEntourage d U n ⊆ zdDynEntourage d V n := fun _ hp g hg ↦ hUV (hp g hg)

variable (d) in
/-- A finite set $F \subseteq X$ is a *$(U, n)$-dynamical cover* of $s \subseteq X$. -/
def IsZdDynCoverOf (U : Set (X × X)) (n : ℕ) (s : Set X) (F : Finset X) : Prop :=
  ∀ x ∈ s, ∃ y ∈ F, (x, y) ∈ zdDynEntourage d U n

@[simp] lemma isZdDynCoverOf_iff {U : Set (X × X)} {n : ℕ} {s : Set X} {F : Finset X} :
    IsZdDynCoverOf d U n s F ↔ ∀ x ∈ s, ∃ y ∈ F, (x, y) ∈ zdDynEntourage d U n := Iff.rfl

lemma IsZdDynCoverOf.mono {U V : Set (X × X)} (hUV : U ⊆ V) {n : ℕ} {s : Set X} {F : Finset X}
    (hF : IsZdDynCoverOf d U n s F) : IsZdDynCoverOf d V n s F :=
  fun x hx ↦ let ⟨y, hyF, hxy⟩ := hF x hx; ⟨y, hyF, zdDynEntourage_mono hUV n hxy⟩

variable (d X) in
/-- The minimum cardinality (in $\mathbb{N}_\infty$) of a finite $(U, n)$-dynamical cover of $X$. -/
noncomputable def zdCoverMincard (U : Set (X × X)) (n : ℕ) : ℕ∞ :=
  ⨅ (F : Finset X) (_ : IsZdDynCoverOf d U n Set.univ F), (F.card : ℕ∞)

lemma zdCoverMincard_le {U : Set (X × X)} {n : ℕ} {F : Finset X}
    (hF : IsZdDynCoverOf d U n Set.univ F) : zdCoverMincard d X U n ≤ F.card := iInf₂_le F hF

lemma le_zdCoverMincard {U : Set (X × X)} {n : ℕ} {c : ℕ∞}
    (h : ∀ F : Finset X, IsZdDynCoverOf d U n Set.univ F → c ≤ F.card) :
    c ≤ zdCoverMincard d X U n := le_iInf₂ h

lemma zdCoverMincard_antitone_entourage {U V : Set (X × X)} (hUV : U ⊆ V) (n : ℕ) :
    zdCoverMincard d X V n ≤ zdCoverMincard d X U n :=
  le_iInf₂ fun F hF ↦ iInf₂_le F (hF.mono hUV)

variable (d X) in
/-- The Bowen–Dinaburg covering entropy of $(X, \mathbb{Z}^d)$ at entourage $U$. -/
noncomputable def zdCoverEntropyEntourage (U : Set (X × X)) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦ (ENNReal.log (zdCoverMincard d X U n) : EReal) / ((n ^ d : ℕ) : EReal))
    Filter.atTop

lemma zdCoverEntropyEntourage_antitone {U V : Set (X × X)} (hUV : U ⊆ V) :
    zdCoverEntropyEntourage d X V ≤ zdCoverEntropyEntourage d X U :=
  Filter.limsup_le_limsup
    (Eventually.of_forall fun n ↦ EReal.div_le_div_right_of_nonneg (natCast_nonneg_ereal _)
      (ENNReal.log_le_log (ENat.toENNReal_le.mpr (zdCoverMincard_antitone_entourage hUV n))))
    (by isBoundedDefault) (by isBoundedDefault)
end EntropyDefs

/-- The $\mathbb{Z}^d$ Bowen–Dinaburg topological entropy $\sup_{U \in \mathcal{U}(X)} h(X, U)$. -/
noncomputable def zdTopologicalEntropy (d : ℕ) (X : Type*) [UniformSpace X]
    [SMul (Multiplicative (Fin d → ℤ)) X] : EReal :=
  ⨆ U ∈ 𝓤 X, zdCoverEntropyEntourage d X U

/-- A uniform $\mathbb{Z}^d$-dynamical system has *finite topological entropy* if its
$\mathbb{Z}^d$ Bowen–Dinaburg topological entropy is strictly less than $\top$. -/
def HasFiniteTopologicalEntropy (d : ℕ) (X : Type*) [UniformSpace X]
    [SMul (Multiplicative (Fin d → ℤ)) X] : Prop :=
  zdTopologicalEntropy d X < ⊤

/-- Definitional unfolding of `Dynamics.HasFiniteTopologicalEntropy`. -/
theorem hasFiniteTopologicalEntropy_def (d : ℕ) (X : Type*) [UniformSpace X]
    [SMul (Multiplicative (Fin d → ℤ)) X] :
    HasFiniteTopologicalEntropy d X = (zdTopologicalEntropy d X < ⊤) := rfl

@[simp, grind =] lemma hasFiniteTopologicalEntropy_iff {d : ℕ} {X : Type*} [UniformSpace X]
    [SMul (Multiplicative (Fin d → ℤ)) X] :
    HasFiniteTopologicalEntropy d X ↔ zdTopologicalEntropy d X < ⊤ := Iff.rfl

/-- Every $\mathbb{Z}^d$-dynamical system ($d \ge 1$) on a finite uniform space has topological
entropy at most $0$. -/
theorem zdTopologicalEntropy_le_zero_of_finite {d : ℕ} (hd : 1 ≤ d) (X : Type*) [UniformSpace X]
    [SMul (Multiplicative (Fin d → ℤ)) X] [Finite X] : zdTopologicalEntropy d X ≤ 0 := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  refine iSup₂_le fun U hU ↦ ?_
  have hcov : ∀ n : ℕ, zdCoverMincard d X U n ≤ (Fintype.card X : ℕ∞) := fun n ↦ by
    simpa only [Finset.card_univ] using zdCoverMincard_le (F := Finset.univ)
      fun x _ ↦ ⟨x, Finset.mem_univ x, fun _ _ ↦ refl_mem_uniformity hU⟩
  have hle_pos : ∀ ε : ℝ, 0 < ε → zdCoverEntropyEntourage d X U ≤ (ε : EReal) := fun ε hε ↦ by
    let C : ℝ := Real.log ((Fintype.card X + 1 : ℕ) : ℝ)
    have hC0 : 0 ≤ C := Real.log_nonneg (by norm_cast; omega)
    refine Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.eventually_atTop.mpr ⟨max 1 (Nat.ceil (C / ε)), fun n hn ↦ ?_⟩)
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnd_ge : (n : ℝ) ≤ (n ^ d : ℕ) := by exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) n
    have hlog_le : ENNReal.log (zdCoverMincard d X U n) ≤ (C : EReal) :=
      (ENNReal.log_le_log (show (zdCoverMincard d X U n : ℝ≥0∞) ≤ ((Fintype.card X + 1 : ℕ) : ℝ≥0∞)
        from (ENat.toENNReal_le.mpr (hcov n)).trans (by norm_cast; omega))).trans_eq <| by
          rw [ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
            ENNReal.toReal_natCast]
    have hdiv : ENNReal.log (zdCoverMincard d X U n) / ((n ^ d : ℕ) : EReal) ≤
        ((C / (n ^ d : ℕ) : ℝ) : EReal) := by
      rw [EReal.coe_div, EReal.coe_natCast]
      exact EReal.div_le_div_right_of_nonneg (natCast_nonneg_ereal _) hlog_le
    refine hdiv.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hC_le : C ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp
      ((Nat.le_ceil (C / ε)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)))
    exact (div_le_div_of_nonneg_left hC0 (by positivity : (0 : ℝ) < n) hnd_ge).trans
      ((div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith))
  cases h : zdCoverEntropyEntourage d X U with
  | bot => exact bot_le
  | top => exact absurd (h ▸ hle_pos 1 one_pos) (not_le_of_gt (EReal.coe_lt_top 1))
  | coe r =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; by_contra hr; push Not at hr
    have hhalf := hle_pos (r / 2) (by linarith); rw [h, EReal.coe_le_coe_iff] at hhalf; linarith

/-- Every $\mathbb{Z}^d$-dynamical system on a finite uniform space has finite topological entropy
for every $d \in \mathbb{N}$ (including $d = 0$). -/
theorem HasFiniteTopologicalEntropy.of_finite (d : ℕ) (X : Type*) [UniformSpace X]
    [SMul (Multiplicative (Fin d → ℤ)) X] [Finite X] : HasFiniteTopologicalEntropy d X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · classical
    have _ : Fintype X := Fintype.ofFinite X
    let C : ℝ := Real.log ((Fintype.card X + 1 : ℕ) : ℝ)
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top C)
    refine iSup₂_le fun U hU ↦ Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ ?_)
    have hcov : zdCoverMincard 0 X U n ≤ (Fintype.card X : ℕ∞) := by
      simpa only [Finset.card_univ] using zdCoverMincard_le (F := Finset.univ)
        fun x _ ↦ ⟨x, Finset.mem_univ x, fun _ _ ↦ refl_mem_uniformity hU⟩
    have hlog_le : ENNReal.log (zdCoverMincard 0 X U n) ≤ (C : EReal) :=
      (ENNReal.log_le_log (show (zdCoverMincard 0 X U n : ℝ≥0∞) ≤ ((Fintype.card X + 1 : ℕ) : ℝ≥0∞)
        from (ENat.toENNReal_le.mpr hcov).trans (by norm_cast; omega))).trans_eq <| by
          rw [ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
            ENNReal.toReal_natCast]
    simpa [pow_zero] using hlog_le
  · exact lt_of_le_of_lt (zdTopologicalEntropy_le_zero_of_finite hd X) (EReal.coe_lt_top 0)

/-- At dimension $d = 0$, a $T_2$ uniform space carrying a $\mathbb{Z}^0$-action with finite
topological entropy is necessarily finite. -/
theorem finite_of_hasFiniteTopologicalEntropy_zero {X : Type*} [UniformSpace X] [T2Space X]
    [MulAction (Multiplicative (Fin 0 → ℤ)) X] (hfin : HasFiniteTopologicalEntropy 0 X) :
    Finite X := by
  by_contra hinf
  have : Infinite X := not_finite_iff_infinite.mp hinf
  have hall : ∀ M : ℕ, 1 ≤ M →
      (Real.log (M : ℝ) : EReal) ≤ zdTopologicalEntropy 0 X := fun M hM ↦ by
    classical
    obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq X M
    have hsep : ∀ p : (S × S), p.1 ≠ p.2 → ∃ V ∈ 𝓤 X, (p.1.1, p.2.1) ∉ V := fun p hne ↦ by
      by_contra hno; push Not at hno
      exact hne (Subtype.ext (eq_of_uniformity fun hV ↦ hno _ hV))
    let pairs : Finset (S × S) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    choose Vf hVf_mem hVf_not using fun q : pairs ↦ hsep q.1 (Finset.mem_filter.mp q.2).2
    let W : Set (X × X) := ⋂ q : pairs, Vf q
    have hW_mem : W ∈ 𝓤 X := Filter.iInter_mem.mpr fun q ↦ hVf_mem q
    obtain ⟨U, hU_mem, hU_symm, hU_comp⟩ := comp_symm_mem_uniformity_sets hW_mem
    have h0_eq : Multiplicative.ofAdd (0 : Fin 0 → ℤ) = (1 : Multiplicative (Fin 0 → ℤ)) := rfl
    have h0_mem : ∀ n : ℕ, (0 : Fin 0 → ℤ) ∈ zdCube 0 n := fun _ ↦
      mem_zdCube.mpr fun i ↦ Fin.elim0 i
    have hcard : ∀ n : ℕ, (M : ℕ∞) ≤ zdCoverMincard 0 X U n := fun n ↦
      le_zdCoverMincard fun F hF ↦ by
        let g : S → F := fun x ↦
          ⟨(hF x.1 trivial).choose, (hF x.1 trivial).choose_spec.1⟩
        have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦ by
          by_contra hne
          have hp : (x₁, x₂) ∈ pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hne⟩
          have h1 : (x₁.1, (g x₁).1) ∈ U := by
            have := (hF x₁.1 trivial).choose_spec.2 0 (h0_mem n)
            rwa [h0_eq, one_smul, one_smul] at this
          have h2 : (x₂.1, (g x₁).1) ∈ U := by
            have h2' : (x₂.1, (g x₂).1) ∈ U := by
              have := (hF x₂.1 trivial).choose_spec.2 0 (h0_mem n)
              rwa [h0_eq, one_smul, one_smul] at this
            rwa [← congrArg Subtype.val hgx] at h2'
          have hcomp : (x₁.1, x₂.1) ∈ W := hU_comp ⟨(g x₁).1, h1, SetRel.symm U h2⟩
          exact hVf_not ⟨(x₁, x₂), hp⟩ (mem_iInter.mp hcomp ⟨(x₁, x₂), hp⟩)
        have hle : M ≤ F.card := by
          have := Fintype.card_le_of_injective g hg_inj
          simpa [hS_card] using this
        exact Nat.cast_le.mpr hle
    refine le_trans ?_ (le_iSup₂ (f := fun V (_ : V ∈ 𝓤 X) ↦ zdCoverEntropyEntourage 0 X V)
      U hU_mem)
    refine Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (M : ℝ) : EReal) ≤
        (ENNReal.log (zdCoverMincard 0 X U n) : EReal) / ((n ^ 0 : ℕ) : EReal) :=
      Eventually.of_forall fun n ↦ by
        have hle : ((M : ℝ≥0∞) : ℝ≥0∞) ≤ (zdCoverMincard 0 X U n : ℝ≥0∞) :=
          ENat.toENNReal_le.mpr (hcard n)
        have hlog : (Real.log (M : ℝ) : EReal) ≤ ENNReal.log (zdCoverMincard 0 X U n) :=
          (ENNReal.log_le_log hle).trans_eq' <| by
            rw [ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
              ENNReal.toReal_natCast]
        simpa [pow_zero] using hlog
    obtain ⟨_, h1, h2⟩ := (hev.and hb).exists
    exact h1.trans h2
  have htop : zdTopologicalEntropy 0 X = ⊤ := by
    cases h : zdTopologicalEntropy 0 X with
    | bot =>
      exact absurd (h ▸ hall 1 (le_refl 1))
        (not_le_of_gt (by simp))
    | coe r =>
      let M : ℕ := max 2 (Nat.ceil (Real.exp (r + 1)))
      have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
      have hr : r + 1 ≤ Real.log (M : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (r + 1))
          ((Nat.le_ceil (Real.exp (r + 1))).trans (Nat.cast_le.mpr (le_max_right 2 _)))
      have hle := hall M hM1
      rw [h, EReal.coe_le_coe_iff] at hle
      linarith
    | top => rfl
  exact hfin.ne htop

/-- At dimension $d = 0$, a $T_2$ uniform $\mathbb{Z}^0$-system has finite topological entropy if
and only if $X$ is finite. -/
theorem hasFiniteTopologicalEntropy_zero_iff {X : Type*} [UniformSpace X] [T2Space X]
    [MulAction (Multiplicative (Fin 0 → ℤ)) X] :
    HasFiniteTopologicalEntropy 0 X ↔ Finite X :=
  ⟨finite_of_hasFiniteTopologicalEntropy_zero,
    fun _ ↦ HasFiniteTopologicalEntropy.of_finite 0 X⟩

section EntropyConjugacy
variable {d : ℕ} {X Y : Type*} [UniformSpace X] [UniformSpace Y]
  [SMul (Multiplicative (Fin d → ℤ)) X] [SMul (Multiplicative (Fin d → ℤ)) Y]

private lemma zdTopologicalEntropy_le_of_equivariant_uniformEquiv (e : X ≃ᵤ Y)
    (he : IsEquivariant (Multiplicative (Fin d → ℤ)) e) :
    zdTopologicalEntropy d Y ≤ zdTopologicalEntropy d X := by
  refine iSup₂_le fun V hV ↦ ?_
  let U : Set (X × X) := Prod.map e e ⁻¹' V
  have hcard : ∀ n : ℕ, zdCoverMincard d Y V n ≤ zdCoverMincard d X U n := fun n ↦
    le_iInf₂ fun F hF ↦ by
      have hcov : IsZdDynCoverOf d V n Set.univ (F.map e.toEquiv.toEmbedding) := fun y _ ↦ by
        obtain ⟨x₀, hx₀F, hxy⟩ := hF (e.symm y) trivial
        refine ⟨e x₀, Finset.mem_map.mpr ⟨x₀, hx₀F, rfl⟩, fun g hg ↦ ?_⟩
        have hmem : (e (Multiplicative.ofAdd g • e.symm y),
            e (Multiplicative.ofAdd g • x₀)) ∈ V := hxy g hg
        rwa [he, he, e.apply_symm_apply] at hmem
      simpa only [Finset.card_map] using zdCoverMincard_le hcov
  refine (Filter.limsup_le_limsup
    (Eventually.of_forall fun n ↦ EReal.div_le_div_right_of_nonneg (natCast_nonneg_ereal _)
      (ENNReal.log_le_log (ENat.toENNReal_le.mpr (hcard n))))
    (by isBoundedDefault) (by isBoundedDefault)).trans
    (le_iSup₂ (f := fun W (_ : W ∈ 𝓤 X) ↦ zdCoverEntropyEntourage d X W) U (e.uniformContinuous hV))

/-- Topological entropy is invariant under $\mathbb{Z}^d$-equivariant uniform isomorphisms. -/
theorem zdTopologicalEntropy_eq_of_equivariant_uniformEquiv (e : X ≃ᵤ Y)
    (he : IsEquivariant (Multiplicative (Fin d → ℤ)) e) :
    zdTopologicalEntropy d X = zdTopologicalEntropy d Y :=
  le_antisymm
    (zdTopologicalEntropy_le_of_equivariant_uniformEquiv e.symm
      (IsEquivariant.symm (e := e.toEquiv) he))
    (zdTopologicalEntropy_le_of_equivariant_uniformEquiv e he)

/-- If $f : X \to Y$ is a uniformly continuous surjective $\mathbb{Z}^d$-equivariant factor map,
then $h_{\mathrm{top}}(Y, \mathbb{Z}^d) \le h_{\mathrm{top}}(X, \mathbb{Z}^d)$. -/
theorem zdTopologicalEntropy_le_of_equivariant_surjective {f : X → Y}
    (huc : UniformContinuous f) (hequiv : IsEquivariant (Multiplicative (Fin d → ℤ)) f)
    (hsurj : Function.Surjective f) :
    zdTopologicalEntropy d Y ≤ zdTopologicalEntropy d X := by
  classical
  refine iSup₂_le fun V hV ↦ ?_
  let U : Set (X × X) := Prod.map f f ⁻¹' V
  have hcard : ∀ n : ℕ, zdCoverMincard d Y V n ≤ zdCoverMincard d X U n := fun n ↦
    le_iInf₂ fun F hF ↦ by
      have hcov : IsZdDynCoverOf d V n Set.univ (F.image f) := fun y _ ↦ by
        obtain ⟨x, rfl⟩ := hsurj y
        obtain ⟨x₀, hx₀F, hxx₀⟩ := hF x trivial
        refine ⟨f x₀, Finset.mem_image_of_mem f hx₀F, fun g hg ↦ ?_⟩
        have hmem : (f (Multiplicative.ofAdd g • x), f (Multiplicative.ofAdd g • x₀)) ∈ V :=
          hxx₀ g hg
        rwa [hequiv, hequiv] at hmem
      exact (zdCoverMincard_le hcov).trans (Nat.cast_le.mpr Finset.card_image_le)
  refine (Filter.limsup_le_limsup
    (Eventually.of_forall fun n ↦ EReal.div_le_div_right_of_nonneg (natCast_nonneg_ereal _)
      (ENNReal.log_le_log (ENat.toENNReal_le.mpr (hcard n))))
    (by isBoundedDefault) (by isBoundedDefault)).trans
    (le_iSup₂ (f := fun W (_ : W ∈ 𝓤 X) ↦ zdCoverEntropyEntourage d X W) U (huc hV))

/-- On compact uniform spaces, $\mathbb{Z}^d$ topological entropy is invariant under
$\mathbb{Z}^d$-equivariant homeomorphisms. -/
theorem zdTopologicalEntropy_eq_of_equivariant_homeomorph [CompactSpace X] [CompactSpace Y]
    (e : X ≃ₜ Y) (he : IsEquivariant (Multiplicative (Fin d → ℤ)) e) :
    zdTopologicalEntropy d X = zdTopologicalEntropy d Y :=
  zdTopologicalEntropy_eq_of_equivariant_uniformEquiv
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous e.continuous
      uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous e.symm.continuous }
    he

/-- On compact uniform spaces, finite $\mathbb{Z}^d$ topological entropy is invariant under
$\mathbb{Z}^d$-equivariant homeomorphisms. -/
theorem hasFiniteTopologicalEntropy_iff_of_equivariant_homeomorph [CompactSpace X] [CompactSpace Y]
    (e : X ≃ₜ Y) (he : IsEquivariant (Multiplicative (Fin d → ℤ)) e) :
    HasFiniteTopologicalEntropy d X ↔ HasFiniteTopologicalEntropy d Y := by
  simp only [hasFiniteTopologicalEntropy_iff,
    zdTopologicalEntropy_eq_of_equivariant_homeomorph e he]
end EntropyConjugacy

/-- On a compact space, $\mathbb{Z}^d$ topological entropy is independent of the uniformity. -/
theorem zdTopologicalEntropy_eq_of_compact {d : ℕ} {X : Type*} [t : TopologicalSpace X]
    [CompactSpace X] [SMul (Multiplicative (Fin d → ℤ)) X] (u₁ u₂ : UniformSpace X)
    (h₁ : u₁.toTopologicalSpace = t) (h₂ : u₂.toTopologicalSpace = t) :
    @zdTopologicalEntropy d X u₁ _ = @zdTopologicalEntropy d X u₂ _ := by
  have hu : u₁ = u₂ := unique_uniformity_of_compact h₁ h₂; subst hu; rfl

private noncomputable def unitAddCircleGridPt (M : ℕ) (k : Fin M) : UnitAddCircle :=
  (((k : ℝ) / (M : ℝ)) : UnitAddCircle)

private lemma one_div_le_dist_unitAddCircleGridPt {M : ℕ} (hM : 1 ≤ M) {k₁ k₂ : Fin M}
    (hne : k₁ ≠ k₂) :
    1 / (M : ℝ) ≤ dist (unitAddCircleGridPt M k₁) (unitAddCircleGridPt M k₂) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiff : unitAddCircleGridPt M k₁ - unitAddCircleGridPt M k₂ =
      ((((k₁ : ℝ) - (k₂ : ℝ)) / (M : ℝ)) : UnitAddCircle) := by
    simp only [unitAddCircleGridPt, ← QuotientAddGroup.mk_sub, sub_div]
  rw [dist_eq_norm, hdiff, UnitAddCircle.norm_eq]
  set z : ℤ := round (((k₁ : ℝ) - (k₂ : ℝ)) / (M : ℝ))
  set num : ℤ := (k₁.val : ℤ) - (k₂.val : ℤ) - z * (M : ℤ)
  have hnum_eq : ((k₁ : ℝ) - (k₂ : ℝ)) / (M : ℝ) - (z : ℝ) = (num : ℝ) / (M : ℝ) := by
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    simp only [num, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; field_simp
  have hnum_ne : num ≠ 0 := fun hzero ↦ by
    have heq : z * (M : ℤ) = (k₁.val : ℤ) - (k₂.val : ℤ) := by omega
    have hk1 : (k₁.val : ℤ) < M := Int.ofNat_lt.mpr k₁.isLt
    have hk2 : (k₂.val : ℤ) < M := Int.ofNat_lt.mpr k₂.isLt
    have hz0 : z = 0 := by
      rcases lt_trichotomy z 0 with hlt | hz | hgt
      · have : z * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · exact hz
      · have : (M : ℤ) ≤ z * (M : ℤ) := by nlinarith
        omega
    rw [hz0, zero_mul] at heq; exact hne (Fin.ext (by omega))
  have hnum_abs : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hnum_ne
  rw [hnum_eq, abs_div, abs_of_pos hM_pos]; exact div_le_div_of_nonneg_right hnum_abs hM_pos.le

private lemma real_log_le_zdCoverEntropyEntourage_of_pow_le {d M : ℕ} {X : Type*}
    [SMul (Multiplicative (Fin d → ℤ)) X] {U : Set (X × X)} (hM : 1 ≤ M)
    (hcard : ∀ n : ℕ, ((M ^ (n ^ d) : ℕ) : ℕ∞) ≤ zdCoverMincard d X U n) :
    (Real.log (M : ℝ) : EReal) ≤ zdCoverEntropyEntourage d X U := by
  refine Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (M : ℝ) : EReal) ≤
      (ENNReal.log (zdCoverMincard d X U n) : EReal) / ((n ^ d : ℕ) : EReal) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hnd_pos : (0 : ℝ) < (n ^ d : ℕ) := by positivity
      have hpow_le : ((M : ℝ≥0∞) ^ (n ^ d)) ≤ (zdCoverMincard d X U n : ℝ≥0∞) :=
        (by norm_cast : ((M : ℝ≥0∞) ^ (n ^ d)) = (((M ^ (n ^ d) : ℕ) : ℕ∞) : ℝ≥0∞)).trans_le
          (ENat.toENNReal_le.mpr (hcard n))
      have hlog : (((n ^ d : ℕ) : EReal) * (Real.log (M : ℝ) : EReal)) ≤
          ENNReal.log (zdCoverMincard d X U n) :=
        (ENNReal.log_le_log hpow_le).trans_eq' <| by
          rw [ENNReal.log_pow, ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
            ENNReal.toReal_natCast]
      calc (Real.log (M : ℝ) : EReal)
          = ((((n ^ d : ℕ) : ℝ) * Real.log (M : ℝ) / ((n ^ d : ℕ) : ℝ) : ℝ) : EReal) := by
            rw [mul_div_cancel_left₀ _ hnd_pos.ne']
        _ = (((n ^ d : ℕ) : EReal) * (Real.log (M : ℝ) : EReal)) / ((n ^ d : ℕ) : EReal) := by
            rw [EReal.coe_div, EReal.coe_mul, EReal.coe_natCast]
        _ ≤ _ := EReal.div_le_div_right_of_nonneg (natCast_nonneg_ereal _) hlog⟩
  obtain ⟨_, h1, h2⟩ := (hev.and hb).exists; exact h1.trans h2

/-- The compact metrizable $\mathbb{Z}^d$-shift over $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
(`UnitAddCircle`) has infinite $\mathbb{Z}^d$ topological entropy for every $d \in \mathbb{N}$. -/
theorem zdTopologicalEntropy_shiftSpace_unitAddCircle (d : ℕ) :
    zdTopologicalEntropy d (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) = ⊤ := by
  classical
  suffices hforall : ∀ r : ℝ,
      (r : EReal) ≤ zdTopologicalEntropy d (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle)
      by
    cases h : zdTopologicalEntropy d (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) with
    | bot => exact absurd (h ▸ hforall 0) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe y => have h1 := hforall (y + 1); rw [h, EReal.coe_le_coe_iff] at h1; linarith
    | top => rfl
  intro r
  let M : ℕ := max 2 (Nat.ceil (Real.exp r))
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have hr_le : r ≤ Real.log (M : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos r)
      ((Nat.le_ceil (Real.exp r)).trans (Nat.cast_le.mpr (le_max_right 2 _)))
  let U : Set (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle ×
      ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) :=
    {p | dist (p.1 1) (p.2 1) < 1 / (2 * (M : ℝ))}
  have hU : U ∈ 𝓤 (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) :=
    ShiftSpace.uniformContinuous_eval 1 (Metric.dist_mem_uniformity (by positivity))
  have hcard : ∀ n : ℕ, ((M ^ (n ^ d) : ℕ) : ℕ∞) ≤
      zdCoverMincard d (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) U n := fun n ↦ by
    refine le_zdCoverMincard fun F hF ↦ ?_
    let embed : (zdCube d n → Fin M) → ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle :=
      fun φ ↦ ShiftSpace.ofFun fun h ↦
        if hg : (-Multiplicative.toAdd h) ∈ zdCube d n then
          unitAddCircleGridPt M (φ ⟨-Multiplicative.toAdd h, hg⟩) else 0
    let choosePt : (zdCube d n → Fin M) → F := fun φ ↦
      ⟨Classical.choose (hF (embed φ) trivial), (Classical.choose_spec (hF (embed φ) trivial)).1⟩
    have hinj : Function.Injective choosePt := fun φ₁ φ₂ hφ ↦ funext fun ⟨g, hg⟩ ↦ by
      by_contra hne
      have hy : (choosePt φ₁).1 = (choosePt φ₂).1 := congrArg Subtype.val hφ
      have h1 : dist ((Multiplicative.ofAdd g • embed φ₁) 1)
          ((Multiplicative.ofAdd g • (choosePt φ₁).1) 1) < 1 / (2 * (M : ℝ)) :=
        (Classical.choose_spec (hF (embed φ₁) trivial)).2 g hg
      have h2 : dist ((Multiplicative.ofAdd g • embed φ₂) 1)
          ((Multiplicative.ofAdd g • (choosePt φ₂).1) 1) < 1 / (2 * (M : ℝ)) :=
        (Classical.choose_spec (hF (embed φ₂) trivial)).2 g hg
      have heval : ∀ φ : zdCube d n → Fin M,
          (Multiplicative.ofAdd g • embed φ) 1 = unitAddCircleGridPt M (φ ⟨g, hg⟩) := fun φ ↦ by
        simp only [embed, ShiftSpace.smul_apply, ShiftSpace.ofFun_apply, mul_one, toAdd_inv,
          toAdd_ofAdd, neg_neg, hg, ↓reduceDIte]
      rw [heval φ₁] at h1; rw [heval φ₂, ← hy] at h2
      have htri : dist (unitAddCircleGridPt M (φ₁ ⟨g, hg⟩)) (unitAddCircleGridPt M (φ₂ ⟨g, hg⟩)) <
          1 / (M : ℝ) := calc
        _ ≤ dist (unitAddCircleGridPt M (φ₁ ⟨g, hg⟩))
              ((Multiplicative.ofAdd g • (choosePt φ₁).1) 1) +
            dist (unitAddCircleGridPt M (φ₂ ⟨g, hg⟩))
              ((Multiplicative.ofAdd g • (choosePt φ₁).1) 1) := dist_triangle_right _ _ _
        _ < 1 / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) := add_lt_add h1 h2
        _ = 1 / (M : ℝ) := by ring
      exact not_lt_of_ge (one_div_le_dist_unitAddCircleGridPt hM1 hne) htri
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_zdCube] using
      Nat.cast_le (α := ℕ∞).mpr (Fintype.card_le_of_injective choosePt hinj)
  exact (EReal.coe_le_coe_iff.mpr hr_le).trans
    ((real_log_le_zdCoverEntropyEntourage_of_pow_le hM1 hcard).trans
      (le_iSup₂ (f := fun W (_ : W ∈ 𝓤 _) ↦ zdCoverEntropyEntourage d _ W) U hU))

/-- The compact metrizable algebraic dynamical system
$(\mathbb{T}^{\mathbb{Z}^d}, \mathbb{Z}^d)$ does not have finite topological entropy. -/
theorem not_hasFiniteTopologicalEntropy_shiftSpace_unitAddCircle (d : ℕ) :
    ¬ HasFiniteTopologicalEntropy d (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) :=
  fun h ↦ h.ne (zdTopologicalEntropy_shiftSpace_unitAddCircle d)

end TopologicalEntropy

section SharpnessCounterexamples

/-- **Disconnectedness sharpness in Lam's commutativity theorem**: on the compact metrizable
non-abelian shift group $X = S_3^{\mathbb{Z}}$ (`ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3))`
with the discrete uniformity on $S_3$), the $\mathbb{Z}$-shift acts by continuous group
automorphisms and is uniformly expansive, yet $X$ is non-abelian because $X$ is disconnected. -/
theorem not_mul_comm_shiftSpace_perm_fin3 :
    let _ : UniformSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := discreteTopology_bot _
    let _ : IsTopologicalGroup (Equiv.Perm (Fin 3)) := IsTopologicalGroup.mk
    IsTopologicalGroup (ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ∧
      CompactSpace (ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ∧
      T2Space (ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ∧
      IsUniformlyExpansive (Multiplicative ℤ)
        (ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ∧
      ¬ ∀ x y : ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3)), x * y = y * x := by
  let _ : UniformSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := discreteTopology_bot _
  have : IsTopologicalGroup (Equiv.Perm (Fin 3)) := IsTopologicalGroup.mk
  refine ⟨inferInstance, inferInstance, inferInstance, ShiftSpace.isUniformlyExpansive_of_finite,
    fun hcomm ↦ ?_⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h1 := congrArg (fun z : ShiftSpace (Multiplicative ℤ) (Equiv.Perm (Fin 3)) ↦
    z (1 : Multiplicative ℤ) 0) (hcomm (ShiftSpace.const σ) (ShiftSpace.const τ))
  revert h1; decide

end SharpnessCounterexamples

end Dynamics
