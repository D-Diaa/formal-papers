module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Pullback.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.StandardBorelModel.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Regularity
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Multiplexes, Multigraphons, and Joint Coupling Cut Distance

This module develops the foundational analytic theory of finite-layer multiplexes and
$S$-indexed multigraphons (Abraham--Delmas--Weibel, 2023; Ganguly--Spiliopoulos--Sussman, 2025)
over arbitrary probability carriers, building directly on `TauCeti.Combinatorics.DenseGraphLimits`.

A **multiplex** on vertex type $V$ with layer index type $S$ is a family $G : S \to
\mathrm{SimpleGraph}\,V$. For every finite subset $A \subseteq S$, its **layer-intersection
graph** $G^A$ (`multiplexInter G A`) retains those pairs $\{u, v\}$ adjacent in every layer
$s \in A$. A **multigraphon** (`Multigraphon S Ω μ`) on a probability space $(\Omega, \mu)$ is
a family of graphons indexed by nonempty finite subsets $A \subseteq S$; a finite multiplex
embeds into `Multigraphon S I volume` via `finiteMultiplexMultigraphon G A = finiteGraphGraphon
(multiplexInter G A)`.

For finite $S$, two multigraphons $U$ on $(\Omega_1, \mu_1)$ and $W$ on $(\Omega_2, \mu_2)$ are
compared by the **joint coupling cut distance**
\[
  \delta_{\square, S}(U, W) := \inf_{\pi \in \Pi(\mu_1, \mu_2)}
    \sum_{\emptyset \neq A \subseteq S} \lVert U^A \ominus_\pi W^A \rVert_{\square, \pi},
\]
minimizing the sum of overlaid cut norms across all layers simultaneously along a single coupling
$\pi$. This joint distance dominates every marginal layer cut distance $\delta_\square(U^A, W^A)$,
agrees with the pullback map form over standard Borel carriers, is invariant under
measure-preserving pullbacks, satisfies the triangle inequality on arbitrary probability carriers
via simultaneous Frieze--Kannan regularity, and turns the separation quotient
`MultigraphonSpace S Ω μ` into a metric space equipped with its Borel $\sigma$-algebra and
$1$-Lipschitz marginal layer projections. Compactness, edge-colored homomorphism densities,
probability-graphon sampling, separation, and random multiplex convergence in probability are
developed in `PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Convergence`.

## Main declarations

- `PaperLib.DenseGraphLimits.multiplexInter`: layer-intersection simple graph of a multiplex on
  a finite subset of layers, with `@[simp]` evaluation, singleton, union, and empty rules.
- `PaperLib.DenseGraphLimits.Multigraphon`: `@[ext]` bundled structure of graphons indexed by
  nonempty finite subsets of `S`, with `FunLike` coercion, `Multigraphon.comap`,
  `Multigraphon.const`, `Multigraphon.ofMatrix`, and `finiteMultiplexMultigraphon`.
- `PaperLib.DenseGraphLimits.multigraphonCutDist`: cross-carrier joint coupling cut distance,
  with infimum rules (`multigraphonCutDist_le`, `le_multigraphonCutDist`,
  `exists_isCoupling_sum_cutNorm_lt`), range bounds (`multigraphonCutDist_nonneg`,
  `multigraphonCutDist_le_card`), layer projection (`cutDist_le_multigraphonCutDist`), symmetry
  (`multigraphonCutDist_comm`), stability, simultaneous weak regularity
  (`exists_simul_weak_regularity`), arbitrary-carrier triangle inequality
  (`multigraphonCutDist_triangle`), measure-preserving invariance
  (`multigraphonCutDist_comap_right`, `multigraphonCutDist_comap_eq_zero`,
  `multigraphonCutDist_comap_comap_eq_zero`), and pullback equivalence
  (`multigraphonCutDistPullback`, `multigraphonCutDist_eq_pullback`,
  `multigraphonCutDist_le_sum_cutNorm_sub_comap`).
- `PaperLib.DenseGraphLimits.MultigraphonSpace`, `PaperLib.DenseGraphLimits.MultigraphonSpaceI`:
  separation quotient metric space with Borel $\sigma$-algebra, $1$-Lipschitz layer projections
  `multigraphonSpaceLayer`, and isometric embedding `toMultigraphonSpaceI`.
- `PaperLib.DenseGraphLimits.exists_same_layer_classes_and_multigraphonCutDist_pos`: witness of
  two multigraphons with identical marginal layer classes in `GraphonSpaceI` yet strictly
  positive joint cut distance.

## References

- R. Abraham, J.-F. Delmas, and J. Weibel, *Probability-graphons: Limits of large dense weighted
  graphs*, Innovations in Graph Theory 2 (2025), 25–117, `doi:10.5802/igt.7`.
- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012),
  `doi:10.1090/coll/060`.
- C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós, and K. Vesztergombi, *Convergent sequences of
  dense graphs I* (Adv. Math. 219, 2008, `doi:10.1016/j.aim.2008.07.008`) & *II* (Ann. Math.
  176, 2012, `doi:10.4007/annals.2012.176.1.2`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology unitInterval

namespace PaperLib.DenseGraphLimits

open TauCeti (IsCoupling isCoupling_prod isCoupling_map_prodMk_of_measurePreserving)
open TauCeti.DenseGraphLimits

/-! ### 1. Multiplexes and subset intersection decomposition -/

section Multiplex

variable {S V : Type*}

/-- The **layer-intersection graph** of a multiplex `G : S → SimpleGraph V` on a finite subset of
layers `A : Finset S`: two distinct vertices are adjacent iff they are adjacent in every layer
`s ∈ A`. When `A = ∅`, this is the complete graph `⊤` on `V`. -/
def multiplexInter (G : S → SimpleGraph V) (A : Finset S) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∀ s ∈ A, (G s).Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun s hs ↦ (G s).adj_symm (h.2 s hs)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem multiplexInter_adj (G : S → SimpleGraph V) (A : Finset S) (u v : V) :
    (multiplexInter G A).Adj u v ↔ u ≠ v ∧ ∀ s ∈ A, (G s).Adj u v := by
  rfl

@[simp, grind =]
theorem multiplexInter_empty (G : S → SimpleGraph V) :
    multiplexInter G ∅ = ⊤ := by
  ext u v
  simp

@[simp, grind =]
theorem multiplexInter_singleton (G : S → SimpleGraph V) (s : S) :
    multiplexInter G {s} = G s := by
  ext u v
  simp only [multiplexInter_adj, Finset.mem_singleton, forall_eq, and_iff_right_iff_imp]
  exact SimpleGraph.Adj.ne

@[simp, grind =]
theorem multiplexInter_union [DecidableEq S] (G : S → SimpleGraph V) (A B : Finset S) :
    multiplexInter G (A ∪ B) = multiplexInter G A ⊓ multiplexInter G B := by
  ext u v
  simp only [multiplexInter_adj, Finset.mem_union, SimpleGraph.inf_adj]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨⟨hne, fun s hs ↦ h s (Or.inl hs)⟩, ⟨hne, fun s hs ↦ h s (Or.inr hs)⟩⟩
  · rintro ⟨⟨hne, hA⟩, ⟨_, hB⟩⟩
    exact ⟨hne, fun s hs ↦ hs.elim (hA s) (hB s)⟩

/-- Layer intersection is antitone in the subset of layers: requiring more layers yields a
subgraph. -/
theorem multiplexInter_anti (G : S → SimpleGraph V) {A B : Finset S} (hAB : A ⊆ B) :
    multiplexInter G B ≤ multiplexInter G A := by
  intro u v h
  exact ⟨h.1, fun s hs ↦ h.2 s (hAB hs)⟩

end Multiplex

/-! ### 2. Multigraphons, pullbacks, matrices, and empirical multigraphons -/

section MultigraphonDef

/-- An **`S`-indexed multigraphon** on a probability space `(Ω, μ)`: a family of graphons on
`(Ω, μ)` indexed by the nonempty finite subsets `{A : Finset S // A.Nonempty}`. -/
@[ext]
structure Multigraphon (S : Type*) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] where
  /-- The component graphon corresponding to each nonempty finite subset of layers. -/
  layer : {A : Finset S // A.Nonempty} → Graphon Ω μ

namespace Multigraphon

variable {S Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
variable {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']

/-- A multigraphon coerces to its family of component graphons indexed by nonempty finite subsets
of layers. -/
instance instFunLike :
    FunLike (Multigraphon S Ω μ) {A : Finset S // A.Nonempty} (Graphon Ω μ) where
  coe W := W.layer
  coe_injective W W' h := by
    cases W
    cases W'
    congr

@[simp]
theorem coe_mk (layer : {A : Finset S // A.Nonempty} → Graphon Ω μ) :
    ⇑(Multigraphon.mk layer) = layer := by
  rfl

@[simp]
theorem layer_eq_coe (W : Multigraphon S Ω μ) (A : {A : Finset S // A.Nonempty}) :
    W.layer A = W A := by
  rfl

/-- Pointwise extensionality of multigraphons via component graphon evaluation. -/
theorem ext_apply {U W : Multigraphon S Ω μ}
    (h : ∀ (A : {A : Finset S // A.Nonempty}) (x y : Ω), U A x y = W A x y) : U = W := by
  ext A x y
  exact h A x y

/-- Pull back every component graphon of a multigraphon `W` along a measurable map `f : Ω' → Ω`. -/
def comap (W : Multigraphon S Ω μ) (f : Ω' → Ω) (hf : Measurable f) (ν : Measure Ω')
    [IsProbabilityMeasure ν] : Multigraphon S Ω' ν where
  layer A := (W A).comap f hf ν

@[simp, grind =]
theorem comap_apply (W : Multigraphon S Ω μ) (f : Ω' → Ω) (hf : Measurable f) (ν : Measure Ω')
    [IsProbabilityMeasure ν] (A : {A : Finset S // A.Nonempty}) :
    W.comap f hf ν A = (W A).comap f hf ν := by
  rfl

@[simp]
theorem comap_id (W : Multigraphon S Ω μ) : W.comap id measurable_id μ = W := by
  ext A x y
  simp

@[simp]
theorem comap_comp (W : Multigraphon S Ω μ) {f : Ω' → Ω} {g : Ω'' → Ω'}
    (hf : Measurable f) (hg : Measurable g) :
    (W.comap f hf μ').comap g hg μ'' = W.comap (f ∘ g) (hf.comp hg) μ'' := by
  ext A x y
  simp

/-- The constant multigraphon whose component graphon for each nonempty `A ⊆ S` is constant with
value `p A ∈ [0, 1]`. -/
def const (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : {A : Finset S // A.Nonempty} → I) : Multigraphon S Ω ν where
  layer A := Graphon.const ν (p A)

@[simp, grind =]
theorem const_apply (p : {A : Finset S // A.Nonempty} → I)
    (A : {A : Finset S // A.Nonempty}) :
    const μ p A = Graphon.const μ (p A) := by
  rfl

/-- A multigraphon given by a family of symmetric `[0, 1]`-valued matrices on a countable discrete
probability carrier `(κ, ν)`. -/
def ofMatrix {κ : Type*} [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    (ν : Measure κ) [IsProbabilityMeasure ν]
    (b : {A : Finset S // A.Nonempty} → κ → κ → Set.Icc (0 : ℝ) 1)
    (hb : ∀ A i j, b A i j = b A j i) : Multigraphon S κ ν where
  layer A := Graphon.ofMatrix ν (b A) (hb A)

@[simp, grind =]
theorem ofMatrix_apply {κ : Type*} [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    (ν : Measure κ) [IsProbabilityMeasure ν]
    (b : {A : Finset S // A.Nonempty} → κ → κ → Set.Icc (0 : ℝ) 1)
    (hb : ∀ A i j, b A i j = b A j i) (A : {A : Finset S // A.Nonempty}) :
    ofMatrix ν b hb A = Graphon.ofMatrix ν (b A) (hb A) := by
  rfl

/-- The **empirical multigraphon** of a finite multiplex `G : S → SimpleGraph (Fin n)` on the
uniform discrete carrier `(Fin n, uniformOn univ)`. -/
def ofFiniteMultiplexOnFin {n : ℕ} [NeZero n] (G : S → SimpleGraph (Fin n)) :
    Multigraphon S (Fin n) (ProbabilityTheory.uniformOn Set.univ) where
  layer A := finiteGraphGraphonOnFin (multiplexInter G A.1)

@[simp, grind =]
theorem ofFiniteMultiplexOnFin_apply {n : ℕ} [NeZero n] (G : S → SimpleGraph (Fin n))
    (A : {A : Finset S // A.Nonempty}) :
    ofFiniteMultiplexOnFin G A = finiteGraphGraphonOnFin (multiplexInter G A.1) := by
  rfl

end Multigraphon

/-- The **empirical multigraphon** of a finite multiplex `G : S → SimpleGraph (Fin n)` on the
unit interval `(I, volume)`: for each nonempty subset `A ⊆ S`, its `A`-component is the step
graphon `finiteGraphGraphon (multiplexInter G A.1)`. -/
def finiteMultiplexMultigraphon {S : Type*} {n : ℕ} (G : S → SimpleGraph (Fin n)) :
    Multigraphon S I (volume : Measure I) where
  layer A := finiteGraphGraphon (multiplexInter G A.1)

/-- The defining formula of `finiteMultiplexMultigraphon`. -/
theorem finiteMultiplexMultigraphon_def {S : Type*} {n : ℕ} (G : S → SimpleGraph (Fin n)) :
    finiteMultiplexMultigraphon G =
      ⟨fun A ↦ finiteGraphGraphon (multiplexInter G A.1)⟩ := by
  rfl

@[simp, grind =]
theorem finiteMultiplexMultigraphon_apply {S : Type*} {n : ℕ} (G : S → SimpleGraph (Fin n))
    (A : {A : Finset S // A.Nonempty}) :
    finiteMultiplexMultigraphon G A = finiteGraphGraphon (multiplexInter G A.1) := by
  rfl

/-- On a nonempty finite vertex set `Fin n`, `finiteMultiplexMultigraphon G` is the pullback of
the uniform-carrier multigraphon `Multigraphon.ofFiniteMultiplexOnFin G` along `cellFin n`. -/
theorem finiteMultiplexMultigraphon_eq_comap {S : Type*} {n : ℕ} [NeZero n]
    (G : S → SimpleGraph (Fin n)) :
    finiteMultiplexMultigraphon G =
      (Multigraphon.ofFiniteMultiplexOnFin G).comap (TauCeti.unitInterval.cellFin n)
        TauCeti.unitInterval.measurable_cellFin volume := by
  ext A x y
  simp [finiteGraphGraphon_eq_comap]

end MultigraphonDef

/-! ### 3. Joint coupling cut distance on arbitrary probability carriers -/

section CutDistBasic

variable {S : Type*} [Fintype S]
variable {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
variable [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]

/-- The set of joint overlaid cut-norm sums along couplings of `μ₁` and `μ₂`. -/
private def multigraphonCouplingCutNorms
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) : Set ℝ :=
  {r | ∃ (π : Measure (Ω₁ × Ω₂)) (hπ : IsCoupling π μ₁ μ₂),
    (∑ A : {A : Finset S // A.Nonempty},
      @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff (U A) (W A) π)) = r}

private theorem multigraphonCouplingCutNorms_nonempty
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    (multigraphonCouplingCutNorms U W).Nonempty :=
  ⟨_, μ₁.prod μ₂, isCoupling_prod μ₁ μ₂, rfl⟩

private theorem nonneg_of_mem_multigraphonCouplingCutNorms
    {U : Multigraphon S Ω₁ μ₁} {W : Multigraphon S Ω₂ μ₂} {r : ℝ}
    (hr : r ∈ multigraphonCouplingCutNorms U W) : 0 ≤ r := by
  obtain ⟨π, hπ, rfl⟩ := hr
  have := hπ.isProbabilityMeasure
  exact Finset.sum_nonneg fun _ _ ↦ cutNorm_nonneg π _

private theorem bddBelow_multigraphonCouplingCutNorms
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    BddBelow (multigraphonCouplingCutNorms U W) :=
  ⟨0, fun _ hr ↦ nonneg_of_mem_multigraphonCouplingCutNorms hr⟩

/-- The **joint coupling cut distance** `δ_□[S](U, W)` of two `S`-indexed multigraphons on
possibly different probability carriers: the infimum, over couplings `π` of `μ₁` and `μ₂`, of the
sum over all nonempty `A ⊆ S` of the cut norm of `overlayDiff (U A) (W A) π`. -/
def multigraphonCutDist (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) : ℝ :=
  sInf (multigraphonCouplingCutNorms U W)

/-- The defining infimum of `multigraphonCutDist`. -/
theorem multigraphonCutDist_def (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDist U W =
      sInf {r | ∃ (π : Measure (Ω₁ × Ω₂)) (hπ : IsCoupling π μ₁ μ₂),
        (∑ A : {A : Finset S // A.Nonempty},
          @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff (U A) (W A) π)) = r} := by
  rw [multigraphonCutDist, multigraphonCouplingCutNorms]

/-- Introduction rule for `multigraphonCutDist`: it is at most the sum of overlaid cut norms along
any coupling `π` of `μ₁` and `μ₂`. -/
theorem multigraphonCutDist_le (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    {π : Measure (Ω₁ × Ω₂)} (hπ : IsCoupling π μ₁ μ₂) :
    multigraphonCutDist U W ≤
      ∑ A : {A : Finset S // A.Nonempty},
        @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff (U A) (W A) π) :=
  csInf_le (bddBelow_multigraphonCouplingCutNorms U W) ⟨π, hπ, rfl⟩

/-- Elimination rule for `multigraphonCutDist`: any lower bound valid for every coupling bounds
the joint cut distance from below. -/
theorem le_multigraphonCutDist {c : ℝ} (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    (h : ∀ (π : Measure (Ω₁ × Ω₂)) (hπ : IsCoupling π μ₁ μ₂),
      c ≤ ∑ A : {A : Finset S // A.Nonempty},
        @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff (U A) (W A) π)) :
    c ≤ multigraphonCutDist U W :=
  le_csInf (multigraphonCouplingCutNorms_nonempty U W) fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ h π hπ

/-- Any strict upper bound on `multigraphonCutDist U W` is beaten by an explicit coupling `π`. -/
theorem exists_isCoupling_sum_cutNorm_lt (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    {c : ℝ} (h : multigraphonCutDist U W < c) :
    ∃ (π : Measure (Ω₁ × Ω₂)) (hπ : IsCoupling π μ₁ μ₂),
      (∑ A : {A : Finset S // A.Nonempty},
        @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff (U A) (W A) π)) < c := by
  rw [multigraphonCutDist] at h
  obtain ⟨_, ⟨π, hπ, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (multigraphonCouplingCutNorms_nonempty U W) h
  exact ⟨π, hπ, hlt⟩

/-- The joint multigraphon cut distance is nonnegative. -/
theorem multigraphonCutDist_nonneg (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    0 ≤ multigraphonCutDist U W :=
  le_multigraphonCutDist U W fun π hπ ↦
    Finset.sum_nonneg fun _ _ ↦ @cutNorm_nonneg _ _ π hπ.isFiniteMeasure _

/-- The joint multigraphon cut distance is bounded above by the number of nonempty subsets of `S`
(namely `2 ^ |S| - 1`). -/
theorem multigraphonCutDist_le_card (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDist U W ≤ (Fintype.card {A : Finset S // A.Nonempty} : ℝ) := by
  refine (multigraphonCutDist_le U W (isCoupling_prod μ₁ μ₂)).trans ?_
  calc
    (∑ A : {A : Finset S // A.Nonempty},
        cutNorm (μ₁.prod μ₂) (overlayDiff (U A) (W A) (μ₁.prod μ₂)))
      ≤ ∑ _A : {A : Finset S // A.Nonempty}, (1 : ℝ) :=
        Finset.sum_le_sum fun A _ ↦
          cutNorm_le_of_forall_abs_le _ _ (abs_overlayDiff_apply_le_one (U A) (W A) (μ₁.prod μ₂))
    _ = (Fintype.card {A : Finset S // A.Nonempty} : ℝ) := by simp

/-- **Layer projection inequality**: the ordinary graphon cut distance of every nonempty subset
layer `A` is bounded above by the joint multigraphon cut distance. -/
theorem cutDist_le_multigraphonCutDist (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    (A : {A : Finset S // A.Nonempty}) :
    cutDist (U A) (W A) ≤ multigraphonCutDist U W := by
  refine le_multigraphonCutDist U W fun π hπ ↦ ?_
  have := hπ.isFiniteMeasure
  refine (cutDist_le (U A) (W A) hπ).trans ?_
  exact Finset.single_le_sum
    (f := fun B : {A : Finset S // A.Nonempty} ↦ cutNorm π (overlayDiff (U B) (W B) π))
    (fun B _ ↦ cutNorm_nonneg π _) (Finset.mem_univ A)

private theorem multigraphonCutDist_le_swap
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDist U W ≤ multigraphonCutDist W U := by
  refine le_multigraphonCutDist W U fun ρ hρ ↦ ?_
  have := hρ.isFiniteMeasure
  have := hρ.swap.isProbabilityMeasure
  refine (multigraphonCutDist_le U W hρ.swap).trans ?_
  refine Finset.sum_le_sum fun A _ ↦ ?_
  have hmp : MeasurePreserving (Prod.swap : Ω₂ × Ω₁ → Ω₁ × Ω₂) ρ (ρ.map Prod.swap) :=
    ⟨measurable_swap, rfl⟩
  refine (cutNorm_le_cutNorm_comap _ hmp (overlayDiff (U A) (W A) (ρ.map Prod.swap))).trans_eq ?_
  rw [overlayDiff_swap (U A) (W A) (ρ.map Prod.swap) ρ, cutNorm_neg]

/-- Symmetry of the joint multigraphon cut distance on arbitrary probability carriers. -/
theorem multigraphonCutDist_comm (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDist U W = multigraphonCutDist W U :=
  le_antisymm (multigraphonCutDist_le_swap U W) (multigraphonCutDist_le_swap W U)

/-- Common-carrier upper bound: any pair of measure-preserving maps `f : Ω → Ω₁` and `g : Ω → Ω₂`
from a common finite-measure space yields a coupling whose overlaid cut-norm sum is the sum of
cut norms of the pulled-back differences. -/
theorem multigraphonCutDist_le_sum_cutNorm_sub_of_measurePreserving
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    {f : Ω → Ω₁} {g : Ω → Ω₂} (hf : MeasurePreserving f μ μ₁) (hg : MeasurePreserving g μ μ₂) :
    multigraphonCutDist U W ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ ((U A).toSymmKernel.comap f hf.measurable μ -
          (W A).toSymmKernel.comap g hg.measurable μ) := by
  have hπ := isCoupling_map_prodMk_of_measurePreserving hf hg
  have := hπ.isProbabilityMeasure
  refine (multigraphonCutDist_le U W hπ).trans_eq ?_
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  exact cutNorm_overlayDiff_map_prodMk (U A) (W A) hf.measurable hg.measurable
    ⟨hf.measurable.prodMk hg.measurable, rfl⟩

/-- Same-carrier upper bound: on a common probability carrier `(Ω, μ)`, `multigraphonCutDist U W`
is at most the sum of the cut norms `‖U A - W A‖_□`. -/
theorem multigraphonCutDist_le_sum_cutNorm_sub
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U W : Multigraphon S Ω μ) :
    multigraphonCutDist U W ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ ((U A).toSymmKernel - (W A).toSymmKernel) := by
  have h := multigraphonCutDist_le_sum_cutNorm_sub_of_measurePreserving U W
    (MeasurePreserving.id μ) (MeasurePreserving.id μ)
  simpa only [SymmKernel.comap_id] using h

/-- Single-map rearrangement upper bound on a common probability carrier: for any
measure-preserving `ψ : Ω → Ω`, `multigraphonCutDist U W` is at most
`∑ A, ‖U A - (W A).comap ψ‖_□`. -/
theorem multigraphonCutDist_le_sum_cutNorm_sub_comap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U W : Multigraphon S Ω μ) {ψ : Ω → Ω} (hψ : MeasurePreserving ψ μ μ) :
    multigraphonCutDist U W ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ ((U A).toSymmKernel - (W A).toSymmKernel.comap ψ hψ.measurable μ) := by
  have h := multigraphonCutDist_le_sum_cutNorm_sub_of_measurePreserving U W
    (MeasurePreserving.id μ) hψ
  simpa only [SymmKernel.comap_id] using h

@[simp]
theorem multigraphonCutDist_self
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : Multigraphon S Ω μ) : multigraphonCutDist U U = 0 :=
  le_antisymm (by simpa using multigraphonCutDist_le_sum_cutNorm_sub U U)
    (multigraphonCutDist_nonneg U U)

/-- Pulling back the right-hand multigraphon along a measure-preserving map does not decrease the
joint cut distance (equality holds by `multigraphonCutDist_comap_right` below). -/
theorem multigraphonCutDist_le_comap_right
    {Ω₂' : Type*} [MeasurableSpace Ω₂'] {μ₂' : Measure Ω₂'} [IsProbabilityMeasure μ₂']
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) {f : Ω₂' → Ω₂}
    (hf : MeasurePreserving f μ₂' μ₂) :
    multigraphonCutDist U W ≤ multigraphonCutDist U (W.comap f hf.measurable μ₂') := by
  refine le_multigraphonCutDist U (W.comap f hf.measurable μ₂') fun π hπ ↦ ?_
  have := hπ.isProbabilityMeasure
  have hg : Measurable fun p : Ω₁ × Ω₂' ↦ f p.2 := hf.measurable.comp measurable_snd
  let ρ : Measure (Ω₁ × Ω₂) := π.map fun p ↦ (p.1, f p.2)
  have hρ : IsCoupling ρ μ₁ μ₂ :=
    isCoupling_map_prodMk_of_measurePreserving hπ.measurePreserving_fst
      (hf.comp hπ.measurePreserving_snd)
  have := hρ.isProbabilityMeasure
  have hmp : MeasurePreserving (fun p : Ω₁ × Ω₂' ↦ (p.1, f p.2)) π ρ :=
    ⟨measurable_fst.prodMk hg, rfl⟩
  refine (multigraphonCutDist_le U W hρ).trans_eq ?_
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← cutNorm_comap hmp]
  congr 1
  ext p q
  simp only [SymmKernel.comap_apply, overlayDiff_apply, Multigraphon.comap_apply,
    Graphon.comap_apply]

/-- Pulling back a multigraphon along a measure-preserving map yields a multigraphon at joint cut
distance zero from the original. -/
@[simp]
theorem multigraphonCutDist_comap_eq_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (W : Multigraphon S Ω₁ μ₁) {θ : Ω' → Ω₁} (hθ : MeasurePreserving θ μ' μ₁) :
    multigraphonCutDist (W.comap θ hθ.measurable μ') W = 0 := by
  refine le_antisymm ?_ (multigraphonCutDist_nonneg _ _)
  have h := multigraphonCutDist_le_sum_cutNorm_sub_of_measurePreserving
    (W.comap θ hθ.measurable μ') W (MeasurePreserving.id μ') hθ
  simpa [Multigraphon.comap_apply, Graphon.toSymmKernel_comap, SymmKernel.comap_id] using h

/-! #### Stability under same-carrier cut-norm approximation -/

private theorem multigraphonCutDist_sub_le_sum_cutNorm_left
    (U U' : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDist U W - multigraphonCutDist U' W ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₁ ((U A).toSymmKernel - (U' A).toSymmKernel) := by
  set C := ∑ A : {A : Finset S // A.Nonempty},
    cutNorm μ₁ ((U A).toSymmKernel - (U' A).toSymmKernel)
  have hsub : multigraphonCutDist U W - C ≤ multigraphonCutDist U' W := by
    refine le_multigraphonCutDist U' W fun π hπ ↦ ?_
    have := hπ.isFiniteMeasure
    have hsum :
        (∑ A : {A : Finset S // A.Nonempty}, cutNorm π (overlayDiff (U A) (W A) π)) ≤
          C + ∑ A : {A : Finset S // A.Nonempty}, cutNorm π (overlayDiff (U' A) (W A) π) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      have hoverlay :
          overlayDiff (U A) (W A) π =
            ((U A).toSymmKernel - (U' A).toSymmKernel).comap Prod.fst measurable_fst π +
              overlayDiff (U' A) (W A) π := by
        ext p q
        simp only [overlayDiff_apply, SymmKernel.comap_apply, SymmKernel.coe_sub,
          Pi.sub_apply, SymmKernel.coe_add, Pi.add_apply, Graphon.coe_toSymmKernel]
        ring
      rw [hoverlay]
      refine (cutNorm_add_le π _ _).trans_eq ?_
      rw [cutNorm_comap hπ.measurePreserving_fst]
    have hle := multigraphonCutDist_le U W hπ
    linarith
  linarith

/-- Stability under replacing the left multigraphon on its carrier. -/
theorem abs_multigraphonCutDist_sub_left_le_sum_cutNorm
    (U U' : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    |multigraphonCutDist U W - multigraphonCutDist U' W| ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₁ ((U A).toSymmKernel - (U' A).toSymmKernel) := by
  rw [abs_le]
  refine ⟨?_, multigraphonCutDist_sub_le_sum_cutNorm_left U U' W⟩
  have h := multigraphonCutDist_sub_le_sum_cutNorm_left U' U W
  have hrev :
      (∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₁ ((U' A).toSymmKernel - (U A).toSymmKernel)) =
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₁ ((U A).toSymmKernel - (U' A).toSymmKernel) :=
    Finset.sum_congr rfl fun A _ ↦ cutNorm_sub_rev _ _ _
  linarith

/-- Stability under replacing the right multigraphon on its carrier. -/
theorem abs_multigraphonCutDist_sub_right_le_sum_cutNorm
    (U : Multigraphon S Ω₁ μ₁) (W W' : Multigraphon S Ω₂ μ₂) :
    |multigraphonCutDist U W - multigraphonCutDist U W'| ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₂ ((W A).toSymmKernel - (W' A).toSymmKernel) := by
  rw [multigraphonCutDist_comm U W, multigraphonCutDist_comm U W']
  exact abs_multigraphonCutDist_sub_left_le_sum_cutNorm W W' U

/-- Almost-everywhere congruence in the left argument of `multigraphonCutDist`. -/
theorem multigraphonCutDist_congr_ae_left {U U' : Multigraphon S Ω₁ μ₁} {W : Multigraphon S Ω₂ μ₂}
    (h : ∀ A, ∀ᵐ p ∂(μ₁.prod μ₁), U A p.1 p.2 = U' A p.1 p.2) :
    multigraphonCutDist U W = multigraphonCutDist U' W := by
  have hzero :
      (∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₁ ((U A).toSymmKernel - (U' A).toSymmKernel)) = 0 := by
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    have hsub : ∀ᵐ p ∂(μ₁.prod μ₁),
        ((U A).toSymmKernel - (U' A).toSymmKernel) p.1 p.2 = (0 : SymmKernel Ω₁ μ₁) p.1 p.2 := by
      filter_upwards [h A] with p hp
      simp [hp]
    rw [cutNorm_congr_ae hsub, cutNorm_zero]
  have habs := abs_multigraphonCutDist_sub_left_le_sum_cutNorm U U' W
  rw [hzero] at habs
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-- Almost-everywhere congruence in the right argument of `multigraphonCutDist`. -/
theorem multigraphonCutDist_congr_ae_right {U : Multigraphon S Ω₁ μ₁} {W W' : Multigraphon S Ω₂ μ₂}
    (h : ∀ A, ∀ᵐ p ∂(μ₂.prod μ₂), W A p.1 p.2 = W' A p.1 p.2) :
    multigraphonCutDist U W = multigraphonCutDist U W' := by
  rw [multigraphonCutDist_comm U W, multigraphonCutDist_comm U W']
  exact multigraphonCutDist_congr_ae_left h

/-! ### 4. Simultaneous Frieze--Kannan weak regularity and triangle inequality -/

private theorem exists_simul_refinement_energy_add_sq_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ p ∈ P.parts, MeasurableSet p) (W : Multigraphon S Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∃ A, ε < cutNorm μ ((W A).toSymmKernel -
      (stepGraphonAvg (μ := μ) P hP (W A)).toSymmKernel)) :
    ∃ (Q : Finpartition (Set.univ : Set Ω)) (hQ : ∀ q ∈ Q.parts, MeasurableSet q),
      Q ≤ P ∧ Q.parts.card ≤ 4 * P.parts.card ∧
        (∑ A, graphonPartitionEnergy μ P hP (W A)) + ε ^ 2 <
          ∑ A, graphonPartitionEnergy μ Q hQ (W A) := by
  obtain ⟨A₀, hA₀⟩ := hbad
  obtain ⟨Q, hQ, hQP, hQcard, hQgain⟩ :=
    exists_refinement_energy_add_sq_lt μ P hP (W A₀) hε hA₀
  refine ⟨Q, hQ, hQP, hQcard, ?_⟩
  have hmono : ∀ A, graphonPartitionEnergy μ P hP (W A) ≤
      graphonPartitionEnergy μ Q hQ (W A) := fun A ↦
    graphonPartitionEnergy_mono μ P Q hP hQ hQP (W A)
  have hdiff :
      (∑ A, graphonPartitionEnergy μ Q hQ (W A)) - ∑ A, graphonPartitionEnergy μ P hP (W A) =
        ∑ A, (graphonPartitionEnergy μ Q hQ (W A) - graphonPartitionEnergy μ P hP (W A)) := by
    rw [Finset.sum_sub_distrib]
  have hA₀_le :
      graphonPartitionEnergy μ Q hQ (W A₀) - graphonPartitionEnergy μ P hP (W A₀) ≤
        ∑ A, (graphonPartitionEnergy μ Q hQ (W A) - graphonPartitionEnergy μ P hP (W A)) :=
    Finset.single_le_sum (fun A _ ↦ sub_nonneg.mpr (hmono A)) (Finset.mem_univ A₀)
  linarith

private theorem exists_simul_partition_cutNorm_le_or_energy_add_mul_sq_lt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Multigraphon S Ω μ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (k : ℕ) (P : Finpartition (Set.univ : Set Ω)) (hP : ∀ p ∈ P.parts, MeasurableSet p),
      ∃ (Q : Finpartition (Set.univ : Set Ω)) (hQ : ∀ q ∈ Q.parts, MeasurableSet q),
        Q ≤ P ∧ Q.parts.card ≤ 4 ^ (k + 1) * P.parts.card ∧
          ((∀ A, cutNorm μ ((W A).toSymmKernel -
              (stepGraphonAvg (μ := μ) Q hQ (W A)).toSymmKernel) ≤ ε) ∨
            (∑ A, graphonPartitionEnergy μ P hP (W A)) + ((k + 1 : ℕ) : ℝ) * ε ^ 2 <
              ∑ A, graphonPartitionEnergy μ Q hQ (W A)) := by
  intro k
  induction k with
  | zero =>
    intro P hP
    by_cases hgood :
        ∀ A, cutNorm μ ((W A).toSymmKernel -
          (stepGraphonAvg (μ := μ) P hP (W A)).toSymmKernel) ≤ ε
    · exact ⟨P, hP, le_rfl, Nat.le_mul_of_pos_left _ (by positivity), Or.inl hgood⟩
    · push Not at hgood
      obtain ⟨Q, hQ, hQP, hQcard, hQgain⟩ :=
        exists_simul_refinement_energy_add_sq_lt μ P hP W hε hgood
      exact ⟨Q, hQ, hQP, by simpa using hQcard, Or.inr (by simpa using hQgain)⟩
  | succ k ih =>
    intro P hP
    by_cases hgood :
        ∀ A, cutNorm μ ((W A).toSymmKernel -
          (stepGraphonAvg (μ := μ) P hP (W A)).toSymmKernel) ≤ ε
    · exact ⟨P, hP, le_rfl, Nat.le_mul_of_pos_left _ (by positivity), Or.inl hgood⟩
    · push Not at hgood
      obtain ⟨Q, hQ, hQP, hQcard, hQgain⟩ :=
        exists_simul_refinement_energy_add_sq_lt μ P hP W hε hgood
      obtain ⟨R, hR, hRQ, hRcard, hRdich⟩ := ih Q hQ
      have hRbound : R.parts.card ≤ 4 ^ (k + 1 + 1) * P.parts.card := by
        calc
          R.parts.card ≤ 4 ^ (k + 1) * Q.parts.card := hRcard
          _ ≤ 4 ^ (k + 1) * (4 * P.parts.card) := Nat.mul_le_mul_left _ hQcard
          _ = 4 ^ (k + 1 + 1) * P.parts.card := by ring
      rcases hRdich with hRgood | hRenergy
      · exact ⟨R, hR, hRQ.trans hQP, hRbound, Or.inl hRgood⟩
      · refine ⟨R, hR, hRQ.trans hQP, hRbound, Or.inr ?_⟩
        have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith

/-- **Simultaneous Frieze--Kannan weak regularity** for an `S`-indexed multigraphon: there is a
single measurable finite partition `P` with at most `4 ^ (|𝒫⁺(S)| * ⌈1 / ε²⌉)` parts whose block
averages approximate every layer `W A` simultaneously within `ε` in cut norm. -/
theorem exists_simul_weak_regularity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Multigraphon S Ω μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Finpartition (Set.univ : Set Ω)) (hP : ∀ p ∈ P.parts, MeasurableSet p),
      P.parts.card ≤
        4 ^ (Fintype.card {A : Finset S // A.Nonempty} * Nat.ceil (1 / ε ^ 2)) ∧
      ∀ A, cutNorm μ ((W A).toSymmKernel - (stepGraphonAvg (μ := μ) P hP (W A)).toSymmKernel) ≤
        ε := by
  let M : ℕ := Fintype.card {A : Finset S // A.Nonempty}
  let N : ℕ := Nat.ceil (1 / ε ^ 2)
  let P₀ : Finpartition (Set.univ : Set Ω) := ⊤
  have hP₀ : ∀ p ∈ P₀.parts, MeasurableSet p := by
    intro p hp
    have : p = Set.univ :=
      Finset.mem_singleton.mp (Finpartition.parts_top_subset (Set.univ : Set Ω) hp)
    subst p
    exact MeasurableSet.univ
  have hP₀_card : P₀.parts.card ≤ 1 :=
    Finset.card_le_one.mpr (Finpartition.parts_top_subsingleton _)
  by_cases hM : M = 0
  · have : IsEmpty {A : Finset S // A.Nonempty} := Fintype.card_eq_zero_iff.mp hM
    exact ⟨P₀, hP₀, by simpa [M, hM] using hP₀_card, fun A ↦ isEmptyElim A⟩
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hceil : 1 / ε ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hN1 : 1 ≤ N := by
      have hpos : (0 : ℝ) < 1 / ε ^ 2 := by positivity
      have hNpos : 0 < N := by exact_mod_cast lt_of_lt_of_le hpos hceil
      omega
    have hMN1 : 1 ≤ M * N := Nat.mul_le_mul hM1 hN1
    have hMNsub : M * N - 1 + 1 = M * N := Nat.sub_add_cancel hMN1
    obtain ⟨Q, hQ, _, hQcard, hgood | henergy⟩ :=
      exists_simul_partition_cutNorm_le_or_energy_add_mul_sq_lt μ W hε.le (M * N - 1) P₀ hP₀
    · refine ⟨Q, hQ, ?_, hgood⟩
      have hbound : Q.parts.card ≤ 4 ^ (M * N) := by
        calc
          Q.parts.card ≤ 4 ^ (M * N - 1 + 1) * P₀.parts.card := hQcard
          _ ≤ 4 ^ (M * N - 1 + 1) * 1 := Nat.mul_le_mul_left _ hP₀_card
          _ = 4 ^ (M * N) := by rw [mul_one, hMNsub]
      simpa [M, N] using hbound
    · have hQenergy : (∑ A, graphonPartitionEnergy μ Q hQ (W A)) ≤ (M : ℝ) := by
        calc
          (∑ A, graphonPartitionEnergy μ Q hQ (W A))
              ≤ ∑ _A : {A : Finset S // A.Nonempty}, (1 : ℝ) :=
            Finset.sum_le_sum fun A _ ↦ graphonPartitionEnergy_le_one μ Q hQ (W A)
          _ = (M : ℝ) := by simp [M]
      have hP₀energy : 0 ≤ ∑ A, graphonPartitionEnergy μ P₀ hP₀ (W A) :=
        Finset.sum_nonneg fun A _ ↦ graphonPartitionEnergy_nonneg μ P₀ hP₀ (W A)
      have hMN_lb : (M : ℝ) ≤ ((M * N - 1 + 1 : ℕ) : ℝ) * ε ^ 2 := by
        rw [hMNsub, Nat.cast_mul, mul_assoc]
        have h1 : 1 ≤ (N : ℝ) * ε ^ 2 := by
          calc
            1 = (1 / ε ^ 2) * ε ^ 2 := by field_simp
            _ ≤ (N : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hceil hεsq.le
        simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M)
      linarith

private theorem exists_isCoupling_sum_cutNorm_le_of_glue
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) (X : Multigraphon S Ω₃ μ₃)
    {π₁₂ : Measure (Ω₁ × Ω₂)} {π₂₃ : Measure (Ω₂ × Ω₃)}
    (hπ₁₂ : IsCoupling π₁₂ μ₁ μ₂) (hπ₂₃ : IsCoupling π₂₃ μ₂ μ₃)
    {γ : Measure (Ω₁ × Ω₂ × Ω₃)}
    (hleft : γ.map (Prod.map id Prod.fst) = π₁₂) (hright : γ.snd = π₂₃) :
    ∃ (π₁₃ : Measure (Ω₁ × Ω₃)) (hπ₁₃ : IsCoupling π₁₃ μ₁ μ₃),
      (∑ A : {A : Finset S // A.Nonempty},
          @cutNorm _ _ π₁₃ hπ₁₃.isFiniteMeasure (overlayDiff (U A) (X A) π₁₃)) ≤
        (∑ A : {A : Finset S // A.Nonempty},
          @cutNorm _ _ π₁₂ hπ₁₂.isFiniteMeasure (overlayDiff (U A) (W A) π₁₂)) +
        ∑ A : {A : Finset S // A.Nonempty},
          @cutNorm _ _ π₂₃ hπ₂₃.isFiniteMeasure (overlayDiff (W A) (X A) π₂₃) := by
  have := hπ₁₂.isProbabilityMeasure
  have := hπ₂₃.isProbabilityMeasure
  have : IsProbabilityMeasure (γ.map (Prod.map id Prod.fst)) :=
    hleft.symm ▸ hπ₁₂.isProbabilityMeasure
  have : IsProbabilityMeasure γ :=
    Measure.isProbabilityMeasure_of_map (measurable_id.prodMap measurable_fst).aemeasurable
  let π₁₃ : Measure (Ω₁ × Ω₃) := γ.map (Prod.map id Prod.snd)
  have hπ₁₃ : IsCoupling π₁₃ μ₁ μ₃ :=
    ⟨(Measure.fst_map_prodMap_id_snd hleft).trans hπ₁₂.fst_eq,
      (Measure.snd_map_prodMap_id_snd hright).trans hπ₂₃.snd_eq⟩
  have := hπ₁₃.isProbabilityMeasure
  have hmp12 : MeasurePreserving (fun p : Ω₁ × Ω₂ × Ω₃ ↦ (p.1, p.2.1)) γ π₁₂ :=
    ⟨measurable_id.prodMap measurable_fst, hleft⟩
  have hmp23 : MeasurePreserving (fun p : Ω₁ × Ω₂ × Ω₃ ↦ (p.2.1, p.2.2)) γ π₂₃ :=
    ⟨measurable_snd.fst.prodMk measurable_snd.snd, hright⟩
  have hmp13 : MeasurePreserving (fun p : Ω₁ × Ω₂ × Ω₃ ↦ (p.1, p.2.2)) γ π₁₃ :=
    ⟨measurable_id.prodMap measurable_snd, rfl⟩
  refine ⟨π₁₃, hπ₁₃, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  calc
    cutNorm π₁₃ (overlayDiff (U A) (X A) π₁₃) =
        cutNorm γ ((overlayDiff (U A) (X A) π₁₃).comap (fun p ↦ (p.1, p.2.2))
          (measurable_id.prodMap measurable_snd) γ) :=
      (cutNorm_comap hmp13 _).symm
    _ = cutNorm γ
        ((overlayDiff (U A) (W A) π₁₂).comap (fun p ↦ (p.1, p.2.1))
            (measurable_id.prodMap measurable_fst) γ +
          (overlayDiff (W A) (X A) π₂₃).comap (fun p ↦ (p.2.1, p.2.2))
            (measurable_snd.fst.prodMk measurable_snd.snd) γ) := by
      congr 1
      rw [comap_overlayDiff_prodMk (U A) (X A) π₁₃ measurable_fst measurable_snd.snd γ,
        comap_overlayDiff_prodMk (U A) (W A) π₁₂ measurable_fst measurable_snd.fst γ,
        comap_overlayDiff_prodMk (W A) (X A) π₂₃ measurable_snd.fst measurable_snd.snd γ]
      abel
    _ ≤ cutNorm γ
          ((overlayDiff (U A) (W A) π₁₂).comap (fun p ↦ (p.1, p.2.1))
            (measurable_id.prodMap measurable_fst) γ) +
        cutNorm γ ((overlayDiff (W A) (X A) π₂₃).comap (fun p ↦ (p.2.1, p.2.2))
          (measurable_snd.fst.prodMk measurable_snd.snd) γ) :=
      cutNorm_add_le γ _ _
    _ = cutNorm π₁₂ (overlayDiff (U A) (W A) π₁₂) +
        cutNorm π₂₃ (overlayDiff (W A) (X A) π₂₃) := by
      rw [cutNorm_comap hmp12, cutNorm_comap hmp23]

private theorem multigraphonCutDist_triangle_of_countable_middle [Countable Ω₂]
    [MeasurableSingletonClass Ω₂]
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) (X : Multigraphon S Ω₃ μ₃) :
    multigraphonCutDist U X ≤ multigraphonCutDist U W + multigraphonCutDist W X := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨π₁₂, hπ₁₂, h12⟩ :=
    exists_isCoupling_sum_cutNorm_lt U W (c := multigraphonCutDist U W + ε / 2)
      (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨π₂₃, hπ₂₃, h23⟩ :=
    exists_isCoupling_sum_cutNorm_lt W X (c := multigraphonCutDist W X + ε / 2)
      (lt_add_of_pos_right _ (half_pos hε))
  have := hπ₂₃.isFiniteMeasure
  obtain ⟨γ, hleft, hright⟩ :=
    Measure.exists_glue_of_countable_middle π₁₂ π₂₃
      (hπ₁₂.snd_eq.trans hπ₂₃.fst_eq.symm)
  obtain ⟨π₁₃, hπ₁₃, h13⟩ :=
    exists_isCoupling_sum_cutNorm_le_of_glue U W X hπ₁₂ hπ₂₃ hleft hright
  calc
    multigraphonCutDist U X ≤
        ∑ A, @cutNorm _ _ π₁₃ hπ₁₃.isFiniteMeasure (overlayDiff (U A) (X A) π₁₃) :=
      multigraphonCutDist_le U X hπ₁₃
    _ ≤ (∑ A, @cutNorm _ _ π₁₂ hπ₁₂.isFiniteMeasure (overlayDiff (U A) (W A) π₁₂)) +
        ∑ A, @cutNorm _ _ π₂₃ hπ₂₃.isFiniteMeasure (overlayDiff (W A) (X A) π₂₃) := h13
    _ ≤ multigraphonCutDist U W + multigraphonCutDist W X + ε := by linarith

private theorem multigraphonCutDist_triangle_of_constantOn_partition
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) (X : Multigraphon S Ω₃ μ₃)
    (P : Finpartition (Set.univ : Set Ω₂)) (hP : ∀ p ∈ P.parts, MeasurableSet p)
    (hconst : ∀ A (p q : P.parts) {x y : Ω₂}, x ∈ (p : Set Ω₂) → y ∈ (q : Set Ω₂) →
      W A x y = W A (P.indexedPartition.some p) (P.indexedPartition.some q)) :
    multigraphonCutDist U X ≤ multigraphonCutDist U W + multigraphonCutDist W X := by
  let _ : MeasurableSpace P.parts := ⊤
  have hindex : Measurable P.indexedPartition.index :=
    Finpartition.measurable_indexedPartition_index P hP
  have hmp : MeasurePreserving P.indexedPartition.index μ₂ (μ₂.map P.indexedPartition.index) :=
    ⟨hindex, rfl⟩
  have hfac : ∀ A x y x' y', P.indexedPartition.index x = P.indexedPartition.index x' →
      P.indexedPartition.index y = P.indexedPartition.index y' → W A x y = W A x' y' := by
    intro A x y x' y' hx hy
    rw [hconst A _ _ (P.indexedPartition.mem_index x) (P.indexedPartition.mem_index y),
      hconst A _ _ (P.indexedPartition.mem_index x') (P.indexedPartition.mem_index y'), hx, hy]
  choose b hb hmodel using fun A ↦
    exists_ofMatrix_eq_comap_of_factorsThrough (ν := μ₂.map P.indexedPartition.index)
      (W A) hmp.measurable (hfac A)
  let M : Multigraphon S P.parts (μ₂.map P.indexedPartition.index) :=
    Multigraphon.ofMatrix (μ₂.map P.indexedPartition.index) b hb
  have hW_eq : W = M.comap P.indexedPartition.index hmp.measurable μ₂ := by
    ext A x y
    simpa [M] using congrArg (fun G : Graphon Ω₂ μ₂ ↦ G x y) (hmodel A)
  have hUM : multigraphonCutDist U M ≤ multigraphonCutDist U W := by
    rw [hW_eq]
    exact multigraphonCutDist_le_comap_right U M hmp
  have hMX : multigraphonCutDist M X ≤ multigraphonCutDist W X := by
    rw [multigraphonCutDist_comm M X, multigraphonCutDist_comm W X, hW_eq]
    exact multigraphonCutDist_le_comap_right X M hmp
  calc
    multigraphonCutDist U X ≤ multigraphonCutDist U M + multigraphonCutDist M X :=
      multigraphonCutDist_triangle_of_countable_middle U M X
    _ ≤ multigraphonCutDist U W + multigraphonCutDist W X := by linarith

/-- **Triangle inequality for the joint multigraphon cut distance**, on arbitrary probability
carriers (with no standard-Borel or atomlessness assumption). -/
theorem multigraphonCutDist_triangle
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) (X : Multigraphon S Ω₃ μ₃) :
    multigraphonCutDist U X ≤ multigraphonCutDist U W + multigraphonCutDist W X := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℕ := Fintype.card {A : Finset S // A.Nonempty}
  have hη : 0 < ε / (2 * ((M : ℝ) + 1)) := by positivity
  obtain ⟨P, hP, _, happrox⟩ := exists_simul_weak_regularity μ₂ W hη
  let W' : Multigraphon S Ω₂ μ₂ := ⟨fun A ↦ stepGraphonAvg (μ := μ₂) P hP (W A)⟩
  have htri : multigraphonCutDist U X ≤ multigraphonCutDist U W' + multigraphonCutDist W' X := by
    apply multigraphonCutDist_triangle_of_constantOn_partition U W' X P hP
    intro A p q x y hx hy
    change stepGraphonAvg (μ := μ₂) P hP (W A) x y =
      stepGraphonAvg (μ := μ₂) P hP (W A) (P.indexedPartition.some p) (P.indexedPartition.some q)
    rw [stepGraphonAvg_apply P hP (W A) hx hy,
      stepGraphonAvg_apply P hP (W A) (P.indexedPartition.some_mem p)
        (P.indexedPartition.some_mem q)]
  have hsum :
      (∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₂ ((W A).toSymmKernel - (W' A).toSymmKernel)) ≤ ε / 2 := by
    calc
      (∑ A : {A : Finset S // A.Nonempty},
          cutNorm μ₂ ((W A).toSymmKernel - (W' A).toSymmKernel))
          ≤ ∑ _A : {A : Finset S // A.Nonempty}, ε / (2 * ((M : ℝ) + 1)) :=
        Finset.sum_le_sum fun A _ ↦ happrox A
      _ = (M : ℝ) * (ε / (2 * ((M : ℝ) + 1))) := by simp [M]
      _ ≤ ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := by
        gcongr
        linarith
      _ = ε / 2 := by
        have hpos : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  have hleft := abs_multigraphonCutDist_sub_right_le_sum_cutNorm U W' W
  have hright := abs_multigraphonCutDist_sub_left_le_sum_cutNorm W' W X
  have hrev :
      (∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₂ ((W' A).toSymmKernel - (W A).toSymmKernel)) =
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ₂ ((W A).toSymmKernel - (W' A).toSymmKernel) :=
    Finset.sum_congr rfl fun A _ ↦ cutNorm_sub_rev _ _ _
  rw [hrev] at hleft hright
  have hl := (le_abs_self (multigraphonCutDist U W' - multigraphonCutDist U W)).trans hleft
  have hr := (le_abs_self (multigraphonCutDist W' X - multigraphonCutDist W X)).trans hright
  linarith

/-- Two multigraphons at joint cut distance zero have the same joint cut distance to every
multigraphon (left congruence). -/
theorem multigraphonCutDist_congr_left {U : Multigraphon S Ω₁ μ₁} {U' : Multigraphon S Ω₂ μ₂}
    (h : multigraphonCutDist U U' = 0) (W : Multigraphon S Ω₃ μ₃) :
    multigraphonCutDist U W = multigraphonCutDist U' W := by
  refine le_antisymm ?_ ?_
  · simpa [h] using multigraphonCutDist_triangle U U' W
  · simpa [multigraphonCutDist_comm U' U, h] using multigraphonCutDist_triangle U' U W

/-- Two multigraphons at joint cut distance zero have the same joint cut distance from every
multigraphon (right congruence). -/
theorem multigraphonCutDist_congr_right {W : Multigraphon S Ω₂ μ₂} {W' : Multigraphon S Ω₃ μ₃}
    (h : multigraphonCutDist W W' = 0) (U : Multigraphon S Ω₁ μ₁) :
    multigraphonCutDist U W = multigraphonCutDist U W' := by
  rw [multigraphonCutDist_comm U W, multigraphonCutDist_comm U W',
    multigraphonCutDist_congr_left h U]

/-- **Measure-preserving invariance (right)**: reading the right multigraphon along a
measure-preserving map leaves `multigraphonCutDist` unchanged. -/
theorem multigraphonCutDist_comap_right
    {Ω₂' : Type*} [MeasurableSpace Ω₂'] {μ₂' : Measure Ω₂'} [IsProbabilityMeasure μ₂']
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) {f : Ω₂' → Ω₂}
    (hf : MeasurePreserving f μ₂' μ₂) :
    multigraphonCutDist U (W.comap f hf.measurable μ₂') = multigraphonCutDist U W := by
  refine le_antisymm ?_ (multigraphonCutDist_le_comap_right U W hf)
  have hzero : multigraphonCutDist W (W.comap f hf.measurable μ₂') = 0 := by
    rw [multigraphonCutDist_comm]
    exact multigraphonCutDist_comap_eq_zero W hf
  calc
    multigraphonCutDist U (W.comap f hf.measurable μ₂')
        ≤ multigraphonCutDist U W + multigraphonCutDist W (W.comap f hf.measurable μ₂') :=
      multigraphonCutDist_triangle U W _
    _ = multigraphonCutDist U W := by rw [hzero, add_zero]

/-- **Measure-preserving invariance (left)**: reading the left multigraphon along a
measure-preserving map leaves `multigraphonCutDist` unchanged. -/
theorem multigraphonCutDist_comap_left
    {Ω₁' : Type*} [MeasurableSpace Ω₁'] {μ₁' : Measure Ω₁'} [IsProbabilityMeasure μ₁']
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) {f : Ω₁' → Ω₁}
    (hf : MeasurePreserving f μ₁' μ₁) :
    multigraphonCutDist (U.comap f hf.measurable μ₁') W = multigraphonCutDist U W := by
  rw [multigraphonCutDist_comm, multigraphonCutDist_comap_right W U hf, multigraphonCutDist_comm]

/-- **Well-definedness of pullbacks of a multigraphon**: any two measure-preserving maps `θ₁`, `θ₂`
into `(Ω₁, μ₁)` pull back a multigraphon `W` to representatives at joint cut distance zero. -/
theorem multigraphonCutDist_comap_comap_eq_zero
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    (W : Multigraphon S Ω₁ μ₁) {θ₁ : Ω' → Ω₁} {θ₂ : Ω'' → Ω₁}
    (hθ₁ : MeasurePreserving θ₁ μ' μ₁) (hθ₂ : MeasurePreserving θ₂ μ'' μ₁) :
    multigraphonCutDist (W.comap θ₁ hθ₁.measurable μ') (W.comap θ₂ hθ₂.measurable μ'') = 0 := by
  rw [multigraphonCutDist_comap_left W _ hθ₁, multigraphonCutDist_comap_right W W hθ₂,
    multigraphonCutDist_self]

/-- **Well-definedness of pullbacks of a single graphon**: any two measure-preserving maps into
`(Ω₁, μ₁)` pull back a graphon `W₀` to representatives at cut distance zero. -/
theorem cutDist_comap_comap_eq_zero
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    (W₀ : Graphon Ω₁ μ₁) {θ₁ : Ω' → Ω₁} {θ₂ : Ω'' → Ω₁}
    (hθ₁ : MeasurePreserving θ₁ μ' μ₁) (hθ₂ : MeasurePreserving θ₂ μ'' μ₁) :
    cutDist (W₀.comap θ₁ hθ₁.measurable μ') (W₀.comap θ₂ hθ₂.measurable μ'') = 0 := by
  rw [cutDist_comap_right _ _ hθ₂, cutDist_comm, cutDist_comap_right _ _ hθ₁, cutDist_self]

/-! ### 5. Pullback map form of `multigraphonCutDist` -/

private def multigraphonPullbackCutNorms
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) : Set ℝ :=
  {r | ∃ (f : I → Ω₁) (g : I → Ω₂) (hf : MeasurePreserving f volume μ₁)
      (hg : MeasurePreserving g volume μ₂),
    (∑ A : {A : Finset S // A.Nonempty},
      cutNorm volume ((U A).toSymmKernel.comap f hf.measurable volume -
        (W A).toSymmKernel.comap g hg.measurable volume)) = r}

private theorem bddBelow_multigraphonPullbackCutNorms
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    BddBelow (multigraphonPullbackCutNorms U W) :=
  ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ cutNorm_nonneg volume _⟩

private theorem multigraphonPullbackCutNorms_nonempty
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂]
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    (multigraphonPullbackCutNorms U W).Nonempty := by
  obtain ⟨f, hf⟩ := Measure.exists_measurePreserving_from_unitInterval μ₁
  obtain ⟨g, hg⟩ := Measure.exists_measurePreserving_from_unitInterval μ₂
  exact ⟨_, f, g, hf, hg, rfl⟩

/-- The **pullback (map) form** of the joint multigraphon cut distance: the infimum over pairs of
measure-preserving maps `f : I → Ω₁`, `g : I → Ω₂` of the summed cut norms of the pulled-back
layer differences. -/
def multigraphonCutDistPullback (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) : ℝ :=
  sInf (multigraphonPullbackCutNorms U W)

/-- The defining infimum of `multigraphonCutDistPullback`. -/
theorem multigraphonCutDistPullback_def (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDistPullback U W =
      sInf {r | ∃ (f : I → Ω₁) (g : I → Ω₂) (hf : MeasurePreserving f volume μ₁)
          (hg : MeasurePreserving g volume μ₂),
        (∑ A : {A : Finset S // A.Nonempty},
          cutNorm volume ((U A).toSymmKernel.comap f hf.measurable volume -
            (W A).toSymmKernel.comap g hg.measurable volume)) = r} := by
  rw [multigraphonCutDistPullback, multigraphonPullbackCutNorms]

/-- Over standard Borel probability carriers (atoms allowed), the coupling form and pullback map
form of the joint multigraphon cut distance coincide. -/
theorem multigraphonCutDist_eq_pullback [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂]
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂) :
    multigraphonCutDist U W = multigraphonCutDistPullback U W := by
  apply le_antisymm
  · refine le_csInf (multigraphonPullbackCutNorms_nonempty U W) ?_
    rintro _ ⟨f, g, hf, hg, rfl⟩
    exact multigraphonCutDist_le_sum_cutNorm_sub_of_measurePreserving U W hf hg
  · refine le_multigraphonCutDist U W fun π hπ ↦ ?_
    have := hπ.isProbabilityMeasure
    obtain ⟨h, hh⟩ := Measure.exists_measurePreserving_from_unitInterval π
    have hf : MeasurePreserving (fun t ↦ (h t).1) volume μ₁ := hπ.measurePreserving_fst.comp hh
    have hg : MeasurePreserving (fun t ↦ (h t).2) volume μ₂ := hπ.measurePreserving_snd.comp hh
    refine (csInf_le (bddBelow_multigraphonPullbackCutNorms U W) ⟨_, _, hf, hg, rfl⟩).trans_eq ?_
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    exact (cutNorm_overlayDiff_map_prodMk (U A) (W A) hf.measurable hg.measurable hh).symm

end CutDistBasic

/-! ### 6. Pseudometric space, quotient `MultigraphonSpace`, and canonical unit-interval models -/

section QuotientSpace

section PseudoMetric

variable {S : Type*} [Fintype S]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The joint coupling cut distance equips strict multigraphons on any fixed probability carrier
with a `PseudoMetricSpace` structure. -/
instance Multigraphon.instPseudoMetricSpace : PseudoMetricSpace (Multigraphon S Ω μ) where
  dist := multigraphonCutDist
  dist_self := multigraphonCutDist_self
  dist_comm := multigraphonCutDist_comm
  dist_triangle := multigraphonCutDist_triangle

@[simp]
theorem Multigraphon.dist_eq_multigraphonCutDist (U W : Multigraphon S Ω μ) :
    dist U W = multigraphonCutDist U W := by
  rfl

end PseudoMetric

/-- The fixed-carrier **multigraphon space**: `S`-indexed multigraphons modulo vanishing joint
cut distance. -/
abbrev MultigraphonSpace (S : Type*) [Fintype S] (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Type _ :=
  SeparationQuotient (Multigraphon S Ω μ)

/-- The canonical multigraphon space on the unit interval `(I, volume)`. -/
abbrev MultigraphonSpaceI (S : Type*) [Fintype S] : Type _ :=
  MultigraphonSpace S I (volume : Measure I)

variable {S : Type*} [Fintype S]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

@[simp]
theorem dist_multigraphonSpace_mk_mk (U W : Multigraphon S Ω μ) :
    dist (SeparationQuotient.mk U) (SeparationQuotient.mk W) = multigraphonCutDist U W :=
  (SeparationQuotient.dist_mk U W).trans (Multigraphon.dist_eq_multigraphonCutDist U W)

@[simp high]
theorem multigraphonSpace_mk_eq_mk_iff (U W : Multigraphon S Ω μ) :
    SeparationQuotient.mk U = SeparationQuotient.mk W ↔ multigraphonCutDist U W = 0 := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, Multigraphon.dist_eq_multigraphonCutDist]

/-- Multigraphon space carries the Borel `σ`-algebra of its cut-distance metric. -/
instance MultigraphonSpace.instMeasurableSpace : MeasurableSpace (MultigraphonSpace S Ω μ) :=
  borel _

/-- The measurable space on `MultigraphonSpace` is its Borel `σ`-algebra. -/
instance MultigraphonSpace.instBorelSpace : BorelSpace (MultigraphonSpace S Ω μ) := ⟨rfl⟩

/-- The marginal layer projection `MultigraphonSpace S Ω μ → GraphonSpace Ω μ` sending a
multigraphon class to the class of its `A`-component graphon. -/
def multigraphonSpaceLayer (A : {A : Finset S // A.Nonempty}) :
    MultigraphonSpace S Ω μ → GraphonSpace Ω μ :=
  SeparationQuotient.lift (fun W : Multigraphon S Ω μ ↦ SeparationQuotient.mk (W A))
    fun U W h ↦ by
      rw [Metric.inseparable_iff, Multigraphon.dist_eq_multigraphonCutDist] at h
      rw [graphonSpace_mk_eq_mk_iff]
      exact le_antisymm ((cutDist_le_multigraphonCutDist U W A).trans_eq h) (cutDist_nonneg _ _)

/-- The defining equation of `multigraphonSpaceLayer`. -/
theorem multigraphonSpaceLayer_def (A : {A : Finset S // A.Nonempty}) :
    multigraphonSpaceLayer (Ω := Ω) (μ := μ) A =
      SeparationQuotient.lift (fun W : Multigraphon S Ω μ ↦ SeparationQuotient.mk (W A))
        (fun U W h ↦ by
          rw [Metric.inseparable_iff, Multigraphon.dist_eq_multigraphonCutDist] at h
          rw [graphonSpace_mk_eq_mk_iff]
          exact le_antisymm ((cutDist_le_multigraphonCutDist U W A).trans_eq h)
            (cutDist_nonneg _ _)) := by
  rfl

@[simp, grind =]
theorem multigraphonSpaceLayer_mk (A : {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multigraphonSpaceLayer A (SeparationQuotient.mk W) = SeparationQuotient.mk (W A) := by
  rw [multigraphonSpaceLayer_def, SeparationQuotient.lift_mk]

/-- Every marginal layer projection `multigraphonSpaceLayer A` is `1`-Lipschitz. -/
theorem lipschitzWith_multigraphonSpaceLayer (A : {A : Finset S // A.Nonempty}) :
    LipschitzWith 1 (multigraphonSpaceLayer (S := S) (Ω := Ω) (μ := μ) A) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk y
  simp only [multigraphonSpaceLayer_mk, dist_graphonSpace_mk_mk, dist_multigraphonSpace_mk_mk,
    NNReal.coe_one, one_mul]
  exact cutDist_le_multigraphonCutDist U W A

/-- Every marginal layer projection `multigraphonSpaceLayer A` is continuous. -/
theorem continuous_multigraphonSpaceLayer (A : {A : Finset S // A.Nonempty}) :
    Continuous (multigraphonSpaceLayer (S := S) (Ω := Ω) (μ := μ) A) :=
  (lipschitzWith_multigraphonSpaceLayer A).continuous

/-! #### Standard-Borel and unit-interval models for arbitrary carriers -/

omit [Fintype S] in
/-- Every `S`-indexed multigraphon on an arbitrary probability carrier `(Ω, μ)` with `[Finite S]`
is the pullback of a multigraphon on the standard Borel Cantor space `(ℕ → Bool, μ.map q)` along a
single measurable map `q : Ω → ℕ → Bool`. -/
theorem Multigraphon.exists_comap_natBool [Finite S] (W : Multigraphon S Ω μ) :
    ∃ (q : Ω → ℕ → Bool) (hq : Measurable q)
      (V : Multigraphon S (ℕ → Bool) (μ.map q)),
      V.comap q hq μ = W := by
  cases nonempty_fintype S
  let f : Ω × Ω → ({A : Finset S // A.Nonempty} → ℝ) := fun p A ↦ W A p.1 p.2
  have hf : Measurable f := Measurable.of_eval fun A ↦ (W A).measurable
  obtain ⟨q, g, hq, hg, hfg⟩ := hf.exists_eq_measurable_comp_prodMap_self
  have hgq : ∀ (A : {A : Finset S // A.Nonempty}) (x y : Ω), g (q x, q y) A = W A x y :=
    fun A x y ↦ congrFun (congrFun hfg (x, y)).symm A
  let V : Multigraphon S (ℕ → Bool) (μ.map q) :=
    ⟨fun A ↦ Graphon.clampSymm (μ.map q) (fun a b ↦ g (a, b) A)
      ((measurable_pi_apply A).comp hg)⟩
  refine ⟨q, hq, V, Multigraphon.ext_apply fun A x y ↦ ?_⟩
  simp only [Multigraphon.comap_apply, Graphon.comap_apply, V, Multigraphon.coe_mk]
  calc
    Graphon.clampSymm (μ.map q) (fun a b ↦ g (a, b) A) ((measurable_pi_apply A).comp hg)
        (q x) (q y)
      = g (q x, q y) A :=
        Graphon.clampSymm_apply_of_symm_of_mem (μ.map q) (fun a b ↦ g (a, b) A)
          ((measurable_pi_apply A).comp hg)
          (by rw [hgq, hgq, (W A).symm]) (by rw [hgq]; exact (W A).mem_Icc x y)
    _ = W A x y := hgq A x y

/-- The `(I, volume)` representative of a multigraphon on a standard Borel probability carrier
`(α, ν)`, obtained by pulling back along a measure-preserving map `I → α`. -/
def multigraphonUnitIntervalModel {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (V : Multigraphon S α ν) :
    Multigraphon S I (volume : Measure I) :=
  V.comap (Measure.exists_measurePreserving_from_unitInterval ν).choose
    (Measure.exists_measurePreserving_from_unitInterval ν).choose_spec.measurable volume

@[simp]
theorem multigraphonCutDist_unitIntervalModel {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (U : Multigraphon S Ω μ) (V : Multigraphon S α ν) :
    multigraphonCutDist U (multigraphonUnitIntervalModel ν V) = multigraphonCutDist U V :=
  multigraphonCutDist_comap_right U V
    (Measure.exists_measurePreserving_from_unitInterval ν).choose_spec

/-- Every `S`-indexed multigraphon on an arbitrary probability carrier is at joint cut distance
zero from a multigraphon on the unit interval `(I, volume)`. -/
theorem exists_multigraphon_unitInterval_cutDist_eq_zero (W : Multigraphon S Ω μ) :
    ∃ V : Multigraphon S I (volume : Measure I), multigraphonCutDist W V = 0 := by
  obtain ⟨q, hq, V, hV⟩ := W.exists_comap_natBool
  have hVW : multigraphonCutDist V W = 0 := by
    have h := multigraphonCutDist_comap_right V V (f := q) ⟨hq, rfl⟩
    rwa [hV, multigraphonCutDist_self] at h
  refine ⟨multigraphonUnitIntervalModel (μ.map q) V,
    le_antisymm ?_ (multigraphonCutDist_nonneg _ _)⟩
  calc
    multigraphonCutDist W (multigraphonUnitIntervalModel (μ.map q) V)
        ≤ multigraphonCutDist W V +
          multigraphonCutDist V (multigraphonUnitIntervalModel (μ.map q) V) :=
      multigraphonCutDist_triangle _ _ _
    _ = 0 := by
      rw [multigraphonCutDist_unitIntervalModel, multigraphonCutDist_self,
        multigraphonCutDist_comm, hVW, add_zero]

/-- A chosen unit-interval representative of a multigraphon on an arbitrary probability
carrier. -/
def Multigraphon.unitIntervalRepr (W : Multigraphon S Ω μ) :
    Multigraphon S I (volume : Measure I) :=
  (exists_multigraphon_unitInterval_cutDist_eq_zero W).choose

/-- The unit-interval representative is at joint cut distance zero from the original
multigraphon. -/
theorem Multigraphon.multigraphonCutDist_unitIntervalRepr (W : Multigraphon S Ω μ) :
    multigraphonCutDist W W.unitIntervalRepr = 0 :=
  (exists_multigraphon_unitInterval_cutDist_eq_zero W).choose_spec

@[simp]
theorem Multigraphon.multigraphonCutDist_unitIntervalRepr_left
    (W : Multigraphon S Ω μ) (X : Multigraphon S Ω' μ') :
    multigraphonCutDist W.unitIntervalRepr X = multigraphonCutDist W X :=
  (multigraphonCutDist_congr_left W.multigraphonCutDist_unitIntervalRepr X).symm

@[simp]
theorem Multigraphon.multigraphonCutDist_unitIntervalRepr_right
    (X : Multigraphon S Ω' μ') (W : Multigraphon S Ω μ) :
    multigraphonCutDist X W.unitIntervalRepr = multigraphonCutDist X W :=
  (multigraphonCutDist_congr_right W.multigraphonCutDist_unitIntervalRepr X).symm

/-- Taking unit-interval representatives is an isometry for the joint cut-distance pseudometrics. -/
theorem Multigraphon.isometry_unitIntervalRepr :
    Isometry (Multigraphon.unitIntervalRepr (S := S) (μ := μ)) :=
  Isometry.of_dist_eq fun U W ↦ by
    simp only [dist_eq_multigraphonCutDist, multigraphonCutDist_unitIntervalRepr_left,
      multigraphonCutDist_unitIntervalRepr_right]

/-- Isometric embedding of `MultigraphonSpace S Ω μ` into `MultigraphonSpaceI S`. -/
def toMultigraphonSpaceI : MultigraphonSpace S Ω μ → MultigraphonSpaceI S :=
  SeparationQuotient.map Multigraphon.unitIntervalRepr

@[simp]
theorem toMultigraphonSpaceI_mk (W : Multigraphon S Ω μ) :
    toMultigraphonSpaceI (SeparationQuotient.mk W) = SeparationQuotient.mk W.unitIntervalRepr :=
  SeparationQuotient.map_mk Multigraphon.isometry_unitIntervalRepr.uniformContinuous W

/-- `toMultigraphonSpaceI` is an isometry. -/
theorem isometry_toMultigraphonSpaceI :
    Isometry (toMultigraphonSpaceI (S := S) (Ω := Ω) (μ := μ)) :=
  Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk y
    simp only [toMultigraphonSpaceI_mk, dist_multigraphonSpace_mk_mk,
      Multigraphon.multigraphonCutDist_unitIntervalRepr_left,
      Multigraphon.multigraphonCutDist_unitIntervalRepr_right]

@[simp]
theorem toMultigraphonSpaceI_eq_self (x : MultigraphonSpaceI S) :
    toMultigraphonSpaceI x = x := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  simp

end QuotientSpace

/-! ### 7. Nontrivial witnesses: joint cut distance vs marginal layer classes -/

section Witnesses

private def diag0Matrix : Fin 2 → Fin 2 → Set.Icc (0 : ℝ) 1 :=
  fun i j ↦ if i = 0 ∧ j = 0 then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, by norm_num⟩

private def diag1Matrix : Fin 2 → Fin 2 → Set.Icc (0 : ℝ) 1 :=
  fun i j ↦ if i = 1 ∧ j = 1 then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, by norm_num⟩

private theorem diag0Matrix_symm (i j : Fin 2) : diag0Matrix i j = diag0Matrix j i := by
  simp only [diag0Matrix, and_comm]

private theorem diag1Matrix_symm (i j : Fin 2) : diag1Matrix i j = diag1Matrix j i := by
  simp only [diag1Matrix, and_comm]

/-- **Joint cut distance strictly refines marginal layer classes**: on `S = Fin 2`, there exist
two unit-interval multigraphons `U, W` whose marginal `GraphonSpaceI` classes agree on every
nonempty subset `A ⊆ Fin 2` (in fact `cutDist (U A) (W A) = 0` for all `A`), yet
`0 < multigraphonCutDist U W`. -/
theorem exists_same_layer_classes_and_multigraphonCutDist_pos :
    ∃ U W : Multigraphon (Fin 2) I (volume : Measure I),
      (∀ A : {A : Finset (Fin 2) // A.Nonempty},
        (SeparationQuotient.mk (U A) : GraphonSpaceI) = SeparationQuotient.mk (W A)) ∧
      0 < multigraphonCutDist U W := by
  let ν : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
  have hν_sing : ∀ i : Fin 2, ν {i} = 1 / 2 := fun i ↦ by
    simp [ν, ProbabilityTheory.uniformOn_univ]
  have hν_real : ∀ i : Fin 2, ν.real {i} = 1 / 2 := fun i ↦ by
    rw [measureReal_def, hν_sing]
    norm_num
  let A0 : {A : Finset (Fin 2) // A.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
  let A1 : {A : Finset (Fin 2) // A.Nonempty} := ⟨{1}, Finset.singleton_nonempty 1⟩
  let g0 : Graphon (Fin 2) ν := Graphon.ofMatrix ν diag0Matrix diag0Matrix_symm
  let g1 : Graphon (Fin 2) ν := Graphon.ofMatrix ν diag1Matrix diag1Matrix_symm
  let gZero : Graphon (Fin 2) ν := Graphon.const ν 0
  let U₀ : Multigraphon (Fin 2) (Fin 2) ν :=
    ⟨fun A ↦ if A = A0 ∨ A = A1 then g0 else gZero⟩
  let W₀ : Multigraphon (Fin 2) (Fin 2) ν :=
    ⟨fun A ↦ if A = A0 then g0 else if A = A1 then g1 else gZero⟩
  let swap : Fin 2 → Fin 2 := fun i ↦ 1 - i
  have hswap_mp : MeasurePreserving swap ν ν := by
    refine ⟨measurable_of_finite swap, ?_⟩
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [Measure.map_apply (measurable_of_finite swap) (measurableSet_singleton i)]
    have hpre : swap ⁻¹' {i} = {1 - i} := by
      ext j
      fin_cases i <;> fin_cases j <;> simp [swap]
    rw [hpre, hν_sing, hν_sing]
  have hg01 : cutDist g0 g1 = 0 := by
    refine le_antisymm ?_ (cutDist_nonneg _ _)
    have heq : g1 = g0.comap swap hswap_mp.measurable ν := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g0, g1, diag0Matrix, diag1Matrix, swap]
    rw [heq, cutDist_comap_right _ _ hswap_mp, cutDist_self]
  have hpos₀ : (1 / 8 : ℝ) ≤ multigraphonCutDist U₀ W₀ := by
    refine le_multigraphonCutDist U₀ W₀ fun π hπ ↦ ?_
    have := hπ.isProbabilityMeasure
    have hA0_ne_A1 : A0 ≠ A1 := by
      intro h
      have h0 : (0 : Fin 2) ∈ A0.1 := Finset.mem_singleton_self 0
      rw [h] at h0
      simp [A1] at h0
    have hpair_le :
        cutNorm π (overlayDiff (U₀ A0) (W₀ A0) π) +
          cutNorm π (overlayDiff (U₀ A1) (W₀ A1) π) ≤
        ∑ A : {A : Finset (Fin 2) // A.Nonempty},
          cutNorm π (overlayDiff (U₀ A) (W₀ A) π) := by
      have hsub : ({A0, A1} : Finset {A : Finset (Fin 2) // A.Nonempty}) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc
        cutNorm π (overlayDiff (U₀ A0) (W₀ A0) π) +
            cutNorm π (overlayDiff (U₀ A1) (W₀ A1) π)
          = ∑ A ∈ ({A0, A1} : Finset _), cutNorm π (overlayDiff (U₀ A) (W₀ A) π) := by
            rw [Finset.sum_pair hA0_ne_A1]
        _ ≤ ∑ A : {A : Finset (Fin 2) // A.Nonempty},
              cutNorm π (overlayDiff (U₀ A) (W₀ A) π) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ cutNorm_nonneg π _
    let p : ℝ := π.real {(0, 0)}
    let q : ℝ := π.real {(0, 1)}
    have hpq : p + q = 1 / 2 := by
      have hdisj : Disjoint ({(0, 0)} : Set (Fin 2 × Fin 2)) {(0, 1)} := by simp
      have hunion : ({(0, 0)} : Set (Fin 2 × Fin 2)) ∪ {(0, 1)} = Prod.fst ⁻¹' {0} := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp
      calc
        p + q = π.real ({(0, 0)} ∪ {(0, 1)}) :=
          (measureReal_union hdisj (measurableSet_singleton _)).symm
        _ = π.real (Prod.fst ⁻¹' {0}) := by rw [hunion]
        _ = ν.real {0} := by
          rw [← hπ.fst_eq, Measure.fst,
            map_measureReal_apply measurable_fst (measurableSet_singleton 0)]
        _ = 1 / 2 := hν_real 0
    have hq2 : q ^ 2 ≤ cutNorm π (overlayDiff (U₀ A0) (W₀ A0) π) := by
      have hrect := abs_rectIntegral_le_cutNorm π (overlayDiff (U₀ A0) (W₀ A0) π)
        {((0 : Fin 2), (1 : Fin 2))} {((0 : Fin 2), (1 : Fin 2))}
      have heval : (overlayDiff (U₀ A0) (W₀ A0) π).rectIntegral π {(0, 1)} {(0, 1)} = q ^ 2 := by
        rw [SymmKernel.rectIntegral_def, Set.singleton_prod_singleton, integral_singleton]
        have hval : overlayDiff (U₀ A0) (W₀ A0) π (0, 1) (0, 1) = 1 := by
          simp [U₀, W₀, g0, diag0Matrix]
        rw [hval, smul_eq_mul, mul_one, measureReal_def, ← Set.singleton_prod_singleton,
          Measure.prod_prod, ENNReal.toReal_mul, sq]
        rfl
      rw [heval, abs_of_nonneg (sq_nonneg q)] at hrect
      exact hrect
    have hp2 : p ^ 2 ≤ cutNorm π (overlayDiff (U₀ A1) (W₀ A1) π) := by
      have hrect := abs_rectIntegral_le_cutNorm π (overlayDiff (U₀ A1) (W₀ A1) π)
        {((0 : Fin 2), (0 : Fin 2))} {((0 : Fin 2), (0 : Fin 2))}
      have heval : (overlayDiff (U₀ A1) (W₀ A1) π).rectIntegral π {(0, 0)} {(0, 0)} = p ^ 2 := by
        rw [SymmKernel.rectIntegral_def, Set.singleton_prod_singleton, integral_singleton]
        have hval : overlayDiff (U₀ A1) (W₀ A1) π (0, 0) (0, 0) = 1 := by
          simp [U₀, W₀, hA0_ne_A1.symm, g0, g1, diag0Matrix, diag1Matrix]
        rw [hval, smul_eq_mul, mul_one, measureReal_def, ← Set.singleton_prod_singleton,
          Measure.prod_prod, ENNReal.toReal_mul, sq]
        rfl
      rw [heval, abs_of_nonneg (sq_nonneg p)] at hrect
      exact hrect
    have hsq : (1 / 8 : ℝ) ≤ p ^ 2 + q ^ 2 := by
      nlinarith [sq_nonneg (p - q)]
    linarith
  refine ⟨multigraphonUnitIntervalModel ν U₀, multigraphonUnitIntervalModel ν W₀, ?_, ?_⟩
  · intro A
    rw [graphonSpace_mk_eq_mk_iff]
    have hmp := (Measure.exists_measurePreserving_from_unitInterval ν).choose_spec
    change cutDist ((U₀ A).comap _ hmp.measurable volume)
      ((W₀ A).comap _ hmp.measurable volume) = 0
    rw [cutDist_comap_right _ _ hmp, cutDist_comm, cutDist_comap_right _ _ hmp, cutDist_comm]
    by_cases hA0 : A = A0
    · subst hA0
      simp [U₀, W₀]
    · by_cases hA1 : A = A1
      · subst hA1
        simpa [U₀, W₀, hA0] using hg01
      · simp [U₀, W₀, hA0, hA1]
  · rw [multigraphonCutDist_unitIntervalModel, multigraphonCutDist_comm,
      multigraphonCutDist_unitIntervalModel, multigraphonCutDist_comm]
    linarith

end Witnesses

end PaperLib.DenseGraphLimits
