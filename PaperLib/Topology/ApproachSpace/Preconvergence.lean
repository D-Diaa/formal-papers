module

public import PaperLib.Topology.UniformSpace.AdherenceDuality
public import PaperLib.Topology.UniformSpace.LimitModification
public import Mathlib.Basic.ENNReal.Operations

/-!
# Preconvergence, Convergence, Pre-Approach, and Approach Spaces

This module develops the foundational theory of preconvergence approach spaces, convergence
approach spaces, pseudo-approach spaces, pre-approach spaces, approach spaces, and
non-Archimedean approach spaces (`PreconvergenceApproachSpace` and its `Prop` mixins), together
with contractions (`PreconvergenceApproachSpace.IsContraction`,
`PreconvergenceApproachSpace.Contraction`), initial structures
(`PreconvergenceApproachSpace.induced`), the canonical extended-real approach space
`instPreconvergenceApproachSpaceENNReal`, the $\mathbf{Conv}$-coreflection
(`PreconvergenceApproachSpace.coreflection`) and $\mathbf{Conv}$-reflection
(`PreconvergenceApproachSpace.reflection`), and the concrete embedding of filter convergence spaces
(`PreconvergenceApproachSpace.ofLimitOp`).

## Main declarations

- `Set.grill`, `Set.Meshes`, `Set.reduction`: set-family grill, meshing relation, and
  hyperspace reduction operator, with bridges to `Filter.grill`.
- `PreconvergenceApproachSpace`, `PreconvergenceApproachSpace.IsPrecentered`,
  `PreconvergenceApproachSpace.IsCentered`, `PreconvergenceApproachSpace.IsFiniteDepth`,
  `PreconvergenceApproachSpace.IsPseudoApproach`, `PreconvergenceApproachSpace.IsPreApproach`,
  `PreconvergenceApproachSpace.IsApproach`, `PreconvergenceApproachSpace.IsNonArchimedean`:
  axiomatic approach-theoretic hierarchy valued in `ℝ≥0∞`.
- `PreconvergenceApproachSpace.IsContraction`, `PreconvergenceApproachSpace.Contraction`,
  `PreconvergenceApproachSpace.induced`: contractions, bundled contraction maps, and initial
  approach structures.
- `PreconvergenceApproachSpace.coreflection`, `PreconvergenceApproachSpace.reflection`,
  `PreconvergenceApproachSpace.ofLimitOp`: coreflector and reflector into filter convergence
  operators and full embedding of Kent convergence spaces.
- `PreconvergenceApproachSpace.instPreconvergenceApproachSpaceENNReal`,
  `PreconvergenceApproachSpace.instIsApproachENNReal`: canonical approach structure on `[0, ∞]`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

section SetFamilies

namespace Set

variable {X : Type*}

/-- The grill
$\mathcal{A}^\# = \{B \subseteq X \mid \forall A \in \mathcal{A},\ (B \cap A).\mathrm{Nonempty}\}$
of an arbitrary family $\mathcal{A} \subseteq \mathcal{P}(X)$. -/
def grill (A : Set (Set X)) : Set (Set X) :=
  {B : Set X | ∀ a ∈ A, (B ∩ a).Nonempty}

/-- Definitional unfolding of `Set.grill`. -/
lemma grill_def (A : Set (Set X)) :
    grill A = {B : Set X | ∀ a ∈ A, (B ∩ a).Nonempty} :=
  rfl

/-- Membership characterization for `Set.grill`. -/
@[simp, grind =]
lemma mem_grill_iff {A : Set (Set X)} {B : Set X} :
    B ∈ grill A ↔ ∀ a ∈ A, (B ∩ a).Nonempty :=
  Iff.rfl

/-- For a filter `F : Filter X`, `Set.grill F.sets` coincides with `Filter.grill F`. -/
@[simp]
lemma grill_filter_sets (F : Filter X) : grill F.sets = F.grill := by
  ext B
  simp only [mem_grill_iff, Filter.mem_grill_iff, Filter.mem_sets]
  exact forall₂_congr fun a _ ↦ Set.inter_comm B a ▸ Iff.rfl

/-- Antitonicity of `Set.grill` with respect to family inclusion:
if $\mathcal{A} \subseteq \mathcal{B}$, then $\mathcal{B}^\# \subseteq \mathcal{A}^\#$. -/
lemma grill_antitone {A B : Set (Set X)} (hAB : A ⊆ B) : grill B ⊆ grill A :=
  fun _ hC a ha ↦ hC a (hAB ha)

/-- Upward set-inclusion closure of `Set.grill`. -/
lemma grill_mono_set {F : Set (Set X)} {A B : Set X}
    (hAB : A ⊆ B) (hA : A ∈ grill F) : B ∈ grill F :=
  fun s hs ↦ (hA s hs).mono (Set.inter_subset_inter_left s hAB)

/-- Grill of a union of set families equals the intersection of their grills. -/
@[simp]
lemma grill_sUnion (S : Set (Set (Set X))) :
    grill (⋃₀ S) = ⋂ A ∈ S, grill A := by
  ext B
  simp only [mem_grill_iff, mem_sUnion, mem_iInter]
  exact ⟨fun h A hA a ha ↦ h a ⟨A, hA, ha⟩, fun h a ⟨A, hA, ha⟩ ↦ h A hA a ha⟩

/-- Grill of a singleton family `{A}` consists of all sets meeting `A`. -/
@[simp]
lemma grill_singleton (A : Set X) :
    grill ({A} : Set (Set X)) = {B : Set X | (B ∩ A).Nonempty} := by
  ext B
  simp

/-- Two families $\mathcal{A}, \mathcal{B} \subseteq \mathcal{P}(X)$ *mesh* (`Set.Meshes`) if
$\mathcal{A} \subseteq \mathcal{B}^\#$, i.e., every $A \in \mathcal{A}$ meets every
$B \in \mathcal{B}$. -/
def Meshes (A B : Set (Set X)) : Prop :=
  A ⊆ grill B

/-- Unfolding characterization of `Set.Meshes`. -/
@[grind =]
lemma meshes_iff {A B : Set (Set X)} :
    Meshes A B ↔ ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).Nonempty :=
  Iff.rfl

/-- Symmetry of the meshing relation `Set.Meshes`. -/
lemma meshes_comm {A B : Set (Set X)} : Meshes A B ↔ Meshes B A := by
  simp only [meshes_iff]
  exact ⟨fun h b hb a ha ↦ (h a ha b hb).mono (Set.inter_comm a b).subset,
    fun h a ha b hb ↦ (h b hb a ha).mono (Set.inter_comm b a).subset⟩

/-- For a filter `F : Filter X` and family `A : Set (Set X)`, `Meshes F.sets A` holds iff
every member of `A` belongs to `F.grill`. -/
lemma meshes_filter_iff {F : Filter X} {A : Set (Set X)} :
    Meshes F.sets A ↔ A ⊆ F.grill := by
  rw [meshes_comm, Meshes, grill_filter_sets]

/-- Reduction
$\mathrm{rdc}\,\mathfrak{F} = \{\bigcup_{C \in \mathcal{F}} C \mid \mathcal{F} \in \mathfrak{F}\}$
of a family $\mathfrak{F} \subseteq \mathcal{P}(\mathcal{P}(X))$. -/
def reduction (F : Set (Set (Set X))) : Set (Set X) :=
  {U : Set X | ∃ S ∈ F, ⋃₀ S = U}

/-- Definitional unfolding of `Set.reduction`. -/
lemma reduction_def (F : Set (Set (Set X))) :
    reduction F = {U : Set X | ∃ S ∈ F, ⋃₀ S = U} :=
  rfl

/-- Membership characterization for `Set.reduction`. -/
@[simp, grind =]
lemma mem_reduction_iff {F : Set (Set (Set X))} {U : Set X} :
    U ∈ reduction F ↔ ∃ S ∈ F, ⋃₀ S = U :=
  Iff.rfl

/-- Monotonicity of `Set.reduction` under family inclusion. -/
lemma reduction_mono {F G : Set (Set (Set X))} (hFG : F ⊆ G) :
    reduction F ⊆ reduction G :=
  fun _ ⟨S, hS, hU⟩ ↦ ⟨S, hFG hS, hU⟩

end Set

end SetFamilies

section ApproachSpaceHierarchy

universe u v w

/-- A *preconvergence approach space* is a type `X` equipped with a limit-evaluation map
`approach : Filter X → X → ℝ≥0∞` that is monotone with respect to the filter refinement order
(`F ≤ G → approach F ≤ approach G`, so finer filters have smaller convergence distance). -/
class PreconvergenceApproachSpace (X : Type u) where
  /-- Quantitative convergence distance $\lambda(\mathcal{F})(x) \in [0, \infty]$. -/
  approach : Filter X → X → ℝ≥0∞
  /-- Finer filters have smaller-or-equal convergence distance:
  $\mathcal{F} \le \mathcal{G} \implies \lambda(\mathcal{F}) \le \lambda(\mathcal{G})$. -/
  monotone_approach : Monotone approach

namespace PreconvergenceApproachSpace

/-- Extensionality of `PreconvergenceApproachSpace` structures on a type `X`. -/
@[ext]
lemma ext {X : Type u} {A₁ A₂ : PreconvergenceApproachSpace X}
    (h : ∀ (F : Filter X) (x : X), @approach X A₁ F x = @approach X A₂ F x) :
    A₁ = A₂ := by
  cases A₁
  cases A₂
  congr
  ext F x
  exact h F x

/-- A preconvergence approach space `X` is *precentered* if the principal filter `pure x` has
finite convergence distance at `x` for every `x : X`. -/
class IsPrecentered (X : Type u) [PreconvergenceApproachSpace X] : Prop where
  /-- Finiteness of principal filter convergence at every point. -/
  approach_pure_lt_top : ∀ x : X, approach (pure x) x < ⊤

/-- A preconvergence approach space `X` is *centered* (a *convergence approach space*) if
`approach (pure x) x = 0` for every `x : X`. -/
class IsCentered (X : Type u) [PreconvergenceApproachSpace X] : Prop where
  /-- Zero distance for principal filter convergence at every point. -/
  approach_pure : ∀ x : X, approach (pure x) x = 0

/-- Every centered preconvergence approach space is precentered. -/
instance IsCentered.toIsPrecentered (X : Type u) [PreconvergenceApproachSpace X] [IsCentered X] :
    IsPrecentered X where
  approach_pure_lt_top x := by rw [IsCentered.approach_pure x]; exact ENNReal.zero_lt_top

/-- A preconvergence approach space `X` has *finite depth* if
`approach (F ⊔ G) = approach F ⊔ approach G` for all filters `F, G : Filter X`. -/
class IsFiniteDepth (X : Type u) [PreconvergenceApproachSpace X] : Prop where
  /-- Binary filter supremum (set intersection) preservation. -/
  approach_sup : ∀ F G : Filter X, approach (F ⊔ G) = approach F ⊔ approach G

/-- A centered preconvergence approach space `X` is a *pseudo-approach space* if convergence
distances of filters are determined by finer ultrafilters:
$\lambda(\mathcal{F})(x) = \bigvee_{\mathcal{U} \le \mathcal{F}} \lambda(\mathcal{U})(x)$. -/
class IsPseudoApproach (X : Type u) [PreconvergenceApproachSpace X] :
    Prop extends IsCentered X where
  /-- Ultrafilter determination of filter convergence distances. -/
  approach_eq_iSup_ultrafilter : ∀ (F : Filter X) (x : X),
    approach F x = ⨆ U : Ultrafilter X, ⨆ (_ : (U : Filter X) ≤ F), approach (U : Filter X) x

/-- A centered preconvergence approach space `X` is a *pre-approach space* if `approach`
commutes with arbitrary filter suprema `sSup`:
$\lambda(\bigsqcup \mathbb{D})(x) =
\bigvee_{\mathcal{D} \in \mathbb{D}} \lambda(\mathcal{D})(x)$. -/
class IsPreApproach (X : Type u) [PreconvergenceApproachSpace X] :
    Prop extends IsCentered X where
  /-- Arbitrary filter supremum (set intersection) preservation. -/
  approach_sSup : ∀ (D : Set (Filter X)) (x : X),
    approach (sSup D) x = ⨆ F ∈ D, approach F x

/-- Every pre-approach space has finite depth. -/
instance IsPreApproach.toIsFiniteDepth (X : Type u) [PreconvergenceApproachSpace X]
    [IsPreApproach X] : IsFiniteDepth X where
  approach_sup F G := by
    ext x
    rw [← sSup_pair, IsPreApproach.approach_sSup {F, G} x, iSup_pair]
    rfl

/-- Every pre-approach space is a pseudo-approach space. -/
instance IsPreApproach.toIsPseudoApproach (X : Type u) [PreconvergenceApproachSpace X]
    [IsPreApproach X] : IsPseudoApproach X where
  approach_eq_iSup_ultrafilter F x := by
    let D : Set (Filter X) := {G : Filter X | ∃ U : Ultrafilter X, (U : Filter X) = G ∧ G ≤ F}
    have hEq : sSup D = F := by
      refine le_antisymm (sSup_le fun _ ⟨_, hU, hle⟩ ↦ hU ▸ hle) fun s hs ↦ ?_
      exact Filter.mem_iff_ultrafilter.mpr fun U hUF ↦
        (Filter.mem_sSup.mp hs) (U : Filter X) ⟨U, rfl, hUF⟩
    calc
      approach F x = approach (sSup D) x := by rw [hEq]
      _ = ⨆ G ∈ D, approach G x := IsPreApproach.approach_sSup D x
      _ = ⨆ U : Ultrafilter X, ⨆ (_ : (U : Filter X) ≤ F), approach (U : Filter X) x := by
        refine le_antisymm ?_ ?_
        · exact iSup₂_le fun G ⟨U, hU, hUF⟩ ↦ le_iSup₂_of_le U (hU.symm ▸ hUF) (hU ▸ le_rfl)
        · exact iSup₂_le fun U hUF ↦ le_iSup₂_of_le (U : Filter X) ⟨U, rfl, hUF⟩ le_rfl

/-- A pre-approach space `X` is an *approach space* if it satisfies the contour diagonal
inequality
$\lambda(\mathcal{G}(\mathcal{F}))(x_0) \le \lambda(\mathcal{F})(x_0) +
\bigvee_{t \in X} \lambda(\mathcal{G}(t))(t)$
for all `F : Filter X`, `G : X → Filter X`, and `x₀ : X`. -/
class IsApproach (X : Type u) [PreconvergenceApproachSpace X] : Prop extends IsPreApproach X where
  /-- Contour diagonal inequality for filters. -/
  approach_bind_le : ∀ (F : Filter X) (G : X → Filter X) (x₀ : X),
    approach (F.bind G) x₀ ≤ approach F x₀ + ⨆ t : X, approach (G t) t

/-- A pre-approach space `X` is a *non-Archimedean approach space* if it satisfies the ultrametric
contour diagonal inequality
$\lambda(\mathcal{G}(\mathcal{F}))(x_0) \le \lambda(\mathcal{F})(x_0) \vee
\bigvee_{t \in X} \lambda(\mathcal{G}(t))(t)$. -/
class IsNonArchimedean (X : Type u) [PreconvergenceApproachSpace X] :
    Prop extends IsPreApproach X where
  /-- Non-Archimedean contour diagonal inequality for filters. -/
  approach_bind_le_sup : ∀ (F : Filter X) (G : X → Filter X) (x₀ : X),
    approach (F.bind G) x₀ ≤ approach F x₀ ⊔ ⨆ t : X, approach (G t) t

/-- Every non-Archimedean approach space is an approach space. -/
instance IsNonArchimedean.toIsApproach (X : Type u) [PreconvergenceApproachSpace X]
    [IsNonArchimedean X] : IsApproach X where
  approach_bind_le F G x₀ :=
    (IsNonArchimedean.approach_bind_le_sup F G x₀).trans (sup_le le_self_add le_add_self)

section BasicLemmas

variable {X : Type u} [PreconvergenceApproachSpace X]

/-- Monotonicity of `approach` under filter refinement `F ≤ G`. -/
lemma approach_mono {F G : Filter X} (hFG : F ≤ G) :
    approach F ≤ approach G :=
  monotone_approach hFG

/-- Pointwise monotonicity of `approach` under filter refinement `F ≤ G`. -/
lemma approach_le_approach {F G : Filter X} (hFG : F ≤ G) (x : X) :
    approach F x ≤ approach G x :=
  monotone_approach hFG x

/-- In a centered preconvergence approach space, `approach (pure x) x = 0`. -/
@[simp]
lemma approach_pure [IsCentered X] (x : X) :
    approach (pure x) x = 0 :=
  IsCentered.approach_pure x

/-- In a centered preconvergence approach space, the improper filter `⊥` has distance `0`
at every point. -/
@[simp]
lemma approach_bot [IsCentered X] (x : X) :
    approach (⊥ : Filter X) x = 0 :=
  le_antisymm ((approach_le_approach bot_le x).trans (approach_pure x).le) bot_le

/-- In a centered preconvergence approach space, any filter finer than `pure x` has distance `0`
at `x`. -/
lemma approach_eq_zero_of_le_pure [IsCentered X] {F : Filter X} {x : X} (hF : F ≤ pure x) :
    approach F x = 0 :=
  le_antisymm ((approach_le_approach hF x).trans (approach_pure x).le) bot_le

/-- In a finite-depth preconvergence approach space,
`approach (F ⊔ G) x = approach F x ⊔ approach G x`. -/
@[simp]
lemma approach_sup [IsFiniteDepth X] (F G : Filter X) (x : X) :
    approach (F ⊔ G) x = approach F x ⊔ approach G x :=
  congrFun (IsFiniteDepth.approach_sup F G) x

/-- In a pre-approach space, `approach (sSup D) x = ⨆ F ∈ D, approach F x`. -/
lemma approach_sSup [IsPreApproach X] (D : Set (Filter X)) (x : X) :
    approach (sSup D) x = ⨆ F ∈ D, approach F x :=
  IsPreApproach.approach_sSup D x

/-- In a pre-approach space,
`approach (⨆ i, F i) x = ⨆ i, approach (F i) x`. -/
lemma approach_iSup [IsPreApproach X] {ι : Sort*} (F : ι → Filter X) (x : X) :
    approach (⨆ i, F i) x = ⨆ i, approach (F i) x := by
  rw [iSup, approach_sSup, iSup_range]

/-- In a pseudo-approach space, `approach F x` equals the supremum of `approach U x` over all
ultrafilters `U ≤ F`. -/
lemma approach_eq_iSup_ultrafilter [IsPseudoApproach X] (F : Filter X) (x : X) :
    approach F x = ⨆ U : Ultrafilter X, ⨆ (_ : (U : Filter X) ≤ F), approach (U : Filter X) x :=
  IsPseudoApproach.approach_eq_iSup_ultrafilter F x

end BasicLemmas

section Contractions

/-- A map `f : X → Y` between preconvergence approach spaces is a *contraction*
(`PreconvergenceApproachSpace.IsContraction`) if
$\lambda_Y(f[\mathcal{F}])(f(x)) \le \lambda_X(\mathcal{F})(x)$ for all
$\mathcal{F} \in \mathbb{F}X$ and $x \in X$. -/
def IsContraction {X : Type u} {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y] (f : X → Y) : Prop :=
  ∀ (F : Filter X) (x : X), approach (Filter.map f F) (f x) ≤ approach F x

/-- Unfolding characterization of `PreconvergenceApproachSpace.IsContraction`. -/
@[grind =]
lemma isContraction_iff {X : Type u} {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y] {f : X → Y} :
    IsContraction f ↔
      ∀ (F : Filter X) (x : X), approach (Filter.map f F) (f x) ≤ approach F x :=
  Iff.rfl

/-- The identity map on any preconvergence approach space is a contraction. -/
lemma isContraction_id {X : Type u} [PreconvergenceApproachSpace X] :
    IsContraction (id : X → X) := fun F x ↦ by
  simp

/-- The composition of two contractions is a contraction. -/
lemma IsContraction.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y]
    [PreconvergenceApproachSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsContraction g) (hf : IsContraction f) : IsContraction (g ∘ f) := fun F x ↦ by
  rw [Function.comp_apply, ← Filter.map_map]
  exact (hg (Filter.map f F) (f x)).trans (hf F x)

/-- Every constant map into a centered preconvergence approach space is a contraction. -/
lemma isContraction_const {X : Type u} {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y] [IsCentered Y] (y : Y) :
    IsContraction (fun _ : X ↦ y) := fun F x ↦ by
  have hle : Filter.map (fun _ : X ↦ y) F ≤ pure y := by simp
  change approach (Filter.map (fun _ : X ↦ y) F) y ≤ approach F x
  rw [approach_eq_zero_of_le_pure hle]
  exact bot_le

/-- Bundled contraction map between preconvergence approach spaces `X` and `Y`. -/
@[ext]
structure Contraction (X : Type u) (Y : Type v)
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y] where
  /-- Underlying function of a contraction. -/
  toFun : X → Y
  /-- Contraction property of the underlying function. -/
  isContraction_toFun : IsContraction toFun

namespace Contraction

instance instFunLike {X : Type u} {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y] :
    FunLike (Contraction X Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Evaluation of a bundled contraction coincides with its `toFun` field. -/
@[simp]
lemma coe_mk {X : Type u} {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y]
    (f : X → Y) (hf : IsContraction f) :
    (⟨f, hf⟩ : Contraction X Y) = f :=
  rfl

/-- Every bundled contraction satisfies `IsContraction`. -/
lemma isContraction {X : Type u} {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y] (f : Contraction X Y) :
    IsContraction f :=
  f.isContraction_toFun

/-- Identity contraction on `X`. -/
def id (X : Type u) [PreconvergenceApproachSpace X] : Contraction X X :=
  ⟨_root_.id, isContraction_id⟩

/-- Evaluation of the identity contraction. -/
@[simp]
lemma coe_id (X : Type u) [PreconvergenceApproachSpace X] : (id X : X → X) = _root_.id :=
  rfl

/-- Composition of bundled contractions. -/
def comp {X : Type u} {Y : Type v} {Z : Type w}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y]
    [PreconvergenceApproachSpace Z] (g : Contraction Y Z) (f : Contraction X Y) :
    Contraction X Z :=
  ⟨g ∘ f, g.isContraction.comp f.isContraction⟩

/-- Evaluation of composed contractions. -/
@[simp]
lemma coe_comp {X : Type u} {Y : Type v} {Z : Type w}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y]
    [PreconvergenceApproachSpace Z] (g : Contraction Y Z) (f : Contraction X Y) :
    (g.comp f : X → Z) = g ∘ f :=
  rfl

end Contraction

end Contractions

section InducedStructure

/-- Initial preconvergence approach structure induced on `X` by a family of maps
`f : ∀ i, X → Y i` into preconvergence approach spaces `Y i`:
$\lambda_X(\mathcal{F})(x) = \bigvee_{i \in I} \lambda_i(f_i[\mathcal{F}])(f_i(x))$. -/
@[instance_reducible]
noncomputable def induced {ι : Type*} (X : Type u) {Y : ι → Type v}
    [∀ i, PreconvergenceApproachSpace (Y i)] (f : ∀ i, X → Y i) :
    PreconvergenceApproachSpace X where
  approach F x := ⨆ i, approach (Filter.map (f i) F) (f i x)
  monotone_approach _ _ hFG x :=
    iSup_mono fun i ↦ approach_le_approach (Filter.map_mono hFG) (f i x)

/-- Evaluation of `PreconvergenceApproachSpace.induced`. -/
@[simp]
lemma induced_approach {ι : Type*} (X : Type u) {Y : ι → Type v}
    [∀ i, PreconvergenceApproachSpace (Y i)] (f : ∀ i, X → Y i) (F : Filter X) (x : X) :
    @approach X (induced X f) F x = ⨆ i, approach (Filter.map (f i) F) (f i x) :=
  rfl

/-- Each projection `f i` is a contraction for `PreconvergenceApproachSpace.induced X f`. -/
lemma isContraction_induced_proj {ι : Type*} (X : Type u) {Y : ι → Type v}
    [∀ i, PreconvergenceApproachSpace (Y i)] (f : ∀ i, X → Y i) (i : ι) :
    @IsContraction X (Y i) (induced X f) _ (f i) :=
  fun F x ↦ le_iSup (fun j ↦ approach (Filter.map (f j) F) (f j x)) i

/-- Universal property of the initial structure `PreconvergenceApproachSpace.induced`. -/
lemma isContraction_induced_iff {ι : Type*} {Z : Type w} [PreconvergenceApproachSpace Z]
    (X : Type u) {Y : ι → Type v} [∀ i, PreconvergenceApproachSpace (Y i)]
    (f : ∀ i, X → Y i) {g : Z → X} :
    @IsContraction Z X _ (induced X f) g ↔ ∀ i, IsContraction (f i ∘ g) := by
  simp only [isContraction_iff, induced_approach, Function.comp_apply, ← Filter.map_map]
  exact ⟨fun h i F z ↦ (le_iSup (fun j ↦ approach (Filter.map (f j) (Filter.map g F))
      (f j (g z))) i).trans (h F z),
    fun h F z ↦ iSup_le fun i ↦ h i F z⟩

/-- Initial structures preserve centeredness. -/
lemma isCentered_induced {ι : Type*} (X : Type u) {Y : ι → Type v}
    [∀ i, PreconvergenceApproachSpace (Y i)] [∀ i, IsCentered (Y i)] (f : ∀ i, X → Y i) :
    @IsCentered X (induced X f) := by
  let _ := induced X f
  refine ⟨fun x ↦ ?_⟩
  simp [Filter.map_pure]

/-- Initial structures preserve pre-approach spaces. -/
lemma isPreApproach_induced {ι : Type*} (X : Type u) {Y : ι → Type v}
    [∀ i, PreconvergenceApproachSpace (Y i)] [∀ i, IsPreApproach (Y i)] (f : ∀ i, X → Y i) :
    @IsPreApproach X (induced X f) := by
  let _ := induced X f
  refine @IsPreApproach.mk X (induced X f) (isCentered_induced X f) fun D x ↦ ?_
  have hmap : ∀ i, Filter.map (f i) (sSup D) = ⨆ F ∈ D, Filter.map (f i) F := by
    intro i
    refine Filter.ext fun s ↦ ?_
    simp only [Filter.mem_map, Filter.mem_sSup, Filter.mem_iSup]
  simp only [induced_approach, hmap, approach_iSup]
  rw [iSup_comm]
  exact iSup_congr fun F ↦ iSup_comm

/-- Initial structures preserve approach spaces. -/
lemma isApproach_induced {ι : Type*} (X : Type u) {Y : ι → Type v}
    [∀ i, PreconvergenceApproachSpace (Y i)] [∀ i, IsApproach (Y i)] (f : ∀ i, X → Y i) :
    @IsApproach X (induced X f) := by
  let _ := induced X f
  refine @IsApproach.mk X (induced X f) (isPreApproach_induced X f) fun F G x₀ ↦ ?_
  simp only [induced_approach]
  refine iSup_le fun i ↦ ?_
  let H : Y i → Filter (Y i) := fun y ↦ ⨆ (t : X) (_ : f i t = y), Filter.map (f i) (G t)
  have hle_filter : Filter.map (f i) (F.bind G) ≤ (Filter.map (f i) F).bind H := by
    intro s hs
    rcases Filter.mem_bind.mp hs with ⟨T, hTF, hT⟩
    refine (@Filter.mem_bind X X (f i ⁻¹' s) F G).mpr ⟨f i ⁻¹' T, hTF, fun t htT ↦ ?_⟩
    have h1 := Filter.mem_iSup.mp (hT (f i t) htT) t
    exact Filter.mem_iSup.mp h1 rfl
  have hle : approach (Filter.map (f i) (F.bind G)) (f i x₀) ≤
      approach (Filter.map (f i) F) (f i x₀) + ⨆ y : Y i, approach (H y) y :=
    (approach_le_approach hle_filter (f i x₀)).trans
      (IsApproach.approach_bind_le (Filter.map (f i) F) H (f i x₀))
  refine hle.trans (add_le_add (le_iSup (fun j ↦ approach (Filter.map (f j) F) (f j x₀)) i) ?_)
  refine iSup_le fun y ↦ ?_
  dsimp [H]
  rw [approach_iSup]
  refine iSup_le fun t ↦ ?_
  rw [approach_iSup]
  refine iSup_le fun hty ↦ ?_
  subst hty
  exact (le_iSup (fun j ↦ approach (Filter.map (f j) (G t)) (f j t)) i).trans
    (le_iSup (fun s ↦ ⨆ j, approach (Filter.map (f j) (G s)) (f j s)) t)

end InducedStructure

section ConvergenceReflection

variable (X : Type u)

/-- The $\mathbf{Conv}$-coreflection $c(\lambda)$ (`PreconvergenceApproachSpace.coreflection`)
of a preconvergence approach space `X`, given by
$x \in \lim_{c(\lambda)} \mathcal{F} \iff \lambda(\mathcal{F})(x) = 0$. -/
def coreflection [PreconvergenceApproachSpace X] (F : Filter X) : Set X :=
  {x : X | approach F x = 0}

/-- Definitional unfolding of `PreconvergenceApproachSpace.coreflection`. -/
lemma coreflection_def [PreconvergenceApproachSpace X] (F : Filter X) :
    coreflection X F = {x : X | approach F x = 0} :=
  rfl

/-- Membership characterization for `PreconvergenceApproachSpace.coreflection`. -/
@[simp, grind =]
lemma mem_coreflection_iff [PreconvergenceApproachSpace X] {F : Filter X} {x : X} :
    x ∈ coreflection X F ↔ approach F x = 0 :=
  Iff.rfl

/-- The $\mathbf{Conv}$-reflection $r(\lambda)$ (`PreconvergenceApproachSpace.reflection`)
of a preconvergence approach space `X`, given by
$x \in \lim_{r(\lambda)} \mathcal{F} \iff \lambda(\mathcal{F})(x) < \infty$. -/
def reflection [PreconvergenceApproachSpace X] (F : Filter X) : Set X :=
  {x : X | approach F x < ⊤}

/-- Definitional unfolding of `PreconvergenceApproachSpace.reflection`. -/
lemma reflection_def [PreconvergenceApproachSpace X] (F : Filter X) :
    reflection X F = {x : X | approach F x < ⊤} :=
  rfl

/-- Membership characterization for `PreconvergenceApproachSpace.reflection`. -/
@[simp, grind =]
lemma mem_reflection_iff [PreconvergenceApproachSpace X] {F : Filter X} {x : X} :
    x ∈ reflection X F ↔ approach F x < ⊤ :=
  Iff.rfl

/-- For any preconvergence approach space `X`, `coreflection X` is finer than `reflection X`. -/
lemma isFiner_coreflection_reflection [PreconvergenceApproachSpace X] :
    FilterConvergence.IsFiner (coreflection X) (reflection X) :=
  fun _ _ hx ↦ show approach _ _ < ⊤ from hx ▸ ENNReal.zero_lt_top

/-- Both `coreflection X` and `reflection X` are preconvergences. -/
lemma isPreconvergence_coreflection [PreconvergenceApproachSpace X] :
    FilterConvergence.IsPreconvergence (coreflection X) :=
  fun _ _ hFG x hx ↦ le_antisymm ((approach_le_approach hFG x).trans hx.le) bot_le

/-- `reflection X` is always a preconvergence. -/
lemma isPreconvergence_reflection [PreconvergenceApproachSpace X] :
    FilterConvergence.IsPreconvergence (reflection X) :=
  fun _ _ hFG x hx ↦ (approach_le_approach hFG x).trans_lt hx

/-- `coreflection X` is a Kent convergence space iff `X` is centered. -/
lemma isKentSpace_coreflection_iff [PreconvergenceApproachSpace X] :
    FilterConvergence.IsKentSpace (coreflection X) ↔ IsCentered X :=
  ⟨fun h ↦ ⟨fun x ↦ h.2 x⟩, fun h ↦ ⟨isPreconvergence_coreflection X, fun x ↦ h.approach_pure x⟩⟩

/-- `reflection X` is a Kent convergence space iff `X` is precentered. -/
lemma isKentSpace_reflection_iff [PreconvergenceApproachSpace X] :
    FilterConvergence.IsKentSpace (reflection X) ↔ IsPrecentered X :=
  ⟨fun h ↦ ⟨fun x ↦ h.2 x⟩,
    fun h ↦ ⟨isPreconvergence_reflection X, fun x ↦ h.approach_pure_lt_top x⟩⟩

/-- Every contraction `f : X → Y` is convergence-continuous for `coreflection` and `reflection`. -/
lemma IsContraction.isContinuous_coreflection {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y]
    {f : X → Y} (hf : IsContraction f) :
    FilterConvergence.IsContinuous (coreflection X) (coreflection Y) f :=
  fun F x hx ↦ le_antisymm ((hf F x).trans hx.le) bot_le

/-- Every contraction `f : X → Y` is convergence-continuous for `reflection`. -/
lemma IsContraction.isContinuous_reflection {Y : Type v}
    [PreconvergenceApproachSpace X] [PreconvergenceApproachSpace Y]
    {f : X → Y} (hf : IsContraction f) :
    FilterConvergence.IsContinuous (reflection X) (reflection Y) f :=
  fun F x hx ↦ (hf F x).trans_lt hx

/-- For a pseudo-approach space `X`, `coreflection X` is a Choquet (pseudotopological) convergence
space. -/
lemma isChoquetSpace_coreflection [PreconvergenceApproachSpace X] [IsPseudoApproach X] :
    FilterConvergence.IsChoquetSpace (coreflection X) := by
  refine ⟨(isKentSpace_coreflection_iff X).mpr inferInstance, fun F x hx ↦ ?_⟩
  rw [mem_coreflection_iff, approach_eq_iSup_ultrafilter]
  simp only [ENNReal.iSup_eq_zero]
  exact fun U hUF ↦ hx U hUF

/-- For a pre-approach space `X`, `coreflection X` is a pretopological convergence space. -/
lemma isPretopologicalSpace_coreflection [PreconvergenceApproachSpace X] [IsPreApproach X] :
    FilterConvergence.IsPretopologicalSpace (coreflection X) := by
  refine ⟨(isKentSpace_coreflection_iff X).mpr inferInstance, fun D x hx ↦ ?_⟩
  rw [mem_coreflection_iff, approach_sSup]
  simp only [ENNReal.iSup_eq_zero]
  exact fun F hFD ↦ Set.mem_iInter₂.mp hx F hFD

/-- Canonical embedding of a filter preconvergence `L : Filter X → Set X` into
`PreconvergenceApproachSpace X`, assigning `0` when `x ∈ L F` and `⊤` otherwise. -/
@[instance_reducible]
noncomputable def ofLimitOp (L : Filter X → Set X) (hL : FilterConvergence.IsPreconvergence L) :
    PreconvergenceApproachSpace X where
  approach F x := by classical exact if x ∈ L F then 0 else ⊤
  monotone_approach F G hFG x := by
    classical
    dsimp only
    split_ifs with hG hF1 hF2
    · exact le_rfl
    · exact le_top
    · exact False.elim (hG (hL hFG hF2))
    · exact le_rfl

/-- Evaluation of `PreconvergenceApproachSpace.ofLimitOp`. -/
lemma ofLimitOp_approach {L : Filter X → Set X} (hL : FilterConvergence.IsPreconvergence L)
    (F : Filter X) (x : X) [Decidable (x ∈ L F)] :
    @approach X (ofLimitOp X L hL) F x = if x ∈ L F then 0 else ⊤ := by
  change @ite ℝ≥0∞ (x ∈ L F) (Classical.propDecidable _) 0 ⊤ = if x ∈ L F then 0 else ⊤
  congr 1

/-- Coreflection and reflection of `ofLimitOp L hL` both recover `L`. -/
@[simp]
lemma coreflection_ofLimitOp {L : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L) :
    @coreflection X (ofLimitOp X L hL) = L := by
  classical
  ext F x
  change (if x ∈ L F then (0 : ℝ≥0∞) else ⊤) = 0 ↔ x ∈ L F
  split_ifs with hx <;> simp [hx]

/-- Reflection of `ofLimitOp L hL` recovers `L`. -/
@[simp]
lemma reflection_ofLimitOp {L : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L) :
    @reflection X (ofLimitOp X L hL) = L := by
  classical
  ext F x
  change (if x ∈ L F then (0 : ℝ≥0∞) else ⊤) < ⊤ ↔ x ∈ L F
  split_ifs with hx <;> simp [hx, ENNReal.zero_lt_top]

/-- `ofLimitOp L hL` is centered iff `L` is a Kent convergence space. -/
lemma isCentered_ofLimitOp_iff {L : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L) :
    @IsCentered X (ofLimitOp X L hL) ↔ FilterConvergence.IsKentSpace L := by
  rw [← isKentSpace_coreflection_iff, coreflection_ofLimitOp]

/-- `ofLimitOp L hL` is a pseudo-approach space iff `L` is a Choquet convergence space. -/
lemma isPseudoApproach_ofLimitOp_iff {L : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L) :
    @IsPseudoApproach X (ofLimitOp X L hL) ↔ FilterConvergence.IsChoquetSpace L := by
  classical
  refine ⟨fun h ↦ by
    have hch := @isChoquetSpace_coreflection X (ofLimitOp X L hL) h
    rwa [coreflection_ofLimitOp] at hch, fun h ↦ ?_⟩
  let _ := ofLimitOp X L hL
  refine @IsPseudoApproach.mk X (ofLimitOp X L hL)
    ((isCentered_ofLimitOp_iff X hL).mpr h.1) fun F x ↦ ?_
  by_cases hx : x ∈ L F
  · have h1 : approach F x = 0 := by
      change (if x ∈ L F then (0 : ℝ≥0∞) else ⊤) = 0
      simp [hx]
    rw [h1]
    symm
    simp only [ENNReal.iSup_eq_zero]
    intro U hUF
    change (if x ∈ L U then (0 : ℝ≥0∞) else ⊤) = 0
    simp [h.1.1 hUF hx]
  · have h1 : approach F x = ⊤ := by
      change (if x ∈ L F then (0 : ℝ≥0∞) else ⊤) = ⊤
      simp [hx]
    rw [h1]
    symm
    have hex : ∃ U : Ultrafilter X, (U : Filter X) ≤ F ∧ x ∉ L U := by
      by_contra hall
      push Not at hall
      exact hx (h.2 hall)
    rcases hex with ⟨U, hUF, hxU⟩
    have hU : approach (U : Filter X) x = ⊤ := by
      change (if x ∈ L (U : Filter X) then (0 : ℝ≥0∞) else ⊤) = ⊤
      simp [hxU]
    exact le_antisymm le_top (le_iSup₂_of_le U hUF hU.ge)

/-- `ofLimitOp L hL` is a pre-approach space iff `L` is a pretopological space. -/
lemma isPreApproach_ofLimitOp_iff {L : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L) :
    @IsPreApproach X (ofLimitOp X L hL) ↔ FilterConvergence.IsPretopologicalSpace L := by
  classical
  refine ⟨fun h ↦ by
    have hpt := @isPretopologicalSpace_coreflection X (ofLimitOp X L hL) h
    rwa [coreflection_ofLimitOp] at hpt, fun h ↦ ?_⟩
  let _ := ofLimitOp X L hL
  refine @IsPreApproach.mk X (ofLimitOp X L hL)
    ((isCentered_ofLimitOp_iff X hL).mpr h.1) fun D x ↦ ?_
  by_cases hx : x ∈ L (sSup D)
  · have h1 : approach (sSup D) x = 0 := by
      change (if x ∈ L (sSup D) then (0 : ℝ≥0∞) else ⊤) = 0
      simp [hx]
    rw [h1]
    symm
    simp only [ENNReal.iSup_eq_zero]
    intro F hFD
    change (if x ∈ L F then (0 : ℝ≥0∞) else ⊤) = 0
    simp [h.1.1 (le_sSup hFD) hx]
  · have h1 : approach (sSup D) x = ⊤ := by
      change (if x ∈ L (sSup D) then (0 : ℝ≥0∞) else ⊤) = ⊤
      simp [hx]
    rw [h1]
    symm
    have hex : ∃ F ∈ D, x ∉ L F := by
      by_contra hall
      push Not at hall
      exact hx (h.2 D (Set.mem_iInter₂.mpr hall))
    rcases hex with ⟨F, hFD, hxF⟩
    have hF : approach F x = ⊤ := by
      change (if x ∈ L F then (0 : ℝ≥0∞) else ⊤) = ⊤
      simp [hxF]
    exact le_antisymm le_top (le_iSup₂_of_le F hFD hF.ge)

/-- Continuity between `ofLimitOp` structures coincides with `FilterConvergence.IsContinuous`. -/
lemma isContraction_ofLimitOp_iff {Y : Type v} {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    (hX : FilterConvergence.IsPreconvergence L_X)
    (hY : FilterConvergence.IsPreconvergence L_Y) {f : X → Y} :
    @IsContraction X Y (ofLimitOp X L_X hX) (ofLimitOp Y L_Y hY) f ↔
      FilterConvergence.IsContinuous L_X L_Y f := by
  classical
  simp only [IsContraction, FilterConvergence.isContinuous_iff]
  change (∀ (F : Filter X) (x : X),
    (if f x ∈ L_Y (Filter.map f F) then (0 : ℝ≥0∞) else ⊤) ≤
      if x ∈ L_X F then 0 else ⊤) ↔ _
  constructor
  · intro h F x hx
    have h0 := h F x
    simp only [hx, ↓reduceIte] at h0
    split_ifs at h0 with hy
    · exact hy
    · exact False.elim (ENNReal.top_ne_zero (le_antisymm h0 bot_le))
  · intro h F x
    split_ifs with hy hx1 hx2
    · exact le_rfl
    · exact le_top
    · exact False.elim (hy (h hx2))
    · exact le_rfl

/-- Canonical `PreconvergenceApproachSpace` induced by a `TopologicalSpace X` via
`FilterConvergence.topologicalLimit`. -/
@[instance_reducible]
noncomputable def ofTopologicalSpace [TopologicalSpace X] : PreconvergenceApproachSpace X :=
  ofLimitOp X (FilterConvergence.topologicalLimit X)
    FilterConvergence.isKentSpace_topologicalLimit.1

/-- For any `TopologicalSpace X`, `ofTopologicalSpace X` is a pre-approach space. -/
lemma isPreApproach_ofTopologicalSpace [TopologicalSpace X] :
    @IsPreApproach X (ofTopologicalSpace X) :=
  (isPreApproach_ofLimitOp_iff X FilterConvergence.isKentSpace_topologicalLimit.1).mpr
    FilterConvergence.isPretopologicalSpace_topologicalLimit

/-- For any `TopologicalSpace X`, `ofTopologicalSpace X` is an approach space. -/
lemma isApproach_ofTopologicalSpace [TopologicalSpace X] :
    @IsApproach X (ofTopologicalSpace X) := by
  classical
  let _ := ofTopologicalSpace X
  refine @IsApproach.mk X (ofTopologicalSpace X) (isPreApproach_ofTopologicalSpace X)
    fun F G x₀ ↦ ?_
  by_cases hF : F ≤ 𝓝 x₀
  · by_cases hG : ∀ t : X, G t ≤ 𝓝 t
    · have hbind : F.bind G ≤ 𝓝 x₀ := by
        intro U hU
        rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hx₀V⟩
        refine Filter.mem_bind.mpr ⟨V, hF (hVopen.mem_nhds hx₀V), fun t htV ↦ ?_⟩
        exact Filter.mem_of_superset (hG t (hVopen.mem_nhds htV)) hVU
      have h0 : approach (F.bind G) x₀ = 0 := by
        change (if F.bind G ≤ 𝓝 x₀ then 0 else ⊤) = 0
        simp [hbind]
      rw [h0]
      exact bot_le
    · push Not at hG
      rcases hG with ⟨t, ht⟩
      have htop : approach (G t) t = ⊤ := by
        change (if G t ≤ 𝓝 t then 0 else ⊤) = ⊤
        simp [ht]
      have hsup : (⨆ s : X, approach (G s) s) = ⊤ :=
        le_antisymm le_top (htop ▸ le_iSup (fun s : X ↦ approach (G s) s) t)
      rw [hsup, add_top]
      exact le_top
  · have htop : approach F x₀ = ⊤ := by
      change (if F ≤ 𝓝 x₀ then 0 else ⊤) = ⊤
      simp [hF]
    rw [htop, top_add]
    exact le_top

end ConvergenceReflection

section ExtendedRealApproachSpace

/-- Canonical approach distance
$\lambda_V(\mathcal{F})(v) = \bigvee_{A \in \mathcal{F}^\#} (v - \mathrm{sSup}\, A)$
on `[0, ∞]` (`ℝ≥0∞`). -/
noncomputable def ennrealApproach (F : Filter ℝ≥0∞) (v : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ A ∈ F.grill, v - sSup A

/-- Definitional unfolding of `ennrealApproach`. -/
lemma ennrealApproach_def (F : Filter ℝ≥0∞) (v : ℝ≥0∞) :
    ennrealApproach F v = ⨆ A ∈ F.grill, v - sSup A :=
  rfl

/-- Alternative infimum-supremum formula
$\lambda_V(\mathcal{F})(v) = v - \bigwedge_{A \in \mathcal{F}^\#} \mathrm{sSup}\, A$
for `ennrealApproach`. -/
lemma ennrealApproach_eq_sub_iInf (F : Filter ℝ≥0∞) (v : ℝ≥0∞) :
    ennrealApproach F v = v - ⨅ A ∈ F.grill, sSup A := by
  rw [ennrealApproach_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun A hA ↦ ?_
    exact tsub_le_tsub_left (biInf_le (fun B ↦ sSup B) hA) v
  · rw [tsub_le_iff_right]
    by_cases htop : (⨆ A ∈ F.grill, v - sSup A) = ⊤
    · rw [htop, top_add]
      exact le_top
    · have hle : ∀ A ∈ F.grill, v - (⨆ B ∈ F.grill, v - sSup B) ≤ sSup A := by
        intro A hA
        have h1 : v - sSup A ≤ ⨆ B ∈ F.grill, v - sSup B :=
          le_iSup₂_of_le A hA le_rfl
        have h2 : v ≤ (⨆ B ∈ F.grill, v - sSup B) + sSup A := tsub_le_iff_right.mp h1
        rw [add_comm] at h2
        exact tsub_le_iff_right.mpr h2
      have hinf : v - (⨆ B ∈ F.grill, v - sSup B) ≤ ⨅ A ∈ F.grill, sSup A :=
        le_iInf₂ hle
      have h3 := tsub_le_iff_right.mp hinf
      rwa [add_comm] at h3

/-- Canonical `PreconvergenceApproachSpace` instance on `ℝ≥0∞`. -/
noncomputable instance instPreconvergenceApproachSpaceENNReal :
    PreconvergenceApproachSpace ℝ≥0∞ where
  approach := ennrealApproach
  monotone_approach _ _ hFG _ :=
    iSup₂_le fun A hAF ↦ le_iSup₂_of_le A (Filter.grill_mono_filter hFG hAF) le_rfl

/-- Evaluation of `approach` on `ℝ≥0∞`. -/
@[simp]
lemma ennreal_approach_eq (F : Filter ℝ≥0∞) (v : ℝ≥0∞) :
    approach F v = ⨆ A ∈ F.grill, v - sSup A :=
  rfl

/-- `ℝ≥0∞` with `ennrealApproach` is a pre-approach space. -/
instance instIsPreApproachENNReal : IsPreApproach ℝ≥0∞ where
  approach_pure v := by
    refine le_antisymm (iSup₂_le fun A hA ↦ ?_) bot_le
    rcases hA {v} (Filter.mem_pure.mpr rfl) with ⟨x, hxv, hxA⟩
    rw [Set.mem_singleton_iff.mp hxv] at hxA
    exact (tsub_eq_zero_of_le (le_sSup hxA)).le
  approach_sSup D v := by
    simp only [ennreal_approach_eq]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun A hA ↦ ?_
      have hex : ∃ F ∈ D, A ∈ F.grill := by
        by_contra hall
        push Not at hall
        exact Filter.mem_grill_iff_compl_notMem.mp hA
          (Filter.mem_sSup.mpr fun F hF ↦ by_contra fun hnot ↦
            hall F hF (Filter.mem_grill_iff_compl_notMem.mpr hnot))
      rcases hex with ⟨F, hFD, hAF⟩
      exact le_iSup₂_of_le F hFD (le_iSup₂_of_le A hAF le_rfl)
    · refine iSup₂_le fun F hFD ↦ iSup₂_le fun A hAF ↦ ?_
      exact le_iSup₂_of_le A (Filter.grill_mono_filter (le_sSup hFD) hAF) le_rfl

/-- `ℝ≥0∞` with `ennrealApproach` is an approach space. -/
instance instIsApproachENNReal : IsApproach ℝ≥0∞ where
  approach_bind_le F G v₀ := by
    change ennrealApproach (F.bind G) v₀ ≤
      ennrealApproach F v₀ + ⨆ t : ℝ≥0∞, ennrealApproach (G t) t
    dsimp only [ennrealApproach]
    refine iSup₂_le fun A hA ↦ ?_
    by_cases htop : (⨆ t : ℝ≥0∞, ⨆ B ∈ (G t).grill, t - sSup B) = ⊤
    · rw [htop, add_top]
      exact le_top
    · set M := ⨆ t : ℝ≥0∞, ⨆ B ∈ (G t).grill, t - sSup B
      let H : Set ℝ≥0∞ := {t : ℝ≥0∞ | A ∈ (G t).grill}
      have hHF : H ∈ F.grill := by
        rw [Filter.mem_grill_iff_compl_notMem]
        intro hHc
        rw [Filter.mem_grill_iff_compl_notMem] at hA
        apply hA
        refine Filter.mem_bind.mpr ⟨Hᶜ, hHc, fun t ht ↦ ?_⟩
        exact by_contra fun hnot ↦ ht (Filter.mem_grill_iff_compl_notMem.mpr hnot)
      have hsub : sSup H ≤ sSup A + M := by
        refine sSup_le fun t htH ↦ ?_
        have htGt : t - sSup A ≤ ⨆ B ∈ (G t).grill, t - sSup B :=
          le_iSup₂_of_le A htH le_rfl
        have htM : t - sSup A ≤ M :=
          htGt.trans (le_iSup (fun s ↦ ⨆ B ∈ (G s).grill, s - sSup B) t)
        have h1 := tsub_le_iff_right.mp htM
        rwa [add_comm] at h1
      have hv0 : v₀ - (sSup A + M) ≤ v₀ - sSup H := tsub_le_tsub_left hsub v₀
      have hv0F : v₀ - sSup H ≤ ⨆ B ∈ F.grill, v₀ - sSup B := le_iSup₂_of_le H hHF le_rfl
      have hfinal : v₀ - (sSup A + M) ≤ ⨆ B ∈ F.grill, v₀ - sSup B := hv0.trans hv0F
      rw [← tsub_tsub] at hfinal
      exact tsub_le_iff_right.mp hfinal

end ExtendedRealApproachSpace

end PreconvergenceApproachSpace

end ApproachSpaceHierarchy
