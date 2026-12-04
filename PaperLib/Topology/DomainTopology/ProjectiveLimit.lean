module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Specialization

/-!
# Projective Limits of Topological Spaces, $R$-Nice Endofunctors, and EP-Systems

This module develops the general theory of full continuous maps, canonical projective limits of
contravariant diagrams `P : Iᵒᵖ ⥤ TopCat.{u}`, directed open-set bases on projective limits,
nonemptiness of $\omega$-projective systems with surjective bonding maps, $R$-nice endofunctors
and their comparison-map embedding theorem, embedding-projection pairs and systems, and
cone-relative natural retractions.

## Main declarations

- `TopologicalSpace.IsFullMap`, `TopologicalSpace.isFullMap_iff_isInducing`,
  `TopologicalSpace.isFullMap_of_generateFrom`,
  `TopologicalSpace.isEmbedding_of_isFullMap_of_t0Space`,
  `TopologicalSpace.isHomeomorph_of_surjective_isFullMap_of_t0Space`: full maps, subbasis
  criterion, and inducing/embedding/homeomorphism characterizations on $T_0$ spaces.
- `TopCat.projectiveBonding`, `TopCat.projectiveLimitCarrier`, `TopCat.projectiveLimitObj`,
  `TopCat.projectiveLimitProj`, `TopCat.projectiveLimitCone`,
  `TopCat.projectiveLimitConeIsLimit`: projective diagrams `P : Iᵒᵖ ⥤ TopCat.{u}` and their
  canonical limit cones.
- `TopCat.largestOpen`, `TopCat.iUnion_proj_preimage_largestOpen`,
  `TopCat.directed_proj_preimage_largestOpen`, `TopCat.sSup_range_proj_preimage_largestOpen`,
  `TopCat.isTopologicalBasis_proj_preimage`: directed open-set exhaustion and
  projection-preimage basis on projective limits over directed preorders.
- `TopCat.IsOmegaProjective`, `TopCat.nonempty_projectiveLimitCarrier_of_uliftNat_surjective`,
  `TopCat.nonempty_projectiveLimitCarrier_of_nat_surjective`,
  `TopCat.nonempty_projectiveLimitCarrier_of_isOmegaProjective_surjective`: countable cofinal
  ($\omega$-projective) preorders and nonemptiness under surjective bonding maps.
- `TopCat.projectiveComparisonMap`, `TopCat.PreservesProjectiveLimit`,
  `TopCat.IsRNiceFunctor`, `TopCat.IsNiceFunctor`,
  `TopCat.IsRNiceFunctor.isFullMap_comparisonMap`,
  `TopCat.IsRNiceFunctor.isEmbedding_comparisonMap`: canonical comparison maps, preservation of
  projective limits, and the full-map / embedding theorem for $R$-nice endofunctors.
- `TopologicalSpace.IsEPPair`, `TopologicalSpace.IsProjection`, `TopCat.IsEPSystem`,
  `TopCat.EPDiagram`, `TopCat.IsCoherentEPSystem`,
  `TopCat.IsCoherentEPSystem.isEPSystem`, `TopCat.isCoherentEPSystem_of_isEPSystem_of_t0Space`,
  `CategoryTheory.RelativeNaturalRetraction`,
  `CategoryTheory.RelativeNaturalRetraction.ofNatTrans_retPt`,
  `CategoryTheory.RelativeNaturalRetraction.ofNatTrans_secPt`,
  `CategoryTheory.RelativeNaturalRetraction.ofNatTrans_retObj`,
  `CategoryTheory.RelativeNaturalRetraction.ofNatTrans_secObj`,
  `CategoryTheory.RelativeNaturalRetraction.isLimitOfIsLimit`: embedding-projection pairs,
  ep-systems, coherent ep-systems, and cone-relative natural retractions transferring limit cones.
-/

public section

open CategoryTheory Opposite Set Topology

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace TopologicalSpace

/-! ### 1. Full Maps -/

/-- A map $f : X \to Y$ between topological spaces is *full* if every open subset of $X$ is the
preimage under $f$ of an open subset of $Y$. -/
@[expose]
def IsFullMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → ∃ V : Set Y, IsOpen V ∧ U = f ⁻¹' V

/-- Definitional unfolding of `TopologicalSpace.IsFullMap`. -/
theorem isFullMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsFullMap f = (∀ U : Set X, IsOpen U → ∃ V : Set Y, IsOpen V ∧ U = f ⁻¹' V) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsFullMap`. -/
@[simp, grind =]
theorem isFullMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsFullMap f ↔ ∀ U : Set X, IsOpen U → ∃ V : Set Y, IsOpen V ∧ U = f ⁻¹' V :=
  Iff.rfl

/-- A continuous map is full if and only if it is topologically inducing. -/
theorem isFullMap_iff_isInducing {X Y : Type*} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : IsFullMap f ↔ Topology.IsInducing f := by
  rw [Topology.isInducing_iff, TopologicalSpace.ext_iff]
  constructor
  · intro hfull U
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      obtain ⟨V, hV, rfl⟩ := hfull U hU
      exact ⟨V, hV, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      exact hf.isOpen_preimage V hV
  · intro hind U hU
    have hU' : IsOpen[tY.induced f] U := (hind U).mp hU
    rw [isOpen_induced_iff] at hU'
    obtain ⟨V, hV, rfl⟩ := hU'
    exact ⟨V, hV, rfl⟩

/-- Subbasis criterion for full maps: if a family $S$ generates the topology on $X$ and every
member of $S$ is the preimage under $f$ of an open subset of $Y$, then $f$ is full. -/
theorem isFullMap_of_generateFrom {X Y : Type*} [tX : TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set (Set X)} (hgen : tX = TopologicalSpace.generateFrom S)
    (hS : ∀ U ∈ S, ∃ V : Set Y, IsOpen V ∧ U = f ⁻¹' V) : IsFullMap f := by
  intro U hU
  have hgenU : TopologicalSpace.GenerateOpen S U := by
    rwa [hgen] at hU
  clear hU
  induction hgenU with
  | basic s hs => exact hS s hs
  | univ => exact ⟨Set.univ, isOpen_univ, rfl⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨Vs, hVs, rfl⟩ := ihs
    obtain ⟨Vt, hVt, rfl⟩ := iht
    exact ⟨Vs ∩ Vt, hVs.inter hVt, rfl⟩
  | sUnion T _ ih =>
    choose V hVopen hVeq using fun s : T ↦ ih s.1 s.2
    refine ⟨⋃ s : T, V s, isOpen_iUnion hVopen, ?_⟩
    rw [Set.preimage_iUnion]
    ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨s, hs, hxs⟩
      refine ⟨s, hs, ?_⟩
      rwa [← hVeq ⟨s, hs⟩]
    · rintro ⟨s, hs, hxs⟩
      refine ⟨s, hs, ?_⟩
      change x ∈ (⟨s, hs⟩ : T).1
      rw [hVeq ⟨s, hs⟩]
      exact hxs

/-- Every continuous full map out of a $T_0$ space is a topological embedding. -/
theorem isEmbedding_of_isFullMap_of_t0Space {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] {f : X → Y} (hf : Continuous f) (hfull : IsFullMap f) :
    Topology.IsEmbedding f := by
  have hind : Topology.IsInducing f := (isFullMap_iff_isInducing hf).mp hfull
  refine (isEmbedding_iff f).mpr ⟨hind, fun x y hxy ↦ ?_⟩
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro U hU
  obtain ⟨V, _, rfl⟩ := hfull U hU
  simp [hxy]

/-- Every surjective continuous full map out of a $T_0$ space is a homeomorphism. -/
theorem isHomeomorph_of_surjective_isFullMap_of_t0Space {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space X] {f : X → Y} (hf : Continuous f) (hfull : IsFullMap f)
    (hsurj : Function.Surjective f) : IsHomeomorph f := by
  have hemb : Topology.IsEmbedding f := isEmbedding_of_isFullMap_of_t0Space hf hfull
  refine ⟨hf, fun U hU ↦ ?_, hemb.injective, hsurj⟩
  obtain ⟨V, hV, rfl⟩ := hfull U hU
  rwa [Set.image_preimage_eq V hsurj]

/-! ### 2. Embedding-Projection Pairs -/

/-- A pair $(e, p)$ of continuous maps $e : X \to Y$ and $p : Y \to X$ is an
*embedding-projection pair* (ep-pair) if $p \circ e = \mathrm{id}_X$ and $e(p(y)) \le y$ in the
specialization preorder on $Y$ (equivalently $y \rightsquigarrow e(p(y))$). -/
@[expose]
def IsEPPair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X, Y)) (p : C(Y, X)) : Prop :=
  (∀ x, p (e x) = x) ∧ (∀ y, y ⤳ e (p y))

/-- Definitional unfolding of `TopologicalSpace.IsEPPair`. -/
theorem isEPPair_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X, Y)) (p : C(Y, X)) :
    IsEPPair e p = ((∀ x, p (e x) = x) ∧ (∀ y, y ⤳ e (p y))) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsEPPair`. -/
@[simp, grind =]
theorem isEPPair_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X, Y)} {p : C(Y, X)} :
    IsEPPair e p ↔ (∀ x, p (e x) = x) ∧ (∀ y, y ⤳ e (p y)) :=
  Iff.rfl

/-- Characterization of `IsEPPair` in terms of the specialization preorder `Specialization`. -/
theorem isEPPair_iff_specialization {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X, Y)} {p : C(Y, X)} :
    IsEPPair e p ↔
      (∀ x, p (e x) = x) ∧
        (∀ y, Specialization.toEquiv (e (p y)) ≤ Specialization.toEquiv y) := by
  simp [Specialization.toEquiv_le_toEquiv]

/-- The embedding component of an ep-pair is injective. -/
theorem IsEPPair.injective_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X, Y)} {p : C(Y, X)} (h : IsEPPair e p) : Function.Injective e :=
  Function.LeftInverse.injective h.1

/-- The projection component of an ep-pair is surjective. -/
theorem IsEPPair.surjective_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X, Y)} {p : C(Y, X)} (h : IsEPPair e p) : Function.Surjective p :=
  Function.RightInverse.surjective h.1

/-- The embedding component of an ep-pair is a topological embedding. -/
theorem IsEPPair.isEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X, Y)} {p : C(Y, X)} (h : IsEPPair e p) : Topology.IsEmbedding e := by
  refine (isEmbedding_iff e).mpr ⟨?_, h.injective_embedding⟩
  have hcomp : p ∘ e = id := funext h.1
  exact Topology.IsInducing.of_comp e.continuous p.continuous
    (hcomp.symm ▸ Topology.IsInducing.id)

/-- The identity pair is an ep-pair on any topological space. -/
theorem isEPPair_id (X : Type*) [TopologicalSpace X] :
    IsEPPair (ContinuousMap.id X) (ContinuousMap.id X) :=
  ⟨fun _ ↦ rfl, fun _ ↦ specializes_rfl⟩

/-- Ep-pairs are closed under composition. -/
theorem IsEPPair.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {e₁ : C(X, Y)} {p₁ : C(Y, X)} {e₂ : C(Y, Z)} {p₂ : C(Z, Y)}
    (h₁ : IsEPPair e₁ p₁) (h₂ : IsEPPair e₂ p₂) :
    IsEPPair (e₂.comp e₁) (p₁.comp p₂) := by
  refine ⟨fun x ↦ by simp [h₂.1, h₁.1], fun z ↦ ?_⟩
  have hstep1 : z ⤳ e₂ (p₂ z) := h₂.2 z
  have hstep2 : e₂ (p₂ z) ⤳ e₂ (e₁ (p₁ (p₂ z))) :=
    (h₁.2 (p₂ z)).map e₂.continuous
  exact hstep1.trans hstep2

/-- In a $T_0$ codomain, the embedding component of an ep-pair is uniquely determined by the
projection. -/
theorem IsEPPair.unique_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space Y] {e₁ e₂ : C(X, Y)} {p : C(Y, X)} (h₁ : IsEPPair e₁ p) (h₂ : IsEPPair e₂ p) :
    e₁ = e₂ := by
  ext x
  apply Inseparable.eq
  apply Specializes.antisymm
  · simpa [h₁.1 x] using h₂.2 (e₁ x)
  · simpa [h₂.1 x] using h₁.2 (e₂ x)

/-- In a $T_0$ domain, the projection component of an ep-pair is uniquely determined by the
embedding. -/
theorem IsEPPair.unique_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] {e : C(X, Y)} {p₁ p₂ : C(Y, X)} (h₁ : IsEPPair e p₁) (h₂ : IsEPPair e p₂) :
    p₁ = p₂ := by
  ext y
  apply Inseparable.eq
  apply Specializes.antisymm
  · simpa [h₁.1 (p₂ y)] using (h₂.2 y).map p₁.continuous
  · simpa [h₂.1 (p₁ y)] using (h₁.2 y).map p₂.continuous

/-- A continuous map $p : Y \to X$ is a *projection* if it admits a continuous section $e : X \to Y$
forming an ep-pair $(e, p)$. -/
@[expose]
def IsProjection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X)) : Prop :=
  ∃ e : C(X, Y), IsEPPair e p

/-- Definitional unfolding of `TopologicalSpace.IsProjection`. -/
theorem isProjection_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X)) :
    IsProjection p = (∃ e : C(X, Y), IsEPPair e p) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsProjection`. -/
@[simp, grind =]
theorem isProjection_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(Y, X)} :
    IsProjection p ↔ ∃ e : C(X, Y), IsEPPair e p :=
  Iff.rfl

/-- Every projection is surjective. -/
theorem IsProjection.surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(Y, X)} (hp : IsProjection p) : Function.Surjective p :=
  let ⟨_, he⟩ := hp
  he.surjective_projection

/-- The identity map is a projection. -/
theorem isProjection_id (X : Type*) [TopologicalSpace X] : IsProjection (ContinuousMap.id X) :=
  ⟨ContinuousMap.id X, isEPPair_id X⟩

/-- Projections are closed under composition. -/
theorem IsProjection.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p₁ : C(Y, X)} {p₂ : C(Z, Y)}
    (h₁ : IsProjection p₁) (h₂ : IsProjection p₂) : IsProjection (p₁.comp p₂) :=
  let ⟨e₁, he₁⟩ := h₁
  let ⟨e₂, he₂⟩ := h₂
  ⟨e₂.comp e₁, he₁.comp he₂⟩

end TopologicalSpace

/-! ### 3. Projective Diagrams and Canonical Projective Limits in `TopCat` -/

namespace TopCat

section ProjectiveLimits

variable {I : Type u} [Preorder I]

/-- The bonding morphism of a projective diagram `P : Iᵒᵖ ⥤ TopCat.{u}` associated to $i \le j$. -/
@[expose]
def projectiveBonding (P : Iᵒᵖ ⥤ TopCat.{u}) {i j : I} (h : i ≤ j) :
    P.obj (.op j) ⟶ P.obj (.op i) :=
  P.map (homOfLE h).op

/-- Definitional unfolding of `TopCat.projectiveBonding`. -/
theorem projectiveBonding_def (P : Iᵒᵖ ⥤ TopCat.{u}) {i j : I} (h : i ≤ j) :
    projectiveBonding P h = P.map (homOfLE h).op :=
  rfl

/-- Bonding maps along any proof of $i \le i$ equal the identity. -/
@[simp, grind =]
theorem projectiveBonding_refl (P : Iᵒᵖ ⥤ TopCat.{u}) (i : I) (h : i ≤ i) :
    projectiveBonding P h = 𝟙 (P.obj (.op i)) := by
  rw [projectiveBonding_def, show (homOfLE h).op = 𝟙 (Opposite.op i) from Subsingleton.elim _ _,
    P.map_id]

/-- Pointwise evaluation of the identity bonding map. -/
theorem projectiveBonding_refl_apply (P : Iᵒᵖ ⥤ TopCat.{u}) (i : I) (h : i ≤ i)
    (x : P.obj (.op i)) : projectiveBonding P h x = x := by
  rw [projectiveBonding_refl]
  rfl

/-- Composition of bonding maps along $i \le j \le k$. -/
@[simp, grind =]
theorem projectiveBonding_comp (P : Iᵒᵖ ⥤ TopCat.{u}) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    projectiveBonding P hjk ≫ projectiveBonding P hij = projectiveBonding P (hij.trans hjk) := by
  rw [projectiveBonding_def, projectiveBonding_def, projectiveBonding_def, ← P.map_comp]
  congr 1

/-- Pointwise composition of bonding maps along $i \le j \le k$. -/
@[simp, grind =]
theorem projectiveBonding_comp_apply (P : Iᵒᵖ ⥤ TopCat.{u}) {i j k : I} (hij : i ≤ j)
    (hjk : j ≤ k) (x : P.obj (.op k)) :
    projectiveBonding P hij (projectiveBonding P hjk x) =
      projectiveBonding P (hij.trans hjk) x := by
  change (projectiveBonding P hjk ≫ projectiveBonding P hij) x =
    projectiveBonding P (hij.trans hjk) x
  rw [projectiveBonding_comp]

/-- Bonding maps of a postcomposed diagram `P ⋙ T`. -/
@[simp, grind =]
theorem projectiveBonding_comp_functor (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u})
    {i j : I} (h : i ≤ j) :
    projectiveBonding (P ⋙ T) h = T.map (projectiveBonding P h) :=
  rfl

/-- Bonding maps of a constant projective diagram `(Functor.const Iᵒᵖ).obj X`. -/
@[simp, grind =]
theorem projectiveBonding_const (X : TopCat.{u}) {i j : I} (h : i ≤ j) :
    projectiveBonding ((Functor.const Iᵒᵖ).obj X) h = 𝟙 X :=
  rfl

/-- The underlying subtype of coherent threads of a projective diagram `P : Iᵒᵖ ⥤ TopCat.{u}`. -/
@[expose]
def projectiveLimitCarrier (P : Iᵒᵖ ⥤ TopCat.{u}) : Type u :=
  { x : ∀ i : I, P.obj (.op i) // ∀ ⦃i j : I⦄ (h : i ≤ j), P.map (homOfLE h).op (x j) = x i }

/-- Definitional unfolding of `TopCat.projectiveLimitCarrier`. -/
theorem projectiveLimitCarrier_def (P : Iᵒᵖ ⥤ TopCat.{u}) :
    projectiveLimitCarrier P =
      { x : ∀ i : I, P.obj (.op i) // ∀ ⦃i j : I⦄ (h : i ≤ j), P.map (homOfLE h).op (x j) = x i } :=
  rfl

/-- Subspace topology on `projectiveLimitCarrier P` induced from the product topology on
`∀ i : I, P.obj (.op i)`. -/
instance instTopologicalSpaceProjectiveLimitCarrier (P : Iᵒᵖ ⥤ TopCat.{u}) :
    TopologicalSpace (projectiveLimitCarrier P) :=
  instTopologicalSpaceSubtype

/-- Extensionality for elements of `projectiveLimitCarrier P`. -/
@[ext]
theorem projectiveLimitCarrier_ext {P : Iᵒᵖ ⥤ TopCat.{u}} {x y : projectiveLimitCarrier P}
    (h : ∀ i : I, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

/-- The canonical projective limit object in `TopCat`. -/
@[expose]
def projectiveLimitObj (P : Iᵒᵖ ⥤ TopCat.{u}) : TopCat.{u} :=
  TopCat.of (projectiveLimitCarrier P)

/-- Definitional unfolding of `TopCat.projectiveLimitObj`. -/
theorem projectiveLimitObj_def (P : Iᵒᵖ ⥤ TopCat.{u}) :
    projectiveLimitObj P = TopCat.of (projectiveLimitCarrier P) :=
  rfl

/-- The canonical projection from `projectiveLimitObj P` to `P.obj (.op i)`. -/
@[expose]
def projectiveLimitProj (P : Iᵒᵖ ⥤ TopCat.{u}) (i : I) :
    projectiveLimitObj P ⟶ P.obj (.op i) :=
  TopCat.ofHom ⟨fun x ↦ x.1 i, (continuous_apply i).comp continuous_induced_dom⟩

/-- Pointwise evaluation of the canonical projection `projectiveLimitProj P i`. -/
@[simp, grind =]
theorem projectiveLimitProj_apply (P : Iᵒᵖ ⥤ TopCat.{u}) (i : I) (x : projectiveLimitObj P) :
    projectiveLimitProj P i x = x.1 i :=
  TopCat.ofHom_apply _ x

/-- Compatibility of canonical projections with bonding maps. -/
@[simp, grind =]
theorem projectiveLimitProj_comp_bonding (P : Iᵒᵖ ⥤ TopCat.{u}) {i j : I} (h : i ≤ j) :
    projectiveLimitProj P j ≫ projectiveBonding P h = projectiveLimitProj P i := by
  ext x
  simp only [TopCat.comp_app, projectiveLimitProj_apply, projectiveBonding_def]
  exact x.2 h

/-- Pointwise compatibility of canonical projections with bonding maps. -/
theorem projectiveBonding_proj_apply (P : Iᵒᵖ ⥤ TopCat.{u}) {i j : I} (h : i ≤ j)
    (x : projectiveLimitObj P) :
    projectiveBonding P h (projectiveLimitProj P j x) = projectiveLimitProj P i x := by
  simp only [projectiveLimitProj_apply, projectiveBonding_def]
  exact x.2 h

/-- The canonical limit cone over a projective diagram `P : Iᵒᵖ ⥤ TopCat.{u}`. -/
@[expose]
def projectiveLimitCone (P : Iᵒᵖ ⥤ TopCat.{u}) : Limits.Cone P where
  pt := projectiveLimitObj P
  π :=
    { app := fun i ↦ projectiveLimitProj P i.unop
      naturality := fun i j f ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
        rw [hf]
        exact (projectiveLimitProj_comp_bonding P (leOfHom f.unop)).symm }

/-- Apex of `projectiveLimitCone P`. -/
@[simp, grind =]
theorem projectiveLimitCone_pt (P : Iᵒᵖ ⥤ TopCat.{u}) :
    (projectiveLimitCone P).pt = projectiveLimitObj P :=
  rfl

/-- Leg of `projectiveLimitCone P` at $i^{\mathrm{op}}$. -/
@[simp, grind =]
theorem projectiveLimitCone_π_app (P : Iᵒᵖ ⥤ TopCat.{u}) (i : Iᵒᵖ) :
    (projectiveLimitCone P).π.app i = projectiveLimitProj P i.unop :=
  rfl

/-- Universal property: `projectiveLimitCone P` is a limit cone in `TopCat`. -/
@[expose]
def projectiveLimitConeIsLimit (P : Iᵒᵖ ⥤ TopCat.{u}) :
    Limits.IsLimit (projectiveLimitCone P) where
  lift s :=
    TopCat.ofHom
      ⟨fun x ↦ ⟨fun i ↦ s.π.app (.op i) x, fun i j h ↦
          ConcreteCategory.congr_hom (s.w (homOfLE h).op) x⟩,
        Continuous.subtype_mk
          (continuous_pi fun i ↦ (s.π.app (.op i)).hom.continuous) _⟩
  fac s i := by
    ext x
    rfl
  uniq s m hm := by
    ext x
    apply Subtype.ext
    funext i
    exact ConcreteCategory.congr_hom (hm (.op i)) x

/-! ### 4. Directed Open-Set Basis on Projective Limits -/

/-- For an open set $U$ of `projectiveLimitObj P` and an index $i \in I$, `largestOpen P U i` is
the largest open subset of `P.obj (.op i)` whose preimage under `projectiveLimitProj P i` is
contained in $U$. -/
@[expose]
def largestOpen (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) (i : I) :
    TopologicalSpace.Opens (P.obj (.op i)) :=
  sSup { V : TopologicalSpace.Opens (P.obj (.op i)) |
    projectiveLimitProj P i ⁻¹' (V : Set (P.obj (.op i))) ⊆ (U : Set (projectiveLimitObj P)) }

/-- Definitional unfolding of `TopCat.largestOpen`. -/
theorem largestOpen_def (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) (i : I) :
    largestOpen P U i =
      sSup { V : TopologicalSpace.Opens (P.obj (.op i)) |
        projectiveLimitProj P i ⁻¹' (V : Set (P.obj (.op i))) ⊆
          (U : Set (projectiveLimitObj P)) } :=
  rfl

/-- Membership characterization for `TopCat.largestOpen`. -/
@[simp, grind =]
theorem mem_largestOpen_iff (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) (i : I) (y : P.obj (.op i)) :
    y ∈ largestOpen P U i ↔
      ∃ V : TopologicalSpace.Opens (P.obj (.op i)),
        projectiveLimitProj P i ⁻¹' (V : Set (P.obj (.op i))) ⊆
          (U : Set (projectiveLimitObj P)) ∧ y ∈ V := by
  simp [largestOpen]

/-- Maximality of `largestOpen P U i`: any open subset of `P.obj (.op i)` whose preimage lies in
$U$ is contained in `largestOpen P U i`. -/
theorem le_largestOpen_of_preimage_subset (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) (i : I)
    {V : TopologicalSpace.Opens (P.obj (.op i))}
    (hV : projectiveLimitProj P i ⁻¹' (V : Set (P.obj (.op i))) ⊆
      (U : Set (projectiveLimitObj P))) :
    V ≤ largestOpen P U i :=
  le_sSup hV

/-- The preimage of `largestOpen P U i` under `projectiveLimitProj P i` is contained in $U$. -/
theorem proj_preimage_largestOpen_subset (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) (i : I) :
    projectiveLimitProj P i ⁻¹' (largestOpen P U i : Set (P.obj (.op i))) ⊆
      (U : Set (projectiveLimitObj P)) := by
  intro x hx
  rw [Set.mem_preimage, SetLike.mem_coe, mem_largestOpen_iff] at hx
  obtain ⟨V, hVU, hxV⟩ := hx
  exact hVU hxV

/-- Bonding preimages of `largestOpen` are monotone in the index. -/
theorem comap_bonding_largestOpen_le (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) {i j : I} (h : i ≤ j) :
    TopologicalSpace.Opens.comap (projectiveBonding P h).hom (largestOpen P U i) ≤
      largestOpen P U j := by
  apply le_largestOpen_of_preimage_subset P U j
  intro x hx
  change (projectiveBonding P h) (projectiveLimitProj P j x) ∈ largestOpen P U i at hx
  rw [projectiveBonding_proj_apply P h x] at hx
  exact proj_preimage_largestOpen_subset P U i hx

/-- Preimages of `largestOpen P U i` along projections increase monotonically with $i$. -/
theorem proj_preimage_largestOpen_mono (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) {i j : I} (h : i ≤ j) :
    projectiveLimitProj P i ⁻¹' (largestOpen P U i : Set (P.obj (.op i))) ⊆
      projectiveLimitProj P j ⁻¹' (largestOpen P U j : Set (P.obj (.op j))) := by
  intro x hx
  have hx' : projectiveLimitProj P j x ∈
      TopologicalSpace.Opens.comap (projectiveBonding P h).hom (largestOpen P U i) := by
    change (projectiveBonding P h) (projectiveLimitProj P j x) ∈ largestOpen P U i
    rw [projectiveBonding_proj_apply P h x]
    exact hx
  exact comap_bonding_largestOpen_le P U h hx'

private theorem exists_upper_bound_finset [IsDirectedOrder I] [Nonempty I] (F : Finset I) :
    ∃ k : I, ∀ i ∈ F, i ≤ k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨Classical.arbitrary I, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, ham, hkm⟩ := exists_ge_ge a k
    refine ⟨m, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ham
    · exact (hk i his).trans hkm

/-- Every open subset $U$ of the projective limit over a directed nonempty preorder is the union of
the preimages `projectiveLimitProj P i ⁻¹' largestOpen P U i`. -/
theorem iUnion_proj_preimage_largestOpen [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) (U : TopologicalSpace.Opens (projectiveLimitObj P)) :
    (⋃ i : I, projectiveLimitProj P i ⁻¹' (largestOpen P U i : Set (P.obj (.op i)))) =
      (U : Set (projectiveLimitObj P)) := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ proj_preimage_largestOpen_subset P U i) ?_
  intro x hx
  obtain ⟨W, hWopen, hWpre⟩ := isOpen_induced_iff.mp U.isOpen
  have hxW : x.1 ∈ W := by
    have : x ∈ Subtype.val ⁻¹' W := hWpre.symm ▸ hx
    exact this
  obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hWopen x.1 hxW
  obtain ⟨k, hk⟩ := exists_upper_bound_finset F
  let f : I → Set (P.obj (.op k)) := fun i ↦
    if hi : i ∈ F then projectiveBonding P (hk i hi) ⁻¹' u i else Set.univ
  let V : TopologicalSpace.Opens (P.obj (.op k)) :=
    ⟨⋂ i ∈ (F : Set I), f i,
      F.finite_toSet.isOpen_biInter fun i hi ↦ by
        simp only [f, Finset.mem_coe.mp hi, ↓reduceDIte]
        exact (hu i hi).1.preimage (projectiveBonding P (hk i hi)).hom.continuous⟩
  have hVU : projectiveLimitProj P k ⁻¹' (V : Set (P.obj (.op k))) ⊆
      (U : Set (projectiveLimitObj P)) := by
    intro y hy
    have hyW : y.1 ∈ W := by
      apply hpi
      intro i hi
      have hyi := Set.mem_iInter₂.mp hy i hi
      simp only [f, Finset.mem_coe.mp hi, ↓reduceDIte, Set.mem_preimage] at hyi
      change (projectiveBonding P (hk i hi)) (projectiveLimitProj P k y) ∈ u i at hyi
      rwa [projectiveBonding_proj_apply P (hk i hi) y] at hyi
    exact (Set.ext_iff.mp hWpre y).mp hyW
  have hxV : projectiveLimitProj P k x ∈ V := by
    refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    have hi' : i ∈ F := Finset.mem_coe.mp hi
    simp only [f, hi', ↓reduceDIte, Set.mem_preimage]
    change projectiveBonding P (hk i hi') (projectiveLimitProj P k x) ∈ u i
    rw [projectiveBonding_proj_apply P (hk i hi') x]
    exact (hu i hi').2
  exact Set.mem_iUnion.mpr ⟨k, le_largestOpen_of_preimage_subset P U k hVU hxV⟩

/-- The family of open preimages `Opens.comap (projectiveLimitProj P i).hom (largestOpen P U i)` is
directed. -/
theorem directed_proj_preimage_largestOpen [IsDirectedOrder I] (P : Iᵒᵖ ⥤ TopCat.{u})
    (U : TopologicalSpace.Opens (projectiveLimitObj P)) :
    Directed (· ≤ ·) (fun i : I ↦
      TopologicalSpace.Opens.comap (projectiveLimitProj P i).hom (largestOpen P U i)) := by
  intro i j
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨k, proj_preimage_largestOpen_mono P U hik, proj_preimage_largestOpen_mono P U hjk⟩

/-- In the frame `Opens (projectiveLimitObj P)`, every open set $U$ is the directed supremum of the
open preimages `Opens.comap (projectiveLimitProj P i).hom (largestOpen P U i)`. -/
theorem sSup_range_proj_preimage_largestOpen [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) (U : TopologicalSpace.Opens (projectiveLimitObj P)) :
    sSup (Set.range (fun i : I ↦
      TopologicalSpace.Opens.comap (projectiveLimitProj P i).hom (largestOpen P U i))) = U := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_sSup, Set.biUnion_range]
  exact iUnion_proj_preimage_largestOpen P U

/-- The preimages of open sets under the canonical projections form a topological basis for the
projective limit over any directed nonempty preorder. -/
theorem isTopologicalBasis_proj_preimage [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    TopologicalSpace.IsTopologicalBasis
      { S : Set (projectiveLimitObj P) | ∃ (i : I) (V : TopologicalSpace.Opens (P.obj (.op i))),
        S = projectiveLimitProj P i ⁻¹' (V : Set (P.obj (.op i))) } := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro S ⟨i, V, rfl⟩
    exact V.isOpen.preimage (projectiveLimitProj P i).hom.continuous
  · intro x U hx hU
    let Uo : TopologicalSpace.Opens (projectiveLimitObj P) := ⟨U, hU⟩
    have hx' : x ∈ ⋃ i : I,
        projectiveLimitProj P i ⁻¹' (largestOpen P Uo i : Set (P.obj (.op i))) := by
      rwa [iUnion_proj_preimage_largestOpen P Uo]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
    exact ⟨projectiveLimitProj P i ⁻¹' (largestOpen P Uo i : Set (P.obj (.op i))),
      ⟨i, largestOpen P Uo i, rfl⟩, hi, proj_preimage_largestOpen_subset P Uo i⟩

/-! ### 5. $\omega$-Projective Systems and Nonemptiness -/

/-- A preorder $I$ is *$\omega$-projective* if it has a countable cofinal subset. -/
@[expose]
def IsOmegaProjective (J : Type*) [Preorder J] : Prop :=
  ∃ C : Set J, C.Countable ∧ ∀ i : J, ∃ c ∈ C, i ≤ c

/-- Definitional unfolding of `TopCat.IsOmegaProjective`. -/
theorem isOmegaProjective_def (J : Type*) [Preorder J] :
    IsOmegaProjective J = (∃ C : Set J, C.Countable ∧ ∀ i : J, ∃ c ∈ C, i ≤ c) :=
  rfl

/-- Unfolding equivalence for `TopCat.IsOmegaProjective`. -/
@[simp, grind =]
theorem isOmegaProjective_iff (J : Type*) [Preorder J] :
    IsOmegaProjective J ↔ ∃ C : Set J, C.Countable ∧ ∀ i : J, ∃ c ∈ C, i ≤ c :=
  Iff.rfl

private theorem exists_coherent_along_chain (P : Iᵒᵖ ⥤ TopCat.{u}) (a : ℕ → I)
    (ha : Monotone a) (hne : ∀ n : ℕ, Nonempty (P.obj (.op (a n))))
    (hsurj : ∀ n : ℕ, Function.Surjective (projectiveBonding P (ha (Nat.le_succ n)))) :
    ∃ y : ∀ n : ℕ, P.obj (.op (a n)),
      ∀ ⦃m n : ℕ⦄ (h : m ≤ n), projectiveBonding P (ha h) (y n) = y m := by
  let y : ∀ n : ℕ, P.obj (.op (a n)) :=
    Nat.rec (Classical.choice (hne 0)) fun n yn ↦ Classical.choose (hsurj n yn)
  have hstep : ∀ n : ℕ, projectiveBonding P (ha (Nat.le_succ n)) (y (n + 1)) = y n := fun n ↦
    Classical.choose_spec (hsurj n (y n))
  refine ⟨y, fun m n hmn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m ≤ m + k := Nat.le_add_right m k
    have h2 : m + k ≤ m + k + 1 := Nat.le_succ (m + k)
    calc
      projectiveBonding P (ha (h1.trans h2)) (y (m + k + 1))
          = projectiveBonding P (ha h1) (projectiveBonding P (ha h2) (y (m + k + 1))) :=
            (projectiveBonding_comp_apply P (ha h1) (ha h2) (y (m + k + 1))).symm
      _ = projectiveBonding P (ha h1) (y (m + k)) := by rw [hstep (m + k)]
      _ = y m := ih h1

/-- Nonemptiness of the projective limit for a projective diagram indexed by `ULift ℕ` with
nonempty objects and surjective bonding maps. -/
theorem nonempty_projectiveLimitCarrier_of_uliftNat_surjective
    (P : (ULift.{u} ℕ)ᵒᵖ ⥤ TopCat.{u})
    (hne : ∀ n : ULift.{u} ℕ, Nonempty (P.obj (.op n)))
    (hsurj : ∀ ⦃m n : ULift.{u} ℕ⦄ (h : m ≤ n), Function.Surjective (projectiveBonding P h)) :
    Nonempty (projectiveLimitCarrier P) := by
  have ha : Monotone (ULift.up : ℕ → ULift.{u} ℕ) := fun _ _ h ↦ h
  obtain ⟨y, hy⟩ :=
    exists_coherent_along_chain P ULift.up ha (fun n ↦ hne (.up n))
      (fun n ↦ hsurj (ha (Nat.le_succ n)))
  exact ⟨⟨fun n ↦ y n.down, fun i j h ↦ hy h⟩⟩

/-- Nonemptiness of the projective limit for a projective diagram indexed by $\mathbb{N}$ with
nonempty objects and surjective bonding maps. -/
theorem nonempty_projectiveLimitCarrier_of_nat_surjective
    (P : ℕᵒᵖ ⥤ TopCat.{0})
    (hne : ∀ n : ℕ, Nonempty (P.obj (.op n)))
    (hsurj : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), Function.Surjective (projectiveBonding P h)) :
    Nonempty (projectiveLimitCarrier P) := by
  obtain ⟨y, hy⟩ :=
    exists_coherent_along_chain P id monotone_id hne (fun n ↦ hsurj (Nat.le_succ n))
  exact ⟨⟨y, fun _ _ h ↦ hy h⟩⟩

/-- Nonemptiness of the projective limit for any projective diagram over an $\omega$-projective
directed nonempty preorder with nonempty objects and surjective bonding maps. -/
theorem nonempty_projectiveLimitCarrier_of_isOmegaProjective_surjective
    [IsDirectedOrder I] [Nonempty I] (P : Iᵒᵖ ⥤ TopCat.{u}) (hω : IsOmegaProjective I)
    (hne : ∀ i : I, Nonempty (P.obj (.op i)))
    (hsurj : ∀ ⦃i j : I⦄ (h : i ≤ j), Function.Surjective (projectiveBonding P h)) :
    Nonempty (projectiveLimitCarrier P) := by
  obtain ⟨C, hCcount, hCcof⟩ := hω
  obtain ⟨c₀, hc₀, _⟩ := hCcof (Classical.arbitrary I)
  have hCne : C.Nonempty := ⟨c₀, hc₀⟩
  obtain ⟨e, he⟩ := hCcount.exists_eq_range hCne
  let a : ℕ → I :=
    Nat.rec (e 0) fun n an ↦ Classical.choose (exists_ge_ge an (e (n + 1)))
  have ha_step : ∀ n : ℕ, a n ≤ a (n + 1) := fun n ↦
    (Classical.choose_spec (exists_ge_ge (a n) (e (n + 1)))).1
  have ha_ge_e : ∀ n : ℕ, e n ≤ a n := by
    intro n
    cases n with
    | zero => exact le_refl (e 0)
    | succ n => exact (Classical.choose_spec (exists_ge_ge (a n) (e (n + 1)))).2
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
  have ha_cof : ∀ i : I, ∃ n : ℕ, i ≤ a n := by
    intro i
    obtain ⟨c, hc, hic⟩ := hCcof i
    rw [he] at hc
    obtain ⟨n, rfl⟩ := hc
    exact ⟨n, hic.trans (ha_ge_e n)⟩
  obtain ⟨y, hy⟩ :=
    exists_coherent_along_chain P a ha_mono (fun n ↦ hne (a n))
      (fun n ↦ hsurj (ha_mono (Nat.le_succ n)))
  let idx : I → ℕ := fun i ↦ Classical.choose (ha_cof i)
  have hidx : ∀ i : I, i ≤ a (idx i) := fun i ↦ Classical.choose_spec (ha_cof i)
  refine ⟨⟨fun i ↦ projectiveBonding P (hidx i) (y (idx i)), fun i j hij ↦ ?_⟩⟩
  let N : ℕ := max (idx i) (idx j)
  have hiN : idx i ≤ N := le_max_left _ _
  have hjN : idx j ≤ N := le_max_right _ _
  calc
    projectiveBonding P hij (projectiveBonding P (hidx j) (y (idx j)))
        = projectiveBonding P hij
            (projectiveBonding P (hidx j) (projectiveBonding P (ha_mono hjN) (y N))) := by
          rw [hy hjN]
    _ = projectiveBonding P (hij.trans ((hidx j).trans (ha_mono hjN))) (y N) := by
          rw [projectiveBonding_comp_apply, projectiveBonding_comp_apply]
    _ = projectiveBonding P ((hidx i).trans (ha_mono hiN)) (y N) := rfl
    _ = projectiveBonding P (hidx i) (projectiveBonding P (ha_mono hiN) (y N)) :=
          (projectiveBonding_comp_apply P (hidx i) (ha_mono hiN) (y N)).symm
    _ = projectiveBonding P (hidx i) (y (idx i)) := by rw [hy hiN]

/-! ### 6. Comparison Maps, Limit Preservation, and $R$-Nice Endofunctors -/

/-- The canonical comparison morphism $T(\varprojlim P) \to \varprojlim (T \circ P)$ induced by the
projections of $P$. -/
@[expose]
def projectiveComparisonMap (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u}) :
    T.obj (projectiveLimitObj P) ⟶ projectiveLimitObj (P ⋙ T) :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨fun i ↦ T.map (projectiveLimitProj P i) x, fun i j h ↦ by
        change (T.map (projectiveLimitProj P j) ≫ T.map (projectiveBonding P h)) x =
          T.map (projectiveLimitProj P i) x
        rw [← T.map_comp, projectiveLimitProj_comp_bonding]⟩,
      Continuous.subtype_mk
        (continuous_pi fun i ↦ (T.map (projectiveLimitProj P i)).hom.continuous) _⟩

/-- Coordinatewise evaluation of `TopCat.projectiveComparisonMap`. -/
@[simp, grind =]
theorem projectiveComparisonMap_apply_val (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u})
    (x : T.obj (projectiveLimitObj P)) (i : I) :
    (projectiveComparisonMap T P x).1 i = T.map (projectiveLimitProj P i) x :=
  TopCat.ofHom_apply _ x

/-- Composing `projectiveComparisonMap T P` with the $i$-th limit projection yields
`T.map (projectiveLimitProj P i)`. -/
@[simp, grind =]
theorem projectiveComparisonMap_comp_proj (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u})
    (i : I) :
    projectiveComparisonMap T P ≫ projectiveLimitProj (P ⋙ T) i =
      T.map (projectiveLimitProj P i) := by
  ext x
  simp only [TopCat.comp_app, projectiveLimitProj_apply, projectiveComparisonMap_apply_val]

/-- Uniqueness of the comparison map from its projection equations. -/
theorem projectiveComparisonMap_unique (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u})
    {g : T.obj (projectiveLimitObj P) ⟶ projectiveLimitObj (P ⋙ T)}
    (hg : ∀ i : I, g ≫ projectiveLimitProj (P ⋙ T) i = T.map (projectiveLimitProj P i)) :
    g = projectiveComparisonMap T P := by
  ext x
  apply Subtype.ext
  funext i
  have hgi := ConcreteCategory.congr_hom (hg i) x
  simpa only [TopCat.comp_app, projectiveLimitProj_apply,
    projectiveComparisonMap_apply_val] using hgi

/-- An endofunctor $T$ *preserves the projective limit* of $P$ if the canonical comparison map
$T(\varprojlim P) \to \varprojlim (T \circ P)$ is an isomorphism in `TopCat`. -/
@[expose]
def PreservesProjectiveLimit (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u}) : Prop :=
  IsIso (projectiveComparisonMap T P)

/-- Definitional unfolding of `TopCat.PreservesProjectiveLimit`. -/
theorem preservesProjectiveLimit_def (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u}) :
    PreservesProjectiveLimit T P = IsIso (projectiveComparisonMap T P) :=
  rfl

/-- Unfolding equivalence for `TopCat.PreservesProjectiveLimit`. -/
@[simp, grind =]
theorem preservesProjectiveLimit_iff (T : TopCat.{u} ⥤ TopCat.{u}) (P : Iᵒᵖ ⥤ TopCat.{u}) :
    PreservesProjectiveLimit T P ↔ IsIso (projectiveComparisonMap T P) :=
  Iff.rfl

/-- Preservation of a projective limit is equivalent to the comparison map being a homeomorphism. -/
theorem preservesProjectiveLimit_iff_isHomeomorph (T : TopCat.{u} ⥤ TopCat.{u})
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    PreservesProjectiveLimit T P ↔ IsHomeomorph (projectiveComparisonMap T P) :=
  TopCat.isIso_iff_isHomeomorph (projectiveComparisonMap T P)

/-- Equivalence between `PreservesProjectiveLimit` and `T.mapCone (projectiveLimitCone P)` being a
limit cone. -/
theorem preservesProjectiveLimit_iff_isLimit_mapCone (T : TopCat.{u} ⥤ TopCat.{u})
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    PreservesProjectiveLimit T P ↔
      Nonempty (Limits.IsLimit (T.mapCone (projectiveLimitCone P))) := by
  constructor
  · intro hiso
    rw [preservesProjectiveLimit_iff] at hiso
    let e : T.obj (projectiveLimitObj P) ≅ projectiveLimitObj (P ⋙ T) :=
      asIso (projectiveComparisonMap T P)
    refine ⟨Limits.IsLimit.ofIsoLimit (projectiveLimitConeIsLimit (P ⋙ T)) ?_⟩
    exact Limits.Cone.ext e.symm fun i ↦ by
      simp only [projectiveLimitCone_π_app, Functor.mapCone_π_app]
      change projectiveLimitProj (P ⋙ T) i.unop =
        inv (projectiveComparisonMap T P) ≫ T.map (projectiveLimitProj P i.unop)
      rw [← projectiveComparisonMap_comp_proj T P i.unop, IsIso.inv_hom_id_assoc]
  · rintro ⟨hc⟩
    let φ : projectiveLimitObj (P ⋙ T) ⟶ T.obj (projectiveLimitObj P) :=
      hc.lift (projectiveLimitCone (P ⋙ T))
    have hcomp1 : projectiveComparisonMap T P ≫ φ = 𝟙 (T.obj (projectiveLimitObj P)) := by
      apply hc.hom_ext
      intro i
      simp only [Functor.mapCone_π_app, projectiveLimitCone_π_app]
      have hfac : φ ≫ T.map (projectiveLimitProj P i.unop) =
          projectiveLimitProj (P ⋙ T) i.unop :=
        hc.fac (projectiveLimitCone (P ⋙ T)) i
      calc
        (projectiveComparisonMap T P ≫ φ) ≫ T.map (projectiveLimitProj P i.unop)
            = projectiveComparisonMap T P ≫ (φ ≫ T.map (projectiveLimitProj P i.unop)) :=
              Category.assoc _ _ _
        _ = projectiveComparisonMap T P ≫ projectiveLimitProj (P ⋙ T) i.unop := by rw [hfac]
        _ = T.map (projectiveLimitProj P i.unop) := projectiveComparisonMap_comp_proj T P i.unop
        _ = 𝟙 (T.obj (projectiveLimitObj P)) ≫ T.map (projectiveLimitProj P i.unop) :=
              (Category.id_comp _).symm
    have hcomp2 : φ ≫ projectiveComparisonMap T P = 𝟙 (projectiveLimitObj (P ⋙ T)) := by
      apply (projectiveLimitConeIsLimit (P ⋙ T)).hom_ext
      intro i
      simp only [projectiveLimitCone_π_app]
      calc
        (φ ≫ projectiveComparisonMap T P) ≫ projectiveLimitProj (P ⋙ T) i.unop
            = φ ≫ (projectiveComparisonMap T P ≫ projectiveLimitProj (P ⋙ T) i.unop) :=
              Category.assoc _ _ _
        _ = φ ≫ T.map (projectiveLimitProj P i.unop) := by
              rw [projectiveComparisonMap_comp_proj]
        _ = projectiveLimitProj (P ⋙ T) i.unop := hc.fac (projectiveLimitCone (P ⋙ T)) i
        _ = 𝟙 (projectiveLimitObj (P ⋙ T)) ≫ projectiveLimitProj (P ⋙ T) i.unop :=
              (Category.id_comp _).symm
    exact ⟨⟨φ, hcomp1, hcomp2⟩⟩

end ProjectiveLimits

/-- An endofunctor $T : \mathbf{Top} \to \mathbf{Top}$ is *$R$-nice* if there is a family of
subbasis constructors $B_X : R \to \mathcal{O}(X) \to \mathcal{O}(T(X))$ generating the topology on
each $T(X)$, Scott-continuous in the open-set argument, and natural with respect to preimages
along continuous maps. -/
@[expose]
def IsRNiceFunctor (R : Type w) (T : TopCat.{u} ⥤ TopCat.{u}) : Prop :=
  ∃ B : ∀ (X : TopCat.{u}), R → TopologicalSpace.Opens X → TopologicalSpace.Opens (T.obj X),
    (∀ X : TopCat.{u}, (T.obj X).str =
      TopologicalSpace.generateFrom
        { S : Set (T.obj X) | ∃ (r : R) (U : TopologicalSpace.Opens X),
          S = (B X r U : Set (T.obj X)) }) ∧
    (∀ (X : TopCat.{u}) (r : R), ScottContinuous (B X r)) ∧
    (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (r : R) (V : TopologicalSpace.Opens Y),
      T.map f ⁻¹' (B Y r V : Set (T.obj Y)) =
        (B X r (TopologicalSpace.Opens.comap f.hom V) : Set (T.obj X)))

/-- Definitional unfolding of `TopCat.IsRNiceFunctor`. -/
theorem isRNiceFunctor_def (R : Type w) (T : TopCat.{u} ⥤ TopCat.{u}) :
    IsRNiceFunctor R T =
      (∃ B : ∀ (X : TopCat.{u}), R → TopologicalSpace.Opens X → TopologicalSpace.Opens (T.obj X),
        (∀ X : TopCat.{u}, (T.obj X).str =
          TopologicalSpace.generateFrom
            { S : Set (T.obj X) | ∃ (r : R) (U : TopologicalSpace.Opens X),
              S = (B X r U : Set (T.obj X)) }) ∧
        (∀ (X : TopCat.{u}) (r : R), ScottContinuous (B X r)) ∧
        (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (r : R) (V : TopologicalSpace.Opens Y),
          T.map f ⁻¹' (B Y r V : Set (T.obj Y)) =
            (B X r (TopologicalSpace.Opens.comap f.hom V) : Set (T.obj X)))) :=
  rfl

/-- Unfolding equivalence for `TopCat.IsRNiceFunctor`. -/
@[simp, grind =]
theorem isRNiceFunctor_iff {R : Type w} {T : TopCat.{u} ⥤ TopCat.{u}} :
    IsRNiceFunctor R T ↔
      ∃ B : ∀ (X : TopCat.{u}), R → TopologicalSpace.Opens X → TopologicalSpace.Opens (T.obj X),
        (∀ X : TopCat.{u}, (T.obj X).str =
          TopologicalSpace.generateFrom
            { S : Set (T.obj X) | ∃ (r : R) (U : TopologicalSpace.Opens X),
              S = (B X r U : Set (T.obj X)) }) ∧
        (∀ (X : TopCat.{u}) (r : R), ScottContinuous (B X r)) ∧
        (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (r : R) (V : TopologicalSpace.Opens Y),
          T.map f ⁻¹' (B Y r V : Set (T.obj Y)) =
            (B X r (TopologicalSpace.Opens.comap f.hom V) : Set (T.obj X))) :=
  Iff.rfl

/-- An endofunctor $T : \mathbf{Top} \to \mathbf{Top}$ is *nice* if it is $R$-nice for some
parameter type $R$ in the same universe. -/
@[expose]
def IsNiceFunctor (T : TopCat.{u} ⥤ TopCat.{u}) : Prop :=
  ∃ (R : Type u), IsRNiceFunctor R T

/-- Definitional unfolding of `TopCat.IsNiceFunctor`. -/
theorem isNiceFunctor_def (T : TopCat.{u} ⥤ TopCat.{u}) :
    IsNiceFunctor T = (∃ (R : Type u), IsRNiceFunctor R T) :=
  rfl

/-- Unfolding equivalence for `TopCat.IsNiceFunctor`. -/
@[simp, grind =]
theorem isNiceFunctor_iff {T : TopCat.{u} ⥤ TopCat.{u}} :
    IsNiceFunctor T ↔ ∃ (R : Type u), IsRNiceFunctor R T :=
  Iff.rfl

/-- For any $R$-nice endofunctor $T$ and any projective diagram $P$ over a directed nonempty
preorder, the canonical comparison map $T(\varprojlim P) \to \varprojlim (T \circ P)$ is full. -/
theorem IsRNiceFunctor.isFullMap_comparisonMap {R : Type w} {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsRNiceFunctor R T) {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    TopologicalSpace.IsFullMap (projectiveComparisonMap T P) := by
  obtain ⟨B, hgen, hscott, hnat⟩ := hT
  refine TopologicalSpace.isFullMap_of_generateFrom (hgen (projectiveLimitObj P)) ?_
  rintro S ⟨r, U, rfl⟩
  let g : I → TopologicalSpace.Opens (projectiveLimitObj P) :=
    fun i ↦ TopologicalSpace.Opens.comap (projectiveLimitProj P i).hom (largestOpen P U i)
  have hDne : (Set.range g).Nonempty := Set.range_nonempty g
  have hDdir : DirectedOn (· ≤ ·) (Set.range g) :=
    directedOn_range.mpr (directed_proj_preimage_largestOpen P U)
  have hDlub : IsLUB (Set.range g) U := by
    rw [← sSup_range_proj_preimage_largestOpen P U]
    exact isLUB_sSup (Set.range g)
  have hBlub :
      IsLUB (B (projectiveLimitObj P) r '' Set.range g) (B (projectiveLimitObj P) r U) :=
    hscott (projectiveLimitObj P) r hDne hDdir hDlub
  have hBeq :
      B (projectiveLimitObj P) r U = sSup (B (projectiveLimitObj P) r '' Set.range g) :=
    hBlub.sSup_eq.symm
  let W : Set (projectiveLimitObj (P ⋙ T)) :=
    ⋃ i : I, projectiveLimitProj (P ⋙ T) i ⁻¹'
      (B (P.obj (.op i)) r (largestOpen P U i) : Set (T.obj (P.obj (.op i))))
  have hWopen : IsOpen W :=
    isOpen_iUnion fun i ↦
      (B (P.obj (.op i)) r (largestOpen P U i)).isOpen.preimage
        (projectiveLimitProj (P ⋙ T) i).hom.continuous
  refine ⟨W, hWopen, ?_⟩
  rw [hBeq, TopologicalSpace.Opens.coe_sSup, Set.biUnion_image, Set.biUnion_range,
    Set.preimage_iUnion]
  refine Set.iUnion_congr fun i ↦ ?_
  rw [← hnat (projectiveLimitProj P i) r (largestOpen P U i)]
  ext x
  change T.map (projectiveLimitProj P i) x ∈ B (P.obj (.op i)) r (largestOpen P U i) ↔
    projectiveLimitProj (P ⋙ T) i (projectiveComparisonMap T P x) ∈
      B (P.obj (.op i)) r (largestOpen P U i)
  simp only [projectiveLimitProj_apply, projectiveComparisonMap_apply_val]

/-- For any $R$-nice endofunctor $T$ and directed nonempty projective diagram $P$, the comparison
map is topologically inducing. -/
theorem IsRNiceFunctor.isInducing_comparisonMap {R : Type w} {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsRNiceFunctor R T) {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    Topology.IsInducing (projectiveComparisonMap T P) :=
  (TopologicalSpace.isFullMap_iff_isInducing (projectiveComparisonMap T P).hom.continuous).mp
    (hT.isFullMap_comparisonMap P)

/-- For any $R$-nice endofunctor $T$ and directed nonempty projective diagram $P$ with
$T_0$ space $T(\varprojlim P)$, the comparison map is a topological embedding. -/
theorem IsRNiceFunctor.isEmbedding_comparisonMap {R : Type w} {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsRNiceFunctor R T) {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) [T0Space (T.obj (projectiveLimitObj P))] :
    Topology.IsEmbedding (projectiveComparisonMap T P) :=
  TopologicalSpace.isEmbedding_of_isFullMap_of_t0Space
    (projectiveComparisonMap T P).hom.continuous (hT.isFullMap_comparisonMap P)

/-- Corollary for `IsNiceFunctor`: the comparison map is full. -/
theorem IsNiceFunctor.isFullMap_comparisonMap {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsNiceFunctor T) {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    TopologicalSpace.IsFullMap (projectiveComparisonMap T P) :=
  let ⟨_, hR⟩ := hT
  hR.isFullMap_comparisonMap P

/-- Corollary for `IsNiceFunctor`: the comparison map is topologically inducing. -/
theorem IsNiceFunctor.isInducing_comparisonMap {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsNiceFunctor T) {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) :
    Topology.IsInducing (projectiveComparisonMap T P) :=
  let ⟨_, hR⟩ := hT
  hR.isInducing_comparisonMap P

/-- Corollary for `IsNiceFunctor`: the comparison map is a topological embedding when
$T(\varprojlim P)$ is $T_0$. -/
theorem IsNiceFunctor.isEmbedding_comparisonMap {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsNiceFunctor T) {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) [T0Space (T.obj (projectiveLimitObj P))] :
    Topology.IsEmbedding (projectiveComparisonMap T P) :=
  let ⟨_, hR⟩ := hT
  hR.isEmbedding_comparisonMap P

/-! ### 7. Embedding-Projection Systems -/

/-- A projective diagram `P : Iᵒᵖ ⥤ TopCat.{u}` is an *embedding-projection system* (ep-system) if
every bonding map `P.map (homOfLE h).op` is a topological projection (admits a continuous embedding
forming an ep-pair with it). -/
@[expose]
def IsEPSystem {I : Type u} [Preorder I] (P : Iᵒᵖ ⥤ TopCat.{u}) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≤ j), TopologicalSpace.IsProjection (P.map (homOfLE h).op).hom

/-- Definitional unfolding of `TopCat.IsEPSystem`. -/
theorem isEPSystem_def {I : Type u} [Preorder I] (P : Iᵒᵖ ⥤ TopCat.{u}) :
    IsEPSystem P =
      (∀ ⦃i j : I⦄ (h : i ≤ j), TopologicalSpace.IsProjection (P.map (homOfLE h).op).hom) :=
  rfl

/-- Unfolding equivalence for `TopCat.IsEPSystem`. -/
@[simp, grind =]
theorem isEPSystem_iff {I : Type u} [Preorder I] {P : Iᵒᵖ ⥤ TopCat.{u}} :
    IsEPSystem P ↔
      ∀ ⦃i j : I⦄ (h : i ≤ j), TopologicalSpace.IsProjection (P.map (homOfLE h).op).hom :=
  Iff.rfl

/-- Every bonding map in an ep-system is a projection. -/
theorem IsEPSystem.isProjection_bonding {I : Type u} [Preorder I] {P : Iᵒᵖ ⥤ TopCat.{u}}
    (hP : IsEPSystem P) {i j : I} (h : i ≤ j) :
    TopologicalSpace.IsProjection (projectiveBonding P h).hom :=
  hP h

/-- Every bonding map in an ep-system is surjective. -/
theorem IsEPSystem.bonding_surjective {I : Type u} [Preorder I] {P : Iᵒᵖ ⥤ TopCat.{u}}
    (hP : IsEPSystem P) {i j : I} (h : i ≤ j) :
    Function.Surjective (projectiveBonding P h) :=
  (hP h).surjective

/-- Nonemptiness of the projective limit of any $\omega$-projective ep-system with nonempty objects.
-/
theorem IsEPSystem.nonempty_projectiveLimitCarrier_of_isOmegaProjective
    {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] {P : Iᵒᵖ ⥤ TopCat.{u}}
    (hP : IsEPSystem P) (hω : IsOmegaProjective I)
    (hne : ∀ i : I, Nonempty (P.obj (.op i))) :
    Nonempty (projectiveLimitCarrier P) :=
  nonempty_projectiveLimitCarrier_of_isOmegaProjective_surjective P hω hne
    (fun _ _ h ↦ hP.bonding_surjective h)

/-- Every constant projective diagram `(Functor.const Iᵒᵖ).obj X` is an ep-system. -/
theorem IsEPSystem.const (I : Type u) [Preorder I] (X : TopCat.{u}) :
    IsEPSystem ((Functor.const Iᵒᵖ).obj X) :=
  fun _ _ _ ↦ TopologicalSpace.isProjection_id X

/-- A *coherent embedding-projection system* (diagram in $\mathbf{Top}^{\mathrm{ep}}$) over a
preorder $I$ bundles a projective diagram `diagram : Iᵒᵖ ⥤ TopCat.{u}` together with functorial
embedding morphisms `emb` along $i \le j$ such that `(emb h, projectiveBonding diagram h)` is an
ep-pair for every $i \le j$. -/
structure EPDiagram (I : Type u) [Preorder I] where
  /-- Underlying projective diagram of spaces and projection bonding maps. -/
  diagram : Iᵒᵖ ⥤ TopCat.{u}
  /-- Covariant family of embedding morphisms along $i \le j$. -/
  emb : ∀ ⦃i j : I⦄, i ≤ j → (diagram.obj (.op i) ⟶ diagram.obj (.op j))
  /-- Each `(emb h, projectiveBonding diagram h)` is an embedding-projection pair. -/
  isEPPair : ∀ ⦃i j : I⦄ (h : i ≤ j),
    TopologicalSpace.IsEPPair (emb h).hom (projectiveBonding diagram h).hom
  /-- Functoriality of embeddings on reflexive inequalities $i \le i$. -/
  emb_refl : ∀ (i : I) (h : i ≤ i), emb h = 𝟙 (diagram.obj (.op i))
  /-- Functoriality of embeddings under composition $i \le j \le k$. -/
  emb_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k),
    emb hij ≫ emb hjk = emb (hij.trans hjk)

/-- Constant coherent ep-system on a topological space `X`. -/
@[expose]
def EPDiagram.const (I : Type u) [Preorder I] (X : TopCat.{u}) : EPDiagram I where
  diagram := (Functor.const Iᵒᵖ).obj X
  emb _ _ _ := 𝟙 X
  isEPPair _ _ _ := TopologicalSpace.isEPPair_id X
  emb_refl _ _ := rfl
  emb_comp _ _ _ _ _ := Category.id_comp (𝟙 X)

/-- A projective diagram `P : Iᵒᵖ ⥤ TopCat.{u}` is a *coherent ep-system* if it admits a
functorial family of embedding morphisms `e` such that `(e h, projectiveBonding P h)` is an
ep-pair for all $i \le j$, `e h = 𝟙 _` for $i \le i$, and `e hij ≫ e hjk = e (hij.trans hjk)` for
$i \le j \le k$. -/
@[expose]
def IsCoherentEPSystem {I : Type u} [Preorder I] (P : Iᵒᵖ ⥤ TopCat.{u}) : Prop :=
  ∃ e : ∀ ⦃i j : I⦄, i ≤ j → (P.obj (.op i) ⟶ P.obj (.op j)),
    (∀ ⦃i j : I⦄ (h : i ≤ j),
      TopologicalSpace.IsEPPair (e h).hom (projectiveBonding P h).hom) ∧
    (∀ (i : I) (h : i ≤ i), e h = 𝟙 (P.obj (.op i))) ∧
    (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k),
      e hij ≫ e hjk = e (hij.trans hjk))

/-- Definitional unfolding of `TopCat.IsCoherentEPSystem`. -/
theorem isCoherentEPSystem_def {I : Type u} [Preorder I] (P : Iᵒᵖ ⥤ TopCat.{u}) :
    IsCoherentEPSystem P =
      (∃ e : ∀ ⦃i j : I⦄, i ≤ j → (P.obj (.op i) ⟶ P.obj (.op j)),
        (∀ ⦃i j : I⦄ (h : i ≤ j),
          TopologicalSpace.IsEPPair (e h).hom (projectiveBonding P h).hom) ∧
        (∀ (i : I) (h : i ≤ i), e h = 𝟙 (P.obj (.op i))) ∧
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k),
          e hij ≫ e hjk = e (hij.trans hjk))) :=
  rfl

/-- Unfolding equivalence for `TopCat.IsCoherentEPSystem`. -/
@[simp, grind =]
theorem isCoherentEPSystem_iff {I : Type u} [Preorder I] {P : Iᵒᵖ ⥤ TopCat.{u}} :
    IsCoherentEPSystem P ↔
      ∃ e : ∀ ⦃i j : I⦄, i ≤ j → (P.obj (.op i) ⟶ P.obj (.op j)),
        (∀ ⦃i j : I⦄ (h : i ≤ j),
          TopologicalSpace.IsEPPair (e h).hom (projectiveBonding P h).hom) ∧
        (∀ (i : I) (h : i ≤ i), e h = 𝟙 (P.obj (.op i))) ∧
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k),
          e hij ≫ e hjk = e (hij.trans hjk)) :=
  Iff.rfl

/-- Every coherent ep-system is in particular an ep-system. -/
theorem IsCoherentEPSystem.isEPSystem {I : Type u} [Preorder I] {P : Iᵒᵖ ⥤ TopCat.{u}}
    (hP : IsCoherentEPSystem P) : IsEPSystem P := by
  obtain ⟨e, hep, _, _⟩ := hP
  intro i j h
  exact ⟨(e h).hom, hep h⟩

/-- Every bundled `EPDiagram` induces a coherent ep-system on its underlying diagram. -/
theorem EPDiagram.isCoherentEPSystem {I : Type u} [Preorder I] (S : EPDiagram I) :
    IsCoherentEPSystem S.diagram :=
  ⟨S.emb, S.isEPPair, S.emb_refl, S.emb_comp⟩

/-- In a diagram of $T_0$ spaces, every ep-system is automatically coherent because each bonding
projection uniquely determines its partner embedding. -/
theorem isCoherentEPSystem_of_isEPSystem_of_t0Space {I : Type u} [Preorder I]
    (P : Iᵒᵖ ⥤ TopCat.{u}) [∀ i : I, T0Space (P.obj (.op i))] (hP : IsEPSystem P) :
    IsCoherentEPSystem P := by
  choose e_hom he_pair using fun ⦃i j : I⦄ (h : i ≤ j) ↦ hP h
  let e : ∀ ⦃i j : I⦄, i ≤ j → (P.obj (.op i) ⟶ P.obj (.op j)) :=
    fun _ _ h ↦ TopCat.ofHom (e_hom h)
  refine ⟨e, fun i j h ↦ he_pair h, ?_, ?_⟩
  · intro i h
    ext x
    have hid : TopologicalSpace.IsEPPair
        (𝟙 (P.obj (.op i)) : P.obj (.op i) ⟶ P.obj (.op i)).hom
        (projectiveBonding P h).hom := by
      rw [projectiveBonding_refl]
      exact TopologicalSpace.isEPPair_id (P.obj (.op i))
    have huniq := (he_pair h).unique_embedding hid
    exact DFunLike.congr_fun huniq x
  · intro i j k hij hjk
    ext x
    have hcomp : TopologicalSpace.IsEPPair
        (e hij ≫ e hjk).hom (projectiveBonding P (hij.trans hjk)).hom := by
      have hpair : TopologicalSpace.IsEPPair ((e hjk).hom.comp (e hij).hom)
          ((projectiveBonding P hij).hom.comp (projectiveBonding P hjk).hom) :=
        (he_pair hij).comp (he_pair hjk)
      have hcomp_hom :
          (projectiveBonding P hij).hom.comp (projectiveBonding P hjk).hom =
            (projectiveBonding P (hij.trans hjk)).hom := by
        ext y
        exact projectiveBonding_comp_apply P hij hjk y
      rwa [hcomp_hom] at hpair
    have huniq := hcomp.unique_embedding (he_pair (hij.trans hjk))
    exact DFunLike.congr_fun huniq x

end TopCat

/-! ### 8. Cone-Relative Natural Retractions -/

namespace CategoryTheory

/-- A *relative natural retraction* of a functor $T : \mathcal{C} \to \mathcal{D}$ onto
$S : \mathcal{C} \to \mathcal{D}$ along a cone $(F, c)$ consists of retraction-section pairs
$(r_X, s_X)$ with $s_X \gg r_X = \mathrm{id}_{S(X)}$ on the cone apex and diagram objects, natural
with respect to all diagram morphisms and cone projections. -/
structure RelativeNaturalRetraction
    {J : Type u₁} [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{v₃} D]
    (F : J ⥤ C) (c : Limits.Cone F) (S T : C ⥤ D) where
  /-- Retraction component at the cone apex. -/
  retPt : T.obj c.pt ⟶ S.obj c.pt
  /-- Section component at the cone apex. -/
  secPt : S.obj c.pt ⟶ T.obj c.pt
  /-- Retraction-section identity at the cone apex. -/
  sec_ret_pt : secPt ≫ retPt = 𝟙 (S.obj c.pt)
  /-- Retraction components on diagram objects. -/
  retObj : ∀ j : J, T.obj (F.obj j) ⟶ S.obj (F.obj j)
  /-- Section components on diagram objects. -/
  secObj : ∀ j : J, S.obj (F.obj j) ⟶ T.obj (F.obj j)
  /-- Retraction-section identities on diagram objects. -/
  sec_ret_obj : ∀ j : J, secObj j ≫ retObj j = 𝟙 (S.obj (F.obj j))
  /-- Naturality of `retObj` along diagram morphisms. -/
  ret_naturality_map : ∀ {i j : J} (u : i ⟶ j),
    T.map (F.map u) ≫ retObj j = retObj i ≫ S.map (F.map u)
  /-- Naturality of `secObj` along diagram morphisms. -/
  sec_naturality_map : ∀ {i j : J} (u : i ⟶ j),
    S.map (F.map u) ≫ secObj j = secObj i ≫ T.map (F.map u)
  /-- Naturality of retractions along cone projections. -/
  ret_naturality_π : ∀ j : J,
    T.map (c.π.app j) ≫ retObj j = retPt ≫ S.map (c.π.app j)
  /-- Naturality of sections along cone projections. -/
  sec_naturality_π : ∀ j : J,
    S.map (c.π.app j) ≫ secObj j = secPt ≫ T.map (c.π.app j)

namespace RelativeNaturalRetraction

variable {J : Type u₁} [Category.{v₁} J]
  {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{v₃} D]

/-- A global natural retraction $(r : T \Rightarrow S, s : S \Rightarrow T)$ restricts to a
cone-relative natural retraction along any cone $(F, c)$. -/
@[expose]
def ofNatTrans {F : J ⥤ C} {c : Limits.Cone F} {S T : C ⥤ D}
    (r : T ⟶ S) (s : S ⟶ T) (hsr : s ≫ r = 𝟙 S) :
    RelativeNaturalRetraction F c S T where
  retPt := r.app c.pt
  secPt := s.app c.pt
  sec_ret_pt := NatTrans.congr_app hsr c.pt
  retObj j := r.app (F.obj j)
  secObj j := s.app (F.obj j)
  sec_ret_obj j := NatTrans.congr_app hsr (F.obj j)
  ret_naturality_map u := r.naturality (F.map u)
  sec_naturality_map u := s.naturality (F.map u)
  ret_naturality_π j := r.naturality (c.π.app j)
  sec_naturality_π j := s.naturality (c.π.app j)

/-- Cone-apex retraction of `ofNatTrans`. -/
@[simp, grind =]
theorem ofNatTrans_retPt {F : J ⥤ C} {c : Limits.Cone F} {S T : C ⥤ D}
    (r : T ⟶ S) (s : S ⟶ T) (hsr : s ≫ r = 𝟙 S) :
    (ofNatTrans (F := F) (c := c) r s hsr).retPt = r.app c.pt :=
  rfl

/-- Cone-apex section of `ofNatTrans`. -/
@[simp, grind =]
theorem ofNatTrans_secPt {F : J ⥤ C} {c : Limits.Cone F} {S T : C ⥤ D}
    (r : T ⟶ S) (s : S ⟶ T) (hsr : s ≫ r = 𝟙 S) :
    (ofNatTrans (F := F) (c := c) r s hsr).secPt = s.app c.pt :=
  rfl

/-- Diagram-object retraction of `ofNatTrans`. -/
@[simp, grind =]
theorem ofNatTrans_retObj {F : J ⥤ C} {c : Limits.Cone F} {S T : C ⥤ D}
    (r : T ⟶ S) (s : S ⟶ T) (hsr : s ≫ r = 𝟙 S) (j : J) :
    (ofNatTrans (F := F) (c := c) r s hsr).retObj j = r.app (F.obj j) :=
  rfl

/-- Diagram-object section of `ofNatTrans`. -/
@[simp, grind =]
theorem ofNatTrans_secObj {F : J ⥤ C} {c : Limits.Cone F} {S T : C ⥤ D}
    (r : T ⟶ S) (s : S ⟶ T) (hsr : s ≫ r = 𝟙 S) (j : J) :
    (ofNatTrans (F := F) (c := c) r s hsr).secObj j = s.app (F.obj j) :=
  rfl

/-- A cone-relative natural retraction transfers the limit property of `T.mapCone c` to
`S.mapCone c`. -/
@[expose]
def isLimitOfIsLimit {F : J ⥤ C} {c : Limits.Cone F} {S T : C ⥤ D}
    (R : RelativeNaturalRetraction F c S T) (hc : Limits.IsLimit (T.mapCone c)) :
    Limits.IsLimit (S.mapCone c) where
  lift d :=
    let d' : Limits.Cone (F ⋙ T) :=
      { pt := d.pt
        π :=
          { app := fun j ↦ d.π.app j ≫ R.secObj j
            naturality := fun i j u ↦ by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                Functor.comp_map, Category.assoc]
              have hdw : d.π.app i ≫ S.map (F.map u) = d.π.app j := d.w u
              rw [← R.sec_naturality_map u, ← Category.assoc, hdw] } }
    hc.lift d' ≫ R.retPt
  fac d j := by
    let d' : Limits.Cone (F ⋙ T) :=
      { pt := d.pt
        π :=
          { app := fun j ↦ d.π.app j ≫ R.secObj j
            naturality := fun i j u ↦ by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                Functor.comp_map, Category.assoc]
              have hdw : d.π.app i ≫ S.map (F.map u) = d.π.app j := d.w u
              rw [← R.sec_naturality_map u, ← Category.assoc, hdw] } }
    change (hc.lift d' ≫ R.retPt) ≫ S.map (c.π.app j) = d.π.app j
    rw [Category.assoc, ← R.ret_naturality_π j, ← Category.assoc]
    have hfac : hc.lift d' ≫ T.map (c.π.app j) = d.π.app j ≫ R.secObj j := hc.fac d' j
    rw [hfac]
    simp only [Category.assoc, R.sec_ret_obj]
    exact Category.comp_id (d.π.app j)
  uniq d m hm := by
    let d' : Limits.Cone (F ⋙ T) :=
      { pt := d.pt
        π :=
          { app := fun j ↦ d.π.app j ≫ R.secObj j
            naturality := fun i j u ↦ by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                Functor.comp_map, Category.assoc]
              have hdw : d.π.app i ≫ S.map (F.map u) = d.π.app j := d.w u
              rw [← R.sec_naturality_map u, ← Category.assoc, hdw] } }
    have hm' : m ≫ R.secPt = hc.lift d' := by
      apply hc.uniq d'
      intro j
      change (m ≫ R.secPt) ≫ T.map (c.π.app j) = d.π.app j ≫ R.secObj j
      rw [Category.assoc, ← R.sec_naturality_π j, ← Category.assoc]
      have hmj : m ≫ S.map (c.π.app j) = d.π.app j := hm j
      rw [hmj]
    calc
      m = m ≫ 𝟙 (S.obj c.pt) := (Category.comp_id m).symm
      _ = m ≫ (R.secPt ≫ R.retPt) := by rw [R.sec_ret_pt]
      _ = (m ≫ R.secPt) ≫ R.retPt := (Category.assoc _ _ _).symm
      _ = hc.lift d' ≫ R.retPt := by rw [hm']

end RelativeNaturalRetraction

end CategoryTheory

namespace TopCat

/-- A cone-relative natural retraction from $T$ onto $S$ along a projective diagram's canonical
limit cone transfers projective-limit preservation from $T$ to $S$. -/
theorem preservesProjectiveLimit_of_relativeNaturalRetraction
    {I : Type u} [Preorder I] (P : Iᵒᵖ ⥤ TopCat.{u}) {S T : TopCat.{u} ⥤ TopCat.{u}}
    (R : CategoryTheory.RelativeNaturalRetraction P (projectiveLimitCone P) S T)
    (hT : PreservesProjectiveLimit T P) :
    PreservesProjectiveLimit S P := by
  rw [preservesProjectiveLimit_iff_isLimit_mapCone] at hT ⊢
  obtain ⟨hc⟩ := hT
  exact ⟨R.isLimitOfIsLimit hc⟩

/-! ### 9. Non-Degenerate Witnesses -/

/-- The identity endofunctor on `TopCat` is `PUnit`-nice. -/
theorem isRNiceFunctor_id : IsRNiceFunctor PUnit.{w + 1} (𝟭 TopCat.{u}) := by
  refine ⟨fun _ _ U ↦ U, ?_, fun _ _ ↦ ScottContinuous.id, fun _ _ _ ↦ rfl⟩
  intro X
  apply TopologicalSpace.ext_iff.mpr
  intro S
  constructor
  · intro hS
    exact TopologicalSpace.GenerateOpen.basic S ⟨PUnit.unit, ⟨S, hS⟩, rfl⟩
  · intro hS
    induction hS with
    | basic s hs =>
      obtain ⟨_, U, rfl⟩ := hs
      exact U.isOpen
    | univ => exact isOpen_univ
    | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
    | sUnion _ _ ih => exact isOpen_sUnion ih

/-- The identity endofunctor on `TopCat` is nice. -/
theorem isNiceFunctor_id : IsNiceFunctor (𝟭 TopCat.{u}) :=
  ⟨PUnit.{u + 1}, isRNiceFunctor_id⟩

/-- The identity endofunctor on `TopCat` preserves every projective limit. -/
theorem preservesProjectiveLimit_id {I : Type u} [Preorder I] (P : Iᵒᵖ ⥤ TopCat.{u}) :
    PreservesProjectiveLimit (𝟭 TopCat.{u}) P := by
  rw [preservesProjectiveLimit_iff]
  refine ⟨⟨TopCat.ofHom
      ⟨fun x ↦ ⟨x.1, fun _ _ h ↦ x.2 h⟩,
        continuous_induced_rng.mpr continuous_induced_dom⟩,
    ?_, ?_⟩⟩
  · ext x
    apply Subtype.ext
    funext i
    rfl
  · ext x
    apply Subtype.ext
    funext i
    rfl

/-- Non-degenerate witness: the constant projective diagram on `Bool` (lifted to universe $u$) over
`ULift ℕ` has a nontrivial projective limit carrier. -/
theorem nontrivial_projectiveLimitCarrier_const_bool :
    Nontrivial (projectiveLimitCarrier
      ((Functor.const (ULift.{u} ℕ)ᵒᵖ).obj (TopCat.of (ULift.{u} Bool)))) := by
  refine ⟨⟨fun _ ↦ ULift.up false, fun _ _ _ ↦ rfl⟩,
    ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ rfl⟩, ?_⟩
  intro h
  have h0 := congrArg
    (fun x : projectiveLimitCarrier
        ((Functor.const (ULift.{u} ℕ)ᵒᵖ).obj (TopCat.of (ULift.{u} Bool))) ↦
      (x.1 (.up 0)).down) h
  exact Bool.false_ne_true h0

end TopCat
