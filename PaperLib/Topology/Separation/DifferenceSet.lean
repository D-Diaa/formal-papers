module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.WithTopology

/-!
# Difference Sets and the $D_0$, $D_1$, $D_2$ Separation Axioms

This module develops J. Tong's classical theory of topological difference sets ($D$-sets) and the
associated separation axioms $D_0$, $D_1$, and $D_2$ situated between Kolmogorov ($T_0$) and
Fréchet ($T_1$) separation (*Ann. Soc. Sci. Bruxelles* **96** (1982), 85–90):

1. **Difference sets (`TopologicalSpace.IsDSet`)**: subsets of the form $D = U \setminus V$ with
   $U, V \subseteq X$ open and $U \neq X$, properness ($D \neq X$), stability under proper open
   sets, open differences, open intersections, binary intersections, surjective continuous
   preimages, and homeomorphism preimages.
2. **Difference-set separation hierarchy (`IsD0Space`, `IsD1Space`, `IsD2Space`)**: unidirectional
   instances $T_1 \Rightarrow D_2 \Rightarrow D_1 \Rightarrow D_0$, equivalence $D_0 \iff T_0$,
   characterization of $D_1$-spaces among $T_0$-spaces via absence of points whose sole open
   neighborhood is $X$, and Tong's equivalence $D_1 \iff D_2$.
3. **Continuous bijection pullback and strict hierarchy witnesses**: pullback of $D_0$, $D_1$, and
   $D_2$ separation along continuous bijections, homeomorphism invariance, the Sierpiński space on
   $\mathrm{Bool}$ witnessing $T_0 \not\Rightarrow D_1$, and Tong's three-point space on
   $\mathrm{Fin}\,3$ witnessing $D_2 \not\Rightarrow T_1$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsDSet`, `TopologicalSpace.isDSet_def`, `TopologicalSpace.isDSet_iff`:
  difference sets $D = U \setminus V$ ($U, V$ open, $U \neq X$) and their lattice/preimage API.
- `TopologicalSpace.IsD0Space`, `TopologicalSpace.IsD1Space`, `TopologicalSpace.IsD2Space`:
  Tong's $D_0$, $D_1$, and $D_2$ separation axiom classes.
- `TopologicalSpace.instIsD2SpaceOfT1Space`, `TopologicalSpace.instIsD1SpaceOfIsD2Space`,
  `TopologicalSpace.instIsD0SpaceOfIsD1Space`: unidirectional separation hierarchy instances.
- `TopologicalSpace.isD0Space_iff_t0Space`, `TopologicalSpace.IsD1Space.t0Space`,
  `TopologicalSpace.isD1Space_iff_t0Space_and_exists_isOpen_ne_univ`,
  `TopologicalSpace.isD1Space_iff_t0Space_of_nontrivial`,
  `TopologicalSpace.isD1Space_iff_isD2Space`: equivalence $D_0 \iff T_0$, proper-neighborhood
  characterization of $D_1$, and Tong's theorem $D_1 \iff D_2$.
- `TopologicalSpace.IsD1Space.of_bijective_continuous`,
  `TopologicalSpace.IsD2Space.of_bijective_continuous`,
  `TopologicalSpace.isD1Space_iff_of_homeomorph`,
  `TopologicalSpace.isD2Space_iff_of_homeomorph`: pullback along continuous bijections and
  homeomorphism invariance.
- `TopologicalSpace.sierpinskiBoolTopology`, `TopologicalSpace.tongThreeTopology`,
  `TopologicalSpace.exists_t0Space_not_isD1Space`,
  `TopologicalSpace.exists_isD1Space_not_t1Space`: finite witnesses for strictness of
  $T_0 \Leftarrow D_1 \Leftarrow T_1$.
-/

public section

namespace TopologicalSpace

open Set Topology

section DifferenceSet

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $D \subseteq X$ of a topological space is a *difference set* (*$D$-set*) if there
exist open subsets $U, V \subseteq X$ with $U \neq X$ such that $D = U \setminus V$. -/
def IsDSet (D : Set X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ≠ Set.univ ∧ D = U \ V

/-- Explicit equational unfolding of `TopologicalSpace.IsDSet`. -/
theorem isDSet_def (D : Set X) :
    IsDSet D = (∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ≠ Set.univ ∧ D = U \ V) := by
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsDSet`. -/
@[grind =]
theorem isDSet_iff {D : Set X} :
    IsDSet D ↔ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ≠ Set.univ ∧ D = U \ V := by
  rfl

/-- Every difference set in $X$ is a proper subset of $X$. -/
theorem IsDSet.ne_univ {D : Set X} (hD : IsDSet D) : D ≠ Set.univ := by
  rcases hD with ⟨U, V, _, _, hU, rfl⟩
  intro h
  exact hU (eq_univ_of_univ_subset (h ▸ sdiff_subset))

/-- The whole space `Set.univ` is never a difference set. -/
theorem not_isDSet_univ : ¬ IsDSet (Set.univ : Set X) :=
  fun h ↦ h.ne_univ rfl

/-- Every proper open subset $U \neq X$ of a topological space is a difference set. -/
theorem IsDSet.of_isOpen {U : Set X} (hU : IsOpen U) (hne : U ≠ Set.univ) : IsDSet U :=
  ⟨U, ∅, hU, isOpen_empty, hne, sdiff_empty.symm⟩

/-- On any nonempty topological space, the empty set is a difference set. -/
theorem isDSet_empty [Nonempty X] : IsDSet (∅ : Set X) :=
  IsDSet.of_isOpen isOpen_empty empty_ne_univ

/-- Removing an open set from a difference set yields a difference set. -/
theorem IsDSet.sdiff_isOpen {D W : Set X} (hD : IsDSet D) (hW : IsOpen W) : IsDSet (D \ W) := by
  rcases hD with ⟨U, V, hU, hV, hne, rfl⟩
  exact ⟨U, V ∪ W, hU, hV.union hW, hne, Set.sdiff_sdiff⟩

/-- Intersecting a difference set with an open set yields a difference set. -/
theorem IsDSet.inter_isOpen {D W : Set X} (hD : IsDSet D) (hW : IsOpen W) : IsDSet (D ∩ W) := by
  rcases hD with ⟨U, V, hU, hV, hne, rfl⟩
  refine ⟨U ∩ W, V, hU.inter hW, hV, fun h ↦ hne (eq_univ_of_univ_subset (h ▸ inter_subset_left)),
    ?_⟩
  ext z
  simp only [mem_inter_iff, mem_sdiff]
  tauto

/-- The intersection of two difference sets is a difference set. -/
theorem IsDSet.inter {D₁ D₂ : Set X} (hD₁ : IsDSet D₁) (hD₂ : IsDSet D₂) :
    IsDSet (D₁ ∩ D₂) := by
  rcases hD₁ with ⟨U₁, V₁, hU₁, hV₁, hne₁, rfl⟩
  rcases hD₂ with ⟨U₂, V₂, hU₂, hV₂, _, rfl⟩
  refine ⟨U₁ ∩ U₂, V₁ ∪ V₂, hU₁.inter hU₂, hV₁.union hV₂,
    fun h ↦ hne₁ (eq_univ_of_univ_subset (h ▸ inter_subset_left)), ?_⟩
  ext z
  simp only [mem_inter_iff, mem_sdiff, mem_union]
  tauto

/-- Difference sets pull back along surjective continuous maps. -/
theorem IsDSet.preimage {f : X → Y} {D : Set Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) (hD : IsDSet D) : IsDSet (f ⁻¹' D) := by
  rcases hD with ⟨U, V, hU, hV, hne, rfl⟩
  refine ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage hf, hV.preimage hf, fun h ↦ hne ?_, rfl⟩
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  rcases hsurj y with ⟨x, rfl⟩
  exact mem_preimage.mp (h ▸ mem_univ x)

/-- Preimage under a homeomorphism preserves and reflects difference sets. -/
theorem isDSet_preimage_homeomorph_iff (e : X ≃ₜ Y) {D : Set Y} :
    IsDSet (e ⁻¹' D) ↔ IsDSet D := by
  refine ⟨fun h ↦ ?_, IsDSet.preimage e.continuous e.surjective⟩
  have h' : IsDSet (e.symm ⁻¹' (e ⁻¹' D)) :=
    IsDSet.preimage e.symm.continuous e.symm.surjective h
  have heq : e.symm ⁻¹' (e ⁻¹' D) = D := by
    ext y
    simp
  exact heq ▸ h'

end DifferenceSet

section SeparationAxioms

/-- A topological space $X$ is a *$D_0$-space* if for any two distinct points $x \neq y$ in $X$,
there exists a difference set $D \subseteq X$ containing one of $x, y$ and omitting the other. -/
@[mk_iff]
class IsD0Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two distinct points are asymmetrically separated by at least one difference set. -/
  d0 : ∀ ⦃x y : X⦄, x ≠ y → ∃ D : Set X, IsDSet D ∧ ((x ∈ D ∧ y ∉ D) ∨ (y ∈ D ∧ x ∉ D))

/-- A topological space $X$ is a *$D_1$-space* if for any two distinct points $x \neq y$ in $X$,
each point belongs to a difference set omitting the other. -/
@[mk_iff]
class IsD1Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two distinct points admit mutual one-sided separating difference sets. -/
  d1 : ∀ ⦃x y : X⦄, x ≠ y →
    ∃ D₁ D₂ : Set X, IsDSet D₁ ∧ IsDSet D₂ ∧ x ∈ D₁ ∧ y ∉ D₁ ∧ y ∈ D₂ ∧ x ∉ D₂

/-- A topological space $X$ is a *$D_2$-space* if any two distinct points $x \neq y$ in $X$ can be
separated by disjoint difference sets. -/
@[mk_iff]
class IsD2Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two distinct points belong to disjoint difference sets. -/
  d2 : ∀ ⦃x y : X⦄, x ≠ y →
    ∃ D₁ D₂ : Set X, IsDSet D₁ ∧ IsDSet D₂ ∧ Disjoint D₁ D₂ ∧ x ∈ D₁ ∧ y ∈ D₂

attribute [grind =] isD0Space_iff isD1Space_iff isD2Space_iff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every $T_1$-space is a $D_2$-space: for $x \neq y$, $\{x\} = \{y\}^c \setminus \{x\}^c$ and
$\{y\} = \{x\}^c \setminus \{y\}^c$ are disjoint difference sets. -/
instance instIsD2SpaceOfT1Space [T1Space X] : IsD2Space X where
  d2 x y hxy := by
    have hxD : IsDSet ({x} : Set X) := by
      refine ⟨{y}ᶜ, {x}ᶜ, isOpen_compl_singleton, isOpen_compl_singleton,
        fun h ↦ (h.symm ▸ mem_univ y : y ∈ ({y}ᶜ : Set X)) rfl, ?_⟩
      ext z
      simp only [mem_singleton_iff, mem_sdiff, mem_compl_iff, not_not]
      exact ⟨fun h ↦ ⟨h ▸ hxy, h⟩, fun h ↦ h.2⟩
    have hyD : IsDSet ({y} : Set X) := by
      refine ⟨{x}ᶜ, {y}ᶜ, isOpen_compl_singleton, isOpen_compl_singleton,
        fun h ↦ (h.symm ▸ mem_univ x : x ∈ ({x}ᶜ : Set X)) rfl, ?_⟩
      ext z
      simp only [mem_singleton_iff, mem_sdiff, mem_compl_iff, not_not]
      exact ⟨fun h ↦ ⟨h ▸ hxy.symm, h⟩, fun h ↦ h.2⟩
    exact ⟨{x}, {y}, hxD, hyD, disjoint_singleton.mpr hxy, mem_singleton x, mem_singleton y⟩

/-- Every $D_2$-space is a $D_1$-space. -/
instance instIsD1SpaceOfIsD2Space [IsD2Space X] : IsD1Space X where
  d1 _ _ hxy := by
    rcases IsD2Space.d2 hxy with ⟨D₁, D₂, hD₁, hD₂, hdisj, hx₁, hy₂⟩
    exact ⟨D₁, D₂, hD₁, hD₂, hx₁, hdisj.notMem_of_mem_right hy₂, hy₂,
      hdisj.notMem_of_mem_left hx₁⟩

/-- Every $D_1$-space is a $D_0$-space. -/
instance instIsD0SpaceOfIsD1Space [IsD1Space X] : IsD0Space X where
  d0 _ _ hxy := by
    rcases IsD1Space.d1 hxy with ⟨D₁, _, hD₁, _, hx₁, hy₁, _, _⟩
    exact ⟨D₁, hD₁, Or.inl ⟨hx₁, hy₁⟩⟩

/-- A topological space is a $D_0$-space if and only if it is a $T_0$-space. -/
theorem isD0Space_iff_t0Space : IsD0Space X ↔ T0Space X := by
  rw [isD0Space_iff, t0Space_iff_exists_isOpen_xor_mem]
  constructor
  · intro h x y hxy
    rcases h hxy with ⟨D, ⟨U, V, hU, hV, _, rfl⟩, ⟨⟨hxU, hxV⟩, hyD⟩ | ⟨⟨hyU, hyV⟩, hxD⟩⟩
    · by_cases hyU : y ∈ U
      · have hyV : y ∈ V := by_contra fun hyV ↦ hyD ⟨hyU, hyV⟩
        exact ⟨V, hV, Or.inr ⟨hyV, hxV⟩⟩
      · exact ⟨U, hU, Or.inl ⟨hxU, hyU⟩⟩
    · by_cases hxU : x ∈ U
      · have hxV : x ∈ V := by_contra fun hxV ↦ hxD ⟨hxU, hxV⟩
        exact ⟨V, hV, Or.inl ⟨hxV, hyV⟩⟩
      · exact ⟨U, hU, Or.inr ⟨hyU, hxU⟩⟩
  · intro h x y hxy
    rcases h hxy with ⟨U, hU, ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩⟩
    · exact ⟨U, IsDSet.of_isOpen hU (fun hu ↦ hyU (hu ▸ mem_univ y)), Or.inl ⟨hxU, hyU⟩⟩
    · exact ⟨U, IsDSet.of_isOpen hU (fun hu ↦ hxU (hu ▸ mem_univ x)), Or.inr ⟨hyU, hxU⟩⟩

/-- Every $D_0$-space is a $T_0$-space. -/
theorem IsD0Space.t0Space [IsD0Space X] : T0Space X :=
  isD0Space_iff_t0Space.mp ‹_›

/-- Every $D_1$-space is a $T_0$-space. -/
theorem IsD1Space.t0Space [IsD1Space X] : T0Space X :=
  IsD0Space.t0Space

/-- Every $D_2$-space is a $T_0$-space. -/
theorem IsD2Space.t0Space [IsD2Space X] : T0Space X :=
  IsD1Space.t0Space

private lemma exists_isDSet_mem_notMem_of_t0Space [T0Space X] {a b : X} (hab : a ≠ b)
    (hprop : ∃ W : Set X, IsOpen W ∧ a ∈ W ∧ W ≠ Set.univ) :
    ∃ D : Set X, IsDSet D ∧ a ∈ D ∧ b ∉ D := by
  rcases exists_isOpen_xor_mem hab with ⟨O, hO, ⟨haO, hbO⟩ | ⟨hbO, haO⟩⟩
  · exact ⟨O, IsDSet.of_isOpen hO (fun h ↦ hbO (h ▸ mem_univ b)), haO, hbO⟩
  · rcases hprop with ⟨W, hW, haW, hW_ne⟩
    exact ⟨W \ O, ⟨W, O, hW, hO, hW_ne, rfl⟩, ⟨haW, haO⟩, fun h ↦ h.2 hbO⟩

/-- A topological space $X$ is a $D_1$-space if and only if $X$ is $T_0$ and whenever $x \neq y$ in
$X$, $x$ belongs to a proper open subset $U \neq X$. -/
theorem isD1Space_iff_t0Space_and_exists_isOpen_ne_univ :
    IsD1Space X ↔
      T0Space X ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ≠ Set.univ := by
  constructor
  · intro hX
    refine ⟨hX.t0Space, fun x y hxy ↦ ?_⟩
    rcases hX.d1 hxy with ⟨D₁, _, ⟨U, V, hU, _, hne, rfl⟩, _, hx, _, _, _⟩
    exact ⟨U, hU, hx.1, hne⟩
  · rintro ⟨hT0, hprop⟩
    refine ⟨fun x y hxy ↦ ?_⟩
    rcases exists_isDSet_mem_notMem_of_t0Space hxy (hprop hxy) with ⟨D₁, hD₁, hx₁, hy₁⟩
    rcases exists_isDSet_mem_notMem_of_t0Space hxy.symm (hprop hxy.symm) with ⟨D₂, hD₂, hy₂, hx₂⟩
    exact ⟨D₁, D₂, hD₁, hD₂, hx₁, hy₁, hy₂, hx₂⟩

/-- On any nontrivial topological space $X$, $X$ is a $D_1$-space if and only if $X$ is $T_0$ and
every point $x \in X$ admits a proper open neighborhood $U \neq X$. -/
theorem isD1Space_iff_t0Space_of_nontrivial [Nontrivial X] :
    IsD1Space X ↔ T0Space X ∧ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ≠ Set.univ := by
  rw [isD1Space_iff_t0Space_and_exists_isOpen_ne_univ]
  refine and_congr_right' ⟨fun h x ↦ ?_, fun h x _ _ ↦ h x⟩
  rcases exists_ne x with ⟨y, hyx⟩
  exact h hyx.symm

/-- Tong's equivalence: a topological space is a $D_1$-space if and only if it is a $D_2$-space. -/
theorem isD1Space_iff_isD2Space : IsD1Space X ↔ IsD2Space X := by
  refine ⟨fun hX ↦ ⟨fun x y hxy ↦ ?_⟩, fun _ ↦ inferInstance⟩
  rcases hX.d1 hxy with ⟨D₁, D₂, hD₁, hD₂, hx₁, hy₁, hy₂, hx₂⟩
  have hD₁' : IsDSet D₁ := hD₁
  have hD₂' : IsDSet D₂ := hD₂
  rcases hD₁ with ⟨U₁, V₁, hU₁, hV₁, _, rfl⟩
  rcases hD₂ with ⟨U₂, V₂, hU₂, hV₂, _, rfl⟩
  by_cases hyU₁ : y ∈ U₁
  · have hyV₁ : y ∈ V₁ := by_contra fun hyV₁ ↦ hy₁ ⟨hyU₁, hyV₁⟩
    by_cases hxU₂ : x ∈ U₂
    · have hxV₂ : x ∈ V₂ := by_contra fun hxV₂ ↦ hx₂ ⟨hxU₂, hxV₂⟩
      refine ⟨(U₁ \ V₁) ∩ V₂, (U₂ \ V₂) ∩ V₁, hD₁'.inter_isOpen hV₂, hD₂'.inter_isOpen hV₁,
        disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₁.1.2 hz₂.2, ⟨hx₁, hxV₂⟩, ⟨hy₂, hyV₁⟩⟩
    · refine ⟨(U₁ \ V₁) \ U₂, U₂ \ V₂, hD₁'.sdiff_isOpen hU₂, hD₂',
        disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₁.2 hz₂.1, ⟨hx₁, hxU₂⟩, hy₂⟩
  · refine ⟨U₁ \ V₁, (U₂ \ V₂) \ U₁, hD₁', hD₂'.sdiff_isOpen hU₁,
      disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.2 hz₁.1, hx₁, ⟨hy₂, hyU₁⟩⟩

/-- Every $D_1$-space is a $D_2$-space. -/
theorem IsD1Space.isD2Space [IsD1Space X] : IsD2Space X :=
  isD1Space_iff_isD2Space.mp ‹_›

end SeparationAxioms

section Mappings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The $D_0$ separation axiom pulls back along any continuous bijection. -/
theorem IsD0Space.of_bijective_continuous {f : X → Y} (hf : Continuous f)
    (hbij : Function.Bijective f) [IsD0Space Y] : IsD0Space X where
  d0 _ _ hxy := by
    rcases IsD0Space.d0 (hbij.1.ne hxy) with ⟨D, hD, hsep⟩
    exact ⟨f ⁻¹' D, hD.preimage hf hbij.2, hsep⟩

/-- The $D_1$ separation axiom pulls back along any continuous bijection. -/
theorem IsD1Space.of_bijective_continuous {f : X → Y} (hf : Continuous f)
    (hbij : Function.Bijective f) [IsD1Space Y] : IsD1Space X where
  d1 _ _ hxy := by
    rcases IsD1Space.d1 (hbij.1.ne hxy) with ⟨D₁, D₂, hD₁, hD₂, hx₁, hy₁, hy₂, hx₂⟩
    exact ⟨f ⁻¹' D₁, f ⁻¹' D₂, hD₁.preimage hf hbij.2, hD₂.preimage hf hbij.2,
      hx₁, hy₁, hy₂, hx₂⟩

/-- The $D_2$ separation axiom pulls back along any continuous bijection. -/
theorem IsD2Space.of_bijective_continuous {f : X → Y} (hf : Continuous f)
    (hbij : Function.Bijective f) [IsD2Space Y] : IsD2Space X where
  d2 _ _ hxy := by
    rcases IsD2Space.d2 (hbij.1.ne hxy) with ⟨D₁, D₂, hD₁, hD₂, hdisj, hx₁, hy₂⟩
    exact ⟨f ⁻¹' D₁, f ⁻¹' D₂, hD₁.preimage hf hbij.2, hD₂.preimage hf hbij.2,
      hdisj.preimage f, hx₁, hy₂⟩

/-- The $D_0$ separation axiom is invariant under homeomorphisms. -/
theorem isD0Space_iff_of_homeomorph (e : X ≃ₜ Y) : IsD0Space X ↔ IsD0Space Y :=
  ⟨fun _ ↦ IsD0Space.of_bijective_continuous e.symm.continuous e.symm.bijective,
    fun _ ↦ IsD0Space.of_bijective_continuous e.continuous e.bijective⟩

/-- The $D_1$ separation axiom is invariant under homeomorphisms. -/
theorem isD1Space_iff_of_homeomorph (e : X ≃ₜ Y) : IsD1Space X ↔ IsD1Space Y :=
  ⟨fun _ ↦ IsD1Space.of_bijective_continuous e.symm.continuous e.symm.bijective,
    fun _ ↦ IsD1Space.of_bijective_continuous e.continuous e.bijective⟩

/-- The $D_2$ separation axiom is invariant under homeomorphisms. -/
theorem isD2Space_iff_of_homeomorph (e : X ≃ₜ Y) : IsD2Space X ↔ IsD2Space Y :=
  ⟨fun _ ↦ IsD2Space.of_bijective_continuous e.symm.continuous e.symm.bijective,
    fun _ ↦ IsD2Space.of_bijective_continuous e.continuous e.bijective⟩

end Mappings

section Witnesses

/-- Sierpiński topology on `Bool` whose open sets are `∅`, `{true}`, and `Set.univ`. -/
@[instance_reducible]
def sierpinskiBoolTopology : TopologicalSpace Bool where
  IsOpen U := U = ∅ ∨ U = {true} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter _ _ hU hV := by
    rcases hU with rfl | rfl | rfl
    · exact Or.inl (empty_inter _)
    · rcases hV with rfl | rfl | rfl
      · exact Or.inl (inter_empty _)
      · exact Or.inr (Or.inl (inter_self _))
      · exact Or.inr (Or.inl (inter_univ _))
    · simpa only [univ_inter] using hV
  isOpen_sUnion S hS := by
    by_cases hf : false ∈ ⋃₀ S
    · rcases mem_sUnion.mp hf with ⟨U, hUS, hfU⟩
      rcases hS U hUS with rfl | rfl | rfl
      · exact False.elim hfU
      · simp at hfU
      · exact Or.inr (Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem hUS)))
    · by_cases ht : true ∈ ⋃₀ S
      · refine Or.inr (Or.inl (ext fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ hb.symm ▸ ht⟩))
        cases b
        · exact False.elim (hf hb)
        · rfl
      · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_)
        cases b
        · exact hf hb
        · exact ht hb

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.sierpinskiBoolTopology`. -/
theorem sierpinskiBoolTopology_def (U : Set Bool) :
    sierpinskiBoolTopology.IsOpen U = (U = ∅ ∨ U = {true} ∨ U = Set.univ) := by
  rfl

/-- Characterization of open sets in `TopologicalSpace.sierpinskiBoolTopology`. -/
@[grind =]
theorem isOpen_sierpinskiBoolTopology_iff {U : Set Bool} :
    @IsOpen Bool sierpinskiBoolTopology U ↔ U = ∅ ∨ U = {true} ∨ U = Set.univ := by
  rfl

/-- Sierpiński space `WithTopology Bool sierpinskiBoolTopology` is a $T_0$-space. -/
instance instT0SpaceWithTopologySierpinskiBool :
    T0Space (WithTopology Bool sierpinskiBoolTopology) := by
  refine (t0Space_iff_exists_isOpen_xor_mem _).mpr fun x y hxy ↦ ?_
  refine ⟨WithTopology.toTopology sierpinskiBoolTopology '' {true}, ?_, ?_⟩
  · rw [WithTopology.isOpen_iff,
      (WithTopology.toTopology_injective sierpinskiBoolTopology).preimage_image]
    exact Or.inr (Or.inl rfl)
  · have hne : x.ofTopology ≠ y.ofTopology :=
      fun h ↦ hxy (WithTopology.ofTopology_injective sierpinskiBoolTopology h)
    rcases hx : x.ofTopology <;> rcases hy : y.ofTopology
    · exact False.elim (hne (hx.trans hy.symm))
    · refine Or.inr ⟨⟨true, rfl, ?_⟩, fun ⟨b, hb, hbx⟩ ↦ ?_⟩
      · rw [← hy, WithTopology.toTopology_ofTopology]
      · have : false = b := by
          rw [← hx, ← hbx, WithTopology.ofTopology_toTopology]
        simp [← this] at hb
    · refine Or.inl ⟨⟨true, rfl, ?_⟩, fun ⟨b, hb, hby⟩ ↦ ?_⟩
      · rw [← hx, WithTopology.toTopology_ofTopology]
      · have : false = b := by
          rw [← hy, ← hby, WithTopology.ofTopology_toTopology]
        simp [← this] at hb
    · exact False.elim (hne (hx.trans hy.symm))

/-- Sierpiński space `WithTopology Bool sierpinskiBoolTopology` is a $T_0$-space. -/
theorem t0Space_withTopology_sierpinskiBool :
    T0Space (WithTopology Bool sierpinskiBoolTopology) :=
  inferInstance

/-- Sierpiński space `WithTopology Bool sierpinskiBoolTopology` is a $D_0$-space. -/
theorem isD0Space_withTopology_sierpinskiBool :
    IsD0Space (WithTopology Bool sierpinskiBoolTopology) :=
  isD0Space_iff_t0Space.mpr inferInstance

/-- Sierpiński space `WithTopology Bool sierpinskiBoolTopology` is not a $D_1$-space: the point
corresponding to `false` has `Set.univ` as its sole open neighborhood. -/
theorem not_isD1Space_withTopology_sierpinskiBool :
    ¬ IsD1Space (WithTopology Bool sierpinskiBoolTopology) := by
  intro hD1
  have hne : WithTopology.toTopology sierpinskiBoolTopology false ≠
      WithTopology.toTopology sierpinskiBoolTopology true := by
    simp
  rcases hD1.d1 hne with ⟨D₁, _, ⟨U, V, hU, _, hU_ne, rfl⟩, _, hx, _, _, _⟩
  have hfalse : false ∈ WithTopology.toTopology sierpinskiBoolTopology ⁻¹' U := hx.1
  rcases (WithTopology.isOpen_iff sierpinskiBoolTopology).mp hU with h | h | h
  · rw [h] at hfalse
    exact hfalse
  · rw [h] at hfalse
    simp at hfalse
  · apply hU_ne
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    rw [← z.toTopology_ofTopology]
    change z.ofTopology ∈ WithTopology.toTopology sierpinskiBoolTopology ⁻¹' U
    rw [h]
    exact mem_univ _

/-- Sierpiński space `WithTopology Bool sierpinskiBoolTopology` is not a $D_2$-space. -/
theorem not_isD2Space_withTopology_sierpinskiBool :
    ¬ IsD2Space (WithTopology Bool sierpinskiBoolTopology) :=
  fun _ ↦ not_isD1Space_withTopology_sierpinskiBool inferInstance

/-- There exists a small $T_0$ topological space that is not a $D_1$-space. -/
theorem exists_t0Space_not_isD1Space :
    ∃ (X : Type) (_ : TopologicalSpace X), T0Space X ∧ ¬ IsD1Space X :=
  ⟨WithTopology Bool sierpinskiBoolTopology, inferInstance,
    t0Space_withTopology_sierpinskiBool, not_isD1Space_withTopology_sierpinskiBool⟩

private lemma tongThree_open_iff_zero_mem (U : Set (Fin 3)) :
    (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ) ↔
      ∀ x ∈ U, (0 : Fin 3) ∈ U := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) x hx
    · exact False.elim hx
    · simp
    · simp
    · simp
    · simp
  · intro h
    by_cases h0 : (0 : Fin 3) ∈ U
    · by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.mpr fun x ↦ ?_))))
        match x with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2
      · refine Or.inr (Or.inr (Or.inl (ext fun x ↦ ?_)))
        match x with
        | ⟨0, _⟩ => simp [h0]
        | ⟨1, _⟩ => simp [h1]
        | ⟨2, _⟩ => simp [h2]
      · refine Or.inr (Or.inr (Or.inr (Or.inl (ext fun x ↦ ?_))))
        match x with
        | ⟨0, _⟩ => simp [h0]
        | ⟨1, _⟩ => simp [h1]
        | ⟨2, _⟩ => simp [h2]
      · refine Or.inr (Or.inl (ext fun x ↦ ?_))
        match x with
        | ⟨0, _⟩ => simp [h0]
        | ⟨1, _⟩ => simp [h1]
        | ⟨2, _⟩ => simp [h2]
    · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0 (h x hx))

/-- Tong's three-point topology on `Fin 3`, whose open sets are `∅`, `{0}`, `{0, 1}`, `{0, 2}`,
and `Set.univ`. -/
@[instance_reducible]
def tongThreeTopology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV :=
    (tongThree_open_iff_zero_mem (U ∩ V)).mpr fun x hx ↦
      ⟨(tongThree_open_iff_zero_mem U).mp hU x hx.1,
        (tongThree_open_iff_zero_mem V).mp hV x hx.2⟩
  isOpen_sUnion S hS :=
    (tongThree_open_iff_zero_mem (⋃₀ S)).mpr fun x ⟨U, hUS, hxU⟩ ↦
      mem_sUnion_of_mem ((tongThree_open_iff_zero_mem U).mp (hS U hUS) x hxU) hUS

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.tongThreeTopology`. -/
theorem tongThreeTopology_def (U : Set (Fin 3)) :
    tongThreeTopology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ) := by
  rfl

/-- Characterization of open sets in `TopologicalSpace.tongThreeTopology`. -/
@[grind =]
theorem isOpen_tongThreeTopology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) tongThreeTopology U ↔
      U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ := by
  rfl

private lemma isDSet_singleton_tongThree (i : Fin 3) :
    IsDSet ({WithTopology.toTopology tongThreeTopology i} :
      Set (WithTopology (Fin 3) tongThreeTopology)) := by
  let t := WithTopology.toTopology tongThreeTopology
  have hinj : Function.Injective t := WithTopology.toTopology_injective tongThreeTopology
  have hpre (S : Set (Fin 3)) : t ⁻¹' (t '' S) = S := hinj.preimage_image S
  match i with
  | ⟨0, _⟩ =>
    refine ⟨t '' {0}, ∅, ?_, isOpen_empty, ?_, ?_⟩
    · rw [WithTopology.isOpen_iff, hpre]
      exact Or.inr (Or.inl rfl)
    · intro h
      have h1 : (1 : Fin 3) ∈ t ⁻¹' (t '' {0}) := h.symm ▸ mem_univ (t 1)
      rw [hpre] at h1
      simp at h1
    · simp [t, image_singleton]
  | ⟨1, _⟩ =>
    refine ⟨t '' {0, 1}, t '' {0}, ?_, ?_, ?_, ?_⟩
    · rw [WithTopology.isOpen_iff, hpre]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [WithTopology.isOpen_iff, hpre]
      exact Or.inr (Or.inl rfl)
    · intro h
      have h2 : (2 : Fin 3) ∈ t ⁻¹' (t '' {0, 1}) := h.symm ▸ mem_univ (t 2)
      rw [hpre] at h2
      simp at h2
    · rw [← image_sdiff hinj, ← image_singleton]
      congr 1
      ext ⟨j, hj⟩
      simp only [mem_singleton_iff, mem_sdiff, mem_insert_iff, Fin.ext_iff, Fin.val_zero,
        Fin.val_one]
      omega
  | ⟨2, _⟩ =>
    refine ⟨t '' {0, 2}, t '' {0}, ?_, ?_, ?_, ?_⟩
    · rw [WithTopology.isOpen_iff, hpre]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [WithTopology.isOpen_iff, hpre]
      exact Or.inr (Or.inl rfl)
    · intro h
      have h1 : (1 : Fin 3) ∈ t ⁻¹' (t '' {0, 2}) := h.symm ▸ mem_univ (t 1)
      rw [hpre] at h1
      simp at h1
    · rw [← image_sdiff hinj, ← image_singleton]
      congr 1
      ext ⟨j, hj⟩
      simp only [mem_singleton_iff, mem_sdiff, mem_insert_iff, Fin.ext_iff, Fin.val_zero,
        Fin.val_two]
      omega

/-- Tong's three-point space `WithTopology (Fin 3) tongThreeTopology` is a $D_2$-space. -/
instance instIsD2SpaceWithTopologyTongThree :
    IsD2Space (WithTopology (Fin 3) tongThreeTopology) where
  d2 x y hxy := by
    rw [← x.toTopology_ofTopology, ← y.toTopology_ofTopology] at hxy ⊢
    exact ⟨{WithTopology.toTopology tongThreeTopology x.ofTopology},
      {WithTopology.toTopology tongThreeTopology y.ofTopology},
      isDSet_singleton_tongThree x.ofTopology,
      isDSet_singleton_tongThree y.ofTopology,
      disjoint_singleton.mpr hxy, mem_singleton _, mem_singleton _⟩

/-- Tong's three-point space `WithTopology (Fin 3) tongThreeTopology` is a $D_2$-space. -/
theorem isD2Space_withTopology_tongThree :
    IsD2Space (WithTopology (Fin 3) tongThreeTopology) :=
  inferInstance

/-- Tong's three-point space `WithTopology (Fin 3) tongThreeTopology` is a $D_1$-space. -/
theorem isD1Space_withTopology_tongThree :
    IsD1Space (WithTopology (Fin 3) tongThreeTopology) :=
  inferInstance

/-- Tong's three-point space `WithTopology (Fin 3) tongThreeTopology` is a $T_0$-space. -/
theorem t0Space_withTopology_tongThree :
    T0Space (WithTopology (Fin 3) tongThreeTopology) :=
  IsD1Space.t0Space

/-- Tong's three-point space `WithTopology (Fin 3) tongThreeTopology` is not a $T_1$-space: the
singleton `{0}` is open, yet its complement `{1, 2}` omits `0` without being empty and is therefore
not open. -/
theorem not_t1Space_withTopology_tongThree :
    ¬ T1Space (WithTopology (Fin 3) tongThreeTopology) := by
  intro hT1
  have hopen : IsOpen ({WithTopology.toTopology tongThreeTopology 0}ᶜ :
      Set (WithTopology (Fin 3) tongThreeTopology)) :=
    isOpen_compl_singleton
  have h0 := (tongThree_open_iff_zero_mem _).mp
    ((WithTopology.isOpen_iff tongThreeTopology).mp hopen) 1 (by simp)
  simp at h0

/-- There exists a small $D_1$ (and $D_2$) topological space that is not a $T_1$-space. -/
theorem exists_isD1Space_not_t1Space :
    ∃ (X : Type) (_ : TopologicalSpace X), IsD1Space X ∧ ¬ T1Space X :=
  ⟨WithTopology (Fin 3) tongThreeTopology, inferInstance,
    isD1Space_withTopology_tongThree, not_t1Space_withTopology_tongThree⟩

end Witnesses

end TopologicalSpace
