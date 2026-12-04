module

public import Mathlib.Topology.Order

/-!
# Soft Sets and Soft Topological Spaces

This module develops the foundational theory of Molodtsov soft sets over a universe $X$ with
parameter set $E$ and Shabir–Naz soft topological spaces:

1. **Soft sets (`SoftSet`)**: parameter-indexed set families $F : E \to \mathcal{P}(X)$, soft
   points (`SoftSet.point`), soft membership (`x ∈ F` iff $x \in F(e)$ for all $e \in E$), soft
   inclusion (`F ⊆ G`), set-algebraic operations (`∅`, `SoftSet.univ`, `SoftSet.const`, `ᶜ`, `∪`,
   `∩`, `SoftSet.sUnion`, `SoftSet.iUnion`, `SoftSet.sInter`, `SoftSet.iInter`), and single-slice
   soft sets (`SoftSet.singleAt` and `SoftSet.coSingleAt`).
2. **Soft topological spaces (`SoftTopologicalSpace`)**: collections of soft open sets closed under
   `∅`, `SoftSet.univ`, binary intersections, and arbitrary unions; soft closed sets
   (`SoftTopologicalSpace.IsSoftClosed`); coarseness/fineness order (`τ₁ ⊆ τ₂`); the indiscrete
   and discrete soft topologies (`SoftTopologicalSpace.indiscrete`,
   `SoftTopologicalSpace.discrete`); generated soft topologies (`SoftTopologicalSpace.generateFrom`)
   and soft bases (`SoftTopologicalSpace.IsSoftBase`).
3. **Parameterized crisp topologies (`SoftTopologicalSpace.crispTopology`)**: the Shabir–Naz
   parameterized topology $\tau_e = \{F(e) \mid F \in \tau\}$ on $X$, its open/closed
   characterizations, order reversal under refinement, and concrete separation/witness results on
   `Bool`.

## Main declarations

- `SoftSet`, `SoftSet.coe_mk`, `SoftSet.ext`, `SoftSet.ext_iff`.
- `SoftSet.mem_def`, `SoftSet.mem_iff`, `SoftSet.notMem_iff`, `SoftSet.point`,
  `SoftSet.point_apply`.
- `SoftSet.subset_def`, `SoftSet.subset_refl`, `SoftSet.subset_trans`, `SoftSet.subset_antisymm`,
  `SoftSet.subset_antisymm_iff`, `SoftSet.empty_apply`, `SoftSet.univ`, `SoftSet.univ_apply`,
  `SoftSet.const`, `SoftSet.const_apply`, `SoftSet.const_injective`, `SoftSet.compl_apply`,
  `SoftSet.union_apply`, `SoftSet.inter_apply`, `SoftSet.sUnion`, `SoftSet.iUnion`,
  `SoftSet.sInter`, `SoftSet.iInter`.
- `SoftSet.singleAt`, `SoftSet.coSingleAt`, `SoftSet.singleAt_self`, `SoftSet.singleAt_ne`,
  `SoftSet.coSingleAt_self`, `SoftSet.coSingleAt_ne`, `SoftSet.compl_singleAt`,
  `SoftSet.compl_coSingleAt`, `SoftSet.mem_coSingleAt_iff`,
  `SoftSet.singleAt_inter_coSingleAt_eq_empty`.
- `SoftTopologicalSpace`, `SoftTopologicalSpace.ext_iff_isSoftOpen`,
  `SoftTopologicalSpace.IsSoftClosed`, `SoftTopologicalSpace.isSoftClosed_compl_iff`,
  `SoftTopologicalSpace.isSoftOpen_compl_iff`, `SoftTopologicalSpace.isSoftOpen_iUnion`,
  `SoftTopologicalSpace.isSoftOpen_sInter_of_finite`,
  `SoftTopologicalSpace.isSoftOpen_sInter_finset`, `SoftTopologicalSpace.subset_def`,
  `SoftTopologicalSpace.indiscrete`, `SoftTopologicalSpace.discrete`.
- `SoftTopologicalSpace.GenerateSoftOpen`, `SoftTopologicalSpace.generateFrom`,
  `SoftTopologicalSpace.generateFrom_subset_iff`,
  `SoftTopologicalSpace.isSoftOpen_generateFrom_iff_forall`,
  `SoftTopologicalSpace.IsSoftBase`, `SoftTopologicalSpace.generateFrom_eq_of_isSoftBase`.
- `SoftTopologicalSpace.crispTopology`, `SoftTopologicalSpace.isOpen_crispTopology_iff`,
  `SoftTopologicalSpace.isClosed_crispTopology_iff`, `SoftTopologicalSpace.crispTopology_mono`,
  `SoftTopologicalSpace.indiscrete_ne_discrete_bool`,
  `SoftTopologicalSpace.crispTopology_discrete_bool_true`.
-/

@[expose] public section

/-! ### Soft Sets -/

/-- A *soft set* over a universe `X` with parameter set `E` is a parameter-indexed family of
subsets $F : E \to \mathcal{P}(X)$. -/
structure SoftSet (X E : Type*) where
  /-- The underlying parameter-indexed family of subsets of $X$. -/
  toFun : E → Set X

namespace SoftSet

section Basic

variable {X E : Type*}

/-- Coercion viewing a soft set `F : SoftSet X E` as its underlying map `E → Set X`. -/
instance instCoeFun : CoeFun (SoftSet X E) (fun _ ↦ E → Set X) := ⟨SoftSet.toFun⟩

/-- Evaluating `⟨f⟩ : SoftSet X E` at parameter `e` yields `f e`. -/
@[simp]
lemma coe_mk (f : E → Set X) (e : E) : (⟨f⟩ : SoftSet X E) e = f e := rfl

/-- Two soft sets over `X` with parameter set `E` are equal if they agree at every parameter
`e : E`. -/
@[ext (iff := false)]
theorem ext {F G : SoftSet X E} (h : ∀ e : E, F e = G e) : F = G := by
  cases F
  cases G
  simp only [mk.injEq]
  exact funext h

/-- Two soft sets over `X` with parameter set `E` are equal if and only if they take the same
value at every parameter `e : E`. -/
lemma ext_iff {F G : SoftSet X E} : F = G ↔ ∀ e : E, F e = G e :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- A point `x : X` belongs to a soft set `F : SoftSet X E` (written `x ∈ F`, identifying `x`
with the soft point `SoftSet.point x`) if `x ∈ F e` for every parameter `e : E`. -/
instance instMembership : Membership X (SoftSet X E) where
  mem F x := ∀ e : E, x ∈ F e

/-- Definitional unfolding of soft membership `x ∈ F`. -/
lemma mem_def (x : X) (F : SoftSet X E) : (x ∈ F) = ∀ e : E, x ∈ F e := rfl

/-- A point `x : X` belongs to `F : SoftSet X E` if and only if `x ∈ F e` for all `e : E`. -/
@[simp, grind =]
lemma mem_iff {x : X} {F : SoftSet X E} : x ∈ F ↔ ∀ e : E, x ∈ F e := Iff.rfl

/-- A point `x : X` does not belong to `F : SoftSet X E` if and only if `x ∉ F e` for some
parameter `e : E`. -/
lemma notMem_iff {x : X} {F : SoftSet X E} : x ∉ F ↔ ∃ e : E, x ∉ F e := by
  rw [mem_iff]
  push Not
  rfl

/-- The *soft point* concentrated at `x : X`, assigning `{x}` to every parameter `e : E`. -/
def point (x : X) : SoftSet X E := ⟨fun _ ↦ {x}⟩

/-- Evaluating `SoftSet.point x` at any parameter `e : E` gives `{x}`. -/
@[simp, grind =]
lemma point_apply (x : X) (e : E) : (point x : SoftSet X E) e = {x} := rfl

/-- Soft inclusion `F ⊆ G` holds when `F e ⊆ G e` for every parameter `e : E`. -/
instance instHasSubset : HasSubset (SoftSet X E) := ⟨fun F G ↦ ∀ e : E, F e ⊆ G e⟩

/-- Definitional unfolding of soft inclusion `F ⊆ G`. -/
lemma subset_def (F G : SoftSet X E) : (F ⊆ G) = ∀ e : E, F e ⊆ G e := rfl

/-- Soft inclusion is reflexive. -/
@[refl]
lemma subset_refl (F : SoftSet X E) : F ⊆ F := fun _ ↦ Set.Subset.rfl

/-- Soft inclusion is transitive. -/
lemma subset_trans {F G H : SoftSet X E} (hFG : F ⊆ G) (hGH : G ⊆ H) : F ⊆ H :=
  fun e ↦ (hFG e).trans (hGH e)

/-- Soft inclusion is antisymmetric. -/
lemma subset_antisymm {F G : SoftSet X E} (hFG : F ⊆ G) (hGF : G ⊆ F) : F = G :=
  ext fun e ↦ Set.Subset.antisymm (hFG e) (hGF e)

/-- Two soft sets are equal if and only if each is a soft subset of the other. -/
lemma subset_antisymm_iff {F G : SoftSet X E} : F = G ↔ F ⊆ G ∧ G ⊆ F :=
  ⟨fun h ↦ h ▸ ⟨subset_refl _, subset_refl _⟩, fun ⟨h₁, h₂⟩ ↦ subset_antisymm h₁ h₂⟩

/-- The null (empty) soft set $\widetilde{\Phi}$, assigning $\emptyset$ to every parameter. -/
instance instEmptyCollection : EmptyCollection (SoftSet X E) := ⟨⟨fun _ ↦ ∅⟩⟩

/-- Evaluating the empty soft set at any parameter yields `∅`. -/
@[simp]
lemma empty_apply (e : E) : (∅ : SoftSet X E) e = ∅ := rfl

/-- The absolute (universal) soft set $\widetilde{X}$, assigning `Set.univ` to every parameter. -/
def univ : SoftSet X E := ⟨fun _ ↦ Set.univ⟩

/-- Evaluating `SoftSet.univ` at any parameter yields `Set.univ`. -/
@[simp]
lemma univ_apply (e : E) : (univ : SoftSet X E) e = Set.univ := rfl

/-- The constant soft set associated to a crisp subset `U : Set X`, assigning `U` to every
parameter `e : E`. -/
def const (U : Set X) : SoftSet X E := ⟨fun _ ↦ U⟩

/-- Evaluating `SoftSet.const U` at any parameter yields `U`. -/
@[simp]
lemma const_apply (U : Set X) (e : E) : (const U : SoftSet X E) e = U := rfl

/-- Soft complementation $F^c$, defined parameterwise by `(F e)ᶜ`. -/
instance instCompl : Compl (SoftSet X E) := ⟨fun F ↦ ⟨fun e ↦ (F e)ᶜ⟩⟩

/-- Evaluating the soft complement `Fᶜ` at parameter `e` yields `(F e)ᶜ`. -/
@[simp]
lemma compl_apply (F : SoftSet X E) (e : E) : Fᶜ e = (F e)ᶜ := rfl

/-- Double soft complementation is the identity. -/
@[simp]
lemma compl_compl (F : SoftSet X E) : Fᶜᶜ = F :=
  ext fun _ ↦ _root_.compl_compl _

/-- The soft complement of the empty soft set is the universal soft set. -/
@[simp]
lemma compl_empty : (∅ : SoftSet X E)ᶜ = univ :=
  ext fun _ ↦ Set.compl_empty

/-- The soft complement of the universal soft set is the empty soft set. -/
@[simp]
lemma compl_univ : (univ : SoftSet X E)ᶜ = ∅ :=
  ext fun _ ↦ Set.compl_univ

/-- Binary soft union `F ∪ G`, defined parameterwise by `F e ∪ G e`. -/
instance instUnion : Union (SoftSet X E) := ⟨fun F G ↦ ⟨fun e ↦ F e ∪ G e⟩⟩

/-- Evaluating `F ∪ G` at parameter `e` yields `F e ∪ G e`. -/
@[simp]
lemma union_apply (F G : SoftSet X E) (e : E) : (F ∪ G) e = F e ∪ G e := rfl

/-- Binary soft intersection `F ∩ G`, defined parameterwise by `F e ∩ G e`. -/
instance instInter : Inter (SoftSet X E) := ⟨fun F G ↦ ⟨fun e ↦ F e ∩ G e⟩⟩

/-- Evaluating `F ∩ G` at parameter `e` yields `F e ∩ G e`. -/
@[simp]
lemma inter_apply (F G : SoftSet X E) (e : E) : (F ∩ G) e = F e ∩ G e := rfl

/-- Soft intersection is commutative. -/
lemma inter_comm (F G : SoftSet X E) : F ∩ G = G ∩ F :=
  ext fun _ ↦ Set.inter_comm _ _

/-- Intersecting any soft set on the right with `∅` gives `∅`. -/
lemma inter_empty (F : SoftSet X E) : F ∩ ∅ = ∅ :=
  ext fun _ ↦ Set.inter_empty _

/-- Intersecting `∅` on the left with any soft set gives `∅`. -/
lemma empty_inter (F : SoftSet X E) : ∅ ∩ F = ∅ :=
  ext fun _ ↦ Set.empty_inter _

/-- Intersecting any soft set on the right with `SoftSet.univ` gives the soft set itself. -/
lemma inter_univ (F : SoftSet X E) : F ∩ univ = F :=
  ext fun _ ↦ Set.inter_univ _

/-- Intersecting `SoftSet.univ` on the left with any soft set gives the soft set itself. -/
lemma univ_inter (F : SoftSet X E) : univ ∩ F = F :=
  ext fun _ ↦ Set.univ_inter _

/-- Arbitrary soft union of a collection `S : Set (SoftSet X E)`. -/
def sUnion (S : Set (SoftSet X E)) : SoftSet X E := ⟨fun e ↦ ⋃ F ∈ S, F e⟩

/-- Evaluating `SoftSet.sUnion S` at parameter `e` yields `⋃ F ∈ S, F e`. -/
@[simp]
lemma sUnion_apply (S : Set (SoftSet X E)) (e : E) : sUnion S e = ⋃ F ∈ S, F e := rfl

/-- The soft union of the empty collection is `∅`. -/
lemma sUnion_empty : sUnion (∅ : Set (SoftSet X E)) = ∅ :=
  ext fun _ ↦ by simp

/-- The soft union of a pair `{F, G}` equals `F ∪ G`. -/
lemma sUnion_pair (F G : SoftSet X E) : sUnion {F, G} = F ∪ G :=
  ext fun _ ↦ by simp

/-- Every member of `S` is a soft subset of `SoftSet.sUnion S`. -/
lemma subset_sUnion_of_mem {S : Set (SoftSet X E)} {F : SoftSet X E} (hF : F ∈ S) :
    F ⊆ sUnion S :=
  fun _ _ hx ↦ Set.mem_iUnion₂.mpr ⟨F, hF, hx⟩

/-- If every member of `S` is a soft subset of `G`, then `SoftSet.sUnion S ⊆ G`. -/
lemma sUnion_subset {S : Set (SoftSet X E)} {G : SoftSet X E} (h : ∀ F ∈ S, F ⊆ G) :
    sUnion S ⊆ G :=
  fun e ↦ Set.iUnion₂_subset fun F hF ↦ h F hF e

/-- Indexed soft union of a family `f : ι → SoftSet X E`. -/
def iUnion {ι : Sort*} (f : ι → SoftSet X E) : SoftSet X E := ⟨fun e ↦ ⋃ i, f i e⟩

/-- Evaluating `SoftSet.iUnion f` at parameter `e` yields `⋃ i, f i e`. -/
@[simp]
lemma iUnion_apply {ι : Sort*} (f : ι → SoftSet X E) (e : E) : iUnion f e = ⋃ i, f i e := rfl

/-- Arbitrary soft intersection of a collection `S : Set (SoftSet X E)`. -/
def sInter (S : Set (SoftSet X E)) : SoftSet X E := ⟨fun e ↦ ⋂ F ∈ S, F e⟩

/-- Evaluating `SoftSet.sInter S` at parameter `e` yields `⋂ F ∈ S, F e`. -/
@[simp]
lemma sInter_apply (S : Set (SoftSet X E)) (e : E) : sInter S e = ⋂ F ∈ S, F e := rfl

/-- The soft intersection of the empty collection is `SoftSet.univ`. -/
lemma sInter_empty : sInter (∅ : Set (SoftSet X E)) = univ :=
  ext fun _ ↦ by simp

/-- Inserting a soft set `F` into `S` intersects `F` with `SoftSet.sInter S`. -/
lemma sInter_insert (F : SoftSet X E) (S : Set (SoftSet X E)) :
    sInter (insert F S) = F ∩ sInter S :=
  ext fun _ ↦ by simp

/-- `SoftSet.sInter S` is a soft subset of every member of `S`. -/
lemma sInter_subset_of_mem {S : Set (SoftSet X E)} {F : SoftSet X E} (hF : F ∈ S) :
    sInter S ⊆ F :=
  fun _ _ hx ↦ Set.mem_iInter₂.mp hx F hF

/-- If `G` is a soft subset of every member of `S`, then `G ⊆ SoftSet.sInter S`. -/
lemma subset_sInter {S : Set (SoftSet X E)} {G : SoftSet X E} (h : ∀ F ∈ S, G ⊆ F) :
    G ⊆ sInter S :=
  fun e ↦ Set.subset_iInter₂ fun F hF ↦ h F hF e

/-- Indexed soft intersection of a family `f : ι → SoftSet X E`. -/
def iInter {ι : Sort*} (f : ι → SoftSet X E) : SoftSet X E := ⟨fun e ↦ ⋂ i, f i e⟩

/-- Evaluating `SoftSet.iInter f` at parameter `e` yields `⋂ i, f i e`. -/
@[simp]
lemma iInter_apply {ι : Sort*} (f : ι → SoftSet X E) (e : E) : iInter f e = ⋂ i, f i e := rfl

/-- The constant soft set of `∅` is the empty soft set. -/
lemma const_empty : (const (∅ : Set X) : SoftSet X E) = ∅ := rfl

/-- The constant soft set of `Set.univ` is `SoftSet.univ`. -/
lemma const_univ : (const (Set.univ : Set X) : SoftSet X E) = univ := rfl

/-- Complementation commutes with `SoftSet.const`. -/
lemma const_compl (U : Set X) : (const U : SoftSet X E)ᶜ = const Uᶜ := rfl

/-- Binary union commutes with `SoftSet.const`. -/
lemma const_union (U V : Set X) : (const U : SoftSet X E) ∪ const V = const (U ∪ V) := rfl

/-- Binary intersection commutes with `SoftSet.const`. -/
lemma const_inter (U V : Set X) : (const U : SoftSet X E) ∩ const V = const (U ∩ V) := rfl

/-- Arbitrary union commutes with `SoftSet.const`. -/
lemma const_sUnion (S : Set (Set X)) :
    sUnion ((const : Set X → SoftSet X E) '' S) = const (⋃₀ S) :=
  ext fun _ ↦ by simp [Set.sUnion_eq_biUnion]

/-- Indexed union commutes with `SoftSet.const`. -/
lemma const_iUnion {ι : Sort*} (f : ι → Set X) :
    iUnion (fun i ↦ (const (f i) : SoftSet X E)) = const (⋃ i, f i) :=
  ext fun _ ↦ by simp

/-- Arbitrary intersection commutes with `SoftSet.const`. -/
lemma const_sInter (S : Set (Set X)) :
    sInter ((const : Set X → SoftSet X E) '' S) = const (⋂₀ S) :=
  ext fun _ ↦ by simp [Set.sInter_eq_biInter]

/-- Indexed intersection commutes with `SoftSet.const`. -/
lemma const_iInter {ι : Sort*} (f : ι → Set X) :
    iInter (fun i ↦ (const (f i) : SoftSet X E)) = const (⋂ i, f i) :=
  ext fun _ ↦ by simp

/-- When `E` is nonempty, `SoftSet.const : Set X → SoftSet X E` is injective. -/
lemma const_injective [Nonempty E] : Function.Injective (const : Set X → SoftSet X E) := by
  intro U V h
  obtain ⟨e⟩ := ‹Nonempty E›
  simpa using congrArg (fun F : SoftSet X E ↦ F e) h

/-- Every point of `X` belongs to `SoftSet.univ`. -/
lemma mem_univ (x : X) : x ∈ (univ : SoftSet X E) := fun _ ↦ Set.mem_univ x

/-- When `E` is nonempty, no point of `X` belongs to the empty soft set. -/
lemma notMem_empty [Nonempty E] (x : X) : x ∉ (∅ : SoftSet X E) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  exact fun h ↦ h e

/-- A point belongs to `F ∩ G` if and only if it belongs to both `F` and `G`. -/
lemma mem_inter_iff {x : X} {F G : SoftSet X E} : x ∈ F ∩ G ↔ x ∈ F ∧ x ∈ G := by
  simp only [mem_iff, inter_apply, Set.mem_inter_iff, forall_and]

/-- When `E` is nonempty, `x ∈ SoftSet.const U` if and only if `x ∈ U`. -/
lemma mem_const_iff [Nonempty E] {x : X} {U : Set X} :
    x ∈ (const U : SoftSet X E) ↔ x ∈ U := by
  simp only [mem_iff, const_apply, forall_const]

/-- The soft point `SoftSet.point x` is a soft subset of `F` if and only if `x ∈ F`. -/
lemma point_subset_iff {x : X} {F : SoftSet X E} : point x ⊆ F ↔ x ∈ F := by
  simp only [subset_def, point_apply, Set.singleton_subset_iff, mem_iff]

/-- When `E` is nonempty, if `SoftSet.point x ∩ F = ∅`, then `x ∉ F`. -/
lemma notMem_of_point_inter_empty [Nonempty E] {x : X} {F : SoftSet X E}
    (h : point x ∩ F = ∅) : x ∉ F := by
  intro hx
  obtain ⟨e⟩ := ‹Nonempty E›
  have hxe : x ∈ (point x ∩ F) e := ⟨Set.mem_singleton x, hx e⟩
  have hmem := congrArg (fun G : SoftSet X E ↦ x ∈ G e) h
  simpa using hmem.mp hxe

/-- Soft complementation reverses soft inclusion. -/
lemma compl_subset_compl {F G : SoftSet X E} : Fᶜ ⊆ Gᶜ ↔ G ⊆ F := by
  simp only [subset_def, compl_apply, Set.compl_subset_compl]

/-- De Morgan's law for soft complement and binary union. -/
lemma compl_union (F G : SoftSet X E) : (F ∪ G)ᶜ = Fᶜ ∩ Gᶜ :=
  ext fun _ ↦ Set.compl_union _ _

/-- De Morgan's law for soft complement and binary intersection. -/
lemma compl_inter (F G : SoftSet X E) : (F ∩ G)ᶜ = Fᶜ ∪ Gᶜ :=
  ext fun _ ↦ Set.compl_inter _ _

/-- Soft union of the range of an indexed family equals its indexed soft union. -/
lemma sUnion_range {ι : Sort*} (f : ι → SoftSet X E) : sUnion (Set.range f) = iUnion f :=
  ext fun _ ↦ by simp

/-- Soft intersection of the range of an indexed family equals its indexed soft intersection. -/
lemma sInter_range {ι : Sort*} (f : ι → SoftSet X E) : sInter (Set.range f) = iInter f :=
  ext fun _ ↦ by simp

/-- De Morgan's law for soft complement and arbitrary union. -/
lemma compl_sUnion (S : Set (SoftSet X E)) : (sUnion S)ᶜ = sInter (Compl.compl '' S) :=
  ext fun _ ↦ by simp

/-- De Morgan's law for soft complement and arbitrary intersection. -/
lemma compl_sInter (S : Set (SoftSet X E)) : (sInter S)ᶜ = sUnion (Compl.compl '' S) :=
  ext fun _ ↦ by simp

/-- De Morgan's law for soft complement and indexed intersection. -/
lemma compl_iInter {ι : Sort*} (f : ι → SoftSet X E) : (iInter f)ᶜ = iUnion fun i ↦ (f i)ᶜ :=
  ext fun _ ↦ by simp

end Basic

section Slice

variable {X E : Type*}

/-- The single-slice soft set equal to `H` at parameter `e` and `∅` at every `e' ≠ e`. -/
noncomputable def singleAt (e : E) (H : Set X) : SoftSet X E :=
  ⟨fun e' ↦ @ite _ (e' = e) (Classical.propDecidable _) H ∅⟩

/-- The co-single-slice soft set equal to `G` at parameter `e` and `Set.univ` at every `e' ≠ e`. -/
noncomputable def coSingleAt (e : E) (G : Set X) : SoftSet X E :=
  ⟨fun e' ↦ @ite _ (e' = e) (Classical.propDecidable _) G Set.univ⟩

/-- Definitional unfolding of `SoftSet.singleAt`. -/
lemma singleAt_def (e : E) (H : Set X) :
    singleAt e H = ⟨fun e' ↦ @ite _ (e' = e) (Classical.propDecidable _) H ∅⟩ := rfl

/-- Definitional unfolding of `SoftSet.coSingleAt`. -/
lemma coSingleAt_def (e : E) (G : Set X) :
    coSingleAt e G = ⟨fun e' ↦ @ite _ (e' = e) (Classical.propDecidable _) G Set.univ⟩ := rfl

/-- Evaluating `SoftSet.singleAt e H` at `e` returns `H`. -/
@[simp]
lemma singleAt_self (e : E) (H : Set X) : singleAt e H e = H := by
  classical
  simp [singleAt]

/-- Evaluating `SoftSet.singleAt e H` at `e' ≠ e` returns `∅`. -/
@[simp]
lemma singleAt_ne {e e' : E} {H : Set X} (h : e' ≠ e) : singleAt e H e' = ∅ := by
  classical
  simp [singleAt, h]

/-- Evaluating `SoftSet.coSingleAt e G` at `e` returns `G`. -/
@[simp]
lemma coSingleAt_self (e : E) (G : Set X) : coSingleAt e G e = G := by
  classical
  simp [coSingleAt]

/-- Evaluating `SoftSet.coSingleAt e G` at `e' ≠ e` returns `Set.univ`. -/
@[simp]
lemma coSingleAt_ne {e e' : E} {G : Set X} (h : e' ≠ e) : coSingleAt e G e' = Set.univ := by
  classical
  simp [coSingleAt, h]

/-- The soft complement of `SoftSet.singleAt e H` is `SoftSet.coSingleAt e Hᶜ`. -/
@[simp]
lemma compl_singleAt (e : E) (H : Set X) : (singleAt e H)ᶜ = coSingleAt e Hᶜ := by
  classical
  ext e'
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

/-- The soft complement of `SoftSet.coSingleAt e G` is `SoftSet.singleAt e Gᶜ`. -/
@[simp]
lemma compl_coSingleAt (e : E) (G : Set X) : (coSingleAt e G)ᶜ = singleAt e Gᶜ := by
  classical
  ext e'
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

/-- A point `x : X` belongs to `SoftSet.coSingleAt e G` if and only if `x ∈ G`. -/
@[simp high]
lemma mem_coSingleAt_iff {e : E} {G : Set X} {x : X} : x ∈ coSingleAt e G ↔ x ∈ G := by
  constructor
  · intro hx
    simpa [coSingleAt_self] using hx e
  · intro hx e'
    classical
    by_cases h : e' = e
    · subst h; simpa using hx
    · simp [h]

/-- If `H` and `G` are disjoint subsets of `X`, then `SoftSet.singleAt e H` and
`SoftSet.coSingleAt e G` are soft disjoint. -/
lemma singleAt_inter_coSingleAt_eq_empty {e : E} {H G : Set X} (h : H ∩ G = ∅) :
    singleAt e H ∩ coSingleAt e G = ∅ := by
  classical
  ext e'
  by_cases he : e' = e
  · subst he
    rw [inter_apply, singleAt_self, coSingleAt_self, empty_apply, h]
  · simp [he]

end Slice

end SoftSet

/-! ### Soft Topological Spaces -/

/-- A *soft topological space* on `X` with parameter set `E` (in the sense of Shabir and Naz) is a
predicate `IsSoftOpen : SoftSet X E → Prop` containing `∅` and `SoftSet.univ` and closed under
binary soft intersections and arbitrary soft unions. -/
@[ext]
class SoftTopologicalSpace (X E : Type*) where
  /-- Predicate distinguishing the soft open sets in the soft topology. -/
  IsSoftOpen : SoftSet X E → Prop
  /-- The empty soft set $\widetilde{\Phi}$ is soft open. -/
  isSoftOpen_empty : IsSoftOpen ∅
  /-- The universal soft set $\widetilde{X}$ is soft open. -/
  isSoftOpen_univ : IsSoftOpen SoftSet.univ
  /-- The intersection of two soft open sets is soft open. -/
  isSoftOpen_inter : ∀ F G, IsSoftOpen F → IsSoftOpen G → IsSoftOpen (F ∩ G)
  /-- The union of any collection of soft open sets is soft open. -/
  isSoftOpen_sUnion : ∀ S, (∀ F ∈ S, IsSoftOpen F) → IsSoftOpen (SoftSet.sUnion S)

namespace SoftTopologicalSpace

section Basic

variable {X E : Type*}

/-- Two soft topological spaces on `X` with parameter set `E` are equal if and only if they have
the same soft open sets. -/
lemma ext_iff_isSoftOpen {τ₁ τ₂ : SoftTopologicalSpace X E} :
    τ₁ = τ₂ ↔ ∀ F : SoftSet X E, τ₁.IsSoftOpen F ↔ τ₂.IsSoftOpen F :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ by ext F; exact h F⟩

/-- The binary union of two soft open sets is soft open. -/
lemma isSoftOpen_union (τ : SoftTopologicalSpace X E) {F G : SoftSet X E}
    (hF : τ.IsSoftOpen F) (hG : τ.IsSoftOpen G) : τ.IsSoftOpen (F ∪ G) := by
  rw [← SoftSet.sUnion_pair]
  refine τ.isSoftOpen_sUnion {F, G} ?_
  rintro H (rfl | rfl)
  · exact hF
  · exact hG

/-- The indexed union of an arbitrary family of soft open sets is soft open. -/
lemma isSoftOpen_iUnion (τ : SoftTopologicalSpace X E) {ι : Sort*} {f : ι → SoftSet X E}
    (hf : ∀ i, τ.IsSoftOpen (f i)) : τ.IsSoftOpen (SoftSet.iUnion f) := by
  rw [← SoftSet.sUnion_range]
  exact τ.isSoftOpen_sUnion _ (Set.forall_mem_range.2 hf)

/-- The soft intersection of a finite collection of soft open sets is soft open. -/
lemma isSoftOpen_sInter_of_finite (τ : SoftTopologicalSpace X E) {S : Set (SoftSet X E)}
    (hfin : S.Finite) (hS : ∀ F ∈ S, τ.IsSoftOpen F) : τ.IsSoftOpen (SoftSet.sInter S) := by
  induction S, hfin using Set.Finite.induction_on with
  | empty => simpa [SoftSet.sInter_empty] using τ.isSoftOpen_univ
  | insert _ _ ih =>
    simp only [SoftSet.sInter_insert, Set.forall_mem_insert] at hS ⊢
    exact τ.isSoftOpen_inter _ _ hS.1 (ih hS.2)

/-- The soft intersection of a `Finset` of soft open sets is soft open. -/
lemma isSoftOpen_sInter_finset (τ : SoftTopologicalSpace X E) (S : Finset (SoftSet X E))
    (hS : ∀ F ∈ S, τ.IsSoftOpen F) :
    τ.IsSoftOpen (SoftSet.sInter (S : Set (SoftSet X E))) :=
  τ.isSoftOpen_sInter_of_finite S.finite_toSet hS

/-- The indexed soft intersection over a `Finset` of soft open sets is soft open. -/
lemma isSoftOpen_biInter_finset (τ : SoftTopologicalSpace X E) {α : Type*} (s : Finset α)
    (f : α → SoftSet X E) (hf : ∀ a ∈ s, τ.IsSoftOpen (f a)) :
    τ.IsSoftOpen (SoftSet.sInter (f '' (s : Set α))) :=
  τ.isSoftOpen_sInter_of_finite (s.finite_toSet.image f) (Set.forall_mem_image.2 hf)

/-- The indexed soft intersection of a `Finite` family of soft open sets is soft open. -/
lemma isSoftOpen_iInter_of_finite {ι : Type*} [Finite ι] (τ : SoftTopologicalSpace X E)
    {f : ι → SoftSet X E} (hf : ∀ i, τ.IsSoftOpen (f i)) :
    τ.IsSoftOpen (SoftSet.iInter f) := by
  rw [← SoftSet.sInter_range]
  exact τ.isSoftOpen_sInter_of_finite (Set.finite_range f) (Set.forall_mem_range.2 hf)

/-- A soft set `F : SoftSet X E` is *soft closed* if its soft complement `Fᶜ` is soft open. -/
def IsSoftClosed [τ : SoftTopologicalSpace X E] (F : SoftSet X E) : Prop :=
  τ.IsSoftOpen Fᶜ

/-- Definitional unfolding of `SoftTopologicalSpace.IsSoftClosed`. -/
lemma isSoftClosed_def [τ : SoftTopologicalSpace X E] (F : SoftSet X E) :
    IsSoftClosed F = τ.IsSoftOpen Fᶜ := rfl

/-- `Fᶜ` is soft closed if and only if `F` is soft open. -/
@[simp, grind =]
lemma isSoftClosed_compl_iff [τ : SoftTopologicalSpace X E] {F : SoftSet X E} :
    IsSoftClosed Fᶜ ↔ τ.IsSoftOpen F := by
  rw [isSoftClosed_def, SoftSet.compl_compl]

/-- `Fᶜ` is soft open if and only if `F` is soft closed. -/
@[simp]
lemma isSoftOpen_compl_iff [τ : SoftTopologicalSpace X E] {F : SoftSet X E} :
    τ.IsSoftOpen Fᶜ ↔ IsSoftClosed F := Iff.rfl

/-- The empty soft set is soft closed. -/
lemma isSoftClosed_empty [τ : SoftTopologicalSpace X E] : IsSoftClosed (∅ : SoftSet X E) := by
  rw [isSoftClosed_def, SoftSet.compl_empty]
  exact τ.isSoftOpen_univ

/-- The universal soft set is soft closed. -/
lemma isSoftClosed_univ [τ : SoftTopologicalSpace X E] :
    IsSoftClosed (SoftSet.univ : SoftSet X E) := by
  rw [isSoftClosed_def, SoftSet.compl_univ]
  exact τ.isSoftOpen_empty

/-- The binary union of two soft closed sets is soft closed. -/
lemma isSoftClosed_union [τ : SoftTopologicalSpace X E] {F G : SoftSet X E}
    (hF : IsSoftClosed F) (hG : IsSoftClosed G) : IsSoftClosed (F ∪ G) := by
  rw [isSoftClosed_def, SoftSet.compl_union]
  exact τ.isSoftOpen_inter _ _ hF hG

/-- The binary intersection of two soft closed sets is soft closed. -/
lemma isSoftClosed_inter [τ : SoftTopologicalSpace X E] {F G : SoftSet X E}
    (hF : IsSoftClosed F) (hG : IsSoftClosed G) : IsSoftClosed (F ∩ G) := by
  rw [isSoftClosed_def, SoftSet.compl_inter]
  exact τ.isSoftOpen_union hF hG

/-- The arbitrary soft intersection of a collection of soft closed sets is soft closed. -/
lemma isSoftClosed_sInter [τ : SoftTopologicalSpace X E] {S : Set (SoftSet X E)}
    (hS : ∀ F ∈ S, IsSoftClosed F) : IsSoftClosed (SoftSet.sInter S) := by
  rw [isSoftClosed_def, SoftSet.compl_sInter]
  exact τ.isSoftOpen_sUnion _ fun _ ⟨G, hG, hGc⟩ ↦ hGc ▸ hS G hG

/-- The indexed soft intersection of an arbitrary family of soft closed sets is soft closed. -/
lemma isSoftClosed_iInter [τ : SoftTopologicalSpace X E] {ι : Sort*} {f : ι → SoftSet X E}
    (hf : ∀ i, IsSoftClosed (f i)) : IsSoftClosed (SoftSet.iInter f) := by
  rw [isSoftClosed_def, SoftSet.compl_iInter]
  exact τ.isSoftOpen_iUnion hf

end Basic

section OrderAndConstructions

variable {X E : Type*}

/-- Soft topology inclusion `τ₁ ⊆ τ₂` holds when every `τ₁`-soft open set is `τ₂`-soft open
(`τ₂` is finer than `τ₁`). -/
instance instHasSubset : HasSubset (SoftTopologicalSpace X E) :=
  ⟨fun τ₁ τ₂ ↦ ∀ F, τ₁.IsSoftOpen F → τ₂.IsSoftOpen F⟩

/-- Definitional unfolding of soft topology inclusion `τ₁ ⊆ τ₂`. -/
lemma subset_def (τ₁ τ₂ : SoftTopologicalSpace X E) :
    (τ₁ ⊆ τ₂) = ∀ F, τ₁.IsSoftOpen F → τ₂.IsSoftOpen F := rfl

/-- Soft topology inclusion is reflexive. -/
@[refl]
lemma subset_refl (τ : SoftTopologicalSpace X E) : τ ⊆ τ := fun _ h ↦ h

/-- Soft topology inclusion is transitive. -/
lemma subset_trans {τ₁ τ₂ τ₃ : SoftTopologicalSpace X E} (h₁₂ : τ₁ ⊆ τ₂) (h₂₃ : τ₂ ⊆ τ₃) :
    τ₁ ⊆ τ₃ :=
  fun F hF ↦ h₂₃ F (h₁₂ F hF)

/-- Soft topology inclusion is antisymmetric. -/
lemma subset_antisymm {τ₁ τ₂ : SoftTopologicalSpace X E} (h₁₂ : τ₁ ⊆ τ₂) (h₂₁ : τ₂ ⊆ τ₁) :
    τ₁ = τ₂ := by
  ext F
  exact ⟨h₁₂ F, h₂₁ F⟩

/-- The *indiscrete* soft topology on `X` with parameter set `E`, whose only soft open sets are
`∅` and `SoftSet.univ`. -/
@[instance_reducible]
def indiscrete (X E : Type*) : SoftTopologicalSpace X E where
  IsSoftOpen F := F = ∅ ∨ F = SoftSet.univ
  isSoftOpen_empty := Or.inl rfl
  isSoftOpen_univ := Or.inr rfl
  isSoftOpen_inter := by
    rintro F G (rfl | rfl) (rfl | rfl)
    · exact Or.inl (SoftSet.empty_inter _)
    · exact Or.inl (SoftSet.empty_inter _)
    · exact Or.inl (SoftSet.inter_empty _)
    · exact Or.inr (SoftSet.inter_univ _)
  isSoftOpen_sUnion := by
    intro S hS
    classical
    by_cases huniv : SoftSet.univ ∈ S
    · right
      ext e x
      simp only [SoftSet.sUnion_apply, SoftSet.univ_apply, Set.mem_iUnion, exists_prop,
        Set.mem_univ, iff_true]
      exact ⟨SoftSet.univ, huniv, Set.mem_univ x⟩
    · left
      ext e x
      simp only [SoftSet.sUnion_apply, SoftSet.empty_apply, Set.mem_iUnion, exists_prop,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro F hF hx
      rcases hS F hF with rfl | rfl
      · exact hx
      · exact huniv hF

/-- A soft set is open in `SoftTopologicalSpace.indiscrete X E` if and only if it is `∅` or
`SoftSet.univ`. -/
lemma isSoftOpen_indiscrete_iff {F : SoftSet X E} :
    (indiscrete X E).IsSoftOpen F ↔ F = ∅ ∨ F = SoftSet.univ := Iff.rfl

/-- `SoftTopologicalSpace.indiscrete X E` is coarser than every soft topology on `X` with
parameter set `E`. -/
lemma indiscrete_subset (τ : SoftTopologicalSpace X E) : indiscrete X E ⊆ τ := by
  rintro F (rfl | rfl)
  · exact τ.isSoftOpen_empty
  · exact τ.isSoftOpen_univ

/-- The *discrete* soft topology on `X` with parameter set `E`, in which every soft set is soft
open. -/
@[instance_reducible]
def discrete (X E : Type*) : SoftTopologicalSpace X E where
  IsSoftOpen _ := True
  isSoftOpen_empty := trivial
  isSoftOpen_univ := trivial
  isSoftOpen_inter _ _ _ _ := trivial
  isSoftOpen_sUnion _ _ := trivial

/-- Every soft set is open in `SoftTopologicalSpace.discrete X E`. -/
@[simp]
lemma isSoftOpen_discrete (F : SoftSet X E) : (discrete X E).IsSoftOpen F := trivial

/-- Every soft topology on `X` with parameter set `E` is coarser than
`SoftTopologicalSpace.discrete X E`. -/
lemma subset_discrete (τ : SoftTopologicalSpace X E) : τ ⊆ discrete X E :=
  fun _ _ ↦ trivial

/-- The soft open sets of the coarsest soft topology containing a generating collection
`F : Set (SoftSet X E)`. -/
inductive GenerateSoftOpen (F : Set (SoftSet X E)) : SoftSet X E → Prop
  /-- Every generator in `F` is soft open. -/
  | basic : ∀ A ∈ F, GenerateSoftOpen F A
  /-- The empty soft set is soft open. -/
  | empty : GenerateSoftOpen F ∅
  /-- The universal soft set is soft open. -/
  | univ : GenerateSoftOpen F SoftSet.univ
  /-- Finite soft intersections of soft open sets are soft open. -/
  | inter : ∀ A B, GenerateSoftOpen F A → GenerateSoftOpen F B → GenerateSoftOpen F (A ∩ B)
  /-- Arbitrary soft unions of soft open sets are soft open. -/
  | sUnion : ∀ S : Set (SoftSet X E),
      (∀ A ∈ S, GenerateSoftOpen F A) → GenerateSoftOpen F (SoftSet.sUnion S)

/-- The coarsest soft topology on `X` with parameter set `E` containing a generating collection
`F : Set (SoftSet X E)`. -/
@[instance_reducible]
def generateFrom (F : Set (SoftSet X E)) : SoftTopologicalSpace X E where
  IsSoftOpen := GenerateSoftOpen F
  isSoftOpen_empty := GenerateSoftOpen.empty
  isSoftOpen_univ := GenerateSoftOpen.univ
  isSoftOpen_inter := GenerateSoftOpen.inter
  isSoftOpen_sUnion := GenerateSoftOpen.sUnion

/-- Every member of `F` is soft open in `SoftTopologicalSpace.generateFrom F`. -/
lemma isSoftOpen_generateFrom_of_mem {F : Set (SoftSet X E)} {A : SoftSet X E} (hA : A ∈ F) :
    (generateFrom F).IsSoftOpen A :=
  GenerateSoftOpen.basic A hA

/-- `SoftTopologicalSpace.generateFrom F` is coarser than `τ` if and only if every member of `F`
is soft open in `τ`. -/
lemma generateFrom_subset_iff {F : Set (SoftSet X E)} {τ : SoftTopologicalSpace X E} :
    generateFrom F ⊆ τ ↔ ∀ A ∈ F, τ.IsSoftOpen A := by
  constructor
  · intro h A hA
    exact h A (isSoftOpen_generateFrom_of_mem hA)
  · intro h A hA
    induction hA with
    | basic A hA => exact h A hA
    | empty => exact τ.isSoftOpen_empty
    | univ => exact τ.isSoftOpen_univ
    | inter _ _ _ _ ihA ihB => exact τ.isSoftOpen_inter _ _ ihA ihB
    | sUnion S _ ihS => exact τ.isSoftOpen_sUnion S ihS

/-- A soft set `A` is soft open in `SoftTopologicalSpace.generateFrom F` if and only if it is
soft open in every soft topology containing `F`. -/
lemma isSoftOpen_generateFrom_iff_forall {F : Set (SoftSet X E)} {A : SoftSet X E} :
    (generateFrom F).IsSoftOpen A ↔
      ∀ τ : SoftTopologicalSpace X E, (∀ B ∈ F, τ.IsSoftOpen B) → τ.IsSoftOpen A := by
  constructor
  · intro hA τ hτ
    exact (generateFrom_subset_iff.mpr hτ) A hA
  · intro h
    exact h (generateFrom F) fun _ hB ↦ isSoftOpen_generateFrom_of_mem hB

/-- Monotonicity of `SoftTopologicalSpace.generateFrom` with respect to inclusion of generating
collections. -/
lemma generateFrom_mono {F₁ F₂ : Set (SoftSet X E)} (h : F₁ ⊆ F₂) :
    generateFrom F₁ ⊆ generateFrom F₂ :=
  generateFrom_subset_iff.mpr fun _ hA ↦ isSoftOpen_generateFrom_of_mem (h hA)

/-- A collection `B : Set (SoftSet X E)` is a *soft base* for `τ` if every member of `B` is soft
open in `τ` and every `τ`-soft open set is a soft union of members of `B`. -/
def IsSoftBase (τ : SoftTopologicalSpace X E) (B : Set (SoftSet X E)) : Prop :=
  (∀ F ∈ B, τ.IsSoftOpen F) ∧ ∀ F, τ.IsSoftOpen F → ∃ S ⊆ B, F = SoftSet.sUnion S

/-- Unfolding characterization of `SoftTopologicalSpace.IsSoftBase`. -/
lemma isSoftBase_iff (τ : SoftTopologicalSpace X E) (B : Set (SoftSet X E)) :
    IsSoftBase τ B ↔
      (∀ F ∈ B, τ.IsSoftOpen F) ∧ ∀ F, τ.IsSoftOpen F → ∃ S ⊆ B, F = SoftSet.sUnion S :=
  Iff.rfl

/-- A soft base `B` for `τ` generates `τ`. -/
lemma generateFrom_eq_of_isSoftBase {τ : SoftTopologicalSpace X E} {B : Set (SoftSet X E)}
    (hB : IsSoftBase τ B) : generateFrom B = τ := by
  apply subset_antisymm
  · exact generateFrom_subset_iff.mpr hB.1
  · intro F hF
    obtain ⟨S, hSB, rfl⟩ := hB.2 F hF
    exact (generateFrom B).isSoftOpen_sUnion S fun A hA ↦
      isSoftOpen_generateFrom_of_mem (hSB hA)

end OrderAndConstructions

section CrispTopology

open scoped Topology

variable {X E : Type*}

/-- The Shabir–Naz *crisp topology* $\tau_e = \{F(e) \mid F \in \tau\}$ on `X` induced by a soft
topology `τ : SoftTopologicalSpace X E` at parameter `e : E`. -/
@[instance_reducible]
def crispTopology (τ : SoftTopologicalSpace X E) (e : E) : TopologicalSpace X where
  IsOpen U := ∃ F : SoftSet X E, τ.IsSoftOpen F ∧ F e = U
  isOpen_univ := ⟨SoftSet.univ, τ.isSoftOpen_univ, rfl⟩
  isOpen_inter U V := fun ⟨F, hF, hFe⟩ ⟨G, hG, hGe⟩ ↦
    ⟨F ∩ G, τ.isSoftOpen_inter F G hF hG, by rw [SoftSet.inter_apply, hFe, hGe]⟩
  isOpen_sUnion S hS := by
    refine ⟨SoftSet.sUnion {G : SoftSet X E | τ.IsSoftOpen G ∧ G e ∈ S},
      τ.isSoftOpen_sUnion _ fun _ hG ↦ hG.1, ?_⟩
    ext x
    simp only [SoftSet.sUnion_apply, Set.mem_iUnion, exists_prop, Set.mem_sUnion]
    constructor
    · rintro ⟨G, hG, hx⟩
      exact ⟨G e, hG.2, hx⟩
    · rintro ⟨U, hUS, hx⟩
      rcases hS U hUS with ⟨G, hG, hGe⟩
      exact ⟨G, ⟨hG, hGe.symm ▸ hUS⟩, hGe.symm ▸ hx⟩

/-- A subset `U : Set X` is open in `τ.crispTopology e` if and only if `U = F e` for some
`τ`-soft open set `F`. -/
lemma isOpen_crispTopology_iff (τ : SoftTopologicalSpace X E) (e : E) (U : Set X) :
    IsOpen[τ.crispTopology e] U ↔ ∃ F : SoftSet X E, τ.IsSoftOpen F ∧ F e = U :=
  Iff.rfl

/-- A subset `C : Set X` is closed in `τ.crispTopology e` if and only if `C = F e` for some
`τ`-soft closed set `F`. -/
lemma isClosed_crispTopology_iff (τ : SoftTopologicalSpace X E) (e : E) (C : Set X) :
    IsClosed[τ.crispTopology e] C ↔ ∃ F : SoftSet X E, @IsSoftClosed _ _ τ F ∧ F e = C := by
  rw [← @isOpen_compl_iff _ C (τ.crispTopology e), isOpen_crispTopology_iff]
  constructor
  · rintro ⟨G, hG, hGe⟩
    refine ⟨Gᶜ, ?_, ?_⟩
    · rw [@isSoftClosed_def _ _ τ Gᶜ, SoftSet.compl_compl]
      exact hG
    · rw [SoftSet.compl_apply, hGe, compl_compl]
  · rintro ⟨F, hF, hFe⟩
    exact ⟨Fᶜ, hF, by rw [SoftSet.compl_apply, hFe]⟩

/-- Refinement of soft topologies reverses order on induced crisp topologies: if `τ₁ ⊆ τ₂`, then
`τ₂.crispTopology e ≤ τ₁.crispTopology e` (so `τ₂.crispTopology e` is finer than
`τ₁.crispTopology e`). -/
lemma crispTopology_mono {τ₁ τ₂ : SoftTopologicalSpace X E} (h : τ₁ ⊆ τ₂) (e : E) :
    τ₂.crispTopology e ≤ τ₁.crispTopology e :=
  fun _ ⟨F, hF, hFe⟩ ↦ ⟨F, h F hF, hFe⟩

/-- Every crisp topology induced by `SoftTopologicalSpace.discrete X E` is the discrete topology
`⊥`. -/
lemma crispTopology_discrete (X : Type*) {E : Type*} (e : E) :
    (discrete X E).crispTopology e = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro U _
  exact ⟨SoftSet.const U, isSoftOpen_discrete _, rfl⟩

/-- Every crisp topology induced by `SoftTopologicalSpace.indiscrete X E` is the indiscrete
topology `⊤`. -/
lemma crispTopology_indiscrete (X : Type*) {E : Type*} (e : E) :
    (indiscrete X E).crispTopology e = ⊤ := by
  refine le_antisymm le_top ?_
  rintro U ⟨F, hF, rfl⟩
  rcases hF with rfl | rfl
  · exact @isOpen_empty _ ⊤
  · exact @isOpen_univ _ ⊤

/-- On `Bool` with parameter set `Bool`, the indiscrete and discrete soft topologies are
distinct. -/
theorem indiscrete_ne_discrete_bool : indiscrete Bool Bool ≠ discrete Bool Bool := by
  intro h
  have hopen : (indiscrete Bool Bool).IsSoftOpen (SoftSet.const {true}) := by
    rw [h]
    exact isSoftOpen_discrete _
  rcases isSoftOpen_indiscrete_iff.mp hopen with hbot | htop
  · have htrue := congrArg (fun F : SoftSet Bool Bool ↦ true ∈ F true) hbot
    simp at htrue
  · have hfalse := congrArg (fun F : SoftSet Bool Bool ↦ false ∈ F true) htop
    simp at hfalse

/-- The crisp topology of `SoftTopologicalSpace.discrete Bool Bool` at parameter `true` equals the
discrete topology `⊥` on `Bool`. -/
theorem crispTopology_discrete_bool_true :
    (discrete Bool Bool).crispTopology true = ⊥ :=
  crispTopology_discrete Bool true

end CrispTopology

end SoftTopologicalSpace

end
