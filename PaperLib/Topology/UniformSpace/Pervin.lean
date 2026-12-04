module

public import PaperLib.Topology.UniformSpace.InducedTopology

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Preorder, Specialization, and Pervin Quasi-Uniformities

This module formalizes the preorder quasi-uniformity on a preordered type, the specialization
quasi-uniformity and the Pervin quasi-uniformity on a topological space, the characterization of
monotone and continuous maps as entourage uniformly continuous maps, and recovery of any topology
from its Pervin quasi-uniformity.

## Main declarations

- `QuasiUniformity.preorderEntourage`, `QuasiUniformity.preorderQuasiUniformity`,
  `QuasiUniformity.monotone_iff_isEntourageUniformContinuous_preorderQuasiUniformity`: preorder
  entourages and quasi-uniformities and the characterization of monotone maps.
- `QuasiUniformity.specializationEntourage`, `QuasiUniformity.specializationQuasiUniformity`,
  `QuasiUniformity.specializationEntourage_eq_preorderEntourage`,
  `QuasiUniformity.specializationQuasiUniformity_eq_preorderQuasiUniformity`: specialization
  entourages and quasi-uniformities and their compatibility with `specializationPreorder`.
- `QuasiUniformity.pervinSubbasicEntourage`, `QuasiUniformity.pervinBasicEntourage`,
  `QuasiUniformity.pervinQuasiUniformity`, `QuasiUniformity.inducedTopology_pervinQuasiUniformity`,
  `QuasiUniformity.continuous_iff_isEntourageUniformContinuous_pervinQuasiUniformity`: Pervin
  subbasic and basic entourages, the Pervin quasi-uniformity, continuous-map functoriality, and
  topological recovery $\tau(\mathcal{U}_{\mathrm{Pervin}}(X)) = \tau$.
- `QuasiUniformity.not_isSymmetricUniformity_pervinQuasiUniformity_real`,
  `QuasiUniformity.pervinQuasiUniformity_ne_specializationQuasiUniformity_real`,
  `QuasiUniformity.not_isSymmetricUniformity_specializationQuasiUniformity_preorder_real`,
  `QuasiUniformity.not_isSymmetricUniformity_preorderQuasiUniformity_real`: asymmetry and
  separation counterexamples on $\mathbb{R}$.
-/

public section

section PreorderQuasiUniformity

namespace QuasiUniformity

variable {X Y : Type*}

variable (X) in
/-- The preorder entourage $E_\le = \{(x, y) \in X \times X \mid x \le y\}$ on a type $X$
equipped with a relation `LE`. -/
@[expose]
def preorderEntourage [LE X] : Set (X × X) :=
  {p : X × X | p.1 ≤ p.2}

variable (X) in
/-- Definitional unfolding of `preorderEntourage`. -/
lemma preorderEntourage_def [LE X] :
    preorderEntourage X = {p : X × X | p.1 ≤ p.2} := rfl

/-- A pair $p = (p_1, p_2) \in X \times X$ belongs to `preorderEntourage X` if and only if
$p_1 \le p_2$. -/
@[simp, grind =]
lemma mem_preorderEntourage [LE X] {p : X × X} :
    p ∈ preorderEntourage X ↔ p.1 ≤ p.2 := Iff.rfl

variable (X) in
/-- The preorder quasi-uniformity $\mathcal{U}_\le(X) = \{U \subseteq X \times X \mid E_\le
\subseteq U\}$ on $X$, generated as the principal filter of `preorderEntourage X`. -/
@[expose]
def preorderQuasiUniformity [LE X] : Set (Set (X × X)) :=
  {U : Set (X × X) | preorderEntourage X ⊆ U}

variable (X) in
/-- Definitional unfolding of `preorderQuasiUniformity`. -/
lemma preorderQuasiUniformity_def [LE X] :
    preorderQuasiUniformity X = {U : Set (X × X) | preorderEntourage X ⊆ U} := rfl

/-- A relation $U \subseteq X \times X$ belongs to `preorderQuasiUniformity X` if and only if it
contains `preorderEntourage X`. -/
@[simp, grind =]
lemma mem_preorderQuasiUniformity [LE X] {U : Set (X × X)} :
    U ∈ preorderQuasiUniformity X ↔ preorderEntourage X ⊆ U := Iff.rfl

variable (X) in
/-- On any preordered type $X$, the preorder entourage $E_\le$ is an entourage on $X$. -/
theorem isEntourage_preorderEntourage [Preorder X] :
    IsEntourage (preorderEntourage X) :=
  isEntourage_of_forall_refl fun _ ↦ le_rfl

variable (X) in
/-- On any preordered type $X$, the preorder entourage $E_\le$ is idempotent under relational
composition: $E_\le \circ E_\le = E_\le$. -/
@[simp, grind =]
theorem entourageComp_preorderEntourage_self [Preorder X] :
    entourageComp (preorderEntourage X) (preorderEntourage X) = preorderEntourage X := by
  ext ⟨x, z⟩
  simp only [mem_entourageComp, mem_preorderEntourage]
  exact ⟨fun ⟨y, hxy, hyz⟩ ↦ le_trans hxy hyz, fun hxz ↦ ⟨x, le_rfl, hxz⟩⟩

variable (X) in
/-- On any preordered type $X$, `preorderQuasiUniformity X` is a pre-uniformity on $X$. -/
theorem isPreUniformity_preorderQuasiUniformity [Preorder X] :
    IsPreUniformity (preorderQuasiUniformity X) :=
  isPreUniformity_iff.mpr ⟨Set.subset_univ _,
    fun _ hU ↦ (isEntourage_preorderEntourage X).mono hU,
    fun _ hU _ hV ↦ Set.subset_inter hU hV,
    fun _ hU _ hUV ↦ Set.Subset.trans hU hUV⟩

variable (X) in
/-- On any preordered type $X$, `preorderQuasiUniformity X` is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_preorderQuasiUniformity [Preorder X] :
    IsQuasiUniformity (preorderQuasiUniformity X) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_preorderQuasiUniformity X, fun U hU ↦ ?_⟩
  refine ⟨preorderEntourage X, Set.Subset.rfl, ?_⟩
  rw [entourageComp_preorderEntourage_self]
  exact mem_preorderQuasiUniformity.mp hU

/-- A map $f : X \to Y$ between preordered types is monotone if and only if it is entourage
uniformly continuous with respect to `preorderQuasiUniformity X` and
`preorderQuasiUniformity Y`. -/
theorem monotone_iff_isEntourageUniformContinuous_preorderQuasiUniformity
    [Preorder X] [Preorder Y] {f : X → Y} :
    Monotone f ↔
      IsEntourageUniformContinuous (preorderQuasiUniformity X) (preorderQuasiUniformity Y) f := by
  rw [isEntourageUniformContinuous_iff]
  constructor
  · intro hf V hV p hp
    exact (mem_preorderQuasiUniformity.mp hV)
      (mem_preorderEntourage.mpr (hf (mem_preorderEntourage.mp hp)))
  · intro hf x₁ x₂ hx
    have hmem : (x₁, x₂) ∈ entouragePreimage f (preorderEntourage Y) :=
      mem_preorderQuasiUniformity.mp
        (hf (preorderEntourage Y) (mem_preorderQuasiUniformity.mpr Set.Subset.rfl))
        (mem_preorderEntourage.mpr hx)
    exact mem_preorderEntourage.mp (mem_entouragePreimage.mp hmem)

end QuasiUniformity

end PreorderQuasiUniformity

section SpecializationAndPervin

namespace QuasiUniformity

variable {X Y : Type*}

variable (X) in
/-- The specialization entourage $E_{\mathrm{spec}}(X) = \{(x, y) \in X \times X \mid \forall O
\subseteq X,\ \text{$O$ open} \implies (x \in O \implies y \in O)\}$ on a topological space
$X$. -/
@[expose]
def specializationEntourage [TopologicalSpace X] : Set (X × X) :=
  {p : X × X | ∀ O : Set X, IsOpen O → p.1 ∈ O → p.2 ∈ O}

variable (X) in
/-- Definitional unfolding of `specializationEntourage`. -/
lemma specializationEntourage_def [TopologicalSpace X] :
    specializationEntourage X = {p : X × X | ∀ O : Set X, IsOpen O → p.1 ∈ O → p.2 ∈ O} := rfl

/-- A pair $p = (p_1, p_2) \in X \times X$ belongs to `specializationEntourage X` on a topological
space $X$ if and only if $p_1 \in O \implies p_2 \in O$ for every open set $O \subseteq X$. -/
@[grind =]
lemma mem_specializationEntourage [TopologicalSpace X] {p : X × X} :
    p ∈ specializationEntourage X ↔ ∀ O : Set X, IsOpen O → p.1 ∈ O → p.2 ∈ O := Iff.rfl

variable (X) in
/-- The specialization quasi-uniformity $\mathcal{U}_{\mathrm{spec}}(X) = \{U \subseteq X \times
X \mid E_{\mathrm{spec}}(X) \subseteq U\}$ on a topological space $X$, generated as the principal
filter of `specializationEntourage X`. -/
@[expose]
def specializationQuasiUniformity [TopologicalSpace X] : Set (Set (X × X)) :=
  {U : Set (X × X) | specializationEntourage X ⊆ U}

variable (X) in
/-- Definitional unfolding of `specializationQuasiUniformity`. -/
lemma specializationQuasiUniformity_def [TopologicalSpace X] :
    specializationQuasiUniformity X = {U : Set (X × X) | specializationEntourage X ⊆ U} := rfl

/-- A relation $U \subseteq X \times X$ belongs to `specializationQuasiUniformity X` if and only if
it contains `specializationEntourage X`. -/
@[simp, grind =]
lemma mem_specializationQuasiUniformity [TopologicalSpace X] {U : Set (X × X)} :
    U ∈ specializationQuasiUniformity X ↔ specializationEntourage X ⊆ U := Iff.rfl

/-- The Pervin subbasic entourage $S_O = (O \times O) \cup ((X \setminus O) \times X)$
associated to a subset $O \subseteq X$. -/
@[expose]
def pervinSubbasicEntourage (O : Set X) : Set (X × X) :=
  (O ×ˢ O) ∪ (Oᶜ ×ˢ Set.univ)

/-- Definitional unfolding of `pervinSubbasicEntourage`. -/
lemma pervinSubbasicEntourage_def (O : Set X) :
    pervinSubbasicEntourage O = (O ×ˢ O) ∪ (Oᶜ ×ˢ Set.univ) := rfl

/-- A pair $p = (p_1, p_2) \in X \times X$ belongs to `pervinSubbasicEntourage O` if and only if
$p_1 \in O \implies p_2 \in O$. -/
@[simp, grind =]
lemma mem_pervinSubbasicEntourage {O : Set X} {p : X × X} :
    p ∈ pervinSubbasicEntourage O ↔ (p.1 ∈ O → p.2 ∈ O) := by
  rcases p with ⟨x, y⟩
  simp only [pervinSubbasicEntourage, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
    Set.mem_univ, and_true]
  by_cases hx : x ∈ O <;> simp [hx]

/-- The Pervin basic entourage $B_F = \bigcap_{O \in F} S_O$ associated to a finite family $F$ of
subsets of $X$. -/
@[expose]
def pervinBasicEntourage (F : Finset (Set X)) : Set (X × X) :=
  ⋂ O ∈ F, pervinSubbasicEntourage O

/-- Definitional unfolding of `pervinBasicEntourage`. -/
lemma pervinBasicEntourage_def (F : Finset (Set X)) :
    pervinBasicEntourage F = ⋂ O ∈ F, pervinSubbasicEntourage O := rfl

/-- A pair $p = (p_1, p_2) \in X \times X$ belongs to `pervinBasicEntourage F` if and only if
$p_1 \in O \implies p_2 \in O$ for every $O \in F$. -/
@[grind =]
lemma mem_pervinBasicEntourage {F : Finset (Set X)} {p : X × X} :
    p ∈ pervinBasicEntourage F ↔ ∀ O ∈ F, p.1 ∈ O → p.2 ∈ O := by
  simp [pervinBasicEntourage]

variable (X) in
/-- The Pervin quasi-uniformity $\mathcal{U}_{\mathrm{Pervin}}(X)$ on a topological space $X$,
consisting of all relations $U \subseteq X \times X$ containing `pervinBasicEntourage F` for some
finite family $F$ of open subsets of $X$. -/
@[expose]
def pervinQuasiUniformity [TopologicalSpace X] : Set (Set (X × X)) :=
  {U : Set (X × X) | ∃ F : Finset (Set X), (∀ O ∈ F, IsOpen O) ∧ pervinBasicEntourage F ⊆ U}

variable (X) in
/-- Definitional unfolding of `pervinQuasiUniformity`. -/
lemma pervinQuasiUniformity_def [TopologicalSpace X] :
    pervinQuasiUniformity X =
      {U : Set (X × X) | ∃ F : Finset (Set X), (∀ O ∈ F, IsOpen O) ∧ pervinBasicEntourage F ⊆ U} :=
  rfl

/-- A relation $U \subseteq X \times X$ belongs to `pervinQuasiUniformity X` if and only if it
contains `pervinBasicEntourage F` for some finite family $F$ of open subsets of $X$. -/
@[grind =]
lemma mem_pervinQuasiUniformity [TopologicalSpace X] {U : Set (X × X)} :
    U ∈ pervinQuasiUniformity X ↔
      ∃ F : Finset (Set X), (∀ O ∈ F, IsOpen O) ∧ pervinBasicEntourage F ⊆ U := Iff.rfl

/-- On a topological space $X$, a pair $(x, y) \in X \times X$ belongs to
`specializationEntourage X` if and only if $y$ specializes to $x$ (`Specializes y x`). -/
theorem mem_specializationEntourage_iff_specializes [TopologicalSpace X] {x y : X} :
    (x, y) ∈ specializationEntourage X ↔ Specializes y x :=
  specializes_iff_forall_open.symm

/-- On a topological space $X$, a pair $p = (p_1, p_2) \in X \times X$ belongs to
`specializationEntourage X` if and only if $p_1 \in \overline{\{p_2\}}$. -/
theorem mem_specializationEntourage_iff_mem_closure_singleton [TopologicalSpace X] {p : X × X} :
    p ∈ specializationEntourage X ↔ p.1 ∈ closure ({p.2} : Set X) := by
  rw [mem_specializationEntourage, mem_closure_iff]
  constructor
  · intro h O hO hxO
    exact ⟨p.2, h O hO hxO, Set.mem_singleton p.2⟩
  · intro h O hO hxO
    rcases h O hO hxO with ⟨z, hzO, hz⟩
    rw [Set.mem_singleton_iff.mp hz] at hzO
    exact hzO

variable (X) in
/-- On any topological space $X$, `specializationEntourage X` coincides with `preorderEntourage X`
for `specializationPreorder X`. -/
theorem specializationEntourage_eq_preorderEntourage [TopologicalSpace X] :
    specializationEntourage X = @preorderEntourage X (specializationPreorder X).toLE := by
  let : Preorder X := specializationPreorder X
  ext ⟨x, y⟩
  rw [mem_specializationEntourage_iff_specializes, mem_preorderEntourage]
  rfl

variable (X) in
/-- On any topological space $X$, `specializationQuasiUniformity X` coincides with
`preorderQuasiUniformity X` for `specializationPreorder X`. -/
theorem specializationQuasiUniformity_eq_preorderQuasiUniformity [TopologicalSpace X] :
    specializationQuasiUniformity X =
      @preorderQuasiUniformity X (specializationPreorder X).toLE := by
  let : Preorder X := specializationPreorder X
  ext U
  rw [mem_specializationQuasiUniformity, mem_preorderQuasiUniformity,
    specializationEntourage_eq_preorderEntourage]

variable (X) in
/-- On any topological space $X$, `specializationEntourage X` equals the intersection of
`pervinSubbasicEntourage O` over all open subsets $O \subseteq X$. -/
theorem specializationEntourage_eq_iInter_pervinSubbasicEntourage [TopologicalSpace X] :
    specializationEntourage X = ⋂ (O : Set X) (_ : IsOpen O), pervinSubbasicEntourage O := by
  ext p
  simp [specializationEntourage]

variable (X) in
/-- On any topological space $X$, `specializationEntourage X` is an entourage on $X$. -/
theorem isEntourage_specializationEntourage [TopologicalSpace X] :
    IsEntourage (specializationEntourage X) :=
  isEntourage_of_forall_refl fun _ _ _ hx ↦ hx

variable (X) in
/-- On any topological space $X$, `specializationEntourage X` is idempotent under relational
composition: $E_{\mathrm{spec}}(X) \circ E_{\mathrm{spec}}(X) = E_{\mathrm{spec}}(X)$. -/
@[simp, grind =]
theorem entourageComp_specializationEntourage_self [TopologicalSpace X] :
    entourageComp (specializationEntourage X) (specializationEntourage X) =
      specializationEntourage X := by
  ext ⟨x, z⟩
  simp only [mem_entourageComp, mem_specializationEntourage]
  exact ⟨fun ⟨y, hxy, hyz⟩ O hO hxO ↦ hyz O hO (hxy O hO hxO),
    fun hxz ↦ ⟨x, fun _ _ hx ↦ hx, hxz⟩⟩

variable (X) in
/-- On any topological space $X$, `specializationQuasiUniformity X` is a pre-uniformity on $X$. -/
theorem isPreUniformity_specializationQuasiUniformity [TopologicalSpace X] :
    IsPreUniformity (specializationQuasiUniformity X) :=
  isPreUniformity_iff.mpr ⟨Set.subset_univ _,
    fun _ hU ↦ (isEntourage_specializationEntourage X).mono hU,
    fun _ hU _ hV ↦ Set.subset_inter hU hV,
    fun _ hU _ hUV ↦ Set.Subset.trans hU hUV⟩

variable (X) in
/-- On any topological space $X$, `specializationQuasiUniformity X` is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_specializationQuasiUniformity [TopologicalSpace X] :
    IsQuasiUniformity (specializationQuasiUniformity X) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_specializationQuasiUniformity X, fun U hU ↦ ?_⟩
  refine ⟨specializationEntourage X, Set.Subset.rfl, ?_⟩
  rw [entourageComp_specializationEntourage_self]
  exact mem_specializationQuasiUniformity.mp hU

variable (X) in
/-- On any topological space $X$, the Pervin quasi-uniformity is contained in the specialization
quasi-uniformity: $\mathcal{U}_{\mathrm{Pervin}}(X) \subseteq \mathcal{U}_{\mathrm{spec}}(X)$. -/
theorem pervinQuasiUniformity_subset_specializationQuasiUniformity [TopologicalSpace X] :
    pervinQuasiUniformity X ⊆ specializationQuasiUniformity X := by
  rintro U ⟨F, hF, hFU⟩ p hp
  apply hFU
  rw [mem_pervinBasicEntourage]
  intro O hOF hxO
  exact (mem_specializationEntourage.mp hp) O (hF O hOF) hxO

/-- Every continuous map $f : X \to Y$ between topological spaces is entourage uniformly continuous
with respect to `specializationQuasiUniformity X` and `specializationQuasiUniformity Y`. -/
theorem _root_.Continuous.isEntourageUniformContinuous_specializationQuasiUniformity
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    IsEntourageUniformContinuous (specializationQuasiUniformity X)
      (specializationQuasiUniformity Y) f := by
  refine isEntourageUniformContinuous_iff.mpr fun V hV ↦
    mem_specializationQuasiUniformity.mpr fun p hp ↦ ?_
  refine mem_entouragePreimage.mpr ((mem_specializationQuasiUniformity.mp hV) ?_)
  exact mem_specializationEntourage.mpr fun O hO hfxO ↦
    (mem_specializationEntourage.mp hp) (f ⁻¹' O) (hO.preimage hf) hfxO

/-- For every subset $O \subseteq X$, `pervinSubbasicEntourage O` is an entourage on $X$. -/
theorem isEntourage_pervinSubbasicEntourage (O : Set X) :
    IsEntourage (pervinSubbasicEntourage O) :=
  isEntourage_of_forall_refl fun _ ↦ mem_pervinSubbasicEntourage.mpr id

/-- For every subset $O \subseteq X$, `pervinSubbasicEntourage O` is idempotent under relational
composition: $S_O \circ S_O = S_O$. -/
@[simp, grind =]
theorem entourageComp_pervinSubbasicEntourage_self (O : Set X) :
    entourageComp (pervinSubbasicEntourage O) (pervinSubbasicEntourage O) =
      pervinSubbasicEntourage O := by
  ext ⟨x, z⟩
  simp only [mem_entourageComp, mem_pervinSubbasicEntourage]
  exact ⟨fun ⟨y, hxy, hyz⟩ hx ↦ hyz (hxy hx), fun hxz ↦ ⟨x, id, hxz⟩⟩

/-- For every finite family $F$ of subsets of $X$, `pervinBasicEntourage F` is an entourage on
$X$. -/
theorem isEntourage_pervinBasicEntourage (F : Finset (Set X)) :
    IsEntourage (pervinBasicEntourage F) :=
  isEntourage_of_forall_refl fun _ ↦ mem_pervinBasicEntourage.mpr fun _ _ hx ↦ hx

/-- For every finite family $F$ of subsets of $X$, `pervinBasicEntourage F` is idempotent under
relational composition: $B_F \circ B_F = B_F$. -/
@[simp, grind =]
theorem entourageComp_pervinBasicEntourage_self (F : Finset (Set X)) :
    entourageComp (pervinBasicEntourage F) (pervinBasicEntourage F) =
      pervinBasicEntourage F := by
  ext ⟨x, z⟩
  simp only [mem_entourageComp, mem_pervinBasicEntourage]
  exact ⟨fun ⟨y, hxy, hyz⟩ O hO hx ↦ hyz O hO (hxy O hO hx),
    fun hxz ↦ ⟨x, fun _ _ hx ↦ hx, hxz⟩⟩

/-- For any two finite families $F_1, F_2$ of subsets of $X$, the Pervin basic entourage of their
union equals the intersection of their Pervin basic entourages:
$B_{F_1 \cup F_2} = B_{F_1} \cap B_{F_2}$. -/
theorem pervinBasicEntourage_union [DecidableEq (Set X)] (F₁ F₂ : Finset (Set X)) :
    pervinBasicEntourage (F₁ ∪ F₂) = pervinBasicEntourage F₁ ∩ pervinBasicEntourage F₂ := by
  ext p
  simp only [mem_pervinBasicEntourage, Finset.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun O hO ↦ h O (Or.inl hO), fun O hO ↦ h O (Or.inr hO)⟩,
    fun ⟨h₁, h₂⟩ O hO ↦ hO.elim (h₁ O) (h₂ O)⟩

private lemma open_inter_subset_of_pervinBasicEntourage [TopologicalSpace X]
    {F : Finset (Set X)} (hFopen : ∀ O ∈ F, IsOpen O) (x : X) :
    ∃ G : Set X, IsOpen G ∧ x ∈ G ∧
      G ⊆ entouragePointBall (pervinBasicEntourage F) x := by
  classical
  refine ⟨⋂ O ∈ F.filter (x ∈ ·), O,
    isOpen_biInter_finset fun O hO ↦ hFopen O (Finset.mem_filter.mp hO).1,
    Set.mem_iInter₂.mpr fun O hO ↦ (Finset.mem_filter.mp hO).2, ?_⟩
  intro y hy
  exact mem_entouragePointBall.mpr (mem_pervinBasicEntourage.mpr fun O hOF hxO ↦
    Set.mem_iInter₂.mp hy O (Finset.mem_filter.mpr ⟨hOF, hxO⟩))

variable (X) in
/-- On any topological space $X$, `pervinQuasiUniformity X` is a pre-uniformity on $X$. -/
theorem isPreUniformity_pervinQuasiUniformity [TopologicalSpace X] :
    IsPreUniformity (pervinQuasiUniformity X) := by
  classical
  refine isPreUniformity_iff.mpr ⟨⟨∅, by simp, Set.subset_univ _⟩, ?_, ?_, ?_⟩
  · rintro U ⟨F, _, hFU⟩
    exact (isEntourage_pervinBasicEntourage F).mono hFU
  · rintro U₁ ⟨F₁, hF₁, hF₁U₁⟩ U₂ ⟨F₂, hF₂, hF₂U₂⟩
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro O hO
      rcases Finset.mem_union.mp hO with h₁ | h₂
      · exact hF₁ O h₁
      · exact hF₂ O h₂
    · rw [pervinBasicEntourage_union]
      exact Set.inter_subset_inter hF₁U₁ hF₂U₂
  · rintro U ⟨F, hF, hFU⟩ V hUV
    exact ⟨F, hF, Set.Subset.trans hFU hUV⟩

variable (X) in
/-- On any topological space $X$, `pervinQuasiUniformity X` is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_pervinQuasiUniformity [TopologicalSpace X] :
    IsQuasiUniformity (pervinQuasiUniformity X) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_pervinQuasiUniformity X, ?_⟩
  rintro U ⟨F, hF, hFU⟩
  refine ⟨pervinBasicEntourage F, ⟨F, hF, Set.Subset.rfl⟩, ?_⟩
  rw [entourageComp_pervinBasicEntourage_self]
  exact hFU

/-- A map $f : X \to Y$ between topological spaces is continuous if and only if it is entourage
uniformly continuous with respect to `pervinQuasiUniformity X` and `pervinQuasiUniformity Y`. -/
theorem continuous_iff_isEntourageUniformContinuous_pervinQuasiUniformity
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    Continuous f ↔
      IsEntourageUniformContinuous (pervinQuasiUniformity X) (pervinQuasiUniformity Y) f := by
  classical
  rw [isEntourageUniformContinuous_iff]
  constructor
  · rintro hf U ⟨F, hF, hFU⟩
    refine ⟨F.image (fun V : Set Y ↦ f ⁻¹' V), ?_, ?_⟩
    · intro O hO
      rcases Finset.mem_image.mp hO with ⟨V, hVF, rfl⟩
      exact (hF V hVF).preimage hf
    · intro p hp
      refine mem_entouragePreimage.mpr (hFU ?_)
      rw [mem_pervinBasicEntourage] at hp ⊢
      intro V hVF hfxV
      exact hp (f ⁻¹' V) (Finset.mem_image_of_mem _ hVF) hfxV
  · intro hf
    rw [continuous_def]
    intro V hV
    have hmem : pervinBasicEntourage ({V} : Finset (Set Y)) ∈ pervinQuasiUniformity Y :=
      ⟨{V}, by simp [hV], Set.Subset.rfl⟩
    rcases hf _ hmem with ⟨F, hFopen, hFV⟩
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases open_inter_subset_of_pervinBasicEntourage hFopen x with ⟨G, hGopen, hxG, hGsub⟩
    refine ⟨G, ?_, hGopen, hxG⟩
    intro y hy
    have hxyV := mem_entouragePreimage.mp (hFV (mem_entouragePointBall.mp (hGsub hy)))
    exact (mem_pervinBasicEntourage.mp hxyV) V (Finset.mem_singleton_self V) hx

/-- For every topological space $(X, \tau)$, the topology `inducedTopology` induced by
`pervinQuasiUniformity X` equals $\tau$. -/
@[simp, grind =]
theorem inducedTopology_pervinQuasiUniformity (X : Type*) [TopologicalSpace X] :
    inducedTopology (isPreUniformity_pervinQuasiUniformity X) = ‹TopologicalSpace X› := by
  ext W
  rw [isOpen_inducedTopology_iff]
  constructor
  · intro hW
    rw [isOpen_iff_forall_mem_open]
    intro x hxW
    rcases hW x hxW with ⟨U, ⟨F, hFopen, hFU⟩, hUW⟩
    rcases open_inter_subset_of_pervinBasicEntourage hFopen x with ⟨G, hGopen, hxG, hGsub⟩
    refine ⟨G, ?_, hGopen, hxG⟩
    intro y hy
    exact hUW (mem_entouragePointBall.mpr (hFU (mem_entouragePointBall.mp (hGsub hy))))
  · intro hW x hx
    refine ⟨pervinBasicEntourage {W}, ⟨{W}, by simp [hW], Set.Subset.rfl⟩, ?_⟩
    intro y hy
    exact (mem_pervinBasicEntourage.mp (mem_entouragePointBall.mp hy)) W
      (Finset.mem_singleton_self W) hx

end QuasiUniformity

end SpecializationAndPervin

section NonVacuityAndSeparation

namespace QuasiUniformity

/-- The Pervin quasi-uniformity on $\mathbb{R}$ is a quasi-uniformity. -/
theorem isQuasiUniformity_pervinQuasiUniformity_real :
    IsQuasiUniformity (pervinQuasiUniformity ℝ) :=
  isQuasiUniformity_pervinQuasiUniformity ℝ

/-- The Pervin quasi-uniformity on $\mathbb{R}$ is not a symmetric uniformity. -/
theorem not_isSymmetricUniformity_pervinQuasiUniformity_real :
    ¬ IsSymmetricUniformity (pervinQuasiUniformity ℝ) := by
  intro hsymm
  have hmem : pervinSubbasicEntourage (Set.Ioi (0 : ℝ)) ∈ pervinQuasiUniformity ℝ :=
    ⟨{Set.Ioi (0 : ℝ)}, fun O hO ↦ Finset.mem_singleton.mp hO ▸ isOpen_Ioi,
      by simp [pervinBasicEntourage]⟩
  rcases hsymm.exists_symm_subset hmem with ⟨V, ⟨F, hFopen, hFV⟩, hVS⟩
  rcases open_inter_subset_of_pervinBasicEntourage hFopen (0 : ℝ) with ⟨G, hGopen, h0G, hGsub⟩
  rcases Metric.isOpen_iff.mp hGopen 0 h0G with ⟨ε, hε, hball⟩
  have hpos : ε / 2 ∈ G := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h0_eps : ((0 : ℝ), ε / 2) ∈ V := hFV (mem_entouragePointBall.mp (hGsub hpos))
  have heps_0 : (ε / 2, (0 : ℝ)) ∈ pervinSubbasicEntourage (Set.Ioi (0 : ℝ)) :=
    hVS (mem_entourageSymm.mpr h0_eps)
  have h0_gt : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    mem_pervinSubbasicEntourage.mp heps_0 (half_pos hε)
  exact lt_irrefl (0 : ℝ) h0_gt

/-- On $\mathbb{R}$ with its standard Euclidean topology, the specialization entourage is the
diagonal $\Delta_{\mathbb{R}}$, so `specializationQuasiUniformity ℝ` is strictly finer than
`pervinQuasiUniformity ℝ`. -/
theorem pervinQuasiUniformity_ne_specializationQuasiUniformity_real :
    pervinQuasiUniformity ℝ ≠ specializationQuasiUniformity ℝ := by
  intro hEq
  have hdiag_spec : Set.diagonal ℝ ∈ specializationQuasiUniformity ℝ := by
    rw [mem_specializationQuasiUniformity]
    rintro ⟨x, y⟩ hxy
    rw [mem_specializationEntourage_iff_specializes] at hxy
    exact Set.mem_diagonal_iff.mpr hxy.eq.symm
  have hdiag_pervin : Set.diagonal ℝ ∈ pervinQuasiUniformity ℝ := hEq ▸ hdiag_spec
  rcases mem_pervinQuasiUniformity.mp hdiag_pervin with ⟨F, hFopen, hFdiag⟩
  rcases open_inter_subset_of_pervinBasicEntourage hFopen (0 : ℝ) with ⟨G, hGopen, h0G, hGsub⟩
  rcases Metric.isOpen_iff.mp hGopen 0 h0G with ⟨ε, hε, hball⟩
  have hpos : ε / 2 ∈ G := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h0_eps : ((0 : ℝ), ε / 2) ∈ Set.diagonal ℝ :=
    hFdiag (mem_entouragePointBall.mp (hGsub hpos))
  have heq : (0 : ℝ) = ε / 2 := Set.mem_diagonal_iff.mp h0_eps
  linarith [half_pos hε]

/-- On $\mathbb{R}$ equipped with the topology induced by `preorderQuasiUniformity ℝ` for the
standard order, the specialization quasi-uniformity is not a symmetric uniformity. -/
theorem not_isSymmetricUniformity_specializationQuasiUniformity_preorder_real :
    ¬ IsSymmetricUniformity
      (@specializationQuasiUniformity ℝ
        (inducedTopology (isPreUniformity_preorderQuasiUniformity ℝ))) := by
  let : TopologicalSpace ℝ := inducedTopology (isPreUniformity_preorderQuasiUniformity ℝ)
  intro hsymm
  rcases hsymm.exists_symm_subset (mem_specializationQuasiUniformity.mpr Set.Subset.rfl) with
    ⟨V, hV, hVU⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ specializationEntourage ℝ := by
    rw [mem_specializationEntourage]
    intro O hO h0O
    rw [isOpen_inducedTopology_iff] at hO
    rcases hO 0 h0O with ⟨U, hU, hUO⟩
    exact hUO (mem_entouragePointBall.mpr
      (mem_preorderQuasiUniformity.mp hU (mem_preorderEntourage.mpr zero_le_one)))
  have h01V : ((0 : ℝ), (1 : ℝ)) ∈ V := mem_specializationQuasiUniformity.mp hV h01
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ specializationEntourage ℝ := hVU (mem_entourageSymm.mpr h01V)
  have hopen_Ici : IsOpen (Set.Ici (1 : ℝ)) := by
    rw [isOpen_inducedTopology_iff]
    intro x hx
    refine ⟨preorderEntourage ℝ, mem_preorderQuasiUniformity.mpr Set.Subset.rfl, ?_⟩
    intro y hy
    exact le_trans hx (mem_preorderEntourage.mp (mem_entouragePointBall.mp hy))
  have h0_mem : (0 : ℝ) ∈ Set.Ici (1 : ℝ) :=
    (mem_specializationEntourage.mp h10) (Set.Ici (1 : ℝ)) hopen_Ici le_rfl
  have h1_le_0 : (1 : ℝ) ≤ 0 := h0_mem
  linarith

/-- On $\mathbb{R}$ with its standard order, `preorderQuasiUniformity ℝ` is not a symmetric
uniformity. -/
theorem not_isSymmetricUniformity_preorderQuasiUniformity_real :
    ¬ IsSymmetricUniformity (preorderQuasiUniformity ℝ) := by
  intro hsymm
  rcases hsymm.exists_symm_subset (mem_preorderQuasiUniformity.mpr Set.Subset.rfl) with
    ⟨V, hV, hVU⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ V :=
    mem_preorderQuasiUniformity.mp hV (mem_preorderEntourage.mpr zero_le_one)
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ preorderEntourage ℝ :=
    hVU (mem_entourageSymm.mpr h01)
  have h10' : (1 : ℝ) ≤ 0 := mem_preorderEntourage.mp h10
  linarith

end QuasiUniformity

end NonVacuityAndSeparation
