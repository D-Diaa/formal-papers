module

public import PaperLib.SetTheory.InnerModel.PermAction
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Fraenkel–Mostowski Permutation Models of Set Theory with Atoms

General theory of Fraenkel–Mostowski permutation models $\mathcal{V}(\mathcal{G}, I)$ over a ZFA
universe `PaperLib.SetTheory.ZFASet.{u} U` associated to a subgroup `G : Subgroup (Equiv.Perm U)`
of atom permutations and a `G`-normal ideal `I : Set (Set U)` of supports (under standard Lean
axioms):

1. **Normal ideals, stabilizers, supports, slices, and $\mathcal{V}(\mathcal{G}, I)$**:
   `PaperLib.SetTheory.ZFASet.IsNormalIdeal`, `PaperLib.SetTheory.ZFASet.IsProperNormalIdeal`,
   finite union closure, `PaperLib.SetTheory.ZFASet.atomsSubset`, pointwise stabilizers
   `PaperLib.SetTheory.ZFASet.fixSubgroup`, symmetry subgroups
   `PaperLib.SetTheory.ZFASet.symSubgroup`, `PaperLib.SetTheory.ZFASet.IsSupportedBy`,
   `PaperLib.SetTheory.ZFASet.IsSymmetric`, `E`-supported slices
   `PaperLib.SetTheory.ZFASet.supportedSlice`, and the hereditarily symmetric class
   `PaperLib.SetTheory.ZFASet.permModel`.
2. **Stabilizer conjugation and slice preservation**: intersection and conjugation laws for
   `fixSubgroup` and `symSubgroup`, support transport along `G`, and preservation of
   `supportedSlice` under `E`-supported ZFA functions and injections.
3. **Fraenkel–Mostowski ZFA Model Theorem**: transitivity, `G`-invariance, containment of pure sets
   and atoms, set extensionality, Foundation, closure under ZFA set and function constructors,
   relativized power sets `PaperLib.SetTheory.ZFASet.powersetIn`, Infinity, the first-order
   language `PaperLib.SetTheory.ZFASet.zfaLang`, equivariance of truth
   `PaperLib.SetTheory.ZFASet.realize_smul_iff`, and supported/first-order Separation and
   Replacement.
4. **Absoluteness of finite ZFA sets and sequences**: `PaperLib.SetTheory.ZFASet.IsZFAFinite`,
   `PaperLib.SetTheory.ZFASet.IsZFAFiniteIn`, Boolean/subset/image closure, non-finiteness of
   `ZFSet.omega`, finite subset inclusion in `permModel G I`, finite sequence inclusion
   `PaperLib.SetTheory.ZFASet.IsZFAFunc.mem_permModel_of_nat`, and finiteness absoluteness
   `PaperLib.SetTheory.ZFASet.isZFAFiniteIn_permModel_iff`.

## Main definitions

* `PaperLib.SetTheory.ZFASet.IsNormalIdeal`, `PaperLib.SetTheory.ZFASet.IsProperNormalIdeal`,
  `PaperLib.SetTheory.ZFASet.atomsSubset`, `PaperLib.SetTheory.ZFASet.fixSubgroup`,
  `PaperLib.SetTheory.ZFASet.symSubgroup`, `PaperLib.SetTheory.ZFASet.IsSupportedBy`,
  `PaperLib.SetTheory.ZFASet.IsSymmetric`, `PaperLib.SetTheory.ZFASet.supportedSlice`,
  `PaperLib.SetTheory.ZFASet.permModel`.
* `PaperLib.SetTheory.ZFASet.powersetIn`, `PaperLib.SetTheory.ZFASet.ZFARel`,
  `PaperLib.SetTheory.ZFASet.zfaLang`, `PaperLib.SetTheory.ZFASet.permModelLangEquiv`.
* `PaperLib.SetTheory.ZFASet.ofNat`, `PaperLib.SetTheory.ZFASet.IsZFAFinite`,
  `PaperLib.SetTheory.ZFASet.IsZFAFiniteIn`.

## Main results

* `PaperLib.SetTheory.ZFASet.fixSubgroup_union`,
  `PaperLib.SetTheory.ZFASet.mem_fixSubgroup_image_iff`,
  `PaperLib.SetTheory.ZFASet.mem_symSubgroup_smul_iff`,
  `PaperLib.SetTheory.ZFASet.IsSupportedBy.smul`,
  `PaperLib.SetTheory.ZFASet.IsSupportedBy.dom_of_isZFAFunc`,
  `PaperLib.SetTheory.ZFASet.IsSupportedBy.zfaApp_mem_supportedSlice`,
  `PaperLib.SetTheory.ZFASet.mem_supportedSlice_iff_zfaApp_mem_supportedSlice`,
  `PaperLib.SetTheory.ZFASet.restrict_supportedSlice_isZFAInjection`.
* `PaperLib.SetTheory.ZFASet.mem_permModel_of_mem`,
  `PaperLib.SetTheory.ZFASet.smul_mem_permModel`,
  `PaperLib.SetTheory.ZFASet.IsPure.mem_permModel`,
  `PaperLib.SetTheory.ZFASet.atomsSet_mem_permModel`,
  `PaperLib.SetTheory.ZFASet.powersetIn_mem_permModel`,
  `PaperLib.SetTheory.ZFASet.realize_smul_iff`,
  `PaperLib.SetTheory.ZFASet.sep_mem_permModel_of_supported`,
  `PaperLib.SetTheory.ZFASet.sep_mem_permModel_of_formula`,
  `PaperLib.SetTheory.ZFASet.replacement_mem_permModel_of_supported`,
  `PaperLib.SetTheory.ZFASet.replacement_mem_permModel_of_formula`.
* `PaperLib.SetTheory.ZFASet.IsZFAFinite.subset`,
  `PaperLib.SetTheory.ZFASet.not_isZFAFinite_omega`,
  `PaperLib.SetTheory.ZFASet.IsZFAFinite.mem_permModel`,
  `PaperLib.SetTheory.ZFASet.IsZFAFunc.mem_permModel_of_nat`,
  `PaperLib.SetTheory.ZFASet.isZFAFiniteIn_permModel_iff`.

## References

* A. Mostowski, *Über die Unabhängigkeit des Wohlordnungssatzes vom Ordnungsprinzip*,
  Fund. Math. 32 (1939), 201–252, doi:10.4064/fm-32-1-201-252.
* T. J. Jech, *The Axiom of Choice*, Chapter 4, North-Holland, Amsterdam (1973),
  doi:10.1016/s0049-237x(08)x7090-9.
* P. Howard and J. E. Rubin, *Consequences of the Axiom of Choice*, American Mathematical Society,
  Providence, RI (1998), doi:10.1090/surv/059.
* L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*,
  Springer, London (2011), doi:10.1007/978-1-4471-2173-2.
-/

public section

universe u

namespace PaperLib.SetTheory

namespace ZFASet

/-! ### 1. Normal ideals, stabilizers, supports, slices, and `permModel` -/

section NormalIdealsAndSupports

variable {U : Type u}

/-- A normal ideal `I ⊆ 𝒫(U)` of supports for `G : Subgroup (Equiv.Perm U)`: contains `∅` and all
singletons `{u}`, and is closed under subsets, binary unions, and images under `π ∈ G`. -/
structure IsNormalIdeal (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) : Prop where
  /-- The empty support belongs to `I`. -/
  empty_mem : ∅ ∈ I
  /-- `I` is downward closed under set inclusion. -/
  subset_mem {E F : Set U} : E ∈ I → F ⊆ E → F ∈ I
  /-- `I` is closed under binary unions. -/
  union_mem {E F : Set U} : E ∈ I → F ∈ I → E ∪ F ∈ I
  /-- Every singleton `{u}` belongs to `I`. -/
  singleton_mem (u : U) : {u} ∈ I
  /-- `I` is closed under images by permutations in `G`. -/
  image_mem {π : Equiv.Perm U} {E : Set U} : π ∈ G → E ∈ I → (π '' E) ∈ I

@[grind =] theorem isNormalIdeal_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)} :
    IsNormalIdeal G I ↔
      ∅ ∈ I ∧ (∀ {E F}, E ∈ I → F ⊆ E → F ∈ I) ∧ (∀ {E F}, E ∈ I → F ∈ I → E ∪ F ∈ I) ∧
        (∀ u : U, {u} ∈ I) ∧ ∀ {π : Equiv.Perm U} {E : Set U}, π ∈ G → E ∈ I → (π '' E) ∈ I :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- A proper normal ideal `I` for `G`: a normal ideal with `Set.univ ∉ I`. -/
def IsProperNormalIdeal (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) : Prop :=
  IsNormalIdeal G I ∧ Set.univ ∉ I

theorem isProperNormalIdeal_def (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) :
    IsProperNormalIdeal G I = (IsNormalIdeal G I ∧ Set.univ ∉ I) := by rfl

@[grind =] theorem isProperNormalIdeal_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)} :
    IsProperNormalIdeal G I ↔ IsNormalIdeal G I ∧ Set.univ ∉ I := Iff.rfl

/-- Every proper normal ideal is a normal ideal. -/
theorem IsProperNormalIdeal.isNormalIdeal {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsProperNormalIdeal G I) : IsNormalIdeal G I := hI.1

/-- A normal ideal is closed under finite indexed unions. -/
theorem IsNormalIdeal.iUnion_mem {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {ι : Sort*} [Finite ι] {E : ι → Set U}
    (hE : ∀ i, E i ∈ I) : (⋃ i, E i) ∈ I := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hEq : (⋃ i, E i) = ⋃ k : Fin n, E (e.symm k) := by
    ext u; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩⟩
  rw [hEq]
  suffices ∀ (m : ℕ) (F : Fin m → Set U), (∀ k, F k ∈ I) → (⋃ k, F k) ∈ I from
    this n _ fun k ↦ hE (e.symm k)
  intro m
  induction m with
  | zero => intro _ _; simpa using hI.empty_mem
  | succ m ih =>
    intro F hF
    have hSplit : (⋃ k : Fin (m + 1), F k) = F 0 ∪ ⋃ k : Fin m, F k.succ := by
      ext u; simp [Fin.exists_fin_succ]
    rw [hSplit]
    exact hI.union_mem (hF 0) (ih (fun k ↦ F k.succ) (fun k ↦ hF k.succ))

/-- Every finite subset of `U` belongs to any normal ideal `I`. -/
theorem IsNormalIdeal.mem_of_finite {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {E : Set U} (hE : E.Finite) : E ∈ I := by
  have := hE.to_subtype
  have hEq : E = ⋃ x : E, ({(x : U)} : Set U) := by ext; simp
  exact hEq ▸ hI.iUnion_mem fun x ↦ hI.singleton_mem x.1

/-- The full collection `Set.univ : Set (Set U)` is a normal ideal for any `G`. -/
theorem isNormalIdeal_univ (G : Subgroup (Equiv.Perm U)) :
    IsNormalIdeal G (Set.univ : Set (Set U)) :=
  ⟨trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The ZFA subset `{atom u | u ∈ E} ⊆ atomsSet U` of atoms indexed by `E : Set U`. -/
def atomsSubset (E : Set U) : ZFASet.{u} U :=
  sep (atomsSet U) fun a ↦ ∃ u ∈ E, a = atom u

theorem atomsSubset_def (E : Set U) :
    atomsSubset E = sep (atomsSet U) fun a ↦ ∃ u ∈ E, a = atom u := by rfl

@[simp] theorem isSet_atomsSubset (E : Set U) : (atomsSubset E).IsSet := isSet_sep _ _

@[grind =] theorem mem_atomsSubset_iff {E : Set U} {a : ZFASet.{u} U} :
    a ∈ atomsSubset E ↔ ∃ u ∈ E, a = atom u := by
  rw [atomsSubset_def, mem_sep_iff]
  refine ⟨And.right, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact ⟨atom_mem_atomsSet u, u, hu, rfl⟩

@[grind =] theorem atom_mem_atomsSubset_iff {E : Set U} {u : U} :
    atom u ∈ atomsSubset E ↔ u ∈ E := by
  simp [mem_atomsSubset_iff]

@[simp, grind =] theorem atomsSubset_univ : atomsSubset (Set.univ : Set U) = atomsSet U :=
  ext_of_isSet (isSet_atomsSubset _) isSet_atomsSet fun a ↦ by
    simp [mem_atomsSubset_iff, mem_atomsSet_iff]

@[simp, grind =] theorem atomsSubset_empty : atomsSubset (∅ : Set U) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_atomsSubset _) fun a ↦ by
    simp [mem_atomsSubset_iff]

@[simp, grind =] theorem smul_atomsSubset (π : Equiv.Perm U) (E : Set U) :
    π • atomsSubset E = atomsSubset (π '' E) :=
  ext_of_isSet ((isSet_atomsSubset E).smul π) (isSet_atomsSubset _) fun a ↦ by
    rw [mem_smul_iff, mem_atomsSubset_iff, mem_atomsSubset_iff]
    refine ⟨fun ⟨u, hu, hEq⟩ ↦ ⟨π u, ⟨u, hu, rfl⟩, by rw [← smul_atom, ← hEq, smul_inv_smul]⟩, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, by simp⟩

/-- Pointwise stabilizer subgroup `{π ∈ G | ∀ u ∈ E, π u = u}` of `E : Set U` inside `G`. -/
def fixSubgroup (G : Subgroup (Equiv.Perm U)) (E : Set U) : Subgroup (Equiv.Perm U) where
  carrier := {π | π ∈ G ∧ ∀ u ∈ E, π u = u}
  one_mem' := ⟨G.one_mem, fun _ _ ↦ rfl⟩
  mul_mem' := fun ⟨hπG, hπ⟩ ⟨hσG, hσ⟩ ↦
    ⟨G.mul_mem hπG hσG, fun u hu ↦ by simp [hσ u hu, hπ u hu]⟩
  inv_mem' := fun {π} ⟨hπG, hπ⟩ ↦
    ⟨G.inv_mem hπG, fun u hu ↦ by simpa using (congrArg (⇑π⁻¹) (hπ u hu)).symm⟩

@[grind =] theorem mem_fixSubgroup_iff {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {π : Equiv.Perm U} : π ∈ fixSubgroup G E ↔ π ∈ G ∧ ∀ u ∈ E, π u = u := Iff.rfl

/-- `fixSubgroup G E` is contained in `G`. -/
theorem fixSubgroup_le (G : Subgroup (Equiv.Perm U)) (E : Set U) : fixSubgroup G E ≤ G :=
  fun _ h ↦ h.1

/-- Characterization of `fixSubgroup G E` via pointwise fixation of `atomsSubset E`. -/
theorem mem_fixSubgroup_iff_atomsSubset {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {π : Equiv.Perm U} :
    π ∈ fixSubgroup G E ↔ π ∈ G ∧ ∀ a ∈ atomsSubset E, π • a = a := by
  rw [mem_fixSubgroup_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_atomsSubset_iff.mp ha
    rw [smul_atom, h u hu]
  · exact atom_injective ((smul_atom π u).symm.trans (h (atom u) (atom_mem_atomsSubset_iff.mpr hu)))

@[simp, grind =] theorem fixSubgroup_empty (G : Subgroup (Equiv.Perm U)) :
    fixSubgroup G ∅ = G := by ext π; simp [mem_fixSubgroup_iff]

/-- `fixSubgroup G` is antitone with respect to set inclusion on `Set U`. -/
theorem fixSubgroup_antitone (G : Subgroup (Equiv.Perm U)) : Antitone (fixSubgroup G) :=
  fun _ _ hEF _ ⟨hπG, hπ⟩ ↦ ⟨hπG, fun u hu ↦ hπ u (hEF hu)⟩

/-- Symmetry (stabilizer) subgroup `{π ∈ G | π • x = x}` of `x : ZFASet.{u} U` inside `G`. -/
def symSubgroup (G : Subgroup (Equiv.Perm U)) (x : ZFASet.{u} U) : Subgroup (Equiv.Perm U) where
  carrier := {π | π ∈ G ∧ π • x = x}
  one_mem' := ⟨G.one_mem, one_smul _ x⟩
  mul_mem' := fun ⟨hπG, hπ⟩ ⟨hσG, hσ⟩ ↦ ⟨G.mul_mem hπG hσG, by rw [mul_smul, hσ, hπ]⟩
  inv_mem' := fun {π} ⟨hπG, hπ⟩ ↦
    ⟨G.inv_mem hπG, by simpa using congrArg (π⁻¹ • ·) hπ.symm⟩

@[simp, grind =] theorem mem_symSubgroup_iff {G : Subgroup (Equiv.Perm U)} {x : ZFASet.{u} U}
    {π : Equiv.Perm U} : π ∈ symSubgroup G x ↔ π ∈ G ∧ π • x = x := Iff.rfl

/-- `symSubgroup G x` is contained in `G`. -/
theorem symSubgroup_le (G : Subgroup (Equiv.Perm U)) (x : ZFASet.{u} U) : symSubgroup G x ≤ G :=
  fun _ h ↦ h.1

/-- `E : Set U` supports `x : ZFASet.{u} U` relative to `G` (`fixSubgroup G E ≤ symSubgroup G x`).
-/
def IsSupportedBy (G : Subgroup (Equiv.Perm U)) (E : Set U) (x : ZFASet.{u} U) : Prop :=
  fixSubgroup G E ≤ symSubgroup G x

theorem isSupportedBy_def (G : Subgroup (Equiv.Perm U)) (E : Set U) (x : ZFASet.{u} U) :
    IsSupportedBy G E x = (fixSubgroup G E ≤ symSubgroup G x) := by rfl

@[grind =] theorem isSupportedBy_iff {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {x : ZFASet.{u} U} :
    IsSupportedBy G E x ↔ ∀ ⦃π⦄, π ∈ fixSubgroup G E → π • x = x :=
  ⟨fun h _ hπ ↦ (h hπ).2, fun h _ hπ ↦ ⟨hπ.1, h hπ⟩⟩

/-- Every permutation in `fixSubgroup G E` fixes any `E`-supported ZFA element `x`. -/
theorem IsSupportedBy.smul_eq {G : Subgroup (Equiv.Perm U)} {E : Set U} {x : ZFASet.{u} U}
    (hx : IsSupportedBy G E x) {π : Equiv.Perm U} (hπ : π ∈ fixSubgroup G E) : π • x = x :=
  (hx hπ).2

/-- `x : ZFASet.{u} U` is symmetric relative to `(G, I)` if it admits some support `E ∈ I`. -/
def IsSymmetric (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) (x : ZFASet.{u} U) : Prop :=
  ∃ E ∈ I, IsSupportedBy G E x

theorem isSymmetric_def (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) (x : ZFASet.{u} U) :
    IsSymmetric G I x = (∃ E ∈ I, IsSupportedBy G E x) := by rfl

@[grind =] theorem isSymmetric_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    {x : ZFASet.{u} U} : IsSymmetric G I x ↔ ∃ E ∈ I, IsSupportedBy G E x := Iff.rfl

/-- The `E`-supported slice `X_E = {x ∈ X | IsSupportedBy G E x}` of a ZFA element `X`. -/
def supportedSlice (G : Subgroup (Equiv.Perm U)) (E : Set U) (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep X (IsSupportedBy G E)

theorem supportedSlice_def (G : Subgroup (Equiv.Perm U)) (E : Set U) (X : ZFASet.{u} U) :
    supportedSlice G E X = sep X (IsSupportedBy G E) := by rfl

@[simp] theorem isSet_supportedSlice (G : Subgroup (Equiv.Perm U)) (E : Set U)
    (X : ZFASet.{u} U) : (supportedSlice G E X).IsSet := isSet_sep _ _

@[simp, grind =] theorem mem_supportedSlice_iff {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {X x : ZFASet.{u} U} :
    x ∈ supportedSlice G E X ↔ x ∈ X ∧ IsSupportedBy G E x := mem_sep_iff

/-- The Fraenkel–Mostowski permutation model `𝒱(G, I)` consisting of all hereditarily `(G, I)`-
symmetric ZFA entities. -/
def permModel (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) : Set (ZFASet.{u} U) :=
  {x | IsSymmetric G I x ∧ ∀ z ∈ transitiveClosure x, IsSymmetric G I z}

theorem permModel_def (G : Subgroup (Equiv.Perm U)) (I : Set (Set U)) :
    permModel G I = {x | IsSymmetric G I x ∧ ∀ z ∈ transitiveClosure x, IsSymmetric G I z} := by rfl

/-- Transitive-closure characterization of membership in `permModel G I`. -/
@[grind =] theorem mem_permModel_iff_transitiveClosure {G : Subgroup (Equiv.Perm U)}
    {I : Set (Set U)} {x : ZFASet.{u} U} :
    x ∈ permModel G I ↔ IsSymmetric G I x ∧ ∀ z ∈ transitiveClosure x, IsSymmetric G I z :=
  Iff.rfl

/-- Recursive `∈`-characterization of membership in `permModel G I`: `x` belongs to
`permModel G I` iff `x` is symmetric and every member `y ∈ x` belongs to `permModel G I`. -/
theorem mem_permModel_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)} {x : ZFASet.{u} U} :
    x ∈ permModel G I ↔ IsSymmetric G I x ∧ ∀ y ∈ x, y ∈ permModel G I := by
  refine ⟨fun ⟨hx, htc⟩ ↦ ⟨hx, fun y hy ↦ ⟨htc y (subset_transitiveClosure hy),
    fun z hz ↦ htc z (mem_transitiveClosure_iff.mpr (Or.inr ⟨y, hy, hz⟩))⟩⟩,
    fun ⟨hx, hmem⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩⟩
  rcases mem_transitiveClosure_iff.mp hz with hzx | ⟨y, hyx, hzy⟩
  · exact (hmem z hzx).1
  · exact (hmem y hyx).2 z hzy

/-- Over the trivial subgroup `⊥` and universal ideal `Set.univ`, `permModel ⊥ Set.univ` equals the
entire ambient universe `Set.univ`. -/
@[simp] theorem permModel_bot_univ :
    permModel (⊥ : Subgroup (Equiv.Perm U)) (Set.univ : Set (Set U)) = Set.univ := by
  ext x
  have hsym : ∀ z : ZFASet.{u} U, IsSymmetric (⊥ : Subgroup (Equiv.Perm U)) Set.univ z :=
    fun z ↦ ⟨∅, trivial, isSupportedBy_iff.mpr fun π hπ ↦ by
      have h1 : π = 1 := Subgroup.mem_bot.mp hπ.1
      rw [h1, one_smul]⟩
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hsym x, fun z _ ↦ hsym z⟩⟩

end NormalIdealsAndSupports

/-! ### 2. Conjugation of stabilizers and preservation of `E`-supported slices -/

section StabilizersAndSlices

variable {U : Type u}

@[simp] theorem fixSubgroup_union (G : Subgroup (Equiv.Perm U)) (E F : Set U) :
    fixSubgroup G (E ∪ F) = fixSubgroup G E ⊓ fixSubgroup G F := by
  ext π
  simp only [mem_fixSubgroup_iff, Set.mem_union, Subgroup.mem_inf]
  exact ⟨fun ⟨hπG, h⟩ ↦ ⟨⟨hπG, fun u hu ↦ h u (Or.inl hu)⟩, ⟨hπG, fun u hu ↦ h u (Or.inr hu)⟩⟩,
    fun ⟨⟨hπG, hE⟩, ⟨_, hF⟩⟩ ↦ ⟨hπG, fun u hu ↦ hu.elim (hE u) (hF u)⟩⟩

/-- Conjugation law `σ ∈ fixSubgroup G (π '' E) ↔ π⁻¹ * σ * π ∈ fixSubgroup G E` for `π ∈ G`. -/
theorem mem_fixSubgroup_image_iff {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {π σ : Equiv.Perm U} (hπ : π ∈ G) :
    σ ∈ fixSubgroup G (π '' E) ↔ π⁻¹ * σ * π ∈ fixSubgroup G E := by
  simp only [mem_fixSubgroup_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨fun ⟨hσG, hσ⟩ ↦ ⟨G.mul_mem (G.mul_mem (G.inv_mem hπ) hσG) hπ, fun u hu ↦ ?_⟩,
    fun ⟨hconjG, hconj⟩ ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · simp [hσ u hu]
  · have hm := G.mul_mem (G.mul_mem hπ hconjG) (G.inv_mem hπ)
    simpa [mul_assoc] using hm
  · simpa using congrArg (⇑π) (hconj u hu)

/-- Conjugation law `σ ∈ symSubgroup G (π • x) ↔ π⁻¹ * σ * π ∈ symSubgroup G x` for `π ∈ G`. -/
theorem mem_symSubgroup_smul_iff {G : Subgroup (Equiv.Perm U)} {x : ZFASet.{u} U}
    {π σ : Equiv.Perm U} (hπ : π ∈ G) :
    σ ∈ symSubgroup G (π • x) ↔ π⁻¹ * σ * π ∈ symSubgroup G x := by
  simp only [mem_symSubgroup_iff]
  refine ⟨fun ⟨hσG, hσ⟩ ↦ ⟨G.mul_mem (G.mul_mem (G.inv_mem hπ) hσG) hπ, ?_⟩,
    fun ⟨hconjG, hconj⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [mul_smul, mul_smul, hσ, inv_smul_smul]
  · have hm := G.mul_mem (G.mul_mem hπ hconjG) (G.inv_mem hπ)
    simpa [mul_assoc] using hm
  · have hEq := congrArg (π • ·) hconj
    simpa [mul_smul] using hEq

/-- If `E` supports `x` relative to `G` and `π ∈ G`, then `π '' E` supports `π • x`. -/
theorem IsSupportedBy.smul {G : Subgroup (Equiv.Perm U)} {E : Set U} {x : ZFASet.{u} U}
    (hx : IsSupportedBy G E x) {π : Equiv.Perm U} (hπ : π ∈ G) :
    IsSupportedBy G (π '' E) (π • x) :=
  fun _ hσ ↦ (mem_symSubgroup_smul_iff hπ).mpr (hx ((mem_fixSubgroup_image_iff hπ).mp hσ))

/-- Under a normal ideal `I`, `(G, I)`-symmetry is preserved by the action of `π ∈ G`. -/
theorem IsSymmetric.smul {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : IsSymmetric G I x)
    {π : Equiv.Perm U} (hπ : π ∈ G) : IsSymmetric G I (π • x) := by
  obtain ⟨E, hE, hxE⟩ := hx
  exact ⟨π '' E, hI.image_mem hπ hE, hxE.smul hπ⟩

/-- Monotonicity of supports: if `E` supports `x` and `E ⊆ F`, then `F` supports `x`. -/
theorem IsSupportedBy.mono {G : Subgroup (Equiv.Perm U)} {E F : Set U} {x : ZFASet.{u} U}
    (hx : IsSupportedBy G E x) (hEF : E ⊆ F) : IsSupportedBy G F x :=
  (fixSubgroup_antitone G hEF).trans hx

/-- If an internal ZFA function `f : X → Y` on a set `X` is `E`-supported, then `X` is
`E`-supported. -/
theorem IsSupportedBy.dom_of_isZFAFunc {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {X Y f : ZFASet.{u} U} (hfE : IsSupportedBy G E f) (hf : IsZFAFunc X Y f) (hX : X.IsSet) :
    IsSupportedBy G E X :=
  isSupportedBy_iff.mpr fun π hπ ↦ by
    rw [← hf.zfaDom_eq hX, ← zfaDom_smul, hfE.smul_eq hπ]

/-- An `E`-supported internal ZFA function `f : X → Y` maps `supportedSlice G E X` into
`supportedSlice G E Y`. -/
theorem IsSupportedBy.zfaApp_mem_supportedSlice {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {X Y f x : ZFASet.{u} U} (hfE : IsSupportedBy G E f) (hf : IsZFAFunc X Y f)
    (hx : x ∈ supportedSlice G E X) : zfaApp f x ∈ supportedSlice G E Y := by
  obtain ⟨hxX, hxE⟩ := mem_supportedSlice_iff.mp hx
  refine mem_supportedSlice_iff.mpr ⟨hf.zfaApp_mem hxX, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩
  rw [smul_zfaApp hf.isZFAPartialFunc, hfE.smul_eq hπ, hxE.smul_eq hπ]

/-- An `E`-supported internal ZFA injection `f : X ↪ Y` reflects and preserves `E`-supported
slices on `X`. -/
theorem mem_supportedSlice_iff_zfaApp_mem_supportedSlice {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {X Y f x : ZFASet.{u} U} (hf : IsZFAInjection X Y f) (hfE : IsSupportedBy G E f)
    (hx : x ∈ X) :
    x ∈ supportedSlice G E X ↔ zfaApp f x ∈ supportedSlice G E Y := by
  refine ⟨hfE.zfaApp_mem_supportedSlice hf.isZFAFunc, fun hfx ↦ ?_⟩
  obtain ⟨_, hfxE⟩ := mem_supportedSlice_iff.mp hfx
  have hXE : IsSupportedBy G E X := hfE.dom_of_isZFAFunc hf.isZFAFunc (isSet_of_mem hx)
  refine mem_supportedSlice_iff.mpr ⟨hx, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩
  have hπx : π • x ∈ X := by
    have hm : π • x ∈ π • X := smul_mem_smul_iff.mpr hx
    rwa [hXE.smul_eq hπ] at hm
  refine (hf.zfaApp_inj_iff hπx hx).mp ?_
  calc
    zfaApp f (π • x) = zfaApp (π • f) (π • x) := by rw [hfE.smul_eq hπ]
    _ = π • zfaApp f x := (smul_zfaApp hf.isZFAFunc.isZFAPartialFunc π x).symm
    _ = zfaApp f x := hfxE.smul_eq hπ

/-- Restricting an `E`-supported ZFA injection `f : X ↪ Y` to `supportedSlice G E X` yields an
internal ZFA injection `supportedSlice G E X ↪ supportedSlice G E Y`. -/
theorem restrict_supportedSlice_isZFAInjection {G : Subgroup (Equiv.Perm U)} {E : Set U}
    {X Y f : ZFASet.{u} U} (hf : IsZFAInjection X Y f) (hfE : IsSupportedBy G E f) :
    IsZFAInjection (supportedSlice G E X) (supportedSlice G E Y)
      (sep f fun p ↦ ∃ x ∈ supportedSlice G E X, ∃ y, p = pair x y) := by
  rw [isZFAInjection_iff, isZFAFunc_iff]
  refine ⟨⟨isSet_sep _ _, fun p hp ↦ ?_, fun x hx ↦ ?_⟩, fun x₁ hx₁ x₂ hx₂ y h₁ h₂ ↦ ?_⟩
  · obtain ⟨hpf, x, hxS, y, rfl⟩ := mem_sep_iff.mp hp
    have hyEq : zfaApp f x = y :=
      (hf.isZFAFunc.pair_mem_iff (mem_supportedSlice_iff.mp hxS).1).mp hpf
    exact pair_mem_prod_iff.mpr ⟨hxS, hyEq ▸ hfE.zfaApp_mem_supportedSlice hf.isZFAFunc hxS⟩
  · have hxX : x ∈ X := (mem_supportedSlice_iff.mp hx).1
    refine ⟨zfaApp f x,
      mem_sep_iff.mpr ⟨hf.isZFAFunc.pair_zfaApp_mem hxX, x, hx, zfaApp f x, rfl⟩,
      fun y hy ↦ ?_⟩
    exact ((hf.isZFAFunc.pair_mem_iff hxX).mp (mem_sep_iff.mp hy).1).symm
  · exact (isZFAInjection_iff.mp hf).2 x₁ (mem_supportedSlice_iff.mp hx₁).1
      x₂ (mem_supportedSlice_iff.mp hx₂).1 y (mem_sep_iff.mp h₁).1 (mem_sep_iff.mp h₂).1

end StabilizersAndSlices

/-! ### 3. Fraenkel–Mostowski permutation models satisfy ZFA -/

section PermModelZFA

variable {U : Type u}

/-! #### (1) Transitivity, `G`-invariance, pure sets, and atoms -/

/-- `permModel G I` is transitive: every member of an element of `permModel G I` belongs to
`permModel G I`. -/
theorem mem_permModel_of_mem {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    {x y : ZFASet.{u} U} (hx : x ∈ permModel G I) (hy : y ∈ x) : y ∈ permModel G I :=
  (mem_permModel_iff.mp hx).2 y hy

/-- `permModel G I` is invariant under the action of every `π ∈ G`. -/
theorem smul_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) {x : ZFASet.{u} U}
    (hx : x ∈ permModel G I) : π • x ∈ permModel G I := by
  refine ⟨hx.1.smul hI hπ, fun z hz ↦ ?_⟩
  rw [← smul_transitiveClosure, mem_smul_iff] at hz
  simpa using (hx.2 (π⁻¹ • z) hz).smul hI hπ

@[grind =] theorem smul_mem_permModel_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) {x : ZFASet.{u} U} :
    π • x ∈ permModel G I ↔ x ∈ permModel G I :=
  ⟨fun h ↦ by simpa using smul_mem_permModel hI (G.inv_mem hπ) h, smul_mem_permModel hI hπ⟩

/-- Every pure ZFA set is supported by `∅` and belongs to `permModel G I`. -/
theorem IsPure.mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x.IsPure) : x ∈ permModel G I :=
  ⟨⟨∅, hI.empty_mem, isSupportedBy_iff.mpr fun π _ ↦ hx.smul_eq π⟩,
    fun _ hz ↦ ⟨∅, hI.empty_mem,
      isSupportedBy_iff.mpr fun π _ ↦ (hx.transitiveClosure.mem hz).smul_eq π⟩⟩

/-- Every pure set `ofPure z` belongs to `permModel G I`. -/
theorem ofPure_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) (z : ZFSet.{u}) : ofPure (U := U) z ∈ permModel G I :=
  (isPure_ofPure z).mem_permModel hI

/-- The empty ZFA set `∅` belongs to `permModel G I`. -/
theorem empty_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) : (∅ : ZFASet.{u} U) ∈ permModel G I :=
  isPure_empty.mem_permModel hI

/-- Every atom `atom u` belongs to `permModel G I` (with singleton support `{u} ∈ I`). -/
theorem atom_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) (u : U) : atom u ∈ permModel G I :=
  ⟨⟨{u}, hI.singleton_mem u, isSupportedBy_iff.mpr fun π hπ ↦ by
      rw [smul_atom, hπ.2 u (Set.mem_singleton u)]⟩,
    fun z hz ↦ by rw [transitiveClosure_atom] at hz; exact (notMem_empty z hz).elim⟩

/-- The set `atomsSet U` of all atoms belongs to `permModel G I` (with support `∅ ∈ I`). -/
theorem atomsSet_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) : atomsSet U ∈ permModel G I :=
  mem_permModel_iff.mpr
    ⟨⟨∅, hI.empty_mem, isSupportedBy_iff.mpr fun π _ ↦ smul_atomsSet π⟩,
      fun _ hy ↦ let ⟨u, hEq⟩ := mem_atomsSet_iff.mp hy; hEq ▸ atom_mem_permModel hI u⟩

/-- For every `E ∈ I`, the atom subset `atomsSubset E` belongs to `permModel G I`. -/
theorem atomsSubset_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {E : Set U} (hE : E ∈ I) : atomsSubset E ∈ permModel G I := by
  refine mem_permModel_iff.mpr ⟨⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, fun _ ha ↦ ?_⟩
  · rw [smul_atomsSubset]
    have hEq : π '' E = E := by
      ext v
      refine ⟨?_, fun hv ↦ ⟨v, hv, hπ.2 v hv⟩⟩
      rintro ⟨u, hu, rfl⟩
      rwa [hπ.2 u hu]
    rw [hEq]
  · obtain ⟨u, _, rfl⟩ := mem_atomsSubset_iff.mp ha
    exact atom_mem_permModel hI u

/-! #### (2) Extensionality, Foundation, constructor closures, Power Set, and Infinity -/

/-- Extensionality on sets in `permModel G I`: two sets in `permModel G I` with the same
`permModel G I`-elements are equal. -/
theorem ext_permModel_of_isSet {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    {x y : ZFASet.{u} U} (hxV : x ∈ permModel G I) (hyV : y ∈ permModel G I)
    (hx : x.IsSet) (hy : y.IsSet) (h : ∀ z ∈ permModel G I, z ∈ x ↔ z ∈ y) : x = y :=
  ext_of_isSet hx hy fun z ↦
    ⟨fun hzx ↦ (h z (mem_permModel_of_mem hxV hzx)).mp hzx,
      fun hzy ↦ (h z (mem_permModel_of_mem hyV hzy)).mpr hzy⟩

/-- Foundation on ZFA sets: every nonempty set `x ≠ ∅` has an `∈`-minimal member `m ∈ x`
disjoint from `x` (`m ∩ x = ∅`, i.e., `∀ z ∈ m, z ∉ x`). -/
theorem exists_mem_disjoint_of_ne_empty {x : ZFASet.{u} U} (hx : x.IsSet) (hne : x ≠ ∅) :
    ∃ m ∈ x, m ∩ x = ∅ ∧ ∀ z ∈ m, z ∉ x := by
  have hnonempty : ({y : ZFASet.{u} U | y ∈ x}).Nonempty := by
    by_contra h
    exact hne (eq_empty_of_isSet_of_forall_notMem hx fun z hz ↦ h ⟨z, hz⟩)
  obtain ⟨m, hmx, hmin⟩ := (mem_wf U).has_min {y | y ∈ x} hnonempty
  exact ⟨m, hmx, eq_empty_of_isSet_of_forall_notMem (isSet_inter m x) fun z hz ↦
    let ⟨hzm, hzx⟩ := mem_inter_iff.mp hz; hmin z hzx hzm,
    fun z hzm hzx ↦ hmin z hzx hzm⟩

private theorem mem_permModel_of_pair_mem {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    {a b : ZFASet.{u} U} (hp : pair a b ∈ permModel G I) :
    a ∈ permModel G I ∧ b ∈ permModel G I := by
  have hup : ({a, b} : ZFASet.{u} U) ∈ permModel G I :=
    mem_permModel_of_mem hp (mem_pair_iff.mpr (Or.inr rfl))
  exact ⟨mem_permModel_of_mem hup (by simp), mem_permModel_of_mem hup (by simp)⟩

/-- `permModel G I` is closed under `insert`. -/
theorem insert_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x y : ZFASet.{u} U}
    (hx : x ∈ permModel G I) (hy : y ∈ permModel G I) : insert x y ∈ permModel G I := by
  obtain ⟨Ex, hEx, hxE⟩ := hx.1; obtain ⟨Ey, hEy, hyE⟩ := hy.1
  refine mem_permModel_iff.mpr ⟨⟨Ex ∪ Ey, hI.union_mem hEx hEy,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [fixSubgroup_union] at hπ
    rw [smul_insert, hxE.smul_eq hπ.1, hyE.smul_eq hπ.2]
  · rcases mem_insert_iff.mp hz with rfl | hzy
    · exact hx
    · exact mem_permModel_of_mem hy hzy

/-- `permModel G I` is closed under singletons `{x}`. -/
theorem singleton_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I) :
    ({x} : ZFASet.{u} U) ∈ permModel G I := by
  rw [← singleton_eq, singleton_def]
  exact insert_mem_permModel hI hx (empty_mem_permModel hI)

/-- `permModel G I` is closed under unordered pairs `{x, y}`. -/
theorem upair_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x y : ZFASet.{u} U}
    (hx : x ∈ permModel G I) (hy : y ∈ permModel G I) : ({x, y} : ZFASet.{u} U) ∈ permModel G I :=
  insert_mem_permModel hI hx (singleton_mem_permModel hI hy)

/-- `permModel G I` is closed under Kuratowski ordered pairs `pair x y`. -/
theorem pair_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x y : ZFASet.{u} U}
    (hx : x ∈ permModel G I) (hy : y ∈ permModel G I) : pair x y ∈ permModel G I := by
  rw [pair_def, singleton_eq, upair_eq, upair_eq]
  exact upair_mem_permModel hI (singleton_mem_permModel hI hx) (upair_mem_permModel hI hx hy)

/-- `permModel G I` is closed under arbitrary unions `sUnion x`. -/
theorem sUnion_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    {x : ZFASet.{u} U} (hx : x ∈ permModel G I) : sUnion x ∈ permModel G I := by
  obtain ⟨E, hE, hxE⟩ := hx.1
  refine mem_permModel_iff.mpr ⟨⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ by
    rw [smul_sUnion, hxE.smul_eq hπ]⟩, fun z hz ↦ ?_⟩
  obtain ⟨y, hyx, hzy⟩ := mem_sUnion_iff.mp hz
  exact mem_permModel_of_mem (mem_permModel_of_mem hx hyx) hzy

/-- `permModel G I` is closed under binary unions `x ∪ y`. -/
theorem union_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x y : ZFASet.{u} U}
    (hx : x ∈ permModel G I) (hy : y ∈ permModel G I) : x ∪ y ∈ permModel G I := by
  rw [union_def]; exact sUnion_mem_permModel (upair_mem_permModel hI hx hy)

/-- `permModel G I` is closed under binary intersections `x ∩ y`. -/
theorem inter_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x y : ZFASet.{u} U}
    (hx : x ∈ permModel G I) (hy : y ∈ permModel G I) : x ∩ y ∈ permModel G I := by
  obtain ⟨Ex, hEx, hxE⟩ := hx.1; obtain ⟨Ey, hEy, hyE⟩ := hy.1
  refine mem_permModel_iff.mpr ⟨⟨Ex ∪ Ey, hI.union_mem hEx hEy,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun z hz ↦ mem_permModel_of_mem hx (mem_inter_iff.mp hz).1⟩
  rw [fixSubgroup_union] at hπ; rw [smul_inter, hxE.smul_eq hπ.1, hyE.smul_eq hπ.2]

/-- `permModel G I` is closed under set differences `x \ y`. -/
theorem sdiff_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x y : ZFASet.{u} U}
    (hx : x ∈ permModel G I) (hy : y ∈ permModel G I) : x \ y ∈ permModel G I := by
  obtain ⟨Ex, hEx, hxE⟩ := hx.1; obtain ⟨Ey, hEy, hyE⟩ := hy.1
  refine mem_permModel_iff.mpr ⟨⟨Ex ∪ Ey, hI.union_mem hEx hEy,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun z hz ↦ mem_permModel_of_mem hx (mem_sdiff_iff.mp hz).1⟩
  rw [fixSubgroup_union] at hπ; rw [smul_sdiff, hxE.smul_eq hπ.1, hyE.smul_eq hπ.2]

/-- `permModel G I` is closed under Cartesian products `prod A B`. -/
theorem prod_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {A B : ZFASet.{u} U}
    (hA : A ∈ permModel G I) (hB : B ∈ permModel G I) : prod A B ∈ permModel G I := by
  obtain ⟨EA, hEA, hAE⟩ := hA.1; obtain ⟨EB, hEB, hBE⟩ := hB.1
  refine mem_permModel_iff.mpr ⟨⟨EA ∪ EB, hI.union_mem hEA hEB,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [fixSubgroup_union] at hπ; rw [smul_prod, hAE.smul_eq hπ.1, hBE.smul_eq hπ.2]
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hz
    exact pair_mem_permModel hI (mem_permModel_of_mem hA ha) (mem_permModel_of_mem hB hb)

/-- `permModel G I` is closed under identity graphs `zfaId A`. -/
theorem zfaId_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {A : ZFASet.{u} U} (hA : A ∈ permModel G I) :
    zfaId A ∈ permModel G I := by
  obtain ⟨E, hE, hAE⟩ := hA.1
  refine mem_permModel_iff.mpr ⟨⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ by
    rw [smul_zfaId, hAE.smul_eq hπ]⟩, fun p hp ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_zfaId_iff.mp hp
  exact pair_mem_permModel hI (mem_permModel_of_mem hA ha) (mem_permModel_of_mem hA ha)

/-- `permModel G I` is closed under converse graphs `zfaInv f`. -/
theorem zfaInv_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {f : ZFASet.{u} U} (hf : f ∈ permModel G I) :
    zfaInv f ∈ permModel G I := by
  obtain ⟨E, hE, hfE⟩ := hf.1
  refine mem_permModel_iff.mpr ⟨⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ by
    rw [smul_zfaInv, hfE.smul_eq hπ]⟩, fun q hq ↦ ?_⟩
  obtain ⟨a, b, rfl, hab⟩ := mem_zfaInv_iff.mp hq
  obtain ⟨haV, hbV⟩ := mem_permModel_of_pair_mem (mem_permModel_of_mem hf hab)
  exact pair_mem_permModel hI hbV haV

/-- `permModel G I` is closed under relational composition `zfaComp g f`. -/
theorem zfaComp_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {g f : ZFASet.{u} U}
    (hg : g ∈ permModel G I) (hf : f ∈ permModel G I) : zfaComp g f ∈ permModel G I := by
  obtain ⟨Eg, hEg, hgE⟩ := hg.1; obtain ⟨Ef, hEf, hfE⟩ := hf.1
  refine mem_permModel_iff.mpr ⟨⟨Eg ∪ Ef, hI.union_mem hEg hEf,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [fixSubgroup_union] at hπ
    rw [smul_zfaComp, hgE.smul_eq hπ.1, hfE.smul_eq hπ.2]
  · obtain ⟨a, b, c, rfl, hab, hbc⟩ := mem_zfaComp_iff.mp hq
    exact pair_mem_permModel hI
      (mem_permModel_of_pair_mem (mem_permModel_of_mem hf hab)).1
      (mem_permModel_of_pair_mem (mem_permModel_of_mem hg hbc)).2

/-- Relativized powerset `𝒫^M(x) = {y ∈ powerset x | y ∈ M}` inside a class `M`. -/
def powersetIn (M : Set (ZFASet.{u} U)) (x : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (powerset x) (· ∈ M)

theorem powersetIn_def (M : Set (ZFASet.{u} U)) (x : ZFASet.{u} U) :
    powersetIn M x = sep (powerset x) (· ∈ M) := by rfl

@[simp] theorem isSet_powersetIn (M : Set (ZFASet.{u} U)) (x : ZFASet.{u} U) :
    (powersetIn M x).IsSet := isSet_sep _ _

@[grind =] theorem mem_powersetIn_iff {M : Set (ZFASet.{u} U)} {x y : ZFASet.{u} U} :
    y ∈ powersetIn M x ↔ (y.IsSet ∧ ∀ z ∈ y, z ∈ x) ∧ y ∈ M := by
  rw [powersetIn_def, mem_sep_iff, mem_powerset_iff]

/-- Equivariance of `powersetIn M` under any permutation preserving membership in `M`. -/
theorem smul_powersetIn {M : Set (ZFASet.{u} U)} {π : Equiv.Perm U}
    (hM : ∀ z, π⁻¹ • z ∈ M ↔ z ∈ M) (x : ZFASet.{u} U) :
    π • powersetIn M x = powersetIn M (π • x) := by
  rw [powersetIn_def, powersetIn_def, smul_sep, smul_powerset]
  exact sep_congr fun z _ ↦ hM z

/-- Relativized Power Set in `permModel G I`: for every `x ∈ permModel G I`,
`powersetIn (permModel G I) x ∈ permModel G I`. -/
theorem powersetIn_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I) :
    powersetIn (permModel G I) x ∈ permModel G I := by
  obtain ⟨E, hE, hxE⟩ := hx.1
  refine mem_permModel_iff.mpr ⟨⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hy ↦ (mem_powersetIn_iff.mp hy).2⟩
  rw [smul_powersetIn (fun z ↦ smul_mem_permModel_iff hI (G.inv_mem hπ.1)), hxE.smul_eq hπ]

/-- On pure ZFA sets `x`, every subset of `x` is pure and hence lies in `permModel G I`, so
`powersetIn (permModel G I) x = powerset x`. -/
theorem powersetIn_of_isPure {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x.IsPure) :
    powersetIn (permModel G I) x = powerset x :=
  ext_of_isSet (isSet_powersetIn _ x) (isSet_powerset x) fun y ↦ by
    rw [mem_powersetIn_iff, mem_powerset_iff, and_iff_left_iff_imp]
    rintro ⟨hySet, hsub⟩
    exact (isPure_iff.mpr ⟨hySet, fun z hzy ↦ hx.mem (hsub z hzy)⟩).mem_permModel hI

/-- Axiom of Infinity in `permModel G I`: `ofPure ZFSet.omega` belongs to `permModel G I`. -/
theorem omega_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) : ofPure (U := U) ZFSet.omega ∈ permModel G I :=
  ofPure_mem_permModel hI ZFSet.omega

/-! #### (3) First-order language `zfaLang`, equivariance of truth, Separation, and Replacement -/

/-- Relation symbols of the first-order language `zfaLang` of set theory with atoms: unary
atomhood `atom` and binary membership `mem`. -/
inductive ZFARel : ℕ → Type
  /-- Unary relation symbol `Atom(v)` for atomhood. -/
  | atom : ZFARel 1
  /-- Binary relation symbol `v₁ ∈ v₂` for ZFA membership. -/
  | mem : ZFARel 2
  deriving DecidableEq

/-- The relational first-order language $\mathcal{L}_{\mathrm{ZFA}}$ of set theory with atoms. -/
@[expose] def zfaLang : FirstOrder.Language.{0, 0} := ⟨fun _ ↦ Empty, ZFARel⟩

/-- `zfaLang` has no function symbols. -/
instance instIsRelationalZFALang : zfaLang.IsRelational := fun _ ↦ ⟨Empty.elim⟩

/-- Canonical `zfaLang`-structure on any class `M : Set (ZFASet.{u} U)` via `↥M`. -/
instance instZFALangStructureSubtype (M : Set (ZFASet.{u} U)) : zfaLang.Structure ↥M where
  funMap {_} f := f.elim
  RelMap
    | .atom, xs => (xs 0).1.IsAtom
    | .mem, xs => (xs 0).1 ∈ (xs 1).1

/-- Bundled `zfaLang`-automorphism of `↥(permModel G I)` induced by `π ∈ G`. -/
def permModelLangEquiv {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) :
    FirstOrder.Language.Equiv zfaLang ↥(permModel G I) ↥(permModel G I) where
  toFun x := ⟨π • x.1, smul_mem_permModel hI hπ x.2⟩
  invFun x := ⟨π⁻¹ • x.1, smul_mem_permModel hI (G.inv_mem hπ) x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul π x.1)
  right_inv x := Subtype.ext (smul_inv_smul π x.1)
  map_fun' {_} f _ := f.elim
  map_rel'
    | .atom, _ => isAtom_smul_iff
    | .mem, _ => smul_mem_smul_iff

@[simp] theorem coe_permModelLangEquiv {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) (x : ↥(permModel G I)) :
    (permModelLangEquiv hI hπ x : ZFASet.{u} U) = π • x.1 := by rfl

/-- Equivariance of bounded `zfaLang`-formula satisfaction over `↥(permModel G I)` for `π ∈ G`. -/
theorem realize_boundedFormula_smul_iff {G : Subgroup (Equiv.Perm U)}
    {I : Set (Set U)} (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G)
    {α : Type*} {k : ℕ} (φ : zfaLang.BoundedFormula α k)
    (v : α → ↥(permModel G I)) (xs : Fin k → ↥(permModel G I)) :
    φ.Realize (fun i ↦ (⟨π • (v i).1, smul_mem_permModel hI hπ (v i).2⟩ : ↥(permModel G I)))
      (fun j ↦ (⟨π • (xs j).1, smul_mem_permModel hI hπ (xs j).2⟩ : ↥(permModel G I))) ↔
      φ.Realize v xs :=
  FirstOrder.Language.StrongHomClass.realize_boundedFormula (permModelLangEquiv hI hπ) φ

/-- Equivariance of first-order `zfaLang`-formula truth over `↥(permModel G I)` for `π ∈ G`. -/
theorem realize_smul_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) {α : Type*}
    (φ : zfaLang.Formula α) (v : α → ↥(permModel G I)) :
    φ.Realize (fun i ↦ (⟨π • (v i).1, smul_mem_permModel hI hπ (v i).2⟩ : ↥(permModel G I))) ↔
      φ.Realize v :=
  FirstOrder.Language.StrongHomClass.realize_formula (permModelLangEquiv hI hπ) φ

/-- Supported Separation in `permModel G I`: if `x ∈ permModel G I` and `P` is invariant on
`permModel G I` under `fixSubgroup G E₀` for some `E₀ ∈ I`, then `sep x P ∈ permModel G I`. -/
theorem sep_mem_permModel_of_supported {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I)
    {P : ZFASet.{u} U → Prop} {E₀ : Set U} (hE₀ : E₀ ∈ I)
    (hP : ∀ ⦃π⦄, π ∈ fixSubgroup G E₀ → ∀ ⦃z⦄, z ∈ permModel G I → (P z ↔ P (π • z))) :
    sep x P ∈ permModel G I := by
  obtain ⟨Ex, hEx, hxE⟩ := hx.1
  refine mem_permModel_iff.mpr ⟨⟨Ex ∪ E₀, hI.union_mem hEx hE₀,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun z hz ↦ mem_permModel_of_mem hx (mem_sep_iff.mp hz).1⟩
  rw [fixSubgroup_union] at hπ
  rw [smul_sep, hxE.smul_eq hπ.1]
  refine sep_congr fun z hz ↦ ?_
  have hzV : π⁻¹ • z ∈ permModel G I :=
    smul_mem_permModel hI (G.inv_mem hπ.1.1) (mem_permModel_of_mem hx hz)
  simpa using hP hπ.2 hzV

/-- First-order Separation in `permModel G I`: separating over `x ∈ permModel G I` by any
first-order `zfaLang`-formula with finitely many parameters in `permModel G I` stays in
`permModel G I`. -/
theorem sep_mem_permModel_of_formula {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I)
    {α : Type*} [Finite α] (φ : zfaLang.BoundedFormula α 1) (p : α → ↥(permModel G I))
    {P : ZFASet.{u} U → Prop}
    (hP : ∀ z : ↥(permModel G I), P z.1 ↔ φ.Realize p ![z]) :
    sep x P ∈ permModel G I := by
  classical
  let E : α → Set U := fun i ↦ Classical.choose (p i).2.1
  have hEI : ∀ i, E i ∈ I := fun i ↦ (Classical.choose_spec (p i).2.1).1
  have hESupp : ∀ i, IsSupportedBy G (E i) (p i).1 :=
    fun i ↦ (Classical.choose_spec (p i).2.1).2
  refine sep_mem_permModel_of_supported hI hx (hI.iUnion_mem hEI) fun π hπ z hzV ↦ ?_
  rw [hP ⟨z, hzV⟩, hP ⟨π • z, smul_mem_permModel hI hπ.1 hzV⟩]
  have hpEq : (fun i ↦ (⟨π • (p i).1, smul_mem_permModel hI hπ.1 (p i).2⟩ : ↥(permModel G I))) =
      p := funext fun i ↦ Subtype.ext ((hESupp i).smul_eq
        (fixSubgroup_antitone G (Set.subset_iUnion E i) hπ))
  let zs : Fin 1 → ↥(permModel G I) := ![⟨z, hzV⟩]
  let zs' : Fin 1 → ↥(permModel G I) := ![⟨π • z, smul_mem_permModel hI hπ.1 hzV⟩]
  have hxsEq :
      (fun j : Fin 1 ↦ (⟨π • (zs j).1, smul_mem_permModel hI hπ.1 (zs j).2⟩ : ↥(permModel G I))) =
        zs' :=
    funext fun j ↦ Subsingleton.elim j 0 ▸ rfl
  rw [← realize_boundedFormula_smul_iff hI hπ.1 φ p zs, hpEq, hxsEq]

/-- Supported Replacement in `permModel G I`: if `x ∈ permModel G I` and a relation `R` assigns a
unique witness in `permModel G I` to each `u ∈ x` while admitting a support `E₀ ∈ I`, then the
set of `permModel G I`-images of `x` under `R` belongs to `permModel G I`. -/
theorem replacement_mem_permModel_of_supported {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I)
    {R : ZFASet.{u} U → ZFASet.{u} U → Prop}
    (huniq : ∀ u ∈ x, ∃! v, v ∈ permModel G I ∧ R u v) {E₀ : Set U} (hE₀ : E₀ ∈ I)
    (hR : ∀ ⦃π⦄, π ∈ fixSubgroup G E₀ → ∀ ⦃u v⦄,
      u ∈ permModel G I → v ∈ permModel G I → (R u v ↔ R (π • u) (π • v))) :
    ∃ Y ∈ permModel G I, Y.IsSet ∧
      ∀ v, v ∈ Y ↔ v ∈ permModel G I ∧ ∃ u ∈ x, R u v := by
  classical
  let F : ZFASet.{u} U → ZFASet.{u} U :=
    fun u ↦ if hu : u ∈ x then Classical.choose (huniq u hu) else ∅
  have hF_spec : ∀ {u}, u ∈ x → F u ∈ permModel G I ∧ R u (F u) := fun {u} hu ↦ by
    simpa [F, hu] using (Classical.choose_spec (huniq u hu)).1
  have hF_eq : ∀ {u v}, u ∈ x → v ∈ permModel G I → R u v → v = F u :=
    fun {u v} hu hv hruv ↦ by
      simpa [F, hu] using (Classical.choose_spec (huniq u hu)).2 v ⟨hv, hruv⟩
  have hmemY : ∀ v, v ∈ image F x ↔ v ∈ permModel G I ∧ ∃ u ∈ x, R u v := fun v ↦ by
    rw [mem_image_iff]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ ⟨(hF_spec hu).1, u, hu, (hF_spec hu).2⟩,
      fun ⟨hv, u, hu, hruv⟩ ↦ ⟨u, hu, (hF_eq hu hv hruv).symm⟩⟩
  obtain ⟨Ex, hEx, hxE⟩ := hx.1
  refine ⟨image F x, mem_permModel_iff.mpr ⟨⟨Ex ∪ E₀, hI.union_mem hEx hE₀,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, fun v hv ↦ ((hmemY v).mp hv).1⟩,
    isSet_image F x, hmemY⟩
  rw [fixSubgroup_union] at hπ
  refine ext_of_isSet ((isSet_image F x).smul π) (isSet_image F x) fun v ↦ ?_
  rw [mem_smul_iff, hmemY, hmemY]
  refine ⟨fun ⟨hπv, u, hu, hru⟩ ↦ ?_, fun ⟨hv, u, hu, hru⟩ ↦ ?_⟩
  · have hv : v ∈ permModel G I := by simpa using smul_mem_permModel hI hπ.1.1 hπv
    have hπu : π • u ∈ x := by rw [← hxE.smul_eq hπ.1]; exact smul_mem_smul_iff.mpr hu
    have hru' : R (π • u) v := by
      simpa using (hR hπ.2 (mem_permModel_of_mem hx hu) hπv).mp hru
    exact ⟨hv, π • u, hπu, hru'⟩
  · have hπv : π⁻¹ • v ∈ permModel G I := smul_mem_permModel hI (G.inv_mem hπ.1.1) hv
    have hπu : π⁻¹ • u ∈ x := by
      rw [← mem_smul_iff, hxE.smul_eq hπ.1]; exact hu
    have hru' : R (π⁻¹ • u) (π⁻¹ • v) :=
      (hR ((fixSubgroup G E₀).inv_mem hπ.2) (mem_permModel_of_mem hx hu) hv).mp hru
    exact ⟨hπv, π⁻¹ • u, hπu, hru'⟩

/-- Functional Replacement (`image`) in `permModel G I`: if `x ∈ permModel G I`, `F` maps `x` into
`permModel G I`, and `F` is `fixSubgroup G E₀`-equivariant on `x` for some `E₀ ∈ I`, then
`image F x ∈ permModel G I`. -/
theorem image_mem_permModel_of_supported {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I)
    {F : ZFASet.{u} U → ZFASet.{u} U} (hFV : ∀ u ∈ x, F u ∈ permModel G I)
    {E₀ : Set U} (hE₀ : E₀ ∈ I)
    (hF : ∀ ⦃π⦄, π ∈ fixSubgroup G E₀ → ∀ u ∈ x, π • F u = F (π • u)) :
    image F x ∈ permModel G I := by
  obtain ⟨Ex, hEx, hxE⟩ := hx.1
  refine mem_permModel_iff.mpr ⟨⟨Ex ∪ E₀, hI.union_mem hEx hE₀,
    isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, ?_⟩
  · rw [fixSubgroup_union] at hπ
    rw [smul_image, hxE.smul_eq hπ.1]
    refine image_congr fun y hy ↦ ?_
    have hy' : π⁻¹ • y ∈ x := by rwa [← mem_smul_iff, hxE.smul_eq hπ.1]
    rw [hF hπ.2 (π⁻¹ • y) hy', smul_inv_smul]
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image_iff.mp hz
    exact hFV u hu

/-- Supported `zfaFunGraph` closure in `permModel G I`. -/
theorem zfaFunGraph_mem_permModel_of_supported {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I)
    {F : ZFASet.{u} U → ZFASet.{u} U} (hFV : ∀ u ∈ x, F u ∈ permModel G I)
    {E₀ : Set U} (hE₀ : E₀ ∈ I)
    (hF : ∀ ⦃π⦄, π ∈ fixSubgroup G E₀ → ∀ u ∈ x, π • F u = F (π • u)) :
    zfaFunGraph x F ∈ permModel G I := by
  rw [zfaFunGraph_def]
  exact image_mem_permModel_of_supported hI hx
    (fun u hu ↦ pair_mem_permModel hI (mem_permModel_of_mem hx hu) (hFV u hu)) hE₀
    fun π hπ u hu ↦ by rw [smul_pair, hF hπ u hu]

/-- First-order Replacement in `permModel G I` for any `zfaLang`-formula with finitely many
parameters in `permModel G I`. -/
theorem replacement_mem_permModel_of_formula {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {x : ZFASet.{u} U} (hx : x ∈ permModel G I)
    {α : Type*} [Finite α] (φ : zfaLang.BoundedFormula α 2) (p : α → ↥(permModel G I))
    (huniq : ∀ u (hu : u ∈ x), ∃! v : ↥(permModel G I),
      φ.Realize p ![⟨u, mem_permModel_of_mem hx hu⟩, v]) :
    ∃ Y ∈ permModel G I, Y.IsSet ∧ ∀ v, v ∈ Y ↔ ∃ hv : v ∈ permModel G I,
      ∃ u, ∃ hu : u ∈ x, φ.Realize p ![⟨u, mem_permModel_of_mem hx hu⟩, ⟨v, hv⟩] := by
  classical
  let E : α → Set U := fun i ↦ Classical.choose (p i).2.1
  have hEI : ∀ i, E i ∈ I := fun i ↦ (Classical.choose_spec (p i).2.1).1
  have hESupp : ∀ i, IsSupportedBy G (E i) (p i).1 :=
    fun i ↦ (Classical.choose_spec (p i).2.1).2
  let R : ZFASet.{u} U → ZFASet.{u} U → Prop := fun u v ↦
    ∃ (hu : u ∈ permModel G I) (hv : v ∈ permModel G I), φ.Realize p ![⟨u, hu⟩, ⟨v, hv⟩]
  have huniqR : ∀ u ∈ x, ∃! v, v ∈ permModel G I ∧ R u v := fun u hu ↦ by
    obtain ⟨⟨v, hvV⟩, hφv, hvUniq⟩ := huniq u hu
    refine ⟨v, ⟨hvV, mem_permModel_of_mem hx hu, hvV, hφv⟩, fun w ⟨hwV, _, _, hφw⟩ ↦ ?_⟩
    exact congrArg Subtype.val (hvUniq ⟨w, hwV⟩ hφw)
  obtain ⟨Y, hYV, hYSet, hY⟩ := replacement_mem_permModel_of_supported hI hx huniqR
    (hI.iUnion_mem hEI) fun π hπ u v huV hvV ↦ by
      have hπuV := smul_mem_permModel hI hπ.1 huV
      have hπvV := smul_mem_permModel hI hπ.1 hvV
      have hpEq :
          (fun i ↦ (⟨π • (p i).1, smul_mem_permModel hI hπ.1 (p i).2⟩ : ↥(permModel G I))) = p :=
        funext fun i ↦ Subtype.ext ((hESupp i).smul_eq
          (fixSubgroup_antitone G (Set.subset_iUnion E i) hπ))
      let uvs : Fin 2 → ↥(permModel G I) := ![⟨u, huV⟩, ⟨v, hvV⟩]
      let uvs' : Fin 2 → ↥(permModel G I) := ![⟨π • u, hπuV⟩, ⟨π • v, hπvV⟩]
      have hxsEq : (fun j : Fin 2 ↦
          (⟨π • (uvs j).1, smul_mem_permModel hI hπ.1 (uvs j).2⟩ : ↥(permModel G I))) = uvs' :=
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      refine ⟨fun ⟨_, _, h⟩ ↦ ⟨hπuV, hπvV, ?_⟩, fun ⟨_, _, h⟩ ↦ ⟨huV, hvV, ?_⟩⟩
      · change φ.Realize p uvs'
        rw [← hxsEq, ← hpEq, realize_boundedFormula_smul_iff hI hπ.1 φ p uvs]
        exact h
      · change φ.Realize p uvs' at h
        rw [← realize_boundedFormula_smul_iff hI hπ.1 φ p uvs, hpEq, hxsEq]
        exact h
  refine ⟨Y, hYV, hYSet, fun v ↦ ?_⟩
  rw [hY]
  exact ⟨fun ⟨hvV, u, hu, _, _, hφ⟩ ↦ ⟨hvV, u, hu, hφ⟩,
    fun ⟨hvV, u, hu, hφ⟩ ↦ ⟨hvV, u, hu, mem_permModel_of_mem hx hu, hvV, hφ⟩⟩

end PermModelZFA

/-! ### 4. Absoluteness of finite sets, finite sequences, and finite bijections -/

section FiniteAbsoluteness

variable {U : Type u}

/-- Finite von Neumann ordinal `n` embedded into `ZFASet.{u} U` as `ofPure (n : Ordinal).toZFSet`.
-/
noncomputable def ofNat (n : ℕ) : ZFASet.{u} U :=
  ofPure (n : Ordinal.{u}).toZFSet

theorem ofNat_def (n : ℕ) : ofNat (U := U) n = ofPure (n : Ordinal.{u}).toZFSet := by rfl

@[simp] theorem isSet_ofNat (n : ℕ) : (ofNat (U := U) n).IsSet := isSet_ofPure _

@[simp] theorem isPure_ofNat (n : ℕ) : (ofNat (U := U) n).IsPure := isPure_ofPure _

@[simp, grind =] theorem smul_ofNat (π : Equiv.Perm U) (n : ℕ) :
    π • ofNat (U := U) n = ofNat n := smul_ofPure π _

@[simp, grind =] theorem ofNat_zero : ofNat (U := U) 0 = ∅ := by
  rw [ofNat_def, Nat.cast_zero, Ordinal.toZFSet_zero, ofPure_empty]

@[simp, grind =] theorem ofNat_inj {m n : ℕ} :
    ofNat (U := U) m = ofNat n ↔ m = n := by
  rw [ofNat_def, ofNat_def, ofPure_inj, Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj]

/-- Membership in the finite ZFA ordinal `ofNat n`. -/
@[grind =] theorem mem_ofNat_iff {n : ℕ} {z : ZFASet.{u} U} :
    z ∈ ofNat (U := U) n ↔ ∃ k < n, z = ofNat k := by
  rw [ofNat_def, mem_ofPure_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨k, Nat.cast_lt.mp ha, rfl⟩
  · rintro ⟨k, hkn, rfl⟩
    exact ⟨(k : Ordinal.{u}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hkn), rfl⟩

/-- Internal ZFA finiteness in the ambient universe: `B` is a set admitting an internal ZFA
bijection `ofNat n ≃ B` for some `n : ℕ`. -/
def IsZFAFinite (B : ZFASet.{u} U) : Prop :=
  B.IsSet ∧ ∃ n : ℕ, ∃ f : ZFASet.{u} U, IsZFABijection (ofNat n) B f

theorem isZFAFinite_def (B : ZFASet.{u} U) :
    IsZFAFinite B = (B.IsSet ∧ ∃ n : ℕ, ∃ f : ZFASet.{u} U, IsZFABijection (ofNat n) B f) := by rfl

@[grind =] theorem isZFAFinite_iff {B : ZFASet.{u} U} :
    IsZFAFinite B ↔ B.IsSet ∧ ∃ n : ℕ, ∃ f : ZFASet.{u} U, IsZFABijection (ofNat n) B f :=
  Iff.rfl

/-- Every internally finite ZFA entity is a set. -/
theorem IsZFAFinite.isSet {B : ZFASet.{u} U} (hB : IsZFAFinite B) : B.IsSet := hB.1

/-- Relativized internal ZFA finiteness inside a class `M : Set (ZFASet.{u} U)`. -/
def IsZFAFiniteIn (M : Set (ZFASet.{u} U)) (B : ZFASet.{u} U) : Prop :=
  B ∈ M ∧ B.IsSet ∧ ∃ n : ℕ, ∃ f ∈ M, IsZFABijection (ofNat n) B f

theorem isZFAFiniteIn_def (M : Set (ZFASet.{u} U)) (B : ZFASet.{u} U) :
    IsZFAFiniteIn M B =
      (B ∈ M ∧ B.IsSet ∧ ∃ n : ℕ, ∃ f ∈ M, IsZFABijection (ofNat n) B f) := by rfl

@[grind =] theorem isZFAFiniteIn_iff {M : Set (ZFASet.{u} U)} {B : ZFASet.{u} U} :
    IsZFAFiniteIn M B ↔ B ∈ M ∧ B.IsSet ∧ ∃ n : ℕ, ∃ f ∈ M, IsZFABijection (ofNat n) B f := Iff.rfl

/-- Ambient characterization of `IsZFAFinite`: `B` is ZFA-finite iff `B` is a set whose ambient
member collection `{z | z ∈ B}` is finite. -/
theorem isZFAFinite_iff_finite {B : ZFASet.{u} U} :
    IsZFAFinite B ↔ B.IsSet ∧ {z : ZFASet.{u} U | z ∈ B}.Finite := by
  classical
  refine ⟨fun ⟨hB, n, f, hf⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, hfin⟩ ↦ ⟨hB, ?_⟩⟩
  · refine ((Set.finite_univ (α := Fin n)).image
      fun i : Fin n ↦ zfaApp f (ofNat i.1)).subset fun b hb ↦ ?_
    obtain ⟨a, ha, hab⟩ := (isZFABijection_iff.mp hf).2 b hb
    obtain ⟨k, hkn, rfl⟩ := mem_ofNat_iff.mp ha
    exact ⟨⟨k, hkn⟩, trivial, zfaApp_eq_of_pair_mem hf.isZFAFunc.isZFAPartialFunc hab⟩
  · have : Finite {z : ZFASet.{u} U // z ∈ B} := hfin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {z : ZFASet.{u} U // z ∈ B}
    let F : ZFASet.{u} U → ZFASet.{u} U := fun w ↦
      if hw : ∃ k : Fin n, w = ofNat k.1 then (e.symm (Classical.choose hw)).1 else ∅
    have hF_apply : ∀ i : Fin n, F (ofNat i.1) = (e.symm i).1 := fun i ↦ by
      have hex : ∃ k : Fin n, ofNat (U := U) i.1 = ofNat k.1 := ⟨i, rfl⟩
      have hkEq : Classical.choose hex = i :=
        Fin.ext (ofNat_inj.mp (Classical.choose_spec hex).symm)
      dsimp only [F]
      rw [dite_eq_left_of_eq_true (eq_true hex), hkEq]
    refine ⟨n, zfaFunGraph (ofNat n) F,
      isZFABijection_zfaFunGraph (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_) fun b hb ↦ ?_⟩
    · obtain ⟨k, hkn, rfl⟩ := mem_ofNat_iff.mp ha
      rw [hF_apply ⟨k, hkn⟩]; exact (e.symm ⟨k, hkn⟩).2
    · obtain ⟨k₁, hk₁, rfl⟩ := mem_ofNat_iff.mp ha₁
      obtain ⟨k₂, hk₂, rfl⟩ := mem_ofNat_iff.mp ha₂
      rw [hF_apply ⟨k₁, hk₁⟩, hF_apply ⟨k₂, hk₂⟩] at hEq
      have hfinEq : (⟨k₁, hk₁⟩ : Fin n) = ⟨k₂, hk₂⟩ := e.symm.injective (Subtype.ext hEq)
      exact congrArg (fun i : Fin n ↦ ofNat i.1) hfinEq
    · let i : Fin n := e ⟨b, hb⟩
      refine ⟨ofNat i.1, mem_ofNat_iff.mpr ⟨i.1, i.2, rfl⟩, ?_⟩
      rw [hF_apply i, Equiv.symm_apply_apply]

@[simp] theorem isZFAFinite_empty : IsZFAFinite (∅ : ZFASet.{u} U) :=
  ⟨isSet_empty, 0, ∅, by simpa using isZFABijection_empty (U := U)⟩

@[simp] theorem isZFAFinite_singleton (x : ZFASet.{u} U) : IsZFAFinite ({x} : ZFASet.{u} U) :=
  isZFAFinite_iff_finite.mpr ⟨isSet_singleton x,
    (Set.finite_singleton x).subset fun _ hz ↦ mem_singleton_iff.mp hz⟩

/-- Inserting an element into a finite ZFA set preserves finiteness. -/
theorem IsZFAFinite.insert {B : ZFASet.{u} U} (hB : IsZFAFinite B) (x : ZFASet.{u} U) :
    IsZFAFinite (Insert.insert x B) :=
  isZFAFinite_iff_finite.mpr ⟨isSet_insert x B,
    ((isZFAFinite_iff_finite.mp hB).2.insert x).subset fun _ hz ↦ mem_insert_iff.mp hz⟩

/-- Binary union of two finite ZFA sets is finite. -/
theorem IsZFAFinite.union {A B : ZFASet.{u} U} (hA : IsZFAFinite A) (hB : IsZFAFinite B) :
    IsZFAFinite (A ∪ B) :=
  isZFAFinite_iff_finite.mpr ⟨isSet_union A B,
    ((isZFAFinite_iff_finite.mp hA).2.union (isZFAFinite_iff_finite.mp hB).2).subset
      fun _ hz ↦ mem_union_iff.mp hz⟩

/-- Every ZFA set `C` contained in a finite ZFA set `B` is finite. -/
theorem IsZFAFinite.subset {B C : ZFASet.{u} U} (hB : IsZFAFinite B) (hC : C.IsSet)
    (hCB : ∀ z ∈ C, z ∈ B) : IsZFAFinite C :=
  isZFAFinite_iff_finite.mpr ⟨hC, (isZFAFinite_iff_finite.mp hB).2.subset hCB⟩

/-- Ambient image of a finite ZFA set under any `F : ZFASet.{u} U → ZFASet.{u} U` is finite. -/
theorem IsZFAFinite.image {B : ZFASet.{u} U} (hB : IsZFAFinite B)
    (F : ZFASet.{u} U → ZFASet.{u} U) : IsZFAFinite (ZFASet.image F B) :=
  isZFAFinite_iff_finite.mpr ⟨isSet_image F B,
    ((isZFAFinite_iff_finite.mp hB).2.image F).subset fun _ hz ↦ mem_image_iff.mp hz⟩

@[simp, grind =] theorem isZFAFinite_smul_iff {π : Equiv.Perm U} {B : ZFASet.{u} U} :
    IsZFAFinite (π • B) ↔ IsZFAFinite B := by
  refine ⟨fun ⟨hSet, n, f, hf⟩ ↦ ⟨isSet_smul_iff.mp hSet, n, π⁻¹ • f, ?_⟩,
    fun ⟨hSet, n, f, hf⟩ ↦ ⟨hSet.smul π, n, π • f, ?_⟩⟩
  · simpa using hf.smul π⁻¹
  · simpa using hf.smul π

/-- A pure ZFA set `ofPure z` is finite iff `z.card < Cardinal.aleph0`. -/
@[simp, grind =] theorem isZFAFinite_ofPure_iff {z : ZFSet.{u}} :
    IsZFAFinite (ofPure (U := U) z) ↔ z.card < Cardinal.aleph0 := by
  have hcard : z.card < Cardinal.aleph0 ↔ Finite ↥z := by
    rw [← Cardinal.lift_lt_aleph0.{u, u + 1}, ← ZFSet.cardinalMk_coe_sort,
      Cardinal.mk_lt_aleph0_iff]
  rw [isZFAFinite_iff_finite, hcard]
  simp only [isSet_ofPure, true_and]
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · have : Finite {y : ZFASet.{u} U // y ∈ ofPure (U := U) z} := hfin.to_subtype
    exact Finite.of_injective
      (fun w : ↥z ↦ (⟨ofPure w.1, ofPure_mem_ofPure_iff.mpr w.2⟩ :
        {y : ZFASet.{u} U // y ∈ ofPure (U := U) z}))
      fun _ _ h ↦ Subtype.ext (ofPure_injective (congrArg Subtype.val h))
  · refine ((Set.finite_univ (α := ↥z)).image fun w : ↥z ↦ ofPure (U := U) w.1).subset
      fun y hy ↦ ?_
    obtain ⟨w, hw, rfl⟩ := mem_ofPure_iff.mp hy
    exact ⟨⟨w, hw⟩, trivial, rfl⟩

/-- `ofPure ZFSet.omega` is not ZFA-finite. -/
theorem not_isZFAFinite_omega : ¬ IsZFAFinite (ofPure (U := U) ZFSet.omega) := by
  rw [isZFAFinite_ofPure_iff, ZFSet.omega_eq_toZFSet_omega0, Ordinal.card_toZFSet,
    Ordinal.card_omega0]
  exact lt_irrefl _

/-- Union-of-supports bound for finite surjective families: if `b : ofNat n → B` is surjective
onto a set `B` and `E i` supports `zfaApp b (ofNat i)` for each `i : Fin n`, then `⋃ i, E i`
supports `B`. -/
theorem isSupportedBy_iUnion_of_surj_nat {G : Subgroup (Equiv.Perm U)} {n : ℕ}
    {B b : ZFASet.{u} U} (hB : B.IsSet) (hb : IsZFAFunc (ofNat n) B b)
    (hsurj : ∀ z ∈ B, ∃ k ∈ ofNat (U := U) n, pair k z ∈ b)
    {E : Fin n → Set U}
    (hE : ∀ i : Fin n, IsSupportedBy G (E i) (zfaApp b (ofNat i.1))) :
    IsSupportedBy G (⋃ i : Fin n, E i) B := by
  refine isSupportedBy_iff.mpr fun π hπ ↦ ?_
  have hfix : ∀ z ∈ B, ∀ σ ∈ fixSubgroup G (⋃ i : Fin n, E i), σ • z = z := by
    intro z hz σ hσ
    obtain ⟨w, hw, hwz⟩ := hsurj z hz
    obtain ⟨k, hkn, rfl⟩ := mem_ofNat_iff.mp hw
    have hzEq : zfaApp b (ofNat k) = z := zfaApp_eq_of_pair_mem hb.isZFAPartialFunc hwz
    rw [← hzEq]
    exact (hE ⟨k, hkn⟩).smul_eq (fixSubgroup_antitone G (Set.subset_iUnion E ⟨k, hkn⟩) hσ)
  refine ext_of_isSet (hB.smul π) hB fun z ↦ ?_
  rw [mem_smul_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hEq := hfix (π⁻¹ • z) hz π hπ
    rw [smul_inv_smul] at hEq
    rwa [hEq]
  · rw [hfix z hz π⁻¹ ((fixSubgroup G _).inv_mem hπ)]
    exact hz

/-- Every ZFA-finite set `B` whose members belong to `permModel G I` itself belongs to
`permModel G I`. -/
theorem IsZFAFinite.mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {B : ZFASet.{u} U} (hB : IsZFAFinite B)
    (hsub : ∀ z ∈ B, z ∈ permModel G I) : B ∈ permModel G I := by
  classical
  obtain ⟨hBSet, n, f, hf⟩ := hB
  have hmem : ∀ i : Fin n, zfaApp f (ofNat i.1) ∈ permModel G I := fun i ↦
    hsub _ (hf.isZFAFunc.zfaApp_mem (mem_ofNat_iff.mpr ⟨i.1, i.2, rfl⟩))
  let E : Fin n → Set U := fun i ↦ Classical.choose (hmem i).1
  have hEI : ∀ i : Fin n, E i ∈ I := fun i ↦ (Classical.choose_spec (hmem i).1).1
  have hESupp : ∀ i : Fin n, IsSupportedBy G (E i) (zfaApp f (ofNat i.1)) :=
    fun i ↦ (Classical.choose_spec (hmem i).1).2
  exact mem_permModel_iff.mpr
    ⟨⟨⋃ i, E i, hI.iUnion_mem hEI,
      isSupportedBy_iUnion_of_surj_nat hBSet hf.isZFAFunc (isZFABijection_iff.mp hf).2 hESupp⟩,
      hsub⟩

/-- Every finite ZFA sequence `s : ofNat n → X` into `X ∈ permModel G I` belongs to
`permModel G I`. -/
theorem IsZFAFunc.mem_permModel_of_nat {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {n : ℕ} {X s : ZFASet.{u} U} (hX : X ∈ permModel G I)
    (hs : IsZFAFunc (ofNat n) X s) : s ∈ permModel G I := by
  have hsSub := (isZFAFunc_iff.mp hs).2.1
  have hsFin : IsZFAFinite s := by
    refine ⟨hs.isSet, n, zfaFunGraph (ofNat n) (fun k ↦ pair k (zfaApp s k)),
      isZFABijection_zfaFunGraph (fun k hk ↦ hs.pair_zfaApp_mem hk)
        (fun _ _ _ _ hEq ↦ (pair_injective hEq).1) fun p hp ↦ ?_⟩
    obtain ⟨k, hk, x, _, rfl⟩ := mem_prod_iff.mp (hsSub p hp)
    exact ⟨k, hk, congrArg (pair k) ((hs.pair_mem_iff hk).mp hp)⟩
  refine hsFin.mem_permModel hI fun p hp ↦ ?_
  obtain ⟨k, hk, x, hx, rfl⟩ := mem_prod_iff.mp (hsSub p hp)
  exact pair_mem_permModel hI (((isPure_ofNat n).mem hk).mem_permModel hI)
    (mem_permModel_of_mem hX hx)

/-- Absoluteness of finiteness for `permModel G I`: an element `X ∈ permModel G I` is internally
finite in `permModel G I` if and only if `X` is internally finite in the ambient ZFA universe. -/
theorem isZFAFiniteIn_permModel_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    IsZFAFiniteIn (permModel G I) X ↔ IsZFAFinite X :=
  ⟨fun ⟨_, hSet, n, f, _, hf⟩ ↦ ⟨hSet, n, f, hf⟩,
    fun ⟨hSet, n, f, hf⟩ ↦ ⟨hX, hSet, n, f, hf.isZFAFunc.mem_permModel_of_nat hI hX, hf⟩⟩

end FiniteAbsoluteness

end ZFASet

end PaperLib.SetTheory
