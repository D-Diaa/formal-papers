module

public import PaperLib.Dynamics.Torus.KroneckerClosure

/-!
# Integer Lattice, Congruence Modulo One, Return-Time Sets, and Real One-Parameter Subgroups

This module develops foundational topological, measure-theoretic, and algebraic infrastructure for
congruence modulo the integer lattice $\mathbb{Z}^\iota \le \mathbb{R}^\iota$ and real
one-parameter subgroups of $\mathbb{R}^\iota$:

1. The integer lattice subgroup `UnitAddTorus.intLattice ι : AddSubgroup (ι → ℝ)`, defined as the
   kernel of the coordinatewise torus projection `UnitAddTorus.torusMkAddMonoidHom ι`, together
   with its discreteness for finite `ι`.
2. Membership modulo one `UnitAddTorus.MemModOne x U`, characterizing $x \in U + \mathbb{Z}^\iota$
   via the quotient projection `UnitAddTorus.torusMk`, with openness, compactness-to-closedness,
   and measurability transfer theorems for both `{x | MemModOne x U}` and `torusMk '' U`.
3. Return-time sets `UnitAddTorus.modOneReturnSet γ I U = {t ∈ I | MemModOne (γ t) U}`, with
   preimage/union identities, topological and measurable inheritance, and translation equivariance
   for additive curves `γ : ℝ →+ (ι → ℝ)`.
4. Classification of continuous additive homomorphisms `ℝ →ₜ+ (ι → ℝ)` as linear rays
   `t ↦ t • τ` via `UnitAddTorus.continuousAddMonoidHomRealPiEquiv`.
5. Concrete positive and negative benchmark witnesses on `Fin 2 → ℝ`.

## Main declarations

- `UnitAddTorus.intLattice`, `UnitAddTorus.mem_intLattice_iff`,
  `UnitAddTorus.intLattice_eq_ker_torusMkAddMonoidHom`,
  `UnitAddTorus.discreteTopology_intLattice`, `UnitAddTorus.isDiscrete_intLattice`
- `UnitAddTorus.MemModOne`, `UnitAddTorus.memModOne_iff`,
  `UnitAddTorus.memModOne_iff_exists_int_add`, `UnitAddTorus.memModOne_iff_mem_add_intLattice`,
  `UnitAddTorus.memModOne_iff_exists_sub_int`, `UnitAddTorus.setOf_memModOne_eq_preimage`,
  `UnitAddTorus.setOf_memModOne_eq_add_intLattice`, `UnitAddTorus.setOf_memModOne_eq_iUnion_int`
- `UnitAddTorus.isOpen_torusMk_image`, `UnitAddTorus.isOpen_setOf_memModOne`,
  `UnitAddTorus.isClosed_torusMk_image_of_isCompact`,
  `UnitAddTorus.isClosed_setOf_memModOne_of_isCompact`,
  `UnitAddTorus.measurableSet_setOf_memModOne`, `UnitAddTorus.measurableSet_torusMk_image`
- `UnitAddTorus.modOneReturnSet`, `UnitAddTorus.mem_modOneReturnSet_iff`,
  `UnitAddTorus.modOneReturnSet_eq_inter_preimage`,
  `UnitAddTorus.modOneReturnSet_eq_inter_preimage_add_intLattice`,
  `UnitAddTorus.modOneReturnSet_eq_iUnion_int`, `UnitAddTorus.isOpen_modOneReturnSet`,
  `UnitAddTorus.isClosed_modOneReturnSet_of_isCompact`,
  `UnitAddTorus.measurableSet_modOneReturnSet`, `UnitAddTorus.mem_modOneReturnSet_add_iff`
- `UnitAddTorus.continuousAddMonoidHom_real_pi_eq_smul`, `UnitAddTorus.linearRayHom`,
  `UnitAddTorus.continuousAddMonoidHomRealPiEquiv`

## Source correspondence

Foundational module supporting modulo-one return-time analysis and continuous real one-parameter
subgroups on $\mathbb{R}^\iota / \mathbb{Z}^\iota$.
-/

@[expose] public section

namespace UnitAddTorus

open scoped Pointwise

section IntLattice

variable {ι : Type*}

/-- The integer lattice subgroup $\mathbb{Z}^\iota \le \mathbb{R}^\iota$, defined as the kernel of
the coordinatewise torus projection `UnitAddTorus.torusMkAddMonoidHom ι`. -/
def intLattice (ι : Type*) : AddSubgroup (ι → ℝ) :=
  (torusMkAddMonoidHom ι).ker

/-- Definitional equality for `UnitAddTorus.intLattice`. -/
lemma intLattice_def (ι : Type*) : intLattice ι = (torusMkAddMonoidHom ι).ker := rfl

/-- `UnitAddTorus.intLattice ι` coincides with the kernel of `torusMkAddMonoidHom ι`. -/
theorem intLattice_eq_ker_torusMkAddMonoidHom (ι : Type*) :
    intLattice ι = (torusMkAddMonoidHom ι).ker := rfl

/-- A vector `x : ι → ℝ` belongs to `UnitAddTorus.intLattice ι` if and only if every coordinate of
`x` is an integer. -/
@[simp, grind =] lemma mem_intLattice_iff {x : ι → ℝ} :
    x ∈ intLattice ι ↔ ∃ m : ι → ℤ, x = fun i ↦ (m i : ℝ) := by
  rw [intLattice_def, AddMonoidHom.mem_ker, torusMkAddMonoidHom_apply, torusMk_eq_zero_iff]

/-- Every integer coordinate vector `m : ι → ℤ` cast to `ι → ℝ` belongs to `intLattice ι`. -/
lemma intCast_mem_intLattice (m : ι → ℤ) : (fun i : ι ↦ (m i : ℝ)) ∈ intLattice ι :=
  mem_intLattice_iff.mpr ⟨m, rfl⟩

/-- For finite `ι`, the integer lattice `UnitAddTorus.intLattice ι` carries the discrete
topology as a subspace of `ι → ℝ`. -/
theorem discreteTopology_intLattice [Finite ι] : DiscreteTopology (intLattice ι) := by
  classical
  cases nonempty_fintype ι
  let e : intLattice ι ≃ₜ (ι → AddSubgroup.zmultiples (1 : ℝ)) :=
    { toFun := fun x i ↦ ⟨x.1 i, by
        obtain ⟨m, hm⟩ := mem_intLattice_iff.mp x.2
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m i, by simp [hm]⟩⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, mem_intLattice_iff.mpr (by
        choose m hm using fun i ↦ AddSubgroup.mem_zmultiples_iff.mp (f i).2
        exact ⟨m, funext fun i ↦ by simpa using (hm i).symm⟩)⟩
      left_inv := fun x ↦ by ext i; rfl
      right_inv := fun f ↦ by ext i; rfl
      continuous_toFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun i ↦
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  exact e.isEmbedding.discreteTopology

/-- For finite `ι`, the integer lattice `(intLattice ι : Set (ι → ℝ))` is a discrete subset of
`ι → ℝ`. -/
theorem isDiscrete_intLattice [Finite ι] : IsDiscrete (intLattice ι : Set (ι → ℝ)) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  exact discreteTopology_intLattice

end IntLattice

section MemModOne

variable {ι : Type*}

/-- Congruence membership modulo $\mathbb{Z}^\iota$: `x : ι → ℝ` belongs to `U` modulo one if its
image `torusMk x` lies in `torusMk '' U`. -/
def MemModOne (x : ι → ℝ) (U : Set (ι → ℝ)) : Prop :=
  torusMk x ∈ torusMk '' U

/-- Definitional equality for `UnitAddTorus.MemModOne`. -/
lemma memModOne_def (x : ι → ℝ) (U : Set (ι → ℝ)) :
    MemModOne x U = (torusMk x ∈ torusMk '' U) := rfl

/-- Characterization of `UnitAddTorus.MemModOne x U` as `torusMk x ∈ torusMk '' U`. -/
@[simp, grind =] lemma memModOne_iff {x : ι → ℝ} {U : Set (ι → ℝ)} :
    MemModOne x U ↔ torusMk x ∈ torusMk '' U := Iff.rfl

/-- `MemModOne x U` holds if and only if `x` is the sum of some `u ∈ U` and an integer vector. -/
theorem memModOne_iff_exists_int_add {x : ι → ℝ} {U : Set (ι → ℝ)} :
    MemModOne x U ↔ ∃ u ∈ U, ∃ m : ι → ℤ, x = u + fun i ↦ (m i : ℝ) := by
  rw [memModOne_iff]
  constructor
  · rintro ⟨u, hu, hux⟩
    exact ⟨u, hu, torusMk_eq_iff.mp hux⟩
  · rintro ⟨u, hu, m, rfl⟩
    exact ⟨u, hu, torusMk_eq_iff.mpr ⟨m, rfl⟩⟩

/-- `MemModOne x U` holds if and only if `x ∈ U + (intLattice ι : Set (ι → ℝ))`. -/
theorem memModOne_iff_mem_add_intLattice {x : ι → ℝ} {U : Set (ι → ℝ)} :
    MemModOne x U ↔ x ∈ U + (intLattice ι : Set (ι → ℝ)) := by
  rw [memModOne_iff_exists_int_add, Set.mem_add]
  constructor
  · rintro ⟨u, hu, m, rfl⟩
    exact ⟨u, hu, fun i ↦ (m i : ℝ), intCast_mem_intLattice m, rfl⟩
  · rintro ⟨u, hu, z, hz, rfl⟩
    obtain ⟨m, rfl⟩ := mem_intLattice_iff.mp hz
    exact ⟨u, hu, m, rfl⟩

/-- `MemModOne x U` holds if and only if `x` shifted by some integer vector belongs to `U`. -/
theorem memModOne_iff_exists_sub_int {x : ι → ℝ} {U : Set (ι → ℝ)} :
    MemModOne x U ↔ ∃ m : ι → ℤ, (x - fun i ↦ (m i : ℝ)) ∈ U := by
  rw [memModOne_iff_exists_int_add]
  constructor
  · rintro ⟨u, hu, m, rfl⟩
    exact ⟨m, by simpa using hu⟩
  · rintro ⟨m, hm⟩
    exact ⟨x - fun i ↦ (m i : ℝ), hm, m, by simp⟩

/-- Every element of `U` lies in `U` modulo one. -/
theorem memModOne_of_mem {x : ι → ℝ} {U : Set (ι → ℝ)} (hx : x ∈ U) : MemModOne x U :=
  memModOne_iff.mpr ⟨x, hx, rfl⟩

/-- `UnitAddTorus.MemModOne` is monotone in the target set. -/
theorem MemModOne.mono {x : ι → ℝ} {U V : Set (ι → ℝ)} (hUV : U ⊆ V) (hx : MemModOne x U) :
    MemModOne x V :=
  memModOne_iff.mpr (Set.image_mono hUV (memModOne_iff.mp hx))

/-- No vector lies in the empty set modulo one. -/
lemma memModOne_empty (x : ι → ℝ) : ¬ MemModOne x (∅ : Set (ι → ℝ)) := by
  simp [memModOne_iff]

/-- Every vector lies in `Set.univ` modulo one. -/
lemma memModOne_univ (x : ι → ℝ) : MemModOne x Set.univ :=
  memModOne_of_mem (Set.mem_univ x)

/-- Membership modulo one in a union distributes as a disjunction. -/
lemma memModOne_union {x : ι → ℝ} {U V : Set (ι → ℝ)} :
    MemModOne x (U ∪ V) ↔ MemModOne x U ∨ MemModOne x V := by
  simp [memModOne_iff, Set.image_union]

/-- `MemModOne` is invariant under adding an integer coordinate vector. -/
lemma memModOne_add_intCast (x : ι → ℝ) (m : ι → ℤ) (U : Set (ι → ℝ)) :
    MemModOne (x + fun i ↦ (m i : ℝ)) U ↔ MemModOne x U := by
  simp [memModOne_iff]

/-- `MemModOne` is invariant under adding any element of `UnitAddTorus.intLattice ι`. -/
theorem memModOne_add_mem_intLattice {x z : ι → ℝ} (hz : z ∈ intLattice ι) (U : Set (ι → ℝ)) :
    MemModOne (x + z) U ↔ MemModOne x U := by
  obtain ⟨m, rfl⟩ := mem_intLattice_iff.mp hz
  exact memModOne_add_intCast x m U

/-- The set `{x | MemModOne x U}` is the preimage under `torusMk` of `torusMk '' U`. -/
theorem setOf_memModOne_eq_preimage (U : Set (ι → ℝ)) :
    {x : ι → ℝ | MemModOne x U} = torusMk ⁻¹' (torusMk '' U) :=
  rfl

/-- The set `{x | MemModOne x U}` equals the Minkowski sum `U + (intLattice ι : Set (ι → ℝ))`. -/
theorem setOf_memModOne_eq_add_intLattice (U : Set (ι → ℝ)) :
    {x : ι → ℝ | MemModOne x U} = U + (intLattice ι : Set (ι → ℝ)) := by
  ext x
  exact memModOne_iff_mem_add_intLattice

/-- The set `{x | MemModOne x U}` is the union of all integer-lattice translates of `U`. -/
theorem setOf_memModOne_eq_iUnion_int (U : Set (ι → ℝ)) :
    {x : ι → ℝ | MemModOne x U} = ⋃ m : ι → ℤ, (fun y ↦ y + fun i ↦ (m i : ℝ)) '' U := by
  ext x
  simp only [Set.mem_ofPred_eq, memModOne_iff_exists_int_add, Set.mem_iUnion, Set.mem_image]
  exact ⟨fun ⟨u, hu, m, hx⟩ ↦ ⟨m, u, hu, hx.symm⟩, fun ⟨m, u, hu, hx⟩ ↦ ⟨u, hu, m, hx.symm⟩⟩

/-- The torus image of an open set in `ι → ℝ` is open in `UnitAddTorus ι`. -/
theorem isOpen_torusMk_image {U : Set (ι → ℝ)} (hU : IsOpen U) : IsOpen (torusMk '' U) :=
  isOpenQuotientMap_torusMk.isOpenMap U hU

/-- If `U ⊆ ι → ℝ` is open, then `{x | MemModOne x U}` is open in `ι → ℝ`. -/
theorem isOpen_setOf_memModOne {U : Set (ι → ℝ)} (hU : IsOpen U) :
    IsOpen {x : ι → ℝ | MemModOne x U} :=
  (isOpen_torusMk_image hU).preimage continuous_torusMk

/-- The torus image of a compact set in `ι → ℝ` is closed in `UnitAddTorus ι`. -/
theorem isClosed_torusMk_image_of_isCompact {U : Set (ι → ℝ)} (hU : IsCompact U) :
    IsClosed (torusMk '' U) :=
  (hU.image continuous_torusMk).isClosed

/-- If `U ⊆ ι → ℝ` is compact, then `{x | MemModOne x U}` is closed in `ι → ℝ`. -/
theorem isClosed_setOf_memModOne_of_isCompact {U : Set (ι → ℝ)} (hU : IsCompact U) :
    IsClosed {x : ι → ℝ | MemModOne x U} :=
  (isClosed_torusMk_image_of_isCompact hU).preimage continuous_torusMk

/-- For finite `ι`, if `U ⊆ ι → ℝ` is measurable, then `{x | MemModOne x U}` is measurable. -/
theorem measurableSet_setOf_memModOne [Finite ι] {U : Set (ι → ℝ)} (hU : MeasurableSet U) :
    MeasurableSet {x : ι → ℝ | MemModOne x U} := by
  rw [setOf_memModOne_eq_iUnion_int]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have himg : (fun y : ι → ℝ ↦ y + fun i ↦ (m i : ℝ)) '' U =
      (fun y : ι → ℝ ↦ y - fun i ↦ (m i : ℝ)) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro hx
      exact ⟨x - fun i ↦ (m i : ℝ), hx, by simp⟩
  rw [himg]
  exact hU.preimage (measurable_id.sub measurable_const)

/-- For finite `ι`, if `U ⊆ ι → ℝ` is measurable, then its torus image `torusMk '' U` is
measurable in `UnitAddTorus ι`. -/
theorem measurableSet_torusMk_image [Finite ι] {U : Set (ι → ℝ)} (hU : MeasurableSet U) :
    MeasurableSet (torusMk '' U) := by
  let e := measurableEquivPiIoc (fun _ : ι ↦ (0 : ℝ))
  have hpre : e ⁻¹' (Subtype.val ⁻¹' {x : ι → ℝ | MemModOne x U}) = torusMk '' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, memModOne_iff]
    have hmk : torusMk (e z).1 = z := by
      change (e.symm (e z)) = z
      exact e.symm_apply_apply z
    rw [hmk]
  rw [← hpre]
  exact ((measurableSet_setOf_memModOne hU).preimage measurable_subtype_coe).preimage e.measurable

end MemModOne

section ReturnSet

variable {ι : Type*}

/-- The modulo-one return-time set of a curve `γ : ℝ → ι → ℝ` inside `I ⊆ ℝ` to a target
`U ⊆ ι → ℝ`, defined as `{t ∈ I | MemModOne (γ t) U}`. -/
def modOneReturnSet (γ : ℝ → ι → ℝ) (I : Set ℝ) (U : Set (ι → ℝ)) : Set ℝ :=
  {t ∈ I | MemModOne (γ t) U}

/-- Definitional equality for `UnitAddTorus.modOneReturnSet`. -/
lemma modOneReturnSet_def (γ : ℝ → ι → ℝ) (I : Set ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ I U = {t ∈ I | MemModOne (γ t) U} := rfl

/-- Membership characterization of `UnitAddTorus.modOneReturnSet`. -/
@[simp, grind =] lemma mem_modOneReturnSet_iff {γ : ℝ → ι → ℝ} {I : Set ℝ} {U : Set (ι → ℝ)}
    {t : ℝ} : t ∈ modOneReturnSet γ I U ↔ t ∈ I ∧ MemModOne (γ t) U := Iff.rfl

/-- `modOneReturnSet γ I U` is contained in `I`. -/
theorem modOneReturnSet_subset (γ : ℝ → ι → ℝ) (I : Set ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ I U ⊆ I :=
  fun _ ht ↦ ht.1

/-- Preimage expression for `UnitAddTorus.modOneReturnSet` via the torus projection `torusMk`. -/
theorem modOneReturnSet_eq_inter_preimage (γ : ℝ → ι → ℝ) (I : Set ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ I U = I ∩ (torusMk ∘ γ) ⁻¹' (torusMk '' U) := rfl

/-- Preimage expression for `UnitAddTorus.modOneReturnSet` via `U + intLattice ι`. -/
theorem modOneReturnSet_eq_inter_preimage_add_intLattice (γ : ℝ → ι → ℝ) (I : Set ℝ)
    (U : Set (ι → ℝ)) :
    modOneReturnSet γ I U = I ∩ γ ⁻¹' (U + (intLattice ι : Set (ι → ℝ))) := by
  ext t
  simp only [mem_modOneReturnSet_iff, Set.mem_inter_iff, Set.mem_preimage,
    memModOne_iff_mem_add_intLattice]

/-- Decomposition of `UnitAddTorus.modOneReturnSet` as a union over integer lattice shifts. -/
theorem modOneReturnSet_eq_iUnion_int (γ : ℝ → ι → ℝ) (I : Set ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ I U = ⋃ m : ι → ℤ, {t ∈ I | (γ t - fun i ↦ (m i : ℝ)) ∈ U} := by
  ext t
  simp only [mem_modOneReturnSet_iff, memModOne_iff_exists_sub_int, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_and_left]

/-- `UnitAddTorus.modOneReturnSet` is monotone in both the time set `I` and the target set `U`. -/
theorem modOneReturnSet_mono {γ : ℝ → ι → ℝ} {I J : Set ℝ} {U V : Set (ι → ℝ)}
    (hIJ : I ⊆ J) (hUV : U ⊆ V) : modOneReturnSet γ I U ⊆ modOneReturnSet γ J V :=
  fun _ ⟨htI, htU⟩ ↦ ⟨hIJ htI, htU.mono hUV⟩

/-- The return-time set over the empty time set is empty. -/
@[simp] lemma modOneReturnSet_empty_left (γ : ℝ → ι → ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ ∅ U = ∅ := by
  ext t
  simp

/-- The return-time set to the empty target set is empty. -/
@[simp] lemma modOneReturnSet_empty_right (γ : ℝ → ι → ℝ) (I : Set ℝ) :
    modOneReturnSet γ I ∅ = ∅ := by
  ext t
  simp

/-- The return-time set to `Set.univ` equals the ambient time set `I`. -/
@[simp] lemma modOneReturnSet_univ_right (γ : ℝ → ι → ℝ) (I : Set ℝ) :
    modOneReturnSet γ I Set.univ = I := by
  ext t
  simp

/-- `modOneReturnSet` distributes over unions in the time set `I`. -/
theorem modOneReturnSet_union_left (γ : ℝ → ι → ℝ) (I J : Set ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ (I ∪ J) U = modOneReturnSet γ I U ∪ modOneReturnSet γ J U := by
  ext t
  simp [or_and_right]

/-- `modOneReturnSet` distributes over unions in the target set `U`. -/
theorem modOneReturnSet_union_right (γ : ℝ → ι → ℝ) (I : Set ℝ) (U V : Set (ι → ℝ)) :
    modOneReturnSet γ I (U ∪ V) = modOneReturnSet γ I U ∪ modOneReturnSet γ I V := by
  ext t
  simp only [mem_modOneReturnSet_iff, memModOne_union, Set.mem_union, and_or_left]

/-- `modOneReturnSet` distributes over intersections in the time set `I`. -/
theorem modOneReturnSet_inter_left (γ : ℝ → ι → ℝ) (I J : Set ℝ) (U : Set (ι → ℝ)) :
    modOneReturnSet γ (I ∩ J) U = modOneReturnSet γ I U ∩ modOneReturnSet γ J U := by
  ext t
  simp only [mem_modOneReturnSet_iff, Set.mem_inter_iff]
  tauto

/-- For a continuous curve `γ`, an open time set `I`, and an open target `U`,
`modOneReturnSet γ I U` is open in `ℝ`. -/
theorem isOpen_modOneReturnSet {γ : ℝ → ι → ℝ} {I : Set ℝ} {U : Set (ι → ℝ)}
    (hγ : Continuous γ) (hI : IsOpen I) (hU : IsOpen U) : IsOpen (modOneReturnSet γ I U) := by
  rw [modOneReturnSet_eq_inter_preimage]
  exact hI.inter ((isOpen_torusMk_image hU).preimage (continuous_torusMk.comp hγ))

/-- For a continuous curve `γ`, a closed time set `I`, and a compact target `U`,
`modOneReturnSet γ I U` is closed in `ℝ`. -/
theorem isClosed_modOneReturnSet_of_isCompact {γ : ℝ → ι → ℝ} {I : Set ℝ} {U : Set (ι → ℝ)}
    (hγ : Continuous γ) (hI : IsClosed I) (hU : IsCompact U) :
    IsClosed (modOneReturnSet γ I U) := by
  rw [modOneReturnSet_eq_inter_preimage]
  exact hI.inter ((isClosed_torusMk_image_of_isCompact hU).preimage (continuous_torusMk.comp hγ))

/-- For finite `ι`, a measurable curve `γ`, a measurable time set `I`, and a measurable target `U`,
`modOneReturnSet γ I U` is measurable in `ℝ`. -/
theorem measurableSet_modOneReturnSet [Finite ι] {γ : ℝ → ι → ℝ} {I : Set ℝ} {U : Set (ι → ℝ)}
    (hγ : Measurable γ) (hI : MeasurableSet I) (hU : MeasurableSet U) :
    MeasurableSet (modOneReturnSet γ I U) := by
  have hpre : modOneReturnSet γ I U = I ∩ γ ⁻¹' {x : ι → ℝ | MemModOne x U} := rfl
  rw [hpre]
  exact hI.inter ((measurableSet_setOf_memModOne hU).preimage hγ)

/-- Translation equivariance of `UnitAddTorus.modOneReturnSet` for an additive homomorphism
`γ : ℝ →+ (ι → ℝ)`. -/
theorem mem_modOneReturnSet_add_iff (γ : ℝ →+ (ι → ℝ)) (I : Set ℝ) (U : Set (ι → ℝ)) (s t : ℝ) :
    s + t ∈ modOneReturnSet γ ((s + ·) '' I) U ↔
      t ∈ modOneReturnSet γ I ((fun x ↦ x + γ s) ⁻¹' U) := by
  simp only [mem_modOneReturnSet_iff, Set.mem_image, add_right_inj, exists_eq_right,
    memModOne_iff_exists_sub_int, Set.mem_preimage, map_add]
  refine and_congr_right fun _ ↦ exists_congr fun m ↦ ?_
  have heq : γ s + γ t - (fun i ↦ (m i : ℝ)) = (γ t - fun i ↦ (m i : ℝ)) + γ s := by
    ext i
    simp [add_sub_assoc, add_comm]
  rw [heq]

end ReturnSet

section OneParameterSubgroups

variable {ι : Type*}

/-- Every continuous additive homomorphism `γ : ℝ →ₜ+ (ι → ℝ)` is real-linear and therefore given
by scalar multiplication `γ t = t • γ 1`. -/
theorem continuousAddMonoidHom_real_pi_eq_smul (γ : ℝ →ₜ+ (ι → ℝ)) (t : ℝ) :
    γ t = t • γ 1 := by
  let L : ℝ →L[ℝ] (ι → ℝ) := γ.toAddMonoidHom.toRealLinearMap γ.continuous_toFun
  have hmap : L (t • (1 : ℝ)) = t • L 1 := L.map_smul t 1
  simpa [L] using hmap

/-- The continuous one-parameter subgroup `t ↦ t • τ` in `ℝ →ₜ+ (ι → ℝ)` determined by a velocity
vector `τ : ι → ℝ`. -/
def linearRayHom (τ : ι → ℝ) : ℝ →ₜ+ (ι → ℝ) where
  toFun t := t • τ
  map_zero' := zero_smul ℝ τ
  map_add' s t := add_smul s t τ
  continuous_toFun := continuous_id.smul continuous_const

/-- Definitional evaluation formula for `UnitAddTorus.linearRayHom`. -/
lemma linearRayHom_def (τ : ι → ℝ) : ⇑(linearRayHom τ) = fun t : ℝ ↦ t • τ := rfl

/-- Pointwise evaluation of `UnitAddTorus.linearRayHom τ` at `t : ℝ`. -/
@[simp, grind =] lemma linearRayHom_apply (τ : ι → ℝ) (t : ℝ) : linearRayHom τ t = t • τ := rfl

/-- Classification of continuous real one-parameter subgroups of `ι → ℝ`: evaluation at `1` gives a
bijection `(ℝ →ₜ+ (ι → ℝ)) ≃ (ι → ℝ)` with inverse `UnitAddTorus.linearRayHom`. -/
def continuousAddMonoidHomRealPiEquiv (ι : Type*) : (ℝ →ₜ+ (ι → ℝ)) ≃ (ι → ℝ) where
  toFun γ := γ 1
  invFun := linearRayHom
  left_inv γ := by
    ext t i
    exact congr_fun (continuousAddMonoidHom_real_pi_eq_smul γ t).symm i
  right_inv τ := one_smul ℝ τ

/-- Forward evaluation of `UnitAddTorus.continuousAddMonoidHomRealPiEquiv`. -/
@[simp] lemma continuousAddMonoidHomRealPiEquiv_apply (γ : ℝ →ₜ+ (ι → ℝ)) :
    continuousAddMonoidHomRealPiEquiv ι γ = γ 1 := rfl

/-- Inverse evaluation of `UnitAddTorus.continuousAddMonoidHomRealPiEquiv`. -/
@[simp] lemma continuousAddMonoidHomRealPiEquiv_symm_apply (τ : ι → ℝ) :
    (continuousAddMonoidHomRealPiEquiv ι).symm τ = linearRayHom τ := rfl

end OneParameterSubgroups

section Benchmarks

/-- Positive benchmark witness for `UnitAddTorus.intLattice` on `Fin 2 → ℝ`: `![2, -1]` lies in
`intLattice (Fin 2)`. -/
theorem vec_int_mem_intLattice_fin_two : (![2, -1] : Fin 2 → ℝ) ∈ intLattice (Fin 2) := by
  refine mem_intLattice_iff.mpr ⟨![2, -1], ?_⟩
  ext i
  fin_cases i <;> simp

/-- Negative benchmark witness for `UnitAddTorus.intLattice` on `Fin 2 → ℝ`: `![3 / 2, -1 / 2]`
does not lie in `intLattice (Fin 2)`. -/
theorem vec_half_notMem_intLattice_fin_two :
    (![3 / 2, -1 / 2] : Fin 2 → ℝ) ∉ intLattice (Fin 2) := by
  intro h
  obtain ⟨m, hm⟩ := mem_intLattice_iff.mp h
  have h0 : (3 / 2 : ℝ) = (m 0 : ℝ) := congr_fun hm 0
  have h2m : (2 * m 0 : ℤ) = 3 :=
    Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

/-- Positive benchmark witness for `UnitAddTorus.MemModOne` on `Fin 2 → ℝ`: `![3 / 2, -1 / 2]`
lies in `(0, 1)²` modulo one. -/
theorem memModOne_half_openUnitBox_fin_two :
    MemModOne (![3 / 2, -1 / 2] : Fin 2 → ℝ)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
  refine memModOne_iff_exists_sub_int.mpr ⟨![1, -1], ?_⟩
  intro i _
  fin_cases i <;> norm_num

/-- Negative benchmark witness for `UnitAddTorus.MemModOne` on `Fin 2 → ℝ`: `![1, 0]` does not lie
in `(0, 1)²` modulo one. -/
theorem not_memModOne_int_openUnitBox_fin_two :
    ¬ MemModOne (![1, 0] : Fin 2 → ℝ) (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨m, hm⟩ := memModOne_iff_exists_sub_int.mp h
  have h0 := hm 0 (Set.mem_univ 0)
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Set.mem_Ioo] at h0
  have hlt1 : m 0 < 1 := by exact_mod_cast (by linarith : (m 0 : ℝ) < (1 : ℝ))
  have hgt0 : (0 : ℤ) < m 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (m 0 : ℝ))
  omega

/-- Positive benchmark witness for `UnitAddTorus.modOneReturnSet` on `Fin 2 → ℝ`: the linear ray
`t ↦ t • ![3, -1]` hits `(0, 1)²` modulo one at `t = 1 / 2 ∈ (0, 2)`. -/
theorem half_mem_modOneReturnSet_fin_two :
    (1 / 2 : ℝ) ∈ modOneReturnSet (linearRayHom (![3, -1] : Fin 2 → ℝ)) (Set.Ioo (0 : ℝ) 2)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
  refine ⟨by norm_num, ?_⟩
  have hval : linearRayHom (![3, -1] : Fin 2 → ℝ) (1 / 2) = ![3 / 2, -1 / 2] := by
    ext i
    fin_cases i <;> norm_num
  rw [hval]
  exact memModOne_half_openUnitBox_fin_two

/-- Negative benchmark witness for `UnitAddTorus.modOneReturnSet` on `Fin 2 → ℝ`: the linear ray
`t ↦ t • ![1, 0]` does not hit `(0, 1)²` modulo one at `t = 1 ∈ (0, 2)`. -/
theorem one_notMem_modOneReturnSet_fin_two :
    (1 : ℝ) ∉ modOneReturnSet (linearRayHom (![1, 0] : Fin 2 → ℝ)) (Set.Ioo (0 : ℝ) 2)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
  intro h
  have hval : linearRayHom (![1, 0] : Fin 2 → ℝ) 1 = ![1, 0] := by
    ext i
    fin_cases i <;> norm_num
  exact not_memModOne_int_openUnitBox_fin_two (hval ▸ h.2)

end Benchmarks

end UnitAddTorus
