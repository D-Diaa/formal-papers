module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.GroupTheory.FrobeniusKernel
public import TauCeti.GroupTheory.GroupAction.Effective

import Mathlib.Tactic.Positivity

/-!
# Action Derangements, Fixed-Point Level Sets, Jordan's Theorem, and Frobenius Actions

For a group (or scalar) action of `G` on a set `Ω`, the module
`PaperLib.GroupTheory.Perm.Suborbit.Derangement` develops the theory of action derangements,
fixed-point level sets, derangement proportions, Burnside fixed-point census identities, Jordan's
1872 derangement theorem (together with its intransitive hypothesis-sharpness counterexample), and
Frobenius permutation actions bridged directly to `TauCeti`'s malnormal subgroups
(`TauCeti.IsTISubgroup`), Frobenius complements (`TauCeti.IsFrobeniusComplement`), and Frobenius
kernels (`TauCeti.frobeniusKernel`), all proved under standard Lean axioms.

## Main definitions

- `PaperLib.MulAction.IsDerangement`, `PaperLib.MulAction.derangementSet`,
  `PaperLib.MulAction.fixedCountSet`, `PaperLib.MulAction.stabilizerFixedOneSet`: action
  derangements, fixed-point level sets
  $F_i(G, \Omega) = \{g \in G \mid |\mathrm{Fix}_\Omega(g)| = i\}$, and single-fixed-point
  stabilizer slices $F_1(G_\omega) = \{g \in G \mid \mathrm{Fix}_\Omega(g) = \{\omega\}\}$.
- `PaperLib.MulAction.derangementProportion`, `PaperLib.MulAction.realDerangementProportion`:
  rational and real derangement proportions $|D(G, \Omega)| / |G|$.
- `PaperLib.MulAction.kleinIntransitiveSubgroup`: the faithful Klein four-subgroup of
  `Equiv.Perm (Fin 6)` acting with three orbits and no global fixed points yet zero derangements.
- `PaperLib.MulAction.IsFrobeniusAction`: Frobenius permutation action predicate.

## Main results

- `PaperLib.MulAction.isDerangement_perm_iff_mem_derangements`,
  `PaperLib.MulAction.isDerangement_subgroup_perm_iff`,
  `PaperLib.MulAction.iUnion_stabilizerFixedOneSet_eq_fixedCountSet_one`,
  `PaperLib.MulAction.ncard_fixedCountSet_one_eq_natCard_mul_stabilizerFixedOneSet`: bridges to
  `derangements` on `Equiv.Perm Ω` and its subgroups, disjoint union decomposition
  $F_1(G, \Omega) = \bigsqcup_{\omega \in \Omega} F_1(G_\omega)$, and transitive cardinality
  formulas.
- `PaperLib.MulAction.derangementProportion_congr`,
  `PaperLib.MulAction.derangementProportion_eq_of_surjective`,
  `PaperLib.MulAction.derangementProportion_quotient_fixingSubgroup_univ`,
  `PaperLib.MulAction.derangementProportion_quotient_ker_toPermHom`: bounds on derangement
  proportions and invariance under equivariant bijections, surjective homomorphisms, and quotients
  by `fixingSubgroup G (Set.univ : Set Ω)` and `(MulAction.toPermHom G Ω).ker`.
- `PaperLib.MulAction.natCard_eq_sum_ncard_fixedCountSet`,
  `PaperLib.MulAction.sum_mul_ncard_fixedCountSet_eq_orbits_mul_natCard`,
  `PaperLib.MulAction.natCard_eq_sum_mul_ncard_fixedCountSet`,
  `PaperLib.MulAction.ncard_derangementSet_eq_sum_sub_one_mul`: level-set census identities and the
  transitive subtraction identity
  $|D(G, \Omega)| = \sum_{i = 1}^{|\Omega|} (i - 1) |F_i(G, \Omega)|$.
- `PaperLib.MulAction.natCard_sub_one_le_ncard_derangementSet`,
  `PaperLib.MulAction.exists_isDerangement`, `PaperLib.MulAction.derangementProportion_pos`,
  `PaperLib.MulAction.derangementSet_kleinIntransitiveSubgroup_eq_empty`: Jordan's theorem for
  transitive actions on finite sets with at least two points (without faithfulness) and its
  intransitive sharpness counterexample.
- `PaperLib.MulAction.isTISubgroup_stabilizer_iff`,
  `PaperLib.MulAction.isTISubgroup_stabilizer_iff_ncard_fixedBy_le_one`,
  `PaperLib.MulAction.isFrobeniusAction_iff_isFrobeniusComplement_stabilizer`,
  `PaperLib.MulAction.IsFrobeniusAction.insert_one_derangementSet_eq_frobeniusKernel`,
  `PaperLib.MulAction.isFrobeniusAction_quotient_of_isFrobeniusComplement`,
  `PaperLib.MulAction.isFrobeniusAction_iff_fixedCountSet_partition`: equivalence of
  `PaperLib.MulAction.IsFrobeniusAction` with `TauCeti.IsFrobeniusComplement`, identification of
  $\{1\} \cup D(G, \Omega)$ with `TauCeti.frobeniusKernel`, fixed-point level-set partition
  criterion, and concrete witnesses on `Fin 2`, `Fin 3`, and `Fin 4`.

## References

- C. Jordan, *Théorèmes sur les groupes de substitutions*, Math. Ann. (1872),
  doi:10.1007/bf01442913.
- P. J. Cameron and A. M. Cohen, *On the number of fixed point free elements in a permutation
  group*, Discrete Math. (1992), doi:10.1016/0012-365x(92)90540-v.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer, 1996,
  doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN `978-0-12-749650-4`.
-/

public section

namespace PaperLib.MulAction

open Function
open _root_.MulAction
open scoped Pointwise

/-! ### 1. Action Derangements and Fixed-Point Level Sets -/

section IsDerangement

/-- An element `g : G` is a derangement in its action on `Ω` if it fixes no point of `Ω`. -/
@[expose]
def IsDerangement (Ω : Type*) {G : Type*} [SMul G Ω] (g : G) : Prop :=
  ∀ ω : Ω, g • ω ≠ ω

/-- Definitional characterization of `PaperLib.MulAction.IsDerangement`. -/
theorem isDerangement_def (Ω : Type*) {G : Type*} [SMul G Ω] (g : G) :
    IsDerangement Ω g ↔ ∀ ω : Ω, g • ω ≠ ω := Iff.rfl

/-- An element of a monoid acting on `Ω` is a derangement if and only if its fixed-point set is
empty. -/
@[grind =]
theorem isDerangement_iff_fixedBy_eq_empty {G Ω : Type*} [Monoid G] [MulAction G Ω] {g : G} :
    IsDerangement Ω g ↔ fixedBy Ω g = ∅ := by
  simp [isDerangement_def, Set.eq_empty_iff_forall_notMem]

/-- On a finite set `Ω`, an element `g` is a derangement if and only if `fixedBy Ω g` has `ncard`
equal to `0`. -/
theorem isDerangement_ncard_iff {G Ω : Type*} [Monoid G] [MulAction G Ω] [Finite Ω] {g : G} :
    IsDerangement Ω g ↔ (fixedBy Ω g).ncard = 0 := by
  rw [isDerangement_iff_fixedBy_eq_empty, Set.ncard_eq_zero]

@[simp]
theorem not_isDerangement_one {G Ω : Type*} [Monoid G] [MulAction G Ω] [Nonempty Ω] :
    ¬ IsDerangement Ω (1 : G) := fun h ↦
  let ⟨ω⟩ := ‹Nonempty Ω›; h ω (one_smul G ω)

@[simp, grind =]
theorem isDerangement_inv_iff {G Ω : Type*} [Group G] [MulAction G Ω] {g : G} :
    IsDerangement Ω g⁻¹ ↔ IsDerangement Ω g := by
  rw [isDerangement_iff_fixedBy_eq_empty, isDerangement_iff_fixedBy_eq_empty, fixedBy_inv]

/-- Being a derangement on `Ω` is invariant under conjugation in `G`. -/
@[simp, grind =]
theorem isDerangement_conj_iff {G Ω : Type*} [Group G] [MulAction G Ω] (h g : G) :
    IsDerangement Ω (h * g * h⁻¹) ↔ IsDerangement Ω g := by
  rw [isDerangement_iff_fixedBy_eq_empty, isDerangement_iff_fixedBy_eq_empty, ← smul_fixedBy,
    Set.smul_set_eq_empty]

/-- A permutation `g : Equiv.Perm Ω` is an action derangement on `Ω` if and only if it belongs to
`derangements Ω`. -/
theorem isDerangement_perm_iff_mem_derangements {Ω : Type*} {g : Equiv.Perm Ω} :
    IsDerangement Ω g ↔ g ∈ derangements Ω := by
  simp [isDerangement_def, mem_derangements_iff_fixedPoints_eq_empty,
    Set.eq_empty_iff_forall_notMem, Function.IsFixedPt]

/-- An element `g` of a permutation subgroup `H : Subgroup (Equiv.Perm Ω)` is a derangement on `Ω`
if and only if its underlying permutation lies in `derangements Ω`. -/
theorem isDerangement_subgroup_perm_iff {Ω : Type*} {H : Subgroup (Equiv.Perm Ω)} {g : H} :
    IsDerangement Ω g ↔ (g : Equiv.Perm Ω) ∈ derangements Ω :=
  isDerangement_perm_iff_mem_derangements

/-- Equivalence of `PaperLib.MulAction.IsDerangement` along a bijection intertwining two scalar
actions. -/
theorem isDerangement_congr {G H Ω Ω' : Type*} [SMul G Ω] [SMul H Ω'] {g : G} {h : H}
    (e : Ω ≃ Ω') (he : ∀ ω : Ω, e (g • ω) = h • e ω) :
    IsDerangement Ω g ↔ IsDerangement Ω' h := by
  simp only [isDerangement_def]
  refine ⟨fun hg ω' hω' ↦ hg (e.symm ω') (e.injective ?_), fun hh ω hω ↦ hh (e ω) ?_⟩
  · rw [he, e.apply_symm_apply, hω']
  · rw [← he, hω]

/-- The subset `D(G, Ω) ⊆ G` consisting of all elements acting without fixed points on `Ω`. -/
def derangementSet (G Ω : Type*) [SMul G Ω] : Set G := {g : G | IsDerangement Ω g}

/-- Definitional unfolding of `PaperLib.MulAction.derangementSet`. -/
theorem derangementSet_def (G Ω : Type*) [SMul G Ω] :
    derangementSet G Ω = {g : G | IsDerangement Ω g} := by rfl

@[simp, grind =]
theorem mem_derangementSet_iff {G Ω : Type*} [SMul G Ω] {g : G} :
    g ∈ derangementSet G Ω ↔ IsDerangement Ω g := Iff.rfl

/-- For the tautological action of `Equiv.Perm Ω` on `Ω`, `derangementSet (Equiv.Perm Ω) Ω`
coincides with `derangements Ω`. -/
theorem derangementSet_perm_eq (Ω : Type*) :
    derangementSet (Equiv.Perm Ω) Ω = derangements Ω :=
  Set.ext fun _ ↦ isDerangement_perm_iff_mem_derangements

end IsDerangement

section LevelSets

/-- The fixed-point level set `F_i(G, Ω) = {g ∈ G | |Fix_Ω(g)| = i}` of elements fixing `ncard`-`i`
points of `Ω`. -/
def fixedCountSet (G Ω : Type*) [Monoid G] [MulAction G Ω] (i : ℕ) : Set G :=
  {g : G | (fixedBy Ω g).ncard = i}

/-- Definitional unfolding of `PaperLib.MulAction.fixedCountSet`. -/
theorem fixedCountSet_def (G Ω : Type*) [Monoid G] [MulAction G Ω] (i : ℕ) :
    fixedCountSet G Ω i = {g : G | (fixedBy Ω g).ncard = i} := by rfl

@[simp, grind =]
theorem mem_fixedCountSet_iff {G Ω : Type*} [Monoid G] [MulAction G Ω] {i : ℕ} {g : G} :
    g ∈ fixedCountSet G Ω i ↔ (fixedBy Ω g).ncard = i := Iff.rfl

@[simp]
theorem fixedCountSet_zero_eq_derangementSet (G Ω : Type*) [Monoid G] [MulAction G Ω] [Finite Ω] :
    fixedCountSet G Ω 0 = derangementSet G Ω := by ext g; simp [isDerangement_ncard_iff]

/-- Distinct fixed-point level sets `fixedCountSet G Ω i` are pairwise disjoint. -/
theorem pairwiseDisjoint_fixedCountSet (G Ω : Type*) [Monoid G] [MulAction G Ω] :
    Set.PairwiseDisjoint Set.univ (fixedCountSet G Ω) :=
  fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hgi hgj ↦
    hij ((mem_fixedCountSet_iff.mp hgi).symm.trans (mem_fixedCountSet_iff.mp hgj))

/-- On a finite set `Ω`, every fixed-point level set of index strictly exceeding `Nat.card Ω` is
empty. -/
theorem fixedCountSet_eq_empty_of_gt {G Ω : Type*} [Monoid G] [MulAction G Ω] [Finite Ω] {i : ℕ}
    (hi : Nat.card Ω < i) : fixedCountSet G Ω i = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦
    (mem_fixedCountSet_iff.mp hg ▸ Set.ncard_le_card (fixedBy Ω g)).not_gt hi

/-- The identity element lies in the top fixed-point level set `fixedCountSet G Ω (Nat.card Ω)`. -/
theorem one_mem_fixedCountSet_natCard (G Ω : Type*) [Monoid G] [MulAction G Ω] :
    (1 : G) ∈ fixedCountSet G Ω (Nat.card Ω) := by simp

/-- For a faithful action on a finite set `Ω`, the top level set `fixedCountSet G Ω (Nat.card Ω)`
consists solely of the identity element. -/
theorem fixedCountSet_natCard_eq_singleton_one (G Ω : Type*) [Monoid G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Finite Ω] :
    fixedCountSet G Ω (Nat.card Ω) = {1} := by
  ext g
  simp only [mem_fixedCountSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ?_, fun h ↦ by simp [h]⟩
  have huniv : fixedBy Ω g = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hg]) (Set.toFinite _)
  exact fixedBy_eq_univ_iff_eq_one.mp huniv

/-- For a faithful action on a finite set `Ω`, the top level set `fixedCountSet G Ω (Nat.card Ω)`
has cardinality `1`. -/
theorem ncard_fixedCountSet_natCard_eq_one (G Ω : Type*) [Monoid G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Finite Ω] :
    (fixedCountSet G Ω (Nat.card Ω)).ncard = 1 := by
  rw [fixedCountSet_natCard_eq_singleton_one, Set.ncard_singleton]

end LevelSets

section StabilizerFixedOne

/-- The single-fixed-point slice `F_1(G_ω) = {g ∈ G | Fix_Ω(g) = {ω}}` of elements fixing `ω` and
moving every other point of `Ω`. -/
def stabilizerFixedOneSet (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (ω : Ω) : Set G :=
  {g : G | fixedBy Ω g = {ω}}

/-- Definitional unfolding of `PaperLib.MulAction.stabilizerFixedOneSet`. -/
theorem stabilizerFixedOneSet_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (ω : Ω) :
    stabilizerFixedOneSet G ω = {g : G | fixedBy Ω g = {ω}} := by rfl

@[simp, grind =]
theorem mem_stabilizerFixedOneSet_iff {G Ω : Type*} [Group G] [MulAction G Ω] {ω : Ω} {g : G} :
    g ∈ stabilizerFixedOneSet G ω ↔ fixedBy Ω g = {ω} := Iff.rfl

/-- The slice `stabilizerFixedOneSet G ω` is the intersection of `fixedCountSet G Ω 1` with the
point stabilizer `stabilizer G ω`. -/
theorem stabilizerFixedOneSet_eq_fixedCountSet_one_inter_stabilizer (G : Type*) {Ω : Type*}
    [Group G] [MulAction G Ω] (ω : Ω) :
    stabilizerFixedOneSet G ω = fixedCountSet G Ω 1 ∩ (stabilizer G ω : Set G) := by
  ext g
  simp only [mem_stabilizerFixedOneSet_iff, Set.mem_inter_iff, mem_fixedCountSet_iff,
    Set.ncard_eq_one, SetLike.mem_coe, mem_stabilizer_iff]
  refine ⟨fun hg ↦ ⟨⟨ω, hg⟩, mem_fixedBy.mp (hg ▸ Set.mem_singleton ω)⟩, fun ⟨⟨a, ha⟩, hω⟩ ↦ ?_⟩
  exact (Set.mem_singleton_iff.mp (ha ▸ mem_fixedBy.mpr hω)) ▸ ha

/-- Single-fixed-point slices at distinct points of `Ω` are disjoint. -/
theorem pairwiseDisjoint_stabilizerFixedOneSet (G : Type*) {Ω : Type*}
    [Group G] [MulAction G Ω] :
    Pairwise (Disjoint on (stabilizerFixedOneSet G (Ω := Ω))) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ hα hβ ↦
    hne (Set.singleton_eq_singleton_iff.mp
      ((mem_stabilizerFixedOneSet_iff.mp hα).symm.trans (mem_stabilizerFixedOneSet_iff.mp hβ)))

/-- The level set `fixedCountSet G Ω 1` is the union of `stabilizerFixedOneSet G ω` over all
`ω : Ω`. -/
theorem iUnion_stabilizerFixedOneSet_eq_fixedCountSet_one (G Ω : Type*)
    [Group G] [MulAction G Ω] :
    (⋃ ω : Ω, stabilizerFixedOneSet G ω) = fixedCountSet G Ω 1 := by
  ext g; simp [mem_stabilizerFixedOneSet_iff, mem_fixedCountSet_iff, Set.ncard_eq_one]

/-- Conjugation by `g` maps `stabilizerFixedOneSet G α` onto `stabilizerFixedOneSet G (g • α)`. -/
theorem conj_mem_stabilizerFixedOneSet_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    (g x : G) (α : Ω) :
    g * x * g⁻¹ ∈ stabilizerFixedOneSet G (g • α) ↔ x ∈ stabilizerFixedOneSet G α := by
  rw [mem_stabilizerFixedOneSet_iff, mem_stabilizerFixedOneSet_iff, ← smul_fixedBy,
    ← Set.smul_set_singleton]
  exact ⟨fun h ↦ by simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) h, congrArg (g • ·)⟩

/-- Single-fixed-point slices along a `G`-orbit have equal `Set.ncard`. -/
theorem ncard_stabilizerFixedOneSet_smul {G Ω : Type*} [Group G] [MulAction G Ω]
    (g : G) (α : Ω) :
    (stabilizerFixedOneSet G (g • α)).ncard = (stabilizerFixedOneSet G α).ncard := by
  have himg : (MulAut.conj g) '' stabilizerFixedOneSet G α = stabilizerFixedOneSet G (g • α) := by
    ext y; simp only [Set.mem_image, MulAut.conj_apply]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (conj_mem_stabilizerFixedOneSet_iff g x α).mpr hx,
      fun hy ↦ ⟨g⁻¹ * y * g, (conj_mem_stabilizerFixedOneSet_iff g _ α).mp ?_, by group⟩⟩
    have hc : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
    rwa [hc]
  rw [← himg, Set.ncard_image_of_injective _ (MulAut.conj g).injective]

/-- For finite `G` and `Ω`, the cardinality of `fixedCountSet G Ω 1` is the sum of the
cardinalities of `stabilizerFixedOneSet G ω` over `ω : Ω`. -/
theorem ncard_fixedCountSet_one_eq_sum_stabilizerFixedOneSet (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Fintype Ω] :
    (fixedCountSet G Ω 1).ncard = ∑ ω : Ω, (stabilizerFixedOneSet G ω).ncard := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [← iUnion_stabilizerFixedOneSet_eq_fixedCountSet_one, Set.ncard_eq_toFinset_card']
  have hbi : (⋃ ω : Ω, stabilizerFixedOneSet G ω).toFinset =
      Finset.univ.biUnion fun ω : Ω ↦ (stabilizerFixedOneSet G ω).toFinset := by ext g; simp
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun ω _ ↦ (Set.ncard_eq_toFinset_card' _).symm
  · exact fun α _ β _ hne ↦ Finset.disjoint_left.mpr fun g hα hβ ↦
      Set.disjoint_left.mp (pairwiseDisjoint_stabilizerFixedOneSet G hne)
        (Set.mem_toFinset.mp hα) (Set.mem_toFinset.mp hβ)

/-- For a transitive action of a finite group `G` on a finite set `Ω`,
`|F_1(G, Ω)| = |Ω| · |F_1(G_α)|` for any basepoint `α : Ω`. -/
theorem ncard_fixedCountSet_one_eq_natCard_mul_stabilizerFixedOneSet (G : Type*) {Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [IsPretransitive G Ω] (α : Ω) :
    (fixedCountSet G Ω 1).ncard = Nat.card Ω * (stabilizerFixedOneSet G α).ncard := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [ncard_fixedCountSet_one_eq_sum_stabilizerFixedOneSet]
  have hconst : ∀ ω : Ω, (stabilizerFixedOneSet G ω).ncard = (stabilizerFixedOneSet G α).ncard :=
    fun ω ↦ let ⟨g, hg⟩ := exists_smul_eq G α ω; hg ▸ ncard_stabilizerFixedOneSet_smul g α
  simp [hconst, Nat.card_eq_fintype_card]

/-- Any two-point stabilizer `stabilizer G α ⊓ stabilizer G β` with `β ≠ α` is disjoint from
`stabilizerFixedOneSet G α`. -/
theorem disjoint_inf_stabilizer_stabilizerFixedOneSet {G Ω : Type*} [Group G] [MulAction G Ω]
    {α β : Ω} (hβα : β ≠ α) :
    Disjoint ((stabilizer G α ⊓ stabilizer G β : Subgroup G) : Set G)
      (stabilizerFixedOneSet G α) :=
  Set.disjoint_left.mpr fun _ hinf hfix ↦
    hβα (Set.mem_singleton_iff.mp
      ((mem_stabilizerFixedOneSet_iff.mp hfix) ▸ mem_fixedBy.mpr hinf.2))

/-- Every element fixing `α` alone lies in the set difference `G_α \ (G_α ⊓ G_β)` for `β ≠ α`. -/
theorem stabilizerFixedOneSet_subset_sdiff_inf_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω]
    {α β : Ω} (hβα : β ≠ α) :
    stabilizerFixedOneSet G α ⊆
      (stabilizer G α : Set G) \ (stabilizer G α ⊓ stabilizer G β : Subgroup G) :=
  fun _ hg ↦ ⟨mem_fixedBy.mp ((mem_stabilizerFixedOneSet_iff.mp hg) ▸ Set.mem_singleton α),
    Set.disjoint_right.mp (disjoint_inf_stabilizer_stabilizerFixedOneSet hβα) hg⟩

end StabilizerFixedOne

/-! ### 2. Derangement Proportion, Census Identities, and Jordan's Theorem -/

section DerangementProportion

/-- The rational proportion `|D(G, Ω)| / |G|` of derangements of `G` on `Ω`. -/
noncomputable def derangementProportion (G Ω : Type*) [SMul G Ω] : ℚ :=
  (Nat.card (derangementSet G Ω) : ℚ) / (Nat.card G : ℚ)

/-- The real proportion `|D(G, Ω)| / |G|` of derangements of `G` on `Ω`. -/
noncomputable def realDerangementProportion (G Ω : Type*) [SMul G Ω] : ℝ :=
  (Nat.card (derangementSet G Ω) : ℝ) / (Nat.card G : ℝ)

/-- Definitional unfolding of `PaperLib.MulAction.derangementProportion`. -/
theorem derangementProportion_def (G Ω : Type*) [SMul G Ω] :
    derangementProportion G Ω = (Nat.card (derangementSet G Ω) : ℚ) / (Nat.card G : ℚ) := by rfl

/-- Definitional unfolding of `PaperLib.MulAction.realDerangementProportion`. -/
theorem realDerangementProportion_def (G Ω : Type*) [SMul G Ω] :
    realDerangementProportion G Ω =
      (Nat.card (derangementSet G Ω) : ℝ) / (Nat.card G : ℝ) := by rfl

@[simp, grind =]
theorem cast_derangementProportion (G Ω : Type*) [SMul G Ω] :
    ((derangementProportion G Ω : ℚ) : ℝ) = realDerangementProportion G Ω := by
  simp [derangementProportion_def, realDerangementProportion_def]

/-- On a finite set `Ω`, `derangementProportion G Ω` equals `|F_0(G, Ω)| / |G|`. -/
theorem derangementProportion_eq_ncard_div (G Ω : Type*) [Monoid G] [MulAction G Ω] [Finite Ω] :
    derangementProportion G Ω = ((fixedCountSet G Ω 0).ncard : ℚ) / (Nat.card G : ℚ) := by
  rw [derangementProportion_def, fixedCountSet_zero_eq_derangementSet, Nat.card_coe_set_eq]

/-- The rational derangement proportion is nonnegative. -/
theorem derangementProportion_nonneg (G Ω : Type*) [SMul G Ω] :
    0 ≤ derangementProportion G Ω := by rw [derangementProportion_def]; positivity

/-- The real derangement proportion is nonnegative. -/
theorem realDerangementProportion_nonneg (G Ω : Type*) [SMul G Ω] :
    0 ≤ realDerangementProportion G Ω := by
  rw [← cast_derangementProportion]; exact Rat.cast_nonneg.mpr (derangementProportion_nonneg G Ω)

/-- For a finite monoid `G` acting on `Ω`, `derangementProportion G Ω ≤ 1`. -/
theorem derangementProportion_le_one (G Ω : Type*) [Monoid G] [Finite G] [MulAction G Ω] :
    derangementProportion G Ω ≤ 1 := by
  rw [derangementProportion_def, Nat.card_coe_set_eq, div_le_one (Nat.cast_pos.mpr Nat.card_pos)]
  exact Nat.cast_le.mpr (Set.ncard_le_card (derangementSet G Ω))

/-- For a finite monoid `G` acting on `Ω`, `realDerangementProportion G Ω ≤ 1`. -/
theorem realDerangementProportion_le_one (G Ω : Type*) [Monoid G] [Finite G] [MulAction G Ω] :
    realDerangementProportion G Ω ≤ 1 := by
  rw [← cast_derangementProportion]; exact_mod_cast derangementProportion_le_one G Ω

/-- For a finite monoid `G` acting on a nonempty set `Ω`, `derangementProportion G Ω < 1` because
the identity element fixes every point. -/
theorem derangementProportion_lt_one (G Ω : Type*) [Monoid G] [Finite G] [MulAction G Ω]
    [Nonempty Ω] : derangementProportion G Ω < 1 := by
  rw [derangementProportion_def, Nat.card_coe_set_eq, div_lt_one (Nat.cast_pos.mpr Nat.card_pos)]
  exact Nat.cast_lt.mpr (Set.ncard_lt_card fun h ↦
    not_isDerangement_one (mem_derangementSet_iff.mp (h ▸ Set.mem_univ 1)))

/-- For a finite monoid `G` acting on a nonempty set `Ω`, `realDerangementProportion G Ω < 1`. -/
theorem realDerangementProportion_lt_one (G Ω : Type*) [Monoid G] [Finite G] [MulAction G Ω]
    [Nonempty Ω] : realDerangementProportion G Ω < 1 := by
  rw [← cast_derangementProportion]; exact_mod_cast derangementProportion_lt_one G Ω

/-- Invariance of `derangementProportion` along a bijection of scalars and an equivariant bijection
of acted-upon sets. -/
theorem derangementProportion_congr {G H Ω Ω' : Type*} [SMul G Ω] [SMul H Ω']
    (eG : G ≃ H) (eΩ : Ω ≃ Ω') (he : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) :
    derangementProportion G Ω = derangementProportion H Ω' := by
  have hder : derangementSet G Ω ≃ derangementSet H Ω' :=
    eG.subtypeEquiv fun {g} ↦ isDerangement_congr eΩ (he g)
  rw [derangementProportion_def, derangementProportion_def, Nat.card_congr hder, Nat.card_congr eG]

/-- Invariance of `derangementProportion` along any surjective homomorphism of finite groups
intertwined by a bijection on the acted-upon sets. -/
theorem derangementProportion_eq_of_surjective {G H Ω Ω' : Type*}
    [Group G] [Finite G] [Group H] [MulAction G Ω] [MulAction H Ω']
    (φ : G →* H) (hφ : Function.Surjective φ) (eΩ : Ω ≃ Ω')
    (he : ∀ (g : G) (ω : Ω), eΩ (g • ω) = φ g • eΩ ω) :
    derangementProportion G Ω = derangementProportion H Ω' := by
  have _ : Finite H := Finite.of_surjective φ hφ
  have hfib : ∀ h : H, {g : G // φ g = h} ≃ φ.ker := fun h ↦ by
    let g₀ : G := (hφ h).choose
    have hg₀ : φ g₀ = h := (hφ h).choose_spec
    exact
      { toFun := fun g ↦ ⟨g₀⁻¹ * g.1, by simp [MonoidHom.mem_ker, hg₀, g.2]⟩
        invFun := fun k ↦ ⟨g₀ * k.1, by simp [MonoidHom.mem_ker.mp k.2, hg₀]⟩
        left_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left g₀ g.1)
        right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left g₀ k.1) }
  let hG_equiv : G ≃ H × φ.ker :=
    (Equiv.sigmaFiberEquiv φ).symm.trans <|
      (Equiv.sigmaCongrRight hfib).trans (Equiv.sigmaEquivProd H φ.ker)
  have hD_equiv : derangementSet G Ω ≃ derangementSet H Ω' × φ.ker :=
    (hG_equiv.subtypeEquiv (p := fun g ↦ g ∈ derangementSet G Ω)
        (q := fun p : H × φ.ker ↦ p.1 ∈ derangementSet H Ω')
        fun {g} ↦ isDerangement_congr eΩ (he g)).trans
      { toFun := fun p ↦ (⟨p.1.1, p.2⟩, p.1.2)
        invFun := fun q ↦ ⟨(q.1.1, q.2), q.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hker : (Nat.card φ.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [derangementProportion_def, derangementProportion_def, Nat.card_congr hD_equiv, Nat.card_prod,
    Nat.card_congr hG_equiv, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hker]

private lemma fixingSubgroup_univ_eq_ker_toPermHom (G Ω : Type*) [Group G] [MulAction G Ω] :
    fixingSubgroup G (Set.univ : Set Ω) = (toPermHom G Ω).ker := by
  ext g
  simp [mem_fixingSubgroup_iff, Equiv.ext_iff]

/-- The pointwise fixing subgroup `fixingSubgroup G (Set.univ : Set Ω)` is normal in `G`. -/
local instance instNormalFixingSubgroupUniv (G Ω : Type*) [Group G] [MulAction G Ω] :
    (fixingSubgroup G (Set.univ : Set Ω)).Normal := by
  rw [fixingSubgroup_univ_eq_ker_toPermHom]
  infer_instance

/-- The quotient `G ⧸ fixingSubgroup G (Set.univ : Set Ω)` by the action kernel acts canonically
on `Ω`. -/
local instance instMulActionQuotientFixingSubgroupUniv (G Ω : Type*) [Group G] [MulAction G Ω] :
    MulAction (G ⧸ fixingSubgroup G (Set.univ : Set Ω)) Ω :=
  compHom Ω (QuotientGroup.lift (fixingSubgroup G (Set.univ : Set Ω)) (toPermHom G Ω) fun g hg ↦ by
    have hker : g ∈ (toPermHom G Ω).ker := fixingSubgroup_univ_eq_ker_toPermHom G Ω ▸ hg
    exact MonoidHom.mem_ker.mp hker)

/-- Evaluation of the canonical quotient action `(QuotientGroup.mk g) • ω = g • ω`. -/
private theorem quotientFixingSubgroupUniv_mk_smul {G Ω : Type*} [Group G] [MulAction G Ω]
    (g : G) (ω : Ω) :
    (QuotientGroup.mk g : G ⧸ fixingSubgroup G (Set.univ : Set Ω)) • ω = g • ω :=
  rfl

attribute [local simp, local grind =] quotientFixingSubgroupUniv_mk_smul

/-- The quotient `G ⧸ fixingSubgroup G (Set.univ : Set Ω)` acts faithfully on `Ω`. -/
local instance instFaithfulSMulQuotientFixingSubgroupUniv (G Ω : Type*) [Group G] [MulAction G Ω] :
    FaithfulSMul (G ⧸ fixingSubgroup G (Set.univ : Set Ω)) Ω where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    refine QuotientGroup.eq.mpr ((mem_fixingSubgroup_iff G).mpr fun ω _ ↦ ?_)
    rw [mul_smul, inv_smul_eq_iff]
    exact (h ω).symm

/-- Quotienting a finite group `G` by its action kernel `fixingSubgroup G (Set.univ : Set Ω)`
preserves `derangementProportion`. -/
theorem derangementProportion_quotient_fixingSubgroup_univ (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] :
    derangementProportion (G ⧸ fixingSubgroup G (Set.univ : Set Ω)) Ω =
      derangementProportion G Ω :=
  (derangementProportion_eq_of_surjective (QuotientGroup.mk' _)
    (QuotientGroup.mk'_surjective _) (Equiv.refl Ω) fun _ _ ↦ rfl).symm

/-- Quotienting a finite group `G` by `(MulAction.toPermHom G Ω).ker` preserves
`derangementProportion`. -/
theorem derangementProportion_quotient_ker_toPermHom (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] :
    derangementProportion (G ⧸ (toPermHom G Ω).ker) Ω = derangementProportion G Ω :=
  (derangementProportion_eq_of_surjective (QuotientGroup.mk' _)
    (QuotientGroup.mk'_surjective _) (Equiv.refl Ω) fun _ _ ↦ rfl).symm

end DerangementProportion

section CensusAndJordan

/-- Partitioning a finite monoid `G` by fixed-point counts on a finite set `Ω` gives
`|G| = ∑_{i = 0}^{|Ω|} |F_i(G, Ω)|`. -/
theorem natCard_eq_sum_ncard_fixedCountSet (G Ω : Type*)
    [Monoid G] [Finite G] [MulAction G Ω] [Finite Ω] :
    Nat.card G = ∑ i ∈ Finset.range (Nat.card Ω + 1), (fixedCountSet G Ω i).ncard := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hmaps : ((Finset.univ : Finset G) : Set G).MapsTo (fun g : G ↦ (fixedBy Ω g).ncard)
      (Finset.range (Nat.card Ω + 1)) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Set.ncard_le_card (fixedBy Ω g)))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card']; congr 1; ext g; simp

/-- **Burnside level-set census**: for a finite group `G` acting on a finite set `Ω`,
`∑_{i = 0}^{|Ω|} i · |F_i(G, Ω)| = |Ω / G| · |G|`. -/
theorem sum_mul_ncard_fixedCountSet_eq_orbits_mul_natCard (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] :
    ∑ i ∈ Finset.range (Nat.card Ω + 1), i * (fixedCountSet G Ω i).ncard =
      Nat.card (orbitRel.Quotient G Ω) * Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : Fintype (orbitRel.Quotient G Ω) := Fintype.ofFinite (orbitRel.Quotient G Ω)
  have hmaps : ((Finset.univ : Finset G) : Set G).MapsTo (fun g : G ↦ (fixedBy Ω g).ncard)
      (Finset.range (Nat.card Ω + 1)) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Set.ncard_le_card (fixedBy Ω g)))
  have hburn : (∑ g : G, (fixedBy Ω g).ncard) =
      Nat.card (orbitRel.Quotient G Ω) * Nat.card G := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      sum_card_fixedBy_eq_card_orbits_mul_card_group G Ω
  rw [← hburn, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ g ∈ {g ∈ (Finset.univ : Finset G) | (fixedBy Ω g).ncard = i},
      (fixedBy Ω g).ncard =
      ∑ _g ∈ {g ∈ (Finset.univ : Finset G) | (fixedBy Ω g).ncard = i}, i :=
    Finset.sum_congr rfl fun g hg ↦ (Finset.mem_filter.mp hg).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  congr 2; ext g; simp

/-- For a transitive action of a finite group `G` on a finite nonempty set `Ω`,
`|G| = ∑_{i = 0}^{|Ω|} i · |F_i(G, Ω)|`. -/
theorem natCard_eq_sum_mul_ncard_fixedCountSet (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    Nat.card G = ∑ i ∈ Finset.range (Nat.card Ω + 1), i * (fixedCountSet G Ω i).ncard := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have _ : Subsingleton (orbitRel.Quotient G Ω) :=
    ⟨Quotient.ind₂ fun a b ↦ Quotient.sound (exists_smul_eq G b a)⟩
  have _ : Unique (orbitRel.Quotient G Ω) := uniqueOfSubsingleton (Quotient.mk _ ω₀)
  have hcard : Nat.card (orbitRel.Quotient G Ω) = 1 := Nat.card_unique
  rw [sum_mul_ncard_fixedCountSet_eq_orbits_mul_natCard, hcard, one_mul]

/-- **Transitive derangement subtraction identity**: for a transitive action of a finite group `G`
on a finite nonempty set `Ω`,
`|D(G, Ω)| = ∑_{i = 1}^{|Ω|} (i - 1) · |F_i(G, Ω)|`. -/
theorem ncard_derangementSet_eq_sum_sub_one_mul (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    (derangementSet G Ω).ncard =
      ∑ i ∈ Finset.Icc 1 (Nat.card Ω), (i - 1) * (fixedCountSet G Ω i).ncard := by
  have hrange : Finset.range (Nat.card Ω + 1) = insert 0 (Finset.Icc 1 (Nat.card Ω)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (Nat.card Ω) := by simp
  have h1 := natCard_eq_sum_ncard_fixedCountSet G Ω
  have h2 := natCard_eq_sum_mul_ncard_fixedCountSet G Ω
  rw [hrange, Finset.sum_insert h0, fixedCountSet_zero_eq_derangementSet] at h1
  rw [hrange, Finset.sum_insert h0, zero_mul, zero_add] at h2
  have hsplit : ∑ i ∈ Finset.Icc 1 (Nat.card Ω), i * (fixedCountSet G Ω i).ncard =
      (∑ i ∈ Finset.Icc 1 (Nat.card Ω), (i - 1) * (fixedCountSet G Ω i).ncard) +
        ∑ i ∈ Finset.Icc 1 (Nat.card Ω), (fixedCountSet G Ω i).ncard := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hi).1)]
  exact Nat.add_right_cancel (h1.symm.trans (h2.trans hsplit))

/-- In any transitive action of a finite group `G` on a finite nonempty set `Ω`, at least
`|Ω| - 1` elements of `G` are derangements. -/
theorem natCard_sub_one_le_ncard_derangementSet (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    Nat.card Ω - 1 ≤ (derangementSet G Ω).ncard := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [ncard_derangementSet_eq_sum_sub_one_mul]
  have hmem : Nat.card Ω ∈ Finset.Icc 1 (Nat.card Ω) := Finset.mem_Icc.mpr ⟨Nat.card_pos, le_rfl⟩
  have hpos_top : 1 ≤ (fixedCountSet G Ω (Nat.card Ω)).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, one_mem_fixedCountSet_natCard G Ω⟩)
  exact (mul_one (Nat.card Ω - 1)).symm.le.trans <|
    (Nat.mul_le_mul_left _ hpos_top).trans <|
      Finset.single_le_sum (f := fun i ↦ (i - 1) * (fixedCountSet G Ω i).ncard)
        (fun _ _ ↦ Nat.zero_le _) hmem

/-- **Jordan's Derangement Theorem (1872)**: every transitive action of a finite group `G` on a
finite set `Ω` with at least two points contains at least one derangement (with no faithfulness
assumption required). -/
theorem exists_isDerangement (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] :
    ∃ g : G, IsDerangement Ω g := by
  have hcard : 1 < Nat.card Ω := Finite.one_lt_card
  have hle := natCard_sub_one_le_ncard_derangementSet G Ω
  obtain ⟨g, hg⟩ := Set.nonempty_of_ncard_ne_zero (s := derangementSet G Ω) (by omega)
  exact ⟨g, mem_derangementSet_iff.mp hg⟩

/-- **Jordan's Theorem (proportion form)**: for a transitive action of a finite group `G` on a
finite nontrivial set `Ω`, the rational derangement proportion is strictly positive. -/
theorem derangementProportion_pos (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] :
    0 < derangementProportion G Ω := by
  obtain ⟨g, hg⟩ := exists_isDerangement G Ω
  have _ : Nonempty (derangementSet G Ω) := ⟨⟨g, hg⟩⟩
  rw [derangementProportion_def]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- For a transitive action of a finite group `G` on a finite nontrivial set `Ω`, the real
derangement proportion is strictly positive. -/
theorem realDerangementProportion_pos (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] :
    0 < realDerangementProportion G Ω := by
  rw [← cast_derangementProportion]; exact_mod_cast derangementProportion_pos G Ω

end CensusAndJordan

section IntransitiveSharpness

/-- The faithful Klein four-subgroup of `Equiv.Perm (Fin 6)` acting with three orbits `{0, 1}`,
`{2, 3}`, `{4, 5}`, witnessing the sharpness of transitivity in Jordan's derangement theorem:
every point is moved by some group element, yet every group element fixes at least two points. -/
def kleinIntransitiveSubgroup : Subgroup (Equiv.Perm (Fin 6)) where
  carrier :=
    {1, Equiv.swap 0 1 * Equiv.swap 4 5, Equiv.swap 2 3 * Equiv.swap 4 5,
      Equiv.swap 0 1 * Equiv.swap 2 3}
  one_mem' := by simp
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

/-- `kleinIntransitiveSubgroup` does not act transitively on `Fin 6`. -/
theorem not_isPretransitive_kleinIntransitiveSubgroup :
    ¬ IsPretransitive kleinIntransitiveSubgroup (Fin 6) := by
  intro htrans
  obtain ⟨⟨g, hg⟩, hg02⟩ := exists_smul_eq kleinIntransitiveSubgroup (0 : Fin 6) 2
  change g 0 = 2 at hg02
  rcases hg with rfl | rfl | rfl | rfl <;> exact absurd hg02 (by decide)

/-- `kleinIntransitiveSubgroup` has no global fixed point on `Fin 6`: every `x : Fin 6` is moved by
some element of `kleinIntransitiveSubgroup`. -/
theorem exists_smul_ne_kleinIntransitiveSubgroup (x : Fin 6) :
    ∃ g : kleinIntransitiveSubgroup, g • x ≠ x := by
  fin_cases x <;> first
    | exact ⟨⟨Equiv.swap 0 1 * Equiv.swap 4 5, by simp [kleinIntransitiveSubgroup]⟩, by decide⟩
    | exact ⟨⟨Equiv.swap 2 3 * Equiv.swap 4 5, by simp [kleinIntransitiveSubgroup]⟩, by decide⟩

/-- The global fixed-point set of `kleinIntransitiveSubgroup` on `Fin 6` is empty. -/
theorem fixedPoints_kleinIntransitiveSubgroup_eq_empty :
    fixedPoints kleinIntransitiveSubgroup (Fin 6) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨g, hg⟩ := exists_smul_ne_kleinIntransitiveSubgroup x
  exact hg (mem_fixedPoints.mp hx g)

/-- Despite acting faithfully on the nontrivial finite set `Fin 6` without global fixed points,
`kleinIntransitiveSubgroup` has zero derangements. -/
theorem derangementSet_kleinIntransitiveSubgroup_eq_empty :
    derangementSet kleinIntransitiveSubgroup (Fin 6) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨g, hg⟩ hder ↦ ?_
  rw [mem_derangementSet_iff, isDerangement_def] at hder
  rcases hg with rfl | rfl | rfl | rfl
  · exact hder 0 rfl
  · exact hder 2 (by decide)
  · exact hder 0 (by decide)
  · exact hder 4 (by decide)

/-- The derangement proportion of `kleinIntransitiveSubgroup` on `Fin 6` vanishes. -/
theorem derangementProportion_kleinIntransitiveSubgroup_eq_zero :
    derangementProportion kleinIntransitiveSubgroup (Fin 6) = 0 := by
  rw [derangementProportion_def, derangementSet_kleinIntransitiveSubgroup_eq_empty]
  simp

end IntransitiveSharpness

/-! ### 3. Frobenius Permutation Actions and Bridge to `TauCeti` -/

section FrobeniusAction

/-- A faithful transitive action of a group `G` on a nontrivial set `Ω` in which at least one point
stabilizer is nontrivial and every nonidentity element fixes at most one point. Fields are plain
projections (not global instances) so `Ω` never triggers unresolvable `G` metavariables in
typeclass search. -/
class IsFrobeniusAction (G Ω : Type*) [Group G] [MulAction G Ω] : Prop where
  /-- A Frobenius permutation action is pretransitive. -/
  isPretransitive : IsPretransitive G Ω
  /-- A Frobenius permutation action is faithful. -/
  faithfulSMul : FaithfulSMul G Ω
  /-- The acted-upon set has at least two distinct points. -/
  nontrivial : Nontrivial Ω
  /-- At least one point stabilizer is nontrivial. -/
  exists_stabilizer_ne_bot : ∃ α : Ω, stabilizer G α ≠ ⊥
  /-- Any element fixing two distinct points of `Ω` is the identity. -/
  eq_one_of_smul_eq_of_ne : ∀ ⦃g : G⦄ ⦃α β : Ω⦄, α ≠ β → g • α = α → g • β = β → g = 1

/-- Explicit conjunction characterization of `PaperLib.MulAction.IsFrobeniusAction`. -/
theorem isFrobeniusAction_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsFrobeniusAction G Ω ↔
      IsPretransitive G Ω ∧ FaithfulSMul G Ω ∧ Nontrivial Ω ∧
        (∃ α : Ω, stabilizer G α ≠ ⊥) ∧
        (∀ ⦃g : G⦄ ⦃α β : Ω⦄, α ≠ β → g • α = α → g • β = β → g = 1) :=
  ⟨fun h ↦ ⟨h.isPretransitive, h.faithfulSMul, h.nontrivial, h.exists_stabilizer_ne_bot,
    h.eq_one_of_smul_eq_of_ne⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- In a pretransitive action of `G` on `Ω`, a point stabilizer `stabilizer G α` is a malnormal
(`TauCeti.IsTISubgroup`) subgroup if and only if only the identity fixes two distinct points of
`Ω`. -/
theorem isTISubgroup_stabilizer_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) :
    TauCeti.IsTISubgroup (stabilizer G α) ↔
      ∀ ⦃g : G⦄ ⦃x y : Ω⦄, x ≠ y → g • x = x → g • y = y → g = 1 := by
  rw [TauCeti.isTISubgroup_iff]
  constructor
  · intro hTI g x y hxy hgx hgy
    obtain ⟨u, rfl⟩ := exists_smul_eq G α x
    obtain ⟨v, rfl⟩ := exists_smul_eq G α y
    have huv : u⁻¹ * v ∉ stabilizer G α := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact hxy.symm
    have hg1 : u⁻¹ * g * u ∈ stabilizer G α := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
      exact hgx
    have hg2 : (v⁻¹ * u) * (u⁻¹ * g * u) * (v⁻¹ * u)⁻¹ ∈ stabilizer G α := by
      have hconj : (v⁻¹ * u) * (u⁻¹ * g * u) * (v⁻¹ * u)⁻¹ = v⁻¹ * g * v := by group
      rw [hconj, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
      exact hgy
    have hvu : v⁻¹ * u ∉ stabilizer G α := by
      intro hmem
      have hinv : (v⁻¹ * u)⁻¹ ∈ stabilizer G α := (stabilizer G α).inv_mem hmem
      have heq : (v⁻¹ * u)⁻¹ = u⁻¹ * v := by group
      exact huv (heq ▸ hinv)
    have hconj1 : u⁻¹ * g * u = 1 := hTI hvu hg1 hg2
    calc
      g = u * (u⁻¹ * g * u) * u⁻¹ := by group
      _ = 1 := by rw [hconj1, mul_one, mul_inv_cancel]
  · intro hfix h g hh hg hconj
    have hne : α ≠ h⁻¹ • α := fun heq ↦
      hh (mem_stabilizer_iff.mpr (inv_smul_eq_iff.mp heq.symm).symm)
    have hgα : g • α = α := mem_stabilizer_iff.mp hg
    have hghα : g • (h⁻¹ • α) = h⁻¹ • α := by
      have hc : (h * g * h⁻¹) • α = α := mem_stabilizer_iff.mp hconj
      rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at hc
      exact hc
    exact hfix hne hgα hghα

private lemma two_le_ncard_fixedBy_of_ne {G Ω : Type*} [Monoid G] [MulAction G Ω] [Finite Ω]
    {g : G} {x y : Ω} (hxy : x ≠ y) (hx : g • x = x) (hy : g • y = y) :
    2 ≤ (fixedBy Ω g).ncard := by
  have hpair : ({x, y} : Set Ω) ⊆ fixedBy Ω g := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hzy
    · exact mem_fixedBy.mpr hx
    · exact Set.mem_singleton_iff.mp hzy ▸ mem_fixedBy.mpr hy
  have hc : ({x, y} : Set Ω).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simpa using hxy), Set.ncard_singleton]
  exact hc ▸ Set.ncard_le_ncard hpair (Set.toFinite _)

/-- On a finite set `Ω` with a pretransitive `G`-action, `stabilizer G α` is a trivial-intersection
subgroup if and only if every nonidentity element of `G` fixes at most one point of `Ω`. -/
theorem isTISubgroup_stabilizer_iff_ncard_fixedBy_le_one {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] [Finite Ω] (α : Ω) :
    TauCeti.IsTISubgroup (stabilizer G α) ↔ ∀ g : G, g ≠ 1 → (fixedBy Ω g).ncard ≤ 1 := by
  rw [isTISubgroup_stabilizer_iff α]
  refine ⟨fun hfix g hg1 ↦ ?_, fun hle g x y hxy hgx hgy ↦ ?_⟩
  · by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (Nat.lt_of_not_ge hgt)
    exact hg1 (hfix hxy (mem_fixedBy.mp hx) (mem_fixedBy.mp hy))
  · by_contra hg1
    exact (hle g hg1).not_gt (two_le_ncard_fixedBy_of_ne hxy hgx hgy)

/-- **Bridge between Frobenius actions and Frobenius complements**: for a pretransitive `G`-action
on `Ω` and any point `α : Ω`, `IsFrobeniusAction G Ω` holds if and only if `stabilizer G α` is a
Frobenius complement (`TauCeti.IsFrobeniusComplement`). -/
theorem isFrobeniusAction_iff_isFrobeniusComplement_stabilizer {G Ω : Type*}
    [Group G] [MulAction G Ω] [IsPretransitive G Ω] (α : Ω) :
    IsFrobeniusAction G Ω ↔ TauCeti.IsFrobeniusComplement (stabilizer G α) := by
  constructor
  · intro hFrob
    refine ⟨?_, ?_, (isTISubgroup_stabilizer_iff α).mpr hFrob.eq_one_of_smul_eq_of_ne⟩
    · obtain ⟨β, hβ⟩ := hFrob.exists_stabilizer_ne_bot
      obtain ⟨g, rfl⟩ := exists_smul_eq G α β
      intro hbot
      have heq := stabilizerEquivStabilizer (G := G) (a := α) (b := g • α) rfl
      refine hβ (eq_bot_iff.mpr fun x hx ↦ ?_)
      have hmem : (heq.symm ⟨x, hx⟩ : G) ∈ (⊥ : Subgroup G) := hbot ▸ (heq.symm ⟨x, hx⟩).2
      exact congrArg Subtype.val (heq.symm.injective
        ((Subtype.ext (Subgroup.mem_bot.mp hmem)).trans (map_one _).symm))
    · have _ : Nontrivial Ω := hFrob.nontrivial
      obtain ⟨β, hβα⟩ := exists_ne α
      obtain ⟨g, rfl⟩ := exists_smul_eq G α β
      exact fun htop ↦ hβα (mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top g))
  · intro hComp
    have hfix := (isTISubgroup_stabilizer_iff α).mp hComp.isTISubgroup
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, g₀ ∉ stabilizer G α := by
      by_contra hall; push Not at hall; exact hComp.ne_top (eq_top_iff.mpr fun g _ ↦ hall g)
    have hne₀ : α ≠ g₀ • α := fun h ↦ hg₀ (mem_stabilizer_iff.mpr h.symm)
    refine ⟨inferInstance, ⟨fun {g₁ g₂} hsmul ↦ inv_mul_eq_one.mp ?_⟩, ⟨⟨α, g₀ • α, hne₀⟩⟩,
      ⟨α, hComp.ne_bot⟩, hfix⟩
    refine hfix hne₀ ?_ ?_
    · rw [mul_smul, inv_smul_eq_iff, hsmul α]
    · rw [mul_smul, inv_smul_eq_iff, hsmul (g₀ • α)]

namespace IsFrobeniusAction

/-- Every point stabilizer of a Frobenius permutation action is nontrivial. -/
theorem stabilizer_ne_bot {G Ω : Type*} [Group G] [MulAction G Ω] [h : IsFrobeniusAction G Ω]
    (α : Ω) : stabilizer G α ≠ ⊥ := by
  have _ : IsPretransitive G Ω := h.isPretransitive
  exact ((isFrobeniusAction_iff_isFrobeniusComplement_stabilizer α).mp h).ne_bot

/-- Every point stabilizer of a Frobenius permutation action is proper. -/
theorem stabilizer_ne_top {G Ω : Type*} [Group G] [MulAction G Ω] [h : IsFrobeniusAction G Ω]
    (α : Ω) : stabilizer G α ≠ ⊤ := by
  have _ : IsPretransitive G Ω := h.isPretransitive
  exact ((isFrobeniusAction_iff_isFrobeniusComplement_stabilizer α).mp h).ne_top

/-- Distinct point stabilizers in a Frobenius permutation action intersect trivially. -/
theorem inf_stabilizer_eq_bot_of_ne {G Ω : Type*} [Group G] [MulAction G Ω]
    [h : IsFrobeniusAction G Ω] {α β : Ω} (hne : α ≠ β) :
    stabilizer G α ⊓ stabilizer G β = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun _ hg ↦ h.eq_one_of_smul_eq_of_ne hne hg.1 hg.2

/-- In a Frobenius permutation action, every nonidentity element of `stabilizer G α` fixes `α`
alone: `stabilizerFixedOneSet G α = G_α \ {1}`. -/
theorem stabilizerFixedOneSet_eq_sdiff_one {G Ω : Type*} [Group G] [MulAction G Ω]
    [h : IsFrobeniusAction G Ω] (α : Ω) :
    stabilizerFixedOneSet G α = (stabilizer G α : Set G) \ {1} := by
  have _ : Nontrivial Ω := h.nontrivial
  ext g
  simp only [mem_stabilizerFixedOneSet_iff, Set.mem_sdiff, SetLike.mem_coe, mem_stabilizer_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ⟨mem_fixedBy.mp (hg ▸ Set.mem_singleton α), ?_⟩, fun ⟨hgα, hg1⟩ ↦ ?_⟩
  · rintro rfl; obtain ⟨β, hβα⟩ := exists_ne α; rw [fixedBy_one_eq_univ] at hg
    exact hβα (Set.mem_singleton_iff.mp (hg ▸ Set.mem_univ β))
  · ext β
    simp only [mem_fixedBy, Set.mem_singleton_iff]
    exact ⟨fun hgβ ↦ by_contra fun hne ↦ hg1 (h.eq_one_of_smul_eq_of_ne (Ne.symm hne) hgα hgβ),
      fun hβ ↦ hβ ▸ hgα⟩

/-- **Frobenius kernel identification**: in a Frobenius permutation action, adjoining the identity
to the derangement set yields `TauCeti.frobeniusKernel (stabilizer G α)` for every `α : Ω`. -/
theorem insert_one_derangementSet_eq_frobeniusKernel {G Ω : Type*} [Group G] [MulAction G Ω]
    [hF : IsFrobeniusAction G Ω] (α : Ω) :
    insert (1 : G) (derangementSet G Ω) = TauCeti.frobeniusKernel (stabilizer G α) := by
  have _ : IsPretransitive G Ω := hF.isPretransitive
  ext g
  rw [Set.mem_insert_iff, mem_derangementSet_iff, isDerangement_def, TauCeti.mem_frobeniusKernel]
  refine or_congr Iff.rfl ⟨fun h x hx ↦ ?_, fun h ω hω ↦ ?_⟩
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at hx; exact h (x • α) hx
  · obtain ⟨x, rfl⟩ := exists_smul_eq G α ω
    refine h x ?_; rwa [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

/-- For a finite group `G` in a Frobenius permutation action on `Ω`, there are exactly `|Ω| - 1`
derangements: `(derangementSet G Ω).ncard + 1 = Nat.card Ω`. -/
theorem ncard_derangementSet_add_one_eq_natCard {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [hF : IsFrobeniusAction G Ω] :
    (derangementSet G Ω).ncard + 1 = Nat.card Ω := by
  have _ : IsPretransitive G Ω := hF.isPretransitive
  have _ : Nontrivial Ω := hF.nontrivial
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  have hFrob := (isFrobeniusAction_iff_isFrobeniusComplement_stabilizer α).mp hF
  have h1 : (1 : G) ∉ derangementSet G Ω := not_isDerangement_one
  have hcard : (insert (1 : G) (derangementSet G Ω)).ncard = (stabilizer G α).index := by
    rw [insert_one_derangementSet_eq_frobeniusKernel (G := G) α]
    exact hFrob.isTISubgroup.ncard_frobeniusKernel
  rw [Set.ncard_insert_of_notMem h1] at hcard
  have horb : Ω ≃ orbit G α :=
    ⟨fun ω ↦ ⟨ω, exists_smul_eq G α ω⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard, Subgroup.index_eq_card, Nat.card_congr horb,
    Nat.card_congr (orbitEquivQuotientStabilizer G α)]

end IsFrobeniusAction

/-- The left-coset action of `G` on `G ⧸ H` for any Frobenius complement `H` is a Frobenius
permutation action. -/
theorem isFrobeniusAction_quotient_of_isFrobeniusComplement {G : Type*} [Group G]
    {H : Subgroup G} (hH : TauCeti.IsFrobeniusComplement H) :
    IsFrobeniusAction G (G ⧸ H) := by
  refine (isFrobeniusAction_iff_isFrobeniusComplement_stabilizer ((1 : G) : G ⧸ H)).mpr ?_
  rwa [stabilizer_quotient]

/-- **Fixed-point level-set partition characterization of Frobenius actions**: a faithful
pretransitive action of `G` on a finite nontrivial set `Ω` is a Frobenius permutation action if and
only if `fixedCountSet G Ω 1` is nonempty and `fixedCountSet G Ω i = ∅` for all
`2 ≤ i < Nat.card Ω`. -/
theorem isFrobeniusAction_iff_fixedCountSet_partition {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] [Finite Ω] [Nontrivial Ω] :
    IsFrobeniusAction G Ω ↔
      (fixedCountSet G Ω 1).Nonempty ∧
        ∀ i ∈ Finset.Ico 2 (Nat.card Ω), fixedCountSet G Ω i = ∅ := by
  constructor
  · intro hFrob
    obtain ⟨α⟩ : Nonempty Ω := inferInstance
    obtain ⟨⟨g, hg⟩, hg1⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp (IsFrobeniusAction.stabilizer_ne_bot (G := G) α)
    have hg_mem : (g : G) ∈ stabilizerFixedOneSet G α := by
      rw [IsFrobeniusAction.stabilizerFixedOneSet_eq_sdiff_one]
      exact ⟨hg, Subtype.coe_ne_coe.mpr hg1⟩
    have hg_one : (g : G) ∈ fixedCountSet G Ω 1 :=
      ((stabilizerFixedOneSet_eq_fixedCountSet_one_inter_stabilizer G α) ▸ hg_mem).1
    refine ⟨⟨g, hg_one⟩, fun i hi ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    rw [Finset.mem_Ico] at hi; rw [mem_fixedCountSet_iff] at hx
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (fixedBy Ω x).ncard)
    have hx1 : x = 1 :=
      hFrob.eq_one_of_smul_eq_of_ne hab (mem_fixedBy.mp ha) (mem_fixedBy.mp hb)
    subst hx1; rw [fixedBy_one_eq_univ, Set.ncard_univ] at hx; omega
  · rintro ⟨⟨g, hg⟩, hempty⟩
    obtain ⟨α, hα⟩ := Set.ncard_eq_one.mp (mem_fixedCountSet_iff.mp hg)
    have hgα : g ∈ stabilizer G α := mem_stabilizer_iff.mpr (mem_fixedBy.mp (hα ▸ rfl))
    have hg1 : g ≠ 1 := by
      rintro rfl
      have hcard : 1 < Nat.card Ω := Finite.one_lt_card
      have hncard := congrArg Set.ncard hα
      rw [fixedBy_one_eq_univ, Set.ncard_univ, Set.ncard_singleton] at hncard; omega
    refine ⟨inferInstance, inferInstance, inferInstance,
      ⟨α, fun hb ↦ hg1 (Subgroup.mem_bot.mp (hb ▸ hgα))⟩, fun {x a b} hab hxa hxb ↦ ?_⟩
    have h2 : 2 ≤ (fixedBy Ω x).ncard := two_le_ncard_fixedBy_of_ne hab hxa hxb
    rcases (Set.ncard_le_card (fixedBy Ω x)).lt_or_eq with hlt | heq
    · have hmem : x ∈ fixedCountSet G Ω (fixedBy Ω x).ncard := rfl
      rw [hempty _ (Finset.mem_Ico.mpr ⟨h2, hlt⟩)] at hmem; exact hmem.elim
    · have hmem : x ∈ fixedCountSet G Ω (Nat.card Ω) := heq
      rw [fixedCountSet_natCard_eq_singleton_one] at hmem; exact Set.mem_singleton_iff.mp hmem

end FrobeniusAction

section ConcreteWitnesses

/-- The natural action of `Equiv.Perm (Fin 3)` on `Fin 3` is a Frobenius permutation action. -/
theorem isFrobeniusAction_perm_fin_three :
    IsFrobeniusAction (Equiv.Perm (Fin 3)) (Fin 3) where
  isPretransitive := ⟨fun x y ↦ ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  faithfulSMul := inferInstance
  nontrivial := inferInstance
  exists_stabilizer_ne_bot := ⟨0, fun hbot ↦ by
    have hmem : Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
      rw [mem_stabilizer_iff]; decide
    have h1 : Equiv.swap (1 : Fin 3) 2 = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    exact absurd (Equiv.congr_fun h1 1) (by decide)⟩
  eq_one_of_smul_eq_of_ne := fun g α β hne hgα hgβ ↦ Equiv.ext fun γ ↦ by
    change g α = α at hgα; change g β = β at hgβ
    simp only [Equiv.Perm.one_apply]
    by_cases hγα : γ = α
    · exact hγα ▸ hgα
    by_cases hγβ : γ = β
    · exact hγβ ▸ hgβ
    have h1 : (g γ).val ≠ α.val := fun h ↦ hγα (g.injective ((Fin.ext h).trans hgα.symm))
    have h2 : (g γ).val ≠ β.val := fun h ↦ hγβ (g.injective ((Fin.ext h).trans hgβ.symm))
    have h3 : α.val ≠ β.val := Fin.val_ne_of_ne hne
    have h4 : γ.val ≠ α.val := Fin.val_ne_of_ne hγα
    have h5 : γ.val ≠ β.val := Fin.val_ne_of_ne hγβ
    exact Fin.ext (by omega)

/-- The natural action of `Equiv.Perm (Fin 2)` on `Fin 2` is not a Frobenius permutation action
because every point stabilizer is trivial (it is regular). -/
theorem not_isFrobeniusAction_perm_fin_two :
    ¬ IsFrobeniusAction (Equiv.Perm (Fin 2)) (Fin 2) := by
  intro hFrob
  obtain ⟨α, hne⟩ := hFrob.exists_stabilizer_ne_bot
  refine hne (eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (Equiv.ext fun x ↦ ?_))
  rw [mem_stabilizer_iff] at hg; change g α = α at hg
  simp only [Equiv.Perm.one_apply]
  by_cases hx : x = α
  · exact hx ▸ hg
  · have hgx : (g x).val ≠ α.val := fun h ↦ hx (g.injective ((Fin.ext h).trans hg.symm))
    have hx' : x.val ≠ α.val := Fin.val_ne_of_ne hx
    exact Fin.ext (by omega)

/-- The natural action of `Equiv.Perm (Fin 4)` on `Fin 4` is not a Frobenius permutation action
because the transposition `Equiv.swap 2 3` is nonidentity yet fixes both `0` and `1`. -/
theorem not_isFrobeniusAction_perm_fin_four :
    ¬ IsFrobeniusAction (Equiv.Perm (Fin 4)) (Fin 4) := fun hFrob ↦ by
  have h1 : Equiv.swap (2 : Fin 4) 3 = 1 :=
    hFrob.eq_one_of_smul_eq_of_ne (g := Equiv.swap (2 : Fin 4) 3) (α := 0) (β := 1)
      (by decide) (by decide) (by decide)
  exact absurd (Equiv.congr_fun h1 2) (by decide)

end ConcreteWitnesses

end PaperLib.MulAction
