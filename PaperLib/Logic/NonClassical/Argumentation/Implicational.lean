module

public import PaperLib.Logic.NonClassical.Argumentation.Basic
public import PaperLib.Order.Implication.Basic

/-!
# Implicational Duality of Self-Defending Sets and Self-Loop Stabilization

This module develops the implicational characterization of self-defending sets in abstract
argumentation frameworks (Elaroussi, Nourine, and Radjef 2021) and the associated self-loop
stabilization construction directly on directed graphs `Digraph V` over arbitrary (possibly
infinite) vertex types `V`:

1. **Attack-implication systems (`PaperLib.Digraph.attackImplications`)**:
   each asymmetric attack `(y, z)` in `D` (`D.Adj y z ∧ ¬ D.Adj z y`) yields the formal implication
   `⟨D.inNeighborSet y, z⟩` (`y⁻ → z`). Symmetric digraphs are characterized unconditionally by
   `attackImplications D = ∅` (`PaperLib.Digraph.attackImplications_eq_empty_iff`).
2. **Implicational duality on arbitrary carriers**:
   a subset `S : Set V` is self-defending in `D` if and only if its complement `Sᶜ` is closed under
   `attackImplications D` (`PaperLib.Digraph.isSelfDefending_iff_isImplicationClosed_compl`),
   identifying
   `Set.complFamily (Order.implicationClosedFamily (attackImplications D)) = selfDefendingFamily D`
   (`PaperLib.Digraph.complFamily_implicationClosedFamily_attackImplications`) without any
   finiteness assumption on `V`, and showing that `Set.complFamily (selfDefendingFamily D)` is a
   closure system (`PaperLib.Digraph.isClosureSystem_complFamily_selfDefendingFamily`).
3. **Disjointness of minimal implicational closure and naive--preferred obstruction**:
   every self-defending, admissible, or preferred subset of `D` is disjoint from
   `Order.implicationClosure (attackImplications D) ∅`
   (`PaperLib.Digraph.disjoint_implicationClosure_empty_of_isSelfDefending`).
   Consequently,
 `PaperLib.Digraph.implicationClosure_empty_subset_selfAttackSet_of_naiveFamily_eq_preferredFamily`
   forces `Order.implicationClosure (attackImplications D) ∅ ⊆ selfAttackSet D` whenever
   `naiveFamily D = preferredFamily D`.
4. **Self-loop augmentation (`PaperLib.Digraph.addLoopsOn`) and loop stabilization
   (`PaperLib.Digraph.loopStabilize`)**:
   adjoining self-loops on any subset `A : Set V` disjoint from all self-defending sets preserves
   `admissibleFamily` and `preferredFamily` (`PaperLib.Digraph.admissibleFamily_addLoopsOn_eq`,
   `PaperLib.Digraph.preferredFamily_addLoopsOn_eq`) while shrinking implicational closures.
   Specializing to
   `loopStabilize D = addLoopsOn D (Order.implicationClosure (attackImplications D) ∅)` preserves
   both `admissibleFamily` and `preferredFamily` while achieving
   `Order.implicationClosure (attackImplications (loopStabilize D)) ∅ ⊆`
   `selfAttackSet (loopStabilize D)`
   (`PaperLib.Digraph.implicationClosure_empty_subset_selfAttackSet_loopStabilize`).

## Main declarations

- `PaperLib.Digraph.attackImplications`, `PaperLib.Digraph.mem_attackImplications_iff`,
  `PaperLib.Digraph.mk_mem_attackImplications_iff`,
  `PaperLib.Digraph.attackImplications_eq_empty_iff`,
  `PaperLib.Digraph.attackImplications_eq_empty_of_isSymmetric`
- `PaperLib.Digraph.isSelfDefending_iff_isImplicationClosed_compl`,
  `PaperLib.Digraph.isImplicationClosed_attackImplications_iff_isSelfDefending_compl`,
  `PaperLib.Digraph.complFamily_implicationClosedFamily_attackImplications`,
  `PaperLib.Digraph.implicationClosedFamily_attackImplications_eq_complFamily`,
  `PaperLib.Digraph.isClosureSystem_complFamily_selfDefendingFamily`,
  `PaperLib.Digraph.isClosureFamily_complFamily_selfDefendingFamily`
- `PaperLib.Digraph.disjoint_implicationClosure_empty_of_isSelfDefending`,
  `PaperLib.Digraph.notMem_of_mem_implicationClosure_empty_of_isSelfDefending`,
  `PaperLib.Digraph.disjoint_implicationClosure_empty_of_isAdmissibleSet`,
  `PaperLib.Digraph.disjoint_implicationClosure_empty_of_isPreferred`,
  `PaperLib.Digraph.implicationClosure_empty_subset_selfAttackSet_of_naiveFamily_eq_preferredFamily`
- `PaperLib.Digraph.addLoopsOn`, `PaperLib.Digraph.selfAttackSet_addLoopsOn`,
  `PaperLib.Digraph.isConflictFree_addLoopsOn_iff`,
  `PaperLib.Digraph.isAdmissibleSet_addLoopsOn_iff`,
  `PaperLib.Digraph.admissibleFamily_addLoopsOn_eq`,
  `PaperLib.Digraph.preferredFamily_addLoopsOn_eq`
- `PaperLib.Digraph.loopStabilize`, `PaperLib.Digraph.admissibleFamily_loopStabilize`,
  `PaperLib.Digraph.preferredFamily_loopStabilize`,
  `PaperLib.Digraph.implicationClosure_empty_loopStabilize_subset`,
  `PaperLib.Digraph.implicationClosure_empty_subset_selfAttackSet_loopStabilize`
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph

section AttackImplications
variable {V : Type*}

/-- The attack-implication system `Σ_D` associated with a digraph `D`, consisting of all formal
implications `D.inNeighborSet y → z` induced by asymmetric arcs `D.Adj y z ∧ ¬ D.Adj z y`. -/
@[expose] def attackImplications (D : Digraph V) : Set (Order.Implication V) :=
  {imp | ∃ y z, D.Adj y z ∧ ¬ D.Adj z y ∧ imp = ⟨D.inNeighborSet y, z⟩}

/-- Definitional unfolding of `PaperLib.Digraph.attackImplications`. -/
lemma attackImplications_def (D : Digraph V) :
    attackImplications D =
      {imp | ∃ y z, D.Adj y z ∧ ¬ D.Adj z y ∧ imp = ⟨D.inNeighborSet y, z⟩} := rfl

/-- Membership characterization for `PaperLib.Digraph.attackImplications`. -/
@[grind =] theorem mem_attackImplications_iff {D : Digraph V} {imp : Order.Implication V} :
    imp ∈ attackImplications D ↔
      ∃ y z, D.Adj y z ∧ ¬ D.Adj z y ∧ imp = ⟨D.inNeighborSet y, z⟩ := .rfl

/-- Constructor-headed membership characterization for `PaperLib.Digraph.attackImplications`. -/
@[grind =] theorem mk_mem_attackImplications_iff {D : Digraph V} {X : Set V} {z : V} :
    (⟨X, z⟩ : Order.Implication V) ∈ attackImplications D ↔
      ∃ y, D.Adj y z ∧ ¬ D.Adj z y ∧ D.inNeighborSet y = X := by
  rw [mem_attackImplications_iff]
  refine ⟨?_, fun ⟨y, hyz, hnzy, hX⟩ ↦ ⟨y, z, hyz, hnzy, by rw [hX]⟩⟩
  rintro ⟨y, z', hyz', hnzy', heq⟩
  obtain ⟨hX, rfl⟩ := Order.Implication.mk.injEq _ _ _ _ |>.mp heq
  exact ⟨y, hyz', hnzy', hX.symm⟩

/-- Every asymmetric arc `D.Adj y z` with `¬ D.Adj z y` contributes the implication
`⟨D.inNeighborSet y, z⟩` to `attackImplications D`. -/
theorem mem_attackImplications_of_adj {D : Digraph V} {y z : V}
    (hyz : D.Adj y z) (hnzy : ¬ D.Adj z y) :
    (⟨D.inNeighborSet y, z⟩ : Order.Implication V) ∈ attackImplications D :=
  ⟨y, z, hyz, hnzy, rfl⟩

/-- A digraph has empty attack-implication system if and only if it is symmetric. -/
theorem attackImplications_eq_empty_iff {D : Digraph V} :
    attackImplications D = ∅ ↔ D.IsSymmetric := by
  rw [Set.eq_empty_iff_forall_notMem, isSymmetric_iff]
  refine ⟨fun h y z hyz ↦ by_contra fun hnzy ↦ h _ (mem_attackImplications_of_adj hyz hnzy), ?_⟩
  rintro hsymm _ ⟨y, z, hyz, hnzy, -⟩
  exact hnzy (hsymm hyz)

/-- Every symmetric digraph has empty attack-implication system. -/
theorem attackImplications_eq_empty_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) :
    attackImplications D = ∅ :=
  attackImplications_eq_empty_iff.mpr hD

/-- The empty digraph `⊥` has empty attack-implication system. -/
@[simp] theorem attackImplications_bot : attackImplications (⊥ : Digraph V) = ∅ :=
  attackImplications_eq_empty_of_isSymmetric isSymmetric_bot

/-- The complete digraph `⊤` has empty attack-implication system. -/
@[simp] theorem attackImplications_top : attackImplications (⊤ : Digraph V) = ∅ :=
  attackImplications_eq_empty_of_isSymmetric isSymmetric_top

end AttackImplications

section ImplicationalDuality
variable {V : Type*}

/-- Elaroussi, Nourine, and Radjef (2021): on an arbitrary vertex type `V`, a subset `S : Set V` is
self-defending in `D` if and only if its complement `Sᶜ` is closed under
`attackImplications D`. -/
theorem isSelfDefending_iff_isImplicationClosed_compl {D : Digraph V} {S : Set V} :
    IsSelfDefending D S ↔ Order.IsImplicationClosed (attackImplications D) Sᶜ := by
  rw [isSelfDefending_iff, Order.isImplicationClosed_iff]
  constructor
  · rintro hSD _ ⟨y, z, hyz, -, rfl⟩ hprem hzS
    obtain ⟨w, hwS, hwy⟩ := hSD hzS hyz
    exact hprem hwy hwS
  · intro hcl z hzS y hyz
    by_cases hzy : D.Adj z y
    · exact ⟨z, hzS, hzy⟩
    · by_contra hno
      push Not at hno
      have hprem : D.inNeighborSet y ⊆ Sᶜ := fun w hwy hwS ↦ hno w hwS hwy
      exact hcl (mem_attackImplications_of_adj hyz hzy) hprem hzS

/-- Dual form of Elaroussi--Nourine--Radjef duality: a subset `T : Set V` is closed under
`attackImplications D` if and only if its complement `Tᶜ` is self-defending in `D`. -/
theorem isImplicationClosed_attackImplications_iff_isSelfDefending_compl
    {D : Digraph V} {T : Set V} :
    Order.IsImplicationClosed (attackImplications D) T ↔ IsSelfDefending D Tᶜ := by
  rw [isSelfDefending_iff_isImplicationClosed_compl, compl_compl]

/-- Elaroussi, Nourine, and Radjef (2021): on an arbitrary vertex type `V`, the elementwise
complement family of the `attackImplications D`-closed sets coincides with `selfDefendingFamily D`.
-/
theorem complFamily_implicationClosedFamily_attackImplications (D : Digraph V) :
    Set.complFamily (Order.implicationClosedFamily (attackImplications D)) =
      selfDefendingFamily D := by
  ext S
  rw [Set.mem_complFamily_iff, Order.mem_implicationClosedFamily_iff,
    mem_selfDefendingFamily_iff, isSelfDefending_iff_isImplicationClosed_compl]

/-- Dual family identity: the `attackImplications D`-closed family equals the complement family of
`selfDefendingFamily D`. -/
theorem implicationClosedFamily_attackImplications_eq_complFamily (D : Digraph V) :
    Order.implicationClosedFamily (attackImplications D) =
      Set.complFamily (selfDefendingFamily D) := by
  rw [← complFamily_implicationClosedFamily_attackImplications D, Set.complFamily_complFamily]

/-- For every digraph `D`, `Set.complFamily (selfDefendingFamily D)` is a closure system over
`V`. -/
theorem isClosureSystem_complFamily_selfDefendingFamily (D : Digraph V) :
    PaperLib.Set.IsClosureSystem (Set.complFamily (selfDefendingFamily D)) := by
  rw [← implicationClosedFamily_attackImplications_eq_complFamily D]
  exact Order.isClosureSystem_implicationClosedFamily (attackImplications D)

/-- For every digraph `D`, `Set.complFamily (selfDefendingFamily D)` is a binary closure family over
`V`. -/
theorem isClosureFamily_complFamily_selfDefendingFamily (D : Digraph V) :
    Set.IsClosureFamily (Set.complFamily (selfDefendingFamily D)) :=
  (isClosureSystem_complFamily_selfDefendingFamily D).isClosureFamily

/-- Every self-defending subset `S` of `D` is disjoint from the `attackImplications D`-closure of
the empty set. -/
theorem disjoint_implicationClosure_empty_of_isSelfDefending {D : Digraph V} {S : Set V}
    (hS : IsSelfDefending D S) :
    Disjoint S (Order.implicationClosure (attackImplications D) ∅) := by
  have hsub : Order.implicationClosure (attackImplications D) ∅ ⊆ Sᶜ :=
    Order.implicationClosure_minimal (Set.empty_subset Sᶜ)
      (isSelfDefending_iff_isImplicationClosed_compl.mp hS)
  exact Set.disjoint_left.mpr fun _ hxS hxCl ↦ hsub hxCl hxS

/-- No element of `Order.implicationClosure (attackImplications D) ∅` can belong to a
self-defending subset of `D`. -/
theorem notMem_of_mem_implicationClosure_empty_of_isSelfDefending {D : Digraph V} {S : Set V}
    {x : V} (hS : IsSelfDefending D S)
    (hx : x ∈ Order.implicationClosure (attackImplications D) ∅) : x ∉ S :=
  fun hxS ↦ Set.disjoint_left.mp (disjoint_implicationClosure_empty_of_isSelfDefending hS) hxS hx

/-- Every admissible subset of `D` is disjoint from
`Order.implicationClosure (attackImplications D) ∅`. -/
theorem disjoint_implicationClosure_empty_of_isAdmissibleSet {D : Digraph V} {S : Set V}
    (hS : IsAdmissibleSet D S) :
    Disjoint S (Order.implicationClosure (attackImplications D) ∅) :=
  disjoint_implicationClosure_empty_of_isSelfDefending hS.isSelfDefending

/-- Every preferred extension of `D` is disjoint from
`Order.implicationClosure (attackImplications D) ∅`. -/
theorem disjoint_implicationClosure_empty_of_isPreferred {D : Digraph V} {S : Set V}
    (hS : IsPreferred D S) :
    Disjoint S (Order.implicationClosure (attackImplications D) ∅) :=
  disjoint_implicationClosure_empty_of_isSelfDefending hS.isSelfDefending

/-- Necessary implicational condition for `naiveFamily D = preferredFamily D` on an arbitrary
vertex type `V`: if `naiveFamily D = preferredFamily D`, then
`Order.implicationClosure (attackImplications D) ∅` is contained in `selfAttackSet D`. -/
theorem implicationClosure_empty_subset_selfAttackSet_of_naiveFamily_eq_preferredFamily
    {D : Digraph V} (h : naiveFamily D = preferredFamily D) :
    Order.implicationClosure (attackImplications D) ∅ ⊆ selfAttackSet D := by
  intro x hx
  by_contra hxSelf
  have hxUnion : x ∈ ⋃₀ naiveFamily D := by
    rw [sUnion_naiveFamily D]
    exact hxSelf
  rw [h] at hxUnion
  obtain ⟨P, hP, hxP⟩ := Set.mem_sUnion.mp hxUnion
  exact notMem_of_mem_implicationClosure_empty_of_isSelfDefending hP.isSelfDefending hx hxP

/-- Contrapositive obstruction to `naiveFamily D = preferredFamily D`: if
`Order.implicationClosure (attackImplications D) ∅` is not contained in `selfAttackSet D`, then
`naiveFamily D ≠ preferredFamily D`. -/
theorem naiveFamily_ne_preferredFamily_of_not_subset_selfAttackSet {D : Digraph V}
    (h : ¬ Order.implicationClosure (attackImplications D) ∅ ⊆ selfAttackSet D) :
    naiveFamily D ≠ preferredFamily D :=
  fun heq ↦ h (implicationClosure_empty_subset_selfAttackSet_of_naiveFamily_eq_preferredFamily heq)

end ImplicationalDuality

section SelfLoopAugmentationAndStabilization
variable {V : Type*}

/-- The self-loop augmentation `D[+A]` of a digraph `D` on a vertex subset `A : Set V`, obtained by
adjoining a self-loop `(u, u)` at every vertex `u ∈ A`. -/
@[expose] def addLoopsOn (D : Digraph V) (A : Set V) : Digraph V where
  Adj u v := D.Adj u v ∨ (u = v ∧ u ∈ A)

/-- Definitional unfolding of `PaperLib.Digraph.addLoopsOn`. -/
lemma addLoopsOn_def (D : Digraph V) (A : Set V) :
    addLoopsOn D A = ⟨fun u v ↦ D.Adj u v ∨ (u = v ∧ u ∈ A)⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.addLoopsOn`. -/
@[simp, grind =] theorem addLoopsOn_adj (D : Digraph V) (A : Set V) (u v : V) :
    (addLoopsOn D A).Adj u v ↔ D.Adj u v ∨ (u = v ∧ u ∈ A) := .rfl

/-- Every digraph is a spanning subdigraph of `addLoopsOn D A`. -/
theorem le_addLoopsOn (D : Digraph V) (A : Set V) : D ≤ addLoopsOn D A :=
  fun _ _ hadj ↦ .inl hadj

/-- Adjoining self-loops on the empty set leaves `D` unchanged. -/
@[simp] theorem addLoopsOn_empty (D : Digraph V) : addLoopsOn D ∅ = D := by
  ext u v
  simp

/-- Adjoining self-loops on two subsets sequentially equals adjoining self-loops on their union. -/
@[simp] theorem addLoopsOn_addLoopsOn (D : Digraph V) (A B : Set V) :
    addLoopsOn (addLoopsOn D A) B = addLoopsOn D (A ∪ B) := by
  ext u v
  simp only [addLoopsOn_adj, Set.mem_union]
  tauto

/-- Adjoining self-loops on `A` enlarges `selfAttackSet D` by `A`. -/
@[simp] theorem selfAttackSet_addLoopsOn (D : Digraph V) (A : Set V) :
    selfAttackSet (addLoopsOn D A) = selfAttackSet D ∪ A := by
  ext x
  simp

/-- For any subset `S` disjoint from `A`, the out-image of `S` in `addLoopsOn D A` agrees with
`D.outImage S`. -/
theorem outImage_addLoopsOn_of_disjoint {D : Digraph V} {A S : Set V} (h : Disjoint S A) :
    (addLoopsOn D A).outImage S = D.outImage S := by
  ext y
  simp only [mem_outImage_iff, addLoopsOn_adj]
  refine ⟨fun ⟨x, hxS, hadj⟩ ↦ ?_, fun ⟨x, hxS, hadj⟩ ↦ ⟨x, hxS, .inl hadj⟩⟩
  rcases hadj with hxy | ⟨-, hxA⟩
  · exact ⟨x, hxS, hxy⟩
  · exact (Set.disjoint_left.mp h hxS hxA).elim

/-- For any subset `S` disjoint from `A`, the in-image of `S` in `addLoopsOn D A` agrees with
`D.inImage S`. -/
theorem inImage_addLoopsOn_of_disjoint {D : Digraph V} {A S : Set V} (h : Disjoint S A) :
    (addLoopsOn D A).inImage S = D.inImage S := by
  ext x
  simp only [mem_inImage_iff, addLoopsOn_adj]
  refine ⟨fun ⟨y, hyS, hadj⟩ ↦ ?_, fun ⟨y, hyS, hadj⟩ ↦ ⟨y, hyS, .inl hadj⟩⟩
  rcases hadj with hxy | ⟨rfl, hxA⟩
  · exact ⟨y, hyS, hxy⟩
  · exact (Set.disjoint_left.mp h hyS hxA).elim

/-- A subset `S` is conflict-free in `addLoopsOn D A` if and only if `S` is conflict-free in `D`
and disjoint from `A`. -/
theorem isConflictFree_addLoopsOn_iff {D : Digraph V} {A S : Set V} :
    IsConflictFree (addLoopsOn D A) S ↔ IsConflictFree D S ∧ Disjoint S A := by
  refine ⟨fun h ↦ ⟨h.anti_digraph (le_addLoopsOn D A), ?_⟩, fun ⟨hCF, hdisj⟩ ↦ ?_⟩
  · have hself := h.disjoint_selfAttackSet
    rw [selfAttackSet_addLoopsOn, Set.disjoint_union_right] at hself
    exact hself.2
  · rw [isConflictFree_iff_forall]
    rintro x hxS y hyS (hxy | ⟨-, hxA⟩)
    · exact hCF.not_adj hxS hyS hxy
    · exact Set.disjoint_left.mp hdisj hxS hxA

/-- For any subset `S` disjoint from `A`, self-defense in `addLoopsOn D A` is equivalent to
self-defense in `D`. -/
theorem isSelfDefending_addLoopsOn_iff_of_disjoint {D : Digraph V} {A S : Set V}
    (h : Disjoint S A) :
    IsSelfDefending (addLoopsOn D A) S ↔ IsSelfDefending D S := by
  rw [isSelfDefending_iff_le_acceptableOrderHom, isSelfDefending_iff_le_acceptableOrderHom]
  refine ⟨fun hSD x hxS y hyx ↦ ?_, fun hSD x hxS y hyx ↦ ?_⟩
  · obtain ⟨z, hzS, hadj⟩ := hSD hxS (.inl hyx)
    rcases hadj with hzy | ⟨-, hzA⟩
    · exact ⟨z, hzS, hzy⟩
    · exact (Set.disjoint_left.mp h hzS hzA).elim
  · rcases hyx with hyxD | ⟨rfl, hyA⟩
    · obtain ⟨z, hzS, hzy⟩ := hSD hxS hyxD
      exact ⟨z, hzS, .inl hzy⟩
    · exact (Set.disjoint_left.mp h hxS hyA).elim

/-- A subset `S` is admissible in `addLoopsOn D A` if and only if `S` is admissible in `D` and
disjoint from `A`. -/
theorem isAdmissibleSet_addLoopsOn_iff {D : Digraph V} {A S : Set V} :
    IsAdmissibleSet (addLoopsOn D A) S ↔ IsAdmissibleSet D S ∧ Disjoint S A := by
  rw [isAdmissibleSet_iff, isConflictFree_addLoopsOn_iff, isAdmissibleSet_iff]
  exact ⟨fun ⟨⟨hCF, hdisj⟩, hSD⟩ ↦
      ⟨⟨hCF, (isSelfDefending_addLoopsOn_iff_of_disjoint hdisj).mp hSD⟩, hdisj⟩,
    fun ⟨⟨hCF, hSD⟩, hdisj⟩ ↦
      ⟨⟨hCF, hdisj⟩, (isSelfDefending_addLoopsOn_iff_of_disjoint hdisj).mpr hSD⟩⟩

/-- Adjoining self-loops on any subset `A` disjoint from all self-defending sets of `D` preserves
`admissibleFamily`. -/
theorem admissibleFamily_addLoopsOn_eq {D : Digraph V} {A : Set V}
    (hA : ∀ S, IsSelfDefending D S → Disjoint S A) :
    admissibleFamily (addLoopsOn D A) = admissibleFamily D := by
  ext S
  rw [mem_admissibleFamily_iff, mem_admissibleFamily_iff, isAdmissibleSet_addLoopsOn_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hA S h.isSelfDefending⟩⟩

/-- Adjoining self-loops on any subset `A` disjoint from all self-defending sets of `D` preserves
`preferredFamily`. -/
theorem preferredFamily_addLoopsOn_eq {D : Digraph V} {A : Set V}
    (hA : ∀ S, IsSelfDefending D S → Disjoint S A) :
    preferredFamily (addLoopsOn D A) = preferredFamily D := by
  have hadm : ∀ S, IsAdmissibleSet (addLoopsOn D A) S ↔ IsAdmissibleSet D S := fun S ↦ by
    simpa only [mem_admissibleFamily_iff] using Set.ext_iff.mp (admissibleFamily_addLoopsOn_eq hA) S
  ext S
  simp only [mem_preferredFamily_iff, isPreferred_iff, hadm]

/-- Adjoining self-loops on any subset `A` weakens attack implications, so every
`attackImplications D`-closed set remains closed under `attackImplications (addLoopsOn D A)`. -/
theorem isImplicationClosed_addLoopsOn_attackImplications {D : Digraph V} {T : Set V}
    (hT : Order.IsImplicationClosed (attackImplications D) T) (A : Set V) :
    Order.IsImplicationClosed (attackImplications (addLoopsOn D A)) T := by
  rw [Order.isImplicationClosed_iff]
  rintro _ ⟨y, z, hyz', hnzy', rfl⟩ hprem
  have hyz_ne : y ≠ z := fun heq ↦ hnzy' (heq ▸ hyz')
  have hyz : D.Adj y z := hyz'.resolve_right fun h ↦ hyz_ne h.1
  have hnzy : ¬ D.Adj z y := fun hzy ↦ hnzy' (.inl hzy)
  have hsub : D.inNeighborSet y ⊆ (addLoopsOn D A).inNeighborSet y :=
    fun _ huy ↦ .inl huy
  change z ∈ T
  exact Order.isImplicationClosed_iff.mp hT (mem_attackImplications_of_adj hyz hnzy)
    (hsub.trans hprem)

/-- Adjoining self-loops on any subset `A` shrinks implicational closures under
`attackImplications`. -/
theorem implicationClosure_addLoopsOn_attackImplications_subset
    (D : Digraph V) (A S : Set V) :
    Order.implicationClosure (attackImplications (addLoopsOn D A)) S ⊆
      Order.implicationClosure (attackImplications D) S :=
  Order.implicationClosure_minimal
    (Order.subset_implicationClosure (attackImplications D) S)
    (isImplicationClosed_addLoopsOn_attackImplications
      (Order.isImplicationClosed_implicationClosure (attackImplications D) S) A)

/-- Canonical loop stabilization `D^\circ = D[+∅^{\Sigma_D}]` of a digraph `D`, obtained by
adjoining self-loops on `Order.implicationClosure (attackImplications D) ∅`. -/
@[expose] def loopStabilize (D : Digraph V) : Digraph V :=
  addLoopsOn D (Order.implicationClosure (attackImplications D) ∅)

/-- Definitional unfolding of `PaperLib.Digraph.loopStabilize`. -/
lemma loopStabilize_def (D : Digraph V) :
    loopStabilize D = addLoopsOn D (Order.implicationClosure (attackImplications D) ∅) := rfl

/-- Every digraph is a spanning subdigraph of `loopStabilize D`. -/
theorem le_loopStabilize (D : Digraph V) : D ≤ loopStabilize D :=
  le_addLoopsOn D _

/-- The self-attacking set of `loopStabilize D` is the union of `selfAttackSet D` and
`Order.implicationClosure (attackImplications D) ∅`. -/
@[simp] theorem selfAttackSet_loopStabilize (D : Digraph V) :
    selfAttackSet (loopStabilize D) =
      selfAttackSet D ∪ Order.implicationClosure (attackImplications D) ∅ :=
  selfAttackSet_addLoopsOn D _

/-- Canonical loop stabilization preserves `admissibleFamily`. -/
@[simp] theorem admissibleFamily_loopStabilize (D : Digraph V) :
    admissibleFamily (loopStabilize D) = admissibleFamily D :=
  admissibleFamily_addLoopsOn_eq fun _ hS ↦ disjoint_implicationClosure_empty_of_isSelfDefending hS

/-- Canonical loop stabilization preserves `preferredFamily`. -/
@[simp] theorem preferredFamily_loopStabilize (D : Digraph V) :
    preferredFamily (loopStabilize D) = preferredFamily D :=
  preferredFamily_addLoopsOn_eq fun _ hS ↦ disjoint_implicationClosure_empty_of_isSelfDefending hS

/-- Passing from `D` to `loopStabilize D` shrinks (or preserves) the minimal attack-implication
closure `Order.implicationClosure _ ∅`. -/
theorem implicationClosure_empty_loopStabilize_subset (D : Digraph V) :
    Order.implicationClosure (attackImplications (loopStabilize D)) ∅ ⊆
      Order.implicationClosure (attackImplications D) ∅ :=
  implicationClosure_addLoopsOn_attackImplications_subset D _ ∅

/-- After loop stabilization `loopStabilize D`, the minimal attack-implication closure
`Order.implicationClosure (attackImplications (loopStabilize D)) ∅` is contained in
`selfAttackSet (loopStabilize D)`. -/
theorem implicationClosure_empty_subset_selfAttackSet_loopStabilize (D : Digraph V) :
    Order.implicationClosure (attackImplications (loopStabilize D)) ∅ ⊆
      selfAttackSet (loopStabilize D) := by
  rw [selfAttackSet_loopStabilize]
  exact (implicationClosure_empty_loopStabilize_subset D).trans Set.subset_union_right

end SelfLoopAugmentationAndStabilization

end PaperLib.Digraph
