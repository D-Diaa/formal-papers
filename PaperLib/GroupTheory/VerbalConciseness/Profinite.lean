module

public import PaperLib.GroupTheory.Profinite.Basic
public import PaperLib.GroupTheory.VerbalConciseness.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Algebra.Group.Profinite.Basic

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Closed Verbal Subgroups, Strong Conciseness, and Profinite Structure Criteria

This module develops the foundational theory of closed verbal subgroups and strong conciseness in
profinite groups (`[DeKlSh20]`):

1. **Closed verbal subgroups and strong conciseness**:
   `ProfiniteGrp.closedVerbalSubgroup G w` (the topological closure of
   `Group.verbalSubgroup G {w}`),
   normality, coincidence with the abstract verbal subgroup when finite in a `T1` topological group,
   functoriality under continuous and compact-to-Hausdorff surjective homomorphisms, and the
   predicates `ProfiniteGrp.IsStronglyConciseIn` and `ProfiniteGrp.IsStronglyConcise` (boundedness
   of `closedVerbalSubgroup G w` whenever `w` takes strictly fewer than `𝔠 = 2 ^ ℵ₀` values),
   together with their implication to `Group.IsConciseIn`.
2. **Continuum conjugacy-class dichotomy (`[DeKlSh20, Lemma 2.2]`)**:
   In any profinite group `G`, every closed subgroup `H` that is not open satisfies
   `𝔠 ≤ #(G ⧸ H)` (`ProfiniteGrp.continuum_le_quotient_of_closed_not_isOpen`), built via a
   strictly descending chain of open subgroups above `H` and Cantor-tree nested cosets. Passing to
   `H = Subgroup.centralizer {g}` yields that any conjugacy class of cardinality `< 𝔠` has open
   centralizer and is finite (`ProfiniteGrp.finite_conjugatesOf_of_card_lt_continuum`).
3. **Baire BFC theorem and strong conciseness of `[x, y]` (`[DeKlSh20]`)**:
   Via the Baire category theorem on compact Hausdorff spaces, any profinite group whose conjugacy
   classes are all finite has uniformly bounded conjugacy class sizes
   (`ProfiniteGrp.bounded_conjugatesOf_of_forall_finite_conjugatesOf`). Combined with B. H.
   Neumann's BFC theorem (`Group.finite_commutator_of_bounded_conjugatesOf`), this proves
   `ProfiniteGrp.finite_commutator_of_card_commutatorSet_lt_continuum` and strong conciseness of
   `FreeGroup.commutatorWord` (`ProfiniteGrp.isStronglyConcise_commutatorWord`).
4. **Prosoluble series, quotient reductions, open centers, and virtually abelian cores**:
   Characterization of prosolubility (`TauCeti.IsProC TauCeti.finiteGroupClassSolvable`),
   prosolubility of finite closed normal series with prosoluble factors, identity and commutativity
   descent from open normal quotients (including prosoluble groups with `G' ≤ (G'')^cl`), Schur
   finiteness of `_root_.commutator G` when `Subgroup.center G` is open, open normal abelian cores
   via `Subgroup.normalCore`, and `[Nontrivial]` positive and `< 𝔠`-sharpness witnesses.

## Main declarations

* `ProfiniteGrp.closedVerbalSubgroup`, `ProfiniteGrp.closedVerbalSubgroup_def`,
  `ProfiniteGrp.isClosed_closedVerbalSubgroup`, `ProfiniteGrp.instNormalClosedVerbalSubgroup`,
  `ProfiniteGrp.verbalSubgroup_le_closedVerbalSubgroup`,
  `ProfiniteGrp.closedVerbalSubgroup_eq_of_isClosed`,
  `ProfiniteGrp.closedVerbalSubgroup_eq_of_finite`,
  `ProfiniteGrp.closedVerbalSubgroup_commutatorWord`,
  `ProfiniteGrp.closedVerbalSubgroup_eq_bot_iff_satisfiesIdentity`,
  `ProfiniteGrp.satisfiesIdentity_quotient_iff_closedVerbalSubgroup_le`,
  `ProfiniteGrp.map_closedVerbalSubgroup_le`,
  `ProfiniteGrp.map_closedVerbalSubgroup_of_surjective`, `ProfiniteGrp.IsStronglyConciseIn`,
  `ProfiniteGrp.isStronglyConciseIn_def`, `ProfiniteGrp.isStronglyConciseIn_iff`,
  `ProfiniteGrp.IsStronglyConciseIn.mono`, `ProfiniteGrp.IsStronglyConciseIn.finite_verbalSubgroup`,
  `ProfiniteGrp.IsStronglyConciseIn.isConciseIn`, `ProfiniteGrp.IsStronglyConcise`,
  `ProfiniteGrp.isStronglyConcise_def`, `ProfiniteGrp.isStronglyConcise_iff`,
  `ProfiniteGrp.IsStronglyConcise.finite_verbalSubgroup`,
  `ProfiniteGrp.IsStronglyConcise.isConciseIn`.
* `ProfiniteGrp.continuum_le_quotient_of_closed_not_isOpen`,
  `ProfiniteGrp.quotientCentralizerEquivConjugatesOf`,
  `ProfiniteGrp.quotientCentralizerEquivConjugatesOf_mk`,
  `ProfiniteGrp.card_quotient_centralizer_eq_card_conjugatesOf`,
  `ProfiniteGrp.isOpen_centralizer_of_card_conjugatesOf_lt_continuum`,
  `ProfiniteGrp.finite_conjugatesOf_of_card_lt_continuum`.
* `ProfiniteGrp.bounded_conjugatesOf_of_forall_finite_conjugatesOf`,
  `ProfiniteGrp.finite_commutator_of_card_commutatorSet_lt_continuum`,
  `ProfiniteGrp.isStronglyConcise_commutatorWord`.
* `ProfiniteGrp.isProSolvable_iff_forall_openNormalSubgroup`,
  `ProfiniteGrp.isProSolvable_of_finite_quotient_isSolvable`,
  `ProfiniteGrp.isProC_of_closedNormalSubgroup`,
  `ProfiniteGrp.isProSolvable_of_closed_normal_series`,
  `ProfiniteGrp.satisfiesIdentity_iff_forall_openNormalSubgroup_quotient`,
  `ProfiniteGrp.isMulCommutative_of_forall_openNormalSubgroup_quotient`,
  `ProfiniteGrp.isMulCommutative_of_commutator_le_topologicalClosure_derivedTwo`,
  `ProfiniteGrp.instNormalTopologicalClosureDerivedSeries`,
  `ProfiniteGrp.isMetabelian_quotient_topologicalClosure_derivedTwo`,
  `ProfiniteGrp.finite_commutator_of_isOpen_center`,
  `ProfiniteGrp.exists_openNormalSubgroup_isMulCommutative_of_isOpen`,
  `ProfiniteGrp.exists_openNormalSubgroup_isMulCommutative_of_isVirtuallyAbelian`.
* `ProfiniteGrp.zmodTwo_proSolvable_commutator_witness`,
  `ProfiniteGrp.dihedralThree_prod_cantor_proSolvable_openCenter_witness`,
  `ProfiniteGrp.cantor_bot_quotient_continuum_sharpness_witness`,
  `ProfiniteGrp.pi_dihedralThree_lt_continuum_sharpness_witness`.
-/

@[expose] public section

open scoped Cardinal Pointwise commutatorElement
open Filter Topology

namespace ProfiniteGrp

/-! ### 1. Closed Verbal Subgroups and Strong Conciseness -/

section ClosedVerbalSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {α : Type*}
  (w : FreeGroup α)

/-- The closed verbal subgroup of a topological group `G` generated by the values of a word
`w : FreeGroup α`, defined as the topological closure of `Group.verbalSubgroup G {w}`. -/
def closedVerbalSubgroup : Subgroup G :=
  (Group.verbalSubgroup G {w}).topologicalClosure

/-- Definitional unfolding of `ProfiniteGrp.closedVerbalSubgroup`. -/
theorem closedVerbalSubgroup_def :
    closedVerbalSubgroup G w = (Group.verbalSubgroup G {w}).topologicalClosure :=
  rfl

/-- The closed verbal subgroup `ProfiniteGrp.closedVerbalSubgroup G w` is closed in `G`. -/
theorem isClosed_closedVerbalSubgroup : IsClosed (closedVerbalSubgroup G w : Set G) := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.isClosed_topologicalClosure _

/-- Every closed verbal subgroup of a topological group is normal. -/
instance instNormalClosedVerbalSubgroup : (closedVerbalSubgroup G w).Normal := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.is_normal_topologicalClosure _

/-- The abstract verbal subgroup `Group.verbalSubgroup G {w}` is contained in
`ProfiniteGrp.closedVerbalSubgroup G w`. -/
theorem verbalSubgroup_le_closedVerbalSubgroup :
    Group.verbalSubgroup G {w} ≤ closedVerbalSubgroup G w := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.le_topologicalClosure _

variable {G w}

/-- When `Group.verbalSubgroup G {w}` is closed, it coincides with
`ProfiniteGrp.closedVerbalSubgroup G w`. -/
theorem closedVerbalSubgroup_eq_of_isClosed
    (hclosed : IsClosed (Group.verbalSubgroup G {w} : Set G)) :
    closedVerbalSubgroup G w = Group.verbalSubgroup G {w} := by
  rw [closedVerbalSubgroup_def]
  exact le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl hclosed)
    (Subgroup.le_topologicalClosure _)

/-- In a `T1` topological group, if `Group.verbalSubgroup G {w}` is finite then
`ProfiniteGrp.closedVerbalSubgroup G w = Group.verbalSubgroup G {w}`. -/
theorem closedVerbalSubgroup_eq_of_finite [T1Space G] (hfin : Finite (Group.verbalSubgroup G {w})) :
    closedVerbalSubgroup G w = Group.verbalSubgroup G {w} :=
  closedVerbalSubgroup_eq_of_isClosed (Set.finite_coe_iff.mp hfin).isClosed

variable (G)

/-- For `FreeGroup.commutatorWord`, the closed verbal subgroup equals the topological closure of
`_root_.commutator G`. -/
theorem closedVerbalSubgroup_commutatorWord :
    closedVerbalSubgroup G FreeGroup.commutatorWord = (_root_.commutator G).topologicalClosure := by
  rw [closedVerbalSubgroup_def, Group.verbalSubgroup_singleton_commutatorWord]

variable {G}

/-- In a `T1` topological group, `ProfiniteGrp.closedVerbalSubgroup G w` is trivial if and only if
`G` satisfies the word identity `w`. -/
theorem closedVerbalSubgroup_eq_bot_iff_satisfiesIdentity [T1Space G] (w : FreeGroup α) :
    closedVerbalSubgroup G w = ⊥ ↔ Group.SatisfiesIdentity G w := by
  constructor
  · intro hbot
    have hvbot : Group.verbalSubgroup G {w} = ⊥ :=
      le_bot_iff.mp ((verbalSubgroup_le_closedVerbalSubgroup G w).trans hbot.le)
    rw [Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet, Group.satisfiesIdentitySet_iff,
      Set.forall_mem_singleton] at hvbot
    exact hvbot
  · intro hsat
    have hvbot : Group.verbalSubgroup G {w} = ⊥ := by
      rw [Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet, Group.satisfiesIdentitySet_iff,
        Set.forall_mem_singleton]
      exact hsat
    rw [closedVerbalSubgroup_def, hvbot]
    exact le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl (by simp))
      (Subgroup.le_topologicalClosure _)

/-- For a closed normal subgroup `N` of a topological group `G`, `G ⧸ N` satisfies `w` if and only
if `ProfiniteGrp.closedVerbalSubgroup G w ≤ N`. -/
theorem satisfiesIdentity_quotient_iff_closedVerbalSubgroup_le {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (w : FreeGroup α) :
    Group.SatisfiesIdentity (G ⧸ N) w ↔ closedVerbalSubgroup G w ≤ N := by
  have hiff : Group.SatisfiesIdentity (G ⧸ N) w ↔ Group.verbalSubgroup G {w} ≤ N := by
    have hset := Group.satisfiesIdentitySet_quotient_iff (G := G) (N := N) ({w} : Set (FreeGroup α))
    simpa [Group.satisfiesIdentitySet_iff] using hset
  rw [hiff, closedVerbalSubgroup_def]
  exact ⟨fun h ↦ Subgroup.topologicalClosure_minimal _ h hN,
    fun h ↦ (Subgroup.le_topologicalClosure _).trans h⟩

/-- Every continuous homomorphism maps `ProfiniteGrp.closedVerbalSubgroup G w` into
`ProfiniteGrp.closedVerbalSubgroup H w`. -/
theorem map_closedVerbalSubgroup_le {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {φ : G →* H} (hφ : Continuous φ) (w : FreeGroup α) :
    (closedVerbalSubgroup G w).map φ ≤ closedVerbalSubgroup H w := by
  rw [Subgroup.map_le_iff_le_comap, closedVerbalSubgroup_def]
  refine Subgroup.topologicalClosure_minimal _ ?_
    ((isClosed_closedVerbalSubgroup H w).preimage hφ)
  exact (Group.map_verbalSubgroup_le φ {w} |> Subgroup.map_le_iff_le_comap.mp).trans
    (Subgroup.comap_mono (verbalSubgroup_le_closedVerbalSubgroup H w))

/-- Surjective continuous homomorphisms from a compact group to a Hausdorff group map
`ProfiniteGrp.closedVerbalSubgroup G w` onto `ProfiniteGrp.closedVerbalSubgroup H w`. -/
theorem map_closedVerbalSubgroup_of_surjective {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace G] [T2Space H] {φ : G →* H} (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) (w : FreeGroup α) :
    (closedVerbalSubgroup G w).map φ = closedVerbalSubgroup H w := by
  refine le_antisymm (map_closedVerbalSubgroup_le hφ w) ?_
  have himg_closed : IsClosed (((closedVerbalSubgroup G w).map φ : Subgroup H) : Set H) := by
    have hcomp : IsCompact (φ '' (closedVerbalSubgroup G w : Set G)) :=
      (isClosed_closedVerbalSubgroup G w).isCompact.image hφ
    simpa using hcomp.isClosed
  rw [closedVerbalSubgroup_def]
  refine Subgroup.topologicalClosure_minimal _ ?_ himg_closed
  rw [← Group.map_verbalSubgroup_of_surjective φ hsurj {w}]
  exact Subgroup.map_mono (verbalSubgroup_le_closedVerbalSubgroup G w)

end ClosedVerbalSubgroup

section StrongConcisenessDefs

/-- A word `w : FreeGroup α` is *strongly concise in the class `C`* of topological groups if for
every profinite group `G` satisfying `C G` in which `Group.wordValues G w` has cardinality strictly
less than `Cardinal.continuum`, the closed verbal subgroup `ProfiniteGrp.closedVerbalSubgroup G w`
is finite (`[DeKlSh20]`). -/
def IsStronglyConciseIn.{u, v} (C : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop)
    {α : Type v} (w : FreeGroup α) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G],
    C G → Cardinal.mk (Group.wordValues G w) < Cardinal.continuum.{u} →
      Finite (closedVerbalSubgroup G w)

/-- Definitional unfolding of `ProfiniteGrp.IsStronglyConciseIn`. -/
theorem isStronglyConciseIn_def.{u, v}
    (C : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop) {α : Type v} (w : FreeGroup α) :
    IsStronglyConciseIn.{u, v} C w =
      (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G],
        C G → Cardinal.mk (Group.wordValues G w) < Cardinal.continuum.{u} →
          Finite (closedVerbalSubgroup G w)) :=
  rfl

/-- Characterization of `ProfiniteGrp.IsStronglyConciseIn`. -/
@[simp, grind =]
theorem isStronglyConciseIn_iff.{u, v}
    (C : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop) {α : Type v} {w : FreeGroup α} :
    IsStronglyConciseIn.{u, v} C w ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G],
        C G → Cardinal.mk (Group.wordValues G w) < Cardinal.continuum.{u} →
          Finite (closedVerbalSubgroup G w) :=
  Iff.rfl

/-- Strong conciseness in a class is contravariant with respect to class inclusion. -/
theorem IsStronglyConciseIn.mono.{u, v}
    {C₁ C₂ : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop}
    (hC : ∀ (G : Type u) [Group G] [TopologicalSpace G], C₂ G → C₁ G) {α : Type v}
    {w : FreeGroup α} (hw : IsStronglyConciseIn.{u, v} C₁ w) :
    IsStronglyConciseIn.{u, v} C₂ w :=
  fun G _ _ _ _ _ hG₂ hlt ↦ hw G (hC G hG₂) hlt

/-- If `w` is strongly concise in `C`, then for every profinite group `G` in `C` with finitely many
`w`-values, the abstract verbal subgroup `Group.verbalSubgroup G {w}` is finite. -/
theorem IsStronglyConciseIn.finite_verbalSubgroup.{u, v}
    {C : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop} {α : Type v} {w : FreeGroup α}
    (hw : IsStronglyConciseIn.{u, v} C w) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hC : C G)
    (hfin : (Group.wordValues G w).Finite) :
    Finite (Group.verbalSubgroup G {w}) := by
  have instFinVal : Finite (Group.wordValues G w) := hfin.to_subtype
  have hlt : Cardinal.mk (Group.wordValues G w) < Cardinal.continuum.{u} := by
    have hlt_aleph0 : Cardinal.mk (Group.wordValues G w) < ℵ₀ := by
      rw [Cardinal.mk_lt_aleph0_iff]
      exact instFinVal
    exact hlt_aleph0.trans Cardinal.aleph0_lt_continuum.{u}
  have instFinClosed : Finite (closedVerbalSubgroup G w) := hw G hC hlt
  exact Finite.of_injective
    (Subgroup.inclusion (verbalSubgroup_le_closedVerbalSubgroup G w))
    (Subgroup.inclusion_injective _)

/-- Strong conciseness in `C` implies ordinary conciseness (`Group.IsConciseIn`) on all groups in
`Type u` admitting a profinite topology satisfying `C`. -/
theorem IsStronglyConciseIn.isConciseIn.{u, v}
    {C : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop} {α : Type v} {w : FreeGroup α}
    (hw : IsStronglyConciseIn.{u, v} C w) :
    Group.IsConciseIn.{u, v}
      (fun (G : Type u) [Group G] ↦
        ∃ (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
          (_ : TotallyDisconnectedSpace G), C G) w := by
  rintro G _ ⟨instTop, instTG, instComp, instTD, hC⟩ hfin
  exact hw.finite_verbalSubgroup G hC hfin

/-- A word `w : FreeGroup α` is *strongly concise* (in all profinite groups in `Type u`) if
whenever `Cardinal.mk (Group.wordValues G w) < Cardinal.continuum`, `closedVerbalSubgroup G w` is
finite (`[DeKlSh20]`). -/
def IsStronglyConcise.{u, v} {α : Type v} (w : FreeGroup α) : Prop :=
  IsStronglyConciseIn.{u, v} (fun _ _ _ ↦ True) w

/-- Definitional unfolding of `ProfiniteGrp.IsStronglyConcise`. -/
theorem isStronglyConcise_def.{u, v} {α : Type v} (w : FreeGroup α) :
    IsStronglyConcise.{u, v} w = IsStronglyConciseIn.{u, v} (fun _ _ _ ↦ True) w :=
  rfl

/-- Characterization of `ProfiniteGrp.IsStronglyConcise`. -/
@[simp, grind =]
theorem isStronglyConcise_iff.{u, v} {α : Type v} {w : FreeGroup α} :
    IsStronglyConcise.{u, v} w ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G],
        Cardinal.mk (Group.wordValues G w) < Cardinal.continuum.{u} →
          Finite (closedVerbalSubgroup G w) :=
  ⟨fun h G _ _ _ _ _ hlt ↦ h G trivial hlt, fun h G _ _ _ _ _ _ hlt ↦ h G hlt⟩

/-- If `w` is strongly concise, then every profinite group with finitely many `w`-values has finite
`Group.verbalSubgroup G {w}`. -/
theorem IsStronglyConcise.finite_verbalSubgroup.{u, v} {α : Type v} {w : FreeGroup α}
    (hw : IsStronglyConcise.{u, v} w) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hfin : (Group.wordValues G w).Finite) :
    Finite (Group.verbalSubgroup G {w}) :=
  IsStronglyConciseIn.finite_verbalSubgroup hw G trivial hfin

/-- Strong conciseness implies ordinary conciseness (`Group.IsConciseIn`) on all groups admitting a
profinite topology. -/
theorem IsStronglyConcise.isConciseIn.{u, v} {α : Type v} {w : FreeGroup α}
    (hw : IsStronglyConcise.{u, v} w) :
    Group.IsConciseIn.{u, v}
      (fun (G : Type u) [Group G] ↦
        ∃ (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
          (_ : TotallyDisconnectedSpace G), True) w :=
  IsStronglyConciseIn.isConciseIn hw

end StrongConcisenessDefs

/-! ### 2. Continuum Conjugacy-Class Dichotomy (`[DeKlSh20, Lemma 2.2]`) -/

section ContinuumDichotomy

private structure OpenSupData {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) where
  sub : OpenSubgroup G
  le : H ≤ sub.toSubgroup

private theorem exists_strict_openSubgroup_above {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {H : Subgroup G} (hH_closed : IsClosed (H : Set G)) (hH_not_open : ¬ IsOpen (H : Set G))
    (M : OpenSupData H) :
    ∃ (M' : OpenSupData H) (b : G),
      M'.sub ≤ M.sub ∧ b ∈ M.sub ∧ b ∉ M'.sub := by
  have hne : H ≠ M.sub.toSubgroup := fun heq ↦ hH_not_open (heq ▸ M.sub.isOpen)
  have hlt : H < M.sub.toSubgroup := lt_of_le_of_ne M.le hne
  obtain ⟨x, hxM, hxH⟩ := IsConcreteLE.exists_of_lt hlt
  have hinf := Subgroup.eq_iInf_sup_openNormalSubgroup H hH_closed
  have hxnot : x ∉ ⨅ U : OpenNormalSubgroup G, H ⊔ U.toSubgroup := hinf ▸ hxH
  rw [Subgroup.mem_iInf] at hxnot
  push Not at hxnot
  obtain ⟨U, hxU⟩ := hxnot
  have hsupOpen : IsOpen ((H ⊔ U.toSubgroup : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_right U.toOpenSubgroup.isOpen
  let U' : OpenSubgroup G := ⟨H ⊔ U.toSubgroup, hsupOpen⟩
  let M' : OpenSupData H := ⟨M.sub ⊓ U', le_inf M.le le_sup_left⟩
  refine ⟨M', x, inf_le_left, hxM, fun hxM' ↦ hxU ?_⟩
  exact (OpenSubgroup.mem_inf.mp hxM').2

private def treeCosetElt {G : Type*} [Group G] (b : ℕ → G) :
    (n : ℕ) → (Fin n → Bool) → G
  | 0, _ => 1
  | n + 1, σ => if σ (Fin.last n) then treeCosetElt b n (Fin.init σ) * b n else
      treeCosetElt b n (Fin.init σ)

private theorem treeCoset_succ_subset {G : Type*} [Group G] (K : ℕ → Subgroup G)
    (hK_anti : ∀ n, K (n + 1) ≤ K n) (b : ℕ → G) (hb_mem : ∀ n, b n ∈ K n)
    (n : ℕ) (σ : Fin (n + 1) → Bool) :
    treeCosetElt b (n + 1) σ • (K (n + 1) : Set G) ⊆
      treeCosetElt b n (Fin.init σ) • (K n : Set G) := by
  rintro _ ⟨k, hk, rfl⟩
  have hk_n : k ∈ K n := hK_anti n hk
  by_cases hσ : σ (Fin.last n) = true
  · refine ⟨b n * k, (K n).mul_mem (hb_mem n) hk_n, ?_⟩
    simp [treeCosetElt, hσ, mul_assoc]
  · refine ⟨k, hk_n, ?_⟩
    simp [treeCosetElt, hσ]

private theorem inv_mul_not_mem_of_first_diff {G : Type*} [Group G] (K : ℕ → Subgroup G)
    (b : ℕ → G) (hb_not : ∀ n, b n ∉ K (n + 1)) {n : ℕ}
    {σ τ : ℕ → Bool} (hagree : ∀ i < n, σ i = τ i) (hdiff : σ n ≠ τ n)
    {x y : G} (hx : x ∈ treeCosetElt b (n + 1) (fun i : Fin (n + 1) ↦ σ i.1) • (K (n + 1) : Set G))
    (hy : y ∈ treeCosetElt b (n + 1) (fun i : Fin (n + 1) ↦ τ i.1) • (K (n + 1) : Set G)) :
    x⁻¹ * y ∉ K (n + 1) := by
  rcases hx with ⟨k₁, hk₁, rfl⟩
  rcases hy with ⟨k₂, hk₂, rfl⟩
  simp only [smul_eq_mul]
  have hinit_eq : (Fin.init fun i : Fin (n + 1) ↦ σ i.1) =
      (Fin.init fun i : Fin (n + 1) ↦ τ i.1) := by
    funext i
    exact hagree i.1 i.2
  let a : G := treeCosetElt b n (Fin.init fun i : Fin (n + 1) ↦ σ i.1)
  have haτ : treeCosetElt b n (Fin.init fun i : Fin (n + 1) ↦ τ i.1) = a :=
    congrArg (treeCosetElt b n) hinit_eq.symm
  cases hσn : σ n <;> cases hτn : τ n
  · exact absurd (hσn.trans hτn.symm) hdiff
  · have hx_eq : treeCosetElt b (n + 1) (fun i : Fin (n + 1) ↦ σ i.1) = a := by
      simp [treeCosetElt, hσn, a]
    have hy_eq : treeCosetElt b (n + 1) (fun i : Fin (n + 1) ↦ τ i.1) = a * b n := by
      simp [treeCosetElt, hτn, haτ]
    rw [hx_eq, hy_eq]
    intro hmem
    have hprod : (a * k₁)⁻¹ * ((a * b n) * k₂) = k₁⁻¹ * b n * k₂ := by group
    rw [hprod] at hmem
    have hbn : b n ∈ K (n + 1) := by
      have h1 : k₁ * (k₁⁻¹ * b n * k₂) * k₂⁻¹ ∈ K (n + 1) :=
        (K (n + 1)).mul_mem ((K (n + 1)).mul_mem hk₁ hmem) ((K (n + 1)).inv_mem hk₂)
      simpa [mul_assoc] using h1
    exact hb_not n hbn
  · have hx_eq : treeCosetElt b (n + 1) (fun i : Fin (n + 1) ↦ σ i.1) = a * b n := by
      simp [treeCosetElt, hσn, a]
    have hy_eq : treeCosetElt b (n + 1) (fun i : Fin (n + 1) ↦ τ i.1) = a := by
      simp [treeCosetElt, hτn, haτ]
    rw [hx_eq, hy_eq]
    intro hmem
    have hprod : ((a * b n) * k₁)⁻¹ * (a * k₂) = k₁⁻¹ * (b n)⁻¹ * k₂ := by group
    rw [hprod] at hmem
    have hbn_inv : (b n)⁻¹ ∈ K (n + 1) := by
      have h1 : k₁ * (k₁⁻¹ * (b n)⁻¹ * k₂) * k₂⁻¹ ∈ K (n + 1) :=
        (K (n + 1)).mul_mem ((K (n + 1)).mul_mem hk₁ hmem) ((K (n + 1)).inv_mem hk₂)
      simpa [mul_assoc] using h1
    exact hb_not n ((K (n + 1)).inv_mem_iff.mp hbn_inv)
  · exact absurd (hσn.trans hτn.symm) hdiff

/-- **Continuum coset dichotomy (`[DeKlSh20, Lemma 2.2]`)**: if `H` is a closed subgroup of a
profinite group `G` that is not open, then the coset space `G ⧸ H` has cardinality at least
`Cardinal.continuum` (`2 ^ ℵ₀`). -/
theorem continuum_le_quotient_of_closed_not_isOpen.{u} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH_closed : IsClosed (H : Set G)) (hH_not_open : ¬ IsOpen (H : Set G)) :
    Cardinal.continuum.{u} ≤ Cardinal.mk (G ⧸ H) := by
  classical
  let next := fun M : OpenSupData H ↦ exists_strict_openSubgroup_above hH_closed hH_not_open M
  let step : OpenSupData H → OpenSupData H × G := fun M ↦
    ((next M).choose, (next M).choose_spec.choose)
  let seq : ℕ → OpenSupData H × G := Nat.rec (⟨⊤, le_top⟩, 1) fun _ p ↦ step p.1
  let K : ℕ → OpenSubgroup G := fun n ↦ (seq n).1.sub
  let b : ℕ → G := fun n ↦ (seq (n + 1)).2
  have hHK (n : ℕ) : H ≤ K n := (seq n).1.le
  have hK_anti (n : ℕ) : K (n + 1) ≤ K n :=
    (next (seq n).1).choose_spec.choose_spec.1
  have hb_mem (n : ℕ) : b n ∈ K n :=
    (next (seq n).1).choose_spec.choose_spec.2.1
  have hb_not (n : ℕ) : b n ∉ K (n + 1) :=
    (next (seq n).1).choose_spec.choose_spec.2.2
  let branchSet (σ : ℕ → Bool) (n : ℕ) : Set G :=
    treeCosetElt b n (fun i : Fin n ↦ σ i.1) • ((K n : Subgroup G) : Set G)
  have hbranch_ne (σ : ℕ → Bool) : (⋂ n, branchSet σ n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (branchSet σ) ?_ ?_ ?_ ?_
    · intro n
      have hinit : (Fin.init fun i : Fin (n + 1) ↦ σ i.1) = (fun i : Fin n ↦ σ i.1) :=
        funext fun _ ↦ rfl
      have hsub := treeCoset_succ_subset (fun m ↦ (K m : Subgroup G)) (fun m ↦ hK_anti m)
        b hb_mem n (fun i : Fin (n + 1) ↦ σ i.1)
      rw [hinit] at hsub
      exact hsub
    · intro n
      exact ⟨treeCosetElt b n (fun i : Fin n ↦ σ i.1), 1, (K n).one_mem, mul_one _⟩
    · exact ((K 0).isClosed.leftCoset _).isCompact
    · intro n
      exact (K n).isClosed.leftCoset _
  let x : (ℕ → Bool) → G := fun σ ↦ (hbranch_ne σ).choose
  have hx_mem (σ : ℕ → Bool) (n : ℕ) : x σ ∈ branchSet σ n :=
    Set.mem_iInter.mp (hbranch_ne σ).choose_spec n
  have hinj : Function.Injective (fun σ : ℕ → Bool ↦ (x σ : G ⧸ H)) := by
    intro σ τ hst
    by_contra hne
    have hex : ∃ n : ℕ, σ n ≠ τ n := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let n : ℕ := Nat.find hex
    have hagree : ∀ i < n, σ i = τ i := fun i hi ↦ by
      by_contra hdiff
      exact Nat.find_min hex hi hdiff
    have hdiff : σ n ≠ τ n := Nat.find_spec hex
    have hnotK : (x σ)⁻¹ * x τ ∉ K (n + 1) :=
      inv_mul_not_mem_of_first_diff (fun m ↦ (K m : Subgroup G)) b hb_not hagree hdiff
        (hx_mem σ (n + 1)) (hx_mem τ (n + 1))
    have hnotH : (x σ)⁻¹ * x τ ∉ H := fun hmem ↦ hnotK (hHK (n + 1) hmem)
    exact hnotH (QuotientGroup.eq.mp hst)
  have hlift_le : Cardinal.lift.{u, 0} (Cardinal.mk (ℕ → Bool)) ≤
      Cardinal.lift.{0, u} (Cardinal.mk (G ⧸ H)) :=
    Cardinal.lift_mk_le'.mpr ⟨⟨_, hinj⟩⟩
  have hmk_bool : Cardinal.mk (ℕ → Bool) = Cardinal.continuum.{0} := by
    simp [Cardinal.mk_pi, Cardinal.two_power_aleph0]
  rw [hmk_bool, Cardinal.lift_continuum.{u, 0}, Cardinal.lift_uzero] at hlift_le
  exact hlift_le

section ConjugacyOrbit

variable {G : Type*} [Group G]

/-- Canonical bijection between cosets `G ⧸ Subgroup.centralizer {g}` and the conjugacy class
`conjugatesOf g`, sending `(x : G ⧸ Subgroup.centralizer {g})` to `x * g * x⁻¹`. -/
noncomputable def quotientCentralizerEquivConjugatesOf (g : G) :
    G ⧸ Subgroup.centralizer ({g} : Set G) ≃ conjugatesOf g :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q (fun x ↦ ⟨x * g * x⁻¹, isConj_iff.mpr ⟨x, rfl⟩⟩) fun x y hxy ↦
      Subtype.ext <| by
        have hcomm : (x⁻¹ * y) * g = g * (x⁻¹ * y) :=
          Subgroup.mem_centralizer_singleton_iff.mp (QuotientGroup.leftRel_apply.mp hxy)
        calc
          x * g * x⁻¹ = x * (x⁻¹ * y * g * (x⁻¹ * y)⁻¹) * x⁻¹ := by
            rw [hcomm, mul_inv_cancel_right]
          _ = y * g * y⁻¹ := by group)
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hval : x * g * x⁻¹ = y * g * y⁻¹ := congrArg Subtype.val hq
      rw [QuotientGroup.eq, Subgroup.mem_centralizer_singleton_iff]
      calc
        x⁻¹ * y * g = x⁻¹ * (y * g * y⁻¹) * y := by group
        _ = x⁻¹ * (x * g * x⁻¹) * y := by rw [hval]
        _ = g * (x⁻¹ * y) := by group,
    fun z ↦ by
      obtain ⟨x, hx⟩ := isConj_iff.mp z.2
      exact ⟨QuotientGroup.mk x, Subtype.ext hx⟩⟩

/-- Evaluation of `ProfiniteGrp.quotientCentralizerEquivConjugatesOf` on a coset representative. -/
@[simp, grind =]
theorem quotientCentralizerEquivConjugatesOf_mk (g x : G) :
    (quotientCentralizerEquivConjugatesOf g (x : G ⧸ Subgroup.centralizer ({g} : Set G)) : G) =
      x * g * x⁻¹ :=
  rfl

/-- The cardinality of `G ⧸ Subgroup.centralizer {g}` equals the cardinality of `conjugatesOf g`. -/
theorem card_quotient_centralizer_eq_card_conjugatesOf (g : G) :
    Cardinal.mk (G ⧸ Subgroup.centralizer ({g} : Set G)) = Cardinal.mk (conjugatesOf g) :=
  Cardinal.mk_congr (quotientCentralizerEquivConjugatesOf g)

end ConjugacyOrbit

/-- In a profinite group `G`, if the conjugacy class `conjugatesOf g` has cardinality strictly less
than `Cardinal.continuum`, then the centralizer `Subgroup.centralizer {g}` is open in `G`. -/
theorem isOpen_centralizer_of_card_conjugatesOf_lt_continuum.{u} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {g : G} (hlt : Cardinal.mk (conjugatesOf g) < Cardinal.continuum.{u}) :
    IsOpen (Subgroup.centralizer ({g} : Set G) : Set G) := by
  by_contra hnot_open
  have hclosed : IsClosed (Subgroup.centralizer ({g} : Set G) : Set G) :=
    Set.isClosed_centralizer {g}
  have hle : Cardinal.continuum.{u} ≤ Cardinal.mk (G ⧸ Subgroup.centralizer ({g} : Set G)) :=
    continuum_le_quotient_of_closed_not_isOpen _ hclosed hnot_open
  rw [card_quotient_centralizer_eq_card_conjugatesOf] at hle
  exact (not_le_of_gt hlt) hle

/-- **Continuum conjugacy-class dichotomy (`[DeKlSh20, Lemma 2.2]`)**: in a profinite group `G`,
every element whose conjugacy class `conjugatesOf g` has cardinality strictly less than
`Cardinal.continuum` has a finite conjugacy class. -/
theorem finite_conjugatesOf_of_card_lt_continuum.{u} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {g : G} (hlt : Cardinal.mk (conjugatesOf g) < Cardinal.continuum.{u}) :
    (conjugatesOf g).Finite := by
  have hopen : IsOpen (Subgroup.centralizer ({g} : Set G) : Set G) :=
    isOpen_centralizer_of_card_conjugatesOf_lt_continuum hlt
  have instFinQuot : Finite (G ⧸ Subgroup.centralizer ({g} : Set G)) :=
    (Subgroup.centralizer ({g} : Set G)).quotient_finite_of_isOpen hopen
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (quotientCentralizerEquivConjugatesOf g))

end ContinuumDichotomy

/-! ### 3. Baire BFC Theorem and Strong Conciseness of `[x, y]` (`[DeKlSh20]`) -/

section BaireBFCAndCommutator

private theorem ncard_le_of_forall_fin_not_inj {G : Type*} [Group G] {x : G} {n : ℕ}
    (hfin : (conjugatesOf x).Finite)
    (hx : ∀ f : Fin (n + 1) → G, ∃ i j : Fin (n + 1), i ≠ j ∧
      f i * x * (f i)⁻¹ = f j * x * (f j)⁻¹) :
    (conjugatesOf x).ncard ≤ n := by
  classical
  by_contra hgt
  push Not at hgt
  have instFin : Finite (conjugatesOf x) := hfin.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (conjugatesOf x)
  have hcard : (conjugatesOf x).ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hm : n + 1 ≤ m := by omega
  let emb : Fin (n + 1) → conjugatesOf x := fun i ↦ e.symm (Fin.castLE hm i)
  have hemb_inj : Function.Injective emb :=
    e.symm.injective.comp (Fin.castLE_injective hm)
  choose f hf using fun i : Fin (n + 1) ↦ isConj_iff.mp (emb i).2
  obtain ⟨i, j, hij, hfeq⟩ := hx f
  apply hij
  apply hemb_inj
  apply Subtype.ext
  rw [← hf i, ← hf j, hfeq]

/-- **Baire BFC Theorem (`[DeKlSh20]`)**: if every element of a profinite group `G` has a finite
conjugacy class, then the conjugacy class sizes of `G` are uniformly bounded. -/
theorem bounded_conjugatesOf_of_forall_finite_conjugatesOf {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hfin : ∀ g : G, (conjugatesOf g).Finite) :
    ∃ M : ℕ, ∀ g : G, (conjugatesOf g).Finite ∧ Nat.card (conjugatesOf g) ≤ M := by
  classical
  let F : ℕ → Set G := fun n ↦
    {x : G | ∀ f : Fin (n + 1) → G,
      ∃ i j : Fin (n + 1), i ≠ j ∧ f i * x * (f i)⁻¹ = f j * x * (f j)⁻¹}
  have hF_closed (n : ℕ) : IsClosed (F n) := by
    have hset : F n = ⋂ f : Fin (n + 1) → G,
        ⋃ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 ≠ p.2),
          {x : G | f p.1 * x * (f p.1)⁻¹ = f p.2 * x * (f p.2)⁻¹} := by
      ext x
      simp [F]
    rw [hset]
    refine isClosed_iInter fun f ↦ isClosed_biUnion_finset fun p _ ↦ ?_
    refine isClosed_eq ?_ ?_ <;> fun_prop
  have hF_univ : (⋃ n, F n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨(conjugatesOf x).ncard, fun f ↦ ?_⟩
    let instFinX : Fintype (conjugatesOf x) := (hfin x).fintype
    let φ : Fin ((conjugatesOf x).ncard + 1) → conjugatesOf x :=
      fun i ↦ ⟨f i * x * (f i)⁻¹, isConj_iff.mpr ⟨f i, rfl⟩⟩
    have hnot_inj : ¬ Function.Injective φ := by
      intro hinj
      have hle := Fintype.card_le_of_injective φ hinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    exact ⟨i, j, hij_ne, congrArg Subtype.val hij_eq⟩
  have instNonemptyG : Nonempty G := ⟨1⟩
  obtain ⟨N, ⟨x₀, hx₀⟩⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_univ
  let W : Set G := (fun v : G ↦ x₀ * v) ⁻¹' interior (F N)
  have hW_open : IsOpen W := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have h1W : (1 : G) ∈ W := by simpa [W] using hx₀
  obtain ⟨V, hVW⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one hW_open h1W
  have hx₀v_le (v : G) (hv : v ∈ V) : (conjugatesOf (x₀ * v)).ncard ≤ N :=
    ncard_le_of_forall_fin_not_inj (hfin (x₀ * v)) (interior_subset (hVW hv))
  let C : Subgroup G := Subgroup.centralizer ({x₀} : Set G)
  have hC_pos : 0 < C.index := by
    rw [Subgroup.index_centralizer_eq_ncard]
    exact (Set.ncard_pos (hfin x₀)).mpr ⟨x₀, mem_conjugatesOf_self⟩
  have instC_fi : C.FiniteIndex := ⟨hC_pos.ne'⟩
  have instFinGC : Finite (G ⧸ C) := Subgroup.finite_quotient_of_finiteIndex
  have hv_le (v : G) (hv : v ∈ V) : (conjugatesOf v).ncard ≤ C.index * N := by
    let S : Set G := (fun y : G ↦ x₀ * y) ⁻¹' conjugatesOf (x₀ * v)
    have hS_inj : Function.Injective (fun y : G ↦ x₀ * y) := mul_right_injective x₀
    have hS_fin : S.Finite := (hfin (x₀ * v)).preimage hS_inj.injOn
    have hS_ncard : S.ncard ≤ N := by
      have himg : ((fun y : G ↦ x₀ * y) '' S).ncard ≤ (conjugatesOf (x₀ * v)).ncard :=
        Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hfin (x₀ * v))
      rw [Set.ncard_image_of_injective S hS_inj] at himg
      exact himg.trans (hx₀v_le v hv)
    let evalC : (G ⧸ C) × S → G := fun p ↦ p.1.out * p.2.1 * p.1.out⁻¹
    have hsub : conjugatesOf v ⊆ Set.range evalC := by
      intro y hy
      obtain ⟨g, rfl⟩ := isConj_iff.mp hy
      let q : G ⧸ C := g
      let c : G := q.out⁻¹ * g
      have hc : c ∈ C := QuotientGroup.eq.mp (Quotient.out_eq' q)
      have hcx₀ : c * x₀ * c⁻¹ = x₀ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp hc, mul_inv_cancel_right]
      have hmemS : c * v * c⁻¹ ∈ S := by
        refine isConj_iff.mpr ⟨c, ?_⟩
        calc
          c * (x₀ * v) * c⁻¹ = (c * x₀ * c⁻¹) * (c * v * c⁻¹) := by group
          _ = x₀ * (c * v * c⁻¹) := by rw [hcx₀]
      refine ⟨(q, ⟨c * v * c⁻¹, hmemS⟩), ?_⟩
      change q.out * (q.out⁻¹ * g * v * (q.out⁻¹ * g)⁻¹) * q.out⁻¹ = g * v * g⁻¹
      group
    have instFinS : Finite S := hS_fin.to_subtype
    have hrange_fin : (Set.range evalC).Finite := Set.finite_range evalC
    calc
      (conjugatesOf v).ncard ≤ (Set.range evalC).ncard := Set.ncard_le_ncard hsub hrange_fin
      _ = Nat.card (Set.range evalC) := (Nat.card_coe_set_eq _).symm
      _ ≤ Nat.card ((G ⧸ C) × S) := Finite.card_range_le evalC
      _ = Nat.card (G ⧸ C) * Nat.card S := Nat.card_prod _ _
      _ = C.index * S.ncard := by rw [← Subgroup.index_eq_card, Nat.card_coe_set_eq]
      _ ≤ C.index * N := Nat.mul_le_mul_left C.index hS_ncard
  have instFinGV : Finite (G ⧸ V.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen V.toSubgroup V.toOpenSubgroup.isOpen
  let _ : Fintype (G ⧸ V.toSubgroup) := Fintype.ofFinite _
  let M₀ : ℕ := ∑ q : G ⧸ V.toSubgroup, (conjugatesOf q.out).ncard
  refine ⟨M₀ * (C.index * N), fun g ↦ ⟨hfin g, ?_⟩⟩
  let q : G ⧸ V.toSubgroup := g
  let r : G := q.out
  let v : G := r⁻¹ * g
  have hv : v ∈ V := QuotientGroup.eq.mp (Quotient.out_eq' q)
  have hg_eq : g = r * v := (mul_inv_cancel_left r g).symm
  have hsub_mul : conjugatesOf g ⊆ conjugatesOf r * conjugatesOf v := by
    intro y hy
    obtain ⟨c, rfl⟩ := isConj_iff.mp hy
    refine ⟨c * r * c⁻¹, isConj_iff.mpr ⟨c, rfl⟩, c * v * c⁻¹, isConj_iff.mpr ⟨c, rfl⟩, ?_⟩
    calc
      c * r * c⁻¹ * (c * v * c⁻¹) = c * (r * v) * c⁻¹ := by group
      _ = c * g * c⁻¹ := by rw [← hg_eq]
  have hr_le : Nat.card (conjugatesOf r) ≤ M₀ := by
    rw [Nat.card_coe_set_eq]
    exact Finset.single_le_sum (f := fun x : G ⧸ V.toSubgroup ↦ (conjugatesOf x.out).ncard)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
  calc
    Nat.card (conjugatesOf g) ≤ Nat.card (conjugatesOf r * conjugatesOf v) :=
      Nat.card_mono ((hfin r).mul (hfin v)) hsub_mul
    _ ≤ Nat.card (conjugatesOf r) * Nat.card (conjugatesOf v) := Set.natCard_mul_le
    _ ≤ M₀ * (C.index * N) := by
      refine Nat.mul_le_mul hr_le ?_
      rw [Nat.card_coe_set_eq]
      exact hv_le v hv

/-- If the commutator set `commutatorSet G` of a profinite group `G` has cardinality strictly less
than `Cardinal.continuum`, then `_root_.commutator G` is finite (`[DeKlSh20]`). -/
theorem finite_commutator_of_card_commutatorSet_lt_continuum.{u} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hlt : Cardinal.mk (commutatorSet G) < Cardinal.continuum.{u}) :
    Finite (_root_.commutator G) := by
  have hconj_fin : ∀ g : G, (conjugatesOf g).Finite := fun g ↦ by
    refine finite_conjugatesOf_of_card_lt_continuum ?_
    have hsub : conjugatesOf g ⊆ (· * g) '' commutatorSet G :=
      Group.conjugatesOf_subset_image_mul_commutatorSet g
    have hcard_le : Cardinal.mk (conjugatesOf g) ≤ Cardinal.mk (commutatorSet G) :=
      (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le
    exact hcard_le.trans_lt hlt
  obtain ⟨M, hM⟩ := bounded_conjugatesOf_of_forall_finite_conjugatesOf hconj_fin
  exact Group.finite_commutator_of_bounded_conjugatesOf hM

/-- **Strong conciseness of `[x, y]` (`[DeKlSh20]`)**: the commutator word
`FreeGroup.commutatorWord` is strongly concise in the class of all profinite groups. -/
theorem isStronglyConcise_commutatorWord.{u} :
    IsStronglyConcise.{u, 0} FreeGroup.commutatorWord := by
  rw [isStronglyConcise_iff]
  intro G _ _ _ _ _ hlt
  rw [Group.wordValues_commutatorWord] at hlt
  have instFinComm : Finite (_root_.commutator G) :=
    finite_commutator_of_card_commutatorSet_lt_continuum hlt
  have instFinVerbal : Finite (Group.verbalSubgroup G {FreeGroup.commutatorWord}) := by
    rw [Group.verbalSubgroup_singleton_commutatorWord]
    exact instFinComm
  rw [closedVerbalSubgroup_eq_of_finite instFinVerbal]
  exact instFinVerbal

end BaireBFCAndCommutator

/-! ### 4. Prosoluble Series, Quotient Reductions, Open Centers, and Virtually Abelian Cores -/

section ProfiniteHelpers

/-- A compact topological group `G` is prosoluble
(`TauCeti.IsProC TauCeti.finiteGroupClassSolvable G`) if and only if every quotient
`G ⧸ U.toSubgroup` by an open normal subgroup `U` is solvable. -/
theorem isProSolvable_iff_forall_openNormalSubgroup.{u, w} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w} G ↔
      ∀ U : OpenNormalSubgroup G, Group.IsSolvable (G ⧸ U.toSubgroup) := by
  rw [TauCeti.isProC_iff]
  refine forall_congr' fun U ↦ ?_
  have instFin : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  rw [TauCeti.finiteGroupClassSolvable_memFinite_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨instFin, h⟩⟩

/-- A compact topological group `G` is prosoluble if every quotient `G ⧸ N` by a finite-index
closed normal subgroup `N` is solvable. -/
theorem isProSolvable_of_finite_quotient_isSolvable.{u, w} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (h : ∀ (N : Subgroup G) [N.Normal], IsClosed (N : Set G) → Finite (G ⧸ N) →
      Group.IsSolvable (G ⧸ N)) :
    TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w} G := by
  rw [isProSolvable_iff_forall_openNormalSubgroup]
  intro U
  exact h U.toSubgroup U.toOpenSubgroup.isClosed
    (Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen)

/-- Extension closure for `ProfiniteGrp.IsProC` along a closed normal subgroup `N` of a profinite
group `G`: if `N` and `G ⧸ N` are pro-`C`, then `G` is pro-`C`. -/
theorem isProC_of_closedNormalSubgroup.{u} {C : FiniteGrp.{u} → Prop}
    (hC : IsExtensionClosedVariety C) {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN_closed : IsClosed (N : Set G))
    (hN : IsProC C (ProfiniteGrp.of N)) (hQ : IsProC C (ProfiniteGrp.of (G ⧸ N))) :
    IsProC C (ProfiniteGrp.of G) := by
  have instCompN : CompactSpace N := isCompact_iff_compactSpace.mp hN_closed.isCompact
  have instTD_Q : TotallyDisconnectedSpace (G ⧸ N) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let f : ProfiniteGrp.of G ⟶ ProfiniteGrp.of (G ⧸ N) :=
    ProfiniteGrp.ofHom ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hker_eq : (kerClosedSubgroup f).toSubgroup = N := by
    rw [kerClosedSubgroup_toSubgroup]
    exact QuotientGroup.ker_mk' N
  let eker : ProfiniteGrp.of N ≅ kerProfiniteGrp f :=
    ContinuousMulEquiv.toProfiniteGrpIso
      { toMulEquiv := MulEquiv.subgroupCongr hker_eq.symm
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact isProC_of_surjective_of_isProC_ker hC f (QuotientGroup.mk'_surjective N)
    ((isProC_congr hC eker).mp hN) hQ

/-- If a profinite group `G` admits a finite monotone chain `S : Fin (k + 1) → Subgroup G` of
closed normal subgroups from `⊥` to `⊤` whose successive quotients
`↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)` are all prosoluble, then `G` is prosoluble. -/
theorem isProSolvable_of_closed_normal_series.{u, w} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {k : ℕ}
    (S : Fin (k + 1) → Subgroup G) (hmono : Monotone S) (hbot : S 0 = ⊥)
    (htop : S (Fin.last k) = ⊤) (hnorm : ∀ i, (S i).Normal)
    (hclosed : ∀ i, IsClosed (S i : Set G))
    (hfactor : ∀ i : Fin k,
      TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w}
        (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))) :
    TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w} G := by
  let C : FiniteGrp.{u} → Prop := fun H ↦ TauCeti.finiteGroupClassSolvable.{u}.mem H
  have hC : IsExtensionClosedVariety C :=
    isExtensionClosedVariety_finiteGroupClass TauCeti.finiteGroupClassSolvable.{u}
  have htau_to_proC : ∀ {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
      [CompactSpace X] [TotallyDisconnectedSpace X],
      TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w} X → IsProC C (ProfiniteGrp.of X) := by
    intro X _ _ _ _ _ hX
    rw [isProC_iff_tauCeti TauCeti.finiteGroupClassSolvable.{u},
      isProSolvable_iff_forall_openNormalSubgroup]
    exact isProSolvable_iff_forall_openNormalSubgroup.mp hX
  have hind : ∀ j : ℕ, ∀ hj : j ≤ k, IsProC C (ProfiniteGrp.of ↥(S ⟨j, Nat.lt_succ_of_le hj⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have instComp0 : CompactSpace ↥(S 0) :=
        isCompact_iff_compactSpace.mp (hclosed 0).isCompact
      rw [isProC_iff_tauCeti TauCeti.finiteGroupClassSolvable.{u},
        isProSolvable_iff_forall_openNormalSubgroup]
      intro U
      have hS0 : S ⟨0, Nat.lt_succ_of_le hj⟩ = ⊥ := hbot
      have instSub : Subsingleton ↥(S ⟨0, Nat.lt_succ_of_le hj⟩) := by
        rw [hS0]
        infer_instance
      have instSubQ : Subsingleton (↥(S ⟨0, Nat.lt_succ_of_le hj⟩) ⧸ U.toSubgroup) :=
        ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
          congrArg QuotientGroup.mk (Subsingleton.elim x y)⟩
      infer_instance
    | succ j ih =>
      intro hj
      let i : Fin k := ⟨j, hj⟩
      have hj_le : j ≤ k := Nat.le_of_lt hj
      have hA_proC : IsProC C (ProfiniteGrp.of ↥(S i.castSucc)) := ih hj_le
      have instCompB : CompactSpace ↥(S i.succ) :=
        isCompact_iff_compactSpace.mp (hclosed i.succ).isCompact
      have instCompA : CompactSpace ↥(S i.castSucc) :=
        isCompact_iff_compactSpace.mp (hclosed i.castSucc).isCompact
      let N : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have instNormN : N.Normal := (hnorm i.castSucc).subgroupOf (S i.succ)
      have hN_closed : IsClosed (N : Set ↥(S i.succ)) :=
        (hclosed i.castSucc).preimage continuous_subtype_val
      have hleAB : S i.castSucc ≤ S i.succ := hmono (Fin.castSucc_le_succ i)
      let eNA : ProfiniteGrp.of ↥N ≅ ProfiniteGrp.of ↥(S i.castSucc) :=
        ContinuousMulEquiv.toProfiniteGrpIso
          { toMulEquiv := Subgroup.subgroupOfEquivOfLe hleAB
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun :=
              ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
      have hN_proC : IsProC C (ProfiniteGrp.of ↥N) :=
        (isProC_congr hC eNA).mpr hA_proC
      have instTD_Q : TotallyDisconnectedSpace (↥(S i.succ) ⧸ N) :=
        TauCeti.QuotientGroup.instTotallyDisconnectedSpace
      have hQ_proC : IsProC C (ProfiniteGrp.of (↥(S i.succ) ⧸ N)) := htau_to_proC (hfactor i)
      exact isProC_of_closedNormalSubgroup hC N hN_closed hN_proC hQ_proC
  have htop_proC : IsProC C (ProfiniteGrp.of ↥(S (Fin.last k))) := hind k le_rfl
  have instCompTop : CompactSpace ↥(S (Fin.last k)) :=
    isCompact_iff_compactSpace.mp (hclosed (Fin.last k)).isCompact
  let eTop : ProfiniteGrp.of ↥(S (Fin.last k)) ≅ ProfiniteGrp.of G :=
    ContinuousMulEquiv.toProfiniteGrpIso
      { toMulEquiv := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
  have hG_proC : IsProC C (ProfiniteGrp.of G) := (isProC_congr hC eTop).mp htop_proC
  rw [isProC_iff_tauCeti TauCeti.finiteGroupClassSolvable.{u},
    isProSolvable_iff_forall_openNormalSubgroup] at hG_proC
  exact isProSolvable_iff_forall_openNormalSubgroup.mpr hG_proC

/-- A profinite group `G` satisfies a group identity `w : FreeGroup α` if and only if every
quotient `G ⧸ U.toSubgroup` by an open normal subgroup `U` satisfies `w`. -/
theorem satisfiesIdentity_iff_forall_openNormalSubgroup_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {α : Type*} (w : FreeGroup α) :
    Group.SatisfiesIdentity G w ↔
      ∀ U : OpenNormalSubgroup G, Group.SatisfiesIdentity (G ⧸ U.toSubgroup) w := by
  constructor
  · intro h U
    exact h.of_surjective (QuotientGroup.mk' U.toSubgroup)
      (QuotientGroup.mk'_surjective U.toSubgroup)
  · intro h g
    refine Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, FreeGroup.map_evalWord]
    exact h U (QuotientGroup.mk' U.toSubgroup ∘ g)

/-- If every open normal quotient `G ⧸ U.toSubgroup` of a profinite group `G` is commutative, then
`G` itself is commutative (`IsMulCommutative G`). -/
theorem isMulCommutative_of_forall_openNormalSubgroup_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (h : ∀ U : OpenNormalSubgroup G, IsMulCommutative (G ⧸ U.toSubgroup)) :
    IsMulCommutative G := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  rw [← commutatorElement_eq_one_iff_mul_comm]
  refine Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
    map_commutatorElement (QuotientGroup.mk' U.toSubgroup) x y,
    commutatorElement_eq_one_iff_mul_comm]
  have instCommU : IsMulCommutative (G ⧸ U.toSubgroup) := h U
  exact mul_comm' _ _

/-- If `G` is a prosoluble profinite group satisfying
`_root_.commutator G ≤ (Subgroup.derivedSeries G 2).topologicalClosure` (equivalently, the closed
derived subgroup equals the closed second derived subgroup), then `G` is commutative. -/
theorem isMulCommutative_of_commutator_le_topologicalClosure_derivedTwo.{u, w} {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hsolv : TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w} G)
    (hle : _root_.commutator G ≤ (Subgroup.derivedSeries G 2).topologicalClosure) :
    IsMulCommutative G := by
  refine isMulCommutative_of_forall_openNormalSubgroup_quotient fun U ↦ ?_
  have hQ_solv : Group.IsSolvable (G ⧸ U.toSubgroup) :=
    (isProSolvable_iff_forall_openNormalSubgroup.mp hsolv) U
  let π := QuotientGroup.mk' U.toSubgroup
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective U.toSubgroup
  have hmap_le : (_root_.commutator G).map π ≤ (Subgroup.derivedSeries G 2).map π := by
    refine (Subgroup.map_mono hle).trans_eq ?_
    exact Subgroup.map_topologicalClosure_quotient_eq (Subgroup.derivedSeries G 2) U
  have hQ_le : Subgroup.derivedSeries (G ⧸ U.toSubgroup) 1 ≤
      Subgroup.derivedSeries (G ⧸ U.toSubgroup) 2 := by
    rw [← Subgroup.map_derivedSeries_eq hπ 1, ← Subgroup.map_derivedSeries_eq hπ 2,
      Subgroup.derivedSeries_one]
    exact hmap_le
  have hstep : ∀ n : ℕ,
      Subgroup.derivedSeries (G ⧸ U.toSubgroup) 1 ≤
        Subgroup.derivedSeries (G ⧸ U.toSubgroup) (n + 1) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ]
      exact hQ_le.trans (by
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
        exact Subgroup.commutator_mono ih ih)
  obtain ⟨m, hm⟩ := (Group.isSolvable_def (G ⧸ U.toSubgroup)).mp hQ_solv
  have h1_bot : Subgroup.derivedSeries (G ⧸ U.toSubgroup) 1 = ⊥ :=
    le_bot_iff.mp ((hstep m).trans (by
      rw [← hm]
      exact Subgroup.derivedSeries_antitone _ (Nat.le_add_right m 1)))
  rw [Subgroup.derivedSeries_one, _root_.commutator_eq_bot_iff] at h1_bot
  exact h1_bot

/-- The topological closure of any term `Subgroup.derivedSeries G n` in a topological group is
normal. -/
instance instNormalTopologicalClosureDerivedSeries (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) : (Subgroup.derivedSeries G n).topologicalClosure.Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- For any topological group `G`, the quotient
`G ⧸ (Subgroup.derivedSeries G 2).topologicalClosure` is metabelian. -/
theorem isMetabelian_quotient_topologicalClosure_derivedTwo (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    Group.IsMetabelian (G ⧸ (Subgroup.derivedSeries G 2).topologicalClosure) := by
  refine ⟨?_⟩
  rw [Subgroup.derivedSeries_quotient_eq_bot_iff]
  exact Subgroup.le_topologicalClosure _

/-- In a compact topological group `G`, if `Subgroup.center G` is open in `G`, then the derived
subgroup `_root_.commutator G` is finite (via Schur's theorem). -/
theorem finite_commutator_of_isOpen_center {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G]
    (hopen : IsOpen (Subgroup.center G : Set G)) :
    Finite (_root_.commutator G) := by
  have instFinQuot : Finite (G ⧸ Subgroup.center G) :=
    (Subgroup.center G).quotient_finite_of_isOpen hopen
  exact Subgroup.instFiniteCommutatorOfFiniteQuotientCenter

/-- Any open commutative subgroup `A` of a compact topological group `G` contains an open normal
commutative subgroup `N : OpenNormalSubgroup G` (its `normalCore`). -/
theorem exists_openNormalSubgroup_isMulCommutative_of_isOpen {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (A : Subgroup G) (hA_open : IsOpen (A : Set G)) (hA_comm : IsMulCommutative A) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ A ∧ IsMulCommutative N.toSubgroup := by
  have hA_closed : IsClosed (A : Set G) := A.isClosed_of_isOpen hA_open
  have instFinQ : Finite (G ⧸ A) := A.quotient_finite_of_isOpen hA_open
  have instFinIdxA : A.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have instFinIdxCore : A.normalCore.FiniteIndex := inferInstance
  have hCore_closed : IsClosed (A.normalCore : Set G) := A.normalCore_isClosed hA_closed
  have hCore_open : IsOpen (A.normalCore : Set G) :=
    A.normalCore.isOpen_of_isClosed_of_finiteIndex hCore_closed
  have hCore_comm : IsMulCommutative A.normalCore :=
    ⟨⟨fun a b ↦ Subtype.ext <| congrArg (Subtype.val : A → G) <|
      mul_comm' (⟨a.1, A.normalCore_le a.2⟩ : A) ⟨b.1, A.normalCore_le b.2⟩⟩⟩
  exact ⟨⟨⟨A.normalCore, hCore_open⟩, A.normalCore_normal⟩, A.normalCore_le, hCore_comm⟩

/-- In a Hausdorff topological group `G`, if `G` admits a finite-index commutative subgroup (i.e.,
`G` is virtually abelian), then `G` admits an open normal commutative subgroup
`N : OpenNormalSubgroup G`. -/
theorem exists_openNormalSubgroup_isMulCommutative_of_isVirtuallyAbelian {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hva : ∃ A : Subgroup G, A.FiniteIndex ∧ IsMulCommutative A) :
    ∃ N : OpenNormalSubgroup G, IsMulCommutative N.toSubgroup := by
  obtain ⟨A, instFinIdxA, instCommA⟩ := hva
  let B : Subgroup G := A.topologicalClosure
  have instFinIdxB : B.FiniteIndex := Subgroup.finiteIndex_of_le A.le_topologicalClosure
  have hB_closed : IsClosed (B : Set G) := Subgroup.isClosed_topologicalClosure A
  have instCommB : IsMulCommutative B := Subgroup.isMulCommutative_topologicalClosure A
  have instFinIdxCore : B.normalCore.FiniteIndex := inferInstance
  have hCore_closed : IsClosed (B.normalCore : Set G) := B.normalCore_isClosed hB_closed
  have hCore_open : IsOpen (B.normalCore : Set G) :=
    B.normalCore.isOpen_of_isClosed_of_finiteIndex hCore_closed
  have hCore_comm : IsMulCommutative B.normalCore :=
    ⟨⟨fun a b ↦ Subtype.ext <| congrArg (Subtype.val : B → G) <|
      mul_comm' (⟨a.1, B.normalCore_le a.2⟩ : B) ⟨b.1, B.normalCore_le b.2⟩⟩⟩
  exact ⟨⟨⟨B.normalCore, hCore_open⟩, B.normalCore_normal⟩, hCore_comm⟩

end ProfiniteHelpers

/-! ### 5. `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` finite profinite witness: `Multiplicative (ZMod 2)` is nontrivial, profinite,
prosoluble, and has trivial finite closed commutator subgroup. -/
theorem zmodTwo_proSolvable_commutator_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Finite (Multiplicative (ZMod 2)) ∧
      TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{0} (Multiplicative (ZMod 2)) ∧
      closedVerbalSubgroup (Multiplicative (ZMod 2)) FreeGroup.commutatorWord = ⊥ := by
  have hsolv : TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{0} (Multiplicative (ZMod 2)) := by
    rw [isProSolvable_iff_forall_openNormalSubgroup]
    intro U
    infer_instance
  have hbot : closedVerbalSubgroup (Multiplicative (ZMod 2)) FreeGroup.commutatorWord = ⊥ := by
    rw [closedVerbalSubgroup_eq_bot_iff_satisfiesIdentity,
      Group.satisfiesIdentity_commutatorWord_iff_mul_comm]
    exact fun x y ↦ mul_comm x y
  exact ⟨inferInstance, inferInstance, hsolv, hbot⟩

/-- `[Nontrivial]` infinite non-abelian prosoluble witness: the product
`ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (DihedralGroup 3)) × (ℕ → Multiplicative (ZMod 2))` is
infinite, non-abelian, prosoluble, has open center, finite nontrivial commutator subgroup, and an
open normal commutative subgroup. -/
theorem dihedralThree_prod_cantor_proSolvable_openCenter_witness :
    let D := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (DihedralGroup 3))
    let G := D × (ℕ → Multiplicative (ZMod 2))
    Nontrivial G ∧ Infinite G ∧ ¬ IsMulCommutative G ∧
      TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{0} G ∧
      IsOpen (Subgroup.center G : Set G) ∧
      Finite (closedVerbalSubgroup G FreeGroup.commutatorWord) ∧
      closedVerbalSubgroup G FreeGroup.commutatorWord ≠ ⊥ ∧
      ∃ N : OpenNormalSubgroup G, IsMulCommutative N.toSubgroup := by
  let D := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (DihedralGroup 3))
  let C := ℕ → Multiplicative (ZMod 2)
  let G := D × C
  have instFinD : Finite D := show Finite (DihedralGroup 3) from inferInstance
  have instDiscD : DiscreteTopology D := Finite.instDiscreteTopology
  have instNontriv : Nontrivial G := by
    refine ⟨⟨((DihedralGroup.r 1 : D), 1), (1, 1), fun h ↦ ?_⟩⟩
    exact (by decide : (DihedralGroup.r (1 : ZMod 3) : DihedralGroup 3) ≠ 1) (congrArg Prod.fst h)
  have instInf : Infinite G := by
    refine Infinite.of_injective (fun (n : ℕ) ↦ ((1 : D), fun k ↦
      if k = n then Multiplicative.ofAdd (1 : ZMod 2) else 1)) fun m n hmn ↦ ?_
    by_contra hne
    have h0 := congrFun (congrArg Prod.snd hmn) m
    simp only [↓reduceIte, hne] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (Multiplicative.toAdd (α := ZMod 2)) h0)
  have hnc : ¬ IsMulCommutative G := fun hcomm_inst ↦ by
    have hcomm := @mul_comm' G _ hcomm_inst
      ((DihedralGroup.r (1 : ZMod 3) : D), (1 : C))
      ((DihedralGroup.sr (0 : ZMod 3) : D), (1 : C))
    exact (by decide : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1) (congrArg Prod.fst hcomm)
  have hA_open : IsOpen (({1} : Set D) ×ˢ (Set.univ : Set C)) :=
    (isOpen_discrete _).prod isOpen_univ
  have hA_le : (Subgroup.prod (⊥ : Subgroup D) (⊤ : Subgroup C)) ≤ Subgroup.center G := by
    rintro ⟨d, f⟩ ⟨hd, _⟩
    change d ∈ (⊥ : Subgroup D) at hd
    rw [Subgroup.mem_bot] at hd
    subst hd
    rw [Subgroup.mem_center_iff]
    rintro ⟨d', f'⟩
    ext <;> simp [mul_comm]
  have hcenter_open : IsOpen (Subgroup.center G : Set G) :=
    Subgroup.isOpen_mono hA_le hA_open
  have instFinComm : Finite (_root_.commutator G) :=
    finite_commutator_of_isOpen_center hcenter_open
  have instFinClosed : Finite (closedVerbalSubgroup G FreeGroup.commutatorWord) := by
    rw [closedVerbalSubgroup_eq_of_finite (by
      rw [Group.verbalSubgroup_singleton_commutatorWord]
      exact instFinComm), Group.verbalSubgroup_singleton_commutatorWord]
    exact instFinComm
  have hclosed_ne : closedVerbalSubgroup G FreeGroup.commutatorWord ≠ ⊥ := fun hbot ↦
    hnc ((closedVerbalSubgroup_eq_bot_iff_satisfiesIdentity FreeGroup.commutatorWord).mp hbot |>
      Group.satisfiesIdentity_commutatorWord_iff_mul_comm.mp |> fun h ↦ ⟨⟨h⟩⟩)
  have hsolv : TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{0} G := by
    rw [isProSolvable_iff_forall_openNormalSubgroup]
    intro U
    let f : G →* G ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
    have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective U.toSubgroup
    let N : Subgroup (G ⧸ U.toSubgroup) :=
      (Subgroup.prod (⊥ : Subgroup D) (⊤ : Subgroup C)).map f
    have instNormN : N.Normal := by
      have hnormBotTop : (Subgroup.prod (⊥ : Subgroup D) (⊤ : Subgroup C)).Normal :=
        inferInstance
      exact hnormBotTop.map f hsurj
    have instCommN : IsMulCommutative N := ⟨⟨fun a b ↦ Subtype.ext <| by
      obtain ⟨⟨d₁, c₁⟩, ⟨hd₁, _⟩, ha⟩ := a.2
      obtain ⟨⟨d₂, c₂⟩, ⟨hd₂, _⟩, hb⟩ := b.2
      change d₁ ∈ (⊥ : Subgroup D) at hd₁
      change d₂ ∈ (⊥ : Subgroup D) at hd₂
      rw [Subgroup.mem_bot] at hd₁ hd₂
      subst hd₁ hd₂
      change (a : G ⧸ U.toSubgroup) * b = b * a
      rw [← ha, ← hb, ← map_mul, ← map_mul]
      congr 1
      refine Prod.ext (one_mul (1 : D)) (funext fun i ↦ ?_)
      exact mul_comm (c₁ i) (c₂ i)⟩⟩
    have instSolvN : Group.IsSolvable N := inferInstance
    let q : D →* (G ⧸ U.toSubgroup) ⧸ N :=
      (QuotientGroup.mk' N).comp (f.comp (MonoidHom.inl D C))
    have hq_surj : Function.Surjective q := fun z ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
      obtain ⟨⟨d, c⟩, rfl⟩ := hsurj y
      refine ⟨d, ?_⟩
      change QuotientGroup.mk (f (d, 1)) = QuotientGroup.mk (f (d, c))
      rw [QuotientGroup.eq]
      have hdiff : (f (d, 1))⁻¹ * f (d, c) = f (1, c) := by
        rw [← map_inv, ← map_mul]
        congr 1
        exact Prod.ext (inv_mul_cancel d) (by
          change (1 : C)⁻¹ * c = c
          rw [inv_one, one_mul])
      rw [hdiff]
      exact ⟨(1, c), ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top c⟩, rfl⟩
    have instMetD : Group.IsMetabelian D := DihedralGroup.isMetabelian_three
    have instSolvD : Group.IsSolvable D := inferInstance
    have instSolvQ : Group.IsSolvable ((G ⧸ U.toSubgroup) ⧸ N) :=
      Group.isSolvable_of_surjective hq_surj
    exact (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨instSolvN, instSolvQ⟩
  have hVA : ∃ N : OpenNormalSubgroup G, IsMulCommutative N.toSubgroup := by
    have hA_comm : IsMulCommutative (Subgroup.prod (⊥ : Subgroup D) (⊤ : Subgroup C)) :=
      ⟨⟨fun a b ↦ Subtype.ext <| by
        have ha1 : a.1.1 = 1 := Subgroup.mem_bot.mp a.2.1
        have hb1 : b.1.1 = 1 := Subgroup.mem_bot.mp b.2.1
        refine Prod.ext (by simp [ha1, hb1]) (funext fun i ↦ ?_)
        exact mul_comm (a.1.2 i) (b.1.2 i)⟩⟩
    obtain ⟨N, -, hN⟩ := exists_openNormalSubgroup_isMulCommutative_of_isOpen _ hA_open hA_comm
    exact ⟨N, hN⟩
  exact ⟨instNontriv, instInf, hnc, hsolv, hcenter_open, instFinClosed, hclosed_ne, hVA⟩

/-- Sharpness witness for `ProfiniteGrp.continuum_le_quotient_of_closed_not_isOpen`: in the
Cantor group `ℕ → Multiplicative (ZMod 2)`, the trivial subgroup `⊥` is closed and not open, and
the quotient `(ℕ → Multiplicative (ZMod 2)) ⧸ ⊥` has cardinality exactly `Cardinal.continuum`. -/
theorem cantor_bot_quotient_continuum_sharpness_witness :
    let G := ℕ → Multiplicative (ZMod 2)
    IsClosed ((⊥ : Subgroup G) : Set G) ∧
      ¬ IsOpen ((⊥ : Subgroup G) : Set G) ∧
      Cardinal.mk (G ⧸ (⊥ : Subgroup G)) = Cardinal.continuum.{0} := by
  let G := ℕ → Multiplicative (ZMod 2)
  have hclosed : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have hmkG : Cardinal.mk G = Cardinal.continuum.{0} := by
    have hcard_zmod : Cardinal.mk (Multiplicative (ZMod 2)) = 2 := by
      rw [Cardinal.mk_congr Multiplicative.toAdd, Cardinal.mk_fintype, ZMod.card]
      norm_num
    change Cardinal.mk (ℕ → Multiplicative (ZMod 2)) = Cardinal.continuum.{0}
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat, hcard_zmod, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  have hmkQ : Cardinal.mk (G ⧸ (⊥ : Subgroup G)) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_congr QuotientGroup.quotientBot.toEquiv, hmkG]
  have hnot_open : ¬ IsOpen ((⊥ : Subgroup G) : Set G) := by
    intro hopen
    have instFin : Finite (G ⧸ (⊥ : Subgroup G)) :=
      (⊥ : Subgroup G).quotient_finite_of_isOpen hopen
    have hlt : Cardinal.mk (G ⧸ (⊥ : Subgroup G)) < Cardinal.continuum.{0} :=
      (Cardinal.mk_lt_aleph0_iff.mpr instFin).trans Cardinal.aleph0_lt_continuum.{0}
    rw [hmkQ] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hclosed, hnot_open, hmkQ⟩

/-- Sharpness witness for `< Cardinal.continuum` in
`ProfiniteGrp.finite_conjugatesOf_of_card_lt_continuum` and
`ProfiniteGrp.isStronglyConcise_commutatorWord`: in the countable product
`ProfiniteGrp.pi (fun _ : ℕ ↦ ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (DihedralGroup 3)))`,
an element with diagonal value `DihedralGroup.r 1` has conjugacy class of cardinality
`Cardinal.continuum` (which is infinite), and `FreeGroup.commutatorWord` takes `Cardinal.continuum`
values with infinite closed verbal subgroup. -/
theorem pi_dihedralThree_lt_continuum_sharpness_witness :
    let D := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (DihedralGroup 3))
    let G := ProfiniteGrp.pi (fun _ : ℕ ↦ D)
    let g : G := fun _ ↦ (DihedralGroup.r 1 : D)
    Cardinal.mk (conjugatesOf g) = Cardinal.continuum.{0} ∧
      ¬ (conjugatesOf g).Finite ∧
      Cardinal.mk (Group.wordValues G FreeGroup.commutatorWord) = Cardinal.continuum.{0} ∧
      ¬ Finite (closedVerbalSubgroup G FreeGroup.commutatorWord) := by
  let D := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (DihedralGroup 3))
  let G := ProfiniteGrp.pi (fun _ : ℕ ↦ D)
  let g : G := fun _ ↦ (DihedralGroup.r 1 : D)
  have hmkG : Cardinal.mk G = Cardinal.continuum.{0} := by
    have hcardD : Cardinal.mk D = (6 : Cardinal.{0}) := by
      change Cardinal.mk (DihedralGroup 3) = (6 : Cardinal.{0})
      rw [Cardinal.mk_fintype, DihedralGroup.card]
      norm_num
    change Cardinal.mk (ℕ → D) = Cardinal.continuum.{0}
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat, hcardD,
      Cardinal.lift_ofNat, Cardinal.lift_aleph0]
    simpa using Cardinal.nat_power_aleph0 (by decide : 2 ≤ 6)
  let r1 : D := DihedralGroup.r (1 : ZMod 3)
  let r2 : D := DihedralGroup.r (2 : ZMod 3)
  let sr0 : D := DihedralGroup.sr (0 : ZMod 3)
  let f : (ℕ → Bool) → G := fun σ n ↦
    if σ n then sr0 else (1 : D)
  have hf_true (σ : ℕ → Bool) {n : ℕ} (h : σ n = true) : f σ n = sr0 := by
    simp [f, h]
  have hf_false (σ : ℕ → Bool) {n : ℕ} (h : σ n = false) : f σ n = (1 : D) := by
    simp [f, h]
  have hr_ne : r2 ≠ r1 :=
    show (DihedralGroup.r (2 : ZMod 3) : DihedralGroup 3) ≠ DihedralGroup.r 1 by decide
  have hr1_ne1 : r1 ≠ (1 : D) :=
    show (DihedralGroup.r (1 : ZMod 3) : DihedralGroup 3) ≠ 1 by decide
  have hconj_eq_true : sr0 * r1 * sr0⁻¹ = r2 :=
    (by decide : (DihedralGroup.sr (0 : ZMod 3)) * DihedralGroup.r 1 *
      (DihedralGroup.sr (0 : ZMod 3))⁻¹ = DihedralGroup.r 2)
  have hcomm_eq_true : ⁅sr0, r1⁆ = r1 :=
    show ⁅DihedralGroup.sr (0 : ZMod 3), DihedralGroup.r (1 : ZMod 3)⁆ =
      DihedralGroup.r 1 by decide
  have hinj_conj : Function.Injective (fun σ : ℕ → Bool ↦
      (⟨f σ * g * (f σ)⁻¹, isConj_iff.mpr ⟨f σ, rfl⟩⟩ : conjugatesOf g)) := by
    intro σ τ hst
    funext n
    have hn : f σ n * g n * (f σ n)⁻¹ = f τ n * g n * (f τ n)⁻¹ :=
      congrFun (congrArg Subtype.val hst) n
    have hgn : g n = r1 := rfl
    cases hσ : σ n <;> cases hτ : τ n
    · rfl
    · rw [hf_false σ hσ, hf_true τ hτ, hgn, one_mul, inv_one, mul_one, hconj_eq_true] at hn
      exact absurd hn.symm hr_ne
    · rw [hf_true σ hσ, hf_false τ hτ, hgn, one_mul, inv_one, mul_one, hconj_eq_true] at hn
      exact absurd hn hr_ne
    · rfl
  have hmk_bool : Cardinal.mk (ℕ → Bool) = Cardinal.continuum.{0} := by
    simp [Cardinal.mk_pi, Cardinal.two_power_aleph0]
  have hconj_eq : Cardinal.mk (conjugatesOf g) = Cardinal.continuum.{0} := by
    refine le_antisymm ?_ ?_
    · exact (Cardinal.mk_set_le (conjugatesOf g)).trans hmkG.le
    · rw [← hmk_bool]
      exact Cardinal.mk_le_of_injective hinj_conj
  have hconj_not_fin : ¬ (conjugatesOf g).Finite := by
    intro hfin
    have instFin : Finite (conjugatesOf g) := hfin.to_subtype
    have hlt : Cardinal.mk (conjugatesOf g) < Cardinal.continuum.{0} :=
      (Cardinal.mk_lt_aleph0_iff.mpr instFin).trans Cardinal.aleph0_lt_continuum.{0}
    rw [hconj_eq] at hlt
    exact lt_irrefl _ hlt
  have hinj_comm : Function.Injective (fun σ : ℕ → Bool ↦
      (⟨⁅f σ, g⁆, f σ, g, rfl⟩ : commutatorSet G)) := by
    intro σ τ hst
    funext n
    have hn : ⁅f σ n, g n⁆ = ⁅f τ n, g n⁆ := congrFun (congrArg Subtype.val hst) n
    have hgn : g n = r1 := rfl
    cases hσ : σ n <;> cases hτ : τ n
    · rfl
    · rw [hf_false σ hσ, hf_true τ hτ, hgn, commutatorElement_one_left, hcomm_eq_true] at hn
      exact absurd hn.symm hr1_ne1
    · rw [hf_true σ hσ, hf_false τ hτ, hgn, commutatorElement_one_left, hcomm_eq_true] at hn
      exact absurd hn hr1_ne1
    · rfl
  have hcomm_eq : Cardinal.mk (Group.wordValues G FreeGroup.commutatorWord) =
      Cardinal.continuum.{0} := by
    rw [Group.wordValues_commutatorWord]
    refine le_antisymm ?_ ?_
    · exact (Cardinal.mk_set_le (commutatorSet G)).trans hmkG.le
    · rw [← hmk_bool]
      exact Cardinal.mk_le_of_injective hinj_comm
  have hclosed_not_fin : ¬ Finite (closedVerbalSubgroup G FreeGroup.commutatorWord) := by
    intro instFin
    have hsub : commutatorSet G ⊆ (closedVerbalSubgroup G FreeGroup.commutatorWord : Set G) := by
      intro c hc
      rw [closedVerbalSubgroup_commutatorWord, commutator_eq_closure]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hc)
    have hle : Cardinal.mk (commutatorSet G) ≤
        Cardinal.mk (closedVerbalSubgroup G FreeGroup.commutatorWord) :=
      Cardinal.mk_le_mk_of_subset hsub
    have hlt : Cardinal.mk (commutatorSet G) < Cardinal.continuum.{0} :=
      hle.trans_lt ((Cardinal.mk_lt_aleph0_iff.mpr instFin).trans Cardinal.aleph0_lt_continuum.{0})
    rw [← Group.wordValues_commutatorWord, hcomm_eq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hconj_eq, hconj_not_fin, hcomm_eq, hclosed_not_fin⟩

end Witnesses

end ProfiniteGrp
