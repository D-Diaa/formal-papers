module

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.DistributiveLattice.PriestleyDuality.Category
public import Mathlib.Order.Irreducible
public import Mathlib.Order.PrimeIdeal

import Mathlib.Basic.Finite.Prod
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Ideal
import Mathlib.Order.OrderDual
import Mathlib.Order.PFilter
import Mathlib.Order.PrimeSeparator
import Mathlib.Order.UpperLower.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Prime-Ideal Priestley Duality, Categorical Equivalence, and Birkhoff Specialization

This module develops prime-ideal Priestley duality for bounded distributive lattices (prime
ideals ordered by reverse inclusion), establishes full contravariant morphism and categorical
equivalence with compact Priestley spaces, proves the finite specialization recovering Birkhoff's
representation theorem `L ≃o LowerSet {a : L // SupIrred a}`, and verifies concrete separation
and embedding properties on `Bool`, `Fin 3`, and `Fin 2 × Fin 2`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Order.DistributiveLattice.PrimeIdealSpectrum`: prime-ideal Priestley spectrum of a
  bounded distributive lattice, ordered by reverse inclusion and equipped with the Priestley
  topology.
* `PaperLib.Order.DistributiveLattice.primeIdealToFilterEquiv`,
  `PaperLib.Order.DistributiveLattice.primeIdealEquivFilterOrderIso`,
  `PaperLib.Order.DistributiveLattice.primeIdealEquivFilterHomeomorph`: canonical order
  isomorphism and homeomorphism with the prime-filter spectrum `Order.PriestleySpectrum`.
* `PaperLib.Order.DistributiveLattice.PrimeIdealSpectrum.basicUpSet`,
  `PaperLib.Order.DistributiveLattice.PrimeIdealSpectrum.basicClopenUp`: basic clopen upper sets
  defined by non-membership.
* `PaperLib.Order.DistributiveLattice.priestleyDualityClopenUpSetLatticeIso`,
  `PaperLib.Order.DistributiveLattice.priestleyDualityClopenUpBoundedLatticeHom`: algebraic
  Priestley representation `L ≃o ClopenUpperSet (PrimeIdealSpectrum L)`.
* `PaperLib.Order.DistributiveLattice.primeIdealEval`,
  `PaperLib.Order.DistributiveLattice.primeIdealEvalOrderIso`,
  `PaperLib.Order.DistributiveLattice.primeIdealEvalHomeomorph`: spatial Priestley representation
  `X ≃o PrimeIdealSpectrum (ClopenUpperSet X)` and homeomorphism.
* `PaperLib.Order.DistributiveLattice.primeIdealComap`,
  `PaperLib.Order.DistributiveLattice.primeIdealComapEquiv`: contravariant spectral pullback and
  full bijection on homomorphisms.
* `PaperLib.Order.DistributiveLattice.primeIdealSpecFunctor`,
  `PaperLib.Order.DistributiveLattice.primeIdealUnitIso`,
  `PaperLib.Order.DistributiveLattice.primeIdealCounitIso`,
  `PaperLib.Order.DistributiveLattice.primeIdealPriestleyEquivalence`: categorical Priestley
  equivalence `BddDistLat.{u}ᵒᵖ ≌ Order.PriestleySpaceCat.{u}`.
* `PaperLib.Order.DistributiveLattice.finitePrimeIdealOrderIsoDualSupIrred`,
  `PaperLib.Order.DistributiveLattice.birkhoffFiniteClopenUpOrderIso`: finite specialization
  identifying `PrimeIdealSpectrum L` with `({a : L // SupIrred a})ᵒᵈ` and clopen upper sets with
  lower sets of join-irreducible elements.

## Main results

* `PaperLib.Order.DistributiveLattice.PrimeIdealSpectrum.exists_notMem_mem_of_not_le`,
  `PaperLib.Order.DistributiveLattice.PrimeIdealSpectrum.nonempty_iff_nontrivial`,
  `PaperLib.Order.DistributiveLattice.PrimeIdealSpectrum.priestleyTopology_eq_generateFrom`:
  prime-ideal separation, nonemptiness iff nontrivial, and subbasis characterization of the
  Priestley topology.
* `PaperLib.Order.DistributiveLattice.surjective_primeIdealComap_iff_injective`,
  `PaperLib.Order.DistributiveLattice.isEmbedding_primeIdealComap_iff_surjective`,
  `PaperLib.Order.DistributiveLattice.surjective_comapClopenUpperSet_iff_isEmbedding_and_map_le_iff`
  and `PaperLib.Order.DistributiveLattice.priestleyMorphism_boundedHom_contravariant`: contravariant
  epi–mono and Priestley embedding morphism dualities.
* `PaperLib.Order.DistributiveLattice.discreteTopology_of_finite_priestleySpace`,
  `PaperLib.Order.DistributiveLattice.birkhoffFiniteClopenUpOrderIso_comp`,
  `PaperLib.Order.DistributiveLattice.birkhoffFiniteClopenUpOrderIso_apply_latticeIso`:
  discreteness of finite Priestley spaces and exact recovery of Birkhoff's finite distributive
  lattice representation `OrderIso.lowerSetSupIrredOfFinite`.

## References

* [G. Birkhoff, *Rings of sets*][birkhoff1937] (1937), Duke Math. J. **3**(3), 443–454,
  doi:10.1215/S0012-7094-37-00334-X.
* [H. A. Priestley, *Representation of distributive lattices by means of ordered Stone spaces*]
  (1970), Bull. London Math. Soc. **2**(2), 186–190, doi:10.1112/blms/2.2.186.
* [H. A. Priestley, *Ordered topological spaces and the representation of distributive lattices*]
  (1972), Proc. London Math. Soc. (3) **24**(3), 507–530, doi:10.1112/plms/s3-24.3.507.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Second edition, Cambridge University Press, doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4,
  MR1902334.

## Tags

prime ideal, Priestley duality, Birkhoff representation, distributive lattice
-/

public section

namespace PaperLib.Order.DistributiveLattice

open CategoryTheory Opposite

universe u v w

/-! ### Prime-ideal spectrum `PrimeIdealSpectrum` -/

/-- Prime-ideal Priestley spectrum $\mathrm{Spec}_{\mathrm{I}}(L)$ of a bounded distributive
lattice `L`, ordered by reverse inclusion. -/
structure PrimeIdealSpectrum (L : Type u) [DistribLattice L] [BoundedOrder L] where
  /-- Underlying prime order ideal on `L`. -/
  toIdeal : Order.Ideal L
  /-- Primality witness for `toIdeal`. -/
  isPrime' : toIdeal.IsPrime

namespace PrimeIdealSpectrum

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Automatic `Order.Ideal.IsPrime` instance for `P.toIdeal`. -/
instance instIsPrimeToIdeal (P : PrimeIdealSpectrum L) : P.toIdeal.IsPrime := P.isPrime'

/-- `SetLike` membership in `PrimeIdealSpectrum L`. -/
instance instSetLike : SetLike (PrimeIdealSpectrum L) L where
  coe P := P.toIdeal
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Reverse-inclusion partial order on `PrimeIdealSpectrum L`: `P ≤ Q ↔ Q.toIdeal ≤ P.toIdeal`. -/
instance instPartialOrder : PartialOrder (PrimeIdealSpectrum L) :=
  PartialOrder.lift (fun P : PrimeIdealSpectrum L ↦ OrderDual.toDual P.toIdeal)
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by have h' := OrderDual.toDual.injective h; cases h'; rfl

/-- Two points of `PrimeIdealSpectrum L` are equal iff they contain the same elements of `L`. -/
@[ext] theorem ext {P Q : PrimeIdealSpectrum L} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

/-- Membership in `⟨I, hI⟩` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_mk_iff {I : Order.Ideal L} {hI : I.IsPrime} {a : L} :
    a ∈ (⟨I, hI⟩ : PrimeIdealSpectrum L) ↔ a ∈ I := Iff.rfl

/-- Membership in `P.toIdeal` coincides with membership in `P`. -/
@[simp, grind =] lemma mem_toIdeal_iff {P : PrimeIdealSpectrum L} {a : L} :
    a ∈ P.toIdeal ↔ a ∈ P := Iff.rfl

/-- Underlying ideal inclusion reverses the partial order on `PrimeIdealSpectrum L`. -/
@[simp, grind =] lemma toIdeal_le_iff {P Q : PrimeIdealSpectrum L} :
    P.toIdeal ≤ Q.toIdeal ↔ Q ≤ P := Iff.rfl

/-- Reverse-inclusion characterization via membership. -/
lemma le_iff_forall_mem {P Q : PrimeIdealSpectrum L} : P ≤ Q ↔ ∀ a, a ∈ Q → a ∈ P := Iff.rfl

/-- Reverse-inclusion characterization via non-membership. -/
lemma le_iff_forall_notMem {P Q : PrimeIdealSpectrum L} : P ≤ Q ↔ ∀ a, a ∉ P → a ∉ Q :=
  ⟨fun h _ haP haQ ↦ haP (h haQ), fun h a haQ ↦ Classical.not_not.mp fun haP ↦ h a haP haQ⟩

/-- Every point of `PrimeIdealSpectrum L` contains `⊥`. -/
@[simp] lemma bot_mem (P : PrimeIdealSpectrum L) : (⊥ : L) ∈ P := Order.Ideal.bot_mem P.toIdeal

/-- No point of `PrimeIdealSpectrum L` contains `⊤`. -/
@[simp] lemma top_notMem (P : PrimeIdealSpectrum L) : (⊤ : L) ∉ P :=
  P.isPrime'.toIsProper.top_notMem

/-- A prime ideal contains `a ⊔ b` iff it contains both `a` and `b`. -/
@[simp, grind =] lemma sup_mem_iff {P : PrimeIdealSpectrum L} {a b : L} :
    a ⊔ b ∈ P ↔ a ∈ P ∧ b ∈ P := Order.Ideal.sup_mem_iff

/-- A prime ideal contains `a ⊓ b` iff it contains `a` or `b`. -/
@[simp, grind =] lemma inf_mem_iff {P : PrimeIdealSpectrum L} {a b : L} :
    a ⊓ b ∈ P ↔ a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ P.isPrime'.mem_or_mem h,
    fun h ↦ h.elim (P.toIdeal.lower inf_le_left) (P.toIdeal.lower inf_le_right)⟩

/-- Downward closure of membership in `PrimeIdealSpectrum L`. -/
lemma mem_of_le {P : PrimeIdealSpectrum L} {a b : L} (hab : a ≤ b) (hb : b ∈ P) : a ∈ P :=
  P.toIdeal.lower hab hb

/-- A prime ideal contains `s.sup f` iff it contains `f i` for all `i ∈ s`. -/
@[grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → L}
    {P : PrimeIdealSpectrum L} : s.sup f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- A prime ideal contains `s.inf f` iff it contains `f i` for some `i ∈ s`. -/
@[grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → L}
    {P : PrimeIdealSpectrum L} : s.inf f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- Prime ideal separation from `¬ a ≤ b`. -/
theorem exists_notMem_mem_of_not_le {a b : L} (hab : ¬ a ≤ b) :
    ∃ P : PrimeIdealSpectrum L, a ∉ P ∧ b ∈ P := by
  obtain ⟨F, hF, haF, hbF⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hab
  refine ⟨⟨hF.compl_ideal.toIdeal, { toIsProper := ⟨fun huniv ↦ ?_⟩, compl_filter := ?_ }⟩,
    fun ha ↦ ha haF, hbF⟩
  · exact (Set.eq_univ_iff_forall.mp huniv ⊤) F.top_mem
  · change Order.IsPFilter ((F : Set L)ᶜ)ᶜ; rw [compl_compl]; exact F.isPFilter

/-- Order reflection via prime ideals (non-membership form). -/
theorem le_iff_forall_notMem_imp {a b : L} :
    a ≤ b ↔ ∀ P : PrimeIdealSpectrum L, a ∉ P → b ∉ P := by
  refine ⟨fun hab P haP hbP ↦ haP (P.mem_of_le hab hbP), fun h ↦ ?_⟩
  by_contra hnot; obtain ⟨P, haP, hbP⟩ := exists_notMem_mem_of_not_le hnot; exact h P haP hbP

/-- Order reflection via prime ideals (membership form). -/
theorem le_iff_forall_mem_imp {a b : L} :
    a ≤ b ↔ ∀ P : PrimeIdealSpectrum L, b ∈ P → a ∈ P :=
  ⟨fun hab P hbP ↦ P.mem_of_le hab hbP,
    fun h ↦ le_iff_forall_notMem_imp.mpr fun P haP hbP ↦ haP (h P hbP)⟩

/-- `PrimeIdealSpectrum L` is nonempty iff `L` is nontrivial. -/
theorem nonempty_iff_nontrivial : Nonempty (PrimeIdealSpectrum L) ↔ Nontrivial L := by
  refine ⟨fun ⟨P⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ P.top_notMem (h ▸ P.bot_mem)⟩⟩, fun _ ↦ ?_⟩
  obtain ⟨P, -, -⟩ :=
    exists_notMem_mem_of_not_le (fun hle : (⊤ : L) ≤ ⊥ ↦ top_ne_bot (le_bot_iff.mp hle))
  exact ⟨P⟩

end PrimeIdealSpectrum

/-! ### Complement equivalence, Priestley topology, and basic clopen upper sets -/

section SpectrumEquivalence

variable (L : Type u) [DistribLattice L] [BoundedOrder L]

/-- Complement bijection `PrimeIdealSpectrum L ≃ Order.PriestleySpectrum L`. -/
def primeIdealToFilterEquiv : PrimeIdealSpectrum L ≃ Order.PriestleySpectrum L where
  toFun P :=
    let F : Order.PFilter L := P.isPrime'.compl_filter.toPFilter
    ⟨F, ⟨by have h : (F : Set L)ᶜ = (P.toIdeal : Set L) := compl_compl (P.toIdeal : Set L)
            rw [h]; exact P.toIdeal.isIdeal⟩⟩
  invFun Q :=
    let I : Order.Ideal L := Q.isPrime'.compl_ideal.toIdeal
    ⟨I, { toIsProper := ⟨fun huniv ↦ (Set.eq_univ_iff_forall.mp huniv ⊤) Q.top_mem⟩
          compl_filter := by
            have h : (I : Set L)ᶜ = (Q.toPFilter : Set L) := compl_compl (Q.toPFilter : Set L)
            rw [h]; exact Q.toPFilter.isPFilter }⟩
  left_inv P := PrimeIdealSpectrum.ext fun a ↦ by change a ∈ ((P : Set L)ᶜ)ᶜ ↔ a ∈ P; simp
  right_inv Q := Order.PriestleySpectrum.ext fun a ↦ by change a ∈ ((Q : Set L)ᶜ)ᶜ ↔ a ∈ Q; simp

variable {L}

/-- Membership in `primeIdealToFilterEquiv L P` is non-membership in `P`. -/
@[simp, grind =] lemma mem_primeIdealToFilterEquiv_iff {P : PrimeIdealSpectrum L} {a : L} :
    a ∈ primeIdealToFilterEquiv L P ↔ a ∉ P := by rfl

/-- Membership in `(primeIdealToFilterEquiv L).symm Q` is non-membership in `Q`. -/
@[simp, grind =] lemma mem_primeIdealToFilterEquiv_symm_iff {Q : Order.PriestleySpectrum L}
    {a : L} : a ∈ (primeIdealToFilterEquiv L).symm Q ↔ a ∉ Q := by rfl

/-- Underlying carrier of `primeIdealToFilterEquiv L P` is the complement of `P`. -/
lemma coe_primeIdealToFilterEquiv (P : PrimeIdealSpectrum L) :
    (primeIdealToFilterEquiv L P : Set L) = (P : Set L)ᶜ := by
  ext a; exact mem_primeIdealToFilterEquiv_iff

variable (L) in
/-- Canonical order isomorphism `PrimeIdealSpectrum L ≃o Order.PriestleySpectrum L` via `P ↦ Pᶜ`.
-/
def primeIdealEquivFilterOrderIso : PrimeIdealSpectrum L ≃o Order.PriestleySpectrum L where
  toEquiv := primeIdealToFilterEquiv L
  map_rel_iff' {P Q} := by
    refine ⟨fun h a haQ ↦ ?_, fun h a haP ↦ ?_⟩
    · by_contra haP
      exact (mem_primeIdealToFilterEquiv_iff.mp (h (mem_primeIdealToFilterEquiv_iff.mpr haP))) haQ
    · exact mem_primeIdealToFilterEquiv_iff.mpr
        (PrimeIdealSpectrum.le_iff_forall_notMem.mp h a (mem_primeIdealToFilterEquiv_iff.mp haP))

variable (L) in
/-- Definitional unfolding of `primeIdealEquivFilterOrderIso`. -/
lemma primeIdealEquivFilterOrderIso_def :
    (primeIdealEquivFilterOrderIso L).toEquiv = primeIdealToFilterEquiv L := by rfl

/-- Forward application of `primeIdealEquivFilterOrderIso`. -/
@[simp, grind =] lemma primeIdealEquivFilterOrderIso_apply (P : PrimeIdealSpectrum L) :
    primeIdealEquivFilterOrderIso L P = primeIdealToFilterEquiv L P := by rfl

/-- Membership characterization for `primeIdealEquivFilterOrderIso`. -/
lemma mem_primeIdealEquivFilterOrderIso_iff {P : PrimeIdealSpectrum L} {a : L} :
    a ∈ primeIdealEquivFilterOrderIso L P ↔ a ∉ P := by rfl

/-- Membership characterization for `(primeIdealEquivFilterOrderIso L).symm`. -/
@[simp, grind =] lemma mem_primeIdealEquivFilterOrderIso_symm_iff {Q : Order.PriestleySpectrum L}
    {a : L} : a ∈ (primeIdealEquivFilterOrderIso L).symm Q ↔ a ∉ Q := by rfl

end SpectrumEquivalence

namespace PrimeIdealSpectrum

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- The Priestley topology on `PrimeIdealSpectrum L`, induced via `primeIdealToFilterEquiv L`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PrimeIdealSpectrum L) :=
  TopologicalSpace.induced (primeIdealToFilterEquiv L) inferInstance

/-- Continuity of `primeIdealToFilterEquiv L`. -/
theorem continuous_primeIdealToFilterEquiv : Continuous (primeIdealToFilterEquiv L) :=
  continuous_induced_dom

/-- Continuity of `(primeIdealToFilterEquiv L).symm`. -/
theorem continuous_primeIdealToFilterEquiv_symm : Continuous (primeIdealToFilterEquiv L).symm := by
  refine continuous_induced_rng.mpr ?_
  have hcomp : (primeIdealToFilterEquiv L ∘ (primeIdealToFilterEquiv L).symm) = id :=
    funext (primeIdealToFilterEquiv L).apply_symm_apply
  rw [hcomp]; exact continuous_id

end PrimeIdealSpectrum

section SpectrumHomeomorph

variable (L : Type u) [DistribLattice L] [BoundedOrder L]

/-- Canonical homeomorphism `PrimeIdealSpectrum L ≃ₜ Order.PriestleySpectrum L` via `P ↦ Pᶜ`. -/
noncomputable def primeIdealEquivFilterHomeomorph :
    PrimeIdealSpectrum L ≃ₜ Order.PriestleySpectrum L where
  toEquiv := primeIdealToFilterEquiv L
  continuous_toFun := PrimeIdealSpectrum.continuous_primeIdealToFilterEquiv
  continuous_invFun := PrimeIdealSpectrum.continuous_primeIdealToFilterEquiv_symm

/-- Definitional unfolding of `primeIdealEquivFilterHomeomorph`. -/
lemma primeIdealEquivFilterHomeomorph_def :
    (primeIdealEquivFilterHomeomorph L).toEquiv = primeIdealToFilterEquiv L := by rfl

variable {L}

/-- Forward application of `primeIdealEquivFilterHomeomorph`. -/
@[simp, grind =] lemma primeIdealEquivFilterHomeomorph_apply (P : PrimeIdealSpectrum L) :
    primeIdealEquivFilterHomeomorph L P = primeIdealToFilterEquiv L P := by rfl

/-- Inverse of `primeIdealEquivFilterHomeomorph` agrees with `primeIdealEquivFilterOrderIso`. -/
@[grind =] lemma primeIdealEquivFilterHomeomorph_symm_eq_orderIso_symm
    (Q : Order.PriestleySpectrum L) :
    (primeIdealEquivFilterHomeomorph L).symm Q = (primeIdealEquivFilterOrderIso L).symm Q := by rfl

end SpectrumHomeomorph

namespace PrimeIdealSpectrum

section TopologicalInstances

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Compactness of `PrimeIdealSpectrum L`. -/
instance instCompactSpace : CompactSpace (PrimeIdealSpectrum L) :=
  (primeIdealEquivFilterHomeomorph L).symm.compactSpace

/-- Hausdorff separation of `PrimeIdealSpectrum L`. -/
instance instT2Space : T2Space (PrimeIdealSpectrum L) :=
  (primeIdealEquivFilterHomeomorph L).symm.t2Space

/-- Total disconnectedness of `PrimeIdealSpectrum L`. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (PrimeIdealSpectrum L) :=
  (primeIdealEquivFilterHomeomorph L).symm.totallyDisconnectedSpace

/-- Basic upper set $U_a = \{P \in \mathrm{Spec}_{\mathrm{I}}(L) \mid a \notin P\}$. -/
def basicUpSet (a : L) : Set (PrimeIdealSpectrum L) := {P | a ∉ P}

/-- Definitional unfolding of `PrimeIdealSpectrum.basicUpSet`. -/
lemma basicUpSet_def (a : L) : basicUpSet a = {P : PrimeIdealSpectrum L | a ∉ P} := by rfl

/-- Membership in `basicUpSet a` is equivalent to `a ∉ P`. -/
@[simp, grind =] lemma mem_basicUpSet_iff {a : L} {P : PrimeIdealSpectrum L} :
    P ∈ basicUpSet a ↔ a ∉ P := by rfl

/-- `basicUpSet ⊥` is empty. -/
@[simp, grind =] lemma basicUpSet_bot : basicUpSet (⊥ : L) = ∅ := by ext P; simp

/-- `basicUpSet ⊤` is `Set.univ`. -/
@[simp, grind =] lemma basicUpSet_top : basicUpSet (⊤ : L) = Set.univ := by ext P; simp

/-- `basicUpSet` converts meets into intersections. -/
@[simp, grind =] lemma basicUpSet_inf (a b : L) :
    basicUpSet (a ⊓ b) = basicUpSet a ∩ basicUpSet b := by ext P; simp [not_or]

/-- `basicUpSet` converts joins into unions. -/
@[simp, grind =] lemma basicUpSet_sup (a b : L) :
    basicUpSet (a ⊔ b) = basicUpSet a ∪ basicUpSet b := by
  ext P; simp only [Set.mem_union, mem_basicUpSet_iff, PrimeIdealSpectrum.sup_mem_iff]; tauto

/-- Inclusion of `basicUpSet` sets coincides with the lattice order on `L`. -/
@[simp, grind =] theorem basicUpSet_subset_iff {a b : L} :
    basicUpSet a ⊆ basicUpSet b ↔ a ≤ b := by
  rw [Set.subset_def]; exact (le_iff_forall_notMem_imp (a := a) (b := b)).symm

/-- `PrimeIdealSpectrum.basicUpSet` is injective. -/
theorem basicUpSet_injective : Function.Injective (basicUpSet (L := L)) :=
  fun _ _ h ↦ le_antisymm (basicUpSet_subset_iff.mp h.subset) (basicUpSet_subset_iff.mp h.superset)

/-- Every `basicUpSet a` is an upper set with respect to reverse inclusion. -/
theorem isUpperSet_basicUpSet (a : L) : IsUpperSet (basicUpSet a) :=
  fun _ _ hPQ haP ↦ (le_iff_forall_notMem.mp hPQ) a haP

/-- Preimage of `Order.PriestleySpectrum.basicSet a` under `primeIdealToFilterEquiv L`. -/
@[simp, grind =] lemma preimage_basicSet_primeIdealToFilterEquiv (a : L) :
    primeIdealToFilterEquiv L ⁻¹' Order.PriestleySpectrum.basicSet a = basicUpSet a := by
  ext P; simp

/-- Every `basicUpSet a` is clopen in `PrimeIdealSpectrum L`. -/
theorem isClopen_basicUpSet (a : L) : IsClopen (basicUpSet a) := by
  rw [← preimage_basicSet_primeIdealToFilterEquiv]
  exact (Order.PriestleySpectrum.isClopen_basicSet a).preimage continuous_primeIdealToFilterEquiv

/-- Priestley separation on `PrimeIdealSpectrum L`. -/
instance instPriestleySpace : PriestleySpace (PrimeIdealSpectrum L) where
  priestley {P Q} hnot := by
    have hex : ∃ a : L, a ∉ P ∧ a ∈ Q := by
      by_contra hall; push Not at hall
      exact hnot (le_iff_forall_mem.mpr fun a haQ ↦ Classical.not_not.mp fun haP ↦ hall a haP haQ)
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicUpSet a, isClopen_basicUpSet a, isUpperSet_basicUpSet a, haP, fun h ↦ h haQ⟩

variable (L) in
/-- The Priestley topology on `PrimeIdealSpectrum L` equals the topology generated by the subbasis
$\{U_a \mid a \in L\} \cup \{U_a^c \mid a \in L\}$ where $U_a = \{P \mid a \notin P\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace (L := L)) =
      TopologicalSpace.generateFrom ({basicUpSet a | a : L} ∪ {(basicUpSet a)ᶜ | a : L}) := by
  let sub : Set (Set (PrimeIdealSpectrum L)) :=
    {basicUpSet a | a : L} ∪ {(basicUpSet a)ᶜ | a : L}
  let subF : Set (Set (Order.PriestleySpectrum L)) :=
    {s | ∃ a : L, s = Order.PriestleySpectrum.basicSet a} ∪
      {s | ∃ a : L, s = (Order.PriestleySpectrum.basicSet a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (isClopen_basicUpSet a).isOpen
    · exact (isClopen_basicUpSet a).compl.isOpen
  · change TopologicalSpace.generateFrom sub ≤
      TopologicalSpace.induced (primeIdealToFilterEquiv L)
        Order.PriestleySpectrum.instTopologicalSpace
    rw [TopologicalSpace.le_def]; intro s hs
    obtain ⟨u, hu, rfl⟩ := isOpen_induced_iff.mp hs
    rw [Order.PriestleySpectrum.priestleyTopology_eq_generateFrom] at hu
    have himg : ∀ t : Set (Order.PriestleySpectrum L),
        @IsOpen _ (TopologicalSpace.generateFrom subF) t →
          @IsOpen _ (TopologicalSpace.generateFrom sub) (primeIdealToFilterEquiv L ⁻¹' t) := by
      intro t ht
      induction ht with
      | basic t htmem =>
          rcases htmem with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
          · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
      | univ => exact @isOpen_univ _ (TopologicalSpace.generateFrom sub)
      | inter _ _ _ _ h₁ h₂ => exact @IsOpen.inter _ (TopologicalSpace.generateFrom sub) _ _ h₁ h₂
      | sUnion _ _ hS =>
          rw [Set.preimage_sUnion]
          exact @isOpen_iUnion _ _ (TopologicalSpace.generateFrom sub) _ fun t ↦
            @isOpen_iUnion _ _ (TopologicalSpace.generateFrom sub) _ fun ht ↦ hS t ht
    exact himg u hu

/-- Bundled basic clopen upper set $U_a = \{P \in \mathrm{Spec}_{\mathrm{I}}(L) \mid a \notin P\}$.
-/
noncomputable def basicClopenUp (a : L) : ClopenUpperSet (PrimeIdealSpectrum L) :=
  ClopenUpperSet.ofIsClopen (basicUpSet a) (isClopen_basicUpSet a) (isUpperSet_basicUpSet a)

/-- Definitional unfolding of `PrimeIdealSpectrum.basicClopenUp`. -/
lemma basicClopenUp_def (a : L) : basicClopenUp a =
    ClopenUpperSet.ofIsClopen (basicUpSet a) (isClopen_basicUpSet a) (isUpperSet_basicUpSet a) :=
  by rfl

/-- Underlying set of `basicClopenUp a` is `basicUpSet a`. -/
@[simp, grind =] lemma coe_basicClopenUp (a : L) :
    (basicClopenUp a : Set (PrimeIdealSpectrum L)) = basicUpSet a := by rfl

/-- Membership characterization for `PrimeIdealSpectrum.basicClopenUp a`. -/
@[simp, grind =] lemma mem_basicClopenUp_iff {a : L} {P : PrimeIdealSpectrum L} :
    P ∈ basicClopenUp a ↔ a ∉ P := by rfl

/-- `basicClopenUp` preserves and reflects the lattice order on `L`. -/
@[simp, grind =] theorem basicClopenUp_le_iff {a b : L} :
    basicClopenUp a ≤ basicClopenUp b ↔ a ≤ b := basicUpSet_subset_iff

/-- `PrimeIdealSpectrum.basicClopenUp` is injective. -/
theorem basicClopenUp_injective : Function.Injective (basicClopenUp (L := L)) :=
  fun _ _ h ↦ basicUpSet_injective (congrArg SetLike.coe h)

/-- `basicClopenUp` preserves `⊥`. -/
@[simp] lemma basicClopenUp_bot : basicClopenUp (⊥ : L) = ⊥ := SetLike.ext' basicUpSet_bot

/-- `basicClopenUp` preserves `⊤`. -/
@[simp] lemma basicClopenUp_top : basicClopenUp (⊤ : L) = ⊤ := SetLike.ext' basicUpSet_top

/-- `basicClopenUp` preserves binary joins. -/
@[simp] lemma basicClopenUp_sup (a b : L) :
    basicClopenUp (a ⊔ b) = basicClopenUp a ⊔ basicClopenUp b := SetLike.ext' (basicUpSet_sup a b)

/-- `basicClopenUp` preserves binary meets. -/
@[simp] lemma basicClopenUp_inf (a b : L) :
    basicClopenUp (a ⊓ b) = basicClopenUp a ⊓ basicClopenUp b := SetLike.ext' (basicUpSet_inf a b)

/-- Surjectivity of `PrimeIdealSpectrum.basicClopenUp`. -/
theorem basicClopenUp_surjective : Function.Surjective (basicClopenUp (L := L)) := by
  intro U
  let V : ClopenUpperSet (Order.PriestleySpectrum L) :=
    ClopenUpperSet.ofIsClopen ((primeIdealEquivFilterHomeomorph L).symm ⁻¹' U)
      (U.isClopen.preimage (primeIdealEquivFilterHomeomorph L).symm.continuous)
      (fun _ _ hQ hQ₁ ↦ U.upper ((primeIdealEquivFilterOrderIso L).symm.monotone hQ) hQ₁)
  obtain ⟨a, ha⟩ := Order.PriestleySpectrum.basicClopenUpper_surjective V
  refine ⟨a, SetLike.ext fun P ↦ ?_⟩
  have hmem : primeIdealEquivFilterHomeomorph L P ∈ V ↔ P ∈ U := by
    change (primeIdealEquivFilterHomeomorph L).symm (primeIdealEquivFilterHomeomorph L P) ∈ U ↔
      P ∈ U
    rw [Homeomorph.symm_apply_apply]
  have ha' : primeIdealEquivFilterHomeomorph L P ∈ Order.PriestleySpectrum.basicClopenUpper a ↔
      primeIdealEquivFilterHomeomorph L P ∈ V := by rw [ha]
  rw [← hmem, ← ha', Order.PriestleySpectrum.mem_basicClopenUpper_iff]; rfl

end TopologicalInstances

end PrimeIdealSpectrum

/-! ### Canonical lattice isomorphism `priestleyDualityClopenUpSetLatticeIso` -/

section LatticeRepresentation

variable (L : Type u) [DistribLattice L] [BoundedOrder L]

/-- **Algebraic Priestley Representation (Prime-Ideal Form)**: every bounded distributive lattice
`L` is canonically order-isomorphic to `ClopenUpperSet (PrimeIdealSpectrum L)` via
$a \mapsto \{P \in \mathrm{Spec}_{\mathrm{I}}(L) \mid a \notin P\}$. -/
noncomputable def priestleyDualityClopenUpSetLatticeIso :
    L ≃o ClopenUpperSet (PrimeIdealSpectrum L) where
  toEquiv := Equiv.ofBijective PrimeIdealSpectrum.basicClopenUp
    ⟨PrimeIdealSpectrum.basicClopenUp_injective, PrimeIdealSpectrum.basicClopenUp_surjective⟩
  map_rel_iff' := PrimeIdealSpectrum.basicClopenUp_le_iff

/-- Definitional unfolding of `priestleyDualityClopenUpSetLatticeIso`. -/
lemma priestleyDualityClopenUpSetLatticeIso_def :
    priestleyDualityClopenUpSetLatticeIso L =
      ⟨Equiv.ofBijective PrimeIdealSpectrum.basicClopenUp
        ⟨PrimeIdealSpectrum.basicClopenUp_injective, PrimeIdealSpectrum.basicClopenUp_surjective⟩,
        PrimeIdealSpectrum.basicClopenUp_le_iff⟩ := by rfl

variable {L}

/-- Forward evaluation of `priestleyDualityClopenUpSetLatticeIso L`. -/
@[simp, grind =] lemma priestleyDualityClopenUpSetLatticeIso_apply (a : L) :
    priestleyDualityClopenUpSetLatticeIso L a = PrimeIdealSpectrum.basicClopenUp a := by rfl

/-- Membership characterization for `priestleyDualityClopenUpSetLatticeIso L a`. -/
lemma mem_priestleyDualityClopenUpSetLatticeIso_iff {a : L}
    {P : PrimeIdealSpectrum L} :
    P ∈ priestleyDualityClopenUpSetLatticeIso L a ↔ a ∉ P := by rfl

/-- Membership characterization for `(priestleyDualityClopenUpSetLatticeIso L).symm`. -/
@[simp, grind =] lemma mem_priestleyDualityClopenUpSetLatticeIso_symm_iff
    {U : ClopenUpperSet (PrimeIdealSpectrum L)} {P : PrimeIdealSpectrum L} :
    (priestleyDualityClopenUpSetLatticeIso L).symm U ∈ P ↔ P ∉ U := by
  have h := (priestleyDualityClopenUpSetLatticeIso L).apply_symm_apply U
  have hiff : P ∈ priestleyDualityClopenUpSetLatticeIso L
      ((priestleyDualityClopenUpSetLatticeIso L).symm U) ↔ P ∈ U := by rw [h]
  rw [mem_priestleyDualityClopenUpSetLatticeIso_iff] at hiff
  exact (not_iff_comm.mp hiff).symm

/-- `priestleyDualityClopenUpSetLatticeIso L` preserves binary joins. -/
lemma priestleyDualityClopenUpSetLatticeIso_map_sup (a b : L) :
    priestleyDualityClopenUpSetLatticeIso L (a ⊔ b) =
      priestleyDualityClopenUpSetLatticeIso L a ⊔
        priestleyDualityClopenUpSetLatticeIso L b := by
  rw [priestleyDualityClopenUpSetLatticeIso_apply]; exact PrimeIdealSpectrum.basicClopenUp_sup a b

/-- `priestleyDualityClopenUpSetLatticeIso L` preserves binary meets. -/
lemma priestleyDualityClopenUpSetLatticeIso_map_inf (a b : L) :
    priestleyDualityClopenUpSetLatticeIso L (a ⊓ b) =
      priestleyDualityClopenUpSetLatticeIso L a ⊓
        priestleyDualityClopenUpSetLatticeIso L b := by
  rw [priestleyDualityClopenUpSetLatticeIso_apply]; exact PrimeIdealSpectrum.basicClopenUp_inf a b

/-- `priestleyDualityClopenUpSetLatticeIso L` preserves `⊤`. -/
lemma priestleyDualityClopenUpSetLatticeIso_map_top :
    priestleyDualityClopenUpSetLatticeIso L ⊤ = ⊤ := by
  rw [priestleyDualityClopenUpSetLatticeIso_apply]; exact PrimeIdealSpectrum.basicClopenUp_top

/-- `priestleyDualityClopenUpSetLatticeIso L` preserves `⊥`. -/
lemma priestleyDualityClopenUpSetLatticeIso_map_bot :
    priestleyDualityClopenUpSetLatticeIso L ⊥ = ⊥ := by
  rw [priestleyDualityClopenUpSetLatticeIso_apply]; exact PrimeIdealSpectrum.basicClopenUp_bot

variable (L) in
/-- Bundled bounded lattice homomorphism version of `priestleyDualityClopenUpSetLatticeIso`. -/
noncomputable def priestleyDualityClopenUpBoundedLatticeHom :
    BoundedLatticeHom L (ClopenUpperSet (PrimeIdealSpectrum L)) :=
  (priestleyDualityClopenUpSetLatticeIso L :
    BoundedLatticeHom L (ClopenUpperSet (PrimeIdealSpectrum L)))

variable (L) in
/-- Definitional unfolding of `priestleyDualityClopenUpBoundedLatticeHom`. -/
lemma priestleyDualityClopenUpBoundedLatticeHom_def :
    priestleyDualityClopenUpBoundedLatticeHom L =
      (priestleyDualityClopenUpSetLatticeIso L :
        BoundedLatticeHom L (ClopenUpperSet (PrimeIdealSpectrum L))) := by rfl

/-- Forward application of `priestleyDualityClopenUpBoundedLatticeHom`. -/
@[simp, grind =] lemma priestleyDualityClopenUpBoundedLatticeHom_apply (a : L) :
    priestleyDualityClopenUpBoundedLatticeHom L a =
      PrimeIdealSpectrum.basicClopenUp a := by rfl

end LatticeRepresentation

/-! ### Canonical spatial evaluation `primeIdealEvalOrderIso` & `primeIdealEvalHomeomorph` -/

section SpatialEvaluation

section EvalBasic

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

/-- Point evaluation $\eta_X(x) = \{U \in \mathcal{O}_\uparrow(X) \mid x \notin U\}$. -/
def primeIdealEval (x : X) : PrimeIdealSpectrum (ClopenUpperSet X) :=
  let I : Order.Ideal (ClopenUpperSet X) :=
    { carrier := {U : ClopenUpperSet X | x ∉ U}
      lower' := fun _ _ hUV hxV hxU ↦ hxV (hUV hxU)
      nonempty' := ⟨⊥, fun h ↦ h⟩
      directed' := fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩ }
  ⟨I, by
    have : I.IsProper := ⟨fun huniv ↦ (Set.eq_univ_iff_forall.mp huniv ⊤) trivial⟩
    refine Order.Ideal.IsPrime.of_mem_or_mem fun {U V} hUV ↦ ?_
    by_contra hnot; rw [not_or] at hnot
    exact hUV ⟨Classical.not_not.mp hnot.1, Classical.not_not.mp hnot.2⟩⟩

/-- Definitional unfolding of `primeIdealEval`. -/
lemma primeIdealEval_def (x : X) :
    (primeIdealEval x : Set (ClopenUpperSet X)) = {U : ClopenUpperSet X | x ∉ U} := by rfl

/-- Membership characterization for `primeIdealEval x`. -/
@[simp, grind =] lemma mem_primeIdealEval_iff {x : X} {U : ClopenUpperSet X} :
    U ∈ primeIdealEval x ↔ x ∉ U := by rfl

/-- Compatibility between `primeIdealEval` and `PriestleySpace.evalSpectrum`. -/
@[simp, grind =] lemma primeIdealToFilterEquiv_primeIdealEval (x : X) :
    primeIdealToFilterEquiv (ClopenUpperSet X) (primeIdealEval x) = PriestleySpace.evalSpectrum x :=
  Order.PriestleySpectrum.ext fun _ ↦ not_not

/-- Point evaluation `primeIdealEval` is monotone into reverse-inclusion order. -/
lemma monotone_primeIdealEval : Monotone (primeIdealEval (X := X)) :=
  fun _ _ hxy _ hyU hxU ↦ hyU (ClopenUpperSet.upper _ hxy hxU)

/-- Point evaluation `primeIdealEval` is continuous into the Priestley topology. -/
theorem continuous_primeIdealEval : Continuous (primeIdealEval (X := X)) := by
  refine continuous_induced_rng.mpr ?_
  have hcomp : (primeIdealToFilterEquiv (ClopenUpperSet X) ∘ primeIdealEval (X := X)) =
      PriestleySpace.evalSpectrum := funext primeIdealToFilterEquiv_primeIdealEval
  rw [hcomp]; exact PriestleySpace.continuous_evalSpectrum

/-- On any Priestley space, `primeIdealEval` preserves and reflects the partial order. -/
@[simp, grind =] theorem primeIdealEval_le_iff [PriestleySpace X] {x y : X} :
    primeIdealEval x ≤ primeIdealEval y ↔ x ≤ y := by
  rw [← (primeIdealEquivFilterOrderIso (ClopenUpperSet X)).le_iff_le]
  simp only [primeIdealEquivFilterOrderIso_apply, primeIdealToFilterEquiv_primeIdealEval]
  exact PriestleySpace.evalSpectrum_le_iff

/-- On any partially ordered Priestley space, `primeIdealEval` is injective. -/
theorem primeIdealEval_injective [PriestleySpace X] :
    Function.Injective (primeIdealEval (X := X)) :=
  fun _ _ h ↦ le_antisymm (primeIdealEval_le_iff.mp h.le) (primeIdealEval_le_iff.mp h.ge)

/-- On any compact preordered space, `primeIdealEval` is surjective. -/
theorem primeIdealEval_surjective [CompactSpace X] :
    Function.Surjective (primeIdealEval (X := X)) := by
  intro P
  obtain ⟨x, hx⟩ :=
    PriestleySpace.evalSpectrum_surjective (primeIdealToFilterEquiv (ClopenUpperSet X) P)
  refine ⟨x, (primeIdealToFilterEquiv (ClopenUpperSet X)).injective ?_⟩
  rw [primeIdealToFilterEquiv_primeIdealEval, hx]

end EvalBasic

section EvalIsos

variable (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]

/-- **Spatial Priestley Duality (Order Isomorphism)**: `X ≃o PrimeIdealSpectrum (ClopenUpperSet X)`.
-/
noncomputable def primeIdealEvalOrderIso : X ≃o PrimeIdealSpectrum (ClopenUpperSet X) where
  toEquiv := Equiv.ofBijective primeIdealEval ⟨primeIdealEval_injective, primeIdealEval_surjective⟩
  map_rel_iff' := primeIdealEval_le_iff

/-- **Spatial Priestley Duality (Homeomorphism)**: `X ≃ₜ PrimeIdealSpectrum (ClopenUpperSet X)`.
-/
noncomputable def primeIdealEvalHomeomorph : X ≃ₜ PrimeIdealSpectrum (ClopenUpperSet X) where
  toEquiv := (primeIdealEvalOrderIso X).toEquiv
  continuous_toFun := continuous_primeIdealEval
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (primeIdealEvalOrderIso X).toEquiv) continuous_primeIdealEval

/-- Definitional unfolding of `primeIdealEvalOrderIso`. -/
lemma primeIdealEvalOrderIso_def : primeIdealEvalOrderIso X =
    ⟨Equiv.ofBijective primeIdealEval ⟨primeIdealEval_injective, primeIdealEval_surjective⟩,
      primeIdealEval_le_iff⟩ := by rfl

/-- Definitional unfolding of `primeIdealEvalHomeomorph`. -/
lemma primeIdealEvalHomeomorph_def :
    (primeIdealEvalHomeomorph X).toEquiv = (primeIdealEvalOrderIso X).toEquiv := by rfl

/-- Forward application of `primeIdealEvalOrderIso` equals `primeIdealEval`. -/
@[simp, grind =] lemma primeIdealEvalOrderIso_apply (x : X) :
    primeIdealEvalOrderIso X x = primeIdealEval x := by rfl

/-- Forward application of `primeIdealEvalHomeomorph` equals `primeIdealEval`. -/
@[simp, grind =] lemma primeIdealEvalHomeomorph_apply (x : X) :
    primeIdealEvalHomeomorph X x = primeIdealEval x := by rfl

/-- `primeIdealEvalHomeomorph` preserves and reflects the partial order. -/
theorem primeIdealEvalHomeomorph_le_iff {x y : X} :
    primeIdealEvalHomeomorph X x ≤ primeIdealEvalHomeomorph X y ↔ x ≤ y := by
  rw [primeIdealEvalHomeomorph_apply, primeIdealEvalHomeomorph_apply]; exact primeIdealEval_le_iff

/-- Inverse of `primeIdealEvalHomeomorph` agrees with `(primeIdealEvalOrderIso X).symm`. -/
@[grind =] lemma primeIdealEvalHomeomorph_symm_eq_orderIso_symm
    (P : PrimeIdealSpectrum (ClopenUpperSet X)) :
    (primeIdealEvalHomeomorph X).symm P = (primeIdealEvalOrderIso X).symm P := by rfl

/-- Membership characterization for `(primeIdealEvalOrderIso X).symm P`. -/
@[simp, grind =] lemma mem_primeIdealEvalOrderIso_symm_iff
    {P : PrimeIdealSpectrum (ClopenUpperSet X)} {U : ClopenUpperSet X} :
    (primeIdealEvalOrderIso X).symm P ∈ U ↔ U ∉ P := by
  have h := (primeIdealEvalOrderIso X).apply_symm_apply P
  have hiff : U ∈ primeIdealEval ((primeIdealEvalOrderIso X).symm P) ↔ U ∈ P := by
    change U ∈ primeIdealEvalOrderIso X ((primeIdealEvalOrderIso X).symm P) ↔ U ∈ P; rw [h]
  rw [mem_primeIdealEval_iff] at hiff; exact (not_iff_comm.mp hiff).symm

end EvalIsos

end SpatialEvaluation

/-! ### Contravariant morphism equivalence and `priestleyMorphism_boundedHom_contravariant` -/

section MorphismDuality

section ComapDefs

variable {D : Type u} {E : Type v} {F : Type w}
  [DistribLattice D] [BoundedOrder D] [DistribLattice E] [BoundedOrder E]
  [DistribLattice F] [BoundedOrder F]

private def comapIdeal (h : BoundedLatticeHom D E) (P : PrimeIdealSpectrum E) :
    Order.Ideal D where
  carrier := {a : D | h a ∈ P}
  lower' _ _ hab hb := P.mem_of_le (OrderHomClass.mono h hab) hb
  nonempty' := ⟨⊥, show h ⊥ ∈ P by rw [map_bot]; exact P.bot_mem⟩
  directed' a ha b hb := ⟨a ⊔ b, show h (a ⊔ b) ∈ P by
    rw [map_sup, PrimeIdealSpectrum.sup_mem_iff]; exact ⟨ha, hb⟩, le_sup_left, le_sup_right⟩

private def comapPoint (h : BoundedLatticeHom D E) (P : PrimeIdealSpectrum E) :
    PrimeIdealSpectrum D where
  toIdeal := comapIdeal h P
  isPrime' := by
    have : (comapIdeal h P).IsProper := ⟨fun huniv ↦ by
      have htop : h ⊤ ∈ P := Set.eq_univ_iff_forall.mp huniv ⊤
      rw [map_top] at htop; exact P.top_notMem htop⟩
    refine Order.Ideal.IsPrime.of_mem_or_mem fun {a b} hab ↦ ?_
    change h (a ⊓ b) ∈ P at hab; rwa [map_inf, PrimeIdealSpectrum.inf_mem_iff] at hab

/-- Contravariant spectral pullback `primeIdealComap h` sending `P ↦ h⁻¹(P)`. -/
def primeIdealComap (h : BoundedLatticeHom D E) :
    PrimeIdealSpectrum E →Co PrimeIdealSpectrum D where
  toFun := comapPoint h
  monotone' _ _ hPQ _ ha := hPQ ha
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    have hcomp : (primeIdealToFilterEquiv D ∘ comapPoint h) =
        Order.PriestleySpectrum.comap h ∘ primeIdealToFilterEquiv E := by
      funext P; exact Order.PriestleySpectrum.ext fun _ ↦ Iff.rfl
    change Continuous (primeIdealToFilterEquiv D ∘ comapPoint h)
    rw [hcomp]
    exact (Order.PriestleySpectrum.comap h).continuous_toFun.comp
      PrimeIdealSpectrum.continuous_primeIdealToFilterEquiv

/-- Definitional characterization of `primeIdealComap`. -/
lemma primeIdealComap_def (h : BoundedLatticeHom D E) (P : PrimeIdealSpectrum E) :
    ((primeIdealComap h P : PrimeIdealSpectrum D) : Set D) = h ⁻¹' (P : Set E) := by rfl

/-- Membership characterization for `primeIdealComap`. -/
@[simp, grind =] lemma mem_primeIdealComap_iff {h : BoundedLatticeHom D E}
    {P : PrimeIdealSpectrum E} {a : D} : a ∈ primeIdealComap h P ↔ h a ∈ P := by rfl

/-- Intertwining between `primeIdealComap` and `Order.PriestleySpectrum.comap`. -/
@[simp, grind =] lemma primeIdealToFilterEquiv_primeIdealComap (h : BoundedLatticeHom D E)
    (P : PrimeIdealSpectrum E) :
    primeIdealToFilterEquiv D (primeIdealComap h P) =
      Order.PriestleySpectrum.comap h (primeIdealToFilterEquiv E P) :=
  Order.PriestleySpectrum.ext fun _ ↦ by simp

variable (D) in
/-- Pullback along `BoundedLatticeHom.id D` is `ContinuousOrderHom.id`. -/
@[simp, grind =] theorem primeIdealComap_id :
    primeIdealComap (BoundedLatticeHom.id D) = ContinuousOrderHom.id (PrimeIdealSpectrum D) :=
  ContinuousOrderHom.ext fun _ ↦ PrimeIdealSpectrum.ext fun _ ↦ by simp

/-- Contravariant functoriality of `primeIdealComap`. -/
@[simp, grind =] theorem primeIdealComap_comp (g : BoundedLatticeHom E F)
    (f : BoundedLatticeHom D E) :
    primeIdealComap (g.comp f) = (primeIdealComap f).comp (primeIdealComap g) :=
  ContinuousOrderHom.ext fun _ ↦ PrimeIdealSpectrum.ext fun _ ↦ by simp

/-- Preimage of `basicUpSet a` under `primeIdealComap h`. -/
@[simp, grind =] theorem preimage_basicUpSet_primeIdealComap (h : BoundedLatticeHom D E)
    (a : D) :
    primeIdealComap h ⁻¹' PrimeIdealSpectrum.basicUpSet a =
      PrimeIdealSpectrum.basicUpSet (h a) := by ext P; simp

/-- Pullback of `basicClopenUp a` along `primeIdealComap h`. -/
@[simp, grind =] theorem comapClopenUpperSet_primeIdealComap_basicClopenUp
    (h : BoundedLatticeHom D E) (a : D) :
    PaperLib.ContinuousOrderHom.comapClopenUpperSet (primeIdealComap h)
        (PrimeIdealSpectrum.basicClopenUp a) =
      PrimeIdealSpectrum.basicClopenUp (h a) := SetLike.ext fun _ ↦ by simp

/-- Naturality of `priestleyDualityClopenUpSetLatticeIso` with respect to `primeIdealComap`. -/
@[grind =] theorem comapClopenUpperSet_primeIdealComap_latticeIso
    (h : BoundedLatticeHom D E) (a : D) :
    PaperLib.ContinuousOrderHom.comapClopenUpperSet (primeIdealComap h)
        (priestleyDualityClopenUpSetLatticeIso D a) =
      priestleyDualityClopenUpSetLatticeIso E (h a) :=
  comapClopenUpperSet_primeIdealComap_basicClopenUp h a

end ComapDefs

/-- Naturality of `primeIdealEval` with respect to `primeIdealComap`. -/
@[simp, grind =] theorem primeIdealComap_comapClopenUpperSet_primeIdealEval
    {X : Type u} {Y : Type v} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (f : X →Co Y) (x : X) :
    primeIdealComap (PaperLib.ContinuousOrderHom.comapClopenUpperSet f) (primeIdealEval x) =
      primeIdealEval (f x) :=
  PrimeIdealSpectrum.ext fun _ ↦ by simp

section ComapBijection

variable (D : Type u) (E : Type v) [DistribLattice D] [BoundedOrder D]
  [DistribLattice E] [BoundedOrder E]

/-- Contravariant bijection
`(BoundedLatticeHom D E) ≃ (PrimeIdealSpectrum E →Co PrimeIdealSpectrum D)`. -/
noncomputable def primeIdealComapEquiv :
    BoundedLatticeHom D E ≃ (PrimeIdealSpectrum E →Co PrimeIdealSpectrum D) where
  toFun := primeIdealComap
  invFun f :=
    ((priestleyDualityClopenUpSetLatticeIso E).symm :
      BoundedLatticeHom (ClopenUpperSet (PrimeIdealSpectrum E)) E).comp
        ((PaperLib.ContinuousOrderHom.comapClopenUpperSet f).comp
          (priestleyDualityClopenUpSetLatticeIso D :
            BoundedLatticeHom D (ClopenUpperSet (PrimeIdealSpectrum D))))
  left_inv h := BoundedLatticeHom.ext fun a ↦ by
    change (priestleyDualityClopenUpSetLatticeIso E).symm
      (PaperLib.ContinuousOrderHom.comapClopenUpperSet (primeIdealComap h)
        (priestleyDualityClopenUpSetLatticeIso D a)) = h a
    rw [comapClopenUpperSet_primeIdealComap_latticeIso]
    exact (priestleyDualityClopenUpSetLatticeIso E).symm_apply_apply (h a)
  right_inv f := ContinuousOrderHom.ext fun P ↦ PrimeIdealSpectrum.ext fun a ↦ by
    change (priestleyDualityClopenUpSetLatticeIso E).symm
      (PaperLib.ContinuousOrderHom.comapClopenUpperSet f
        (priestleyDualityClopenUpSetLatticeIso D a)) ∈ P ↔ a ∈ f P
    rw [mem_priestleyDualityClopenUpSetLatticeIso_symm_iff,
      PaperLib.ContinuousOrderHom.mem_comapClopenUpperSet_iff,
      mem_priestleyDualityClopenUpSetLatticeIso_iff, not_not]

/-- Definitional unfolding of `primeIdealComapEquiv`. -/
lemma primeIdealComapEquiv_def :
    (primeIdealComapEquiv D E : BoundedLatticeHom D E → _) = primeIdealComap := by rfl

variable {D E}

/-- Forward application of `primeIdealComapEquiv` equals `primeIdealComap`. -/
@[simp, grind =] lemma primeIdealComapEquiv_apply (h : BoundedLatticeHom D E) :
    primeIdealComapEquiv D E h = primeIdealComap h := by rfl

/-- Inverse application of `primeIdealComapEquiv`. -/
@[simp, grind =] lemma primeIdealComapEquiv_symm_apply
    (f : PrimeIdealSpectrum E →Co PrimeIdealSpectrum D) (a : D) :
    (primeIdealComapEquiv D E).symm f a =
      (priestleyDualityClopenUpSetLatticeIso E).symm
        (PaperLib.ContinuousOrderHom.comapClopenUpperSet f
          (priestleyDualityClopenUpSetLatticeIso D a)) := by rfl

end ComapBijection

section EpiMonoAndEmbeddings

/-- Surjectivity of `primeIdealComap h` is equivalent to injectivity of `h`. -/
theorem surjective_primeIdealComap_iff_injective {D : Type u} {E : Type v}
    [DistribLattice D] [BoundedOrder D] [DistribLattice E] [BoundedOrder E]
    (h : BoundedLatticeHom D E) :
    Function.Surjective (primeIdealComap h) ↔ Function.Injective h := by
  have heqv : Function.Surjective (primeIdealComap h) ↔
      Function.Surjective (Order.PriestleySpectrum.comap h) := by
    refine ⟨fun hsurj Q ↦ ?_, fun hsurj P ↦ ?_⟩
    · obtain ⟨P, hP⟩ := hsurj ((primeIdealToFilterEquiv D).symm Q)
      refine ⟨primeIdealToFilterEquiv E P, ?_⟩
      rw [← primeIdealToFilterEquiv_primeIdealComap, hP, Equiv.apply_symm_apply]
    · obtain ⟨Q, hQ⟩ := hsurj (primeIdealToFilterEquiv D P)
      refine ⟨(primeIdealToFilterEquiv E).symm Q, (primeIdealToFilterEquiv D).injective ?_⟩
      rw [primeIdealToFilterEquiv_primeIdealComap, Equiv.apply_symm_apply, hQ]
  exact heqv.trans (Order.PriestleySpectrum.surjective_comap_iff_injective h)

/-- Every order-reflecting continuous monotone map from a compact partially ordered space into a
Priestley space is a topological embedding. -/
theorem isEmbedding_of_continuous_order_reflecting {X : Type u} {Y : Type v}
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [PriestleySpace Y]
    (f : X →Co Y) (hle : ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂) :
    Topology.IsEmbedding f := by
  have hinj : Function.Injective f := fun x₁ x₂ h ↦
    le_antisymm ((hle x₁ x₂).mp h.le) ((hle x₂ x₁).mp h.ge)
  exact (f.continuous_toFun.isClosedEmbedding hinj).isEmbedding

/-- Surjective homomorphisms `h : BoundedLatticeHom D E` correspond precisely to Priestley
embeddings (`Topology.IsEmbedding` and order-reflecting) under `primeIdealComap`. -/
theorem isEmbedding_primeIdealComap_iff_surjective {D : Type u} {E : Type v}
    [DistribLattice D] [BoundedOrder D] [DistribLattice E] [BoundedOrder E]
    (h : BoundedLatticeHom D E) :
    (Topology.IsEmbedding (primeIdealComap h) ∧
      ∀ P Q : PrimeIdealSpectrum E, primeIdealComap h P ≤ primeIdealComap h Q ↔ P ≤ Q) ↔
      Function.Surjective h := by
  have hrefl : (∀ P Q : PrimeIdealSpectrum E, primeIdealComap h P ≤ primeIdealComap h Q ↔ P ≤ Q) ↔
      Function.Surjective h := by
    have hmap : (∀ P Q : PrimeIdealSpectrum E,
        primeIdealComap h P ≤ primeIdealComap h Q ↔ P ≤ Q) ↔
        ∀ P Q : Order.PriestleySpectrum E,
          Order.PriestleySpectrum.comap h P ≤ Order.PriestleySpectrum.comap h Q ↔ P ≤ Q := by
      refine ⟨fun hP Q₁ Q₂ ↦ ?_, fun hQ P₁ P₂ ↦ ?_⟩
      · have h1 : Order.PriestleySpectrum.comap h Q₁ ≤ Order.PriestleySpectrum.comap h Q₂ ↔
            primeIdealComap h ((primeIdealToFilterEquiv E).symm Q₁) ≤
              primeIdealComap h ((primeIdealToFilterEquiv E).symm Q₂) := by
          rw [← (primeIdealEquivFilterOrderIso D).le_iff_le]
          simp only [primeIdealEquivFilterOrderIso_apply, primeIdealToFilterEquiv_primeIdealComap,
            Equiv.apply_symm_apply]
        have h2 : Q₁ ≤ Q₂ ↔ (primeIdealToFilterEquiv E).symm Q₁ ≤
            (primeIdealToFilterEquiv E).symm Q₂ :=
          ((primeIdealEquivFilterOrderIso E).symm.le_iff_le).symm
        exact h1.trans ((hP _ _).trans h2.symm)
      · rw [← (primeIdealEquivFilterOrderIso D).le_iff_le,
          ← (primeIdealEquivFilterOrderIso E).le_iff_le]
        simp only [primeIdealEquivFilterOrderIso_apply, primeIdealToFilterEquiv_primeIdealComap]
        exact hQ _ _
    exact hmap.trans (Order.PriestleySpectrum.map_le_iff_comap_iff_surjective h)
  exact ⟨fun ⟨_, hle⟩ ↦ hrefl.mp hle, fun hsurj ↦
    ⟨isEmbedding_of_continuous_order_reflecting (primeIdealComap h) (hrefl.mpr hsurj),
      hrefl.mpr hsurj⟩⟩

/-- Dual embedding characterization for `f : X →Co Y`. -/
theorem surjective_comapClopenUpperSet_iff_isEmbedding_and_map_le_iff {X : Type u} {Y : Type v}
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
    [PartialOrder Y] [TopologicalSpace Y] [PriestleySpace Y]
    (f : X →Co Y) :
    Function.Surjective (PaperLib.ContinuousOrderHom.comapClopenUpperSet f) ↔
      (Topology.IsEmbedding f ∧ ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂) := by
  rw [PaperLib.ContinuousOrderHom.surjective_comapClopenUpperSet_iff_map_le_iff]
  exact ⟨fun hle ↦ ⟨isEmbedding_of_continuous_order_reflecting f hle, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩

/-- **Contravariant Priestley Morphism Duality**: packages the contravariant bijection
`(BoundedLatticeHom D E) ≃ (PrimeIdealSpectrum E →Co PrimeIdealSpectrum D)` respecting `id` and
`comp`, surjective–injective duality, Priestley embedding–surjection duality, and the dual
statements for `f : X →Co Y` and `PaperLib.ContinuousOrderHom.comapClopenUpperSet f`. -/
theorem priestleyMorphism_boundedHom_contravariant :
    (∀ (D : Type u) (E : Type v) [DistribLattice D] [BoundedOrder D]
        [DistribLattice E] [BoundedOrder E],
      ∃ e : BoundedLatticeHom D E ≃ (PrimeIdealSpectrum E →Co PrimeIdealSpectrum D),
        (∀ h, e h = primeIdealComap h) ∧
        (∀ h : BoundedLatticeHom D E,
          Function.Surjective (primeIdealComap h) ↔ Function.Injective h) ∧
        (∀ h : BoundedLatticeHom D E,
          (Topology.IsEmbedding (primeIdealComap h) ∧
            ∀ P Q : PrimeIdealSpectrum E,
              primeIdealComap h P ≤ primeIdealComap h Q ↔ P ≤ Q) ↔
            Function.Surjective h)) ∧
    (∀ (D : Type u) [DistribLattice D] [BoundedOrder D],
      primeIdealComap (BoundedLatticeHom.id D) = ContinuousOrderHom.id (PrimeIdealSpectrum D)) ∧
    (∀ (D : Type u) (E : Type v) (F : Type w) [DistribLattice D] [BoundedOrder D]
        [DistribLattice E] [BoundedOrder E] [DistribLattice F] [BoundedOrder F]
        (g : BoundedLatticeHom E F) (f : BoundedLatticeHom D E),
      primeIdealComap (g.comp f) = (primeIdealComap f).comp (primeIdealComap g)) ∧
    (∀ (X : Type u) (Y : Type v) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
        [PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y]
        [PriestleySpace Y],
      ∃ e' : (X →Co Y) ≃ BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X),
        (∀ f, e' f = PaperLib.ContinuousOrderHom.comapClopenUpperSet f) ∧
        (∀ f : X →Co Y,
          Function.Injective (PaperLib.ContinuousOrderHom.comapClopenUpperSet f) ↔
            Function.Surjective f) ∧
        (∀ f : X →Co Y,
          Function.Surjective (PaperLib.ContinuousOrderHom.comapClopenUpperSet f) ↔
            (Topology.IsEmbedding f ∧ ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂))) ∧
    (∀ (X : Type u) [Preorder X] [TopologicalSpace X],
      PaperLib.ContinuousOrderHom.comapClopenUpperSet (ContinuousOrderHom.id X) =
        BoundedLatticeHom.id (ClopenUpperSet X)) ∧
    (∀ (X : Type u) (Y : Type v) (Z : Type w) [Preorder X] [TopologicalSpace X]
        [Preorder Y] [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z]
        (g : Y →Co Z) (f : X →Co Y),
      PaperLib.ContinuousOrderHom.comapClopenUpperSet (g.comp f) =
        (PaperLib.ContinuousOrderHom.comapClopenUpperSet f).comp
          (PaperLib.ContinuousOrderHom.comapClopenUpperSet g)) := by
  refine ⟨fun D E _ _ _ _ ↦ ⟨primeIdealComapEquiv D E, fun _ ↦ rfl,
      surjective_primeIdealComap_iff_injective, isEmbedding_primeIdealComap_iff_surjective⟩,
    primeIdealComap_id, fun D E F _ _ _ _ _ _ g f ↦ primeIdealComap_comp g f,
    fun X Y _ _ _ _ _ _ _ _ ↦ ⟨PaperLib.ContinuousOrderHom.comapEquiv X Y, fun _ ↦ rfl,
      PaperLib.ContinuousOrderHom.injective_comapClopenUpperSet_iff_surjective,
      surjective_comapClopenUpperSet_iff_isEmbedding_and_map_le_iff⟩,
    fun X _ _ ↦ PaperLib.ContinuousOrderHom.comapClopenUpperSet_id,
    fun X Y Z _ _ _ _ _ _ g f ↦ PaperLib.ContinuousOrderHom.comapClopenUpperSet_comp g f⟩

end EpiMonoAndEmbeddings

end MorphismDuality

/-! ### Categorical equivalence `BddDistLat.{u}ᵒᵖ ≌ Order.PriestleySpaceCat.{u}` -/

section CategoricalEquivalence

/-- Contravariant prime-ideal Priestley spectrum functor
`BddDistLat.{u}ᵒᵖ ⥤ Order.PriestleySpaceCat.{u}`. -/
@[expose] noncomputable def primeIdealSpecFunctor :
    BddDistLat.{u}ᵒᵖ ⥤ Order.PriestleySpaceCat.{u} where
  obj D := Order.PriestleySpaceCat.of (PrimeIdealSpectrum D.unop)
  map f := Order.PriestleySpaceCat.ofHom (primeIdealComap f.unop.hom)
  map_id _ := Order.PriestleySpaceCat.hom_ext (primeIdealComap_id _)
  map_comp _ _ := Order.PriestleySpaceCat.hom_ext (primeIdealComap_comp _ _)

/-- Object action of `primeIdealSpecFunctor`. -/
@[simp, grind =] lemma primeIdealSpecFunctor_obj (D : BddDistLat.{u}ᵒᵖ) :
    primeIdealSpecFunctor.obj D = Order.PriestleySpaceCat.of (PrimeIdealSpectrum D.unop) := rfl

/-- Morphism action of `primeIdealSpecFunctor`. -/
@[simp, grind =] lemma primeIdealSpecFunctor_map {D E : BddDistLat.{u}ᵒᵖ} (f : D ⟶ E) :
    primeIdealSpecFunctor.map f = Order.PriestleySpaceCat.ofHom (primeIdealComap f.unop.hom) :=
  rfl

/-- Pointwise evaluation of `primeIdealSpecFunctor.map f`. -/
lemma primeIdealSpecFunctor_map_apply {D E : BddDistLat.{u}ᵒᵖ} (f : D ⟶ E)
    (P : PrimeIdealSpectrum D.unop) :
    primeIdealSpecFunctor.map f P = primeIdealComap f.unop.hom P := rfl

/-- Unit natural isomorphism
`𝟭 BddDistLat.{u}ᵒᵖ ≅ primeIdealSpecFunctor ⋙ Order.PriestleySpaceCat.clopenUpperSetFunctor`. -/
@[expose] noncomputable def primeIdealUnitIso :
    𝟭 BddDistLat.{u}ᵒᵖ ≅
      primeIdealSpecFunctor.{u} ⋙ Order.PriestleySpaceCat.clopenUpperSetFunctor.{u} :=
  NatIso.ofComponents
    (fun D ↦ (BddDistLat.Iso.mk (priestleyDualityClopenUpSetLatticeIso D.unop)).symm.op)
    (fun {D E} f ↦ Quiver.Hom.unop_inj <| BddDistLat.ext fun U ↦ by
      change f.unop.hom ((priestleyDualityClopenUpSetLatticeIso E.unop).symm U) =
        (priestleyDualityClopenUpSetLatticeIso D.unop).symm
          (PaperLib.ContinuousOrderHom.comapClopenUpperSet (primeIdealComap f.unop.hom) U)
      apply (priestleyDualityClopenUpSetLatticeIso D.unop).injective
      rw [OrderIso.apply_symm_apply]
      conv_rhs => rw [← (priestleyDualityClopenUpSetLatticeIso E.unop).apply_symm_apply U]
      exact (comapClopenUpperSet_primeIdealComap_latticeIso f.unop.hom _).symm)

/-- Definitional component formula for `primeIdealUnitIso`. -/
lemma primeIdealUnitIso_app_def (D : BddDistLat.{u}ᵒᵖ) :
    primeIdealUnitIso.app D =
      (BddDistLat.Iso.mk (priestleyDualityClopenUpSetLatticeIso D.unop)).symm.op := by rfl

/-- Forward naturality component of `primeIdealUnitIso`. -/
@[simp, grind =] lemma primeIdealUnitIso_hom_app (D : BddDistLat.{u}ᵒᵖ) :
    primeIdealUnitIso.hom.app D =
      (BddDistLat.ofHom ((priestleyDualityClopenUpSetLatticeIso D.unop).symm :
        BoundedLatticeHom (ClopenUpperSet (PrimeIdealSpectrum D.unop)) D.unop)).op := by rfl

/-- Inverse naturality component of `primeIdealUnitIso`. -/
@[simp, grind =] lemma primeIdealUnitIso_inv_app (D : BddDistLat.{u}ᵒᵖ) :
    primeIdealUnitIso.inv.app D =
      (BddDistLat.ofHom (priestleyDualityClopenUpSetLatticeIso D.unop :
        BoundedLatticeHom D.unop (ClopenUpperSet (PrimeIdealSpectrum D.unop)))).op := by rfl

/-- Counit natural isomorphism
`Order.PriestleySpaceCat.clopenUpperSetFunctor ⋙ primeIdealSpecFunctor ≅ 𝟭 PriestleySpaceCat`.
-/
@[expose] noncomputable def primeIdealCounitIso :
    Order.PriestleySpaceCat.clopenUpperSetFunctor.{u} ⋙ primeIdealSpecFunctor.{u} ≅
      𝟭 Order.PriestleySpaceCat.{u} :=
  NatIso.ofComponents
    (fun X ↦ (Order.PriestleySpaceCat.isoOfHomeomorph (primeIdealEvalHomeomorph X)
      fun x₁ x₂ ↦ primeIdealEvalHomeomorph_le_iff X (x := x₁) (y := x₂)).symm)
    (fun {X Y} g ↦ Order.PriestleySpaceCat.ext fun P ↦ by
      let P' : PrimeIdealSpectrum (ClopenUpperSet X) := P
      apply (primeIdealEvalOrderIso Y).injective
      have h1 : primeIdealEvalOrderIso Y ((primeIdealEvalHomeomorph Y).symm
          (primeIdealComap (PaperLib.ContinuousOrderHom.comapClopenUpperSet g.hom) P')) =
          primeIdealComap (PaperLib.ContinuousOrderHom.comapClopenUpperSet g.hom) P' := by
        rw [primeIdealEvalHomeomorph_symm_eq_orderIso_symm]
        exact (primeIdealEvalOrderIso Y).apply_symm_apply _
      have h2 : primeIdealEval ((primeIdealEvalHomeomorph X).symm P') = P' :=
        (primeIdealEvalHomeomorph X).apply_symm_apply P'
      change primeIdealEvalOrderIso Y ((primeIdealEvalHomeomorph Y).symm
          (primeIdealComap (PaperLib.ContinuousOrderHom.comapClopenUpperSet g.hom) P')) =
        primeIdealEvalOrderIso Y (g ((primeIdealEvalHomeomorph X).symm P'))
      rw [h1, primeIdealEvalOrderIso_apply,
        ← primeIdealComap_comapClopenUpperSet_primeIdealEval g.hom, h2])

/-- Definitional component formula for `primeIdealCounitIso`. -/
lemma primeIdealCounitIso_app_def (X : Order.PriestleySpaceCat.{u}) :
    primeIdealCounitIso.app X =
      (Order.PriestleySpaceCat.isoOfHomeomorph (primeIdealEvalHomeomorph X)
        fun x₁ x₂ ↦ primeIdealEvalHomeomorph_le_iff X (x := x₁) (y := x₂)).symm := by rfl

/-- Pointwise evaluation of `primeIdealCounitIso.hom.app X`. -/
@[grind =] lemma primeIdealCounitIso_hom_app_apply (X : Order.PriestleySpaceCat.{u})
    (P : PrimeIdealSpectrum (ClopenUpperSet X)) :
    primeIdealCounitIso.hom.app X P = (primeIdealEvalHomeomorph X).symm P := by rfl

/-- Pointwise evaluation of `primeIdealCounitIso.inv.app X`. -/
@[grind =] lemma primeIdealCounitIso_inv_app_apply (X : Order.PriestleySpaceCat.{u}) (x : X) :
    primeIdealCounitIso.inv.app X x = primeIdealEval x := by rfl

/-- **Categorical Priestley Duality (Prime-Ideal Form)**: `BddDistLat.{u}ᵒᵖ ≌ PriestleySpaceCat`.
-/
@[expose] noncomputable def primeIdealPriestleyEquivalence :
    BddDistLat.{u}ᵒᵖ ≌ Order.PriestleySpaceCat.{u} where
  functor := primeIdealSpecFunctor.{u}
  inverse := Order.PriestleySpaceCat.clopenUpperSetFunctor.{u}
  unitIso := primeIdealUnitIso.{u}
  counitIso := primeIdealCounitIso.{u}
  functor_unitIso_comp D := by
    ext P
    let P' : PrimeIdealSpectrum D.unop := P
    let Q : PrimeIdealSpectrum (ClopenUpperSet (PrimeIdealSpectrum D.unop)) :=
      primeIdealComap ((priestleyDualityClopenUpSetLatticeIso D.unop).symm :
        BoundedLatticeHom (ClopenUpperSet (PrimeIdealSpectrum D.unop)) D.unop) P'
    apply (primeIdealEvalHomeomorph (PrimeIdealSpectrum D.unop)).injective
    change primeIdealEvalHomeomorph (PrimeIdealSpectrum D.unop)
        ((primeIdealEvalHomeomorph (PrimeIdealSpectrum D.unop)).symm Q) =
      primeIdealEvalHomeomorph (PrimeIdealSpectrum D.unop) P'
    rw [Homeomorph.apply_symm_apply]
    apply PrimeIdealSpectrum.ext; intro U
    change (priestleyDualityClopenUpSetLatticeIso D.unop).symm U ∈ P' ↔ P' ∉ U
    exact mem_priestleyDualityClopenUpSetLatticeIso_symm_iff

/-- Functor projection of `primeIdealPriestleyEquivalence`. -/
@[simp, grind =] lemma primeIdealPriestleyEquivalence_functor :
    primeIdealPriestleyEquivalence.{u}.functor = primeIdealSpecFunctor.{u} := rfl

/-- Inverse projection of `primeIdealPriestleyEquivalence`. -/
@[simp, grind =] lemma primeIdealPriestleyEquivalence_inverse :
    primeIdealPriestleyEquivalence.{u}.inverse =
      Order.PriestleySpaceCat.clopenUpperSetFunctor.{u} := rfl

/-- Unit isomorphism projection of `primeIdealPriestleyEquivalence`. -/
@[simp, grind =] lemma primeIdealPriestleyEquivalence_unitIso :
    primeIdealPriestleyEquivalence.{u}.unitIso = primeIdealUnitIso.{u} := rfl

/-- Counit isomorphism projection of `primeIdealPriestleyEquivalence`. -/
@[simp, grind =] lemma primeIdealPriestleyEquivalence_counitIso :
    primeIdealPriestleyEquivalence.{u}.counitIso = primeIdealCounitIso.{u} := rfl

/-- `primeIdealSpecFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalencePrimeIdealSpecFunctor :
    primeIdealSpecFunctor.{u}.IsEquivalence :=
  primeIdealPriestleyEquivalence.{u}.isEquivalence_functor

end CategoricalEquivalence

/-! ### Finite restriction recovering Birkhoff's representation theorem -/

section BirkhoffSpecialization

/-- Every finite partially ordered Priestley space has the discrete topology. -/
theorem discreteTopology_of_finite_priestleySpace (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [Finite X] [PriestleySpace X] : DiscreteTopology X :=
  discreteTopology_iff_forall_isClosed.mpr fun s ↦ s.toFinite.isClosed

namespace PrimeIdealSpectrum

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Finiteness of `PrimeIdealSpectrum L` when `L` is finite. -/
instance instFinite [Finite L] : Finite (PrimeIdealSpectrum L) :=
  Finite.of_injective (fun P : PrimeIdealSpectrum L ↦ (P : Set L)) SetLike.coe_injective

/-- Every finite bounded distributive lattice has discrete Priestley spectrum. -/
instance instDiscreteTopology [Finite L] : DiscreteTopology (PrimeIdealSpectrum L) :=
  discreteTopology_of_finite_priestleySpace (PrimeIdealSpectrum L)

end PrimeIdealSpectrum

section FiniteBirkhoff

private def primeIdealOfSupIrred (L : Type u) [DistribLattice L] [BoundedOrder L]
    (j : {a : L // SupIrred a}) : PrimeIdealSpectrum L :=
  let I : Order.Ideal L :=
    { carrier := {x : L | ¬ (j.1 ≤ x)}
      lower' := fun _ _ hyx hx hjy ↦ hx (hjy.trans hyx)
      nonempty' := ⟨⊥, fun h ↦ (supIrred_iff_ne_bot_and_le_sup_or.mp j.2).1 (le_bot_iff.mp h)⟩
      directed' := fun x hx y hy ↦ ⟨x ⊔ y, fun hsup ↦
        ((supIrred_iff_ne_bot_and_le_sup_or.mp j.2).2 x y hsup).elim hx hy,
        le_sup_left, le_sup_right⟩ }
  ⟨I, by
    have : I.IsProper := ⟨fun huniv ↦ (Set.eq_univ_iff_forall.mp huniv ⊤) le_top⟩
    refine Order.Ideal.IsPrime.of_mem_or_mem fun {x y} hinf ↦ ?_
    change ¬ (j.1 ≤ x ⊓ y) at hinf
    by_contra hnot; rw [not_or] at hnot
    exact hinf (le_inf (Classical.not_not.mp hnot.1) (Classical.not_not.mp hnot.2))⟩

private lemma mem_primeIdealOfSupIrred_iff (L : Type u) [DistribLattice L] [BoundedOrder L]
    (j : {a : L // SupIrred a}) (x : L) :
    x ∈ primeIdealOfSupIrred L j ↔ ¬ (j.1 ≤ x) := Iff.rfl

variable (L : Type u) [DistribLattice L] [BoundedOrder L] [Finite L]

private noncomputable def leastOutsideIdeal (P : PrimeIdealSpectrum L) : L :=
  let _ : DecidablePred (· ∈ P) := Classical.decPred _
  ((P : Set L)ᶜ).toFinite.toFinset.inf id

private lemma leastOutsideIdeal_notMem (P : PrimeIdealSpectrum L) :
    leastOutsideIdeal L P ∉ P := by
  classical
  let s : Finset L := ((P : Set L)ᶜ).toFinite.toFinset
  change s.inf id ∉ P; rw [PrimeIdealSpectrum.finsetInf_mem_iff]
  rintro ⟨x, hx, hxP⟩; exact ((Set.Finite.mem_toFinset _).mp hx) hxP

private lemma le_leastOutsideIdeal_iff {P : PrimeIdealSpectrum L} {x : L} :
    leastOutsideIdeal L P ≤ x ↔ x ∉ P := by
  classical
  exact ⟨fun hle hxP ↦ (leastOutsideIdeal_notMem L P) (P.mem_of_le hle hxP),
    fun hxP ↦ Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hxP)⟩

private lemma leastOutsideIdeal_supIrred (P : PrimeIdealSpectrum L) :
    SupIrred (leastOutsideIdeal L P) := by
  rw [supIrred_iff_ne_bot_and_le_sup_or]
  refine ⟨fun hbot ↦ (leastOutsideIdeal_notMem L P) (hbot ▸ P.bot_mem), fun x y hxy ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hxP : x ∈ P := Classical.not_not.mp fun hx ↦ hnot.1 ((le_leastOutsideIdeal_iff L).mpr hx)
  have hyP : y ∈ P := Classical.not_not.mp fun hy ↦ hnot.2 ((le_leastOutsideIdeal_iff L).mpr hy)
  exact (leastOutsideIdeal_notMem L P) (P.mem_of_le hxy (P.sup_mem_iff.mpr ⟨hxP, hyP⟩))

/-- Canonical order isomorphism `PrimeIdealSpectrum L ≃o ({a : L // SupIrred a})ᵒᵈ` for any
finite bounded distributive lattice `L`. -/
noncomputable def finitePrimeIdealOrderIsoDualSupIrred :
    PrimeIdealSpectrum L ≃o ({a : L // SupIrred a})ᵒᵈ where
  toFun P := OrderDual.toDual ⟨leastOutsideIdeal L P, leastOutsideIdeal_supIrred L P⟩
  invFun j := primeIdealOfSupIrred L (OrderDual.ofDual j)
  left_inv P := PrimeIdealSpectrum.ext fun x ↦ by
    change ¬ (leastOutsideIdeal L P ≤ x) ↔ x ∈ P; rw [le_leastOutsideIdeal_iff, not_not]
  right_inv j := by
    apply OrderDual.toDual.injective; apply Subtype.ext
    change leastOutsideIdeal L (primeIdealOfSupIrred L (OrderDual.ofDual j)) =
      (OrderDual.ofDual j).1
    refine le_antisymm ((le_leastOutsideIdeal_iff L).mpr fun hmem ↦ hmem le_rfl) ?_
    have hnot : leastOutsideIdeal L (primeIdealOfSupIrred L (OrderDual.ofDual j)) ∉
        primeIdealOfSupIrred L (OrderDual.ofDual j) := leastOutsideIdeal_notMem L _
    rw [mem_primeIdealOfSupIrred_iff, not_not] at hnot; exact hnot
  map_rel_iff' {P Q} := by
    change OrderDual.toDual (⟨leastOutsideIdeal L P, leastOutsideIdeal_supIrred L P⟩ :
        {a : L // SupIrred a}) ≤
      OrderDual.toDual ⟨leastOutsideIdeal L Q, leastOutsideIdeal_supIrred L Q⟩ ↔ P ≤ Q
    rw [OrderDual.toDual_le_toDual]
    change leastOutsideIdeal L Q ≤ leastOutsideIdeal L P ↔ P ≤ Q
    refine ⟨fun hle x hxQ ↦ ?_, fun hle ↦ ?_⟩
    · by_contra hxP
      exact (leastOutsideIdeal_notMem L Q)
        (Q.mem_of_le (hle.trans ((le_leastOutsideIdeal_iff L).mpr hxP)) hxQ)
    · exact (le_leastOutsideIdeal_iff L).mpr fun hmem ↦ (leastOutsideIdeal_notMem L P) (hle hmem)

/-- Membership characterization for `(finitePrimeIdealOrderIsoDualSupIrred L).symm`. -/
@[simp, grind =] lemma mem_finitePrimeIdealOrderIsoDualSupIrred_symm_iff
    {j : ({a : L // SupIrred a})ᵒᵈ} {x : L} :
    x ∈ (finitePrimeIdealOrderIsoDualSupIrred L).symm j ↔ ¬ (OrderDual.ofDual j).1 ≤ x := by rfl

/-- Characterization of `(OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P)).1 ≤ x`. -/
@[simp, grind =] lemma le_ofDual_finitePrimeIdealOrderIsoDualSupIrred_iff
    {P : PrimeIdealSpectrum L} {x : L} :
    (OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P)).1 ≤ x ↔ x ∉ P :=
  le_leastOutsideIdeal_iff L

/-- Finite specialization `ClopenUpperSet (PrimeIdealSpectrum L) ≃o LowerSet {a : L // SupIrred a}`.
-/
noncomputable def birkhoffFiniteClopenUpOrderIso :
    ClopenUpperSet (PrimeIdealSpectrum L) ≃o LowerSet {a : L // SupIrred a} where
  toFun U :=
    { carrier := {j | (finitePrimeIdealOrderIsoDualSupIrred L).symm (OrderDual.toDual j) ∈ U}
      lower' := fun _ _ hj₁₂ hj₂ ↦ U.upper ((finitePrimeIdealOrderIsoDualSupIrred L).symm.monotone
        (OrderDual.toDual_le_toDual.mpr hj₁₂)) hj₂ }
  invFun I :=
    ClopenUpperSet.ofIsClopen
      {P : PrimeIdealSpectrum L | OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P) ∈ I}
      (isClopen_discrete _)
      (fun _ _ hPQ hP ↦ I.lower
        (OrderDual.toDual_le_toDual.mp ((finitePrimeIdealOrderIsoDualSupIrred L).monotone hPQ)) hP)
  left_inv U := SetLike.ext fun P ↦ by
    change (finitePrimeIdealOrderIsoDualSupIrred L).symm
        (OrderDual.toDual (OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P))) ∈ U ↔
      P ∈ U
    simp
  right_inv I := SetLike.ext fun j ↦ by
    change OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L
      ((finitePrimeIdealOrderIsoDualSupIrred L).symm (OrderDual.toDual j))) ∈ I ↔ j ∈ I
    simp
  map_rel_iff' {U V} := by
    refine ⟨fun hle P hPU ↦ ?_, fun hle j hjU ↦ hle hjU⟩
    have hPU' : (finitePrimeIdealOrderIsoDualSupIrred L).symm
        (OrderDual.toDual (OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P))) ∈ U := by
      simpa using hPU
    have hPV' : (finitePrimeIdealOrderIsoDualSupIrred L).symm
        (OrderDual.toDual (OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P))) ∈ V :=
      hle hPU'
    simpa using hPV'

/-- Definitional unfolding of `birkhoffFiniteClopenUpOrderIso`. -/
lemma birkhoffFiniteClopenUpOrderIso_def
    (U : ClopenUpperSet (PrimeIdealSpectrum L)) :
    (birkhoffFiniteClopenUpOrderIso L U : Set {a : L // SupIrred a}) =
      {j | (finitePrimeIdealOrderIsoDualSupIrred L).symm (OrderDual.toDual j) ∈ U} := by rfl

/-- Membership characterization for `birkhoffFiniteClopenUpOrderIso`. -/
@[simp, grind =] lemma mem_birkhoffFiniteClopenUpOrderIso_iff
    {U : ClopenUpperSet (PrimeIdealSpectrum L)} {j : {a : L // SupIrred a}} :
    j ∈ birkhoffFiniteClopenUpOrderIso L U ↔
      (finitePrimeIdealOrderIsoDualSupIrred L).symm (OrderDual.toDual j) ∈ U := by rfl

/-- Membership characterization for `(birkhoffFiniteClopenUpOrderIso L).symm`. -/
@[simp, grind =] lemma mem_birkhoffFiniteClopenUpOrderIso_symm_iff
    {I : LowerSet {a : L // SupIrred a}} {P : PrimeIdealSpectrum L} :
    P ∈ (birkhoffFiniteClopenUpOrderIso L).symm I ↔
      OrderDual.ofDual (finitePrimeIdealOrderIsoDualSupIrred L P) ∈ I := by rfl

/-- **Birkhoff Specialization of Priestley Duality**: composing
`priestleyDualityClopenUpSetLatticeIso L` with
`birkhoffFiniteClopenUpOrderIso L` equals `OrderIso.lowerSetSupIrredOfFinite L`. -/
theorem birkhoffFiniteClopenUpOrderIso_comp :
    (priestleyDualityClopenUpSetLatticeIso L).trans
        (birkhoffFiniteClopenUpOrderIso L) =
      OrderIso.lowerSetSupIrredOfFinite L := by
  ext a j
  simp only [OrderIso.coe_trans, Function.comp_apply, SetLike.mem_coe,
    mem_birkhoffFiniteClopenUpOrderIso_iff,
    priestleyDualityClopenUpSetLatticeIso_apply, PrimeIdealSpectrum.mem_basicClopenUp_iff,
    mem_finitePrimeIdealOrderIsoDualSupIrred_symm_iff, OrderDual.ofDual_toDual, not_not,
    OrderIso.mem_lowerSetSupIrredOfFinite_iff]

/-- Pointwise Birkhoff recovery identity for `a : L`. -/
theorem birkhoffFiniteClopenUpOrderIso_apply_latticeIso
    (a : L) :
    birkhoffFiniteClopenUpOrderIso L
        (priestleyDualityClopenUpSetLatticeIso L a) = OrderIso.lowerSetSupIrredOfFinite L a :=
  congrArg (fun e : L ≃o LowerSet {a : L // SupIrred a} ↦ e a)
    (birkhoffFiniteClopenUpOrderIso_comp L)

end FiniteBirkhoff

end BirkhoffSpecialization

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private theorem card_primeIdealSpectrum_eq_fintype_card {L : Type u} [DistribLattice L]
    [BoundedOrder L] [Finite L] {α : Type*} [Fintype α] (e : {a : L // SupIrred a} ≃ α) :
    Nat.card (PrimeIdealSpectrum L) = Fintype.card α := by
  have heq : PrimeIdealSpectrum L ≃ α :=
    ((finitePrimeIdealOrderIsoDualSupIrred L).toEquiv.trans OrderDual.ofDual).trans e
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]

/-- Witness on `Bool`: `Nat.card (PrimeIdealSpectrum Bool) = 1` and strict separation. -/
private theorem witness_bool_primeIdealSpectrum :
    Nat.card (PrimeIdealSpectrum Bool) = 1 ∧
      priestleyDualityClopenUpSetLatticeIso Bool false <
        priestleyDualityClopenUpSetLatticeIso Bool true ∧
      primeIdealEvalOrderIso Bool false < primeIdealEvalOrderIso Bool true := by
  refine ⟨?_, (priestleyDualityClopenUpSetLatticeIso Bool).strictMono (by decide),
    (primeIdealEvalOrderIso Bool).strictMono (by decide)⟩
  have hsub : {a : Bool // SupIrred a} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨true, by
        rw [supIrred_iff_ne_bot_and_le_sup_or]
        refine ⟨by decide, fun x y _ ↦ ?_⟩; cases x <;> cases y <;> simp_all⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        cases a
        · exact False.elim ((supIrred_iff_ne_bot_and_le_sup_or.mp ha).1 rfl)
        · rfl
      right_inv := fun () ↦ rfl }
  rw [card_primeIdealSpectrum_eq_fintype_card hsub, Fintype.card_punit]

/-- Witness on `Fin 3`: cardinality `2` and strictly comparable prime ideals `P < Q`. -/
private theorem witness_fin3_primeIdealSpectrum :
    Nat.card (PrimeIdealSpectrum (Fin 3)) = 2 ∧ ∃ P Q : PrimeIdealSpectrum (Fin 3), P < Q := by
  have h1 : SupIrred (1 : Fin 3) := by
    rw [supIrred_iff_ne_bot_and_le_sup_or]
    refine ⟨by decide, fun x y _ ↦ ?_⟩; fin_cases x <;> fin_cases y <;> simp_all
  have h2 : SupIrred (2 : Fin 3) := by
    rw [supIrred_iff_ne_bot_and_le_sup_or]
    refine ⟨by decide, fun x y _ ↦ ?_⟩; fin_cases x <;> fin_cases y <;> simp_all
  refine ⟨?_, ?_⟩
  · let e : {a : Fin 3 // SupIrred a} ≃ Fin 2 :=
      { toFun := fun ⟨a, _⟩ ↦ if a = 1 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨1, h1⟩ else ⟨2, h2⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          fin_cases a
          · exact False.elim ((supIrred_iff_ne_bot_and_le_sup_or.mp ha).1 rfl)
          · rfl
          · rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [card_primeIdealSpectrum_eq_fintype_card e, Fintype.card_fin]
  · refine ⟨(finitePrimeIdealOrderIsoDualSupIrred (Fin 3)).symm (OrderDual.toDual ⟨2, h2⟩),
      (finitePrimeIdealOrderIsoDualSupIrred (Fin 3)).symm (OrderDual.toDual ⟨1, h1⟩),
      (finitePrimeIdealOrderIsoDualSupIrred (Fin 3)).symm.strictMono ?_⟩
    rw [OrderDual.toDual_lt_toDual]; exact show (1 : Fin 3) < 2 by decide

/-- Witness on `Fin 2 × Fin 2`: cardinality `2` and two incomparable prime ideals. -/
private theorem witness_fin2_prod_primeIdealSpectrum :
    Nat.card (PrimeIdealSpectrum (Fin 2 × Fin 2)) = 2 ∧
      ∃ P Q : PrimeIdealSpectrum (Fin 2 × Fin 2), P ≠ Q ∧ ¬ (P ≤ Q) ∧ ¬ (Q ≤ P) := by
  have h10 : SupIrred ((1, 0) : Fin 2 × Fin 2) := by
    rw [supIrred_iff_ne_bot_and_le_sup_or]; refine ⟨by decide, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ _ ↦ ?_⟩
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> simp_all
  have h01 : SupIrred ((0, 1) : Fin 2 × Fin 2) := by
    rw [supIrred_iff_ne_bot_and_le_sup_or]; refine ⟨by decide, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ _ ↦ ?_⟩
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> simp_all
  refine ⟨?_, ?_⟩
  · let e : {a : Fin 2 × Fin 2 // SupIrred a} ≃ Fin 2 :=
      { toFun := fun ⟨a, _⟩ ↦ if a = (1, 0) then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨(1, 0), h10⟩ else ⟨(0, 1), h01⟩
        left_inv := fun ⟨⟨a₁, a₂⟩, ha⟩ ↦ by
          fin_cases a₁ <;> fin_cases a₂
          · exact False.elim ((supIrred_iff_ne_bot_and_le_sup_or.mp ha).1 rfl)
          · rfl
          · rfl
          · exfalso
            rcases (supIrred_iff_ne_bot_and_le_sup_or.mp ha).2 (1, 0) (0, 1) le_rfl with h | h
            · exact absurd h (by decide)
            · exact absurd h (by decide)
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [card_primeIdealSpectrum_eq_fintype_card e, Fintype.card_fin]
  · let P : PrimeIdealSpectrum (Fin 2 × Fin 2) :=
      (finitePrimeIdealOrderIsoDualSupIrred (Fin 2 × Fin 2)).symm (OrderDual.toDual ⟨(1, 0), h10⟩)
    let Q : PrimeIdealSpectrum (Fin 2 × Fin 2) :=
      (finitePrimeIdealOrderIsoDualSupIrred (Fin 2 × Fin 2)).symm (OrderDual.toDual ⟨(0, 1), h01⟩)
    refine ⟨P, Q, fun hPQ ↦ ?_, fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have hinj := (finitePrimeIdealOrderIsoDualSupIrred (Fin 2 × Fin 2)).symm.injective hPQ
      have heq : ((1, 0) : Fin 2 × Fin 2) = (0, 1) :=
        congrArg (fun z : ({a : Fin 2 × Fin 2 // SupIrred a})ᵒᵈ ↦ (OrderDual.ofDual z).1) hinj
      exact absurd heq (by decide)
    · have hle' : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 0) := OrderDual.toDual_le_toDual.mp
        ((finitePrimeIdealOrderIsoDualSupIrred (Fin 2 × Fin 2)).symm.le_iff_le.mp hle)
      exact absurd hle' (by decide)
    · have hle' : ((1, 0) : Fin 2 × Fin 2) ≤ (0, 1) := OrderDual.toDual_le_toDual.mp
        ((finitePrimeIdealOrderIsoDualSupIrred (Fin 2 × Fin 2)).symm.le_iff_le.mp hle)
      exact absurd hle' (by decide)

/-- Strict Priestley embedding witness via first projection `Fin 2 × Fin 2 → Fin 2`. -/
private theorem witness_strict_embedding_fin2_prod :
    ∃ h : BoundedLatticeHom (Fin 2 × Fin 2) (Fin 2),
      Function.Surjective h ∧ ¬ Function.Injective h ∧
        Topology.IsEmbedding (primeIdealComap h) ∧
        (∀ P Q : PrimeIdealSpectrum (Fin 2),
          primeIdealComap h P ≤ primeIdealComap h Q ↔ P ≤ Q) ∧
        ¬ Function.Surjective (primeIdealComap h) := by
  let h : BoundedLatticeHom (Fin 2 × Fin 2) (Fin 2) :=
    { toFun := Prod.fst, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl,
      map_top' := rfl, map_bot' := rfl }
  have hsurj : Function.Surjective h := fun b ↦ ⟨(b, 0), rfl⟩
  have hnotinj : ¬ Function.Injective h := fun hinj ↦
    absurd (hinj rfl : ((0, 0) : Fin 2 × Fin 2) = (0, 1)) (by decide)
  obtain ⟨hemb, hrefl⟩ := (isEmbedding_primeIdealComap_iff_surjective h).mpr hsurj
  exact ⟨h, hsurj, hnotinj, hemb, hrefl,
    fun hcs ↦ hnotinj ((surjective_primeIdealComap_iff_injective h).mp hcs)⟩

end Witnesses

end PaperLib.Order.DistributiveLattice
