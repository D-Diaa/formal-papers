module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Hom
public import PaperLib.Combinatorics.SimpleGraph.CliqueBlowUp
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Unital Compressed Commuting Graphs and Graph Blow-Ups for Rings

This module develops the reusable theory of unital compressed commuting graphs $\Lambda^1(R)$, ring
commuting graphs $\Gamma(R)$, functoriality under unital ring homomorphisms, and the fiberwise
clique blow-up decomposition connecting $\Lambda^1(R)$ to $\Gamma(R)$ (built on
`PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Hom` and
`PaperLib.Combinatorics.SimpleGraph.CliqueBlowUp`):

1. **Unital 1-generated subrings and generator equivalence classes** (`PaperLib.Ring.OneGenSubring`,
   `PaperLib.Ring.unitalGenSetoid`, `PaperLib.Ring.oneGenSubringEquivQuotient`): every unital
   1-generated subring `Subring.closure {a}` is commutative
   (`PaperLib.Ring.OneGenSubring.isMulCommutative`), and commutativity between elements of a unital
   ring depends only on the unital subrings they generate
   (`PaperLib.Ring.commute_iff_of_closure_eq`).
2. **Unital compressed commuting graph $\Lambda^1(R)$ and functoriality**
   (`PaperLib.Ring.unitalCompressedCommutingGraph`, `PaperLib.RingHom.mapOneGenSubring`,
   `PaperLib.RingHom.mapUnitalCompressedCommutingGraph`,
   `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso`): the looped graph on
   `PaperLib.Ring.OneGenSubring R` where two 1-generated subrings are adjacent if and only if their
   generators commute (equivalently all pairs of generators commute), carrying self-loops at every
   vertex, characterizing centrality via universal adjacency, and acting functorially under unital
   ring homomorphisms.
3. **Ring commuting graph $\Gamma(R)$ and fiberwise clique blow-up decomposition**
   (`PaperLib.Ring.commutingGraph`, `PaperLib.Ring.NonCentralOneGenSubring`,
   `PaperLib.Ring.nonCentralCompressedGraph`, `PaperLib.Ring.commutingGraphIsoCliqueBlowUp`,
   `PaperLib.Ring.commutingGraph_connected_iff_nonCentralCompressedGraph_connected`): the canonical
   graph isomorphism between `PaperLib.Ring.commutingGraph R` and the fiberwise clique blow-up
   `(PaperLib.Ring.nonCentralCompressedGraph R).cliqueBlowUp` along generator fibers
   `{a : R // Subring.closure {a} = u.1.1}`.
4. **Concrete witnesses**: commutative witness `ZMod 6` (empty commuting graph and 1-vertex unital
   compressed commuting graph) and non-commutative witness `Matrix (Fin 2) (Fin 2) (ZMod 2)`
   (nonempty commuting graph with edges and non-adjacent vertices in $\Lambda^1(R)$).

## Main declarations

- **1-generated subrings & commutation invariance**: `PaperLib.Ring.OneGenSubring`,
  `PaperLib.Ring.OneGenSubring.ext`, `PaperLib.Ring.OneGenSubring.of`,
  `PaperLib.Ring.OneGenSubring.of_def`, `PaperLib.Ring.OneGenSubring.coe_of`,
  `PaperLib.Ring.OneGenSubring.exists_gen`, `PaperLib.Ring.OneGenSubring.mem_self_of`,
  `PaperLib.Ring.OneGenSubring.of_eq_of_iff`, `PaperLib.Ring.OneGenSubring.genSet`,
  `PaperLib.Ring.OneGenSubring.genSet_def`, `PaperLib.Ring.OneGenSubring.mem_genSet_iff`,
  `PaperLib.Ring.OneGenSubring.nonempty_genSet`, `PaperLib.Ring.OneGenSubring.of_eq_of_mem_genSet`,
  `PaperLib.Ring.OneGenSubring.isMulCommutative`, `PaperLib.Ring.unitalGenSetoid`,
  `PaperLib.Ring.unitalGenSetoid_equiv_iff`, `PaperLib.Ring.oneGenSubringEquivQuotient`,
  `PaperLib.Ring.oneGenSubringEquivQuotient_apply`,
  `PaperLib.Ring.oneGenSubringEquivQuotient_symm_apply`,
  `PaperLib.Ring.commute_of_commute_of_mem_closure`, `PaperLib.Ring.commute_iff_of_closure_eq`,
  `PaperLib.Ring.commute_iff_of_mem_genSet`.
- **Unital compressed commuting graph & functoriality**:
  `PaperLib.Ring.unitalCompressedCommutingGraph`,
  `PaperLib.Ring.unitalCompressedCommutingGraph_def`,
  `PaperLib.Ring.unitalCompressedCommutingGraph_adj_of`,
  `PaperLib.Ring.unitalCompressedCommutingGraph_adj_iff_forall`,
  `PaperLib.Ring.unitalCompressedCommutingGraph_adj_self`,
  `PaperLib.Ring.loopSet_unitalCompressedCommutingGraph`,
  `PaperLib.Ring.mem_center_iff_subring_closure_le_center`,
  `PaperLib.Ring.unitalCompressedCommutingGraph_adj_of_mem_center`,
  `PaperLib.Ring.subring_le_center_iff_forall_adj`, `PaperLib.Ring.mem_center_iff_forall_adj`,
  `PaperLib.RingHom.mapOneGenSubring`, `PaperLib.RingHom.mapOneGenSubring_def`,
  `PaperLib.RingHom.coe_mapOneGenSubring`, `PaperLib.RingHom.mapOneGenSubring_of`,
  `PaperLib.RingHom.mapOneGenSubring_id`, `PaperLib.RingHom.mapOneGenSubring_comp`,
  `PaperLib.RingHom.mapUnitalCompressedCommutingGraph`,
  `PaperLib.RingHom.mapUnitalCompressedCommutingGraph_def`,
  `PaperLib.RingHom.coe_mapUnitalCompressedCommutingGraph`,
  `PaperLib.RingHom.mapUnitalCompressedCommutingGraph_of`,
  `PaperLib.RingHom.mapUnitalCompressedCommutingGraph_id`,
  `PaperLib.RingHom.mapUnitalCompressedCommutingGraph_comp`,
  `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso`,
  `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso_def`,
  `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso_apply`,
  `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso_symm_apply`.
- **Ring commuting graph & blow-up decomposition**: `PaperLib.Ring.commutingGraph`,
  `PaperLib.Ring.commutingGraph_def`, `PaperLib.Ring.commutingGraph_adj`,
  `PaperLib.Ring.commutingGraph_adj_iff_val_ne`,
  `PaperLib.Ring.nonempty_nonCentral_iff_not_commutative`,
  `PaperLib.Ring.isEmpty_nonCentral_iff_commutative`, `PaperLib.Ring.NonCentralOneGenSubring`,
  `PaperLib.Ring.nonCentralCompressedGraph`, `PaperLib.Ring.nonCentralCompressedGraph_def`,
  `PaperLib.Ring.nonCentralCompressedGraph_adj`, `PaperLib.Ring.commutingGraphIsoCliqueBlowUp`,
  `PaperLib.Ring.commutingGraphIsoCliqueBlowUp_apply`,
  `PaperLib.Ring.commutingGraphIsoCliqueBlowUp_symm_apply_coe`, `PaperLib.Ring.nonempty_genFiber`,
  `PaperLib.Ring.commutingGraph_connected_iff_nonCentralCompressedGraph_connected`.
- **Concrete witnesses**: `PaperLib.Ring.subring_eq_top_zmod_six`, `PaperLib.Ring.eq_of_zmod_six`,
  `PaperLib.Ring.subsingleton_oneGenSubring_zmod_six`,
  `PaperLib.Ring.card_oneGenSubring_zmod_six`, `PaperLib.Ring.isEmpty_nonCentral_zmod_six`,
  `PaperLib.Ring.unitalCompressedCommutingGraph_zmod_six_adj`,
  `PaperLib.Ring.nonempty_nonCentral_matrix_fin_two_zmod_two`,
  `PaperLib.Ring.exists_adj_commutingGraph_matrix_fin_two_zmod_two`,
  `PaperLib.Ring.exists_not_adj_unitalCompressedCommutingGraph_matrix_fin_two_zmod_two`.
-/

public section

namespace PaperLib

/-! ### 1. Unital 1-Generated Subrings and Commutation Invariance -/

namespace Ring

/-- The subtype of unital 1-generated subrings `{S : Subring R // ∃ a : R, Subring.closure {a} = S}`
of a unital ring `R`. -/
abbrev OneGenSubring (R : Type*) [Ring R] : Type _ :=
  {S : Subring R // ∃ a : R, Subring.closure {a} = S}

section OneGenSubring

variable {R : Type*} [Ring R]

namespace OneGenSubring

/-- Extensionality for `PaperLib.Ring.OneGenSubring R` via equality of underlying subrings. -/
theorem ext {u v : OneGenSubring R} (h : u.1 = v.1) : u = v := Subtype.ext h

/-- The unital 1-generated subring `Subring.closure {a}` generated by `a : R`. -/
def of (a : R) : OneGenSubring R := ⟨Subring.closure {a}, a, rfl⟩

/-- Definitional expansion of `PaperLib.Ring.OneGenSubring.of`. -/
theorem of_def (a : R) : of a = ⟨Subring.closure {a}, a, rfl⟩ := by rfl

/-- The underlying `Subring R` of `PaperLib.Ring.OneGenSubring.of a` is `Subring.closure {a}`.
-/
@[simp, grind =]
theorem coe_of (a : R) : (of a).1 = Subring.closure {a} := by rfl

/-- Every `u : PaperLib.Ring.OneGenSubring R` admits at least one generator `a : R`. -/
theorem exists_gen (u : OneGenSubring R) : ∃ a : R, Subring.closure {a} = u.1 := u.2

/-- A generator `a` belongs to `PaperLib.Ring.OneGenSubring.of a`. -/
theorem mem_self_of (a : R) : a ∈ (of a).1 := by
  rw [coe_of]
  exact Subring.subset_closure rfl

/-- Two elements generate equal `PaperLib.Ring.OneGenSubring` objects if and only if their unital
subring closures coincide. -/
theorem of_eq_of_iff (a b : R) :
    of a = of b ↔ Subring.closure ({a} : Set R) = Subring.closure {b} := by
  rw [Subtype.ext_iff, coe_of, coe_of]

/-- The set `{a : R | Subring.closure {a} = u.1}` of all unital ring generators of `u`. -/
def genSet (u : OneGenSubring R) : Set R := {a : R | Subring.closure {a} = u.1}

/-- Definitional expansion of `PaperLib.Ring.OneGenSubring.genSet`. -/
theorem genSet_def (u : OneGenSubring R) :
    u.genSet = {a : R | Subring.closure {a} = u.1} := by rfl

/-- Membership characterization for `PaperLib.Ring.OneGenSubring.genSet`. -/
@[simp, grind =]
theorem mem_genSet_iff (u : OneGenSubring R) (a : R) :
    a ∈ u.genSet ↔ Subring.closure {a} = u.1 := by rfl

/-- Every `u : PaperLib.Ring.OneGenSubring R` has a nonempty generator set. -/
theorem nonempty_genSet (u : OneGenSubring R) : u.genSet.Nonempty := u.exists_gen

/-- Every element `a ∈ u.genSet` satisfies `OneGenSubring.of a = u`. -/
theorem of_eq_of_mem_genSet {u : OneGenSubring R} {a : R} (ha : a ∈ u.genSet) : of a = u := by
  exact Subtype.ext ((coe_of a).trans ha)

/-- Every unital 1-generated subring of a unital ring `R` is multiplicatively commutative. -/
theorem isMulCommutative (u : OneGenSubring R) : IsMulCommutative u.1 := by
  obtain ⟨a, ha⟩ := u.exists_gen
  rw [← ha]
  exact Subring.isMulCommutative_closure (Set.pairwise_singleton a Commute)

end OneGenSubring

variable (R) in
/-- The equivalence relation on a unital ring `R` identifying two elements whenever they generate
the same unital subring `Subring.closure {a} = Subring.closure {b}`. -/
@[expose, instance_reducible]
def unitalGenSetoid : Setoid R where
  r a b := Subring.closure ({a} : Set R) = Subring.closure {b}
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence characterization in `PaperLib.Ring.unitalGenSetoid R`. -/
theorem unitalGenSetoid_equiv_iff (a b : R) :
    (unitalGenSetoid R).r a b ↔ Subring.closure ({a} : Set R) = Subring.closure {b} := by rfl

variable (R) in
/-- Canonical equivalence between `PaperLib.Ring.OneGenSubring R` and
`Quotient (PaperLib.Ring.unitalGenSetoid R)`. -/
noncomputable def oneGenSubringEquivQuotient :
    OneGenSubring R ≃ Quotient (unitalGenSetoid R) where
  toFun u := Quotient.mk (unitalGenSetoid R) u.exists_gen.choose
  invFun := Quotient.lift OneGenSubring.of fun _ _ h ↦ Subtype.ext h
  left_inv u := Subtype.ext u.exists_gen.choose_spec
  right_inv q := Quotient.inductionOn q fun a ↦
    Quotient.sound (OneGenSubring.of a).exists_gen.choose_spec

/-- Forward evaluation of `PaperLib.Ring.oneGenSubringEquivQuotient` on `OneGenSubring.of a`. -/
@[simp, grind =]
theorem oneGenSubringEquivQuotient_apply (a : R) :
    oneGenSubringEquivQuotient R (OneGenSubring.of a) = Quotient.mk (unitalGenSetoid R) a := by
  exact Quotient.sound (OneGenSubring.of a).exists_gen.choose_spec

/-- Inverse evaluation of `PaperLib.Ring.oneGenSubringEquivQuotient` on `Quotient.mk`. -/
@[simp, grind =]
theorem oneGenSubringEquivQuotient_symm_apply (a : R) :
    (oneGenSubringEquivQuotient R).symm (Quotient.mk (unitalGenSetoid R) a) =
      OneGenSubring.of a := by rfl

/-- If `a` commutes with `b`, then `a` commutes with every element of `Subring.closure {b}`. -/
theorem commute_of_commute_of_mem_closure {a b x : R} (hab : Commute a b)
    (hx : x ∈ Subring.closure ({b} : Set R)) : Commute a x := by
  have hle : Subring.closure ({b} : Set R) ≤ Subring.centralizer {a} :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
      (Subring.mem_centralizer_iff.mpr fun _ hg ↦ hg ▸ hab))
  exact Subring.mem_centralizer_iff.mp (hle hx) a rfl

/-- Commutation invariance: if `Subring.closure {a₁} = Subring.closure {a₂}` and
`Subring.closure {b₁} = Subring.closure {b₂}`, then `Commute a₁ b₁ ↔ Commute a₂ b₂`. -/
theorem commute_iff_of_closure_eq {a₁ a₂ b₁ b₂ : R}
    (ha : Subring.closure ({a₁} : Set R) = Subring.closure {a₂})
    (hb : Subring.closure ({b₁} : Set R) = Subring.closure {b₂}) :
    Commute a₁ b₁ ↔ Commute a₂ b₂ := by
  have hfwd : ∀ {x₁ x₂ y₁ y₂ : R},
      Subring.closure ({x₁} : Set R) = Subring.closure {x₂} →
      Subring.closure ({y₁} : Set R) = Subring.closure {y₂} →
      Commute x₁ y₁ → Commute x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy hxy
    have hy₂ : y₂ ∈ Subring.closure ({y₁} : Set R) := hy ▸ Subring.subset_closure rfl
    have hxy₂ : Commute y₂ x₁ := (commute_of_commute_of_mem_closure hxy hy₂).symm
    have hx₂ : x₂ ∈ Subring.closure ({x₁} : Set R) := hx ▸ Subring.subset_closure rfl
    exact (commute_of_commute_of_mem_closure hxy₂ hx₂).symm
  exact ⟨hfwd ha hb, hfwd ha.symm hb.symm⟩

/-- Commutation invariance expressed in terms of `OneGenSubring.genSet` membership. -/
theorem commute_iff_of_mem_genSet {u v : OneGenSubring R} {a₁ a₂ b₁ b₂ : R}
    (ha₁ : a₁ ∈ u.genSet) (ha₂ : a₂ ∈ u.genSet)
    (hb₁ : b₁ ∈ v.genSet) (hb₂ : b₂ ∈ v.genSet) :
    Commute a₁ b₁ ↔ Commute a₂ b₂ :=
  commute_iff_of_closure_eq (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)

end OneGenSubring

/-! ### 2. Unital Compressed Commuting Graph $\Lambda^1(R)$ -/

section CompressedGraph

variable {R : Type*} [Ring R]

variable (R) in
/-- The unital compressed commuting graph $\Lambda^1(R)$ on `PaperLib.Ring.OneGenSubring R`,
where two 1-generated subrings `u` and `v` are adjacent if and only if they admit commuting
generators. -/
def unitalCompressedCommutingGraph : SimpleGraph.LoopedGraph (OneGenSubring R) where
  edgePairs := {p | ∃ a b : R, p.1 = OneGenSubring.of a ∧ p.2 = OneGenSubring.of b ∧ Commute a b}
  symm := ⟨by rintro _ _ ⟨a, b, rfl, rfl, hab⟩; exact ⟨b, a, rfl, rfl, hab.symm⟩⟩

variable (R) in
/-- Definitional expansion of adjacency in `PaperLib.Ring.unitalCompressedCommutingGraph R`. -/
theorem unitalCompressedCommutingGraph_def :
    (unitalCompressedCommutingGraph R).Adj =
      fun u v ↦ ∃ a b : R, u = OneGenSubring.of a ∧ v = OneGenSubring.of b ∧ Commute a b := by
  rfl

/-- Two generator-indexed vertices `OneGenSubring.of a` and `OneGenSubring.of b` are adjacent in
`PaperLib.Ring.unitalCompressedCommutingGraph R` if and only if `Commute a b`. -/
@[simp, grind =]
theorem unitalCompressedCommutingGraph_adj_of (a b : R) :
    (unitalCompressedCommutingGraph R).Adj (OneGenSubring.of a) (OneGenSubring.of b) ↔
      Commute a b := by
  refine ⟨?_, fun h ↦ ⟨a, b, rfl, rfl, h⟩⟩
  rintro ⟨a', b', ha', hb', hab'⟩
  have ha : Subring.closure ({a'} : Set R) = Subring.closure {a} := congrArg Subtype.val ha'.symm
  have hb : Subring.closure ({b'} : Set R) = Subring.closure {b} := congrArg Subtype.val hb'.symm
  exact (commute_iff_of_closure_eq ha hb).mp hab'

/-- Universal-quantifier characterization of adjacency in
`PaperLib.Ring.unitalCompressedCommutingGraph R`: `u` and `v` are adjacent if and only if every
pair of generators `(a, b)` of `(u, v)` commutes. -/
theorem unitalCompressedCommutingGraph_adj_iff_forall (u v : OneGenSubring R) :
    (unitalCompressedCommutingGraph R).Adj u v ↔
      ∀ a b : R, Subring.closure {a} = u.1 → Subring.closure {b} = v.1 → Commute a b := by
  constructor
  · rintro ⟨a', b', rfl, rfl, hab'⟩ a b ha hb
    exact (commute_iff_of_closure_eq ha.symm hb.symm).mp hab'
  · intro h
    obtain ⟨a, ha⟩ := u.exists_gen
    obtain ⟨b, hb⟩ := v.exists_gen
    exact ⟨a, b, Subtype.ext ha.symm, Subtype.ext hb.symm, h a b ha hb⟩

/-- Every vertex of `PaperLib.Ring.unitalCompressedCommutingGraph R` carries a self-loop. -/
@[simp, grind .]
theorem unitalCompressedCommutingGraph_adj_self (u : OneGenSubring R) :
    (unitalCompressedCommutingGraph R).Adj u u := by
  obtain ⟨a, ha⟩ := u.exists_gen
  have hu : u = OneGenSubring.of a := Subtype.ext ha.symm
  rw [hu, unitalCompressedCommutingGraph_adj_of]

/-- The loop set of `PaperLib.Ring.unitalCompressedCommutingGraph R` is `Set.univ`. -/
@[simp]
theorem loopSet_unitalCompressedCommutingGraph :
    (unitalCompressedCommutingGraph R).loopSet = Set.univ := by
  ext u
  simp [SimpleGraph.LoopedGraph.mem_loopSet]

/-- An element `a : R` lies in `Subring.center R` if and only if `Subring.closure {a} ≤
Subring.center R`. -/
theorem mem_center_iff_subring_closure_le_center (a : R) :
    a ∈ Subring.center R ↔ Subring.closure ({a} : Set R) ≤ Subring.center R :=
  ⟨fun ha ↦ Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ha),
    fun hle ↦ hle (Subring.subset_closure rfl)⟩

/-- Any central 1-generated subring `u.1 ≤ Subring.center R` is adjacent to every vertex of
`PaperLib.Ring.unitalCompressedCommutingGraph R`. -/
theorem unitalCompressedCommutingGraph_adj_of_mem_center {u : OneGenSubring R}
    (hu : u.1 ≤ Subring.center R) (v : OneGenSubring R) :
    (unitalCompressedCommutingGraph R).Adj u v := by
  obtain ⟨a, ha⟩ := u.exists_gen
  obtain ⟨b, hb⟩ := v.exists_gen
  have hu' : u = OneGenSubring.of a := Subtype.ext ha.symm
  have hv' : v = OneGenSubring.of b := Subtype.ext hb.symm
  rw [hu', hv', unitalCompressedCommutingGraph_adj_of]
  have haZ : a ∈ Subring.center R := hu (ha ▸ Subring.subset_closure rfl)
  exact (Subring.mem_center_iff.mp haZ b).symm

/-- A 1-generated subring `u` satisfies `u.1 ≤ Subring.center R` if and only if it is adjacent to
all vertices in `PaperLib.Ring.unitalCompressedCommutingGraph R`. -/
theorem subring_le_center_iff_forall_adj (u : OneGenSubring R) :
    u.1 ≤ Subring.center R ↔ ∀ v : OneGenSubring R, (unitalCompressedCommutingGraph R).Adj u v := by
  refine ⟨unitalCompressedCommutingGraph_adj_of_mem_center, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := u.exists_gen
  have hu' : u = OneGenSubring.of a := Subtype.ext ha.symm
  rw [← ha, ← mem_center_iff_subring_closure_le_center, Subring.mem_center_iff]
  intro b
  have hadj := h (OneGenSubring.of b)
  rw [hu', unitalCompressedCommutingGraph_adj_of] at hadj
  exact hadj.symm

/-- An element `a : R` belongs to `Subring.center R` if and only if `OneGenSubring.of a` is
adjacent to every vertex of `PaperLib.Ring.unitalCompressedCommutingGraph R`. -/
theorem mem_center_iff_forall_adj (a : R) :
    a ∈ Subring.center R ↔
      ∀ v : OneGenSubring R, (unitalCompressedCommutingGraph R).Adj (OneGenSubring.of a) v := by
  rw [mem_center_iff_subring_closure_le_center, ← OneGenSubring.coe_of a,
    subring_le_center_iff_forall_adj]

end CompressedGraph

end Ring

namespace RingHom

section Functoriality

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- Push forward a unital 1-generated subring `u : PaperLib.Ring.OneGenSubring R` along a unital
ring homomorphism `f : R →+* S`. -/
def mapOneGenSubring (f : R →+* S) (u : Ring.OneGenSubring R) : Ring.OneGenSubring S :=
  ⟨u.1.map f,
    let ⟨a, ha⟩ := u.exists_gen
    ⟨f a, by rw [← ha, f.map_closure, Set.image_singleton]⟩⟩

/-- Definitional expansion of `PaperLib.RingHom.mapOneGenSubring`. -/
theorem mapOneGenSubring_def (f : R →+* S) (u : Ring.OneGenSubring R) :
    (mapOneGenSubring f u).1 = u.1.map f := by rfl

/-- The underlying subring of `PaperLib.RingHom.mapOneGenSubring f u` is `u.1.map f`. -/
@[simp, grind =]
theorem coe_mapOneGenSubring (f : R →+* S) (u : Ring.OneGenSubring R) :
    (mapOneGenSubring f u).1 = u.1.map f := by rfl

/-- `PaperLib.RingHom.mapOneGenSubring` sends `OneGenSubring.of a` to
`OneGenSubring.of (f a)`. -/
@[simp, grind =]
theorem mapOneGenSubring_of (f : R →+* S) (a : R) :
    mapOneGenSubring f (Ring.OneGenSubring.of a) = Ring.OneGenSubring.of (f a) :=
  Subtype.ext (by simp [f.map_closure])

variable (R) in
/-- Mapping 1-generated subrings along `_root_.RingHom.id R` is the identity. -/
@[simp]
theorem mapOneGenSubring_id :
    mapOneGenSubring (_root_.RingHom.id R) = _root_.id := by
  ext u : 2
  simp

/-- Mapping 1-generated subrings respects composition of unital ring homomorphisms. -/
theorem mapOneGenSubring_comp (g : S →+* T) (f : R →+* S) :
    mapOneGenSubring (g.comp f) = mapOneGenSubring g ∘ mapOneGenSubring f := by
  ext u : 2
  simp [Subring.map_map]

/-- Functorial action of a unital ring homomorphism `f : R →+* S` on unital compressed commuting
graphs $\Lambda^1(R) \to \Lambda^1(S)$. -/
def mapUnitalCompressedCommutingGraph (f : R →+* S) :
    (Ring.unitalCompressedCommutingGraph R).Hom (Ring.unitalCompressedCommutingGraph S) where
  toFun := mapOneGenSubring f
  map_rel' {u v} hadj := by
    obtain ⟨a, b, rfl, rfl, hab⟩ := hadj
    rw [mapOneGenSubring_of, mapOneGenSubring_of, Ring.unitalCompressedCommutingGraph_adj_of]
    exact hab.map f

/-- Definitional expansion of `PaperLib.RingHom.mapUnitalCompressedCommutingGraph`. -/
theorem mapUnitalCompressedCommutingGraph_def (f : R →+* S) :
    ⇑(mapUnitalCompressedCommutingGraph f) = mapOneGenSubring f := by rfl

/-- Coercion of `PaperLib.RingHom.mapUnitalCompressedCommutingGraph f` to a function coincides
with `PaperLib.RingHom.mapOneGenSubring f`. -/
@[simp, grind =]
theorem coe_mapUnitalCompressedCommutingGraph (f : R →+* S) :
    ⇑(mapUnitalCompressedCommutingGraph f) = mapOneGenSubring f := by rfl

/-- Evaluation of `PaperLib.RingHom.mapUnitalCompressedCommutingGraph f` on
`OneGenSubring.of a`. -/
@[simp]
theorem mapUnitalCompressedCommutingGraph_of (f : R →+* S) (a : R) :
    mapUnitalCompressedCommutingGraph f (Ring.OneGenSubring.of a) =
      Ring.OneGenSubring.of (f a) := by
  exact mapOneGenSubring_of f a

variable (R) in
/-- Functoriality on identity: `PaperLib.RingHom.mapUnitalCompressedCommutingGraph` of
`_root_.RingHom.id R` is the identity looped-graph homomorphism. -/
@[simp]
theorem mapUnitalCompressedCommutingGraph_id :
    mapUnitalCompressedCommutingGraph (_root_.RingHom.id R) =
      SimpleGraph.LoopedGraph.Hom.id (Ring.unitalCompressedCommutingGraph R) := by
  ext u
  simp

/-- Functoriality on composition: `PaperLib.RingHom.mapUnitalCompressedCommutingGraph` on
`g.comp f` equals the composition of the induced looped-graph homomorphisms. -/
theorem mapUnitalCompressedCommutingGraph_comp (g : S →+* T) (f : R →+* S) :
    mapUnitalCompressedCommutingGraph (g.comp f) =
      (mapUnitalCompressedCommutingGraph g).comp (mapUnitalCompressedCommutingGraph f) := by
  ext u
  simp [mapOneGenSubring_comp]

end Functoriality

end RingHom

namespace RingEquiv

/-- A ring isomorphism `e : R ≃+* S` induces a looped-graph isomorphism
`(PaperLib.Ring.unitalCompressedCommutingGraph R).Iso
(PaperLib.Ring.unitalCompressedCommutingGraph S)`. -/
def unitalCompressedCommutingGraphIso {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    (Ring.unitalCompressedCommutingGraph R).Iso (Ring.unitalCompressedCommutingGraph S) where
  toFun := RingHom.mapOneGenSubring (e : R →+* S)
  invFun := RingHom.mapOneGenSubring (e.symm : S →+* R)
  left_inv u := Subtype.ext <| by
    change (u.1.map (e : R →+* S)).map (e.symm : S →+* R) = u.1
    rw [Subring.map_map, e.symm_comp, Subring.map_id]
  right_inv v := Subtype.ext <| by
    change (v.1.map (e.symm : S →+* R)).map (e : R →+* S) = v.1
    rw [Subring.map_map, e.comp_symm, Subring.map_id]
  map_rel_iff' {u v} := by
    refine ⟨fun hadj ↦ ?_,
      fun hadj ↦ (RingHom.mapUnitalCompressedCommutingGraph (e : R →+* S)).map_adj hadj⟩
    have hadj' := (RingHom.mapUnitalCompressedCommutingGraph (e.symm : S →+* R)).map_adj hadj
    have hu :
        RingHom.mapOneGenSubring (e.symm : S →+* R)
          (RingHom.mapOneGenSubring (e : R →+* S) u) = u :=
      Subtype.ext <| by
        change (u.1.map (e : R →+* S)).map (e.symm : S →+* R) = u.1
        rw [Subring.map_map, e.symm_comp, Subring.map_id]
    have hv :
        RingHom.mapOneGenSubring (e.symm : S →+* R)
          (RingHom.mapOneGenSubring (e : R →+* S) v) = v :=
      Subtype.ext <| by
        change (v.1.map (e : R →+* S)).map (e.symm : S →+* R) = v.1
        rw [Subring.map_map, e.symm_comp, Subring.map_id]
    simpa [hu, hv] using hadj'

/-- Definitional expansion of `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso`. -/
theorem unitalCompressedCommutingGraphIso_def {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    ⇑(unitalCompressedCommutingGraphIso e) = RingHom.mapOneGenSubring (e : R →+* S) := by rfl

/-- Forward evaluation of `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso`. -/
@[simp]
theorem unitalCompressedCommutingGraphIso_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (u : Ring.OneGenSubring R) :
    unitalCompressedCommutingGraphIso e u = RingHom.mapOneGenSubring (e : R →+* S) u := by rfl

/-- Inverse evaluation of `PaperLib.RingEquiv.unitalCompressedCommutingGraphIso`. -/
@[simp]
theorem unitalCompressedCommutingGraphIso_symm_apply {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (v : Ring.OneGenSubring S) :
    (unitalCompressedCommutingGraphIso e).symm v =
      RingHom.mapOneGenSubring (e.symm : S →+* R) v := by rfl

end RingEquiv

/-! ### 3. Ring Commuting Graph $\Gamma(R)$ and Blow-Up Decomposition -/

namespace Ring

section CommutingGraph

variable {R : Type*} [Ring R]

variable (R) in
/-- The commuting graph $\Gamma(R)$ of a unital ring `R` on its non-central elements
`{r : R // r ∉ Subring.center R}`: two distinct non-central elements are adjacent if and only if
they commute in `R`. -/
def commutingGraph : SimpleGraph {r : R // r ∉ Subring.center R} where
  Adj u v := Commute u.1 v.1 ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

variable (R) in
/-- Definitional expansion of `PaperLib.Ring.commutingGraph`. -/
theorem commutingGraph_def :
    commutingGraph R =
      { Adj := fun u v ↦ Commute u.1 v.1 ∧ u ≠ v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ } := by rfl

/-- Adjacency characterization for `PaperLib.Ring.commutingGraph R`. -/
@[simp, grind =]
theorem commutingGraph_adj {u v : {r : R // r ∉ Subring.center R}} :
    (commutingGraph R).Adj u v ↔ Commute u.1 v.1 ∧ u ≠ v := by rfl

/-- Adjacency in `PaperLib.Ring.commutingGraph R` expressed via inequality of underlying ring
elements. -/
theorem commutingGraph_adj_iff_val_ne {u v : {r : R // r ∉ Subring.center R}} :
    (commutingGraph R).Adj u v ↔ Commute u.1 v.1 ∧ u.1 ≠ v.1 := by
  simp [commutingGraph_adj, Subtype.ext_iff]

variable (R) in
/-- A unital ring `R` has a non-central element if and only if `R` is not commutative
(`¬ ∀ a b : R, Commute a b`). -/
theorem nonempty_nonCentral_iff_not_commutative :
    Nonempty {r : R // r ∉ Subring.center R} ↔ ¬ ∀ a b : R, Commute a b := by
  refine ⟨fun ⟨⟨r, hr⟩⟩ hcomm ↦ hr (Subring.mem_center_iff.mpr fun g ↦ (hcomm r g).symm),
    fun hnc ↦ ?_⟩
  by_contra h
  rw [not_nonempty_iff] at h
  refine hnc fun a b ↦ (Subring.mem_center_iff.mp ?_ b).symm
  by_contra hna
  exact h.false ⟨a, hna⟩

variable (R) in
/-- A unital ring `R` has no non-central elements if and only if `R` is commutative. -/
theorem isEmpty_nonCentral_iff_commutative :
    IsEmpty {r : R // r ∉ Subring.center R} ↔ ∀ a b : R, Commute a b := by
  rw [← not_nonempty_iff, nonempty_nonCentral_iff_not_commutative, not_not]

end CommutingGraph

end Ring

/-! ### 3b. Blow-Up Decomposition of `PaperLib.Ring.commutingGraph R` -/

namespace Ring

/-- The subtype of non-central unital 1-generated subrings `{u : OneGenSubring R // ¬ (u.1 ≤
Subring.center R)}`. -/
abbrev NonCentralOneGenSubring (R : Type*) [Ring R] : Type _ :=
  {u : OneGenSubring R // ¬ (u.1 ≤ Subring.center R)}

section BlowUpDecomposition

variable {R : Type*} [Ring R]

variable (R) in
/-- The induced simple graph of `(PaperLib.Ring.unitalCompressedCommutingGraph R).toSimpleGraph` on
`PaperLib.Ring.NonCentralOneGenSubring R`. -/
def nonCentralCompressedGraph : SimpleGraph (NonCentralOneGenSubring R) :=
  (unitalCompressedCommutingGraph R).toSimpleGraph.induce
    {u : OneGenSubring R | ¬ (u.1 ≤ Subring.center R)}

variable (R) in
/-- Definitional expansion of `PaperLib.Ring.nonCentralCompressedGraph`. -/
theorem nonCentralCompressedGraph_def :
    nonCentralCompressedGraph R =
      (unitalCompressedCommutingGraph R).toSimpleGraph.induce
        {u : OneGenSubring R | ¬ (u.1 ≤ Subring.center R)} := by rfl

/-- Adjacency characterization for `PaperLib.Ring.nonCentralCompressedGraph R`. -/
@[simp, grind =]
theorem nonCentralCompressedGraph_adj (u v : NonCentralOneGenSubring R) :
    (nonCentralCompressedGraph R).Adj u v ↔
      (unitalCompressedCommutingGraph R).Adj u.1 v.1 ∧ u ≠ v := by
  rw [nonCentralCompressedGraph, SimpleGraph.induce_adj,
    SimpleGraph.LoopedGraph.toSimpleGraph_adj]
  simp [Subtype.ext_iff]

variable (R) in
/-- **Main Ring Blow-Up Theorem**: `PaperLib.Ring.commutingGraph R` is canonically isomorphic to
the fiberwise clique blow-up of `PaperLib.Ring.nonCentralCompressedGraph R` along the generator
fibers `fun u ↦ {a : R // Subring.closure {a} = u.1.1}`. -/
def commutingGraphIsoCliqueBlowUp :
    commutingGraph R ≃g
      (nonCentralCompressedGraph R).cliqueBlowUp
        (fun u ↦ {a : R // Subring.closure {a} = u.1.1}) where
  toFun x :=
    ⟨⟨OneGenSubring.of x.1, fun hle ↦ x.2 (hle (Subring.subset_closure rfl))⟩, ⟨x.1, rfl⟩⟩
  invFun y :=
    ⟨y.2.1, fun haZ ↦ y.1.2 (y.2.2 ▸ Subring.closure_le.mpr (Set.singleton_subset_iff.mpr haZ))⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨u, ⟨a, ha⟩⟩
    dsimp only
    exact Sigma.ext (Subtype.ext (Subtype.ext ha))
      ((Subtype.heq_iff_coe_eq (fun _ ↦ ⟨fun h ↦ h.trans ha, fun h ↦ h.trans ha.symm⟩)).mpr rfl)
  map_rel_iff' {x y} := by
    let f : {r : R // r ∉ Subring.center R} →
        Σ u : NonCentralOneGenSubring R, {a : R // Subring.closure {a} = u.1.1} :=
      fun z ↦ ⟨⟨OneGenSubring.of z.1, fun hle ↦ z.2 (hle (Subring.subset_closure rfl))⟩,
        ⟨z.1, rfl⟩⟩
    have hf_inj : Function.Injective f :=
      fun z₁ z₂ h ↦ Subtype.ext (congrArg (fun w ↦ w.2.1) h)
    change ((nonCentralCompressedGraph R).cliqueBlowUp
      (fun u ↦ {a : R // Subring.closure {a} = u.1.1})).Adj (f x) (f y) ↔
      (commutingGraph R).Adj x y
    rw [SimpleGraph.cliqueBlowUp_adj, commutingGraph_adj, hf_inj.ne_iff]
    let u : NonCentralOneGenSubring R := (f x).1
    let v : NonCentralOneGenSubring R := (f y).1
    change (x ≠ y ∧ (u = v ∨ (nonCentralCompressedGraph R).Adj u v)) ↔ Commute x.1 y.1 ∧ x ≠ y
    have huv : (u = v ∨ (nonCentralCompressedGraph R).Adj u v) ↔ Commute x.1 y.1 := by
      rw [nonCentralCompressedGraph_adj]
      have hadj : (unitalCompressedCommutingGraph R).Adj u.1 v.1 ↔ Commute x.1 y.1 :=
        unitalCompressedCommutingGraph_adj_of x.1 y.1
      rw [hadj]
      constructor
      · rintro (hEq | ⟨hcomm, _⟩)
        · have hcl : Subring.closure ({x.1} : Set R) = Subring.closure ({y.1} : Set R) :=
            congrArg (fun w : NonCentralOneGenSubring R ↦ w.1.1) hEq
          have hy_mem : y.1 ∈ Subring.closure ({x.1} : Set R) :=
            hcl ▸ Subring.subset_closure rfl
          exact commute_of_commute_of_mem_closure (Commute.refl x.1) hy_mem
        · exact hcomm
      · intro hcomm
        rcases eq_or_ne u v with hEq | hne
        · exact Or.inl hEq
        · exact Or.inr ⟨hcomm, hne⟩
    rw [huv, and_comm]

/-- Forward evaluation of `PaperLib.Ring.commutingGraphIsoCliqueBlowUp`. -/
@[simp]
theorem commutingGraphIsoCliqueBlowUp_apply (x : {r : R // r ∉ Subring.center R}) :
    commutingGraphIsoCliqueBlowUp R x =
      ⟨⟨OneGenSubring.of x.1, fun hle ↦ x.2 (hle (OneGenSubring.mem_self_of x.1))⟩,
        ⟨x.1, (OneGenSubring.coe_of x.1).symm⟩⟩ := by rfl

/-- Underlying ring element of the inverse of `PaperLib.Ring.commutingGraphIsoCliqueBlowUp`. -/
@[simp]
theorem commutingGraphIsoCliqueBlowUp_symm_apply_coe
    (y : Σ u : NonCentralOneGenSubring R, {a : R // Subring.closure {a} = u.1.1}) :
    ((commutingGraphIsoCliqueBlowUp R).symm y).1 = y.2.1 := by rfl

variable (R) in
/-- Every fiber `{a : R // Subring.closure {a} = u.1.1}` over `u : NonCentralOneGenSubring R` is
nonempty. -/
theorem nonempty_genFiber (u : NonCentralOneGenSubring R) :
    Nonempty {a : R // Subring.closure {a} = u.1.1} :=
  let ⟨a, ha⟩ := u.1.exists_gen
  ⟨⟨a, ha⟩⟩

variable (R) in
/-- `PaperLib.Ring.commutingGraph R` is connected if and only if
`PaperLib.Ring.nonCentralCompressedGraph R` is connected. -/
theorem commutingGraph_connected_iff_nonCentralCompressedGraph_connected :
    (commutingGraph R).Connected ↔ (nonCentralCompressedGraph R).Connected := by
  let _ := nonempty_genFiber R
  exact (commutingGraphIsoCliqueBlowUp R).connected_iff.trans
    ((nonCentralCompressedGraph R).cliqueBlowUp_connected_iff _)

end BlowUpDecomposition

end Ring

/-! ### 4. Concrete Commutative and Non-Commutative Witnesses -/

namespace Ring

section Witnesses

/-- Every unital subring of `ZMod 6` equals `⊤`. -/
theorem subring_eq_top_zmod_six (S : Subring (ZMod 6)) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← ZMod.natCast_zmod_val x]
  exact natCast_mem S x.val

/-- Every vertex of `PaperLib.Ring.OneGenSubring (ZMod 6)` equals
`PaperLib.Ring.OneGenSubring.of 0`. -/
theorem eq_of_zmod_six (u : OneGenSubring (ZMod 6)) : u = OneGenSubring.of 0 :=
  Subtype.ext ((subring_eq_top_zmod_six u.1).trans
    (subring_eq_top_zmod_six (OneGenSubring.of (0 : ZMod 6)).1).symm)

/-- `PaperLib.Ring.OneGenSubring (ZMod 6)` is a subsingleton. -/
theorem subsingleton_oneGenSubring_zmod_six : Subsingleton (OneGenSubring (ZMod 6)) :=
  ⟨fun u v ↦ (eq_of_zmod_six u).trans (eq_of_zmod_six v).symm⟩

/-- The unital compressed commuting graph $\Lambda^1(\mathbb{Z}/6\mathbb{Z})$ has cardinality `1`.
-/
theorem card_oneGenSubring_zmod_six : Nat.card (OneGenSubring (ZMod 6)) = 1 := by
  let _ : Unique (OneGenSubring (ZMod 6)) := ⟨⟨OneGenSubring.of 0⟩, eq_of_zmod_six⟩
  exact Nat.card_unique

/-- The commuting graph $\Gamma(\mathbb{Z}/6\mathbb{Z})$ has an empty vertex type. -/
theorem isEmpty_nonCentral_zmod_six :
    IsEmpty {r : ZMod 6 // r ∉ Subring.center (ZMod 6)} :=
  (isEmpty_nonCentral_iff_commutative (ZMod 6)).mpr mul_comm

/-- Every pair of vertices in $\Lambda^1(\mathbb{Z}/6\mathbb{Z})$ is adjacent. -/
theorem unitalCompressedCommutingGraph_zmod_six_adj (u v : OneGenSubring (ZMod 6)) :
    (unitalCompressedCommutingGraph (ZMod 6)).Adj u v := by
  rw [eq_of_zmod_six u, eq_of_zmod_six v, unitalCompressedCommutingGraph_adj_of]

private def matE12 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def matE21 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def matIPlusE12 : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1 + matE12

private lemma not_commute_matE12_matE21 : ¬ Commute matE12 matE21 := by
  intro hcomm
  have h00 : (matE12 * matE21) 0 0 = (matE21 * matE12) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) hcomm
  simp [matE12, matE21, Matrix.mul_apply] at h00

private lemma commute_matE12_matIPlusE12 : Commute matE12 matIPlusE12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matE12, matIPlusE12, Matrix.mul_apply]

private lemma not_commute_matIPlusE12_matE21 : ¬ Commute matIPlusE12 matE21 := by
  intro hcomm
  have h00 : (matIPlusE12 * matE21) 0 0 = (matE21 * matIPlusE12) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) hcomm
  simp [matE12, matE21, matIPlusE12, Matrix.mul_apply] at h00

/-- The commuting graph $\Gamma(M_2(\mathbb{F}_2))$ has a nonempty vertex set. -/
theorem nonempty_nonCentral_matrix_fin_two_zmod_two :
    Nonempty {r : Matrix (Fin 2) (Fin 2) (ZMod 2) //
      r ∉ Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))} := by
  refine ⟨⟨matE12, fun hZ ↦ not_commute_matE12_matE21 ?_⟩⟩
  exact (Subring.mem_center_iff.mp hZ matE21).symm

/-- The commuting graph $\Gamma(M_2(\mathbb{F}_2))$ contains at least one edge. -/
theorem exists_adj_commutingGraph_matrix_fin_two_zmod_two :
    ∃ u v : {r : Matrix (Fin 2) (Fin 2) (ZMod 2) //
        r ∉ Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))},
      (commutingGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u v := by
  have hu : matE12 ∉ Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    fun hZ ↦ not_commute_matE12_matE21 (Subring.mem_center_iff.mp hZ matE21).symm
  have hv : matIPlusE12 ∉ Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    fun hZ ↦ not_commute_matIPlusE12_matE21 (Subring.mem_center_iff.mp hZ matE21).symm
  have hne : (⟨matE12, hu⟩ : {r : Matrix (Fin 2) (Fin 2) (ZMod 2) //
      r ∉ Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))}) ≠ ⟨matIPlusE12, hv⟩ := by
    intro hEq
    have hval : matE12 0 0 = matIPlusE12 0 0 :=
      congrArg (fun x : {r : Matrix (Fin 2) (Fin 2) (ZMod 2) //
        r ∉ Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))} ↦ x.1 0 0) hEq
    simp [matE12, matIPlusE12] at hval
  exact ⟨⟨matE12, hu⟩, ⟨matIPlusE12, hv⟩, commute_matE12_matIPlusE12, hne⟩

/-- The unital compressed commuting graph $\Lambda^1(M_2(\mathbb{F}_2))$ (and its non-central
restriction) contains non-adjacent pairs of vertices. -/
theorem exists_not_adj_unitalCompressedCommutingGraph_matrix_fin_two_zmod_two :
    ∃ u v : NonCentralOneGenSubring (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      ¬ (unitalCompressedCommutingGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u.1 v.1 ∧
        ¬ (nonCentralCompressedGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u v := by
  have hu : ¬ ((OneGenSubring.of matE12).1 ≤
      Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
    fun hle ↦ not_commute_matE12_matE21
      (Subring.mem_center_iff.mp (hle (Subring.subset_closure rfl)) matE21).symm
  have hv : ¬ ((OneGenSubring.of matE21).1 ≤
      Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
    fun hle ↦ not_commute_matE12_matE21
      (Subring.mem_center_iff.mp (hle (Subring.subset_closure rfl)) matE12)
  refine ⟨⟨OneGenSubring.of matE12, hu⟩, ⟨OneGenSubring.of matE21, hv⟩, ?_, ?_⟩
  · rw [unitalCompressedCommutingGraph_adj_of]
    exact not_commute_matE12_matE21
  · rw [nonCentralCompressedGraph_adj, unitalCompressedCommutingGraph_adj_of]
    exact fun h ↦ not_commute_matE12_matE21 h.1

end Witnesses

end Ring

end PaperLib
