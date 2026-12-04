module

public import Mathlib.Data.Finmap

/-!
# Partial Commutative Monoids, Tombstone Heaps, and Separation Logic Connectives

This module develops separation algebras via total-operator partial commutative monoids
(`PaperLib.SeparationLogic.PartialCommMonoid`), cancellative partial commutative monoids
(`PaperLib.SeparationLogic.IsCancellativePCM`), the Klein–Kolanski–Boyton pairwise-disjointness
constructor (`PaperLib.SeparationLogic.PartialCommMonoid.mkOfPairwise`), and `Option`-valued
partial commutative monoids (`PaperLib.SeparationLogic.OptionPCM`) with bidirectional equivalences.

It also provides the canonical cancellative separation algebra instance on dependent finite maps
(`PaperLib.SeparationLogic.instPartialCommMonoidFinmap`,
`PaperLib.SeparationLogic.instIsCancellativePCMFinmap`), tombstone heap cells
(`PaperLib.SeparationLogic.TombstoneCell`) for explicit deallocation tracking, shallow-embedded
separation logic connectives (`sepEmp`, `sepPure`, `sepConj`, `sepWand`, `sepIterStar`) with
algebraic laws, compatibility and closure predicates (`IsSepCompatible`, `IsSepClosed`), and
concrete witness and sharpness models (`optionPCM`, `natAddPCM`, `boolOrPCM`).

## Main definitions

- `PaperLib.SeparationLogic.PartialCommMonoid`,
  `PaperLib.SeparationLogic.PartialCommMonoid.disjoint`,
  `PaperLib.SeparationLogic.IsCancellativePCM`,
  `PaperLib.SeparationLogic.PartialCommMonoid.mkOfPairwise`: total-operator partial commutative
  monoid interface, disjointness predicate, cancellative refinement, and pairwise-disjointness
  constructor.
- `PaperLib.SeparationLogic.OptionPCM`, `PaperLib.SeparationLogic.PartialCommMonoid.toOptionPCM`,
  `PaperLib.SeparationLogic.OptionPCM.toPartialCommMonoid`: `Option`-valued partial commutative
  monoids and bidirectional bridges with `PartialCommMonoid`.
- `PaperLib.SeparationLogic.instPartialCommMonoidFinmap`,
  `PaperLib.SeparationLogic.instIsCancellativePCMFinmap`,
  `PaperLib.SeparationLogic.TombstoneCell`: finite-map separation algebra and explicit deallocation
  markers.
- `PaperLib.SeparationLogic.sepEmp`, `PaperLib.SeparationLogic.sepPure`,
  `PaperLib.SeparationLogic.sepConj`, `PaperLib.SeparationLogic.sepWand`,
  `PaperLib.SeparationLogic.sepIterStar`, `PaperLib.SeparationLogic.IsSepCompatible`,
  `PaperLib.SeparationLogic.IsSepClosed`: separation-logic connectives and predicate compatibility
  and closure.
- `PaperLib.SeparationLogic.optionPCM`, `PaperLib.SeparationLogic.natAddPCM`,
  `PaperLib.SeparationLogic.boolOrPCM`: concrete separation algebra models on `Option α`, `ℕ`, and
  `Bool`.

## Main results

- `PaperLib.SeparationLogic.disjoint_symm_iff`, `PaperLib.SeparationLogic.disjoint_emp_right`,
  `PaperLib.SeparationLogic.union_emp`, `PaperLib.SeparationLogic.emp_union_simp`,
  `PaperLib.SeparationLogic.disjoint_union_right_iff`,
  `PaperLib.SeparationLogic.disjoint_union_assoc_left`,
  `PaperLib.SeparationLogic.disjoint_union_assoc_right`,
  `PaperLib.SeparationLogic.disjoint_left_of_disjoint_union`,
  `PaperLib.SeparationLogic.disjoint_right_of_disjoint_union`,
  `PaperLib.SeparationLogic.disjoint_union_left`,
  `PaperLib.SeparationLogic.disjoint_union_right`,
  `PaperLib.SeparationLogic.disjoint_of_union_disjoint`,
  `PaperLib.SeparationLogic.disjoint_union_assoc_right_all`,
  `PaperLib.SeparationLogic.union_assoc_of_pairwise_disjoint`: derived disjointness and
  associativity laws.
- `PaperLib.SeparationLogic.union_cancel_left`, `PaperLib.SeparationLogic.eq_emp_of_union_self`:
  cancellativity consequences.
- `PaperLib.SeparationLogic.toOptionPCM_pcmOp_of_disjoint`,
  `PaperLib.SeparationLogic.toOptionPCM_pcmOp_of_not_disjoint`,
  `PaperLib.SeparationLogic.toOptionPCM_isSome_iff`,
  `PaperLib.SeparationLogic.toPartialCommMonoid_emp`,
  `PaperLib.SeparationLogic.toPartialCommMonoid_disjoint_iff`,
  `PaperLib.SeparationLogic.toPartialCommMonoid_union`: `PartialCommMonoid` ↔ `OptionPCM`
  characterization lemmas.
- `PaperLib.SeparationLogic.tombstone_dealloc_frame`,
  `PaperLib.SeparationLogic.tombstone_alloc_frame`: frame-preserving finite-map and tombstone
  updates.
- `PaperLib.SeparationLogic.sepConj_comm`, `PaperLib.SeparationLogic.sepConj_assoc`,
  `PaperLib.SeparationLogic.sepEmp_sepConj`, `PaperLib.SeparationLogic.sepConj_sepEmp`,
  `PaperLib.SeparationLogic.sepConj_mono`, `PaperLib.SeparationLogic.sepConj_or_left`,
  `PaperLib.SeparationLogic.sepConj_exists_left`, `PaperLib.SeparationLogic.sepConj_wand_mp`,
  `PaperLib.SeparationLogic.sepWand_curry_iff`, `PaperLib.SeparationLogic.sepPure_and_sepConj`,
  `PaperLib.SeparationLogic.union_mem_iff_of_compatible`: separation-logic connective laws and
  predicate closure/compatibility equivalence.
- `PaperLib.SeparationLogic.finmap_sepConj_witness_and_anticontraction`,
  `PaperLib.SeparationLogic.isCancellativePCM_optionPCM`,
  `PaperLib.SeparationLogic.isCancellativePCM_natAddPCM`,
  `PaperLib.SeparationLogic.exists_nonCancellative_pcm`: finite-map separation/anti-contraction
  witness and cancellativity sharpness results.

## Implementation notes

Declarations live in the `PaperLib.SeparationLogic` namespace for concise downstream imports.
`PartialCommMonoid` stores disjointness as `disjointRel : Set (M × M)` and exposes the binary
predicate `PartialCommMonoid.disjoint`.

## References

- P. W. O'Hearn and D. J. Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. **5** (1999),
  no. 2, 215–244, doi:10.2307/421090.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Elsevier, 2007,
  ISBN `978-0-444-52141-5`.
- P. Jipsen and T. Litak, *An Algebraic Glimpse at Bunched Implications and Separation Logic*,
  in *Hiroakira Ono on Substructural Logics*, Springer, 2021, doi:10.1007/978-3-030-76920-8_5.
- N. Zilberstein, A. Saliling, and A. Silva, *Outcome Separation Logic: Local Reasoning for
  Correctness and Incorrectness with Computational Effects*, Proc. ACM Program. Lang. **8** (2024),
  doi:10.1145/3649821.

## Tags

separation algebra, partial commutative monoid, separation logic, magic wand, tombstone heap
-/

universe u v w

namespace PaperLib.SeparationLogic

public section

/-- A *partial commutative monoid* (separation algebra) carrier `M` equipped with an identity
`emp`, a symmetric disjointness relation `disjointRel : Set (M × M)` (exposed via
`PartialCommMonoid.disjoint`), and a partial combination `union` satisfying associativity,
commutativity on disjoint pairs, left unit, and distributive disjointness. -/
class PartialCommMonoid (M : Type u) where
  /-- Identity (empty resource) element. -/
  emp : M
  /-- Symmetric disjointness relation on resources, stored as a set of pairs in `M × M`. -/
  disjointRel : Set (M × M)
  /-- Partial combination of disjoint resources. -/
  union : M → M → M
  /-- Disjointness is symmetric. -/
  disjointRel_symm : ∀ {a b : M}, (a, b) ∈ disjointRel → (b, a) ∈ disjointRel
  /-- The empty resource is disjoint from every resource on the left. -/
  disjointRel_emp_left : ∀ a : M, (emp, a) ∈ disjointRel
  /-- The empty resource is a left unit for `union`. -/
  emp_union : ∀ a : M, union emp a = a
  /-- `union` is commutative on disjoint pairs. -/
  union_comm_of_disjointRel : ∀ {a b : M}, (a, b) ∈ disjointRel → union a b = union b a
  /-- Disjointness with a disjoint union splits into disjointness with each component. -/
  disjointRel_union_left_iff :
    ∀ {a b c : M}, (a, b) ∈ disjointRel →
      ((union a b, c) ∈ disjointRel ↔ (a, c) ∈ disjointRel ∧ (b, c) ∈ disjointRel)
  /-- `union` is associative on pairwise disjoint triples. -/
  union_assoc_of_disjointRel :
    ∀ {a b c : M}, (a, b) ∈ disjointRel → (union a b, c) ∈ disjointRel →
      union (union a b) c = union a (union b c)

namespace PartialCommMonoid

attribute [simp] emp_union

/-- Symmetric disjointness predicate `(a, b) ∈ disjointRel` on resources of `M`. -/
@[expose]
def disjoint {M : Type u} [PartialCommMonoid M] (a b : M) : Prop :=
  (a, b) ∈ disjointRel

/-- Disjointness is symmetric. -/
theorem disjoint_symm {M : Type u} [PartialCommMonoid M] {a b : M}
    (h : disjoint a b) : disjoint b a :=
  disjointRel_symm h

/-- The empty resource is disjoint from every resource on the left. -/
theorem disjoint_emp_left {M : Type u} [PartialCommMonoid M] (a : M) : disjoint emp a :=
  disjointRel_emp_left a

/-- `union` is commutative on disjoint pairs. -/
theorem union_comm_of_disjoint {M : Type u} [PartialCommMonoid M] {a b : M}
    (h : disjoint a b) : union a b = union b a :=
  union_comm_of_disjointRel h

/-- Disjointness with a disjoint union splits into disjointness with each component. -/
theorem disjoint_union_left_iff {M : Type u} [PartialCommMonoid M] {a b c : M}
    (hab : disjoint a b) :
    disjoint (union a b) c ↔ disjoint a c ∧ disjoint b c :=
  disjointRel_union_left_iff hab

/-- `union` is associative on pairwise disjoint triples. -/
theorem union_assoc_of_disjoint {M : Type u} [PartialCommMonoid M] {a b c : M}
    (hab : disjoint a b) (habc : disjoint (union a b) c) :
    union (union a b) c = union a (union b c) :=
  union_assoc_of_disjointRel hab habc

end PartialCommMonoid

/-- Construct a `PartialCommMonoid M` from the Klein–Kolanski–Boyton pairwise-disjointness
separation-algebra axioms. -/
@[expose, instance_reducible]
def PartialCommMonoid.mkOfPairwise {M : Type u}
    (sepZero : M) (sepDisj : M → M → Prop) (sepMul : M → M → M)
    (sepDisj_zero_right : ∀ x : M, sepDisj x sepZero)
    (sepDisj_comm : ∀ {x y : M}, sepDisj x y → sepDisj y x)
    (sepMul_zero : ∀ x : M, sepMul x sepZero = x)
    (sepMul_comm : ∀ {x y : M}, sepDisj x y → sepMul x y = sepMul y x)
    (sepMul_assoc : ∀ {x y z : M},
      sepDisj x y → sepDisj y z → sepDisj x z →
        sepMul (sepMul x y) z = sepMul x (sepMul y z))
    (sepDisj_sepMul_left : ∀ {x y z : M},
      sepDisj x y → sepDisj y z → sepDisj x z → sepDisj (sepMul x y) z)
    (sepDisj_left_of_sepMul : ∀ {x y z : M},
      sepDisj y z → sepDisj x (sepMul y z) → sepDisj x y) :
    PartialCommMonoid M where
  emp := sepZero
  disjointRel := {p | sepDisj p.1 p.2}
  union := sepMul
  disjointRel_symm := sepDisj_comm
  disjointRel_emp_left x := sepDisj_comm (sepDisj_zero_right x)
  emp_union x := by
    rw [sepMul_comm (sepDisj_comm (sepDisj_zero_right x)), sepMul_zero]
  union_comm_of_disjointRel := sepMul_comm
  disjointRel_union_left_iff {a b c} hab := by
    constructor
    · intro h
      have hc_ab : sepDisj c (sepMul a b) := sepDisj_comm h
      have hca : sepDisj c a := sepDisj_left_of_sepMul hab hc_ab
      have hc_ba : sepDisj c (sepMul b a) := by
        rw [← sepMul_comm hab]
        exact hc_ab
      have hcb : sepDisj c b := sepDisj_left_of_sepMul (sepDisj_comm hab) hc_ba
      exact ⟨sepDisj_comm hca, sepDisj_comm hcb⟩
    · rintro ⟨hac, hbc⟩
      exact sepDisj_sepMul_left hab hbc hac
  union_assoc_of_disjointRel {a b c} hab habc := by
    have hc_ab : sepDisj c (sepMul a b) := sepDisj_comm habc
    have hac : sepDisj a c := sepDisj_comm (sepDisj_left_of_sepMul hab hc_ab)
    have hc_ba : sepDisj c (sepMul b a) := by
      rw [← sepMul_comm hab]
      exact hc_ab
    have hbc : sepDisj b c := sepDisj_comm (sepDisj_left_of_sepMul (sepDisj_comm hab) hc_ba)
    exact sepMul_assoc hab hbc hac

/-- A cancellative partial commutative monoid: right-cancellation holds on disjoint unions. -/
class IsCancellativePCM (M : Type u) [PartialCommMonoid M] : Prop where
  /-- Right-cancellation for disjoint unions in a cancellative separation algebra. -/
  union_cancel_right :
    ∀ {a b c : M}, PartialCommMonoid.disjoint a c → PartialCommMonoid.disjoint b c →
      PartialCommMonoid.union a c = PartialCommMonoid.union b c → a = b

section PCMBasic

variable {M : Type u} [PartialCommMonoid M]

/-- Bidirectional symmetry of `PartialCommMonoid.disjoint`. -/
theorem disjoint_symm_iff {a b : M} :
    PartialCommMonoid.disjoint a b ↔ PartialCommMonoid.disjoint b a :=
  ⟨PartialCommMonoid.disjoint_symm, PartialCommMonoid.disjoint_symm⟩

/-- Every resource is disjoint from `PartialCommMonoid.emp` on the right. -/
theorem disjoint_emp_right (a : M) : PartialCommMonoid.disjoint a PartialCommMonoid.emp :=
  PartialCommMonoid.disjoint_symm (PartialCommMonoid.disjoint_emp_left a)

/-- `PartialCommMonoid.emp` is a right unit for `PartialCommMonoid.union`. -/
@[simp]
theorem union_emp (a : M) : PartialCommMonoid.union a PartialCommMonoid.emp = a := by
  rw [PartialCommMonoid.union_comm_of_disjoint (disjoint_emp_right a),
    PartialCommMonoid.emp_union]

/-- Compatibility alias for `PartialCommMonoid.emp_union`. -/
theorem emp_union_simp (a : M) : PartialCommMonoid.union PartialCommMonoid.emp a = a :=
  PartialCommMonoid.emp_union a

/-- Right-distributivity of disjointness over a disjoint union. -/
theorem disjoint_union_right_iff {a b c : M} (hbc : PartialCommMonoid.disjoint b c) :
    PartialCommMonoid.disjoint a (PartialCommMonoid.union b c) ↔
      PartialCommMonoid.disjoint a b ∧ PartialCommMonoid.disjoint a c := by
  rw [disjoint_symm_iff, PartialCommMonoid.disjoint_union_left_iff hbc,
    disjoint_symm_iff, disjoint_symm_iff (a := c)]

/-- Disjointness with a disjoint union implies disjointness with its left factor. -/
theorem disjoint_left_of_disjoint_union {a b c : M} (hbc : PartialCommMonoid.disjoint b c)
    (h : PartialCommMonoid.disjoint a (PartialCommMonoid.union b c)) :
    PartialCommMonoid.disjoint a b :=
  ((disjoint_union_right_iff hbc).mp h).1

/-- Disjointness with a disjoint union implies disjointness with its right factor. -/
theorem disjoint_right_of_disjoint_union {a b c : M} (hbc : PartialCommMonoid.disjoint b c)
    (h : PartialCommMonoid.disjoint a (PartialCommMonoid.union b c)) :
    PartialCommMonoid.disjoint a c :=
  ((disjoint_union_right_iff hbc).mp h).2

/-- Pairwise disjoint triples compose disjointly on the left. -/
theorem disjoint_union_left {a b c : M} (hab : PartialCommMonoid.disjoint a b)
    (hbc : PartialCommMonoid.disjoint b c) (hac : PartialCommMonoid.disjoint a c) :
    PartialCommMonoid.disjoint (PartialCommMonoid.union a b) c :=
  (PartialCommMonoid.disjoint_union_left_iff hab).mpr ⟨hac, hbc⟩

/-- Pairwise disjoint triples compose disjointly on the right. -/
theorem disjoint_union_right {a b c : M} (hab : PartialCommMonoid.disjoint a b)
    (hbc : PartialCommMonoid.disjoint b c) (hac : PartialCommMonoid.disjoint a c) :
    PartialCommMonoid.disjoint a (PartialCommMonoid.union b c) :=
  (disjoint_union_right_iff hbc).mpr ⟨hab, hac⟩

/-- If `a ♯ b` and `(a ⨄ b) ♯ c`, then `b ♯ c` and `a ♯ c`. -/
theorem disjoint_of_union_disjoint {a b c : M} (hab : PartialCommMonoid.disjoint a b)
    (h : PartialCommMonoid.disjoint (PartialCommMonoid.union a b) c) :
    PartialCommMonoid.disjoint b c ∧ PartialCommMonoid.disjoint a c := by
  have hsplit := (PartialCommMonoid.disjoint_union_left_iff hab).mp h
  exact ⟨hsplit.2, hsplit.1⟩

/-- Reassociation of disjointness witnesses from `(a ⨄ b) ♯ c` to `b ♯ c` and `a ♯ (b ⨄ c)`. -/
theorem disjoint_union_assoc_left {a b c : M} (hab : PartialCommMonoid.disjoint a b)
    (habc : PartialCommMonoid.disjoint (PartialCommMonoid.union a b) c) :
    PartialCommMonoid.disjoint b c ∧
      PartialCommMonoid.disjoint a (PartialCommMonoid.union b c) := by
  have h := (PartialCommMonoid.disjoint_union_left_iff hab).mp habc
  exact ⟨h.2, (disjoint_union_right_iff h.2).mpr ⟨hab, h.1⟩⟩

/-- Reassociation of disjointness witnesses from `a ♯ (b ⨄ c)` to `a ♯ b` and `(a ⨄ b) ♯ c`. -/
theorem disjoint_union_assoc_right {a b c : M} (hbc : PartialCommMonoid.disjoint b c)
    (habc : PartialCommMonoid.disjoint a (PartialCommMonoid.union b c)) :
    PartialCommMonoid.disjoint a b ∧
      PartialCommMonoid.disjoint (PartialCommMonoid.union a b) c := by
  have h := (disjoint_union_right_iff hbc).mp habc
  exact ⟨h.1, (PartialCommMonoid.disjoint_union_left_iff h.1).mpr ⟨h.2, hbc⟩⟩

/-- If `b ♯ c` and `a ♯ (b ⨄ c)`, then `a ♯ b`, `a ♯ c`, and `(a ⨄ b) ♯ c`. -/
theorem disjoint_union_assoc_right_all {a b c : M} (hbc : PartialCommMonoid.disjoint b c)
    (habc : PartialCommMonoid.disjoint a (PartialCommMonoid.union b c)) :
    PartialCommMonoid.disjoint a b ∧ PartialCommMonoid.disjoint a c ∧
      PartialCommMonoid.disjoint (PartialCommMonoid.union a b) c := by
  have h := (disjoint_union_right_iff hbc).mp habc
  exact ⟨h.1, h.2, (PartialCommMonoid.disjoint_union_left_iff h.1).mpr ⟨h.2, hbc⟩⟩

/-- Associativity of `PartialCommMonoid.union` from pairwise disjointness hypotheses. -/
theorem union_assoc_of_pairwise_disjoint {a b c : M} (hab : PartialCommMonoid.disjoint a b)
    (hbc : PartialCommMonoid.disjoint b c) (hac : PartialCommMonoid.disjoint a c) :
    PartialCommMonoid.union (PartialCommMonoid.union a b) c =
      PartialCommMonoid.union a (PartialCommMonoid.union b c) :=
  PartialCommMonoid.union_assoc_of_disjoint hab (disjoint_union_left hab hbc hac)

/-- Left-cancellation for disjoint unions in a cancellative partial commutative monoid. -/
theorem union_cancel_left [IsCancellativePCM M] {a b c : M}
    (hca : PartialCommMonoid.disjoint c a) (hcb : PartialCommMonoid.disjoint c b)
    (heq : PartialCommMonoid.union c a = PartialCommMonoid.union c b) : a = b := by
  rw [PartialCommMonoid.union_comm_of_disjoint hca,
    PartialCommMonoid.union_comm_of_disjoint hcb] at heq
  exact IsCancellativePCM.union_cancel_right
    (PartialCommMonoid.disjoint_symm hca) (PartialCommMonoid.disjoint_symm hcb) heq

/-- In a cancellative partial commutative monoid, the only self-disjoint idempotent is
`PartialCommMonoid.emp`. -/
theorem eq_emp_of_union_self [IsCancellativePCM M] {a : M}
    (haa : PartialCommMonoid.disjoint a a) (hidem : PartialCommMonoid.union a a = a) :
    a = PartialCommMonoid.emp := by
  have h0a : PartialCommMonoid.disjoint PartialCommMonoid.emp a :=
    PartialCommMonoid.disjoint_emp_left a
  have heq : PartialCommMonoid.union a a = PartialCommMonoid.union PartialCommMonoid.emp a := by
    rw [hidem, PartialCommMonoid.emp_union]
  exact IsCancellativePCM.union_cancel_right haa h0a heq

end PCMBasic

section OptionPCMCorrespondence

/-- An `Option`-valued partial commutative monoid `(M, pcmZero, pcmOp)` with Kleene-associative
partial addition `M → M → Option M`. -/
class OptionPCM (M : Type u) where
  /-- The identity element of the `Option`-valued partial commutative monoid. -/
  pcmZero : M
  /-- Partial commutative addition returning `none` on incompatible inputs. -/
  pcmOp : M → M → Option M
  /-- `pcmZero` is a right identity. -/
  pcmOp_zero : ∀ x : M, pcmOp x pcmZero = some x
  /-- `pcmOp` is symmetric (commutative). -/
  pcmOp_comm : ∀ x y : M, pcmOp x y = pcmOp y x
  /-- Kleene associativity of `pcmOp`. -/
  pcmOp_assoc : ∀ x y z : M,
    (pcmOp x y).bind (fun xy ↦ pcmOp xy z) = (pcmOp y z).bind (fun yz ↦ pcmOp x yz)

/-- `pcmZero` is a left identity for `OptionPCM.pcmOp`. -/
@[simp]
theorem OptionPCM.zero_pcmOp (M : Type u) [OptionPCM M] (x : M) :
    OptionPCM.pcmOp OptionPCM.pcmZero x = some x := by
  rw [OptionPCM.pcmOp_comm, OptionPCM.pcmOp_zero]

/-- Canonical `OptionPCM` induced by a `PartialCommMonoid`, mapping disjoint pairs `(x, y)` to
`some (PartialCommMonoid.union x y)` and non-disjoint pairs to `none`. -/
@[expose, instance_reducible]
noncomputable def PartialCommMonoid.toOptionPCM (M : Type u) [PartialCommMonoid M] :
    OptionPCM M where
  pcmZero := PartialCommMonoid.emp
  pcmOp x y := by
    classical
    exact if PartialCommMonoid.disjoint x y then some (PartialCommMonoid.union x y) else none
  pcmOp_zero x := by
    classical
    simp [disjoint_emp_right]
  pcmOp_comm x y := by
    classical
    by_cases hxy : PartialCommMonoid.disjoint x y
    · have hyx : PartialCommMonoid.disjoint y x := PartialCommMonoid.disjoint_symm hxy
      simp [hxy, hyx, PartialCommMonoid.union_comm_of_disjoint hxy]
    · have hyx : ¬ PartialCommMonoid.disjoint y x := fun h ↦ hxy (PartialCommMonoid.disjoint_symm h)
      simp [hxy, hyx]
  pcmOp_assoc x y z := by
    classical
    by_cases hxy : PartialCommMonoid.disjoint x y
    · by_cases hyz : PartialCommMonoid.disjoint y z
      · by_cases hxz : PartialCommMonoid.disjoint x z
        · have hxyz : PartialCommMonoid.disjoint (PartialCommMonoid.union x y) z :=
            disjoint_union_left hxy hyz hxz
          have hxy_z : PartialCommMonoid.disjoint x (PartialCommMonoid.union y z) :=
            disjoint_union_right hxy hyz hxz
          simp [hxy, hyz, hxyz, hxy_z, union_assoc_of_pairwise_disjoint hxy hyz hxz]
        · have hxyz : ¬ PartialCommMonoid.disjoint (PartialCommMonoid.union x y) z := fun h ↦
            hxz (disjoint_of_union_disjoint hxy h).2
          have hxy_z : ¬ PartialCommMonoid.disjoint x (PartialCommMonoid.union y z) := fun h ↦
            hxz (disjoint_right_of_disjoint_union hyz h)
          simp [hxy, hyz, hxyz, hxy_z]
      · have hxyz : ¬ PartialCommMonoid.disjoint (PartialCommMonoid.union x y) z := fun h ↦
          hyz (disjoint_of_union_disjoint hxy h).1
        simp [hxy, hyz, hxyz]
    · by_cases hyz : PartialCommMonoid.disjoint y z
      · have hxy_z : ¬ PartialCommMonoid.disjoint x (PartialCommMonoid.union y z) := fun h ↦
          hxy (disjoint_left_of_disjoint_union hyz h)
        simp [hxy, hyz, hxy_z]
      · simp [hxy, hyz]

/-- Evaluates `PartialCommMonoid.toOptionPCM` on a disjoint pair. -/
theorem toOptionPCM_pcmOp_of_disjoint {M : Type u} [PartialCommMonoid M] {x y : M}
    (h : PartialCommMonoid.disjoint x y) :
    (PartialCommMonoid.toOptionPCM M).pcmOp x y = some (PartialCommMonoid.union x y) := by
  classical
  change (if PartialCommMonoid.disjoint x y then some (PartialCommMonoid.union x y) else none) =
    some (PartialCommMonoid.union x y)
  simp [h]

/-- Evaluates `PartialCommMonoid.toOptionPCM` on a non-disjoint pair. -/
theorem toOptionPCM_pcmOp_of_not_disjoint {M : Type u} [PartialCommMonoid M] {x y : M}
    (h : ¬ PartialCommMonoid.disjoint x y) :
    (PartialCommMonoid.toOptionPCM M).pcmOp x y = none := by
  classical
  change (if PartialCommMonoid.disjoint x y then some (PartialCommMonoid.union x y) else none) =
    none
  simp [h]

/-- Characterization of `pcmOp` being defined in `PartialCommMonoid.toOptionPCM`. -/
@[simp, grind =]
theorem toOptionPCM_isSome_iff {M : Type u} [PartialCommMonoid M] (x y : M) :
    ((PartialCommMonoid.toOptionPCM M).pcmOp x y).isSome ↔ PartialCommMonoid.disjoint x y := by
  classical
  change (if PartialCommMonoid.disjoint x y then
      some (PartialCommMonoid.union x y) else none).isSome ↔
    PartialCommMonoid.disjoint x y
  by_cases h : PartialCommMonoid.disjoint x y <;> simp [h]

/-- Converse correspondence: an `OptionPCM` satisfying the triple-extension condition on
pairwise-compatible triples induces a `PartialCommMonoid`. -/
@[expose, instance_reducible]
def OptionPCM.toPartialCommMonoid (M : Type u) [OptionPCM M]
    (hext : ∀ x y z : M,
      (OptionPCM.pcmOp x y).isSome →
      (OptionPCM.pcmOp y z).isSome →
      (OptionPCM.pcmOp x z).isSome →
      ((OptionPCM.pcmOp x y).bind (fun xy ↦ OptionPCM.pcmOp xy z)).isSome) :
    PartialCommMonoid M where
  emp := OptionPCM.pcmZero
  disjointRel := {p | (OptionPCM.pcmOp p.1 p.2).isSome}
  union x y := (OptionPCM.pcmOp x y).getD OptionPCM.pcmZero
  disjointRel_symm {x y} h := by
    change (OptionPCM.pcmOp x y).isSome at h
    change (OptionPCM.pcmOp y x).isSome
    rwa [OptionPCM.pcmOp_comm]
  disjointRel_emp_left x := by simp
  emp_union x := by simp
  union_comm_of_disjointRel {x y} _ := by rw [OptionPCM.pcmOp_comm]
  disjointRel_union_left_iff {a b c} hab := by
    change (OptionPCM.pcmOp a b).isSome at hab
    rcases Option.isSome_iff_exists.1 hab with ⟨ab, hab_eq⟩
    constructor
    · intro habc
      change (OptionPCM.pcmOp ((OptionPCM.pcmOp a b).getD OptionPCM.pcmZero) c).isSome at habc
      have hbind_L : ((OptionPCM.pcmOp a b).bind (fun xy ↦ OptionPCM.pcmOp xy c)).isSome := by
        simpa [hab_eq, Option.getD_some] using habc
      have hbind_R : ((OptionPCM.pcmOp b c).bind (fun yz ↦ OptionPCM.pcmOp a yz)).isSome := by
        rwa [← OptionPCM.pcmOp_assoc]
      have hbc : (OptionPCM.pcmOp b c).isSome := by
        cases hbc_val : OptionPCM.pcmOp b c with
        | none => simp [hbc_val] at hbind_R
        | some _ => simp
      have hca_ab : ((OptionPCM.pcmOp b a).bind (fun xy ↦ OptionPCM.pcmOp xy c)).isSome := by
        rw [OptionPCM.pcmOp_comm b a]
        exact hbind_L
      have hca_R : ((OptionPCM.pcmOp a c).bind (fun yz ↦ OptionPCM.pcmOp b yz)).isSome := by
        rwa [← OptionPCM.pcmOp_assoc]
      have hac : (OptionPCM.pcmOp a c).isSome := by
        cases hac_val : OptionPCM.pcmOp a c with
        | none => simp [hac_val] at hca_R
        | some _ => simp
      exact ⟨hac, hbc⟩
    · rintro ⟨hac, hbc⟩
      have hbind := hext a b c hab hbc hac
      simpa [hab_eq, Option.getD_some] using hbind
  union_assoc_of_disjointRel {a b c} hab habc := by
    change (OptionPCM.pcmOp a b).isSome at hab
    change (OptionPCM.pcmOp ((OptionPCM.pcmOp a b).getD OptionPCM.pcmZero) c).isSome at habc
    rcases Option.isSome_iff_exists.1 hab with ⟨ab, hab_eq⟩
    have hbind_L : ((OptionPCM.pcmOp a b).bind (fun xy ↦ OptionPCM.pcmOp xy c)).isSome := by
      simpa [hab_eq, Option.getD_some] using habc
    have hbind_R : ((OptionPCM.pcmOp b c).bind (fun yz ↦ OptionPCM.pcmOp a yz)).isSome := by
      rwa [← OptionPCM.pcmOp_assoc]
    rcases Option.isSome_iff_exists.1 hbind_L with ⟨abc, habc_eq⟩
    have hbc_isSome : (OptionPCM.pcmOp b c).isSome := by
      cases hbc_val : OptionPCM.pcmOp b c with
      | none => simp [hbc_val] at hbind_R
      | some _ => simp
    rcases Option.isSome_iff_exists.1 hbc_isSome with ⟨bc, hbc_eq⟩
    have hassoc := OptionPCM.pcmOp_assoc a b c
    rw [hab_eq, hbc_eq] at hassoc
    dsimp [Option.bind] at hassoc
    rw [hab_eq] at habc_eq
    dsimp [Option.bind] at habc_eq
    rw [habc_eq] at hassoc
    change (OptionPCM.pcmOp ((OptionPCM.pcmOp a b).getD OptionPCM.pcmZero) c).getD
        OptionPCM.pcmZero =
      (OptionPCM.pcmOp a ((OptionPCM.pcmOp b c).getD OptionPCM.pcmZero)).getD
        OptionPCM.pcmZero
    rw [hab_eq, hbc_eq, Option.getD_some, Option.getD_some, habc_eq, ← hassoc]

section ToPartialCommMonoid

variable (M : Type u) [OptionPCM M]
  (hext : ∀ x y z : M,
    (OptionPCM.pcmOp x y).isSome →
    (OptionPCM.pcmOp y z).isSome →
    (OptionPCM.pcmOp x z).isSome →
    ((OptionPCM.pcmOp x y).bind (fun xy ↦ OptionPCM.pcmOp xy z)).isSome)

/-- The identity of `OptionPCM.toPartialCommMonoid` is `OptionPCM.pcmZero`. -/
@[simp]
theorem toPartialCommMonoid_emp :
    (OptionPCM.toPartialCommMonoid M hext).emp = OptionPCM.pcmZero :=
  rfl

/-- Disjointness in `OptionPCM.toPartialCommMonoid` holds iff `OptionPCM.pcmOp x y` is `some`. -/
theorem toPartialCommMonoid_disjoint_iff (x y : M) :
    (OptionPCM.toPartialCommMonoid M hext).disjoint x y ↔ (OptionPCM.pcmOp x y).isSome :=
  Iff.rfl

/-- Partial union in `OptionPCM.toPartialCommMonoid` evaluates via `Option.getD` against
`OptionPCM.pcmZero`. -/
theorem toPartialCommMonoid_union (x y : M) :
    (OptionPCM.toPartialCommMonoid M hext).union x y =
      (OptionPCM.pcmOp x y).getD OptionPCM.pcmZero :=
  rfl

end ToPartialCommMonoid

end OptionPCMCorrespondence

section FinmapPCM

/-- Canonical separation algebra instance on dependent finite maps `Finmap β`, with empty map `∅`,
key disjointness `Finmap.Disjoint`, and map union `Finmap.union`. -/
@[instance_reducible]
instance instPartialCommMonoidFinmap (α : Type u) (β : α → Type v) [DecidableEq α] :
    PartialCommMonoid (Finmap β) where
  emp := ∅
  disjointRel := {p | Finmap.Disjoint p.1 p.2}
  union := Finmap.union
  disjointRel_symm := Finmap.Disjoint.symm _ _
  disjointRel_emp_left := Finmap.disjoint_empty
  emp_union := fun _ => Finmap.empty_union
  union_comm_of_disjointRel := Finmap.union_comm_of_disjoint
  disjointRel_union_left_iff := fun _ => Finmap.disjoint_union_left _ _ _
  union_assoc_of_disjointRel := fun _ _ => Finmap.union_assoc

/-- Canonical cancellativity instance for the `Finmap β` separation algebra. -/
instance instIsCancellativePCMFinmap (α : Type u) (β : α → Type v) [DecidableEq α] :
    IsCancellativePCM (Finmap β) where
  union_cancel_right ha hb heq := (Finmap.union_cancel ha hb).mp heq

end FinmapPCM

section Tombstone

/-- Heap cell value with explicit tombstone marker `freed`, supporting separation-logic reasoning
about deallocated addresses and use-after-free errors. -/
inductive TombstoneCell (α : Type u) : Type u
  /-- An allocated cell storing value `val`. -/
  | allocated (val : α)
  /-- An explicitly deallocated tombstone marker. -/
  | freed
  deriving DecidableEq, Repr

/-- An allocated tombstone cell is never equal to the `freed` tombstone marker. -/
theorem tombstoneCell_allocated_ne_freed {α : Type u} (v : α) :
    TombstoneCell.allocated v ≠ TombstoneCell.freed := by
  intro h
  cases h

/-- A singleton finite map at key `a` is disjoint from `h` if and only if `a ∉ h`. -/
theorem finmap_disjoint_singleton_left {α : Type u} {β : α → Type v}
    {a : α} {b : β a} {h : Finmap β} :
    Finmap.Disjoint (Finmap.singleton a b) h ↔ a ∉ h := by
  constructor
  · intro hdisj ha
    exact hdisj a (by simp) ha
  · intro ha x hx
    rw [Finmap.mem_singleton] at hx
    exact hx ▸ ha

/-- Inserting a fresh key `a ∉ h` into a finite map equals taking the union with the singleton
at `a`. -/
theorem finmap_insert_eq_union_singleton {α : Type u} {β : α → Type v} [DecidableEq α]
    {a : α} {b : β a} {h : Finmap β} (ha : a ∉ h) :
    h.insert a b = h ∪ Finmap.singleton a b := by
  apply Finmap.ext_lookup
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [Finmap.lookup_insert, Finmap.lookup_union_right ha, Finmap.lookup_singleton_eq]
  · have hxsingleton : x ∉ Finmap.singleton a b := by simp [Finmap.mem_singleton, hxa]
    rw [Finmap.lookup_insert_of_ne _ hxa, Finmap.lookup_union_left_of_not_in hxsingleton]

/-- Inserting key `a` into a finite map equals erasing `a` and taking the union with the
singleton at `a`. -/
theorem finmap_insert_of_mem_eq_erase_union {α : Type u} {β : α → Type v} [DecidableEq α]
    {a : α} {b : β a} {h : Finmap β} :
    h.insert a b = h.erase a ∪ Finmap.singleton a b := by
  apply Finmap.ext_lookup
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [Finmap.lookup_insert, Finmap.lookup_union_right Finmap.notMem_erase_self,
      Finmap.lookup_singleton_eq]
  · have hxsingleton : x ∉ Finmap.singleton a b := by simp [Finmap.mem_singleton, hxa]
    rw [Finmap.lookup_insert_of_ne _ hxa, Finmap.lookup_union_left_of_not_in hxsingleton,
      Finmap.lookup_erase_ne hxa]

/-- Updating an owned key `a ∈ h₁` inside a disjoint union `h₁ ∪ h₂` updates `h₁` alone and
preserves disjointness with the frame `h₂`. -/
theorem finmap_insert_union_of_disjoint_left {α : Type u} {β : α → Type v} [DecidableEq α]
    {a : α} {b : β a} {h₁ h₂ : Finmap β} (hdisj : Finmap.Disjoint h₁ h₂) (ha : a ∈ h₁) :
    (h₁ ∪ h₂).insert a b = h₁.insert a b ∪ h₂ ∧ Finmap.Disjoint (h₁.insert a b) h₂ := by
  refine ⟨Finmap.insert_union, ?_⟩
  intro x hx₁ hx₂
  rcases Finmap.mem_insert.mp hx₁ with rfl | hx₁'
  · exact hdisj x ha hx₂
  · exact hdisj x hx₁' hx₂

/-- Deallocating an owned address `a ∈ h₁` by writing `TombstoneCell.freed` commutes with a
disjoint frame `h₂` and preserves disjointness. -/
theorem tombstone_dealloc_frame {α : Type u} {β : Type v} [DecidableEq α]
    {a : α} {h₁ h₂ : Finmap (fun _ : α => TombstoneCell β)}
    (hdisj : Finmap.Disjoint h₁ h₂) (ha : a ∈ h₁) :
    (h₁ ∪ h₂).insert a TombstoneCell.freed = h₁.insert a TombstoneCell.freed ∪ h₂ ∧
      Finmap.Disjoint (h₁.insert a TombstoneCell.freed) h₂ :=
  finmap_insert_union_of_disjoint_left hdisj ha

/-- Allocating a fresh address `a ∉ h₁, a ∉ h₂` extends the local heap `h₁` by a singleton cell
while preserving disjointness with the frame `h₂`. -/
theorem tombstone_alloc_frame {α : Type u} {β : Type v} [DecidableEq α]
    {a : α} {c : TombstoneCell β} {h₁ h₂ : Finmap (fun _ : α => TombstoneCell β)}
    (hdisj : Finmap.Disjoint h₁ h₂) (ha₁ : a ∉ h₁) (ha₂ : a ∉ h₂) :
    (h₁ ∪ h₂).insert a c = (h₁ ∪ Finmap.singleton a c) ∪ h₂ ∧
      Finmap.Disjoint (h₁ ∪ Finmap.singleton a c) h₂ := by
  let s : Finmap (fun _ : α => TombstoneCell β) := Finmap.singleton a c
  refine ⟨?_, (Finmap.disjoint_union_left h₁ s h₂).mpr
    ⟨hdisj, finmap_disjoint_singleton_left.mpr ha₂⟩⟩
  apply Finmap.ext_lookup
  intro x
  by_cases hxa : x = a
  · subst hxa
    have hxmem : x ∈ h₁ ∪ s := Finmap.mem_union.mpr (Or.inr (by rw [Finmap.mem_singleton]))
    rw [Finmap.lookup_insert, Finmap.lookup_union_left hxmem,
      Finmap.lookup_union_right ha₁, Finmap.lookup_singleton_eq]
  · have hxs : x ∉ s := by simp [s, Finmap.mem_singleton, hxa]
    rw [Finmap.lookup_insert_of_ne _ hxa]
    by_cases hx1 : x ∈ h₁
    · rw [Finmap.lookup_union_left hx1,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (Or.inl hx1)),
        Finmap.lookup_union_left hx1]
    · have hnot : x ∉ h₁ ∪ s := by simp [Finmap.mem_union, hx1, hxs]
      rw [Finmap.lookup_union_right hx1, Finmap.lookup_union_right hnot]

end Tombstone

section SepLogic

variable {M : Type u} [PartialCommMonoid M]

/-- Shallow-embedded separation-logic empty heap assertion. -/
@[expose]
def sepEmp : M → Prop := fun m => m = PartialCommMonoid.emp

/-- Unfolding equation for `sepEmp`. -/
theorem sepEmp_def : (sepEmp : M → Prop) = fun m => m = PartialCommMonoid.emp :=
  rfl

/-- Application characterization of `sepEmp`. -/
theorem sepEmp_apply (m : M) : sepEmp m ↔ m = PartialCommMonoid.emp :=
  Iff.rfl

/-- Shallow-embedded pure assertion `p ∧ emp`. -/
@[expose]
def sepPure (p : Prop) : M → Prop := fun m => p ∧ m = PartialCommMonoid.emp

/-- Unfolding equation for `sepPure`. -/
theorem sepPure_def (p : Prop) :
    (sepPure p : M → Prop) = fun m => p ∧ m = PartialCommMonoid.emp :=
  rfl

/-- Application characterization of `sepPure`. -/
theorem sepPure_apply (p : Prop) (m : M) :
    sepPure p m ↔ p ∧ m = PartialCommMonoid.emp :=
  Iff.rfl

/-- Separating conjunction `P ∗ Q`. -/
@[expose]
def sepConj (P Q : M → Prop) : M → Prop :=
  fun m => ∃ m₁ m₂ : M,
    PartialCommMonoid.disjoint m₁ m₂ ∧ m = PartialCommMonoid.union m₁ m₂ ∧ P m₁ ∧ Q m₂

/-- Unfolding equation for `sepConj`. -/
theorem sepConj_def (P Q : M → Prop) :
    sepConj P Q = fun m => ∃ m₁ m₂ : M,
      PartialCommMonoid.disjoint m₁ m₂ ∧ m = PartialCommMonoid.union m₁ m₂ ∧ P m₁ ∧ Q m₂ :=
  rfl

/-- Application characterization of `sepConj`. -/
theorem sepConj_apply (P Q : M → Prop) (m : M) :
    sepConj P Q m ↔ ∃ m₁ m₂ : M,
      PartialCommMonoid.disjoint m₁ m₂ ∧ m = PartialCommMonoid.union m₁ m₂ ∧ P m₁ ∧ Q m₂ :=
  Iff.rfl

/-- Separating implication (magic wand) `P -∗ Q`. -/
@[expose]
def sepWand (P Q : M → Prop) : M → Prop :=
  fun m => ∀ m' : M, PartialCommMonoid.disjoint m m' → P m' → Q (PartialCommMonoid.union m m')

/-- Unfolding equation for `sepWand`. -/
theorem sepWand_def (P Q : M → Prop) :
    sepWand P Q = fun m =>
      ∀ m' : M, PartialCommMonoid.disjoint m m' → P m' → Q (PartialCommMonoid.union m m') :=
  rfl

/-- Application characterization of `sepWand`. -/
theorem sepWand_apply (P Q : M → Prop) (m : M) :
    sepWand P Q m ↔
      ∀ m' : M, PartialCommMonoid.disjoint m m' → P m' → Q (PartialCommMonoid.union m m') :=
  Iff.rfl

/-- Iterated separating conjunction over a list of indexed assertions. -/
@[expose]
def sepIterStar {α : Type v} (f : α → M → Prop) : List α → M → Prop
  | [] => sepEmp
  | a :: xs => sepConj (f a) (sepIterStar f xs)

/-- Iterated separating conjunction over the empty list reduces to `sepEmp`. -/
@[simp]
theorem sepIterStar_nil {α : Type v} (f : α → M → Prop) :
    sepIterStar f [] = sepEmp :=
  rfl

/-- Iterated separating conjunction over a cons list unfolds to `sepConj`. -/
@[simp]
theorem sepIterStar_cons {α : Type v} (f : α → M → Prop) (a : α) (xs : List α) :
    sepIterStar f (a :: xs) = sepConj (f a) (sepIterStar f xs) :=
  rfl

/-- Commutativity of separating conjunction `P ∗ Q = Q ∗ P`. -/
theorem sepConj_comm (P Q : M → Prop) : sepConj P Q = sepConj Q P := by
  funext m
  apply propext
  constructor
  · rintro ⟨m₁, m₂, hdisj, rfl, h1, h2⟩
    exact ⟨m₂, m₁, PartialCommMonoid.disjoint_symm hdisj,
      PartialCommMonoid.union_comm_of_disjoint hdisj, h2, h1⟩
  · rintro ⟨m₁, m₂, hdisj, rfl, h1, h2⟩
    exact ⟨m₂, m₁, PartialCommMonoid.disjoint_symm hdisj,
      PartialCommMonoid.union_comm_of_disjoint hdisj, h2, h1⟩

/-- Associativity of separating conjunction `(P ∗ Q) ∗ R = P ∗ (Q ∗ R)`. -/
theorem sepConj_assoc (P Q R : M → Prop) :
    sepConj (sepConj P Q) R = sepConj P (sepConj Q R) := by
  funext m
  apply propext
  constructor
  · rintro ⟨m₁₂, m₃, h12_3, rfl, ⟨m₁, m₂, h1_2, rfl, hp, hq⟩, hr⟩
    obtain ⟨h2_3, h1_23⟩ := disjoint_union_assoc_left h1_2 h12_3
    exact ⟨m₁, PartialCommMonoid.union m₂ m₃, h1_23,
      PartialCommMonoid.union_assoc_of_disjoint h1_2 h12_3, hp,
      ⟨m₂, m₃, h2_3, rfl, hq, hr⟩⟩
  · rintro ⟨m₁, m₂₃, h1_23, rfl, hp, ⟨m₂, m₃, h2_3, rfl, hq, hr⟩⟩
    obtain ⟨h1_2, h12_3⟩ := disjoint_union_assoc_right h2_3 h1_23
    exact ⟨PartialCommMonoid.union m₁ m₂, m₃, h12_3,
      (PartialCommMonoid.union_assoc_of_disjoint h1_2 h12_3).symm,
      ⟨m₁, m₂, h1_2, rfl, hp, hq⟩, hr⟩

/-- `sepEmp` is a left unit for separating conjunction. -/
@[simp]
theorem sepEmp_sepConj (P : M → Prop) : sepConj sepEmp P = P := by
  funext m
  apply propext
  constructor
  · rintro ⟨m₁, m₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨PartialCommMonoid.emp, m, PartialCommMonoid.disjoint_emp_left m,
      (PartialCommMonoid.emp_union m).symm, rfl, hp⟩

/-- `sepEmp` is a right unit for separating conjunction. -/
@[simp]
theorem sepConj_sepEmp (P : M → Prop) : sepConj P sepEmp = P := by
  rw [sepConj_comm, sepEmp_sepConj]

/-- Separating conjunction is covariant (monotone) in both arguments. -/
theorem sepConj_mono {P P' Q Q' : M → Prop} (hP : ∀ m, P m → P' m)
    (hQ : ∀ m, Q m → Q' m) {m : M} (hm : sepConj P Q m) : sepConj P' Q' m := by
  rcases hm with ⟨m₁, m₂, hdisj, rfl, hp, hq⟩
  exact ⟨m₁, m₂, hdisj, rfl, hP m₁ hp, hQ m₂ hq⟩

/-- Separating conjunction distributes over disjunction in its left argument. -/
theorem sepConj_or_left (P₁ P₂ Q : M → Prop) (m : M) :
    sepConj (fun x => P₁ x ∨ P₂ x) Q m ↔ sepConj P₁ Q m ∨ sepConj P₂ Q m := by
  constructor
  · rintro ⟨m₁, m₂, hdisj, rfl, hp | hp, hq⟩
    · exact Or.inl ⟨m₁, m₂, hdisj, rfl, hp, hq⟩
    · exact Or.inr ⟨m₁, m₂, hdisj, rfl, hp, hq⟩
  · rintro (⟨m₁, m₂, hdisj, rfl, hp, hq⟩ | ⟨m₁, m₂, hdisj, rfl, hp, hq⟩)
    · exact ⟨m₁, m₂, hdisj, rfl, Or.inl hp, hq⟩
    · exact ⟨m₁, m₂, hdisj, rfl, Or.inr hp, hq⟩

/-- Separating conjunction distributes over existential quantification in its left argument. -/
theorem sepConj_exists_left {ι : Sort w} (P : ι → M → Prop) (Q : M → Prop) (m : M) :
    sepConj (fun x => ∃ i : ι, P i x) Q m ↔ ∃ i : ι, sepConj (P i) Q m := by
  constructor
  · rintro ⟨m₁, m₂, hdisj, rfl, ⟨i, hp⟩, hq⟩
    exact ⟨i, m₁, m₂, hdisj, rfl, hp, hq⟩
  · rintro ⟨i, m₁, m₂, hdisj, rfl, hp, hq⟩
    exact ⟨m₁, m₂, hdisj, rfl, ⟨i, hp⟩, hq⟩

/-- Modus ponens for the magic wand: `P ∗ (P -∗ Q)` entails `Q`. -/
theorem sepConj_wand_mp (P Q : M → Prop) {m : M} (h : sepConj P (sepWand P Q) m) : Q m := by
  rcases h with ⟨m₁, m₂, hdisj, rfl, hp, hw⟩
  rw [PartialCommMonoid.union_comm_of_disjoint hdisj]
  exact hw m₁ (PartialCommMonoid.disjoint_symm hdisj) hp

/-- Adjunction (currying) between separating conjunction `sepConj` and magic wand `sepWand`. -/
theorem sepWand_curry_iff (P Q R : M → Prop) :
    (∀ m, sepConj P Q m → R m) ↔ (∀ m, P m → sepWand Q R m) := by
  constructor
  · intro h m hp m' hdisj hq
    exact h _ ⟨m, m', hdisj, rfl, hp, hq⟩
  · rintro h _ ⟨m₁, m₂, hdisj, rfl, hp, hq⟩
    exact h m₁ hp m₂ hdisj hq

/-- Separating conjunction with a pure assertion `sepPure p` reduces to `p ∧ P m`. -/
theorem sepPure_and_sepConj (p : Prop) (P : M → Prop) (m : M) :
    sepConj (sepPure p) P m ↔ p ∧ P m := by
  constructor
  · rintro ⟨m₁, m₂, _, rfl, ⟨hp, rfl⟩, hP⟩
    simpa using ⟨hp, hP⟩
  · rintro ⟨hp, hP⟩
    exact ⟨PartialCommMonoid.emp, m, PartialCommMonoid.disjoint_emp_left m,
      (PartialCommMonoid.emp_union m).symm, ⟨hp, rfl⟩, hP⟩

end SepLogic

section Compatibility

variable {M : Type u} [PartialCommMonoid M]

/-- Compatibility of a predicate `W` with separation composition: whenever `a ♯ b` and
`W (union a b)` holds, both parts `W a` and `W b` hold. -/
@[expose]
def IsSepCompatible (W : M → Prop) : Prop :=
  ∀ ⦃a b : M⦄, PartialCommMonoid.disjoint a b → W (PartialCommMonoid.union a b) → W a ∧ W b

/-- Definitional unfolding of `IsSepCompatible`. -/
theorem isSepCompatible_def (W : M → Prop) :
    IsSepCompatible W =
      ∀ ⦃a b : M⦄, PartialCommMonoid.disjoint a b →
        W (PartialCommMonoid.union a b) → W a ∧ W b :=
  rfl

/-- Characterization of `IsSepCompatible`. -/
theorem isSepCompatible_iff (W : M → Prop) :
    IsSepCompatible W ↔
      ∀ ⦃a b : M⦄, PartialCommMonoid.disjoint a b →
        W (PartialCommMonoid.union a b) → W a ∧ W b :=
  Iff.rfl

/-- Projection extracting the left component from `IsSepCompatible`. -/
theorem IsSepCompatible.left_mem {W : M → Prop} (hcomp : IsSepCompatible W) {a b : M}
    (hdisj : PartialCommMonoid.disjoint a b) (hab : W (PartialCommMonoid.union a b)) : W a :=
  (hcomp hdisj hab).1

/-- Projection extracting the right component from `IsSepCompatible`. -/
theorem IsSepCompatible.right_mem {W : M → Prop} (hcomp : IsSepCompatible W) {a b : M}
    (hdisj : PartialCommMonoid.disjoint a b) (hab : W (PartialCommMonoid.union a b)) : W b :=
  (hcomp hdisj hab).2

/-- Closure of a predicate `W` under `PartialCommMonoid.emp` and disjoint
`PartialCommMonoid.union`. -/
@[expose]
def IsSepClosed (W : M → Prop) : Prop :=
  W PartialCommMonoid.emp ∧
    ∀ ⦃a b : M⦄, PartialCommMonoid.disjoint a b → W a → W b → W (PartialCommMonoid.union a b)

/-- Definitional unfolding of `IsSepClosed`. -/
theorem isSepClosed_def (W : M → Prop) :
    IsSepClosed W =
      (W PartialCommMonoid.emp ∧
        ∀ ⦃a b : M⦄, PartialCommMonoid.disjoint a b → W a → W b →
          W (PartialCommMonoid.union a b)) :=
  rfl

/-- Characterization of `IsSepClosed`. -/
theorem isSepClosed_iff (W : M → Prop) :
    IsSepClosed W ↔
      W PartialCommMonoid.emp ∧
        ∀ ⦃a b : M⦄, PartialCommMonoid.disjoint a b → W a → W b →
          W (PartialCommMonoid.union a b) :=
  Iff.rfl

/-- `PartialCommMonoid.emp` satisfies any separation-closed predicate `W`. -/
theorem IsSepClosed.emp_mem {W : M → Prop} (hc : IsSepClosed W) : W PartialCommMonoid.emp :=
  hc.1

/-- A separation-closed predicate `W` is preserved under disjoint union. -/
theorem IsSepClosed.union_mem {W : M → Prop} (hc : IsSepClosed W) {a b : M}
    (hdisj : PartialCommMonoid.disjoint a b) (ha : W a) (hb : W b) :
    W (PartialCommMonoid.union a b) :=
  hc.2 hdisj ha hb

/-- When `W` is both closed and compatible, `W (union a b)` is equivalent to `W a ∧ W b` for
every disjoint pair `(a, b)`. -/
theorem union_mem_iff_of_compatible {W : M → Prop} (hc : IsSepClosed W)
    (hcomp : IsSepCompatible W) {a b : M} (hdisj : PartialCommMonoid.disjoint a b) :
    W (PartialCommMonoid.union a b) ↔ W a ∧ W b :=
  ⟨hcomp hdisj, fun ⟨ha, hy⟩ ↦ hc.union_mem hdisj ha hy⟩

end Compatibility

section Witnesses

/-- Non-triviality witness on `Finmap (fun _ : ℕ => TombstoneCell ℕ)`: singleton heaps at
addresses `0` and `1` satisfy separating conjunction `(0 ↦ 10) ∗ (1 ↦ 20)`, whereas the
self-separating conjunction `(0 ↦ 10) ∗ (0 ↦ 10)` is unsatisfiable. -/
theorem finmap_sepConj_witness_and_anticontraction :
    let h₀ : Finmap (fun _ : ℕ => TombstoneCell ℕ) :=
      Finmap.singleton 0 (TombstoneCell.allocated 10)
    let h₁ : Finmap (fun _ : ℕ => TombstoneCell ℕ) :=
      Finmap.singleton 1 (TombstoneCell.allocated 20)
    let P₀ : Finmap (fun _ : ℕ => TombstoneCell ℕ) → Prop := fun h => h = h₀
    let P₁ : Finmap (fun _ : ℕ => TombstoneCell ℕ) → Prop := fun h => h = h₁
    sepConj P₀ P₁ (h₀ ∪ h₁) ∧ ∀ h, ¬ sepConj P₀ P₀ h := by
  intro h₀ h₁ P₀ P₁
  refine ⟨⟨h₀, h₁, ?_, rfl, rfl, rfl⟩, ?_⟩
  · intro x hx₀ hx₁
    rw [Finmap.mem_singleton] at hx₀ hx₁
    omega
  · rintro _ ⟨m₁, m₂, hdisj, _, rfl, rfl⟩
    exact hdisj 0 (by rw [Finmap.mem_singleton]) (by rw [Finmap.mem_singleton])

/-- Exclusive resource separation algebra on `Option α`, where `none` is empty and two `some`
values are never disjoint. -/
@[expose, instance_reducible]
def optionPCM (α : Type u) : PartialCommMonoid (Option α) :=
  PartialCommMonoid.mkOfPairwise
    none
    (fun x y ↦ x = none ∨ y = none)
    Option.or
    (fun _ ↦ Or.inr rfl)
    Or.symm
    (fun x ↦ by cases x <;> rfl)
    (fun {x y} h ↦ by cases x <;> cases y <;> simp at h ⊢)
    (fun {x y z} _ _ _ ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun {x y z} hxy hyz hxz ↦ by cases x <;> cases y <;> cases z <;> simp_all)
    (fun {x y z} hyz h ↦ by cases x <;> cases y <;> cases z <;> simp_all)

/-- The exclusive-resource partial commutative monoid `optionPCM α` is cancellative. -/
theorem isCancellativePCM_optionPCM (α : Type u) :
    @IsCancellativePCM (Option α) (optionPCM α) := by
  refine @IsCancellativePCM.mk (Option α) (optionPCM α) fun {a b c} hac hbc heq ↦ ?_
  change a = none ∨ c = none at hac
  change b = none ∨ c = none at hbc
  change a.or c = b.or c at heq
  cases a <;> cases b <;> cases c <;> simp_all

/-- Additive separation algebra on `ℕ` with all elements mutually compatible. -/
@[expose, instance_reducible]
def natAddPCM : PartialCommMonoid ℕ :=
  PartialCommMonoid.mkOfPairwise
    0
    (fun _ _ ↦ True)
    (· + ·)
    (fun _ ↦ trivial)
    (fun _ ↦ trivial)
    Nat.add_zero
    (fun {_ _} _ ↦ Nat.add_comm _ _)
    (fun {_ _ _} _ _ _ ↦ Nat.add_assoc _ _ _)
    (fun _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial)

/-- The additive partial commutative monoid `natAddPCM` on `ℕ` is cancellative. -/
theorem isCancellativePCM_natAddPCM :
    @IsCancellativePCM ℕ natAddPCM :=
  @IsCancellativePCM.mk ℕ natAddPCM fun _ _ heq ↦ Nat.add_right_cancel heq

/-- Boolean disjunction separation algebra `(Bool, false, fun _ _ ↦ True, (· || ·))`, witnessing
a genuine partial commutative monoid that fails right cancellation. -/
@[expose, instance_reducible]
def boolOrPCM : PartialCommMonoid Bool :=
  PartialCommMonoid.mkOfPairwise
    false
    (fun _ _ ↦ True)
    (· || ·)
    (fun _ ↦ trivial)
    (fun _ ↦ trivial)
    (fun x ↦ by cases x <;> rfl)
    (fun {x y} _ ↦ by cases x <;> cases y <;> rfl)
    (fun {x y z} _ _ _ ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial)

/-- Sharpness witness: `boolOrPCM` satisfies all `PartialCommMonoid` axioms yet is not
cancellative because `true || true = false || true`. -/
theorem exists_nonCancellative_pcm :
    ∃ (P : PartialCommMonoid Bool) (x y z : Bool),
      P.disjoint x z ∧ P.disjoint y z ∧ P.union x z = P.union y z ∧ x ≠ y :=
  ⟨boolOrPCM, true, false, true, trivial, trivial, rfl, Bool.noConfusion⟩

end Witnesses

end

end PaperLib.SeparationLogic
