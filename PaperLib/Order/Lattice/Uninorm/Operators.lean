module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Closure
import Mathlib.Order.Fin.Basic

/-!
# Join-Preserving Closure, Meet-Preserving Interior Operators, and Partition Associativity

This module develops two general lattice-theoretic and algebraic foundations used to construct
uninorms, triangular norms, and triangular conorms on bounded lattices:

1. **Join-preserving closure operators and meet-preserving interior operators on semilattices**
   (Everett 1944; Ouyang–Zhang–De Baets 2019):
   - `PaperLib.Lattice.JoinClosureOperator`: extensive ($x \le \mathrm{cl}(x)$), join-preserving
     ($\mathrm{cl}(x \sqcup y) = \mathrm{cl}(x) \sqcup \mathrm{cl}(y)$), idempotent
     ($\mathrm{cl}(\mathrm{cl}(x)) = \mathrm{cl}(x)$) operators on a join-semilattice, with derived
     monotonicity (`PaperLib.Lattice.JoinClosureOperator.mono`) and canonical embedding into
     Mathlib's preorder `ClosureOperator`
     (`PaperLib.Lattice.JoinClosureOperator.toClosureOperator`).
   - `PaperLib.Lattice.MeetInteriorOperator`: contractive ($\mathrm{int}(x) \le x$),
     meet-preserving ($\mathrm{int}(x \sqcap y) = \mathrm{int}(x) \sqcap \mathrm{int}(y)$),
     idempotent ($\mathrm{int}(\mathrm{int}(x)) = \mathrm{int}(x)$) operators on a meet-semilattice,
     with derived monotonicity (`PaperLib.Lattice.MeetInteriorOperator.mono`).
   - Order-duality equivalences (`PaperLib.Lattice.JoinClosureOperator.dualEquiv`,
     `PaperLib.Lattice.MeetInteriorOperator.dualEquiv`), canonical identity and
     principal-translation constructions (`id`, `supRight`, `infRight`), and private non-vacuity
     witnesses on `Bool × Bool`.
2. **Ji's partition criterion for associativity of commutative binary operations** (Ji 2021):
   - `PaperLib.Lattice.associative_on_iUnion_iff_of_comm`: for any family of subsets
     $(A_i)_{i \in \iota}$ indexed by a linearly ordered type $\iota$ and any commutative binary
     operation $H : S \to S \to S$, associativity of $H$ on $\bigcup_{i \in \iota} A_i$ is
     equivalent to four strictly ordered index-pattern conditions ($i < j < k$, $i = j < k$,
     $i < j = k$, $i = j = k$).
   - `PaperLib.Lattice.associative_on_iUnion_fin_iff_of_comm` and
     `PaperLib.Lattice.associative_iff_of_comm_of_iUnion_eq_univ`: finite-family (`Fin n`) and
     global-cover (`⋃ i, A i = Set.univ`) specializations.

## Main definitions

- `PaperLib.Lattice.JoinClosureOperator`,
  `PaperLib.Lattice.JoinClosureOperator.toClosureOperator`,
  `PaperLib.Lattice.JoinClosureOperator.id`, `PaperLib.Lattice.JoinClosureOperator.supRight`:
  join-preserving closure operators on join-semilattices, bridge to `ClosureOperator`, and
  canonical constructors.
- `PaperLib.Lattice.MeetInteriorOperator`, `PaperLib.Lattice.MeetInteriorOperator.id`,
  `PaperLib.Lattice.MeetInteriorOperator.infRight`: meet-preserving interior operators on
  meet-semilattices and canonical constructors.
- `PaperLib.Lattice.JoinClosureOperator.dual`, `PaperLib.Lattice.MeetInteriorOperator.dual`,
  `PaperLib.Lattice.JoinClosureOperator.dualEquiv`,
  `PaperLib.Lattice.MeetInteriorOperator.dualEquiv`: order-duality equivalences between
  join-preserving closure operators on $L$ and meet-preserving interior operators on
  $L^{\mathrm{od}}$.

## Main results

- `PaperLib.Lattice.JoinClosureOperator.mono`,
  `PaperLib.Lattice.JoinClosureOperator.le_apply_iff`,
  `PaperLib.Lattice.JoinClosureOperator.toClosureOperator_injective`,
  `PaperLib.Lattice.JoinClosureOperator.map_top`: monotonicity from join preservation, order
  characterization, injectivity of `toClosureOperator`, and top preservation.
- `PaperLib.Lattice.MeetInteriorOperator.mono`,
  `PaperLib.Lattice.MeetInteriorOperator.apply_le_iff`,
  `PaperLib.Lattice.MeetInteriorOperator.map_bot`: monotonicity from meet preservation, dual order
  characterization, and bottom preservation.
- `PaperLib.Lattice.JoinClosureOperator.dual_id`,
  `PaperLib.Lattice.MeetInteriorOperator.dual_id`,
  `PaperLib.Lattice.JoinClosureOperator.dual_supRight`,
  `PaperLib.Lattice.MeetInteriorOperator.dual_infRight`: order duality of canonical identity and
  principal-translation operators.
- `PaperLib.Lattice.associative_on_iUnion_iff_of_comm`,
  `PaperLib.Lattice.associative_on_iUnion_fin_iff_of_comm`,
  `PaperLib.Lattice.associative_iff_of_comm_of_iUnion_eq_univ`: Ji's partition criterion for
  associativity of a commutative binary operation on an indexed union and on the whole carrier.

## References

- C. J. Everett, *Closure Operators and Galois Theory in Lattices*, Trans. Amer. Math. Soc. **55**
  (1944), 514–525, `doi:10.1090/s0002-9947-1944-0010556-9`.
- Y. Ouyang, H.-P. Zhang, and B. De Baets, *Constructing uninorms via closure operators on a
  bounded lattice*, Fuzzy Sets and Systems (2019), `doi:10.1016/j.fss.2019.05.006`.
- Ji (2021), partition criterion for associativity of commutative binary operations on bounded
  lattices.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`.

## Tags

closure operator, interior operator, semilattice, order duality, partition associativity, uninorm
-/

public section

namespace PaperLib.Lattice

/-! ### Join-preserving closure operators and meet-preserving interior operators -/

/-- A **join-preserving closure operator** (Kuratowski-type closure operator) on a join-semilattice
`L` (Everett 1944; Ouyang–Zhang–De Baets 2019) is a unary map `cl : L → L` that is extensive
(`x ≤ cl x`), preserves binary joins (`cl (x ⊔ y) = cl x ⊔ cl y`), and is idempotent
(`cl (cl x) = cl x`). -/
structure JoinClosureOperator (L : Type*) [SemilatticeSup L] where
  /-- The underlying unary map of the join-preserving closure operator. -/
  toFun : L → L
  /-- Extensivity: every element is less than or equal to its closure. -/
  le_apply' : ∀ x, x ≤ toFun x
  /-- Binary join preservation: closure distributes over `⊔`. -/
  map_sup' : ∀ x y, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Idempotency: applying the closure operator twice equals applying it once. -/
  idempotent' : ∀ x, toFun (toFun x) = toFun x

/-- A **meet-preserving interior operator** on a meet-semilattice `L` (Ouyang–Zhang–De Baets 2019)
is a unary map `int : L → L` that is contractive (`int x ≤ x`), preserves binary meets
(`int (x ⊓ y) = int x ⊓ int y`), and is idempotent (`int (int x) = int x`). -/
structure MeetInteriorOperator (L : Type*) [SemilatticeInf L] where
  /-- The underlying unary map of the meet-preserving interior operator. -/
  toFun : L → L
  /-- Contractivity: the interior of every element is less than or equal to the element. -/
  apply_le' : ∀ x, toFun x ≤ x
  /-- Binary meet preservation: interior distributes over `⊓`. -/
  map_inf' : ∀ x y, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Idempotency: applying the interior operator twice equals applying it once. -/
  idempotent' : ∀ x, toFun (toFun x) = toFun x

namespace JoinClosureOperator

section SemilatticeSup

variable {L : Type*} [SemilatticeSup L]

/-- Underlying unary function of a join-preserving closure operator. -/
@[expose, coe]
def coeFn (c : JoinClosureOperator L) : L → L := c.toFun

/-- Coercion of a `JoinClosureOperator` to a function `L → L`. -/
instance instCoeFun : CoeFun (JoinClosureOperator L) (fun _ ↦ L → L) where
  coe := coeFn

@[simp, grind =]
theorem toFun_eq_coe (c : JoinClosureOperator L) : c.toFun = ⇑c := rfl

@[simp]
theorem coe_mk (f : L → L) (hle : ∀ x, x ≤ f x) (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hidem : ∀ x, f (f x) = f x) :
    ((⟨f, hle, hsup, hidem⟩ : JoinClosureOperator L) : L → L) = f := rfl

/-- Two join-preserving closure operators are equal if they agree pointwise. -/
@[ext]
theorem ext {c₁ c₂ : JoinClosureOperator L} (h : ∀ x, c₁ x = c₂ x) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact funext h

/-- Extensivity of a join-preserving closure operator: `x ≤ c x` for every `x : L`. -/
theorem le_apply (c : JoinClosureOperator L) (x : L) : x ≤ c x := c.le_apply' x

/-- Binary join preservation of a join-preserving closure operator: `c (x ⊔ y) = c x ⊔ c y`. -/
@[simp, grind =]
theorem map_sup (c : JoinClosureOperator L) (x y : L) : c (x ⊔ y) = c x ⊔ c y := c.map_sup' x y

/-- Idempotency of a join-preserving closure operator: `c (c x) = c x`. -/
@[simp, grind =]
theorem idempotent (c : JoinClosureOperator L) (x : L) : c (c x) = c x := c.idempotent' x

/-- Every join-preserving closure operator on a join-semilattice is monotone: if `x ≤ y`, then
`x ⊔ y = y`, so `c x ⊔ c y = c (x ⊔ y) = c y`, giving `c x ≤ c y`. -/
@[gcongr, mono]
theorem mono (c : JoinClosureOperator L) : Monotone c := by
  intro x y hxy
  exact sup_eq_right.mp (by rw [← c.map_sup, sup_eq_right.mpr hxy])

/-- For a join-preserving closure operator `c`, `x ≤ c y` holds if and only if `c x ≤ c y`. -/
theorem le_apply_iff (c : JoinClosureOperator L) {x y : L} : x ≤ c y ↔ c x ≤ c y :=
  ⟨fun h ↦ c.idempotent y ▸ c.mono h, (c.le_apply x).trans⟩

/-- Every `JoinClosureOperator` on a join-semilattice `L` induces a Mathlib preorder
`ClosureOperator L` via its derived monotonicity. -/
@[expose]
def toClosureOperator (c : JoinClosureOperator L) : ClosureOperator L where
  toFun := c
  monotone' := c.mono
  le_closure' := c.le_apply
  idempotent' := c.idempotent

@[simp, grind =]
theorem coe_toClosureOperator (c : JoinClosureOperator L) :
    (c.toClosureOperator : L → L) = c := rfl

@[simp, grind =]
theorem toClosureOperator_apply (c : JoinClosureOperator L) (x : L) :
    c.toClosureOperator x = c x := rfl

@[simp, grind =]
theorem isClosed_toClosureOperator_iff (c : JoinClosureOperator L) (x : L) :
    c.toClosureOperator.IsClosed x ↔ c x = x := c.toClosureOperator.isClosed_iff

/-- The embedding `toClosureOperator : JoinClosureOperator L → ClosureOperator L` is injective. -/
theorem toClosureOperator_injective : Function.Injective (toClosureOperator (L := L)) := by
  intro c₁ c₂ h; ext x; exact congrArg (fun k : ClosureOperator L ↦ k x) h

/-- The identity join-preserving closure operator `x ↦ x` on a join-semilattice `L`. -/
@[expose]
def id : JoinClosureOperator L where
  toFun x := x
  le_apply' _ := le_rfl
  map_sup' _ _ := rfl
  idempotent' _ := rfl

@[simp, grind =]
theorem id_apply (x : L) : (id : JoinClosureOperator L) x = x := rfl

/-- Default `Inhabited` instance on `JoinClosureOperator L` given by `JoinClosureOperator.id`. -/
instance instInhabited : Inhabited (JoinClosureOperator L) := ⟨id⟩

/-- The principal join-translation closure operator `x ↦ x ⊔ a` on a join-semilattice `L`. -/
@[expose]
def supRight (a : L) : JoinClosureOperator L where
  toFun x := x ⊔ a
  le_apply' _ := le_sup_left
  map_sup' x y := (congrArg ((x ⊔ y) ⊔ ·) (sup_idem a).symm).trans (sup_sup_sup_comm x y a a)
  idempotent' x := by rw [sup_assoc, sup_idem]

@[simp, grind =]
theorem supRight_apply (a x : L) : supRight a x = x ⊔ a := rfl

end SemilatticeSup

section OrderTop

variable {L : Type*} [SemilatticeSup L] [OrderTop L]

@[simp, grind =]
theorem map_top (c : JoinClosureOperator L) : c ⊤ = ⊤ := le_top.antisymm (c.le_apply ⊤)

end OrderTop

section OrderBot

variable {L : Type*} [SemilatticeSup L] [OrderBot L]

@[simp]
theorem supRight_bot : supRight (⊥ : L) = id := by ext x; exact sup_bot_eq x

end OrderBot

end JoinClosureOperator

namespace MeetInteriorOperator

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L]

/-- Underlying unary function of a meet-preserving interior operator. -/
@[expose, coe]
def coeFn (i : MeetInteriorOperator L) : L → L := i.toFun

/-- Coercion of a `MeetInteriorOperator` to a function `L → L`. -/
instance instCoeFun : CoeFun (MeetInteriorOperator L) (fun _ ↦ L → L) where
  coe := coeFn

@[simp, grind =]
theorem toFun_eq_coe (i : MeetInteriorOperator L) : i.toFun = ⇑i := rfl

@[simp]
theorem coe_mk (f : L → L) (hle : ∀ x, f x ≤ x) (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hidem : ∀ x, f (f x) = f x) :
    ((⟨f, hle, hinf, hidem⟩ : MeetInteriorOperator L) : L → L) = f := rfl

/-- Two meet-preserving interior operators are equal if they agree pointwise. -/
@[ext]
theorem ext {i₁ i₂ : MeetInteriorOperator L} (h : ∀ x, i₁ x = i₂ x) : i₁ = i₂ := by
  cases i₁; cases i₂; congr; exact funext h

/-- Contractivity of a meet-preserving interior operator: `i x ≤ x` for every `x : L`. -/
theorem apply_le (i : MeetInteriorOperator L) (x : L) : i x ≤ x := i.apply_le' x

/-- Binary meet preservation of a meet-preserving interior operator: `i (x ⊓ y) = i x ⊓ i y`. -/
@[simp, grind =]
theorem map_inf (i : MeetInteriorOperator L) (x y : L) : i (x ⊓ y) = i x ⊓ i y := i.map_inf' x y

/-- Idempotency of a meet-preserving interior operator: `i (i x) = i x`. -/
@[simp, grind =]
theorem idempotent (i : MeetInteriorOperator L) (x : L) : i (i x) = i x := i.idempotent' x

/-- Every meet-preserving interior operator on a meet-semilattice is monotone: if `x ≤ y`, then
`x ⊓ y = x`, so `i x ⊓ i y = i (x ⊓ y) = i x`, giving `i x ≤ i y`. -/
@[gcongr, mono]
theorem mono (i : MeetInteriorOperator L) : Monotone i := by
  intro x y hxy
  exact inf_eq_left.mp (by rw [← i.map_inf, inf_eq_left.mpr hxy])

/-- For a meet-preserving interior operator `i`, `i x ≤ y` holds if and only if `i x ≤ i y`. -/
theorem apply_le_iff (i : MeetInteriorOperator L) {x y : L} : i x ≤ y ↔ i x ≤ i y :=
  ⟨fun h ↦ i.idempotent x ▸ i.mono h, (i.apply_le y).trans'⟩

/-- The identity meet-preserving interior operator `x ↦ x` on a meet-semilattice `L`. -/
@[expose]
def id : MeetInteriorOperator L where
  toFun x := x
  apply_le' _ := le_rfl
  map_inf' _ _ := rfl
  idempotent' _ := rfl

@[simp, grind =]
theorem id_apply (x : L) : (id : MeetInteriorOperator L) x = x := rfl

/-- Default `Inhabited` instance on `MeetInteriorOperator L` given by `MeetInteriorOperator.id`. -/
instance instInhabited : Inhabited (MeetInteriorOperator L) := ⟨id⟩

/-- The principal meet-translation interior operator `x ↦ x ⊓ b` on a meet-semilattice `L`. -/
@[expose]
def infRight (b : L) : MeetInteriorOperator L where
  toFun x := x ⊓ b
  apply_le' _ := inf_le_left
  map_inf' x y := (congrArg ((x ⊓ y) ⊓ ·) (inf_idem b).symm).trans (inf_inf_inf_comm x y b b)
  idempotent' x := by rw [inf_assoc, inf_idem]

@[simp, grind =]
theorem infRight_apply (b x : L) : infRight b x = x ⊓ b := rfl

end SemilatticeInf

section OrderBot

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

@[simp, grind =]
theorem map_bot (i : MeetInteriorOperator L) : i ⊥ = ⊥ := (i.apply_le ⊥).antisymm bot_le

end OrderBot

section OrderTop

variable {L : Type*} [SemilatticeInf L] [OrderTop L]

@[simp]
theorem infRight_top : infRight (⊤ : L) = id := by ext x; exact inf_top_eq x

end OrderTop

end MeetInteriorOperator

/-! ### Order duality between join-closure and meet-interior operators -/

/-- Viewing a join-preserving closure operator `c` on a join-semilattice `L` in the dual order
`Lᵒᵈ` yields a meet-preserving interior operator on `Lᵒᵈ`. -/
@[expose]
def JoinClosureOperator.dual {L : Type*} [SemilatticeSup L] (c : JoinClosureOperator L) :
    MeetInteriorOperator Lᵒᵈ where
  toFun x := OrderDual.toDual (c (OrderDual.ofDual x))
  apply_le' x := c.le_apply (OrderDual.ofDual x)
  map_inf' x y := by rw [ofDual_inf, c.map_sup, toDual_sup]
  idempotent' x := by rw [OrderDual.ofDual_toDual, c.idempotent]

@[simp, grind =]
theorem JoinClosureOperator.dual_apply {L : Type*} [SemilatticeSup L] (c : JoinClosureOperator L)
    (x : Lᵒᵈ) : c.dual x = OrderDual.toDual (c (OrderDual.ofDual x)) := rfl

@[simp, grind =]
theorem JoinClosureOperator.ofDual_dual_apply {L : Type*} [SemilatticeSup L]
    (c : JoinClosureOperator L) (x : L) :
    OrderDual.ofDual (c.dual (OrderDual.toDual x)) = c x := rfl

/-- Viewing a meet-preserving interior operator `i` on a meet-semilattice `L` in the dual order
`Lᵒᵈ` yields a join-preserving closure operator on `Lᵒᵈ`. -/
@[expose]
def MeetInteriorOperator.dual {L : Type*} [SemilatticeInf L] (i : MeetInteriorOperator L) :
    JoinClosureOperator Lᵒᵈ where
  toFun x := OrderDual.toDual (i (OrderDual.ofDual x))
  le_apply' x := i.apply_le (OrderDual.ofDual x)
  map_sup' x y := by rw [ofDual_sup, i.map_inf, toDual_inf]
  idempotent' x := by rw [OrderDual.ofDual_toDual, i.idempotent]

@[simp, grind =]
theorem MeetInteriorOperator.dual_apply {L : Type*} [SemilatticeInf L] (i : MeetInteriorOperator L)
    (x : Lᵒᵈ) : i.dual x = OrderDual.toDual (i (OrderDual.ofDual x)) := rfl

@[simp, grind =]
theorem MeetInteriorOperator.ofDual_dual_apply {L : Type*} [SemilatticeInf L]
    (i : MeetInteriorOperator L) (x : L) :
    OrderDual.ofDual (i.dual (OrderDual.toDual x)) = i x := rfl

/-- Order-duality equivalence between join-preserving closure operators on a join-semilattice `L`
and meet-preserving interior operators on the dual meet-semilattice `Lᵒᵈ`. -/
@[expose]
def JoinClosureOperator.dualEquiv {L : Type*} [SemilatticeSup L] :
    JoinClosureOperator L ≃ MeetInteriorOperator Lᵒᵈ where
  toFun := JoinClosureOperator.dual
  invFun := MeetInteriorOperator.dual
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

@[simp, grind =]
theorem JoinClosureOperator.dualEquiv_apply {L : Type*} [SemilatticeSup L]
    (c : JoinClosureOperator L) : JoinClosureOperator.dualEquiv c = c.dual := rfl

@[simp, grind =]
theorem JoinClosureOperator.dualEquiv_symm_apply {L : Type*} [SemilatticeSup L]
    (i : MeetInteriorOperator Lᵒᵈ) : JoinClosureOperator.dualEquiv.symm i = i.dual := rfl

/-- Order-duality equivalence between meet-preserving interior operators on a meet-semilattice `L`
and join-preserving closure operators on the dual join-semilattice `Lᵒᵈ`. -/
@[expose]
def MeetInteriorOperator.dualEquiv {L : Type*} [SemilatticeInf L] :
    MeetInteriorOperator L ≃ JoinClosureOperator Lᵒᵈ where
  toFun := MeetInteriorOperator.dual
  invFun := JoinClosureOperator.dual
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

@[simp, grind =]
theorem MeetInteriorOperator.dualEquiv_apply {L : Type*} [SemilatticeInf L]
    (i : MeetInteriorOperator L) : MeetInteriorOperator.dualEquiv i = i.dual := rfl

@[simp, grind =]
theorem MeetInteriorOperator.dualEquiv_symm_apply {L : Type*} [SemilatticeInf L]
    (c : JoinClosureOperator Lᵒᵈ) : MeetInteriorOperator.dualEquiv.symm c = c.dual := rfl

@[simp]
theorem JoinClosureOperator.dual_id {L : Type*} [SemilatticeSup L] :
    (JoinClosureOperator.id : JoinClosureOperator L).dual = MeetInteriorOperator.id := by
  ext x; rfl

@[simp]
theorem MeetInteriorOperator.dual_id {L : Type*} [SemilatticeInf L] :
    (MeetInteriorOperator.id : MeetInteriorOperator L).dual = JoinClosureOperator.id := by
  ext x; rfl

@[simp]
theorem JoinClosureOperator.dual_supRight {L : Type*} [SemilatticeSup L] (a : L) :
    (JoinClosureOperator.supRight a).dual =
      MeetInteriorOperator.infRight (OrderDual.toDual a) := by ext x; rfl

@[simp]
theorem MeetInteriorOperator.dual_infRight {L : Type*} [SemilatticeInf L] (b : L) :
    (MeetInteriorOperator.infRight b).dual =
      JoinClosureOperator.supRight (OrderDual.toDual b) := by ext x; rfl

/-! ### Non-vacuity witnesses on a non-linear bounded lattice -/

/-- Non-vacuity witness for `JoinClosureOperator` on the non-linear four-element bounded lattice
`Bool × Bool`: `JoinClosureOperator.supRight (true, false)` is strictly non-identity and non-top,
mapping `(false, false)` to `(true, false)` while fixing `(true, false)`. -/
private theorem exists_joinClosureOperator_bool_prod_witness :
    ∃ c : JoinClosureOperator (Bool × Bool),
      c (false, false) = (true, false) ∧ c (false, true) = (true, true) ∧
      c ≠ JoinClosureOperator.id ∧ ∃ x : Bool × Bool, c x ≠ ⊤ := by
  refine ⟨JoinClosureOperator.supRight (true, false), rfl, rfl, fun h ↦ ?_,
    ⟨(false, false), by decide⟩⟩
  exact absurd (congrArg (fun k : JoinClosureOperator (Bool × Bool) ↦ k (false, false)) h)
    (by decide)

/-- Non-vacuity witness for `MeetInteriorOperator` on the non-linear four-element bounded lattice
`Bool × Bool`: `MeetInteriorOperator.infRight (true, false)` is strictly non-identity and
non-bottom, mapping `(true, true)` to `(true, false)` while fixing `(true, false)`. -/
private theorem exists_meetInteriorOperator_bool_prod_witness :
    ∃ i : MeetInteriorOperator (Bool × Bool),
      i (true, true) = (true, false) ∧ i (false, true) = (false, false) ∧
      i ≠ MeetInteriorOperator.id ∧ ∃ x : Bool × Bool, i x ≠ ⊥ := by
  refine ⟨MeetInteriorOperator.infRight (true, false), rfl, rfl, fun h ↦ ?_,
    ⟨(true, true), by decide⟩⟩
  exact absurd (congrArg (fun k : MeetInteriorOperator (Bool × Bool) ↦ k (true, true)) h)
    (by decide)

/-! ### Ji's partition criterion for associativity of commutative binary operations -/

section PartitionAssociativity

/-- Helper: given a commutative binary operation `H` and the middle-associative triple identities
`H a (H b c) = H (H a b) c` and `H (H a b) c = H b (H a c)` for a strictly ordered triple, derive
all remaining permutations of `H u (H v w) = H (H u v) w` on `{a, b, c}`. -/
private lemma assoc_triple_perms {S : Type*} {H : S → S → S}
    (hcomm : ∀ x y, H x y = H y x) {a b c : S}
    (h1 : H a (H b c) = H (H a b) c) (h2 : H (H a b) c = H b (H a c)) :
    H a (H c b) = H (H a c) b ∧ H b (H a c) = H (H b a) c ∧
    H b (H c a) = H (H b c) a ∧ H c (H a b) = H (H c a) b ∧
    H c (H b a) = H (H c b) a := by
  have habc : H a (H b c) = H b (H a c) := h1.trans h2
  refine ⟨by rw [hcomm c b, habc, hcomm b (H a c)], by rw [← h2, hcomm a b],
    by rw [hcomm c a, ← habc, hcomm a (H b c)],
    by rw [hcomm c (H a b), h2, hcomm b (H a c), hcomm a c],
    by rw [hcomm b a, hcomm c (H a b), ← h1, hcomm a (H b c), hcomm b c]⟩

/-- Helper: from `H a₁ (H a₂ b) = H (H a₁ a₂) b` and `H a₂ (H a₁ b) = H (H a₂ a₁) b` under
commutativity of `H`, derive `H a₁ (H b a₂) = H (H a₁ b) a₂` and `H b (H a₁ a₂) = H (H b a₁) a₂`. -/
private lemma assoc_pair_left_perms {S : Type*} {H : S → S → S}
    (hcomm : ∀ x y, H x y = H y x) {a₁ a₂ b : S}
    (h_aab : H a₁ (H a₂ b) = H (H a₁ a₂) b) (h_baa : H a₂ (H a₁ b) = H (H a₂ a₁) b) :
    H a₁ (H b a₂) = H (H a₁ b) a₂ ∧ H b (H a₁ a₂) = H (H b a₁) a₂ := by
  have key : H (H a₁ a₂) b = H (H a₁ b) a₂ := by rw [hcomm a₁ a₂, ← h_baa, hcomm a₂ (H a₁ b)]
  exact ⟨by rw [hcomm b a₂, h_aab, key], by rw [hcomm b (H a₁ a₂), key, hcomm a₁ b]⟩

/-- Helper: from `H a (H b₁ b₂) = H (H a b₁) b₂` and `H a (H b₂ b₁) = H (H a b₂) b₁` under
commutativity of `H`, derive `H b₁ (H a b₂) = H (H b₁ a) b₂` and `H b₁ (H b₂ a) = H (H b₁ b₂) a`. -/
private lemma assoc_pair_right_perms {S : Type*} {H : S → S → S}
    (hcomm : ∀ x y, H x y = H y x) {a b₁ b₂ : S}
    (h_abb : H a (H b₁ b₂) = H (H a b₁) b₂) (h_swap : H a (H b₂ b₁) = H (H a b₂) b₁) :
    H b₁ (H a b₂) = H (H b₁ a) b₂ ∧ H b₁ (H b₂ a) = H (H b₁ b₂) a := by
  have key : H (H a b₂) b₁ = H a (H b₁ b₂) := by rw [← h_swap, hcomm b₂ b₁]
  exact ⟨by rw [hcomm b₁ (H a b₂), key, h_abb, hcomm a b₁],
    by rw [hcomm b₁ (H b₂ a), hcomm b₂ a, key, hcomm a (H b₁ b₂)]⟩

/-- **Ji's Partition Criterion for Associativity** (Ji 2021, generalized to an arbitrary linearly
ordered index type `ι`): for any family of subsets `A : ι → Set S` and any commutative binary
operation `H : S → S → S`, `H` is associative on `⋃ i, A i` if and only if:
1. for all `i < j < k` and `x ∈ A i`, `y ∈ A j`, `z ∈ A k`,
   `H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)`;
2. for all `i < j` and `x ∈ A i`, `y ∈ A i`, `z ∈ A j`, `H x (H y z) = H (H x y) z`;
3. for all `i < j` and `x ∈ A i`, `y ∈ A j`, `z ∈ A j`, `H x (H y z) = H (H x y) z`;
4. for all `i` and `x, y, z ∈ A i`, `H x (H y z) = H (H x y) z`. -/
theorem associative_on_iUnion_iff_of_comm {S ι : Type*} [LinearOrder ι] (A : ι → Set S)
    {H : S → S → S} (hcomm : ∀ x y, H x y = H y x) :
    (∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, ∀ z ∈ ⋃ i, A i, H x (H y z) = H (H x y) z) ↔
      (∀ ⦃i j k : ι⦄, i < j → j < k → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k,
        H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)) ∧
      (∀ ⦃i j : ι⦄, i < j → ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A j, H x (H y z) = H (H x y) z) ∧
      (∀ ⦃i j : ι⦄, i < j → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A j, H x (H y z) = H (H x y) z) ∧
      (∀ i : ι, ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A i, H x (H y z) = H (H x y) z) := by
  constructor
  · intro hassoc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j k _ _ x hx y hy z hz
      have hxu : x ∈ ⋃ m, A m := Set.mem_iUnion.mpr ⟨i, hx⟩
      have hyu : y ∈ ⋃ m, A m := Set.mem_iUnion.mpr ⟨j, hy⟩
      have hzu : z ∈ ⋃ m, A m := Set.mem_iUnion.mpr ⟨k, hz⟩
      exact ⟨hassoc x hxu y hyu z hzu, by rw [hcomm x y, hassoc y hyu x hxu z hzu]⟩
    · intro i j _ x hx y hy z hz
      exact hassoc x (Set.mem_iUnion.mpr ⟨i, hx⟩) y (Set.mem_iUnion.mpr ⟨i, hy⟩)
        z (Set.mem_iUnion.mpr ⟨j, hz⟩)
    · intro i j _ x hx y hy z hz
      exact hassoc x (Set.mem_iUnion.mpr ⟨i, hx⟩) y (Set.mem_iUnion.mpr ⟨j, hy⟩)
        z (Set.mem_iUnion.mpr ⟨j, hz⟩)
    · intro i x hx y hy z hz
      exact hassoc x (Set.mem_iUnion.mpr ⟨i, hx⟩) y (Set.mem_iUnion.mpr ⟨i, hy⟩)
        z (Set.mem_iUnion.mpr ⟨i, hz⟩)
  · rintro ⟨h3, h2l, h2r, h1⟩ x hx y hy z hz
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
    rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact (h3 hij hjk x hxi y hyj z hzk).1
      · exact h2r hij x hxi y hyj z hzk
      · rcases lt_trichotomy i k with hik | rfl | hki
        · obtain ⟨h_xzy1, h_xzy2⟩ := h3 hik hkj x hxi z hzk y hyj
          exact (assoc_triple_perms hcomm h_xzy1 h_xzy2).1
        · exact (assoc_pair_left_perms hcomm (h2l hij x hxi z hzk y hyj)
            (h2l hij z hzk x hxi y hyj)).1
        · obtain ⟨h_zxy1, h_zxy2⟩ := h3 hki hij z hzk x hxi y hyj
          exact (assoc_triple_perms hcomm h_zxy1 h_zxy2).2.2.1
    · rcases lt_trichotomy i k with hik | rfl | hki
      · exact h2l hik x hxi y hyj z hzk
      · exact h1 i x hxi y hyj z hzk
      · exact (assoc_pair_right_perms hcomm (h2r hki z hzk x hxi y hyj)
          (h2r hki z hzk y hyj x hxi)).2
    · rcases lt_trichotomy i k with hik | rfl | hki
      · obtain ⟨h_yxz1, h_yxz2⟩ := h3 hji hik y hyj x hxi z hzk
        exact (assoc_triple_perms hcomm h_yxz1 h_yxz2).2.1
      · exact (assoc_pair_right_perms hcomm (h2r hji y hyj x hxi z hzk)
          (h2r hji y hyj z hzk x hxi)).1
      · rcases lt_trichotomy j k with hjk | rfl | hkj
        · obtain ⟨h_yzx1, h_yzx2⟩ := h3 hjk hki y hyj z hzk x hxi
          exact (assoc_triple_perms hcomm h_yzx1 h_yzx2).2.2.2.1
        · exact (assoc_pair_left_perms hcomm (h2l hji y hyj z hzk x hxi)
            (h2l hji z hzk y hyj x hxi)).2
        · obtain ⟨h_zyx1, h_zyx2⟩ := h3 hkj hji z hzk y hyj x hxi
          exact (assoc_triple_perms hcomm h_zyx1 h_zyx2).2.2.2.2

/-- Finite-family specialization of Ji's partition criterion (`ι = Fin n`): a commutative binary
operation `H : S → S → S` is associative on `⋃ i : Fin n, A i` if and only if the four strictly
ordered `Fin n` index-pattern conditions hold. -/
theorem associative_on_iUnion_fin_iff_of_comm {S : Type*} {n : ℕ} (A : Fin n → Set S)
    {H : S → S → S} (hcomm : ∀ x y, H x y = H y x) :
    (∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, ∀ z ∈ ⋃ i, A i, H x (H y z) = H (H x y) z) ↔
      (∀ ⦃i j k : Fin n⦄, i < j → j < k → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k,
        H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)) ∧
      (∀ ⦃i j : Fin n⦄, i < j → ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A j, H x (H y z) = H (H x y) z) ∧
      (∀ ⦃i j : Fin n⦄, i < j → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A j, H x (H y z) = H (H x y) z) ∧
      (∀ i : Fin n, ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A i, H x (H y z) = H (H x y) z) :=
  associative_on_iUnion_iff_of_comm A hcomm

/-- Global-cover specialization of Ji's partition criterion: when `⋃ i, A i = Set.univ`, a
commutative binary operation `H : S → S → S` is globally associative (`∀ x y z, H x (H y z) =
H (H x y) z`) if and only if the four strictly ordered index-pattern conditions hold across the
cover `A`. -/
theorem associative_iff_of_comm_of_iUnion_eq_univ {S ι : Type*} [LinearOrder ι] (A : ι → Set S)
    (hcov : (⋃ i, A i) = Set.univ) {H : S → S → S} (hcomm : ∀ x y, H x y = H y x) :
    (∀ x y z : S, H x (H y z) = H (H x y) z) ↔
      (∀ ⦃i j k : ι⦄, i < j → j < k → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k,
        H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)) ∧
      (∀ ⦃i j : ι⦄, i < j → ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A j, H x (H y z) = H (H x y) z) ∧
      (∀ ⦃i j : ι⦄, i < j → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A j, H x (H y z) = H (H x y) z) ∧
      (∀ i : ι, ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A i, H x (H y z) = H (H x y) z) := by
  rw [← associative_on_iUnion_iff_of_comm A hcomm, hcov]
  simp

end PartitionAssociativity

end PaperLib.Lattice
