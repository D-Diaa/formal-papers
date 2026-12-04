module

public import PaperLib.Order.Interval.TimestampOrder
public import PaperLib.Computability.Distributed.Span
public import PaperLib.Computability.Distributed.StackSpec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Timestamped Concurrent Stacks: Data Structures, Interval Stamping, and Invariants

Foundational data structures, non-atomic interval-timestamp generation specification, execution
span/timestamp/elimination abstractions, visibility and separability relations, interval-order
extension, and structural/key invariants for timestamped concurrent LIFO stacks:

1. **Timestamp aliases and pool nodes**: `AtomicStamp`, `IntervalStamp`, `TSNode`, and
   `TSNode.sentinel`.
2. **Non-atomic interval timestamp generation**: `NewStampCall`, proving strict interval ordering
   between sequential calls (`NewStampCall.result_lt_of_precedes`) and exhibiting overlapping
   calls returning equal singleton intervals (`NewStampCall.exists_overlapping_equal`).
3. **Timestamped stack event data and relations**: `TSStackTrace`, `absStampOf`, `elimPair`,
   `elimSet`, `PopTotal`, `misses`, `baseVis`, `baseSep`, `takenBefore`, and `intervalOrderExt`.
4. **Invariants and non-vacuity**: `TSStackStructuralInvariants`, `TSStackKeyInvariants`,
   `TSStackInvariants`, derived span-precedence lemmas, and `exists_tsStackInvariants_witness`.

All results are proved under standard Lean axioms.
-/

public section

namespace Distributed.Stack

universe u u₁ u₂ u₃ u₄ u₅

/-! ### Concrete timestamp aliases and pool node record -/

/-- Extended natural-number timestamps with bottom and top sentinels for atomic timestamping. -/
abbrev AtomicStamp := Order.ExtendedStamp ℕ

/-- Extended closed-interval timestamps over `ℕ` with bottom and top sentinels for non-atomic
interval timestamping. -/
abbrev IntervalStamp := Order.ExtendedStamp (Order.IntervalTimestamp ℕ)

/-- A node stored in a thread-local pool of a timestamped concurrent stack. -/
@[ext]
structure TSNode (Addr : Type u₁) (Val : Type u₂) (Stamp : Type u₃) (Id : Type u₄) where
  /-- Payload stored in the node (`none` for sentinel nodes). -/
  val : Option Val
  /-- Timestamp attached to the node. -/
  stamp : Stamp
  /-- Pointer to the next node in the pool's linked list. -/
  next : Addr
  /-- Flag indicating whether the node has already been removed by a pop. -/
  taken : Bool
  /-- Unique logical identifier distinguishing this node instance. -/
  id : Id

section TSNodeSentinel

variable {Addr : Type u₁} {Val : Type u₂} {Stamp : Type u₃} {Id : Type u₄}

/-- Construct a self-looping, already-taken sentinel node carrying no payload, timestamp
`topStamp`, and identifier `sentinelId`. -/
def TSNode.sentinel (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    TSNode Addr Val Stamp Id where
  val := none
  stamp := topStamp
  next := self
  taken := true
  id := sentinelId

/-- Definitional unfolding of `TSNode.sentinel`. -/
theorem TSNode.sentinel_def (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    (TSNode.sentinel self topStamp sentinelId : TSNode Addr Val Stamp Id) =
      ⟨none, topStamp, self, true, sentinelId⟩ := by rfl

/-- A sentinel node stores no payload value. -/
@[simp]
theorem TSNode.sentinel_val (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    (TSNode.sentinel (Val := Val) self topStamp sentinelId).val = none := by rfl

/-- The timestamp of a sentinel node is its given `topStamp`. -/
@[simp]
theorem TSNode.sentinel_stamp (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    (TSNode.sentinel (Val := Val) self topStamp sentinelId).stamp = topStamp := by rfl

/-- The `next` pointer of a sentinel node points to itself. -/
@[simp]
theorem TSNode.sentinel_next (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    (TSNode.sentinel (Val := Val) self topStamp sentinelId).next = self := by rfl

/-- A sentinel node is marked as taken. -/
@[simp]
theorem TSNode.sentinel_taken (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    (TSNode.sentinel (Val := Val) self topStamp sentinelId).taken = true := by rfl

/-- The logical identifier of a sentinel node is `sentinelId`. -/
@[simp]
theorem TSNode.sentinel_id (self : Addr) (topStamp : Stamp) (sentinelId : Id) :
    (TSNode.sentinel (Val := Val) self topStamp sentinelId).id = sentinelId := by rfl

end TSNodeSentinel

/-! ### Non-atomic interval timestamp generation -/

/-- Specification of a non-atomic two-read interval-timestamp acquisition call over a shared
natural-number counter `counter : Time → ℕ`. -/
structure NewStampCall {Time : Type u₁} [Preorder Time] (counter : Time → ℕ) where
  /-- Time of the first counter read. -/
  tRead₁ : Time
  /-- Time of the second counter read. -/
  tRead₂ : Time
  /-- Completion time of the call. -/
  tEnd : Time
  /-- The first counter read precedes or coincides with the second read. -/
  read₁_le_read₂ : tRead₁ ≤ tRead₂
  /-- The second counter read precedes or coincides with call completion. -/
  read₂_le_end : tRead₂ ≤ tEnd
  /-- Closed interval timestamp returned by the call. -/
  result : Order.IntervalTimestamp ℕ
  /-- Outcome of the three execution branches: counter advanced between reads, compare-and-swap
  succeeded, or compare-and-swap failed against a concurrent increment. -/
  branch_ok :
    (counter tRead₁ < counter tRead₂ ∧ tEnd = tRead₂ ∧
      result.lo = counter tRead₁ ∧ result.hi = counter tRead₂ - 1) ∨
    (counter tRead₁ = counter tRead₂ ∧ counter tRead₁ + 1 ≤ counter tEnd ∧
      result.lo = counter tRead₁ ∧ result.hi = counter tRead₁) ∨
    (counter tRead₁ = counter tRead₂ ∧ counter tRead₁ < counter tEnd ∧
      result.lo = counter tRead₁ ∧ result.hi = counter tEnd - 1)

namespace NewStampCall

variable {Time : Type u₁} [Preorder Time] {counter : Time → ℕ}

/-- In every branch, the lower endpoint of the returned interval equals `counter c.tRead₁`. -/
theorem lo_eq_counter_read₁ (c : NewStampCall counter) :
    c.result.lo = counter c.tRead₁ := by
  rcases c.branch_ok with ⟨_, _, hlo, _⟩ | ⟨_, _, hlo, _⟩ | ⟨_, _, hlo, _⟩ <;> exact hlo

/-- In every branch, the upper endpoint of the returned interval is strictly less than
`counter c.tEnd`. -/
theorem hi_lt_counter_end (c : NewStampCall counter) :
    c.result.hi < counter c.tEnd := by
  rcases c.branch_ok with ⟨hlt, hend, _, hhi⟩ | ⟨_, hle, _, hhi⟩ | ⟨_, hlt, _, hhi⟩
  · rw [hend, hhi]; omega
  · rw [hhi]; omega
  · rw [hhi]; omega

/-- If `counter` is monotone and call `c₁` completes no later than `c₂`'s first read, then
`c₁.result < c₂.result`. -/
theorem result_lt_of_precedes (hmono : Monotone counter) {c₁ c₂ : NewStampCall counter}
    (hprec : c₁.tEnd ≤ c₂.tRead₁) : c₁.result < c₂.result := by
  rw [Order.IntervalTimestamp.lt_iff_hi_lt, c₂.lo_eq_counter_read₁]
  exact lt_of_lt_of_le c₁.hi_lt_counter_end (hmono hprec)

/-- Two overlapping `NewStampCall` executions over a step counter can both return the singleton
interval `[0, 0]`. -/
theorem exists_overlapping_equal :
    let counter : ℕ → ℕ := fun t => if t < 2 then 0 else 1
    ∃ c₁ c₂ : NewStampCall counter,
      c₁.tRead₁ < c₂.tEnd ∧ c₂.tRead₁ < c₁.tEnd ∧
      c₁.result = ⟨0, 0, le_rfl⟩ ∧ c₂.result = ⟨0, 0, le_rfl⟩ := by
  intro counter
  let c₁ : NewStampCall counter :=
    { tRead₁ := 0, tRead₂ := 1, tEnd := 2
      read₁_le_read₂ := by decide, read₂_le_end := by decide
      result := ⟨0, 0, le_rfl⟩
      branch_ok := Or.inr (Or.inl ⟨rfl, by decide, rfl, rfl⟩) }
  let c₂ : NewStampCall counter :=
    { tRead₁ := 1, tRead₂ := 1, tEnd := 3
      read₁_le_read₂ := le_rfl, read₂_le_end := by decide
      result := ⟨0, 0, le_rfl⟩
      branch_ok := Or.inr (Or.inl ⟨rfl, by decide, rfl, rfl⟩) }
  exact ⟨c₁, c₂, by decide, by decide, rfl, rfl⟩

end NewStampCall

/-! ### Timestamped stack event data and derived relations -/

/-- Auxiliary execution metadata attaching optional spans, node identifiers, timestamps, and
span-determined outputs to events of a concurrent stack history `H`. -/
structure TSStackTrace {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (clock : RepClock Rep)
    (Id : Type u₄) (τ : Type u₅) where
  /-- Optional execution span assigned to each event. -/
  spanOf : Ev → Option (Span Rep)
  /-- Optional logical pool-node identifier associated with each event. -/
  nodeId : Ev → Option Id
  /-- Optional raw timestamp value associated with each event. -/
  stampOf : Ev → Option τ
  /-- Optional stack output determined by the event's span. -/
  spanOut : Ev → Option (StackOut Val)

namespace TSStackTrace

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅}

/-- Abstract ID-tagged timestamp assigned to event `e`, defined when both `nodeId e` and
`stampOf e` are present. -/
def absStampOf (d : TSStackTrace H clock Id τ) (e : Ev) :
    Option (Order.AbstractTimestamp Id τ) :=
  match d.nodeId e, d.stampOf e with
  | some i, some t => some ⟨i, t⟩
  | _, _ => none

/-- Definitional unfolding of `TSStackTrace.absStampOf`. -/
theorem absStampOf_def (d : TSStackTrace H clock Id τ) (e : Ev) :
    d.absStampOf e =
      match d.nodeId e, d.stampOf e with
      | some i, some t => some ⟨i, t⟩
      | _, _ => none := by rfl

/-- `absStampOf` equals `some a` iff `nodeId` equals `some a.id` and `stampOf` equals
`some a.stamp`. -/
@[simp]
theorem absStampOf_eq_some_iff (d : TSStackTrace H clock Id τ) (e : Ev)
    (a : Order.AbstractTimestamp Id τ) :
    d.absStampOf e = some a ↔ d.nodeId e = some a.id ∧ d.stampOf e = some a.stamp := by
  rw [absStampOf_def]
  cases h1 : d.nodeId e with
  | none => simp
  | some i =>
    cases h2 : d.stampOf e with
    | none => simp
    | some t => cases a; simp

/-- `absStampOf` is defined iff both `nodeId` and `stampOf` are defined. -/
@[simp]
theorem absStampOf_isSome_iff (d : TSStackTrace H clock Id τ) (e : Ev) :
    (d.absStampOf e).isSome ↔ (d.nodeId e).isSome ∧ (d.stampOf e).isSome := by
  rw [absStampOf_def]
  cases h1 : d.nodeId e <;> cases h2 : d.stampOf e <;> simp

/-- A push event `u` and pop event `o` form an elimination pair when they share a defined node
identifier and `u` does not strictly return before `o` starts. -/
def elimPair (d : TSStackTrace H clock Id τ) (u o : Ev) : Prop :=
  isPushEvent H u ∧ isPopEvent H o ∧ EqSome (d.nodeId u) (d.nodeId o) ∧ ¬ H.returnsBefore u o

/-- Definitional unfolding of `TSStackTrace.elimPair`. -/
theorem elimPair_def (d : TSStackTrace H clock Id τ) (u o : Ev) :
    d.elimPair u o =
      (isPushEvent H u ∧ isPopEvent H o ∧ EqSome (d.nodeId u) (d.nodeId o) ∧
        ¬ H.returnsBefore u o) := by rfl

/-- Pointwise characterization of `TSStackTrace.elimPair`. -/
@[simp]
theorem elimPair_iff (d : TSStackTrace H clock Id τ) (u o : Ev) :
    d.elimPair u o ↔
      isPushEvent H u ∧ isPopEvent H o ∧ EqSome (d.nodeId u) (d.nodeId o) ∧
        ¬ H.returnsBefore u o := Iff.rfl

/-- The set of events participating in some elimination pair (as either push or pop). -/
def elimSet (d : TSStackTrace H clock Id τ) : Set Ev :=
  { x | ∃ y, d.elimPair x y ∨ d.elimPair y x }

/-- Definitional unfolding of `TSStackTrace.elimSet`. -/
theorem elimSet_def (d : TSStackTrace H clock Id τ) :
    d.elimSet = { x | ∃ y, d.elimPair x y ∨ d.elimPair y x } := by rfl

/-- Membership characterization for `TSStackTrace.elimSet`. -/
@[simp]
theorem mem_elimSet_iff (d : TSStackTrace H clock Id τ) (x : Ev) :
    x ∈ d.elimSet ↔ ∃ y, d.elimPair x y ∨ d.elimPair y x := Iff.rfl

/-- A non-eliminated push returns strictly before any pop sharing its node identifier. -/
theorem not_mem_elimSet_push_imp (d : TSStackTrace H clock Id τ) {u : Ev}
    (hu : isPushEvent H u) (hnot : u ∉ d.elimSet) :
    ∀ o, isPopEvent H o → EqSome (d.nodeId u) (d.nodeId o) → H.returnsBefore u o := by
  intro o ho hid
  by_contra hrb
  exact hnot ((d.mem_elimSet_iff u).mpr ⟨o, Or.inl ⟨hu, ho, hid, hrb⟩⟩)

/-- Any push sharing a node identifier with a non-eliminated pop returns strictly before it. -/
theorem not_mem_elimSet_pop_imp (d : TSStackTrace H clock Id τ) {o : Ev}
    (ho : isPopEvent H o) (hnot : o ∉ d.elimSet) :
    ∀ u, isPushEvent H u → EqSome (d.nodeId u) (d.nodeId o) → H.returnsBefore u o := by
  intro u hu hid
  by_contra hrb
  exact hnot ((d.mem_elimSet_iff o).mpr ⟨u, Or.inr ⟨hu, ho, hid, hrb⟩⟩)

/-- Pop totality for a strict timestamp relation `R`: whenever two non-eliminated pushes have
abstract timestamps and at least one matches a non-eliminated pop, their abstract timestamps are
comparable or equal under `R`. -/
def PopTotal (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) : Prop :=
  ∀ u₁ u₂ o, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → o ∉ d.elimSet →
    isPushEvent H u₁ → isPushEvent H u₂ → isPopEvent H o →
    (EqSome (d.absStampOf u₁) (d.absStampOf o) ∨ EqSome (d.absStampOf u₂) (d.absStampOf o)) →
    ∀ t₁ t₂, d.absStampOf u₁ = some t₁ → d.absStampOf u₂ = some t₂ →
      R t₁ t₂ ∨ R t₂ t₁ ∨ t₁ = t₂

/-- Definitional unfolding of `TSStackTrace.PopTotal`. -/
theorem PopTotal_def (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) :
    d.PopTotal R =
      (∀ u₁ u₂ o, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → o ∉ d.elimSet →
        isPushEvent H u₁ → isPushEvent H u₂ → isPopEvent H o →
        (EqSome (d.absStampOf u₁) (d.absStampOf o) ∨ EqSome (d.absStampOf u₂) (d.absStampOf o)) →
        ∀ t₁ t₂, d.absStampOf u₁ = some t₁ → d.absStampOf u₂ = some t₂ →
          R t₁ t₂ ∨ R t₂ t₁ ∨ t₁ = t₂) := by rfl

/-- Characterization of `TSStackTrace.PopTotal`. -/
theorem PopTotal_iff (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) :
    d.PopTotal R ↔
      ∀ u₁ u₂ o, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → o ∉ d.elimSet →
        isPushEvent H u₁ → isPushEvent H u₂ → isPopEvent H o →
        (EqSome (d.absStampOf u₁) (d.absStampOf o) ∨ EqSome (d.absStampOf u₂) (d.absStampOf o)) →
        ∀ t₁ t₂, d.absStampOf u₁ = some t₁ → d.absStampOf u₂ = some t₂ →
          R t₁ t₂ ∨ R t₂ t₁ ∨ t₁ = t₂ := Iff.rfl

/-- Non-eliminated pop `o` misses non-eliminated push `u` under `R` when `o`'s abstract timestamp
is strictly below `u`'s under `R` and `o`'s span ends strictly before the span of any
non-eliminated pop matching `u`. -/
def misses (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop)
    (o u : Ev) : Prop :=
  o ∉ d.elimSet ∧ u ∉ d.elimSet ∧ isPopEvent H o ∧ isPushEvent H u ∧
  RelSome R (d.absStampOf o) (d.absStampOf u) ∧
  ∀ o', o' ∉ d.elimSet → isPopEvent H o' →
    EqSome (d.absStampOf u) (d.absStampOf o') →
    RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o) (d.spanOf o')

/-- Definitional unfolding of `TSStackTrace.misses`. -/
theorem misses_def (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) (o u : Ev) :
    d.misses R o u =
      (o ∉ d.elimSet ∧ u ∉ d.elimSet ∧ isPopEvent H o ∧ isPushEvent H u ∧
      RelSome R (d.absStampOf o) (d.absStampOf u) ∧
      ∀ o', o' ∉ d.elimSet → isPopEvent H o' → EqSome (d.absStampOf u) (d.absStampOf o') →
        RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o) (d.spanOf o')) := by rfl

/-- Characterization of `TSStackTrace.misses`. -/
theorem misses_iff (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) (o u : Ev) :
    d.misses R o u ↔
      o ∉ d.elimSet ∧ u ∉ d.elimSet ∧ isPopEvent H o ∧ isPushEvent H u ∧
      RelSome R (d.absStampOf o) (d.absStampOf u) ∧
      ∀ o', o' ∉ d.elimSet → isPopEvent H o' → EqSome (d.absStampOf u) (d.absStampOf o') →
        RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o) (d.spanOf o') := Iff.rfl

/-- Base visibility relation on non-eliminated events: push `u` is visible to pop `o` when both
lie outside `elimSet` and share a defined abstract timestamp. -/
def baseVis (d : TSStackTrace H clock Id τ) (u o : Ev) : Prop :=
  u ∉ d.elimSet ∧ o ∉ d.elimSet ∧ isPushEvent H u ∧ isPopEvent H o ∧
  EqSome (d.absStampOf u) (d.absStampOf o)

/-- Definitional unfolding of `TSStackTrace.baseVis`. -/
theorem baseVis_def (d : TSStackTrace H clock Id τ) (u o : Ev) :
    d.baseVis u o =
      (u ∉ d.elimSet ∧ o ∉ d.elimSet ∧ isPushEvent H u ∧ isPopEvent H o ∧
        EqSome (d.absStampOf u) (d.absStampOf o)) := by rfl

/-- Characterization of `TSStackTrace.baseVis`. -/
theorem baseVis_iff (d : TSStackTrace H clock Id τ) (u o : Ev) :
    d.baseVis u o ↔
      u ∉ d.elimSet ∧ o ∉ d.elimSet ∧ isPushEvent H u ∧ isPopEvent H o ∧
        EqSome (d.absStampOf u) (d.absStampOf o) := Iff.rfl

/-- Base separability relation induced by a strict timestamp order `R` on non-eliminated events. -/
def baseSep (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop)
    (x y : Ev) : Prop :=
  x ∉ d.elimSet ∧ y ∉ d.elimSet ∧
  match H.op x, H.op y with
  | .push _, .push _ =>
      RelSome R (d.absStampOf x) (d.absStampOf y)
  | .pop, .push _ =>
      ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
        RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y)
  | .pop, .pop =>
      RelSome R (d.absStampOf y) (d.absStampOf x) ∧
        ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
          RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x)
  | .push _, .pop => False

/-- Definitional unfolding of `TSStackTrace.baseSep`. -/
theorem baseSep_def (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) (x y : Ev) :
    d.baseSep R x y =
      (x ∉ d.elimSet ∧ y ∉ d.elimSet ∧
      match H.op x, H.op y with
      | .push _, .push _ => RelSome R (d.absStampOf x) (d.absStampOf y)
      | .pop, .push _ =>
          ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
            RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y)
      | .pop, .pop =>
          RelSome R (d.absStampOf y) (d.absStampOf x) ∧
            ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
              RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x)
      | .push _, .pop => False) := by rfl

/-- Characterization of `baseSep` between two push events. -/
theorem baseSep_push_push_iff (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop)
    {x y : Ev} (hx : isPushEvent H x) (hy : isPushEvent H y) :
    d.baseSep R x y ↔
      x ∉ d.elimSet ∧ y ∉ d.elimSet ∧ RelSome R (d.absStampOf x) (d.absStampOf y) := by
  rcases (isPushEvent_iff_exists H x).mp hx with ⟨_, hvx⟩
  rcases (isPushEvent_iff_exists H y).mp hy with ⟨_, hvy⟩
  rw [baseSep_def, hvx, hvy]

/-- Characterization of `baseSep` from a pop event to a push event. -/
theorem baseSep_pop_push_iff (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop)
    {x y : Ev} (hx : isPopEvent H x) (hy : isPushEvent H y) :
    d.baseSep R x y ↔
      x ∉ d.elimSet ∧ y ∉ d.elimSet ∧
      ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
        RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y) := by
  rcases (isPushEvent_iff_exists H y).mp hy with ⟨_, hvy⟩
  rw [baseSep_def, (isPopEvent_iff H x).mp hx, hvy]

/-- Characterization of `baseSep` between two pop events. -/
theorem baseSep_pop_pop_iff (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop)
    {x y : Ev} (hx : isPopEvent H x) (hy : isPopEvent H y) :
    d.baseSep R x y ↔
      x ∉ d.elimSet ∧ y ∉ d.elimSet ∧
      RelSome R (d.absStampOf y) (d.absStampOf x) ∧
      ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
        RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x) := by
  rw [baseSep_def, (isPopEvent_iff H x).mp hx, (isPopEvent_iff H y).mp hy]

/-- `baseSep` never relates a push event to a pop event. -/
theorem baseSep_push_pop_iff (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop)
    {x y : Ev} (hx : isPushEvent H x) (hy : isPopEvent H y) :
    d.baseSep R x y ↔ False := by
  rcases (isPushEvent_iff_exists H x).mp hx with ⟨_, hvx⟩
  rw [baseSep_def, hvx, (isPopEvent_iff H y).mp hy]
  simp

/-- The left operand of `baseSep` is never in `elimSet`. -/
theorem baseSep.not_mem_elimSet_left {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev} (h : d.baseSep R x y) : x ∉ d.elimSet := h.1

/-- The right operand of `baseSep` is never in `elimSet`. -/
theorem baseSep.not_mem_elimSet_right {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev} (h : d.baseSep R x y) : y ∉ d.elimSet := h.2.1

/-- Relative removal order on non-eliminated pushes: `u₁` is taken before `u₂` when some
non-eliminated pop `o₁` matches `u₁` and ends strictly before every non-eliminated pop `o₂`
matching `u₂`. -/
def takenBefore (d : TSStackTrace H clock Id τ) (u₁ u₂ : Ev) : Prop :=
  u₁ ∉ d.elimSet ∧ u₂ ∉ d.elimSet ∧ isPushEvent H u₁ ∧ isPushEvent H u₂ ∧
  ∃ o₁, o₁ ∉ d.elimSet ∧ isPopEvent H o₁ ∧ EqSome (d.absStampOf u₁) (d.absStampOf o₁) ∧
  ∀ o₂, o₂ ∉ d.elimSet → isPopEvent H o₂ → EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
    RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂)

/-- Definitional unfolding of `TSStackTrace.takenBefore`. -/
theorem takenBefore_def (d : TSStackTrace H clock Id τ) (u₁ u₂ : Ev) :
    d.takenBefore u₁ u₂ =
      (u₁ ∉ d.elimSet ∧ u₂ ∉ d.elimSet ∧ isPushEvent H u₁ ∧ isPushEvent H u₂ ∧
      ∃ o₁, o₁ ∉ d.elimSet ∧ isPopEvent H o₁ ∧ EqSome (d.absStampOf u₁) (d.absStampOf o₁) ∧
      ∀ o₂, o₂ ∉ d.elimSet → isPopEvent H o₂ → EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
        RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂)) := by rfl

/-- Characterization of `TSStackTrace.takenBefore`. -/
theorem takenBefore_iff (d : TSStackTrace H clock Id τ) (u₁ u₂ : Ev) :
    d.takenBefore u₁ u₂ ↔
      u₁ ∉ d.elimSet ∧ u₂ ∉ d.elimSet ∧ isPushEvent H u₁ ∧ isPushEvent H u₂ ∧
      ∃ o₁, o₁ ∉ d.elimSet ∧ isPopEvent H o₁ ∧ EqSome (d.absStampOf u₁) (d.absStampOf o₁) ∧
      ∀ o₂, o₂ ∉ d.elimSet → isPopEvent H o₂ → EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
        RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) := Iff.rfl

/-- Interval-order extension of `Order.AbstractTimestamp.lt`, refining incomparable abstract
timestamps according to the LIFO removal order `takenBefore`. -/
def intervalOrderExt (d : TSStackTrace H clock Id τ) [LT τ]
    (t₂ t₁ : Order.AbstractTimestamp Id τ) : Prop :=
  t₂.lt t₁ ∨
  ∃ u₁ u₂ a₁ a₂,
    u₁ ∉ d.elimSet ∧ u₂ ∉ d.elimSet ∧ isPushEvent H u₁ ∧ isPushEvent H u₂ ∧
    d.absStampOf u₁ = some a₁ ∧ d.absStampOf u₂ = some a₂ ∧
    d.takenBefore u₁ u₂ ∧ ¬ a₁.lt a₂ ∧ t₂.leRel a₂ ∧ a₁.leRel t₁

/-- Definitional unfolding of `TSStackTrace.intervalOrderExt`. -/
theorem intervalOrderExt_def (d : TSStackTrace H clock Id τ) [LT τ]
    (t₂ t₁ : Order.AbstractTimestamp Id τ) :
    d.intervalOrderExt t₂ t₁ =
      (t₂.lt t₁ ∨
      ∃ u₁ u₂ a₁ a₂,
        u₁ ∉ d.elimSet ∧ u₂ ∉ d.elimSet ∧ isPushEvent H u₁ ∧ isPushEvent H u₂ ∧
        d.absStampOf u₁ = some a₁ ∧ d.absStampOf u₂ = some a₂ ∧
        d.takenBefore u₁ u₂ ∧ ¬ a₁.lt a₂ ∧ t₂.leRel a₂ ∧ a₁.leRel t₁) := by rfl

/-- Characterization of `TSStackTrace.intervalOrderExt`. -/
theorem intervalOrderExt_iff (d : TSStackTrace H clock Id τ) [LT τ]
    (t₂ t₁ : Order.AbstractTimestamp Id τ) :
    d.intervalOrderExt t₂ t₁ ↔
      t₂.lt t₁ ∨
      ∃ u₁ u₂ a₁ a₂,
        u₁ ∉ d.elimSet ∧ u₂ ∉ d.elimSet ∧ isPushEvent H u₁ ∧ isPushEvent H u₂ ∧
        d.absStampOf u₁ = some a₁ ∧ d.absStampOf u₂ = some a₂ ∧
        d.takenBefore u₁ u₂ ∧ ¬ a₁.lt a₂ ∧ t₂.leRel a₂ ∧ a₁.leRel t₁ := Iff.rfl

/-- `intervalOrderExt` extends the strict timestamp relation `Order.AbstractTimestamp.lt`. -/
theorem intervalOrderExt_of_lt (d : TSStackTrace H clock Id τ) [LT τ]
    {t₂ t₁ : Order.AbstractTimestamp Id τ} (h : t₂.lt t₁) :
    d.intervalOrderExt t₂ t₁ := Or.inl h

end TSStackTrace

/-! ### Structural invariants, key invariants, and derived lemmas -/

section Invariants

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅}

/-- Structural invariants linking spans, node identifiers, timestamps, and return outputs in a
timestamped concurrent stack execution. -/
structure TSStackStructuralInvariants (d : TSStackTrace H clock Id τ) : Prop where
  /-- A pop matching a push cannot end its span strictly before the push starts. -/
  pop_not_precedes_push :
    ∀ u o, isPushEvent H u → isPopEvent H o → EqSome (d.nodeId u) (d.nodeId o) →
      ∀ s, d.spanOf o = some s → ¬ clock.time s.endRep < H.startTime u
  /-- Every assigned span is ordered (`startRep ≤ endRep`). -/
  start_le_end_span : ∀ x s, d.spanOf x = some s → s.IsOrdered
  /-- Sequentially ordered matching push and pop spans receive equal timestamps. -/
  timestamps_equal :
    ∀ u o, isPushEvent H u → isPopEvent H o → EqSome (d.nodeId u) (d.nodeId o) →
      RelSome Span.precedes (d.spanOf u) (d.spanOf o) → EqSome (d.stampOf u) (d.stampOf o)
  /-- Every pop with a defined node identifier has an assigned span. -/
  pop_id_implies_span : ∀ o, isPopEvent H o → (d.nodeId o).isSome → (d.spanOf o).isSome
  /-- Every event with a defined timestamp has an assigned span. -/
  stamp_implies_span : ∀ x, (d.stampOf x).isSome → (d.spanOf x).isSome
  /-- Every terminated event has an assigned span and its history output equals `spanOut`. -/
  terminated_implies_span_and_out :
    ∀ x, x ∈ H.terminatedSet → (d.spanOf x).isSome ∧ H.output x = d.spanOut x
  /-- Every event with an assigned span has defined timestamp, node identifier, and span output. -/
  span_implies_all_props :
    ∀ x, (d.spanOf x).isSome →
      (d.stampOf x).isSome ∧ (d.nodeId x).isSome ∧ (d.spanOut x).isSome
  /-- Distinct events receive distinct spans. -/
  span_injective : ∀ x y, EqSome (d.spanOf x) (d.spanOf y) → x = y
  /-- Assigned spans with equal end representatives are equal. -/
  endRep_injective :
    ∀ x y sx sy, d.spanOf x = some sx → d.spanOf y = some sy →
      sx.endRep = sy.endRep → sx = sy
  /-- Distinct push events receive distinct node identifiers. -/
  push_id_injective :
    ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      EqSome (d.nodeId u₁) (d.nodeId u₂) → u₁ = u₂
  /-- Distinct pop events receive distinct node identifiers. -/
  pop_id_injective :
    ∀ o₁ o₂, isPopEvent H o₁ → isPopEvent H o₂ →
      EqSome (d.nodeId o₁) (d.nodeId o₂) → o₁ = o₂
  /-- An event's span starts no earlier than the event's invocation time. -/
  start_le_span_start : ∀ x s, d.spanOf x = some s → H.startTime x ≤ clock.time s.startRep
  /-- An event's span ends no later than the event's completion time. -/
  span_end_le_end :
    ∀ x t s, H.endTime x = some t → d.spanOf x = some s → clock.time s.endRep ≤ t
  /-- Every pop with a defined node identifier takes the value pushed by a matching push. -/
  pop_takes_push :
    ∀ o, isPopEvent H o → (d.nodeId o).isSome →
      ∃ u v, H.op u = .push v ∧ EqSome (d.nodeId u) (d.nodeId o) ∧ d.spanOut o = some (.val v)
  /-- Every push with a defined node identifier has span output `StackOut.unit`. -/
  push_spanOut : ∀ u, isPushEvent H u → (d.nodeId u).isSome → d.spanOut u = some .unit

/-- Key order-theoretic invariants connecting a strict timestamp relation `R` with push spans and
missed pushes in a timestamped concurrent stack execution. -/
structure TSStackKeyInvariants (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) : Prop where
  /-- `R` is irreflexive. -/
  R_irrefl : ∀ t, ¬ R t t
  /-- `R` is transitive. -/
  R_trans : ∀ ⦃t₁ t₂ t₃⦄, R t₁ t₂ → R t₂ t₃ → R t₁ t₃
  /-- `R` satisfies pop totality on `d`. -/
  R_popTotal : d.PopTotal R
  /-- Disjoint push spans induce `R`-ordered abstract timestamps. -/
  disjoint_push :
    ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome R (d.absStampOf u₁) (d.absStampOf u₂)
  /-- Any push missed by a pop starts its span strictly after the pop's span starts. -/
  misses_are_late :
    ∀ o u, d.misses R o u →
      RelSome (fun s₁ s₂ => s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u)

/-- Combined structural and key invariants for a timestamped concurrent stack execution. -/
structure TSStackInvariants (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) : Prop where
  /-- Structural invariants on spans, identifiers, timestamps, and outputs. -/
  structural : TSStackStructuralInvariants d
  /-- Key order-theoretic invariants on `R`, disjoint pushes, and missed pushes. -/
  key : TSStackKeyInvariants d R

end Invariants

namespace TSStackStructuralInvariants

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅}

/-- Under `TSStackStructuralInvariants`, an event has a defined abstract timestamp iff it has a
defined execution span. -/
theorem absStampOf_isSome_iff_spanOf_isSome {d : TSStackTrace H clock Id τ}
    (h : TSStackStructuralInvariants d) (x : Ev) :
    (d.absStampOf x).isSome ↔ (d.spanOf x).isSome := by
  rw [TSStackTrace.absStampOf_isSome_iff]
  constructor
  · rintro ⟨_, hst⟩; exact h.stamp_implies_span x hst
  · intro hsp
    rcases h.span_implies_all_props x hsp with ⟨hst, hid, _⟩
    exact ⟨hid, hst⟩

/-- If event `x` returns strictly before event `y` starts and `y` has an assigned span, then `x`'s
span strictly precedes `y`'s span. -/
theorem span_precedes_of_returnsBefore {d : TSStackTrace H clock Id τ}
    (h : TSStackStructuralInvariants d) {x y : Ev}
    (hrb : H.returnsBefore x y) (hy : (d.spanOf y).isSome) :
    RelSome Span.precedes (d.spanOf x) (d.spanOf y) := by
  rcases (ConcurrentHistory.returnsBefore_iff H x y).mp hrb with ⟨t, hend, hlt⟩
  have hx_term : x ∈ H.terminatedSet := by
    rw [ConcurrentHistory.mem_terminatedSet_iff, hend]; rfl
  rcases Option.isSome_iff_exists.mp (h.terminated_implies_span_and_out x hx_term).1 with ⟨sx, hsx⟩
  rcases Option.isSome_iff_exists.mp hy with ⟨sy, hsy⟩
  refine (RelSome_iff Span.precedes (d.spanOf x) (d.spanOf y)).mpr ⟨sx, sy, hsx, hsy, ?_⟩
  apply Span.precedes_of_time_lt clock
  exact lt_of_le_of_lt (h.span_end_le_end x t sx hend hsx)
    (lt_of_lt_of_le hlt (h.start_le_span_start y sy hsy))

end TSStackStructuralInvariants

/-! ### Non-vacuity witness -/

private def witnessClock : RepClock ℕ := ⟨id, strictMono_id⟩

private def witnessTSHistory {Val : Type u} (v : Val) :
    ConcurrentHistory (Fin 2) (StackOp Val) (StackOut Val) where
  op := ![.push v, .pop]
  startTime := ![0, 2]
  endTime := ![some 1, some 3]
  output := ![some .unit, some (.val v)]
  start_le_end := by
    intro e t ht
    fin_cases e
    · simp
    · simp at ht ⊢; omega
  output_isSome_iff := by intro e; fin_cases e <;> simp

private def witnessTSData {Val : Type u} (v : Val) :
    TSStackTrace (witnessTSHistory v) witnessClock ℕ ℕ where
  spanOf := ![some ⟨0, 1⟩, some ⟨2, 3⟩]
  nodeId := ![some 0, some 0]
  stampOf := ![some 0, some 0]
  spanOut := ![some .unit, some (.val v)]

private theorem witnessTS_isPush_eq_zero {Val : Type u} (v : Val) {e : Fin 2}
    (h : isPushEvent (witnessTSHistory v) e) : e = 0 := by
  fin_cases e
  · rfl
  · rw [isPushEvent_def] at h; exact False.elim (StackOp.isPush_pop h)

private theorem witnessTS_isPop_eq_one {Val : Type u} (v : Val) {e : Fin 2}
    (h : isPopEvent (witnessTSHistory v) e) : e = 1 := by
  fin_cases e
  · rw [isPopEvent_def] at h; exact False.elim (StackOp.isPop_push v h)
  · rfl

private theorem witnessTS_absStampOf {Val : Type u} (v : Val) (e : Fin 2) :
    (witnessTSData v).absStampOf e = some ⟨0, 0⟩ := by
  fin_cases e <;> rw [TSStackTrace.absStampOf_def] <;> rfl

/-- Concrete two-event execution witness (event `0` pushes `v` on span `[0, 1]`, event `1` pops
`val v` on span `[2, 3]`) establishing joint satisfiability of `TSStackInvariants` with
`Order.AbstractTimestamp.lt`. -/
theorem exists_tsStackInvariants_witness {Val : Type u} (v : Val) :
    ∃ (H : ConcurrentHistory (Fin 2) (StackOp Val) (StackOut Val))
      (d : TSStackTrace H ⟨id, strictMono_id⟩ ℕ ℕ),
      TSStackInvariants d Order.AbstractTimestamp.lt := by
  refine ⟨witnessTSHistory v, witnessTSData v, ?_, ?_⟩
  · refine
      { pop_not_precedes_push := ?_, start_le_end_span := ?_, timestamps_equal := ?_
        pop_id_implies_span := ?_, stamp_implies_span := ?_, terminated_implies_span_and_out := ?_
        span_implies_all_props := ?_, span_injective := ?_, endRep_injective := ?_
        push_id_injective := ?_, pop_id_injective := ?_, start_le_span_start := ?_
        span_end_le_end := ?_, pop_takes_push := ?_, push_spanOut := ?_ }
    · intro u o hu ho _ s hs
      have hu0 := witnessTS_isPush_eq_zero v hu; have ho1 := witnessTS_isPop_eq_one v ho
      subst hu0; subst ho1
      have hs' : s = ⟨2, 3⟩ := Option.some.inj hs.symm
      subst hs'; simp [witnessTSHistory]
    · intro x s hs
      fin_cases x <;>
        (have hs' : s = _ := Option.some.inj hs.symm; subst hs'; rw [Span.IsOrdered_iff]; decide)
    · intro u o hu ho _ _
      have hu0 := witnessTS_isPush_eq_zero v hu; have ho1 := witnessTS_isPop_eq_one v ho
      subst hu0; subst ho1; exact (EqSome_some_some 0 0).mpr rfl
    · intro o _ _; fin_cases o <;> rfl
    · intro x _; fin_cases x <;> rfl
    · intro x _; fin_cases x <;> exact ⟨rfl, rfl⟩
    · intro x _; fin_cases x <;> exact ⟨rfl, rfl, rfl⟩
    · intro x y hxy
      rcases (EqSome_iff _ _).mp hxy with ⟨s, hx, hy⟩
      fin_cases x <;> fin_cases y
      · rfl
      · exfalso; exact absurd ((Option.some.inj hx).trans (Option.some.inj hy).symm) (by decide)
      · exfalso; exact absurd ((Option.some.inj hx).trans (Option.some.inj hy).symm) (by decide)
      · rfl
    · intro x y sx sy hx hy hend
      fin_cases x <;> fin_cases y
      · exact (Option.some.inj hx).symm.trans (Option.some.inj hy)
      · have h1 : sx = ⟨0, 1⟩ := Option.some.inj hx.symm
        have h2 : sy = ⟨2, 3⟩ := Option.some.inj hy.symm
        subst h1; subst h2; cases hend
      · have h1 : sx = ⟨2, 3⟩ := Option.some.inj hx.symm
        have h2 : sy = ⟨0, 1⟩ := Option.some.inj hy.symm
        subst h1; subst h2; cases hend
      · exact (Option.some.inj hx).symm.trans (Option.some.inj hy)
    · intro u₁ u₂ hu₁ hu₂ _
      exact (witnessTS_isPush_eq_zero v hu₁).trans (witnessTS_isPush_eq_zero v hu₂).symm
    · intro o₁ o₂ ho₁ ho₂ _
      exact (witnessTS_isPop_eq_one v ho₁).trans (witnessTS_isPop_eq_one v ho₂).symm
    · intro x s hs
      fin_cases x <;>
        (have hs' : s = _ := Option.some.inj hs.symm; subst hs'; simp [witnessTSHistory])
    · intro x t s ht hs
      fin_cases x <;>
        (have ht' : t = _ := Option.some.inj ht.symm; have hs' : s = _ := Option.some.inj hs.symm
         subst ht'; subst hs'; simp)
    · intro o ho _
      have ho1 := witnessTS_isPop_eq_one v ho; subst ho1
      exact ⟨0, v, rfl, (EqSome_some_some 0 0).mpr rfl, rfl⟩
    · intro u hu _
      have hu0 := witnessTS_isPush_eq_zero v hu; subst hu0; rfl
  · refine
      { R_irrefl := Order.AbstractTimestamp.lt_irrefl
        R_trans := fun _ _ _ => Order.AbstractTimestamp.lt_trans
        R_popTotal := ?_, disjoint_push := ?_, misses_are_late := ?_ }
    · intro u₁ u₂ _ _ _ _ hu₁ hu₂ _ _ t₁ t₂ ht₁ ht₂
      have h1 := witnessTS_isPush_eq_zero v hu₁; have h2 := witnessTS_isPush_eq_zero v hu₂
      subst h1; subst h2; exact Or.inr (Or.inr (Option.some.inj (ht₁.symm.trans ht₂)))
    · intro u₁ u₂ hu₁ hu₂ hprec
      have h1 := witnessTS_isPush_eq_zero v hu₁; have h2 := witnessTS_isPush_eq_zero v hu₂
      subst h1; subst h2
      rcases (RelSome_iff Span.precedes _ _).mp hprec with ⟨s₁, s₂, hs₁, hs₂, hlt⟩
      have h1' : s₁ = ⟨0, 1⟩ := Option.some.inj hs₁.symm
      have h2' : s₂ = ⟨0, 1⟩ := Option.some.inj hs₂.symm
      subst h1'; subst h2'; rw [Span.precedes_iff] at hlt; exact absurd hlt (by decide)
    · intro o u hmiss
      rcases (TSStackTrace.misses_iff (witnessTSData v) Order.AbstractTimestamp.lt o u).mp
        hmiss with ⟨_, _, _, _, hrel, _⟩
      rw [witnessTS_absStampOf v o, witnessTS_absStampOf v u, RelSome_some_some] at hrel
      exact (Order.AbstractTimestamp.lt_irrefl _ hrel).elim

end Distributed.Stack
