module

public import PaperLib.Computability.Distributed.TimestampedStack
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Base-Domain Visibility Axioms for Timestamped Concurrent Stacks

Formalizes the base-level structural properties, transitive closure classification, span
definedness, and concurrent visibility-style stack axioms on non-eliminated events
`H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet` for timestamped concurrent LIFO
stacks:

1. **Elimination-pair symmetry and node-ID pairing**: `elimPair_not_push_pop_reversed` and
   `not_mem_elimSet_iff_of_eq_nodeId`.
2. **Timestamp equality from matching node identifiers**: `eq_id_implies_eq_timestamp` and
   `eq_id_implies_eq_timestamp_pop`.
3. **Pop totality for pop events**: `pop_totality_for_pops`.
4. **Negated miss characterization**: `negated_miss`.
5. **Base constraint closure**: `baseConstraintRel_not_mem_elimSet` and `base_transitive_closure`.
6. **Base-domain span definedness and real-time precedence**: `base_closed_implies_defined_span`
   and `base_closed_prec_implies_span_prec`.
7. **Base-domain visibility axioms**: `base_visAxiomsOn`, `base_visAxioms_of_disjoint`, and
   `base_visAxioms_of_elimSet_empty`.
8. **Positive non-vacuity witness**: `exists_base_visAxioms_witness`.

All results are proved under standard Lean axioms.
-/

public section

namespace Distributed.Stack

universe u u₁ u₂ u₃ u₄ u₅

section BaseDomain

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅}

/-! ### Elimination pairs and matching node identifiers -/

/-- An elimination pair always consists of a push event followed by a pop event, never in
reverse order. -/
theorem elimPair_not_push_pop_reversed {d : TSStackTrace H clock Id τ} {u o : Ev}
    (h : d.elimPair u o) : isPushEvent H u ∧ isPopEvent H o := by
  rcases (d.elimPair_iff u o).mp h with ⟨hu, ho, _, _⟩
  exact ⟨hu, ho⟩

/-- Under `TSStackStructuralInvariants`, a push event and a pop event sharing a defined node
identifier belong to the complement of `elimSet` simultaneously. -/
theorem not_mem_elimSet_iff_of_eq_nodeId {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {u o : Ev}
    (hu : isPushEvent H u) (ho : isPopEvent H o)
    (hid : EqSome (d.nodeId u) (d.nodeId o)) :
    u ∉ d.elimSet ↔ o ∉ d.elimSet := by
  refine not_iff_not.mpr ⟨fun hu_el => ?_, fun ho_el => ?_⟩
  · rcases (d.mem_elimSet_iff u).mp hu_el with ⟨y, hy | hy⟩
    · rcases (d.elimPair_iff u y).mp hy with ⟨_, hy_pop, hid_uy, _⟩
      have hoy : o = y := hstruct.pop_id_injective o y ho hy_pop (hid.symm.trans hid_uy)
      subst hoy
      exact (d.mem_elimSet_iff o).mpr ⟨u, Or.inr hy⟩
    · rcases (d.elimPair_iff y u).mp hy with ⟨_, hu_pop, _, _⟩
      exact absurd ⟨hu, hu_pop⟩ (not_isPushEvent_and_isPopEvent H u)
  · rcases (d.mem_elimSet_iff o).mp ho_el with ⟨y, hy | hy⟩
    · rcases (d.elimPair_iff o y).mp hy with ⟨ho_push, _, _, _⟩
      exact absurd ⟨ho_push, ho⟩ (not_isPushEvent_and_isPopEvent H o)
    · rcases (d.elimPair_iff y o).mp hy with ⟨hy_push, _, hid_yo, _⟩
      have huy : u = y := hstruct.push_id_injective u y hu hy_push (hid.trans hid_yo.symm)
      subst huy
      exact (d.mem_elimSet_iff u).mpr ⟨o, Or.inl hy⟩

/-- Under `TSStackStructuralInvariants`, a push and a pop sharing a defined node identifier with at
least one outside `elimSet` have strictly ordered execution spans and equal abstract timestamps. -/
theorem eq_id_implies_eq_timestamp {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {u o : Ev}
    (hu : isPushEvent H u) (ho : isPopEvent H o)
    (hnot : u ∉ d.elimSet ∨ o ∉ d.elimSet)
    (hid : EqSome (d.nodeId u) (d.nodeId o)) :
    RelSome Span.precedes (d.spanOf u) (d.spanOf o) ∧
      EqSome (d.absStampOf u) (d.absStampOf o) := by
  have hiff := not_mem_elimSet_iff_of_eq_nodeId hstruct hu ho hid
  have hu_not : u ∉ d.elimSet := hnot.elim id hiff.mpr
  have hrb : H.returnsBefore u o := d.not_mem_elimSet_push_imp hu hu_not o ho hid
  have hspan_o : (d.spanOf o).isSome := hstruct.pop_id_implies_span o ho hid.isSome_right
  have hprec : RelSome Span.precedes (d.spanOf u) (d.spanOf o) :=
    hstruct.span_precedes_of_returnsBefore hrb hspan_o
  have hst : EqSome (d.stampOf u) (d.stampOf o) :=
    hstruct.timestamps_equal u o hu ho hid hprec
  rcases (EqSome_iff _ _).mp hid with ⟨i, hidu, hido⟩
  rcases (EqSome_iff _ _).mp hst with ⟨t, hstu, hsto⟩
  refine ⟨hprec, (EqSome_iff _ _).mpr ⟨⟨i, t⟩, ?_, ?_⟩⟩
  · exact (d.absStampOf_eq_some_iff u ⟨i, t⟩).mpr ⟨hidu, hstu⟩
  · exact (d.absStampOf_eq_some_iff o ⟨i, t⟩).mpr ⟨hido, hsto⟩

/-- Under `TSStackStructuralInvariants`, every non-eliminated pop event with a defined abstract
timestamp is matched by a non-eliminated push event with equal abstract timestamp and strictly
preceding execution span. -/
theorem eq_id_implies_eq_timestamp_pop {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {o : Ev}
    (ho : isPopEvent H o) (ho_not : o ∉ d.elimSet)
    (hstamp : (d.absStampOf o).isSome) :
    ∃ u, u ∉ d.elimSet ∧ isPushEvent H u ∧
      EqSome (d.absStampOf u) (d.absStampOf o) ∧
      RelSome Span.precedes (d.spanOf u) (d.spanOf o) := by
  have hid_o : (d.nodeId o).isSome := ((d.absStampOf_isSome_iff o).mp hstamp).1
  rcases hstruct.pop_takes_push o ho hid_o with ⟨u, v, hop_u, hid_uo, _⟩
  have hu : isPushEvent H u := isPushEvent_of_op hop_u
  have hu_not : u ∉ d.elimSet :=
    (not_mem_elimSet_iff_of_eq_nodeId hstruct hu ho hid_uo).mpr ho_not
  rcases eq_id_implies_eq_timestamp hstruct hu ho (Or.inr ho_not) hid_uo with ⟨hprec, habs⟩
  exact ⟨u, hu_not, hu, habs, hprec⟩

/-! ### Internal option-relation, injectivity, and span helpers -/

private theorem eqSome_of_some_eq {α : Type*} {a b : Option α} {x : α}
    (ha : a = some x) (hb : b = some x) : EqSome a b :=
  (EqSome_iff a b).mpr ⟨x, ha, hb⟩

private theorem relSome_sepRefl_of_eqSome {α : Type*} {R : α → α → Prop}
    {a b : Option α} (h : EqSome a b) : RelSome (sepRefl R) a b := by
  rw [EqSome_def] at h
  exact h.mono fun _ _ heq => (sepRefl_iff R _ _).mpr (Or.inl heq)

private theorem relSome_sepRefl_of_relSome {α : Type*} {R : α → α → Prop}
    {a b : Option α} (h : RelSome R a b) : RelSome (sepRefl R) a b :=
  h.mono fun _ _ hr => (sepRefl_iff R _ _).mpr (Or.inr hr)

private theorem relSome_R_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ ⦃t₁ t₂ t₃⦄, R t₁ t₂ → R t₂ t₃ → R t₁ t₃)
    {a b c : Option α} (hab : RelSome R a b) (hbc : RelSome R b c) : RelSome R a c := by
  rcases (RelSome_iff R a b).mp hab with ⟨x, y, ha, hb1, hxy⟩
  rcases (RelSome_iff R b c).mp hbc with ⟨y', z, hb2, hc, hyz⟩
  have hy : y = y' := Option.some.inj (hb1.symm.trans hb2)
  subst hy
  exact (RelSome_iff R a c).mpr ⟨x, z, ha, hc, htrans hxy hyz⟩

private theorem relSome_R_sepRefl {α : Type*} {R : α → α → Prop}
    (htrans : ∀ ⦃t₁ t₂ t₃⦄, R t₁ t₂ → R t₂ t₃ → R t₁ t₃)
    {a b c : Option α} (hab : RelSome R a b) (hbc : RelSome (sepRefl R) b c) : RelSome R a c := by
  rcases (RelSome_iff R a b).mp hab with ⟨x, y, ha, hb1, hxy⟩
  rcases (RelSome_iff (sepRefl R) b c).mp hbc with ⟨y', z, hb2, hc, hyz⟩
  have hy : y = y' := Option.some.inj (hb1.symm.trans hb2)
  subst hy
  rcases (sepRefl_iff R y z).mp hyz with rfl | hyz
  · exact (RelSome_iff R a c).mpr ⟨x, y, ha, hc, hxy⟩
  · exact (RelSome_iff R a c).mpr ⟨x, z, ha, hc, htrans hxy hyz⟩

private theorem relSome_sepRefl_R {α : Type*} {R : α → α → Prop}
    (htrans : ∀ ⦃t₁ t₂ t₃⦄, R t₁ t₂ → R t₂ t₃ → R t₁ t₃)
    {a b c : Option α} (hab : RelSome (sepRefl R) a b) (hbc : RelSome R b c) : RelSome R a c := by
  rcases (RelSome_iff (sepRefl R) a b).mp hab with ⟨x, y, ha, hb1, hxy⟩
  rcases (RelSome_iff R b c).mp hbc with ⟨y', z, hb2, hc, hyz⟩
  have hy : y = y' := Option.some.inj (hb1.symm.trans hb2)
  subst hy
  rcases (sepRefl_iff R x y).mp hxy with rfl | hxy
  · exact (RelSome_iff R a c).mpr ⟨x, z, ha, hc, hyz⟩
  · exact (RelSome_iff R a c).mpr ⟨x, z, ha, hc, htrans hxy hyz⟩

private theorem relSome_sepRefl_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ ⦃t₁ t₂ t₃⦄, R t₁ t₂ → R t₂ t₃ → R t₁ t₃)
    {a b c : Option α} (hab : RelSome (sepRefl R) a b) (hbc : RelSome (sepRefl R) b c) :
    RelSome (sepRefl R) a c := by
  rcases (RelSome_iff (sepRefl R) a b).mp hab with ⟨x, y, ha, hb1, hxy⟩
  rcases (RelSome_iff (sepRefl R) b c).mp hbc with ⟨y', z, hb2, hc, hyz⟩
  have hy : y = y' := Option.some.inj (hb1.symm.trans hb2)
  subst hy
  rcases (sepRefl_iff R x y).mp hxy with rfl | hxy
  · exact (RelSome_iff (sepRefl R) a c).mpr ⟨x, z, ha, hc, hyz⟩
  · rcases (sepRefl_iff R y z).mp hyz with rfl | hyz
    · exact (RelSome_iff (sepRefl R) a c).mpr ⟨x, y, ha, hc, (sepRefl_iff R x y).mpr (Or.inr hxy)⟩
    · exact (RelSome_iff (sepRefl R) a c).mpr
        ⟨x, z, ha, hc, (sepRefl_iff R x z).mpr (Or.inr (htrans hxy hyz))⟩

private theorem relSome_R_irrefl {α : Type*} {R : α → α → Prop}
    (hirrefl : ∀ t, ¬ R t t) {a : Option α} (h : RelSome R a a) : False := by
  rcases (RelSome_iff R a a).mp h with ⟨t₁, t₂, h1, h2, hR⟩
  have ht : t₁ = t₂ := Option.some.inj (h1.symm.trans h2)
  subst ht
  exact hirrefl _ hR

private theorem pop_absStampOf_injective {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {o₁ o₂ : Ev}
    (ho₁ : isPopEvent H o₁) (ho₂ : isPopEvent H o₂)
    (heq : EqSome (d.absStampOf o₁) (d.absStampOf o₂)) : o₁ = o₂ := by
  rcases (EqSome_iff _ _).mp heq with ⟨a, h1, h2⟩
  have hid₁ : d.nodeId o₁ = some a.id := ((d.absStampOf_eq_some_iff o₁ a).mp h1).1
  have hid₂ : d.nodeId o₂ = some a.id := ((d.absStampOf_eq_some_iff o₂ a).mp h2).1
  exact hstruct.pop_id_injective o₁ o₂ ho₁ ho₂ (eqSome_of_some_eq hid₁ hid₂)

private theorem endRep_lt_trans {a b c : Option (Span Rep)}
    (hab : RelSome (fun s₁ s₂ : Span Rep => s₁.endRep < s₂.endRep) a b)
    (hbc : RelSome (fun s₁ s₂ : Span Rep => s₁.endRep < s₂.endRep) b c) :
    RelSome (fun s₁ s₂ : Span Rep => s₁.endRep < s₂.endRep) a c :=
  relSome_R_trans (R := fun s₁ s₂ : Span Rep => s₁.endRep < s₂.endRep)
    (fun _ _ _ h1 h2 => lt_trans h1 h2) hab hbc

private theorem endRep_lt_irrefl {d : TSStackTrace H clock Id τ} {x : Ev}
    (h : RelSome (fun s₁ s₂ : Span Rep => s₁.endRep < s₂.endRep) (d.spanOf x) (d.spanOf x)) :
    False :=
  relSome_R_irrefl (R := fun s₁ s₂ : Span Rep => s₁.endRep < s₂.endRep)
    (fun _ hlt => lt_irrefl _ hlt) h

/-! ### Pop totality and negated miss -/

/-- Under `TSStackInvariants`, the abstract timestamp of any non-eliminated event is comparable
to or equal to the abstract timestamp of any non-eliminated pop event under `R`. -/
theorem pop_totality_for_pops {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {x y : Ev}
    (hx_not : x ∉ d.elimSet) (hy_not : y ∉ d.elimSet)
    (hy : isPopEvent H y) {tx ty : Order.AbstractTimestamp Id τ}
    (hx_stamp : d.absStampOf x = some tx) (hy_stamp : d.absStampOf y = some ty) :
    R tx ty ∨ R ty tx ∨ tx = ty := by
  have hy_some : (d.absStampOf y).isSome := by rw [hy_stamp]; rfl
  rcases eq_id_implies_eq_timestamp_pop hinv.structural hy hy_not hy_some with
    ⟨u₂, hu₂_not, hu₂_push, hu₂y, _⟩
  have hu₂_stamp : d.absStampOf u₂ = some ty := hu₂y.eq.trans hy_stamp
  have hpt := (d.PopTotal_iff R).mp hinv.key.R_popTotal
  rcases isPushEvent_or_isPopEvent H x with hx_push | hx_pop
  · exact hpt x u₂ y hx_not hu₂_not hy_not hx_push hu₂_push hy (Or.inr hu₂y) tx ty
      hx_stamp hu₂_stamp
  · have hx_some : (d.absStampOf x).isSome := by rw [hx_stamp]; rfl
    rcases eq_id_implies_eq_timestamp_pop hinv.structural hx_pop hx_not hx_some with
      ⟨u₁, hu₁_not, hu₁_push, hu₁x, _⟩
    have hu₁_stamp : d.absStampOf u₁ = some tx := hu₁x.eq.trans hx_stamp
    exact hpt u₁ u₂ y hu₁_not hu₂_not hy_not hu₁_push hu₂_push hy (Or.inr hu₂y) tx ty
      hu₁_stamp hu₂_stamp

/-- If non-eliminated pop `x` has `absStampOf` strictly below non-eliminated push `u` with
`RelSome (sepRefl R) (d.absStampOf u) (d.absStampOf y)`, and no non-eliminated push missed by `x`
lies at or below `y` under `sepRefl R`, then some non-eliminated pop `o` matches `u` and ends
strictly before `x`. -/
theorem negated_miss {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {x u y : Ev}
    (hx_not : x ∉ d.elimSet) (hu_not : u ∉ d.elimSet)
    (hx : isPopEvent H x) (hu : isPushEvent H u)
    (hno_miss : ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
      RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y))
    (huy : RelSome (sepRefl R) (d.absStampOf u) (d.absStampOf y))
    (hxu : RelSome R (d.absStampOf x) (d.absStampOf u)) :
    ∃ o, o ∉ d.elimSet ∧ isPopEvent H o ∧ EqSome (d.absStampOf u) (d.absStampOf o) ∧
      RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf o) (d.spanOf x) := by
  by_contra hcontra
  push Not at hcontra
  have hmiss : d.misses R x u := by
    refine (d.misses_iff R x u).mpr ⟨hx_not, hu_not, hx, hu, hxu, ?_⟩
    intro o ho_not ho huo
    have hsp_x : (d.spanOf x).isSome :=
      (hinv.structural.absStampOf_isSome_iff_spanOf_isSome x).mp hxu.isSome_left
    have hsp_o : (d.spanOf o).isSome :=
      (hinv.structural.absStampOf_isSome_iff_spanOf_isSome o).mp huo.isSome_right
    rcases Option.isSome_iff_exists.mp hsp_x with ⟨sx, hsx⟩
    rcases Option.isSome_iff_exists.mp hsp_o with ⟨so, hso⟩
    rcases lt_trichotomy sx.endRep so.endRep with hlt | heq | hgt
    · exact (RelSome_iff _ _ _).mpr ⟨sx, so, hsx, hso, hlt⟩
    · have hs_eq : sx = so := hinv.structural.endRep_injective x o sx so hsx hso heq
      subst hs_eq
      have hxo : x = o :=
        hinv.structural.span_injective x o (eqSome_of_some_eq hsx hso)
      subst hxo
      rcases (EqSome_iff _ _).mp huo with ⟨a, hua, hxa⟩
      rcases (RelSome_iff R _ _).mp hxu with ⟨a1, a2, hx1, hu2, hR⟩
      have ha1 : a1 = a := Option.some.inj (hx1.symm.trans hxa)
      have ha2 : a2 = a := Option.some.inj (hu2.symm.trans hua)
      subst ha1; subst ha2
      exact (hinv.key.R_irrefl _ hR).elim
    · exact False.elim
        (hcontra o ho_not ho huo ((RelSome_iff _ _ _).mpr ⟨so, sx, hso, hsx, hgt⟩))
  exact hno_miss ⟨u, hu_not, hu, hmiss, huy⟩

/-! ### Base constraint relation and transitive closure classification -/

/-- Any single step of the base constraint relation `constraintRel d.baseVis (d.baseSep R)`
relates two events outside `d.elimSet`. -/
theorem baseConstraintRel_not_mem_elimSet {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev} (h : constraintRel d.baseVis (d.baseSep R) x y) :
    x ∉ d.elimSet ∧ y ∉ d.elimSet := by
  rw [constraintRel_iff] at h
  rcases h with hvis | hsep
  · rcases (d.baseVis_iff x y).mp hvis with ⟨hx, hy, _, _, _⟩
    exact ⟨hx, hy⟩
  · exact ⟨hsep.not_mem_elimSet_left, hsep.not_mem_elimSet_right⟩

private theorem baseConstraintRel_isSome_absStamp_left (d : TSStackTrace H clock Id τ)
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev} (h : constraintRel d.baseVis (d.baseSep R) x y) :
    (d.absStampOf x).isSome := by
  rw [constraintRel_iff] at h
  rcases h with hvis | hsep
  · rcases (d.baseVis_iff x y).mp hvis with ⟨_, _, _, _, heq⟩
    exact heq.isSome_left
  · rcases isPushEvent_or_isPopEvent H x with hx | hx <;>
      rcases isPushEvent_or_isPopEvent H y with hy | hy
    · exact ((d.baseSep_push_push_iff R hx hy).mp hsep).2.2.isSome_left
    · exact False.elim ((d.baseSep_push_pop_iff R hx hy).mp hsep)
    · rcases ((d.baseSep_pop_push_iff R hx hy).mp hsep).2.2 with ⟨_, _, _, hmiss, _⟩
      rcases (d.misses_iff R x _).mp hmiss with ⟨_, _, _, _, hRx, _⟩
      exact hRx.isSome_left
    · exact ((d.baseSep_pop_pop_iff R hx hy).mp hsep).2.2.1.isSome_right

private theorem baseTransGen_not_mem_elimSet (d : TSStackTrace H clock Id τ)
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev} (htrans : Relation.TransGen (constraintRel d.baseVis (d.baseSep R)) x y) :
    x ∉ d.elimSet ∧ y ∉ d.elimSet := by
  induction htrans with
  | single hxy => exact baseConstraintRel_not_mem_elimSet hxy
  | tail _ hyz ih => exact ⟨ih.1, (baseConstraintRel_not_mem_elimSet hyz).2⟩

private theorem baseSep_pop_pop_endRep_lt {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {y z : Ev}
    (hy_not : y ∉ d.elimSet) (hz_not : z ∉ d.elimSet)
    (hy : isPopEvent H y) (hz : isPopEvent H z)
    (hzy : RelSome R (d.absStampOf z) (d.absStampOf y))
    (hno : ¬ ∃ v', v' ∉ d.elimSet ∧ isPushEvent H v' ∧ d.misses R z v' ∧
      RelSome (sepRefl R) (d.absStampOf v') (d.absStampOf y)) :
    RelSome (fun s₁ s₂ => s₁.endRep < s₂.endRep) (d.spanOf y) (d.spanOf z) := by
  rcases eq_id_implies_eq_timestamp_pop hinv.structural hy hy_not hzy.isSome_right with
    ⟨u_y, hu_y_not, hu_y_push, hu_y_stamp, _⟩
  have hz_uy : RelSome R (d.absStampOf z) (d.absStampOf u_y) := by
    rcases (RelSome_iff R _ _).mp hzy with ⟨az, ay, hzs, hys, hR⟩
    rcases (EqSome_iff _ _).mp hu_y_stamp with ⟨ay', huys, hys'⟩
    have hay : ay = ay' := Option.some.inj (hys.symm.trans hys')
    subst hay
    exact (RelSome_iff R _ _).mpr ⟨az, ay, hzs, huys, hR⟩
  rcases negated_miss hinv hz_not hu_y_not hz hu_y_push hno
    (relSome_sepRefl_of_eqSome hu_y_stamp) hz_uy with ⟨o_y, _, ho_y, hu_oy, hoy_z⟩
  have hoy_eq : o_y = y :=
    pop_absStampOf_injective hinv.structural ho_y hy (hu_oy.symm.trans hu_y_stamp)
  subst hoy_eq
  exact hoy_z

private def BaseClosureProp (d : TSStackTrace H clock Id τ)
    (R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop) (x y : Ev) : Prop :=
  (isPushEvent H x ∧ isPushEvent H y ∧ RelSome R (d.absStampOf x) (d.absStampOf y)) ∨
  (isPushEvent H x ∧ isPopEvent H y ∧
    (RelSome (sepRefl R) (d.absStampOf x) (d.absStampOf y) ∨
      (RelSome R (d.absStampOf y) (d.absStampOf x) ∧
        ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
          RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x)))) ∨
  (isPopEvent H x ∧ isPushEvent H y ∧
    ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
      RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y)) ∨
  (isPopEvent H x ∧ isPopEvent H y ∧
    ((∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
        RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y)) ∨
      (RelSome R (d.absStampOf y) (d.absStampOf x) ∧
        ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
          RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x))))

private theorem baseClosureProp_of_step (d : TSStackTrace H clock Id τ)
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev} (h : constraintRel d.baseVis (d.baseSep R) x y) :
    BaseClosureProp d R x y := by
  rw [constraintRel_iff] at h
  rcases h with hvis | hsep
  · rcases (d.baseVis_iff x y).mp hvis with ⟨_, _, hx, hy, heq⟩
    exact Or.inr (Or.inl ⟨hx, hy, Or.inl (relSome_sepRefl_of_eqSome heq)⟩)
  · rcases isPushEvent_or_isPopEvent H x with hx | hx <;>
      rcases isPushEvent_or_isPopEvent H y with hy | hy
    · exact Or.inl ⟨hx, hy, ((d.baseSep_push_push_iff R hx hy).mp hsep).2.2⟩
    · exact False.elim ((d.baseSep_push_pop_iff R hx hy).mp hsep)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, ((d.baseSep_pop_push_iff R hx hy).mp hsep).2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, Or.inr ((d.baseSep_pop_pop_iff R hx hy).mp hsep).2.2⟩))

private theorem baseClosureProp_step_push {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {x y z : Ev}
    (hxy : BaseClosureProp d R x y) (hy_push : isPushEvent H y)
    (hyz : constraintRel d.baseVis (d.baseSep R) y z) :
    BaseClosureProp d R x z := by
  have hy_not_pop : ¬ isPopEvent H y := fun hp => not_isPushEvent_and_isPopEvent H y ⟨hy_push, hp⟩
  have hstep : (isPushEvent H z ∧ RelSome R (d.absStampOf y) (d.absStampOf z)) ∨
      (isPopEvent H z ∧ RelSome (sepRefl R) (d.absStampOf y) (d.absStampOf z)) := by
    rw [constraintRel_iff] at hyz
    rcases hyz with hvis | hsep
    · rcases (d.baseVis_iff y z).mp hvis with ⟨_, _, _, hz, heq⟩
      exact Or.inr ⟨hz, relSome_sepRefl_of_eqSome heq⟩
    · rcases isPushEvent_or_isPopEvent H z with hz | hz
      · exact Or.inl ⟨hz, ((d.baseSep_push_push_iff R hy_push hz).mp hsep).2.2⟩
      · exact False.elim ((d.baseSep_push_pop_iff R hy_push hz).mp hsep)
  rcases hxy with ⟨hx, _, hRxy⟩ | ⟨_, hy_pop, _⟩ | ⟨hx, _, u', hu'_not, hu', hmiss, hu'y⟩ |
    ⟨_, hy_pop, _⟩
  · rcases hstep with ⟨hz, hRyz⟩ | ⟨hz, hSyz⟩
    · exact Or.inl ⟨hx, hz, relSome_R_trans hinv.key.R_trans hRxy hRyz⟩
    · exact Or.inr (Or.inl ⟨hx, hz,
        Or.inl (relSome_sepRefl_of_relSome (relSome_R_sepRefl hinv.key.R_trans hRxy hSyz))⟩)
  · exact False.elim (hy_not_pop hy_pop)
  · rcases hstep with ⟨hz, hRyz⟩ | ⟨hz, hSyz⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hz, u', hu'_not, hu', hmiss,
        relSome_sepRefl_of_relSome (relSome_sepRefl_R hinv.key.R_trans hu'y hRyz)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hz,
        Or.inl ⟨u', hu'_not, hu', hmiss, relSome_sepRefl_trans hinv.key.R_trans hu'y hSyz⟩⟩))
  · exact False.elim (hy_not_pop hy_pop)

private theorem baseClosureProp_step_pop_push {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {x y z v' : Ev}
    (hxy : BaseClosureProp d R x y) (hx_not : x ∉ d.elimSet) (hy_not : y ∉ d.elimSet)
    (hy_pop : isPopEvent H y) (hz_push : isPushEvent H z)
    (hv'_not : v' ∉ d.elimSet) (hv'_push : isPushEvent H v')
    (hmiss_yv' : d.misses R y v') (hv'z : RelSome (sepRefl R) (d.absStampOf v') (d.absStampOf z)) :
    BaseClosureProp d R x z := by
  have hy_not_push : ¬ isPushEvent H y := fun hp => not_isPushEvent_and_isPopEvent H y ⟨hp, hy_pop⟩
  rcases (d.misses_iff R y v').mp hmiss_yv' with ⟨_, _, _, _, hRyv', hmiss_yv'_end⟩
  rcases hxy with ⟨_, hy_p, _⟩ | ⟨hx_push, _, hcase2⟩ | ⟨_, hy_p, _⟩ | ⟨hx_pop, _, hcase4⟩
  · exact False.elim (hy_not_push hy_p)
  · rcases hcase2 with hSxy | ⟨hRyx, hno_yx⟩
    · have hRxz : RelSome R (d.absStampOf x) (d.absStampOf z) :=
        relSome_R_sepRefl hinv.key.R_trans
          (relSome_sepRefl_R hinv.key.R_trans hSxy hRyv') hv'z
      exact Or.inl ⟨hx_push, hz_push, hRxz⟩
    · rcases Option.isSome_iff_exists.mp hRyx.isSome_right with ⟨tx, hx_st⟩
      rcases Option.isSome_iff_exists.mp hv'z.isSome_left with ⟨tv', hv'_st⟩
      rcases negated_miss hinv hy_not hx_not hy_pop hx_push hno_yx
        (relSome_sepRefl_of_eqSome (eqSome_of_some_eq hx_st hx_st)) hRyx with
        ⟨o_x, ho_x_not, ho_x, hxo_eq, _⟩
      have hox_st : d.absStampOf o_x = some tx := hxo_eq.eq.symm.trans hx_st
      have hRxv' : RelSome R (d.absStampOf x) (d.absStampOf v') := by
        rcases pop_totality_for_pops hinv hv'_not ho_x_not ho_x hv'_st hox_st with h1 | h2 | h3
        · exact False.elim (hno_yx ⟨v', hv'_not, hv'_push, hmiss_yv',
            (RelSome_iff (sepRefl R) _ _).mpr
              ⟨tv', tx, hv'_st, hx_st, (sepRefl_iff R _ _).mpr (Or.inr h1)⟩⟩)
        · exact (RelSome_iff R _ _).mpr ⟨tx, tv', hx_st, hv'_st, h2⟩
        · exact False.elim (hno_yx ⟨v', hv'_not, hv'_push, hmiss_yv',
            (RelSome_iff (sepRefl R) _ _).mpr
              ⟨tv', tx, hv'_st, hx_st, (sepRefl_iff R _ _).mpr (Or.inl h3)⟩⟩)
      exact Or.inl ⟨hx_push, hz_push, relSome_R_sepRefl hinv.key.R_trans hRxv' hv'z⟩
  · exact False.elim (hy_not_push hy_p)
  · rcases hcase4 with ⟨u', hu'_not, hu'_push, hmiss_xu', hu'y⟩ | ⟨hRyx, hno_yx⟩
    · have hu'z : RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf z) :=
        relSome_sepRefl_of_relSome
          (relSome_R_sepRefl hinv.key.R_trans
            (relSome_sepRefl_R hinv.key.R_trans hu'y hRyv') hv'z)
      exact Or.inr (Or.inr (Or.inl ⟨hx_pop, hz_push, u', hu'_not, hu'_push, hmiss_xu', hu'z⟩))
    · rcases Option.isSome_iff_exists.mp hRyx.isSome_right with ⟨tx, hx_st⟩
      rcases Option.isSome_iff_exists.mp hv'z.isSome_left with ⟨tv', hv'_st⟩
      have hRxv' : RelSome R (d.absStampOf x) (d.absStampOf v') := by
        rcases pop_totality_for_pops hinv hv'_not hx_not hx_pop hv'_st hx_st with h1 | h2 | h3
        · exact False.elim (hno_yx ⟨v', hv'_not, hv'_push, hmiss_yv',
            (RelSome_iff (sepRefl R) _ _).mpr
              ⟨tv', tx, hv'_st, hx_st, (sepRefl_iff R _ _).mpr (Or.inr h1)⟩⟩)
        · exact (RelSome_iff R _ _).mpr ⟨tx, tv', hx_st, hv'_st, h2⟩
        · exact False.elim (hno_yx ⟨v', hv'_not, hv'_push, hmiss_yv',
            (RelSome_iff (sepRefl R) _ _).mpr
              ⟨tv', tx, hv'_st, hx_st, (sepRefl_iff R _ _).mpr (Or.inl h3)⟩⟩)
      have hmiss_xv' : d.misses R x v' := by
        refine (d.misses_iff R x v').mpr ⟨hx_not, hv'_not, hx_pop, hv'_push, hRxv', ?_⟩
        intro o ho_not ho hv'o
        have hxy_end := baseSep_pop_pop_endRep_lt hinv hx_not hy_not hx_pop hy_pop hRyx hno_yx
        exact endRep_lt_trans hxy_end (hmiss_yv'_end o ho_not ho hv'o)
      exact Or.inr (Or.inr (Or.inl ⟨hx_pop, hz_push, v', hv'_not, hv'_push, hmiss_xv', hv'z⟩))

private theorem baseClosureProp_step_pop_pop {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {x y z : Ev}
    (hxy : BaseClosureProp d R x y) (hx_not : x ∉ d.elimSet) (hy_not : y ∉ d.elimSet)
    (hz_not : z ∉ d.elimSet) (hy_pop : isPopEvent H y) (hz_pop : isPopEvent H z)
    (hRzy : RelSome R (d.absStampOf z) (d.absStampOf y))
    (hno_zy : ¬ ∃ v', v' ∉ d.elimSet ∧ isPushEvent H v' ∧ d.misses R z v' ∧
      RelSome (sepRefl R) (d.absStampOf v') (d.absStampOf y)) :
    BaseClosureProp d R x z := by
  have hy_not_push : ¬ isPushEvent H y := fun hp => not_isPushEvent_and_isPopEvent H y ⟨hp, hy_pop⟩
  rcases Option.isSome_iff_exists.mp hRzy.isSome_left with ⟨tz, hz_st⟩
  rcases Option.isSome_iff_exists.mp hRzy.isSome_right with ⟨ty, hy_st⟩
  rcases hxy with ⟨_, hy_p, _⟩ | ⟨hx_push, _, hcase2⟩ | ⟨_, hy_p, _⟩ | ⟨hx_pop, _, hcase4⟩
  · exact False.elim (hy_not_push hy_p)
  · rcases hcase2 with hSxy | ⟨hRyx, hno_yx⟩
    · rcases Option.isSome_iff_exists.mp hSxy.isSome_left with ⟨tx, hx_st⟩
      rcases pop_totality_for_pops hinv hx_not hz_not hz_pop hx_st hz_st with h1 | h2 | h3
      · exact Or.inr (Or.inl ⟨hx_push, hz_pop,
          Or.inl ((RelSome_iff (sepRefl R) _ _).mpr
            ⟨tx, tz, hx_st, hz_st, (sepRefl_iff R _ _).mpr (Or.inr h1)⟩)⟩)
      · refine Or.inr (Or.inl ⟨hx_push, hz_pop, Or.inr ⟨
          (RelSome_iff R _ _).mpr ⟨tz, tx, hz_st, hx_st, h2⟩, ?_⟩⟩)
        rintro ⟨v', hv'_not, hv'_push, hmiss_zv', hv'x⟩
        exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
          relSome_sepRefl_trans hinv.key.R_trans hv'x hSxy⟩
      · exact Or.inr (Or.inl ⟨hx_push, hz_pop,
          Or.inl ((RelSome_iff (sepRefl R) _ _).mpr
            ⟨tx, tz, hx_st, hz_st, (sepRefl_iff R _ _).mpr (Or.inl h3)⟩)⟩)
    · refine Or.inr (Or.inl ⟨hx_push, hz_pop,
        Or.inr ⟨relSome_R_trans hinv.key.R_trans hRzy hRyx, ?_⟩⟩)
      rintro ⟨v', hv'_not, hv'_push, hmiss_zv', hv'x⟩
      rcases Option.isSome_iff_exists.mp hv'x.isSome_left with ⟨tv', hv'_st⟩
      rcases pop_totality_for_pops hinv hv'_not hy_not hy_pop hv'_st hy_st with h1 | h2 | h3
      · exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
          (RelSome_iff (sepRefl R) _ _).mpr
            ⟨tv', ty, hv'_st, hy_st, (sepRefl_iff R _ _).mpr (Or.inr h1)⟩⟩
      · have hRyv' : RelSome R (d.absStampOf y) (d.absStampOf v') :=
          (RelSome_iff R _ _).mpr ⟨ty, tv', hy_st, hv'_st, h2⟩
        rcases negated_miss hinv hy_not hv'_not hy_pop hv'_push hno_yx hv'x hRyv' with
          ⟨o, ho_not, ho, hv'o, hoy_end⟩
        have hzo_end := ((d.misses_iff R z v').mp hmiss_zv').2.2.2.2.2 o ho_not ho hv'o
        have hyz_end := baseSep_pop_pop_endRep_lt hinv hy_not hz_not hy_pop hz_pop hRzy hno_zy
        exact endRep_lt_irrefl (endRep_lt_trans (endRep_lt_trans hyz_end hzo_end) hoy_end)
      · exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
          (RelSome_iff (sepRefl R) _ _).mpr
            ⟨tv', ty, hv'_st, hy_st, (sepRefl_iff R _ _).mpr (Or.inl h3)⟩⟩
  · exact False.elim (hy_not_push hy_p)
  · rcases hcase4 with ⟨u', hu'_not, hu'_push, hmiss_xu', hu'y⟩ | ⟨hRyx, hno_yx⟩
    · rcases (d.misses_iff R x u').mp hmiss_xu' with ⟨_, _, _, _, hRxu', hmiss_xu'_end⟩
      rcases Option.isSome_iff_exists.mp hu'y.isSome_left with ⟨tu', hu'_st⟩
      rcases pop_totality_for_pops hinv hu'_not hz_not hz_pop hu'_st hz_st with h1 | h2 | h3
      · exact Or.inr (Or.inr (Or.inr ⟨hx_pop, hz_pop, Or.inl ⟨u', hu'_not, hu'_push, hmiss_xu',
          (RelSome_iff (sepRefl R) _ _).mpr
            ⟨tu', tz, hu'_st, hz_st, (sepRefl_iff R _ _).mpr (Or.inr h1)⟩⟩⟩))
      · have hRzu' : RelSome R (d.absStampOf z) (d.absStampOf u') :=
          (RelSome_iff R _ _).mpr ⟨tz, tu', hz_st, hu'_st, h2⟩
        rcases negated_miss hinv hz_not hu'_not hz_pop hu'_push hno_zy hu'y hRzu' with
          ⟨o', ho'_not, ho', hu'o', ho'z_end⟩
        have hxz_end := endRep_lt_trans (hmiss_xu'_end o' ho'_not ho' hu'o') ho'z_end
        rcases Option.isSome_iff_exists.mp hRxu'.isSome_left with ⟨tx, hx_st⟩
        rcases pop_totality_for_pops hinv hx_not hz_not hz_pop hx_st hz_st with h1 | h2 | h3
        · rcases eq_id_implies_eq_timestamp_pop hinv.structural hz_pop hz_not hRzy.isSome_left with
            ⟨u_z, hu_z_not, hu_z_push, huz_eq, _⟩
          have hx_uz : RelSome R (d.absStampOf x) (d.absStampOf u_z) :=
            relSome_R_sepRefl hinv.key.R_trans
              ((RelSome_iff R _ _).mpr ⟨tx, tz, hx_st, hz_st, h1⟩)
              (relSome_sepRefl_of_eqSome huz_eq.symm)
          by_cases hex : ∃ w', w' ∉ d.elimSet ∧ isPushEvent H w' ∧ d.misses R x w' ∧
              RelSome (sepRefl R) (d.absStampOf w') (d.absStampOf z)
          · exact Or.inr (Or.inr (Or.inr ⟨hx_pop, hz_pop, Or.inl hex⟩))
          · rcases negated_miss hinv hx_not hu_z_not hx_pop hu_z_push hex
              (relSome_sepRefl_of_eqSome huz_eq) hx_uz with ⟨o_z, _, ho_z, huz_oz, hoz_x_end⟩
            have hoz_eq : o_z = z :=
              pop_absStampOf_injective hinv.structural ho_z hz_pop (huz_oz.symm.trans huz_eq)
            subst hoz_eq
            exact False.elim (endRep_lt_irrefl (endRep_lt_trans hxz_end hoz_x_end))
        · refine Or.inr (Or.inr (Or.inr ⟨hx_pop, hz_pop, Or.inr ⟨
            (RelSome_iff R _ _).mpr ⟨tz, tx, hz_st, hx_st, h2⟩, ?_⟩⟩))
          rintro ⟨v', hv'_not, hv'_push, hmiss_zv', hv'x⟩
          rcases Option.isSome_iff_exists.mp hv'x.isSome_left with ⟨tv', hv'_st⟩
          rcases pop_totality_for_pops hinv hv'_not hy_not hy_pop hv'_st hy_st with
            hv1 | hv2 | hv3
          · exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
              (RelSome_iff (sepRefl R) _ _).mpr
                ⟨tv', ty, hv'_st, hy_st, (sepRefl_iff R _ _).mpr (Or.inr hv1)⟩⟩
          · have hRxv' : RelSome R (d.absStampOf x) (d.absStampOf v') :=
              relSome_R_trans hinv.key.R_trans
                (relSome_R_sepRefl hinv.key.R_trans hRxu' hu'y)
                ((RelSome_iff R _ _).mpr ⟨ty, tv', hy_st, hv'_st, hv2⟩)
            exact relSome_R_irrefl hinv.key.R_irrefl
              (relSome_R_sepRefl hinv.key.R_trans hRxv' hv'x)
          · exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
              (RelSome_iff (sepRefl R) _ _).mpr
                ⟨tv', ty, hv'_st, hy_st, (sepRefl_iff R _ _).mpr (Or.inl hv3)⟩⟩
        · have hxz_eq : x = z :=
            pop_absStampOf_injective hinv.structural hx_pop hz_pop
              (eqSome_of_some_eq hx_st (h3 ▸ hz_st))
          subst hxz_eq
          exact False.elim (endRep_lt_irrefl hxz_end)
      · exact Or.inr (Or.inr (Or.inr ⟨hx_pop, hz_pop, Or.inl ⟨u', hu'_not, hu'_push, hmiss_xu',
          (RelSome_iff (sepRefl R) _ _).mpr
            ⟨tu', tz, hu'_st, hz_st, (sepRefl_iff R _ _).mpr (Or.inl h3)⟩⟩⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨hx_pop, hz_pop,
        Or.inr ⟨relSome_R_trans hinv.key.R_trans hRzy hRyx, ?_⟩⟩))
      rintro ⟨v', hv'_not, hv'_push, hmiss_zv', hv'x⟩
      rcases Option.isSome_iff_exists.mp hv'x.isSome_left with ⟨tv', hv'_st⟩
      rcases pop_totality_for_pops hinv hv'_not hy_not hy_pop hv'_st hy_st with h1 | h2 | h3
      · exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
          (RelSome_iff (sepRefl R) _ _).mpr
            ⟨tv', ty, hv'_st, hy_st, (sepRefl_iff R _ _).mpr (Or.inr h1)⟩⟩
      · have hRyv' : RelSome R (d.absStampOf y) (d.absStampOf v') :=
          (RelSome_iff R _ _).mpr ⟨ty, tv', hy_st, hv'_st, h2⟩
        rcases negated_miss hinv hy_not hv'_not hy_pop hv'_push hno_yx hv'x hRyv' with
          ⟨o, ho_not, ho, hv'o, hoy_end⟩
        have hzo_end := ((d.misses_iff R z v').mp hmiss_zv').2.2.2.2.2 o ho_not ho hv'o
        have hyz_end := baseSep_pop_pop_endRep_lt hinv hy_not hz_not hy_pop hz_pop hRzy hno_zy
        exact endRep_lt_irrefl (endRep_lt_trans (endRep_lt_trans hyz_end hzo_end) hoy_end)
      · exact hno_zy ⟨v', hv'_not, hv'_push, hmiss_zv',
          (RelSome_iff (sepRefl R) _ _).mpr
            ⟨tv', ty, hv'_st, hy_st, (sepRefl_iff R _ _).mpr (Or.inl h3)⟩⟩

/-- Four-case classification of the transitive closure of the base constraint relation
`constraintRel d.baseVis (d.baseSep R)` under `TSStackInvariants`. -/
theorem base_transitive_closure {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) {x y : Ev}
    (htrans : Relation.TransGen (constraintRel d.baseVis (d.baseSep R)) x y) :
    (isPushEvent H x ∧ isPushEvent H y ∧ RelSome R (d.absStampOf x) (d.absStampOf y)) ∨
    (isPushEvent H x ∧ isPopEvent H y ∧
      (RelSome (sepRefl R) (d.absStampOf x) (d.absStampOf y) ∨
        (RelSome R (d.absStampOf y) (d.absStampOf x) ∧
          ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
            RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x)))) ∨
    (isPopEvent H x ∧ isPushEvent H y ∧
      ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
        RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y)) ∨
    (isPopEvent H x ∧ isPopEvent H y ∧
      ((∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R x u' ∧
          RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf y)) ∨
        (RelSome R (d.absStampOf y) (d.absStampOf x) ∧
          ¬ ∃ u', u' ∉ d.elimSet ∧ isPushEvent H u' ∧ d.misses R y u' ∧
            RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf x)))) := by
  induction htrans with
  | single hxy => exact baseClosureProp_of_step d hxy
  | @tail b c hxb hbc ih =>
    rcases baseTransGen_not_mem_elimSet d hxb with ⟨hx_not, hb_not⟩
    have hc_not : c ∉ d.elimSet := (baseConstraintRel_not_mem_elimSet hbc).2
    rcases isPushEvent_or_isPopEvent H b with hb_push | hb_pop
    · exact baseClosureProp_step_push hinv ih hb_push hbc
    · rw [constraintRel_iff] at hbc
      rcases hbc with hvis | hsep
      · rcases (d.baseVis_iff b c).mp hvis with ⟨_, _, hb_p, _, _⟩
        exact False.elim (not_isPushEvent_and_isPopEvent H b ⟨hb_p, hb_pop⟩)
      · rcases isPushEvent_or_isPopEvent H c with hc_push | hc_pop
        · rcases ((d.baseSep_pop_push_iff R hb_pop hc_push).mp hsep).2.2 with
            ⟨v', hv'_not, hv'_push, hmiss_bv', hv'c⟩
          exact baseClosureProp_step_pop_push hinv ih hx_not hb_not hb_pop hc_push
            hv'_not hv'_push hmiss_bv' hv'c
        · rcases ((d.baseSep_pop_pop_iff R hb_pop hc_pop).mp hsep).2.2 with ⟨hRcb, hno_cb⟩
          exact baseClosureProp_step_pop_pop hinv ih hx_not hb_not hc_not hb_pop hc_pop
            hRcb hno_cb

/-! ### Span definedness and precedence on the base domain -/

/-- Every non-eliminated event in the base downward closure of `H.terminatedSet` has a defined
execution span. -/
theorem base_closed_implies_defined_span {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x : Ev} (hx : x ∈ H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet) :
    (d.spanOf x).isSome := by
  rcases (H.mem_closedSet_iff (constraintRel d.baseVis (d.baseSep R)) x).mp hx.1 with ⟨t, ht, hxt⟩
  rcases Relation.ReflTransGen.cases_head hxt with rfl | ⟨z, hxz, _⟩
  · exact (hstruct.terminated_implies_span_and_out x ht).1
  · exact (hstruct.absStampOf_isSome_iff_spanOf_isSome x).mp
      (baseConstraintRel_isSome_absStamp_left d hxz)

/-- For non-eliminated events in the base downward closure of `H.terminatedSet`, strict
real-time precedence `H.returnsBefore` implies strict precedence of their execution spans. -/
theorem base_closed_prec_implies_span_prec {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    {x y : Ev}
    (_ : x ∈ H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet)
    (hy : y ∈ H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet)
    (hrb : H.returnsBefore x y) :
    RelSome Span.precedes (d.spanOf x) (d.spanOf y) :=
  hstruct.span_precedes_of_returnsBefore hrb (base_closed_implies_defined_span hstruct hy)

/-! ### Base-domain visibility axioms -/

private theorem base_concurrent_lifo {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) :
    let D := H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet
    ∀ u₁ ∈ D, ∀ u₂ ∈ D, ∀ o₁ ∈ D,
      isPushEvent H u₁ → isPushEvent H u₂ → isPopEvent H o₁ →
      d.baseVis u₁ o₁ → ¬ sepRefl (d.baseSep R) o₁ u₂ → ¬ sepRefl (d.baseSep R) u₂ u₁ →
      ∃ o₂ ∈ D, isPopEvent H o₂ ∧ d.baseVis u₂ o₂ ∧ d.baseSep R o₂ o₁ := by
  intro D u₁ hu₁D u₂ hu₂D o₁ ho₁D hu₁ hu₂ ho₁ hvis₁ hnot_o₁_u₂ hnot_u₂_u₁
  rcases (d.baseVis_iff u₁ o₁).mp hvis₁ with ⟨hu₁_not, ho₁_not, _, _, heq₁⟩
  have hu₂_not : u₂ ∉ d.elimSet := hu₂D.2
  rcases (EqSome_iff _ _).mp heq₁ with ⟨t₁, hu₁_st, ho₁_st⟩
  have hu₂_some : (d.absStampOf u₂).isSome :=
    (hinv.structural.absStampOf_isSome_iff_spanOf_isSome u₂).mpr
      (base_closed_implies_defined_span hinv.structural hu₂D)
  rcases Option.isSome_iff_exists.mp hu₂_some with ⟨t₂, hu₂_st⟩
  have hR₁₂ : R t₁ t₂ := by
    rcases ((d.PopTotal_iff R).mp hinv.key.R_popTotal) u₁ u₂ o₁
      hu₁_not hu₂_not ho₁_not hu₁ hu₂ ho₁ (Or.inl heq₁) t₁ t₂ hu₁_st hu₂_st with h1 | h2 | h3
    · exact h1
    · exfalso
      apply hnot_u₂_u₁
      refine (sepRefl_iff _ _ _).mpr
        (Or.inr ((d.baseSep_push_push_iff R hu₂ hu₁).mpr ⟨hu₂_not, hu₁_not, ?_⟩))
      exact (RelSome_iff R _ _).mpr ⟨t₂, t₁, hu₂_st, hu₁_st, h2⟩
    · exfalso
      subst h3
      have hid_u₁ : d.nodeId u₁ = some t₁.id := ((d.absStampOf_eq_some_iff u₁ t₁).mp hu₁_st).1
      have hid_u₂ : d.nodeId u₂ = some t₁.id := ((d.absStampOf_eq_some_iff u₂ t₁).mp hu₂_st).1
      have hu₁_eq_u₂ : u₁ = u₂ :=
        hinv.structural.push_id_injective u₁ u₂ hu₁ hu₂ (eqSome_of_some_eq hid_u₁ hid_u₂)
      subst hu₁_eq_u₂
      exact hnot_u₂_u₁ (sepRefl_refl _ _)
  have hRo₁_u₂ : RelSome R (d.absStampOf o₁) (d.absStampOf u₂) :=
    (RelSome_iff R _ _).mpr ⟨t₁, t₂, ho₁_st, hu₂_st, hR₁₂⟩
  have hnot_miss : ¬ d.misses R o₁ u₂ := by
    intro hmiss
    apply hnot_o₁_u₂
    refine (sepRefl_iff _ _ _).mpr
      (Or.inr ((d.baseSep_pop_push_iff R ho₁ hu₂).mpr ⟨ho₁_not, hu₂_not, ?_⟩))
    exact ⟨u₂, hu₂_not, hu₂, hmiss,
      (RelSome_iff (sepRefl R) _ _).mpr
        ⟨t₂, t₂, hu₂_st, hu₂_st, (sepRefl_iff R _ _).mpr (Or.inl rfl)⟩⟩
  have hex_o₂ : ∃ o₂, o₂ ∉ d.elimSet ∧ isPopEvent H o₂ ∧
    EqSome (d.absStampOf u₂) (d.absStampOf o₂) := by
    by_contra hnone
    push Not at hnone
    exact hnot_miss ((d.misses_iff R o₁ u₂).mpr ⟨ho₁_not, hu₂_not, ho₁, hu₂, hRo₁_u₂,
      fun o' ho'_not ho' hu₂o' => False.elim (hnone o' ho'_not ho' hu₂o')⟩)
  rcases hex_o₂ with ⟨o₂, ho₂_not, ho₂, hu₂o₂⟩
  have ho₂_st : d.absStampOf o₂ = some t₂ := hu₂o₂.eq.symm.trans hu₂_st
  have hsep_o₂_o₁ : d.baseSep R o₂ o₁ := by
    refine (d.baseSep_pop_pop_iff R ho₂ ho₁).mpr ⟨ho₂_not, ho₁_not,
      (RelSome_iff R _ _).mpr ⟨t₁, t₂, ho₁_st, ho₂_st, hR₁₂⟩, ?_⟩
    rintro ⟨u', hu'_not, hu', hmiss_o₁_u', hu'_o₂⟩
    apply hnot_o₁_u₂
    refine (sepRefl_iff _ _ _).mpr
      (Or.inr ((d.baseSep_pop_push_iff R ho₁ hu₂).mpr ⟨ho₁_not, hu₂_not, ?_⟩))
    have hu'_u₂ : RelSome (sepRefl R) (d.absStampOf u') (d.absStampOf u₂) := by
      rw [hu₂o₂.eq]
      exact hu'_o₂
    exact ⟨u', hu'_not, hu', hmiss_o₁_u', hu'_u₂⟩
  have ho₂_closed : o₂ ∈ H.closedSet (constraintRel d.baseVis (d.baseSep R)) :=
    H.closedSet_downward_closed ho₁D.1 ((constraintRel_iff _ _ _ _).mpr (Or.inr hsep_o₂_o₁))
  exact ⟨o₂, ⟨ho₂_closed, ho₂_not⟩, ho₂,
    (d.baseVis_iff u₂ o₂).mpr ⟨hu₂_not, ho₂_not, hu₂, ho₂, hu₂o₂⟩, hsep_o₂_o₁⟩

private theorem base_no_future_dependence {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) :
    let D := H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet
    ∀ x y : ↥D,
      Relation.TransGen (fun a b : ↥D => constraintRel d.baseVis (d.baseSep R) a.1 b.1) x y →
      ¬ H.returnsBeforeEq y.1 x.1 := by
  intro D x y htrans
  have htrans' : Relation.TransGen (constraintRel d.baseVis (d.baseSep R)) x.1 y.1 := by
    induction htrans with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.tail ih hbc
  intro hrbeq
  rcases (ConcurrentHistory.returnsBeforeEq_iff H y.1 x.1).mp hrbeq with heq | hrb
  · rw [heq] at htrans'
    rcases base_transitive_closure hinv htrans' with
      ⟨_, _, hR⟩ | ⟨hx_push, hx_pop, _⟩ | ⟨hx_pop, hx_push, _⟩ |
      ⟨_, _, ⟨_, _, _, hmiss, hu'x⟩ | ⟨hR, _⟩⟩
    · exact relSome_R_irrefl hinv.key.R_irrefl hR
    · exact not_isPushEvent_and_isPopEvent H x.1 ⟨hx_push, hx_pop⟩
    · exact not_isPushEvent_and_isPopEvent H x.1 ⟨hx_push, hx_pop⟩
    · rcases (d.misses_iff R x.1 _).mp hmiss with ⟨_, _, _, _, hRxu', _⟩
      exact relSome_R_irrefl hinv.key.R_irrefl
        (relSome_R_sepRefl hinv.key.R_trans hRxu' hu'x)
    · exact relSome_R_irrefl hinv.key.R_irrefl hR
  · have hprec_yx := base_closed_prec_implies_span_prec hinv.structural y.2 x.2 hrb
    rcases (RelSome_iff Span.precedes _ _).mp hprec_yx with ⟨sy, sx, hsy, hsx, hsy_sx⟩
    rw [Span.precedes_iff] at hsy_sx
    have hsx_ord := (Span.IsOrdered_iff sx).mp (hinv.structural.start_le_end_span x.1 sx hsx)
    have hsy_ord := (Span.IsOrdered_iff sy).mp (hinv.structural.start_le_end_span y.1 sy hsy)
    rcases base_transitive_closure hinv htrans' with
      ⟨hx_push, hy_push, hRxy⟩ | ⟨hx_push, hy_pop, hcase2⟩ |
      ⟨hx_pop, hy_push, u', _, _, hmiss_xu', hu'y⟩ | ⟨hx_pop, hy_pop, hcase4⟩
    · have hRyx := hinv.key.disjoint_push y.1 x.1 hy_push hx_push hprec_yx
      exact relSome_R_irrefl hinv.key.R_irrefl (relSome_R_trans hinv.key.R_trans hRxy hRyx)
    · have hy_some : (d.absStampOf y.1).isSome := by
        rcases hcase2 with h | ⟨h, _⟩
        · exact h.isSome_right
        · exact h.isSome_left
      rcases eq_id_implies_eq_timestamp_pop hinv.structural hy_pop y.2.2 hy_some with
        ⟨u_y, _, hu_y_push, huy_eq, huy_prec⟩
      rcases (RelSome_iff Span.precedes _ _).mp huy_prec with ⟨su_y, sy', hsu_y, hsy', hsu_sy⟩
      rw [Span.precedes_iff] at hsu_sy
      have hsy_eq : sy' = sy := Option.some.inj (hsy'.symm.trans hsy)
      subst sy'
      have huy_x_prec : RelSome Span.precedes (d.spanOf u_y) (d.spanOf x.1) :=
        (RelSome_iff Span.precedes _ _).mpr
          ⟨su_y, sx, hsu_y, hsx, (Span.precedes_iff _ _).mpr
            (lt_trans hsu_sy (lt_of_le_of_lt hsy_ord hsy_sx))⟩
      have hRuy_x := hinv.key.disjoint_push u_y x.1 hu_y_push hx_push huy_x_prec
      have hRyx : RelSome R (d.absStampOf y.1) (d.absStampOf x.1) := by
        rw [← huy_eq.eq]
        exact hRuy_x
      rcases hcase2 with hSxy | ⟨_, hno_yx⟩
      · exact relSome_R_irrefl hinv.key.R_irrefl (relSome_R_sepRefl hinv.key.R_trans hRyx hSxy)
      · rcases Option.isSome_iff_exists.mp hRyx.isSome_right with ⟨ax, hxs⟩
        rcases negated_miss hinv y.2.2 x.2.2 hy_pop hx_push hno_yx
          (relSome_sepRefl_of_eqSome (eqSome_of_some_eq hxs hxs)) hRyx with
          ⟨o_x, _, ho_x, hxo_eq, hox_y_end⟩
        rcases (EqSome_iff _ _).mp hxo_eq with ⟨ax', hxs', hoxs⟩
        have hid_xo : EqSome (d.nodeId x.1) (d.nodeId o_x) :=
          eqSome_of_some_eq ((d.absStampOf_eq_some_iff x.1 ax').mp hxs').1
            ((d.absStampOf_eq_some_iff o_x ax').mp hoxs).1
        rcases eq_id_implies_eq_timestamp hinv.structural hx_push ho_x (Or.inl x.2.2) hid_xo with
          ⟨hxo_prec, _⟩
        rcases (RelSome_iff Span.precedes _ _).mp hxo_prec with ⟨sx', so_x, hsx', hso_x, hsx_sox⟩
        rw [Span.precedes_iff] at hsx_sox
        have hsx_eq : sx' = sx := Option.some.inj (hsx'.symm.trans hsx)
        subst sx'
        have hso_ord :=
          (Span.IsOrdered_iff so_x).mp (hinv.structural.start_le_end_span o_x so_x hso_x)
        rcases (RelSome_iff _ _ _).mp hox_y_end with ⟨so_x', sy', hso_x', hsy', hsox_sy⟩
        have hso_eq : so_x' = so_x := Option.some.inj (hso_x'.symm.trans hso_x)
        have hsy_eq2 : sy' = sy := Option.some.inj (hsy'.symm.trans hsy)
        subst so_x'; subst sy'
        exact lt_irrefl sx.startRep
          (lt_of_le_of_lt hsx_ord (lt_trans hsx_sox
            (lt_of_le_of_lt hso_ord (lt_trans hsox_sy hsy_sx))))
    · rcases ((d.misses_iff R x.1 u').mp hmiss_xu') with ⟨_, _, _, hu'_push, _, _⟩
      rcases (RelSome_iff _ _ _).mp (hinv.key.misses_are_late x.1 u' hmiss_xu') with
        ⟨sx', su', hsx', hsu', hsx_su'⟩
      have hsx_eq : sx' = sx := Option.some.inj (hsx'.symm.trans hsx)
      subst sx'
      have hy_u'_prec : RelSome Span.precedes (d.spanOf y.1) (d.spanOf u') :=
        (RelSome_iff Span.precedes _ _).mpr
          ⟨sy, su', hsy, hsu', (Span.precedes_iff _ _).mpr (lt_trans hsy_sx hsx_su')⟩
      have hRyu' := hinv.key.disjoint_push y.1 u' hy_push hu'_push hy_u'_prec
      exact relSome_R_irrefl hinv.key.R_irrefl (relSome_R_sepRefl hinv.key.R_trans hRyu' hu'y)
    · rcases hcase4 with ⟨u', _, _, hmiss_xu', hu'y⟩ | ⟨hRyx, hno_yx⟩
      · rcases ((d.misses_iff R x.1 u').mp hmiss_xu') with ⟨_, _, _, hu'_push, _, _⟩
        rcases (RelSome_iff _ _ _).mp (hinv.key.misses_are_late x.1 u' hmiss_xu') with
          ⟨sx', su', hsx', hsu', hsx_su'⟩
        have hsx_eq : sx' = sx := Option.some.inj (hsx'.symm.trans hsx)
        subst sx'
        rcases eq_id_implies_eq_timestamp_pop hinv.structural hy_pop y.2.2 hu'y.isSome_right with
          ⟨u_y, _, hu_y_push, huy_eq, huy_prec⟩
        rcases (RelSome_iff Span.precedes _ _).mp huy_prec with ⟨su_y, sy', hsu_y, hsy', hsu_sy⟩
        rw [Span.precedes_iff] at hsu_sy
        have hsy_eq : sy' = sy := Option.some.inj (hsy'.symm.trans hsy)
        subst sy'
        have huy_u'_prec : RelSome Span.precedes (d.spanOf u_y) (d.spanOf u') :=
          (RelSome_iff Span.precedes _ _).mpr
            ⟨su_y, su', hsu_y, hsu', (Span.precedes_iff _ _).mpr
              (lt_trans hsu_sy (lt_of_le_of_lt hsy_ord (lt_trans hsy_sx hsx_su')))⟩
        have hRuy_u' := hinv.key.disjoint_push u_y u' hu_y_push hu'_push huy_u'_prec
        have hRyu' : RelSome R (d.absStampOf y.1) (d.absStampOf u') := by
          rw [← huy_eq.eq]
          exact hRuy_u'
        exact relSome_R_irrefl hinv.key.R_irrefl (relSome_R_sepRefl hinv.key.R_trans hRyu' hu'y)
      · rcases eq_id_implies_eq_timestamp_pop hinv.structural hx_pop x.2.2 hRyx.isSome_right with
          ⟨u_x, hu_x_not, hu_x_push, hux_eq, _⟩
        have hRy_ux : RelSome R (d.absStampOf y.1) (d.absStampOf u_x) := by
          rw [hux_eq.eq]
          exact hRyx
        rcases negated_miss hinv y.2.2 hu_x_not hy_pop hu_x_push hno_yx
          (relSome_sepRefl_of_eqSome hux_eq) hRy_ux with ⟨o_x, _, ho_x, hux_ox, hox_y_end⟩
        have hox_eq : o_x = x.1 :=
          pop_absStampOf_injective hinv.structural ho_x hx_pop (hux_ox.symm.trans hux_eq)
        subst o_x
        rcases (RelSome_iff _ _ _).mp hox_y_end with ⟨sx', sy', hsx', hsy', hsx_sy⟩
        have hsx_eq : sx' = sx := Option.some.inj (hsx'.symm.trans hsx)
        have hsy_eq : sy' = sy := Option.some.inj (hsy'.symm.trans hsy)
        subst sx'; subst sy'
        exact lt_irrefl sx.startRep
          (lt_of_le_of_lt hsx_ord (lt_trans hsx_sy hsy_sx))

private theorem base_return_completion {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) :
    let D := H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet
    ∀ x ∈ D, ∃ v : StackOut Val,
      stackPostPred H D d.baseVis (d.baseSep R) x v ∧ (x ∈ H.terminatedSet →
        H.output x = some v) := by
  intro D x hxD
  have hspan_x := base_closed_implies_defined_span hinv.structural hxD
  rcases hinv.structural.span_implies_all_props x hspan_x with ⟨_, hid_x, _⟩
  rcases isPushEvent_or_isPopEvent H x with hx_push | hx_pop
  · refine ⟨.unit, (stackPostPred_push_iff H D _ _ hx_push .unit).mpr rfl, ?_⟩
    intro hx_term
    exact (hinv.structural.terminated_implies_span_and_out x hx_term).2.trans
      (hinv.structural.push_spanOut x hx_push hid_x)
  · rcases hinv.structural.pop_takes_push x hx_pop hid_x with ⟨u, a, hop_u, hid_ux, hspanOut_x⟩
    have hu_push : isPushEvent H u := isPushEvent_of_op hop_u
    have hu_not : u ∉ d.elimSet :=
      (not_mem_elimSet_iff_of_eq_nodeId hinv.structural hu_push hx_pop hid_ux).mpr hxD.2
    rcases eq_id_implies_eq_timestamp hinv.structural hu_push hx_pop (Or.inr hxD.2) hid_ux with
      ⟨_, habs_ux⟩
    have hvis_ux : d.baseVis u x :=
      (d.baseVis_iff u x).mpr ⟨hu_not, hxD.2, hu_push, hx_pop, habs_ux⟩
    have hu_closed : u ∈ H.closedSet (constraintRel d.baseVis (d.baseSep R)) :=
      H.closedSet_downward_closed hxD.1 ((constraintRel_iff _ _ _ _).mpr (Or.inl hvis_ux))
    refine ⟨.val a,
      (stackPostPred_pop_val_iff H D _ _ hx_pop a).mpr ⟨u, ⟨hu_closed, hu_not⟩, hop_u, hvis_ux⟩, ?_⟩
    intro hx_term
    exact (hinv.structural.terminated_implies_span_and_out x hx_term).2.trans hspanOut_x

/-- Under `TSStackInvariants`, the base visibility relation `d.baseVis` and base separation
relation `d.baseSep R` satisfy the concurrent visibility-style stack axioms on
`H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet`. -/
theorem base_visAxiomsOn {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) :
    StackVisAxiomsOn H (H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet)
      d.baseVis (d.baseSep R) where
  concurrent_lifo := base_concurrent_lifo hinv
  pop_uniqueness := fun _ _ _ _ _ _ _ ho₁ ho₂ hvis₁ hvis₂ =>
    pop_absStampOf_injective hinv.structural ho₁ ho₂
      (((d.baseVis_iff _ _).mp hvis₁).2.2.2.2.symm.trans
        ((d.baseVis_iff _ _).mp hvis₂).2.2.2.2)
  no_future_dependence := base_no_future_dependence hinv
  return_completion := base_return_completion hinv

/-- If `H.terminatedSet` is disjoint from `d.elimSet`, then `StackVisAxioms` holds at the base
level under `TSStackInvariants`. -/
theorem base_visAxioms_of_disjoint {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) (hdisj : Disjoint H.terminatedSet d.elimSet) :
    StackVisAxioms H d.baseVis (d.baseSep R) := by
  rw [StackVisAxioms_iff]
  have hset : H.closedSet (constraintRel d.baseVis (d.baseSep R)) \ d.elimSet =
      H.closedSet (constraintRel d.baseVis (d.baseSep R)) := by
    ext x
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxel => ?_⟩⟩
    rcases (H.mem_closedSet_iff (constraintRel d.baseVis (d.baseSep R)) x).mp hx with ⟨t, ht, hxt⟩
    rcases Relation.ReflTransGen.cases_head hxt with rfl | ⟨z, hxz, _⟩
    · exact Set.disjoint_left.mp hdisj ht hxel
    · exact (baseConstraintRel_not_mem_elimSet hxz).1 hxel
  rw [← hset]
  exact base_visAxiomsOn hinv

/-- If `d.elimSet = ∅`, then `StackVisAxioms` holds at the base level under
`TSStackInvariants`. -/
theorem base_visAxioms_of_elimSet_empty {d : TSStackTrace H clock Id τ}
    {R : Order.AbstractTimestamp Id τ → Order.AbstractTimestamp Id τ → Prop}
    (hinv : TSStackInvariants d R) (helim : d.elimSet = ∅) :
    StackVisAxioms H d.baseVis (d.baseSep R) :=
  base_visAxioms_of_disjoint hinv (by rw [helim]; exact disjoint_bot_right)

end BaseDomain

/-! ### Non-vacuity witness -/

private def witnessBaseClock : RepClock ℕ := ⟨id, strictMono_id⟩

private theorem witnessBaseClock_time (n : ℕ) : witnessBaseClock.time n = n := rfl

private def witnessBaseHistory {Val : Type u} (v : Val) :
    ConcurrentHistory (Fin 2) (StackOp Val) (StackOut Val) where
  op := ![.push v, .pop]
  startTime := ![0, 2]
  endTime := ![some 1, some 3]
  output := ![some .unit, some (.val v)]
  start_le_end := by
    intro e t ht
    fin_cases e
    · simp at ht ⊢
    · simp at ht ⊢; omega
  output_isSome_iff := by intro e; fin_cases e <;> simp

private def witnessBaseData {Val : Type u} (v : Val) :
    TSStackTrace (witnessBaseHistory v) witnessBaseClock ℕ ℕ where
  spanOf := ![some ⟨0, 1⟩, some ⟨2, 3⟩]
  nodeId := ![some 0, some 0]
  stampOf := ![some 0, some 0]
  spanOut := ![some .unit, some (.val v)]

private theorem witnessBase_isPush_eq_zero {Val : Type u} (v : Val) {e : Fin 2}
    (h : isPushEvent (witnessBaseHistory v) e) : e = 0 := by
  fin_cases e
  · rfl
  · rw [isPushEvent_def] at h; exact False.elim (StackOp.isPush_pop h)

private theorem witnessBase_isPop_eq_one {Val : Type u} (v : Val) {e : Fin 2}
    (h : isPopEvent (witnessBaseHistory v) e) : e = 1 := by
  fin_cases e
  · rw [isPopEvent_def] at h; exact False.elim (StackOp.isPop_push v h)
  · rfl

private theorem witnessBase_absStampOf {Val : Type u} (v : Val) (e : Fin 2) :
    (witnessBaseData v).absStampOf e = some ⟨0, 0⟩ := by
  fin_cases e <;> rw [TSStackTrace.absStampOf_def] <;> rfl

private theorem witnessBase_elimSet_empty {Val : Type u} (v : Val) :
    (witnessBaseData v).elimSet = ∅ := by
  ext x
  simp only [TSStackTrace.mem_elimSet_iff, TSStackTrace.elimPair_iff, Set.mem_empty_iff_false,
    iff_false, not_exists, not_or, not_and]
  intro y
  refine ⟨fun hu hy _ hrb => ?_, fun hy hx _ hrb => ?_⟩
  · have hu0 := witnessBase_isPush_eq_zero v hu
    have hy1 := witnessBase_isPop_eq_one v hy
    subst hu0; subst hy1
    exact hrb ((ConcurrentHistory.returnsBefore_iff _ _ _).mpr ⟨1, rfl,
      by simp [witnessBaseHistory]⟩)
  · have hy0 := witnessBase_isPush_eq_zero v hy
    have hx1 := witnessBase_isPop_eq_one v hx
    subst hy0; subst hx1
    exact hrb ((ConcurrentHistory.returnsBefore_iff _ _ _).mpr ⟨1, rfl,
      by simp [witnessBaseHistory]⟩)

private theorem witnessBase_invariants {Val : Type u} (v : Val) :
    TSStackInvariants (witnessBaseData v) Order.AbstractTimestamp.lt := by
  refine
    { structural :=
        { pop_not_precedes_push := ?_, start_le_end_span := ?_, timestamps_equal := ?_
          pop_id_implies_span := ?_, stamp_implies_span := ?_,
          terminated_implies_span_and_out := ?_, span_implies_all_props := ?_,
          span_injective := ?_, endRep_injective := ?_, push_id_injective := ?_,
          pop_id_injective := ?_, start_le_span_start := ?_, span_end_le_end := ?_,
          pop_takes_push := ?_, push_spanOut := ?_ }
      key :=
        { R_irrefl := Order.AbstractTimestamp.lt_irrefl
          R_trans := fun _ _ _ => Order.AbstractTimestamp.lt_trans
          R_popTotal := ?_, disjoint_push := ?_, misses_are_late := ?_ } }
  · intro u o hu ho _ s hs
    have hu0 := witnessBase_isPush_eq_zero v hu; have ho1 := witnessBase_isPop_eq_one v ho
    subst hu0; subst ho1
    have hs' : s = ⟨2, 3⟩ := Option.some.inj hs.symm
    subst hs'; rw [witnessBaseClock_time]; simp [witnessBaseHistory]
  · intro x s hs
    fin_cases x <;>
      (have hs' : s = _ := Option.some.inj hs.symm; subst hs'; rw [Span.IsOrdered_iff]; decide)
  · intro u o hu ho _ _
    have hu0 := witnessBase_isPush_eq_zero v hu; have ho1 := witnessBase_isPop_eq_one v ho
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
    exact (witnessBase_isPush_eq_zero v hu₁).trans (witnessBase_isPush_eq_zero v hu₂).symm
  · intro o₁ o₂ ho₁ ho₂ _
    exact (witnessBase_isPop_eq_one v ho₁).trans (witnessBase_isPop_eq_one v ho₂).symm
  · intro x s hs
    fin_cases x <;>
      (have hs' : s = _ := Option.some.inj hs.symm; subst hs'; rw [witnessBaseClock_time]
       simp [witnessBaseHistory])
  · intro x t s ht hs
    fin_cases x
    · have ht' : t = 1 := Option.some.inj ht.symm
      have hs' : s = ⟨0, 1⟩ := Option.some.inj hs.symm
      subst ht'; subst hs'; rw [witnessBaseClock_time]
    · have ht' : t = 3 := Option.some.inj ht.symm
      have hs' : s = ⟨2, 3⟩ := Option.some.inj hs.symm
      subst ht'; subst hs'; rw [witnessBaseClock_time]
  · intro o ho _
    have ho1 := witnessBase_isPop_eq_one v ho; subst ho1
    exact ⟨0, v, rfl, (EqSome_some_some 0 0).mpr rfl, rfl⟩
  · intro u hu _
    have hu0 := witnessBase_isPush_eq_zero v hu; subst hu0; rfl
  · rw [TSStackTrace.PopTotal_iff]
    intro u₁ u₂ _ _ _ _ hu₁ hu₂ _ _ t₁ t₂ ht₁ ht₂
    have h1 := witnessBase_isPush_eq_zero v hu₁; have h2 := witnessBase_isPush_eq_zero v hu₂
    subst h1; subst h2; exact Or.inr (Or.inr (Option.some.inj (ht₁.symm.trans ht₂)))
  · intro u₁ u₂ hu₁ hu₂ hprec
    have h1 := witnessBase_isPush_eq_zero v hu₁; have h2 := witnessBase_isPush_eq_zero v hu₂
    subst h1; subst h2
    rcases (RelSome_iff Span.precedes _ _).mp hprec with ⟨s₁, s₂, hs₁, hs₂, hlt⟩
    have h1' : s₁ = ⟨0, 1⟩ := Option.some.inj hs₁.symm
    have h2' : s₂ = ⟨0, 1⟩ := Option.some.inj hs₂.symm
    subst h1'; subst h2'; rw [Span.precedes_iff] at hlt; exact absurd hlt (by decide)
  · intro o u hmiss
    rcases (TSStackTrace.misses_iff (witnessBaseData v) Order.AbstractTimestamp.lt o u).mp
      hmiss with ⟨_, _, _, _, hrel, _⟩
    rw [witnessBase_absStampOf v o, witnessBase_absStampOf v u, RelSome_some_some] at hrel
    exact (Order.AbstractTimestamp.lt_irrefl _ hrel).elim

/-- Concrete two-event execution witness establishing joint satisfiability of `TSStackInvariants`
and base-level `StackVisAxioms` with `Order.AbstractTimestamp.lt`. -/
theorem exists_base_visAxioms_witness {Val : Type u} (v : Val) :
    ∃ (H : ConcurrentHistory (Fin 2) (StackOp Val) (StackOut Val))
      (d : TSStackTrace H ⟨id, strictMono_id⟩ ℕ ℕ),
      TSStackInvariants d Order.AbstractTimestamp.lt ∧
      StackVisAxioms H d.baseVis (d.baseSep Order.AbstractTimestamp.lt) :=
  ⟨witnessBaseHistory v, witnessBaseData v, witnessBase_invariants v,
    base_visAxioms_of_elimSet_empty (witnessBase_invariants v) (witnessBase_elimSet_empty v)⟩

end Distributed.Stack
