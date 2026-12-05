module

public import TauCeti.Combinatorics.Network.CutSubmodular
public import TauCeti.Combinatorics.Network.MinimumCut.Residual
public import TauCeti.Combinatorics.Network.MixedCapacity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Unit-Capacity Sink-Adjacent Vertex Star Insertion

Theory of inserting a unit-capacity sink-adjacent vertex `none : Option V` fed by candidate star
arcs `(some i, none)` (`i ∈ S`) and `(none, some t)` over `TauCeti.SplitHom`,
`TauCeti.ResidualHom`, `TauCeti.Flow.mixedSplitEquiv`, and `TauCeti.TerminalCut.smallest`,
verified under standard Lean axioms.

## Main declarations

- **Star-inserted network & mixed-cut API**: `StarHom`, `instFintypeStarHom`, `StarHom.orig`,
  `StarHom.star`, `StarHom.sink`, `StarHom.eq_star`, `StarHom.eq_sink`, `starArcCap`,
  `starArcCap_orig`, `starArcCap_star`, `starArcCap_sink`, `starArcCap_nonneg`, `starVertCap`,
  `starVertCap_some`, `starVertCap_none`, `starVertCap_nonneg`, `IsMaxMixedFlow`,
  `isMaxMixedFlow_def`, `isMaxMixedFlow_iff`, `mixedCutVal`, `mixedCutVal_def`,
  `mixedCutVal_le_arrowSum`, `val_le_mixedCutVal`, `exists_isMaxMixedFlow`,
  `IsMaxMixedFlow.val_eq_mixedCutVal`, `canonicalSplitMinCut`, `mem_canonicalSplitMinCut_iff`,
  `unsaturatedCutEntries`, `mem_unsaturatedCutEntries_iff`.
- **Bounds, monotonicity & single-arc subplan extraction**: `liftBaseFlow`, `val_liftBaseFlow`,
  `liftBaseFlow_orig`, `liftBaseFlow_star`, `liftBaseFlow_sink`,
  `respectsVertexCapacity_liftBaseFlow`, `liftStarSubFlow`, `val_liftStarSubFlow`,
  `unitStar_flow_le_add_one`, `unitStar_mono`, `mixedCutVal_le_unitStar`,
  `unitStar_mixedCutVal_le_add_one`, `exists_unitStar_single_arc_subplan`.
- **Canonical residual min-cut containment & repaired cut-entry theorem**:
  `unitStar_canonicalSplitMinCut_eq_of_eq`, `unitStar_canonicalSplitMinCut_subset`,
  `unitStar_cut_entry_sourceSide`, `unitStar_unsaturatedCutEntries_eq_empty_of_eq`,
  `unitStar_unsaturatedCutEntries_card_le_one`.
- **Sharpness witness**: `exists_unitStar_saturated_cut_entry_ge_two`.
-/

public section
namespace Optimization.NetworkInterdiction
open Finset TauCeti
universe u v w

/-! ### 1. Star-inserted arrow family, capacities, and canonical cuts -/
section StarHomDefs
variable {V : Type u} (Q : V → V → Type v) (t : V)
/-- Arrow family adjoining `none : Option V` with star arcs `some i → none` and `none → some t`. -/
abbrev StarHom : Option V → Option V → Type v
  | some x, some y => Q x y | some _, none => PUnit.{v + 1}
  | none, some y => { _u : PUnit.{v + 1} // y = t } | none, none => PEmpty

/-- Finite arrow instances for `StarHom Q t`. -/
instance instFintypeStarHom [DecidableEq V] [∀ x y, Fintype (Q x y)] :
    ∀ x y, Fintype (StarHom Q t x y) := fun x y ↦ by
  rcases x with _ | x <;> rcases y with _ | y <;> dsimp [StarHom] <;> infer_instance
namespace StarHom
variable {Q} {t}
/-- Lift an original arrow `e : Q x y` into `StarHom Q t`. -/
@[expose] def orig {x y : V} (e : Q x y) : StarHom Q t (some x) (some y) := e

/-- Candidate star attachment arrow from `some i` to `none`. -/
@[expose] def star (t i : V) : StarHom Q t (some i) none := PUnit.unit

/-- Sink-adjacent arrow from `none` to `some t`. -/
@[expose] def sink (t : V) : StarHom Q t none (some t) := ⟨PUnit.unit, rfl⟩

/-- Every arrow from `some i` to `none` equals `StarHom.star t i`. -/
theorem eq_star (i : V) (e : StarHom Q t (some i) none) : e = star t i := rfl

/-- Every arrow from `none` to `some t` equals `StarHom.sink t`. -/
theorem eq_sink (e : StarHom Q t none (some t)) : e = sink t := Subtype.ext rfl
end StarHom
end StarHomDefs
section Capacities
variable {V : Type u} {Q : V → V → Type v} {K : Type w}
section
variable [Zero K] [DecidableEq V] {t : V}
/-- Arc capacities on `StarHom Q t` for active star attachment set `S'`. -/
def starArcCap (uArc : Assignment Q K) (S' : Finset V) (uStar : V → K) (uSink : K) :
    Assignment (StarHom Q t) K
  | some _, some _, e => uArc e | some i, none, _ => if i ∈ S' then uStar i else 0
  | none, some _, _ => uSink | none, none, e => e.elim
section
variable (uArc : Assignment Q K) (S' : Finset V) (uStar : V → K) (uSink : K)
@[simp, grind =] theorem starArcCap_orig {x y : V} (e : Q x y) :
    starArcCap uArc S' uStar uSink (StarHom.orig (t := t) e) = uArc e := by rfl

@[simp, grind =] theorem starArcCap_star (i : V) : starArcCap uArc S' uStar uSink
    (StarHom.star (Q := Q) t i) = if i ∈ S' then uStar i else 0 := by rfl

@[simp, grind =] theorem starArcCap_sink :
    starArcCap uArc S' uStar uSink (StarHom.sink (Q := Q) t) = uSink := by rfl
end
/-- Nonnegativity of `starArcCap` from nonnegativity of base, active star, and sink capacities. -/
theorem starArcCap_nonneg [Preorder K] {uArc : Assignment Q K} (huArc : 0 ≤ uArc) {S' : Finset V}
    {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K} (huSink : 0 ≤ uSink) :
    0 ≤ starArcCap (t := t) uArc S' uStar uSink := fun x y e ↦ by
  rcases x with _ | x <;> rcases y with _ | _
  exacts [e.elim, huSink, (by dsimp [starArcCap]; split_ifs with h <;> [exact huStar x h; rfl]),
    huArc _ _ e]
end
/-- Vertex capacities on `Option V`: `c v` on `some v` and unit capacity `1` on `none`. -/
def starVertCap [One K] (c : V → K) : Option V → K | some v => c v | none => 1

@[simp, grind =] theorem starVertCap_some [One K] (c : V → K) (v : V) :
    starVertCap c (some v) = c v := by rfl

@[simp, grind =] theorem starVertCap_none [One K] (c : V → K) : starVertCap c none = 1 := by rfl

/-- Nonnegativity of `starVertCap` on nonterminal vertices of `Option V`. -/
theorem starVertCap_nonneg [Zero K] [One K] [Preorder K] [ZeroLEOneClass K] {c : V → K} {s t : V}
    (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) :
    ∀ x : Option V, x ≠ some s → x ≠ some t → 0 ≤ starVertCap c x
  | none, _, _ => zero_le_one
  | some v, hs, ht => hc v (mt (congrArg some) hs) (mt (congrArg some) ht)
end Capacities
section ArrowCalc
variable {V : Type u} {Q : V → V → Type v} {K : Type w} [Fintype V] [DecidableEq V]
  [∀ x y, Fintype (Q x y)]
private lemma arrowSum_star_univ_none [AddCommMonoid K] {t : V} (f : Assignment (StarHom Q t) K) :
    arrowSum f univ ({none} : Finset (Option V)) = ∑ i : V, f (StarHom.star t i) := by
  simp only [arrowSum_def, sum_singleton, Fintype.sum_option, Fintype.sum_empty, zero_add]
  exact sum_congr rfl fun i _ ↦ Fintype.sum_eq_single _ fun _ h ↦ (h (StarHom.eq_star i _)).elim

private lemma excessAt_star_none [AddCommGroup K] {t : V} (f : Assignment (StarHom Q t) K) :
    excessAt f none = (∑ i : V, f (StarHom.star t i)) - f (StarHom.sink t) := by
  rw [excessAt_eq_arrowSum_sub, arrowSum_star_univ_none]
  simp only [arrowSum_def, sum_singleton, Fintype.sum_option, Fintype.sum_empty, zero_add]
  rw [Fintype.sum_eq_single t (fun _ h ↦ sum_eq_zero fun e _ ↦ (h e.2).elim),
    Fintype.sum_eq_single (StarHom.sink t) fun _ h ↦ (h (StarHom.eq_sink _)).elim]

private lemma arrowSum_star_univ_some [AddCommMonoid K] {t : V} (f : Assignment (StarHom Q t) K)
    (v : V) : arrowSum f univ ({some v} : Finset (Option V)) = (if v = t then f (StarHom.sink t)
      else 0) + arrowSum (Q := Q) (fun _ _ e ↦ f (StarHom.orig (t := t) e)) univ {v} := by
  simp only [arrowSum_def, sum_singleton, Fintype.sum_option]; congr 1; split_ifs with h
  · subst h; exact Fintype.sum_eq_single _ fun _ he ↦ (he (StarHom.eq_sink _)).elim
  · exact sum_eq_zero fun e _ ↦ (h e.2).elim

private lemma arrowSum_star_some_univ [AddCommMonoid K] {t : V} (f : Assignment (StarHom Q t) K)
    (v : V) : arrowSum f ({some v} : Finset (Option V)) univ = f (StarHom.star t v) +
      arrowSum (Q := Q) (fun _ _ e ↦ f (StarHom.orig (t := t) e)) {v} univ := by
  simp only [arrowSum_def, sum_singleton, Fintype.sum_option]
  rw [Fintype.sum_eq_single (StarHom.star t v) fun _ h ↦ (h (StarHom.eq_star v _)).elim]; rfl

private lemma excessAt_star_some [AddCommGroup K] {t : V} (f : Assignment (StarHom Q t) K)
    (v : V) : excessAt f (some v) = excessAt (Q := Q) (fun _ _ e ↦ f (StarHom.orig (t := t) e)) v +
      (if v = t then f (StarHom.sink t) else 0) - f (StarHom.star t v) := by
  rw [excessAt_eq_arrowSum_sub, arrowSum_star_univ_some, arrowSum_star_some_univ,
    excessAt_eq_arrowSum_sub]; abel
end ArrowCalc
section MixedCutAndCanonical
variable {V : Type u} {Q : V → V → Type v} {K : Type w} [Fintype V] [∀ x y, Fintype (Q x y)]
  [AddCommGroup K]
/-- Flow `f` maximizes `val` among flows respecting vertex capacities `c`. -/
def IsMaxMixedFlow [PartialOrder K] (uArc : Assignment Q K) (c : V → K) (s t : V)
    (f : Flow uArc s t) : Prop :=
  f.RespectsVertexCapacity c ∧ ∀ g : Flow uArc s t, g.RespectsVertexCapacity c → g.val ≤ f.val

lemma isMaxMixedFlow_def [PartialOrder K] (uArc : Assignment Q K) (c : V → K) (s t : V)
    (f : Flow uArc s t) : IsMaxMixedFlow uArc c s t f = (f.RespectsVertexCapacity c ∧
      ∀ g : Flow uArc s t, g.RespectsVertexCapacity c → g.val ≤ f.val) := by rfl

@[simp, grind =] theorem isMaxMixedFlow_iff [PartialOrder K] {uArc : Assignment Q K} {c : V → K}
    {s t : V} {f : Flow uArc s t} : IsMaxMixedFlow uArc c s t f ↔ f.RespectsVertexCapacity c ∧
      ∀ g : Flow uArc s t, g.RespectsVertexCapacity c → g.val ≤ f.val := Iff.rfl
variable [DecidableEq V] [LinearOrder K]
/-- Minimum split-cut capacity between `(s, true)` and `(t, false)` for mixed capacities. -/
noncomputable def mixedCutVal (uArc : Assignment Q K) (c : V → K) (s t : V) : K :=
  TerminalCut.minimumValue (A := {(s, true)}) (B := {(t, false)}) (fun S : Finset (V × Bool) ↦
    arrowSum (SplitHom.assignment uArc (mixedSplitCapacity uArc c s t)) S Sᶜ) (by simp)

lemma mixedCutVal_def (uArc : Assignment Q K) (c : V → K) (s t : V) :
    mixedCutVal uArc c s t = TerminalCut.minimumValue (A := {(s, true)}) (B := {(t, false)})
      (fun S : Finset (V × Bool) ↦
        arrowSum (SplitHom.assignment uArc (mixedSplitCapacity uArc c s t)) S Sᶜ)
      (by simp) := by rfl

/-- Any admissible split cut upper-bounds `mixedCutVal`. -/
theorem mixedCutVal_le_arrowSum {uArc : Assignment Q K} {c : V → K} {s t : V}
    {S : Finset (V × Bool)} (hs : (s, true) ∈ S) (ht : (t, false) ∉ S) :
    mixedCutVal uArc c s t ≤
      arrowSum (SplitHom.assignment uArc (mixedSplitCapacity uArc c s t)) S Sᶜ :=
  TerminalCut.minimumValue_le _ _ (TerminalCut.isAdmissible_singleton.2 ⟨hs, ht⟩)
variable [IsOrderedAddMonoid K]
/-- Any flow respecting `c` has value at most `mixedCutVal uArc c s t`. -/
theorem val_le_mixedCutVal {uArc : Assignment Q K} {c : V → K} {s t : V} (hst : s ≠ t)
    {f : Flow uArc s t} (hf : f.RespectsVertexCapacity c) : f.val ≤ mixedCutVal uArc c s t := by
  obtain ⟨S, hS⟩ := TerminalCut.exists_minimum (A := {(s, true)}) (B := {(t, false)}) (fun S ↦
    arrowSum (SplitHom.assignment uArc (mixedSplitCapacity uArc c s t)) S Sᶜ) (by simp)
  have hA := TerminalCut.isAdmissible_singleton.1 hS.admissible; dsimp only [mixedCutVal]
  rw [((TerminalCut.isMinimum_iff_value_eq _ _).1 hS).2.symm, ← Flow.val_mixedSplitEquiv hst
    ⟨f, hf⟩]; exact (Flow.mixedSplitEquiv hst ⟨f, hf⟩).val_le_arrowSum hA.1 hA.2

/-- Existence of a maximum mixed flow attaining `mixedCutVal uArc c s t`. -/
theorem exists_isMaxMixedFlow (uArc : Assignment Q K) (hcap : 0 ≤ uArc) (c : V → K) {s t : V}
    (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) (hst : s ≠ t) :
    ∃ f : Flow uArc s t, IsMaxMixedFlow uArc c s t f ∧ f.val = mixedCutVal uArc c s t := by
  obtain ⟨g, hg⟩ := Flow.exists_isMaximum (Q := SplitHom Q) (s := (s, true)) (t := (t, false))
    (cap := SplitHom.assignment uArc (mixedSplitCapacity uArc c s t)) (by
      rw [← SplitHom.assignment_zero, SplitHom.assignment_le_assignment_iff]; refine ⟨hcap, fun v ↦
        ?_⟩; by_cases hv : v = s ∨ v = t
      · rw [mixedSplitCapacity_of_eq_or_eq hv]; exact arrowSum_nonneg hcap _ _
      · rw [not_or] at hv; rw [mixedSplitCapacity_of_ne hv.1 hv.2]; exact hc v hv.1 hv.2)
  obtain ⟨S, hs, ht, hv⟩ := hg.exists_val_eq_arrowSum (by simp)
  let f := (Flow.mixedSplitEquiv hst).symm g
  refine ⟨f.1, ⟨f.2, fun h hh ↦ ?_⟩, le_antisymm (val_le_mixedCutVal hst f.2) ?_⟩
  · rw [← Flow.val_mixedSplitEquiv hst f, Equiv.apply_symm_apply, ← Flow.val_mixedSplitEquiv hst
      ⟨h, hh⟩]; exact Flow.isMaximum_iff.1 hg _
  · have hle := TerminalCut.minimumValue_le (fun S ↦ arrowSum (SplitHom.assignment uArc
      (mixedSplitCapacity uArc c s t)) S Sᶜ) (by simp) (TerminalCut.isAdmissible_singleton.2
        ⟨hs, ht⟩)
    rwa [← hv, ← (Flow.mixedSplitEquiv hst).apply_symm_apply g, Flow.val_mixedSplitEquiv] at hle

/-- A maximum mixed flow attains `mixedCutVal uArc c s t`. -/
theorem IsMaxMixedFlow.val_eq_mixedCutVal {uArc : Assignment Q K} (hcap : 0 ≤ uArc)
    {c : V → K} {s t : V} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) (hst : s ≠ t) {f : Flow uArc s t}
    (hf : IsMaxMixedFlow uArc c s t f) : f.val = mixedCutVal uArc c s t := by
  obtain ⟨g, hg, hval⟩ := exists_isMaxMixedFlow uArc hcap c hc hst
  exact le_antisymm (val_le_mixedCutVal hst hf.1) (hval ▸ hf.2 g hg.1)

/-- Canonical (smallest) minimum cut on the split network for `(s, true)` and `(t, false)`. -/
noncomputable def canonicalSplitMinCut (cap : Assignment Q K) (hcap : 0 ≤ cap) (c : V → K)
    {s t : V} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) (_hst : s ≠ t) : Finset (V × Bool) :=
  TerminalCut.smallest (A := {(s, true)}) (B := {(t, false)}) (isSubmodular_outgoingArrowSum
    (Q := SplitHom Q) (SplitHom.assignment cap (mixedSplitCapacity cap c s t)) (by
      rw [← SplitHom.assignment_zero, SplitHom.assignment_le_assignment_iff]; refine ⟨hcap, fun v ↦
        ?_⟩; by_cases hv : v = s ∨ v = t
      · rw [mixedSplitCapacity_of_eq_or_eq hv]; exact arrowSum_nonneg hcap _ _
      · rw [not_or] at hv; rw [mixedSplitCapacity_of_ne hv.1 hv.2]; exact hc v hv.1 hv.2)) (by simp)

private lemma mixedSplitEquiv_isMax_of_isMaxMixed {cap : Assignment Q K} {c : V → K} {s t : V}
    (hst : s ≠ t) {f : Flow cap s t} (hf : IsMaxMixedFlow cap c s t f) :
    (Flow.mixedSplitEquiv hst ⟨f, hf.1⟩).IsMaximum := by
  rw [Flow.isMaximum_iff]; intro g; conv_lhs => rw [← (Flow.mixedSplitEquiv hst).apply_symm_apply g]
  rw [Flow.val_mixedSplitEquiv, Flow.val_mixedSplitEquiv]
  exact hf.2 _ ((Flow.mixedSplitEquiv hst).symm g).2

private lemma mem_canonicalSplitMinCut_of_isMax {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {c : V → K} {s t : V} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) (hst : s ≠ t)
    {g : Flow (SplitHom.assignment cap (mixedSplitCapacity cap c s t)) (s, true) (t, false)}
    (hg : g.IsMaximum) {x : V × Bool} : x ∈ canonicalSplitMinCut cap hcap c hc hst ↔
      PositiveReachable (residualCapacity 0 (SplitHom.assignment cap (mixedSplitCapacity cap c s t))
        g.toFun) (s, true) x := Flow.IsMaximum.mem_smallest_iff (by simp) hg _

/-- Membership in `canonicalSplitMinCut` is positive reachability from `(s, true)`. -/
theorem mem_canonicalSplitMinCut_iff {cap : Assignment Q K} (hcap : 0 ≤ cap) {c : V → K} {s t : V}
    (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) (hst : s ≠ t) {f : Flow cap s t}
    (hf : IsMaxMixedFlow cap c s t f) {x : V × Bool} :
    x ∈ canonicalSplitMinCut cap hcap c hc hst ↔ PositiveReachable (residualCapacity 0
      (SplitHom.assignment cap (mixedSplitCapacity cap c s t))
      (Flow.mixedSplitEquiv hst ⟨f, (isMaxMixedFlow_iff.1 hf).1⟩).toFun) (s, true) x :=
  mem_canonicalSplitMinCut_of_isMax hcap hc hst (mixedSplitEquiv_isMax_of_isMaxMixed hst hf)

/-- Set of `f₀`-unsaturated internal vertices outside `C₀` entering `C₁` after star insertion. -/
noncomputable def unsaturatedCutEntries [One K] [ZeroLEOneClass K] {s t : V}
    (uArc : Assignment Q K) (hcap : 0 ≤ uArc) (c : V → K) (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v)
    (hst : s ≠ t) (S : Finset V) (uStar : V → K) (huStar : ∀ i ∈ S, 0 ≤ uStar i) (uSink : K)
    (huSink : 0 ≤ uSink) (f₀ : Flow uArc s t) : Finset V :=
  let C₀ := canonicalSplitMinCut uArc hcap c hc hst
  let C₁ := canonicalSplitMinCut (starArcCap (t := t) uArc S uStar uSink) (starArcCap_nonneg
    (t := t) hcap huStar huSink) (starVertCap c) (s := some s) (t := some t) (starVertCap_nonneg hc)
    (mt Option.some.inj hst)
  @Finset.filter V (fun v ↦ v ≠ s ∧ v ≠ t ∧ ¬((v, false) ∈ C₀ ∧ (v, true) ∉ C₀) ∧
    arrowSum f₀.toFun univ {v} < c v ∧ (some v, false) ∈ C₁ ∧ (some v, true) ∉ C₁)
    (Classical.decPred _) Finset.univ

@[simp, grind =] theorem mem_unsaturatedCutEntries_iff [One K] [ZeroLEOneClass K] {s t : V}
    {uArc : Assignment Q K} {hcap : 0 ≤ uArc} {c : V → K} {hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v}
    {hst : s ≠ t} {S : Finset V} {uStar : V → K} {huStar : ∀ i ∈ S, 0 ≤ uStar i} {uSink : K}
    {huSink : 0 ≤ uSink} {f₀ : Flow uArc s t} {v : V} :
    v ∈ unsaturatedCutEntries uArc hcap c hc hst S uStar huStar uSink huSink f₀ ↔ v ≠ s ∧ v ≠ t ∧
      ¬((v, false) ∈ canonicalSplitMinCut uArc hcap c hc hst ∧ (v, true) ∉ canonicalSplitMinCut
        uArc hcap c hc hst) ∧ arrowSum f₀.toFun univ {v} < c v ∧ (some v, false) ∈
        canonicalSplitMinCut (starArcCap (t := t) uArc S uStar uSink) (starArcCap_nonneg (t := t)
          hcap huStar huSink) (starVertCap c) (s := some s) (t := some t) (starVertCap_nonneg hc)
          (mt Option.some.inj hst) ∧ (some v, true) ∉ canonicalSplitMinCut (starArcCap (t := t) uArc
        S uStar uSink) (starArcCap_nonneg (t := t) hcap huStar huSink) (starVertCap c) (s := some s)
        (t := some t) (starVertCap_nonneg hc) (mt Option.some.inj hst) := by
  simp [unsaturatedCutEntries]
end MixedCutAndCanonical

/-! ### 2. Unconditional `+1` max-flow bound and monotonicity -/
section BoundAndMono
variable {V : Type u} {Q : V → V → Type v} {K : Type w}
private lemma projWalk_aux {t : V} {a b : Option V} (q : ArrowWalk (StarHom Q t) a b)
    (hq : (none : Option V) ∉ q.vertices) : ∀ x y, a = some x → b = some y →
    ∃ q₀ : ArrowWalk Q x y, (∀ v ∈ q₀.vertices, some v ∈ q.vertices) ∧ ∀ e ∈ q₀.arrows,
      (⟨some e.1, some e.2.1, StarHom.orig e.2.2⟩ : Σ a b, StarHom Q t a b) ∈ q.arrows := by
  let _ : Quiver (Option V) := ⟨StarHom Q t⟩; induction q with
  | nil => rintro x y ha hb; cases Option.some.inj (ha.symm.trans hb)
           exact ⟨.nil x, by simp [ha], by simp⟩
  | @cons z _ q e ih =>
    intro x y ha hb; rcases z with _ | z
    · exact absurd (by rw [ArrowWalk.vertices, Quiver.Path.vertices_cons, List.concat_eq_append,
        List.mem_append]; exact .inl (Quiver.Path.end_mem_vertices q)) hq
    · obtain ⟨q₀, hv, ha'⟩ := ih (fun h ↦ hq <| by rw [ArrowWalk.vertices,
        Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl h) x z ha rfl
      subst hb; refine ⟨q₀.cons e, fun u hu ↦ ?_, fun a ha'' ↦ ?_⟩
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
          at hu ⊢; exact hu.imp (hv u) (congrArg some)
      · rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha'' ⊢
        exact ha''.elim (fun h ↦ .inl (ha' a h)) fun h ↦ .inr (h ▸ rfl)
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] [AddCommGroup K]
/-- Lift a base flow `f₀` on `Q` by zero on all star and sink-adjacent arcs. -/
def liftBaseFlow [PartialOrder K] {s t : V} {uArc : Assignment Q K} {S' : Finset V}
    {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K} (huSink : 0 ≤ uSink)
    (f₀ : Flow uArc s t) : Flow (starArcCap (t := t) uArc S' uStar uSink) (some s) (some t) where
  toFun | some _, some _, e => f₀.toFun e | some _, none, _ => 0
        | none, some _, _ => 0 | none, none, e => e.elim
  mem_Icc := ⟨by rintro (_ | _) (_ | _) e <;> [exact e.elim; rfl; rfl; exact f₀.lower_le e], by
    rintro (_ | x) (_ | _) e; exacts [e.elim, huSink, (by
      dsimp [starArcCap]; split_ifs with h <;> [exact huStar x h; rfl]), f₀.le_upper e]⟩
  conserve := by
    rintro (_ | v) hs ht; · rw [excessAt_star_none]; simp
    · have hvt : v ≠ t := mt (congrArg some) ht; rw [excessAt_star_some]
      simpa [StarHom.orig, hvt] using f₀.conserve v (mt (congrArg some) hs) hvt
  excessAt_sink_nonneg := by
    rw [excessAt_star_some]; simpa [StarHom.orig] using f₀.excessAt_sink_nonneg

@[simp, grind =] theorem val_liftBaseFlow [PartialOrder K] {s t : V} {uArc : Assignment Q K}
    {S' : Finset V} {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K}
    (huSink : 0 ≤ uSink) (f₀ : Flow uArc s t) : (liftBaseFlow huStar huSink f₀).val = f₀.val := by
  rw [BoundedFlow.val_def, BoundedFlow.val_def, excessAt_star_some]
  simp [liftBaseFlow, StarHom.orig]

@[simp, grind =] theorem liftBaseFlow_orig [PartialOrder K] {s t : V} {uArc : Assignment Q K}
    {S' : Finset V} {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K}
    (huSink : 0 ≤ uSink) (f₀ : Flow uArc s t) {x y : V} (e : Q x y) :
    (liftBaseFlow huStar huSink f₀).toFun (StarHom.orig (t := t) e) = f₀.toFun e := by rfl

@[simp, grind =] theorem liftBaseFlow_star [PartialOrder K] {s t : V} {uArc : Assignment Q K}
    {S' : Finset V} {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K}
    (huSink : 0 ≤ uSink) (f₀ : Flow uArc s t) (i : V) :
    (liftBaseFlow huStar huSink f₀).toFun (StarHom.star (Q := Q) t i) = 0 := by rfl

@[simp, grind =] theorem liftBaseFlow_sink [PartialOrder K] {s t : V} {uArc : Assignment Q K}
    {S' : Finset V} {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K}
    (huSink : 0 ≤ uSink) (f₀ : Flow uArc s t) :
    (liftBaseFlow huStar huSink f₀).toFun (StarHom.sink (Q := Q) t) = 0 := by rfl

/-- Lifting a vertex-capacity-respecting base flow respects `starVertCap c`. -/
theorem respectsVertexCapacity_liftBaseFlow [PartialOrder K] [One K] [ZeroLEOneClass K]
    {s t : V} {uArc : Assignment Q K} {c : V → K} {S' : Finset V} {uStar : V → K}
    (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K} (huSink : 0 ≤ uSink) {f₀ : Flow uArc s t}
    (hf₀ : f₀.RespectsVertexCapacity c) :
    (liftBaseFlow huStar huSink f₀).RespectsVertexCapacity (starVertCap c) := by
  rw [Flow.respectsVertexCapacity_iff]; rintro (_ | v) hs ht
  · rw [arrowSum_star_univ_none, starVertCap_none]; simp [liftBaseFlow]
  · rw [arrowSum_star_univ_some, starVertCap_some]
    simpa [liftBaseFlow, StarHom.orig] using hf₀.le (mt (congrArg some) hs) (mt (congrArg some) ht)

/-- Lift a star-inserted flow from `S₁` to any superset `S₂ ⊇ S₁`. -/
def liftStarSubFlow [PartialOrder K] {s t : V} {uArc : Assignment Q K} {S₁ S₂ : Finset V}
    (hSub : S₁ ⊆ S₂) {uStar : V → K} (huStar : ∀ i ∈ S₂, 0 ≤ uStar i) {uSink : K}
    (f : Flow (starArcCap (t := t) uArc S₁ uStar uSink) (some s) (some t)) :
    Flow (starArcCap (t := t) uArc S₂ uStar uSink) (some s) (some t) where
  toFun := f.toFun; conserve := f.conserve; excessAt_sink_nonneg := f.excessAt_sink_nonneg
  mem_Icc := ⟨f.mem_Icc.1, fun x y e ↦ (f.le_upper e).trans <| by
    rcases x with _ | x <;> rcases y with _ | y
    · exact e.elim
    · exact le_rfl
    · dsimp [starArcCap]
      by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp only [h1, h2, ↓reduceIte]
      exacts [le_rfl, absurd (hSub h1) h2, huStar x h2, le_rfl]
    · exact le_rfl⟩

@[simp, grind =] theorem val_liftStarSubFlow [PartialOrder K] {s t : V} {uArc : Assignment Q K}
    {S₁ S₂ : Finset V} (hSub : S₁ ⊆ S₂) {uStar : V → K} (huStar : ∀ i ∈ S₂, 0 ≤ uStar i)
    {uSink : K} (f : Flow (starArcCap (t := t) uArc S₁ uStar uSink) (some s) (some t)) :
    (liftStarSubFlow hSub huStar f).val = f.val := by
  rw [BoundedFlow.val_def, BoundedFlow.val_def]; rfl
variable [LinearOrder K] [IsOrderedAddMonoid K] [One K]
/-- Unconditional `+1` max-flow bound: every flow on `StarHom Q t` respecting `starVertCap c`
has value at most `mixedCutVal uArc c s t + 1`. -/
theorem unitStar_flow_le_add_one {s t : V} (hst : s ≠ t) {uArc : Assignment Q K} (hcap : 0 ≤ uArc)
    {c : V → K} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S' : Finset V} {uStar : V → K} {uSink : K}
    (f : Flow (starArcCap (t := t) uArc S' uStar uSink) (some s) (some t))
    (hf : f.RespectsVertexCapacity (starVertCap c)) : f.val ≤ mixedCutVal uArc c s t + 1 := by
  classical
  obtain ⟨f₀, hf₀, X, F, hXF, hEq⟩ := Flow.exists_respectsVertexCapacity_val_eq hst hcap hc
  let X' := insert none (X.image some)
  let F' : Finset (Σ a b, StarHom Q t a b) :=
    F.image fun a ↦ ⟨some a.1, some a.2.1, StarHom.orig a.2.2⟩
  have hSep : IsMixedSeparator X' F' (some s) (some t) := isMixedSeparator_iff.2
    ⟨by simp [X', hXF.source_notMem], by simp [X', hXF.target_notMem], fun p ↦ by
      by_cases hn : (none : Option V) ∈ p.vertices; · exact .inl ⟨none, hn, mem_insert_self _ _⟩
      · obtain ⟨q, hqv, hqa⟩ := projWalk_aux p hn s t rfl rfl
        exact (hXF.exists_mem q).elim (fun ⟨v, hv, hvX⟩ ↦ .inl ⟨some v, hqv v hv, mem_insert_of_mem
          (mem_image_of_mem some hvX)⟩) fun ⟨a, ha, haF⟩ ↦ .inr ⟨⟨some a.1, some a.2.1,
            StarHom.orig a.2.2⟩, hqa a ha, mem_image_of_mem _ haF⟩⟩
  have hX' : ∑ x ∈ X', starVertCap c x = 1 + ∑ v ∈ X, c v := by
    rw [sum_insert (by simp), starVertCap_none, sum_image fun _ _ _ _ h ↦ Option.some.inj h]; rfl
  have hF' : ∑ a ∈ F', starArcCap (t := t) uArc S' uStar uSink a.2.2 = ∑ a ∈ F, uArc a.2.2 :=
    sum_image fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
      rcases Sigma.mk.inj_iff.1 h with ⟨h1, h2⟩; obtain rfl := Option.some.inj h1
      rcases Sigma.mk.inj_iff.1 (eq_of_heq h2) with ⟨h3, h4⟩; cases Option.some.inj h3
      cases eq_of_heq h4; rfl
  calc f.val ≤ ∑ x ∈ X', starVertCap c x + ∑ a ∈ F', starArcCap (t := t) uArc S' uStar uSink a.2.2
        := hf.val_le hSep
    _ = (∑ v ∈ X, c v + ∑ a ∈ F, uArc a.2.2) + 1 := by rw [hX', hF', add_assoc, add_comm 1]
    _ = f₀.val + 1 := by rw [← hEq]
    _ ≤ mixedCutVal uArc c s t + 1 := add_le_add (val_le_mixedCutVal hst hf₀) le_rfl
variable [ZeroLEOneClass K]
/-- Monotonicity of the maximum star-inserted flow value under sub-star inclusion `S₁ ⊆ S₂`. -/
theorem unitStar_mono {s t : V} (hst : s ≠ t) {uArc : Assignment Q K} (hcap : 0 ≤ uArc)
    {c : V → K} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S₁ S₂ : Finset V} (hSub : S₁ ⊆ S₂)
    {uStar : V → K} (huStar : ∀ i ∈ S₂, 0 ≤ uStar i) {uSink : K} (huSink : 0 ≤ uSink) :
    mixedCutVal (starArcCap (t := t) uArc S₁ uStar uSink) (starVertCap c) (some s) (some t) ≤
      mixedCutVal (starArcCap (t := t) uArc S₂ uStar uSink) (starVertCap c) (some s) (some t) := by
  obtain ⟨f₁, hf₁, hv⟩ := exists_isMaxMixedFlow _ (starArcCap_nonneg hcap
    (fun i hi ↦ huStar i (hSub hi)) huSink) _ (starVertCap_nonneg hc) (mt Option.some.inj hst)
  rw [← hv, ← val_liftStarSubFlow hSub huStar f₁]; exact val_le_mixedCutVal (mt Option.some.inj hst)
    (Flow.respectsVertexCapacity_iff.2 fun v hs ht ↦ hf₁.1.le hs ht)

/-- Base mixed cut value is at most any sub-star mixed cut value. -/
theorem mixedCutVal_le_unitStar {s t : V} (hst : s ≠ t) {uArc : Assignment Q K} (hcap : 0 ≤ uArc)
    {c : V → K} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S' : Finset V} {uStar : V → K}
    (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K} (huSink : 0 ≤ uSink) : mixedCutVal uArc c s t ≤
      mixedCutVal (starArcCap (t := t) uArc S' uStar uSink) (starVertCap c) (some s) (some t) := by
  obtain ⟨f₀, hf₀, hv⟩ := exists_isMaxMixedFlow uArc hcap c hc hst
  rw [← hv, ← val_liftBaseFlow huStar huSink f₀]; exact val_le_mixedCutVal (mt Option.some.inj hst)
    (respectsVertexCapacity_liftBaseFlow huStar huSink hf₀.1)

/-- Consequence for `mixedCutVal`: `F(S') ≤ F₀ + 1`. -/
theorem unitStar_mixedCutVal_le_add_one {s t : V} (hst : s ≠ t) {uArc : Assignment Q K}
    (hcap : 0 ≤ uArc) {c : V → K} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S' : Finset V}
    {uStar : V → K} (huStar : ∀ i ∈ S', 0 ≤ uStar i) {uSink : K} (huSink : 0 ≤ uSink) :
    mixedCutVal (starArcCap (t := t) uArc S' uStar uSink) (starVertCap c) (some s) (some t) ≤
      mixedCutVal uArc c s t + 1 := by
  obtain ⟨f, hf, hval⟩ := exists_isMaxMixedFlow _ (starArcCap_nonneg hcap huStar huSink) _
    (starVertCap_nonneg hc) (mt Option.some.inj hst)
  exact hval ▸ unitStar_flow_le_add_one hst hcap hc f hf.1
end BoundAndMono

/-! ### 3. Unconditional single-arc sub-plan extraction (`K = ℤ`) -/
section SingleArcExtraction
variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
/-- Unconditional single-arc sub-plan extraction over integer capacities: there exists `S' ⊆ S`
with `S'.card ≤ 1` (`S'.card = 1` when `S.Nonempty`) attaining the full star max-flow value. -/
theorem exists_unitStar_single_arc_subplan {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ}
    (hcap : 0 ≤ uArc) {c : V → ℤ} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) (S : Finset V)
    {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ} (huSink : 1 ≤ uSink) :
    ∃ S' ⊆ S, S'.card ≤ 1 ∧ (S.Nonempty → S'.card = 1) ∧
      mixedCutVal (starArcCap (t := t) uArc S' uStar uSink) (starVertCap c) (some s) (some t) =
        mixedCutVal (starArcCap (t := t) uArc S uStar uSink) (starVertCap c) (some s) (some t) := by
  have huSink0 : 0 ≤ uSink := by omega
  set F₀ := mixedCutVal uArc c s t; set F₁ := mixedCutVal (starArcCap (t := t) uArc S uStar uSink)
    (starVertCap c) (some s) (some t)
  have hF₀le := mixedCutVal_le_unitStar hst hcap hc huStar huSink0
  have hF₁le := unitStar_mixedCutVal_le_add_one hst hcap hc huStar huSink0 (S' := S)
  by_cases hEq : F₁ = F₀
  · by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hS
      refine ⟨{i₀}, singleton_subset_iff.2 hi₀, by simp, fun _ ↦ by simp, le_antisymm
        (unitStar_mono hst hcap hc (singleton_subset_iff.2 hi₀) huStar huSink0) (hEq ▸
          mixedCutVal_le_unitStar hst hcap hc (fun i hi ↦ huStar i (singleton_subset_iff.2 hi₀ hi))
            huSink0)⟩
    · obtain rfl := not_nonempty_iff_eq_empty.1 hS; exact ⟨∅, Subset.rfl, by simp, by simp, rfl⟩
  · have hF₁ : F₁ = F₀ + 1 := by omega
    obtain ⟨f₁, hf₁, hval₁⟩ := exists_isMaxMixedFlow _ (starArcCap_nonneg hcap huStar huSink0) _
      (starVertCap_nonneg hc) (mt Option.some.inj hst)
    have hNoneLe : arrowSum f₁.toFun univ ({none} : Finset (Option V)) ≤ 1 :=
      hf₁.1.le (by simp) (by simp)
    have hNoneGe : 0 ≤ arrowSum f₁.toFun univ ({none} : Finset (Option V)) :=
      arrowSum_nonneg f₁.mem_Icc.1 _ _
    have hNonePos : arrowSum f₁.toFun univ ({none} : Finset (Option V)) = 1 := by
      by_contra hne; have hZ : arrowSum f₁.toFun univ ({none} : Finset (Option V)) = 0 := by omega
      have hStar0 : ∀ i : V, f₁.toFun (StarHom.star t i) = 0 := fun i ↦ (sum_eq_zero_iff_of_nonneg
        fun j _ ↦ f₁.lower_le (StarHom.star t j)).1 (arrowSum_star_univ_none f₁.toFun ▸ hZ) i
        (mem_univ i)
      have hSink0 : f₁.toFun (StarHom.sink t) = 0 := by
        simpa [excessAt_star_none, hStar0] using f₁.conserve none (by simp) (by simp)
      let f₀' : Flow uArc s t :=
        { toFun := fun _ _ e ↦ f₁.toFun (StarHom.orig e)
          mem_Icc := ⟨fun _ _ e ↦ f₁.lower_le _, fun _ _ e ↦ f₁.le_upper _⟩
          conserve := fun v hs ht ↦ by
            simpa [excessAt_star_some, hStar0, hSink0, ht] using
              f₁.conserve (some v) (mt Option.some.inj hs) (mt Option.some.inj ht)
          excessAt_sink_nonneg := by simpa [excessAt_star_some, hStar0, hSink0] using
            f₁.excessAt_sink_nonneg }
      have hf₀' : f₀'.RespectsVertexCapacity c := Flow.respectsVertexCapacity_iff.2 fun v hs ht ↦ by
        have hv := hf₁.1.le (mt Option.some.inj hs) (mt Option.some.inj ht)
        rw [arrowSum_star_univ_some, starVertCap_some] at hv; simpa [f₀', hSink0] using hv
      have hv₀' : f₀'.val = f₁.val := by
        simp [f₀', BoundedFlow.val_def, excessAt_star_some, hStar0, hSink0, StarHom.orig]
      have hle : f₁.val ≤ F₀ := hv₀' ▸ val_le_mixedCutVal hst hf₀'; omega
    rw [arrowSum_star_univ_none] at hNonePos
    have hOut0 : ∀ i ∉ S, f₁.toFun (StarHom.star t i) = 0 := fun i hi ↦ le_antisymm
      (by simpa [hi] using f₁.le_upper (StarHom.star t i)) (f₁.lower_le (StarHom.star t i))
    have hSumS : ∑ i ∈ S, f₁.toFun (StarHom.star t i) = 1 := by
      rwa [sum_subset (subset_univ S) fun i _ hi ↦ hOut0 i hi]
    obtain ⟨i₀, hi₀, _⟩ := exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ i ∈ S, f₁.toFun (StarHom.star t i) ≠ 0)
    have hnn : ∀ i ∈ S, 0 ≤ f₁.toFun (StarHom.star t i) := fun i _ ↦ f₁.lower_le _
    have hi₀1 : f₁.toFun (StarHom.star t i₀) = 1 := by
      have := hSumS ▸ single_le_sum hnn hi₀; have := hnn i₀ hi₀; omega
    have hi₀R : ∀ i ∈ S, i ≠ i₀ → f₁.toFun (StarHom.star t i) = 0 := fun i hi hne ↦
      (sum_eq_zero_iff_of_nonneg fun j hj ↦ hnn j (erase_subset _ _ hj)).1 (by
        have := add_sum_erase S (fun i ↦ f₁.toFun (StarHom.star t i)) hi₀; omega) i
        (mem_erase.2 ⟨hne, hi⟩)
    refine ⟨{i₀}, singleton_subset_iff.2 hi₀, by simp, fun _ ↦ by simp, le_antisymm
      (unitStar_mono hst hcap hc (singleton_subset_iff.2 hi₀) huStar huSink0) ?_⟩
    let f' : Flow (starArcCap (t := t) uArc {i₀} uStar uSink) (some s) (some t) :=
      { toFun := f₁.toFun, conserve := f₁.conserve, excessAt_sink_nonneg := f₁.excessAt_sink_nonneg
        mem_Icc := ⟨f₁.mem_Icc.1, fun x y e ↦ by
          rcases x with _ | x <;> rcases y with _ | y
          · exact e.elim
          · exact f₁.le_upper e
          · rw [StarHom.eq_star x e, starArcCap_star]
            split_ifs with h
            · obtain rfl := mem_singleton.1 h
              simpa [hi₀] using f₁.le_upper (StarHom.star t x)
            · by_cases hxS : x ∈ S <;>
                [exact (hi₀R x hxS (by simpa using h)).le; exact (hOut0 x hxS).le]
          · exact f₁.le_upper e⟩ }
    calc F₁ = f₁.val := hval₁.symm
      _ = f'.val := by rw [BoundedFlow.val_def, BoundedFlow.val_def]
      _ ≤ _ := val_le_mixedCutVal (mt Option.some.inj hst)
          (Flow.respectsVertexCapacity_iff.2 fun v hs ht ↦ hf₁.1.le hs ht)
end SingleArcExtraction

/-! ### 4. Canonical residual reachability containment (`K = ℤ`) -/
section ReachabilityContainment
variable {V : Type u} {Q : V → V → Type v}
private lemma exists_head_arrow {α : Type*} {R : α → α → Type*} {a b : α} (w : ArrowWalk R a b) :
    (∃ h : a = b, w = h ▸ ArrowWalk.nil a) ∨
      ∃ (c : α) (e : R a c) (w' : ArrowWalk R c b), w = ((ArrowWalk.nil a).cons e).comp w' := by
  induction w with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons _ z _ e₀ ih =>
    rcases ih with ⟨h, hu⟩ | ⟨c, e, u', hu⟩
    · subst h hu; exact .inr ⟨z, e₀, .nil z, rfl⟩
    · exact .inr ⟨c, e, u'.cons e₀, by rw [hu]; simp [Quiver.Path.comp_cons]⟩

private lemma split_at_first_none {R : (Option V × Bool) → (Option V × Bool) → Type*}
    {a b : Option V × Bool} (ha : a.1 ≠ none) (w : ArrowWalk R a b)
    (hw : ∃ x ∈ w.vertices, x.1 = none) : ∃ (i₀ : V) (b₁ b₂ : Bool)
      (q₀ : ArrowWalk R a (some i₀, b₁)) (e : R (some i₀, b₁) (none, b₂))
      (q₁ : ArrowWalk R (none, b₂) b), (∀ x ∈ q₀.vertices, x.1 ≠ none) ∧
      w = q₀.comp (((ArrowWalk.nil _).cons e).comp q₁) := by
  let _ : Quiver (Option V × Bool) := ⟨R⟩; induction w with
  | nil => obtain ⟨x, hx, hxn⟩ := hw; rw [ArrowWalk.vertices_nil, List.mem_singleton] at hx
           exact absurd (hx ▸ hxn) ha
  | @cons y z w₀ e₀ ih =>
    by_cases hy : ∃ x ∈ w₀.vertices, x.1 = none
    · obtain ⟨i₀, b₁, b₂, q₀, e, q₁, hq₀, rfl⟩ := ih hy
      exact ⟨i₀, b₁, b₂, q₀, e, q₁.cons e₀, hq₀, by simp [Quiver.Path.comp_cons]⟩
    · push Not at hy; have hzn : z.1 = none := by
        obtain ⟨x, hx, hxn⟩ := hw; rw [ArrowWalk.vertices_cons, List.concat_eq_append,
          List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun hx ↦ absurd hxn (hy x hx)) fun h ↦ h ▸ hxn
      rcases y with ⟨_ | i₀, b₁⟩
      · exact (hy (none, b₁) (Quiver.Path.end_mem_vertices w₀) rfl).elim
      · rcases z with ⟨_, b₂⟩; dsimp only at hzn; subst hzn
        exact ⟨i₀, b₁, b₂, w₀, e₀, .nil _, hy, rfl⟩
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
private abbrev RStar (Q : V → V → Type v) (t : V) := ResidualHom (SplitHom (StarHom Q t))

private abbrev baseSplitCap (uArc : Assignment Q ℤ) (c : V → ℤ) (s t : V) :
    Assignment (SplitHom Q) ℤ := SplitHom.assignment uArc (mixedSplitCapacity uArc c s t)

private abbrev starSplitCap {t : V} (uArc : Assignment Q ℤ) (c : V → ℤ) (s : V) (S : Finset V)
    (uStar : V → ℤ) (uSink : ℤ) : Assignment (SplitHom (StarHom Q t)) ℤ :=
  SplitHom.assignment (starArcCap (t := t) uArc S uStar uSink)
    (mixedSplitCapacity (starArcCap (t := t) uArc S uStar uSink) (starVertCap c) (some s) (some t))

private abbrev g₀LiftFlow {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ} {c : V → ℤ}
    {S : Finset V} {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ}
    (huSink : 0 ≤ uSink) {f₀ : Flow uArc s t} (hf₀ : f₀.RespectsVertexCapacity c) :
    Flow (starSplitCap (t := t) uArc c s S uStar uSink) (some s, true) (some t, false) :=
  Flow.mixedSplitEquiv (mt Option.some.inj hst)
    ⟨liftBaseFlow huStar huSink f₀, respectsVertexCapacity_liftBaseFlow huStar huSink hf₀⟩
section LiftHelpers
variable {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ} {c : V → ℤ} {S : Finset V}
  {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ} (huSink : 0 ≤ uSink)
  {f₀ : Flow uArc s t} (hf₀ : f₀.RespectsVertexCapacity c)
private abbrev baseRes : Assignment (ResidualHom (SplitHom Q)) ℤ :=
  residualCapacity 0 (baseSplitCap uArc c s t) (Flow.mixedSplitEquiv hst ⟨f₀, hf₀⟩).toFun

private abbrev starRes : Assignment (RStar Q t) ℤ :=
  residualCapacity 0 (starSplitCap (t := t) uArc c s S uStar uSink)
    (g₀LiftFlow hst huStar huSink hf₀).toFun

private lemma g₀Lift_original {a b : Option V} (e : StarHom Q t a b) :
    (g₀LiftFlow hst huStar huSink hf₀).toFun (SplitHom.original e) =
      (liftBaseFlow huStar huSink f₀).toFun e := by
  dsimp [g₀LiftFlow]; rw [← SplitHom.originalAssignment_apply
    (g := (Flow.mixedSplitEquiv _ _).toFun), Flow.originalAssignment_mixedSplitEquiv_apply]

private lemma g₀Lift_splitNone :
    (g₀LiftFlow hst huStar huSink hf₀).toFun (SplitHom.split none) = 0 := by
  dsimp [g₀LiftFlow]; rw [Flow.mixedSplitEquiv_apply_split (hst := mt Option.some.inj hst) _
    (by simp), arrowSum_star_univ_none]; simp [liftBaseFlow]

private lemma g₀Lift_splitSome (u : V) : (g₀LiftFlow hst huStar huSink hf₀).toFun
    (SplitHom.split (some u)) = (Flow.mixedSplitEquiv hst ⟨f₀, hf₀⟩).toFun (SplitHom.split u) := by
  dsimp [g₀LiftFlow]; by_cases hut : u = t
  · subst hut; rw [Flow.mixedSplitEquiv_apply_split_self (hst := mt Option.some.inj hst),
      Flow.mixedSplitEquiv_apply_split_self (hst := hst), arrowSum_star_some_univ]
    simp [liftBaseFlow, StarHom.orig]
  · rw [Flow.mixedSplitEquiv_apply_split (hst := mt Option.some.inj hst) _ (mt Option.some.inj hut),
      Flow.mixedSplitEquiv_apply_split (hst := hst) _ hut, arrowSum_star_univ_some]
    simp [liftBaseFlow, StarHom.orig, hut]

private lemma base_step_to_lift (hcap : 0 ≤ uArc) {u v : V × Bool}
    (a : ResidualHom (SplitHom Q) u v) (ha : 0 < baseRes hst hf₀ a) :
    ∃ a' : RStar Q t (some u.1, u.2) (some v.1, v.2), 0 < starRes hst huStar huSink hf₀ a' := by
  rcases u with ⟨u, _ | _⟩ <;> rcases v with ⟨v, _ | _⟩ <;> rcases a with e | e <;> try exact e.elim
  · obtain rfl : u = v := e.2; refine ⟨.inl (SplitHom.split (some u)), ?_⟩
    dsimp only [starRes, baseRes, baseSplitCap, starSplitCap] at ha ⊢
    rw [SplitHom.eq_split e, residualCapacity_inl, SplitHom.assignment_split] at ha
    rw [residualCapacity_inl, SplitHom.assignment_split, g₀Lift_splitSome]
    by_cases hu : u = s ∨ u = t
    · rw [mixedSplitCapacity_of_eq_or_eq hu] at ha
      rw [mixedSplitCapacity_of_eq_or_eq (hu.imp (congrArg some) (congrArg some))]
      have hle : arrowSum uArc univ univ ≤
          arrowSum (starArcCap (t := t) uArc S uStar uSink) univ univ := by
        rw [arrowSum_def, arrowSum_def, Fintype.sum_option]
        refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ ↦ sum_nonneg fun e' _ ↦
          starArcCap_nonneg hcap huStar huSink _ _ e') (sum_le_sum fun _ _ ↦ ?_)
        rw [Fintype.sum_option]; exact le_add_of_nonneg_of_le
          (sum_nonneg fun e' _ ↦ starArcCap_nonneg hcap huStar huSink _ _ e') le_rfl
      omega
    · rw [not_or] at hu; rw [mixedSplitCapacity_of_ne hu.1 hu.2] at ha
      rwa [mixedSplitCapacity_of_ne (mt Option.some.inj hu.1) (mt Option.some.inj hu.2),
        starVertCap_some]
  · obtain ⟨e, rfl⟩ := SplitHom.exists_original e
    refine ⟨.inr (SplitHom.original (StarHom.orig e)), ?_⟩
    dsimp only [starRes, baseRes] at ha ⊢; rw [residualCapacity_inr, g₀Lift_original]
    simpa [liftBaseFlow, StarHom.orig, ← SplitHom.originalAssignment_apply] using ha
  · obtain ⟨e, rfl⟩ := SplitHom.exists_original e
    refine ⟨.inl (SplitHom.original (StarHom.orig e)), ?_⟩
    dsimp only [starRes, baseRes, starSplitCap, baseSplitCap] at ha ⊢
    rw [residualCapacity_inl, SplitHom.assignment_original, starArcCap_orig, g₀Lift_original]
    simpa [liftBaseFlow, StarHom.orig, ← SplitHom.originalAssignment_apply] using ha
  · obtain hvu : v = u := e.2; subst hvu; refine ⟨.inr (SplitHom.split _), ?_⟩
    rw [SplitHom.eq_split e] at ha; simpa [starRes, baseRes, g₀Lift_splitSome] using ha

private lemma lift_step_to_base {u v : V × Bool} (hu : u ≠ (t, false)) (hv : v ≠ (s, true))
    (a : RStar Q t (some u.1, u.2) (some v.1, v.2)) (ha : 0 < starRes hst huStar huSink hf₀ a) :
    ∃ a₀ : ResidualHom (SplitHom Q) u v, 0 < baseRes hst hf₀ a₀ := by
  rcases u with ⟨u, _ | _⟩ <;> rcases v with ⟨v, _ | _⟩ <;> rcases a with e | e <;> try exact e.elim
  · obtain rfl : u = v := Option.some.inj e.2
    have hus : u ≠ s := fun h ↦ hv (by simp [h]); have hut : u ≠ t := fun h ↦ hu (by simp [h])
    refine ⟨.inl (SplitHom.split u), ?_⟩
    dsimp only [starRes, baseRes, baseSplitCap, starSplitCap] at ha ⊢
    rw [SplitHom.eq_split e, residualCapacity_inl, SplitHom.assignment_split,
      mixedSplitCapacity_of_ne (mt Option.some.inj hus) (mt Option.some.inj hut), starVertCap_some,
      g₀Lift_splitSome] at ha; simpa [mixedSplitCapacity_of_ne hus hut] using ha
  · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; refine ⟨.inr (SplitHom.original e), ?_⟩
    dsimp only [starRes, baseRes] at ha ⊢; rw [residualCapacity_inr, g₀Lift_original] at ha
    simpa [liftBaseFlow, StarHom.orig, ← SplitHom.originalAssignment_apply] using ha
  · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; refine ⟨.inl (SplitHom.original e), ?_⟩
    dsimp only [starRes, baseRes, starSplitCap, baseSplitCap] at ha ⊢
    rw [residualCapacity_inl, SplitHom.assignment_original, g₀Lift_original] at ha
    simpa [starArcCap, liftBaseFlow, ← SplitHom.originalAssignment_apply] using ha
  · obtain hvu : v = u := Option.some.inj e.2; subst hvu; refine ⟨.inr (SplitHom.split _), ?_⟩
    rw [SplitHom.eq_split e] at ha; simpa [starRes, baseRes, g₀Lift_splitSome] using ha

private lemma positiveReachable_lift_of_base (hcap : 0 ≤ uArc) {x : V × Bool}
    (hx : PositiveReachable (baseRes hst hf₀) (s, true) x) :
    PositiveReachable (starRes hst huStar huSink hf₀) (some s, true) (some x.1, x.2) :=
  hx.mem_of_mem (C := {y | PositiveReachable (starRes hst huStar huSink hf₀) (some s, true)
    (some y.1, y.2)}) (.refl _ _) fun _ _ a hu ha ↦
    have ⟨a', ha'⟩ := base_step_to_lift hst huStar huSink hf₀ hcap a ha; hu.tail a' ha'

private lemma positiveReachable_base_of_walk {z : Option V × Bool}
    (q : ArrowWalk (RStar Q t) (some s, true) z) (hq : q.IsPath)
    (hqn : ∀ x ∈ q.vertices, x.1 ≠ none) (hqt : ∀ a ∈ q.arrows, a.1 ≠ (some t, false))
    (hqpos : ∀ a ∈ q.arrows, 0 < starRes hst huStar huSink hf₀ a.2.2) :
    ∀ w, z = (some w, z.2) → PositiveReachable (baseRes hst hf₀) (s, true) (w, z.2) := by
  let _ : Quiver (Option V × Bool) := ⟨RStar Q t⟩; induction q with
  | nil => intro w hz; obtain rfl := Option.some.inj (congrArg Prod.fst hz); exact .refl _ _
  | @cons y z' q' e ih =>
    intro w hz; rcases y with ⟨_ | u, bu⟩
    · exact (hqn _ (by rw [ArrowWalk.vertices, Quiver.Path.vertices_cons, List.concat_eq_append,
        List.mem_append]; exact .inl (Quiver.Path.end_mem_vertices q')) rfl).elim
    · rcases z' with ⟨_ | v, bv⟩; · simp at hz
      · obtain rfl : v = w := Option.some.inj (congrArg Prod.fst hz)
        simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hqpos hqt
        have hPrev := ih hq.of_cons (fun x hx ↦ hqn x (by rw [ArrowWalk.vertices,
          Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl hx))
          (fun a ha ↦ hqt a (.inl ha)) (fun a ha ↦ hqpos a (.inl ha)) u rfl
        have hvs : (v, bv) ≠ (s, true) := fun heq ↦ hq.target_notMem_vertices_of_cons (by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Quiver.Path.start_mem_vertices q')
        obtain ⟨a₀, ha₀⟩ := lift_step_to_base hst huStar huSink hf₀
          (fun (h : (u, bu) = (t, false)) ↦ hqt _ (.inr rfl)
            (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl))
          hvs e (hqpos _ (.inr rfl))
        exact hPrev.tail a₀ ha₀

private lemma mem_baseC₀_of_lift_step (hcap : 0 ≤ uArc) (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v)
    {f₀ : Flow uArc s t} (hf₀ : IsMaxMixedFlow uArc c s t f₀) {u v : V × Bool}
    (huC₀ : u ∈ canonicalSplitMinCut uArc hcap c hc hst) (a : RStar Q t (some u.1, u.2)
      (some v.1, v.2)) (ha : 0 < starRes hst huStar huSink hf₀.1 a) :
    v ∈ canonicalSplitMinCut uArc hcap c hc hst := by
  by_cases hvs : v = (s, true)
  · exact hvs ▸ (mem_canonicalSplitMinCut_iff hcap hc hst hf₀).2 (.refl _ _)
  · have hut : u ≠ (t, false) := fun h ↦ (Flow.isMaximum_iff_not_positiveReachable (by simp) _).1
      (mixedSplitEquiv_isMax_of_isMaxMixed hst hf₀)
      ((mem_canonicalSplitMinCut_iff hcap hc hst hf₀).1 (h ▸ huC₀))
    obtain ⟨a₀, ha₀⟩ := lift_step_to_base hst huStar huSink hf₀.1 hut hvs a ha
    exact (mem_canonicalSplitMinCut_iff hcap hc hst hf₀).2
      (((mem_canonicalSplitMinCut_iff hcap hc hst hf₀).1 huC₀).tail a₀ ha₀)

private lemma starRes_star_reach_sink (huSink1 : 1 ≤ uSink) {u' : V}
    (h : 0 < starRes hst huStar huSink hf₀ (.inl (SplitHom.original (StarHom.star t u')))) :
    PositiveReachable (starRes hst huStar huSink hf₀) (some u', true) (some t, false) :=
  ((PositiveReachable.single (.inl (SplitHom.original (StarHom.star t u'))) h).tail
    (.inl (SplitHom.split none)) (by
      dsimp only [starRes, starSplitCap]
      rw [residualCapacity_inl, SplitHom.assignment_split,
        mixedSplitCapacity_of_ne (by simp) (by simp), starVertCap_none, g₀Lift_splitNone]
      omega)).tail
    (.inl (SplitHom.original (StarHom.sink t))) (by
      dsimp only [starRes, starSplitCap]
      rw [residualCapacity_inl, SplitHom.assignment_original, starArcCap_sink, g₀Lift_original]
      simp [liftBaseFlow]; omega)
end LiftHelpers

/-- When `F₁ = F₀`, the canonical minimum cut is unchanged (`C₁ = embed(C₀)`). -/
theorem unitStar_canonicalSplitMinCut_eq_of_eq {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ}
    (hcap : 0 ≤ uArc) {c : V → ℤ} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S : Finset V}
    {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ} (huSink : 1 ≤ uSink)
    (hEq : mixedCutVal (starArcCap (t := t) uArc S uStar uSink) (starVertCap c) (some s) (some t) =
      mixedCutVal uArc c s t) :
    canonicalSplitMinCut (starArcCap (t := t) uArc S uStar uSink)
        (starArcCap_nonneg (t := t) hcap huStar (by omega)) (starVertCap c) (s := some s)
        (t := some t) (starVertCap_nonneg hc) (mt Option.some.inj hst) =
      (canonicalSplitMinCut uArc hcap c hc hst).image (fun x ↦ (some x.1, x.2)) := by
  have huSink0 : 0 ≤ uSink := by omega
  obtain ⟨f₀, hf₀, hval₀⟩ := exists_isMaxMixedFlow uArc hcap c hc hst
  let g₀Lift := g₀LiftFlow hst huStar huSink0 hf₀.1
  have hg₀Max : g₀Lift.IsMaximum := by
    rw [Flow.isMaximum_iff]; intro g
    conv_lhs => rw [← (Flow.mixedSplitEquiv (mt Option.some.inj hst)).apply_symm_apply g]
    have hle := val_le_mixedCutVal (mt Option.some.inj hst)
      ((Flow.mixedSplitEquiv (mt Option.some.inj hst)).symm g).2
    rw [hEq, ← hval₀, ← val_liftBaseFlow huStar huSink0 f₀] at hle; rw [Flow.val_mixedSplitEquiv]
    exact hle.trans_eq (Flow.val_mixedSplitEquiv (mt Option.some.inj hst) ⟨liftBaseFlow huStar
      huSink0 f₀, respectsVertexCapacity_liftBaseFlow huStar huSink0 hf₀.1⟩).symm
  ext x; rw [mem_canonicalSplitMinCut_of_isMax (starArcCap_nonneg (t := t) hcap huStar huSink0)
    (starVertCap_nonneg hc) (mt Option.some.inj hst) hg₀Max, mem_image]
  refine ⟨fun hx ↦ mem_image.1 (hx.mem_of_mem (mem_image.2 ⟨(s, true),
    (mem_canonicalSplitMinCut_iff hcap hc hst hf₀).2 (.refl _ _), rfl⟩) ?_), fun ⟨⟨u, b⟩, huC₀, h⟩ ↦
      h ▸ positiveReachable_lift_of_base hst huStar huSink0 hf₀.1 hcap
        ((mem_canonicalSplitMinCut_iff hcap hc hst hf₀).1 huC₀)⟩
  rintro ⟨_ | u, bu⟩ ⟨_ | v, bv⟩ a hu ha; · simp at hu
  · simp at hu
  · obtain ⟨⟨u', bu'⟩, huC₀, huEq⟩ := mem_image.1 hu; cases huEq
    rcases bu' with _ | _ <;> rcases bv with _ | _ <;> rcases a with e | e <;> try exact e.elim
    · exact absurd e.2 (by simp)
    · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; obtain rfl : u' = t := e.2
      rw [StarHom.eq_sink e] at ha; dsimp only [g₀Lift] at ha
      rw [residualCapacity_inr, g₀Lift_original] at ha; simp [liftBaseFlow] at ha
    · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; rw [StarHom.eq_star u' e] at ha
      exact absurd ((positiveReachable_lift_of_base hst huStar huSink0 hf₀.1 hcap
        ((mem_canonicalSplitMinCut_iff hcap hc hst hf₀).1 huC₀)).trans
        (starRes_star_reach_sink hst huStar huSink0 hf₀.1 huSink ha))
        ((Flow.isMaximum_iff_not_positiveReachable (by simp) _).1 hg₀Max)
    · exact absurd e.2 (by simp)
  · obtain ⟨⟨u', bu'⟩, huC₀, huEq⟩ := mem_image.1 hu; cases huEq
    exact mem_image.2
      ⟨(v, bv), mem_baseC₀_of_lift_step hst huStar huSink0 hcap hc hf₀ huC₀ a ha, rfl⟩

section AugmentHelper
variable {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ} (hcap : 0 ≤ uArc) {c : V → ℤ}
  (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S : Finset V} {uStar : V → ℤ}
  (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ} (huSink0 : 0 ≤ uSink) {f₀ : Flow uArc s t}
private lemma exists_star_augmenting_path_of_lt (hf₀ : IsMaxMixedFlow uArc c s t f₀)
    (hLt : mixedCutVal uArc c s t < mixedCutVal (starArcCap (t := t) uArc S uStar uSink)
      (starVertCap c) (some s) (some t)) :
    let g₀Lift := g₀LiftFlow hst huStar huSink0 hf₀.1
    ∃ (i₀ : V) (q₀ : ArrowWalk (RStar Q t) (some s, true) (some i₀, true))
      (p : ArrowWalk (RStar Q t) (some s, true) (some t, false)) (hp : p.IsPath),
      q₀.IsPath ∧ (∀ x ∈ q₀.vertices, x.1 ≠ none) ∧
      (∀ a ∈ p.arrows, 0 < starRes hst huStar huSink0 hf₀.1 a.2.2) ∧
      (i₀, true) ∈ canonicalSplitMinCut uArc hcap c hc hst ∧
      p.arrows = q₀.arrows ++ [⟨_, _, .inl (SplitHom.original (StarHom.star t i₀))⟩,
        ⟨_, _, .inl (SplitHom.split none)⟩, ⟨_, _, .inl (SplitHom.original (StarHom.sink t))⟩] ∧
      (g₀Lift.augmentBottleneck p hp.nodup_arrows (p.arrows_ne_nil (by simp))).toFun =
        residualUpdate g₀Lift.toFun (walkAssignment p (1 : ℤ)) ∧
      (g₀Lift.augmentBottleneck p hp.nodup_arrows (p.arrows_ne_nil (by simp))).IsMaximum := by
  intro g₀Lift; let res := starRes hst huStar huSink0 hf₀.1
  have hg₀NotMax : ¬g₀Lift.IsMaximum := fun hmax ↦ by
    obtain ⟨f₁, hf₁, hval₁⟩ := exists_isMaxMixedFlow _ (starArcCap_nonneg hcap huStar huSink0) _
      (starVertCap_nonneg hc) (mt Option.some.inj hst)
    have hle := Flow.isMaximum_iff.1 hmax
      (Flow.mixedSplitEquiv (mt Option.some.inj hst) ⟨f₁, hf₁.1⟩)
    rw [Flow.val_mixedSplitEquiv, Flow.val_mixedSplitEquiv, val_liftBaseFlow, hval₁,
      hf₀.val_eq_mixedCutVal hcap hc hst] at hle; omega
  obtain ⟨p, hp, hpos⟩ := positiveReachable_iff_exists_isPath.1 <|
    not_not.1 ((Flow.isMaximum_iff_not_positiveReachable (by simp) g₀Lift).not.1 hg₀NotMax)
  have hNoneMem : ∃ x ∈ p.vertices, x.1 = none := by
    by_contra hNo; push Not at hNo
    exact (Flow.isMaximum_iff_not_positiveReachable (by simp) _).1
      (mixedSplitEquiv_isMax_of_isMaxMixed hst hf₀) (positiveReachable_base_of_walk hst huStar
        huSink0 hf₀.1 p hp hNo (fun a ha ↦ hp.fst_ne_of_mem_arrows ha) hpos t rfl)
  obtain ⟨i₀, b₁, b₂, q₀, e₀, q₁, hq₀none, hpSplit⟩ := split_at_first_none (by simp) p hNoneMem
  have hq₁pos : ∀ a ∈ q₁.arrows, 0 < res a.2.2 :=
    fun a ha ↦ hpos a (by rw [hpSplit, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]; simp [ha])
  have he₀pos : 0 < res e₀ := hpos ⟨_, _, e₀⟩ (by
    rw [hpSplit, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]; simp)
  have hb₁₂ : b₁ = true ∧ b₂ = false := by
    rcases b₁ with _ | _ <;> rcases b₂ with _ | _ <;> rcases e₀ with e | e <;> try exact e.elim
    · exact absurd e.2 (by simp)
    · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; obtain rfl : i₀ = t := e.2
      rw [StarHom.eq_sink e] at he₀pos
      simp [res, starRes, residualCapacity_inr, g₀Lift_original, liftBaseFlow] at he₀pos
    · exact ⟨rfl, rfl⟩
    · exact absurd e.2 (by simp)
  obtain ⟨rfl, rfl⟩ := hb₁₂
  have he₀ : e₀ = .inl (SplitHom.original (StarHom.star t i₀)) := by
    rcases e₀ with e | e
    · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; rw [StarHom.eq_star i₀ e]
    · exact absurd e.2 (by simp)
  subst he₀; obtain ⟨w₁, e₁, q₂, rfl⟩ := (exists_head_arrow q₁).resolve_left fun ⟨h, _⟩ ↦ by cases h
  have hq₁path := (hpSplit ▸ hp).of_comp_right.of_comp_right
  have he₁pos := hq₁pos ⟨_, _, e₁⟩ (by simp [ArrowWalk.arrows_comp])
  have hw₁ : w₁ = (none, true) := by
    rcases w₁ with ⟨_ | w₁, _ | _⟩ <;> rcases e₁ with e | e <;> try exact e.elim
    · rfl
    · exact absurd e.2 (by simp)
    · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; rw [StarHom.eq_star w₁ e] at he₁pos
      simp [res, starRes, residualCapacity_inr, g₀Lift_original, liftBaseFlow] at he₁pos
  subst hw₁; have he₁ : e₁ = .inl (SplitHom.split none) := by
    rcases e₁ with e | e; · rw [SplitHom.eq_split e]
    · exact e.elim
  subst he₁; obtain ⟨w₂, e₂, q₃, rfl⟩ := (exists_head_arrow q₂).resolve_left fun ⟨h, _⟩ ↦ by cases h
  have he₂pos := hq₁pos ⟨_, _, e₂⟩ (by simp [ArrowWalk.arrows_comp])
  have hw₂ : w₂ = (some t, false) := by
    rcases w₂ with ⟨_ | w₂, _ | _⟩ <;> rcases e₂ with e | e <;> try exact e.elim
    · rw [SplitHom.eq_split e] at he₂pos; simp [res, starRes, g₀Lift_splitNone] at he₂pos
    · obtain rfl : w₂ = t := e.2; rfl
    · exact absurd e.2 (by simp)
  subst hw₂; have he₂ : e₂ = .inl (SplitHom.original (StarHom.sink t)) := by
    rcases e₂ with e | e
    · obtain ⟨e, rfl⟩ := SplitHom.exists_original e; rw [StarHom.eq_sink e]
    · exact absurd e.2 (by simp)
  subst he₂; have hq₃nil : q₃ = ArrowWalk.nil (some t, false) := by
    cases q₃ with | nil => rfl | cons q₃' _ => exact
      (hq₁path.of_comp_right.of_comp_right.target_notMem_vertices_of_cons
        (@Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ q₃')).elim
  subst hq₃nil; have hq₀path : q₀.IsPath := (hpSplit ▸ hp).of_comp_left
  have hi₀C₀ : (i₀, true) ∈ canonicalSplitMinCut uArc hcap c hc hst :=
    (mem_canonicalSplitMinCut_iff hcap hc hst hf₀).2 <| positiveReachable_base_of_walk hst huStar
      huSink0 hf₀.1 q₀ hq₀path hq₀none
      (fun a ha ↦ hp.fst_ne_of_mem_arrows (by rw [hpSplit, ArrowWalk.arrows_comp]; simp [ha]))
      (fun a ha ↦ hpos a (by rw [hpSplit, ArrowWalk.arrows_comp]; simp [ha])) i₀ rfl
  have hpArr : p.arrows = q₀.arrows ++ [⟨_, _, .inl (SplitHom.original (StarHom.star t i₀))⟩,
      ⟨_, _, .inl (SplitHom.split none)⟩, ⟨_, _, .inl (SplitHom.original (StarHom.sink t))⟩] := by
    rw [hpSplit, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]; simp
  have hne : p.arrows ≠ [] := p.arrows_ne_nil (by simp)
  have hbn : p.bottleneck res hne = 1 := le_antisymm (by
    have hle := ArrowWalk.bottleneck_le (c := res)
      (a := ⟨(none, false), (none, true), .inl (SplitHom.split none)⟩) (hne := hne)
      (by rw [hpArr]; simp)
    dsimp only [res, starRes, starSplitCap] at hle; rw [residualCapacity_inl,
      SplitHom.assignment_split, mixedSplitCapacity_of_ne (by simp) (by simp), starVertCap_none,
      g₀Lift_splitNone, sub_zero] at hle
    exact hle) (ArrowWalk.le_bottleneck_iff.2 hpos)
  refine ⟨i₀, q₀, p, hp, hq₀path, hq₀none, hpos, hi₀C₀, hpArr, ?_, ?_⟩
  · dsimp only [res, starRes] at hbn; rw [Flow.augmentBottleneck_toFun, hbn]
  · rw [Flow.isMaximum_iff]; intro g
    have hval1 : (g₀Lift.augmentBottleneck p hp.nodup_arrows hne).val =
        mixedCutVal uArc c s t + 1 := by
      rw [Flow.val_augmentBottleneck (by simp)]; dsimp only [res, starRes] at hbn
      rw [hbn, Flow.val_mixedSplitEquiv, val_liftBaseFlow, hf₀.val_eq_mixedCutVal hcap hc hst]
    have hval2 : g.val ≤ mixedCutVal (starArcCap (t := t) uArc S uStar uSink) (starVertCap c)
        (some s) (some t) := by
      conv_lhs => rw [← (Flow.mixedSplitEquiv (mt Option.some.inj hst)).apply_symm_apply g]
      rw [Flow.val_mixedSplitEquiv]; exact val_le_mixedCutVal (mt Option.some.inj hst)
        ((Flow.mixedSplitEquiv (mt Option.some.inj hst)).symm g).2
    have hF₁ := unitStar_mixedCutVal_le_add_one hst hcap hc huStar huSink0 (S' := S); omega
end AugmentHelper

/-- Unconditional canonical residual reachability containment over integer capacities:
`C₁ ⊆ embed(C₀) ∪ {(none, false)}`. -/
theorem unitStar_canonicalSplitMinCut_subset {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ}
    (hcap : 0 ≤ uArc) {c : V → ℤ} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S : Finset V}
    {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ} (huSink : 1 ≤ uSink) :
    canonicalSplitMinCut (starArcCap (t := t) uArc S uStar uSink)
        (starArcCap_nonneg (t := t) hcap huStar (by omega)) (starVertCap c) (s := some s)
        (t := some t) (starVertCap_nonneg hc) (mt Option.some.inj hst) ⊆
      insert (none, false) ((canonicalSplitMinCut uArc hcap c hc hst).image
        (fun x ↦ (some x.1, x.2))) := by
  have huSink0 : 0 ≤ uSink := by omega
  set F₀ := mixedCutVal uArc c s t; set F₁ := mixedCutVal (starArcCap (t := t) uArc S uStar uSink)
    (starVertCap c) (some s) (some t)
  have hF₀le := mixedCutVal_le_unitStar hst hcap hc huStar huSink0
  by_cases hEq : F₁ = F₀
  · rw [unitStar_canonicalSplitMinCut_eq_of_eq hst hcap hc huStar huSink hEq]
    exact subset_insert _ _
  · obtain ⟨f₀, hf₀, _⟩ := exists_isMaxMixedFlow uArc hcap c hc hst
    let g₀Lift := g₀LiftFlow hst huStar huSink0 hf₀.1
    obtain ⟨i₀, q₀, p, hp, hq₀path, hq₀none, hpos, hi₀C₀, hpArr, hg₁toFun, hg₁Max⟩ :=
      exists_star_augmenting_path_of_lt hst hcap hc huStar huSink0 hf₀ (by omega)
    intro x hx
    refine ((mem_canonicalSplitMinCut_of_isMax (starArcCap_nonneg (t := t) hcap huStar huSink0)
      (starVertCap_nonneg hc) (mt Option.some.inj hst) hg₁Max).1 hx).mem_of_mem
      (mem_insert_of_mem (mem_image.2 ⟨(s, true),
        (mem_canonicalSplitMinCut_iff hcap hc hst hf₀).2 (.refl _ _), rfl⟩)) ?_
    rintro y z a hy ha; have ha' := ha; rw [hg₁toFun, residualCapacity_residualUpdate] at ha'
    rcases mem_insert.1 hy with rfl | hyC₀
    · by_contra hnot
      have haSwap : (⟨z, (none, false), a.swap⟩ : Σ x y, RStar Q t x y) ∉ p.arrows := by
        intro hmem; apply hnot; rw [hpArr] at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hq₀ | h1 | h2 | h3
        · exact (hq₀none _ (by rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact
            List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) hq₀)) rfl).elim
        · obtain rfl : z = (some i₀, true) := congrArg Sigma.fst h1
          exact mem_insert_of_mem (mem_image.2 ⟨(i₀, true), hi₀C₀, rfl⟩)
        · cases h2
        · cases h3
      have h2 : (0 : ℤ) ≤ walkAssignment p (1 : ℤ) a :=
        walkAssignment_nonneg p (zero_le_one : (0 : ℤ) ≤ 1) _ _ a
      rcases z with ⟨_ | v, _ | _⟩ <;> rcases a with e | e <;> try exact e.elim
      · have h1 := walkAssignment_eq_zero_of_notMem p (1 : ℤ) haSwap
        rw [SplitHom.eq_split e, Sum.swap_inl] at h1
        rw [SplitHom.eq_split e, walkAssignment_eq_of_mem hp.nodup_arrows (1 : ℤ)
          (by rw [hpArr]; simp), residualCapacity_inl, SplitHom.assignment_split,
          mixedSplitCapacity_of_ne (by simp) (by simp), starVertCap_none, g₀Lift_splitNone,
          Sum.swap_inl] at ha'; rw [h1] at ha'; omega
      · exact absurd e.2 (by simp)
      · obtain ⟨e, rfl⟩ := SplitHom.exists_original e
        have h1 : walkAssignment p (1 : ℤ) (.inl (SplitHom.original e)) = 0 :=
          walkAssignment_eq_zero_of_notMem p (1 : ℤ) (by simpa using haSwap)
        rw [residualCapacity_inr, g₀Lift_original, Sum.swap_inr] at ha'
        simp only [liftBaseFlow, Pi.zero_apply] at ha'; rw [h1] at ha'; omega
    · obtain ⟨⟨u, bu⟩, huC₀, rfl⟩ := mem_image.1 hyC₀
      have hut : (u, bu) ≠ (t, false) := fun h ↦ (Flow.isMaximum_iff_not_positiveReachable (by simp)
        _).1 (mixedSplitEquiv_isMax_of_isMaxMixed hst hf₀)
        ((mem_canonicalSplitMinCut_iff hcap hc hst hf₀).1 (h ▸ huC₀))
      rcases z with ⟨_ | v, bv⟩
      · rcases bv with _ | _; · exact mem_insert_self _ _
        · rcases bu with _ | _ <;> rcases a with e | e <;> try exact e.elim
          · exact absurd e.2 (by simp)
          · obtain ⟨e, rfl⟩ := SplitHom.exists_original e
            exact absurd (Prod.ext e.2 rfl : (u, false) = (t, false)) hut
      · by_cases hswap : (⟨(some v, bv), (some u, bu), a.swap⟩ : Σ x y, RStar Q t x y) ∈ p.arrows
        · rw [hpArr] at hswap
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hswap
          rcases hswap with hq₀ | h1 | h2 | h3
          · obtain ⟨q', _, hq'⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨RStar Q t⟩ _ _
              q₀ _ (ArrowWalk.source_mem_vertices_of_mem_arrows q₀ hq₀)
            let qw : ArrowWalk (RStar Q t) (some s, true) (some v, bv) := q'
            have hq'arr : qw.arrows ⊆ q₀.arrows := fun b hb ↦ hq' ▸ by
              rw [ArrowWalk.arrows_comp]; exact List.mem_append_left _ hb
            have hvC₀ : (v, bv) ∈ canonicalSplitMinCut uArc hcap c hc hst :=
              (mem_canonicalSplitMinCut_iff hcap hc hst hf₀).2 <| positiveReachable_base_of_walk hst
                huStar huSink0 hf₀.1 qw (hq' ▸ hq₀path).of_comp_left
                (fun w hw ↦ hq₀none w (ArrowWalk.vertices_subset_of_arrows_subset hq'arr hw))
                (fun b hb ↦ hp.fst_ne_of_mem_arrows (by rw [hpArr]; simp [hq'arr hb]))
                (fun b hb ↦ hpos b (by rw [hpArr]; simp [hq'arr hb])) v rfl
            exact mem_insert_of_mem (mem_image.2 ⟨(v, bv), hvC₀, rfl⟩)
          · exact absurd (congrArg (fun x ↦ x.2.1.1) h1) (by simp)
          · exact absurd (congrArg (fun x ↦ x.1.1) h2) (by simp)
          · exact absurd (congrArg (fun x ↦ x.1.1) h3) (by simp)
        · have hpos0 : 0 < starRes hst huStar huSink0 hf₀.1 a := by
            have h1 := walkAssignment_eq_zero_of_notMem p (1 : ℤ) hswap
            have h2 : (0 : ℤ) ≤ walkAssignment p (1 : ℤ) a :=
              walkAssignment_nonneg p (zero_le_one : (0 : ℤ) ≤ 1) _ _ a
            dsimp only [starRes, starSplitCap, g₀Lift]; omega
          exact mem_insert_of_mem (mem_image.2 ⟨(v, bv),
            mem_baseC₀_of_lift_step hst huStar huSink0 hcap hc hf₀ huC₀ a hpos0, rfl⟩)
end ReachabilityContainment

/-! ### 5. Repaired cut-entry theorem (`K = ℤ`) -/
section CutEntry
private lemma isPath_swap_notMem_arrows {α : Type*} {R : α → α → Type*} {s t : α}
    {p : ArrowWalk R s t} (hp : p.IsPath) {x y : α} {e : R x y} {e' : R y x}
    (he : ⟨x, y, e⟩ ∈ p.arrows) : (⟨y, x, e'⟩ : Σ a b, R a b) ∉ p.arrows := by
  intro he'; obtain ⟨p₁, p₂, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    List.nil_append, List.mem_append, List.mem_append, List.mem_singleton] at he'
  have hcomp : (p₁.comp (((ArrowWalk.nil x).cons e).comp p₂)).vertices =
      p₁.vertices.dropLast ++ x :: p₂.vertices := by
    rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
  rw [ArrowWalk.isPath_def, hcomp, List.nodup_append] at hp
  rcases he' with he1 | he2 | he3
  · have h := ArrowWalk.source_mem_vertices_of_mem_arrows (Q := R) p₁ he1
    rw [ArrowWalk.vertices, ← @Quiver.Path.dropLast_append_end_eq _ ⟨R⟩ _ _ p₁, List.mem_append,
      List.mem_singleton] at h
    have hy : y ∈ p₁.vertices.dropLast := h.resolve_right fun hyx ↦ by
      subst hyx; exact (List.nodup_cons.1 hp.2.1).1 (@Quiver.Path.start_mem_vertices _ ⟨R⟩ _ _ p₂)
    exact hp.2.2 y hy y (List.mem_cons_of_mem _ (@Quiver.Path.start_mem_vertices _ ⟨R⟩ _ _ p₂)) rfl
  · cases he2; exact (List.nodup_cons.1 hp.2.1).1 (@Quiver.Path.start_mem_vertices _ ⟨R⟩ _ _ p₂)
  · refine (List.nodup_cons.1 hp.2.1).1 ?_; rw [ArrowWalk.vertices_eq_cons_map_target_arrows p₂]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) he3)

private lemma positiveReachable_symm_of_walk {α : Type*} {R : α → α → Type*} {K' : Type*}
    [Zero K'] [LT K'] {c : Assignment (ResidualHom R) K'} {u v : α}
    (r : ArrowWalk (ResidualHom R) u v) (hr : ∀ a ∈ r.arrows, 0 < c a.2.2.swap) :
    PositiveReachable c v u := by
  induction r with
  | nil => exact .refl c u
  | cons r a ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hr
    exact PositiveReachable.trans (PositiveReachable.single a.swap (hr _ (.inr rfl)))
      (ih fun b hb ↦ hr b (.inl hb))
variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
/-- Every internal vertex outside `C₀` entering `C₁` lies strictly on the source side of `C₀`. -/
theorem unitStar_cut_entry_sourceSide {s t : V} (hst : s ≠ t) {uArc : Assignment Q ℤ}
    (hcap : 0 ≤ uArc) {c : V → ℤ} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v) {S : Finset V}
    {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ} (huSink : 1 ≤ uSink) {v : V}
    (hvOut : ¬((v, false) ∈ canonicalSplitMinCut uArc hcap c hc hst ∧
      (v, true) ∉ canonicalSplitMinCut uArc hcap c hc hst))
    (hvIn : (some v, false) ∈ canonicalSplitMinCut (starArcCap (t := t) uArc S uStar uSink)
      (starArcCap_nonneg (t := t) hcap huStar (by omega)) (starVertCap c) (s := some s)
      (t := some t) (starVertCap_nonneg hc) (mt Option.some.inj hst)) :
    (v, false) ∈ canonicalSplitMinCut uArc hcap c hc hst ∧
      (v, true) ∈ canonicalSplitMinCut uArc hcap c hc hst := by
  rcases mem_insert.1 (unitStar_canonicalSplitMinCut_subset hst hcap hc huStar huSink hvIn) with
    hnone | himg
  · cases hnone
  · obtain ⟨⟨u, b⟩, huC₀, heq⟩ := mem_image.1 himg; cases heq
    exact ⟨huC₀, by_contra fun hnt ↦ hvOut ⟨huC₀, hnt⟩⟩

/-- When `F₁ = F₀`, no internal vertex enters `C₁` from outside `C₀`. -/
theorem unitStar_unsaturatedCutEntries_eq_empty_of_eq {s t : V} (hst : s ≠ t)
    {uArc : Assignment Q ℤ} (hcap : 0 ≤ uArc) {c : V → ℤ} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v)
    {S : Finset V} {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ}
    (huSink : 1 ≤ uSink) (f₀ : Flow uArc s t)
    (hEq : mixedCutVal (starArcCap (t := t) uArc S uStar uSink) (starVertCap c) (some s) (some t) =
      mixedCutVal uArc c s t) :
    unsaturatedCutEntries uArc hcap c hc hst S uStar huStar uSink (by omega) f₀ = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro v hv; rw [mem_unsaturatedCutEntries_iff] at hv
  rw [unitStar_canonicalSplitMinCut_eq_of_eq hst hcap hc huStar huSink hEq] at hv
  obtain ⟨⟨u, b⟩, h1, h1e⟩ := mem_image.1 hv.2.2.2.2.1; rcases Prod.mk.inj h1e with ⟨hu, hb⟩
  have h1' : (v, false) ∈ canonicalSplitMinCut uArc hcap c hc hst := by
    cases Option.some.inj hu; cases hb; exact h1
  exact hv.2.2.1 ⟨h1', fun h2 ↦ hv.2.2.2.2.2 (mem_image.2 ⟨(v, true), h2, rfl⟩)⟩

/-- Repaired cut-entry theorem: at most one `f₀`-unsaturated vertex outside `C₀` enters `C₁`. -/
theorem unitStar_unsaturatedCutEntries_card_le_one {s t : V} (hst : s ≠ t)
    {uArc : Assignment Q ℤ} (hcap : 0 ≤ uArc) {c : V → ℤ} (hc : ∀ v, v ≠ s → v ≠ t → 0 ≤ c v)
    {S : Finset V} {uStar : V → ℤ} (huStar : ∀ i ∈ S, 0 ≤ uStar i) {uSink : ℤ}
    (huSink : 1 ≤ uSink) {f₀ : Flow uArc s t} (hf₀ : IsMaxMixedFlow uArc c s t f₀) :
    (unsaturatedCutEntries uArc hcap c hc hst S uStar huStar uSink (by omega) f₀).card ≤ 1 := by
  have huSink0 : 0 ≤ uSink := by omega
  set F₀ := mixedCutVal uArc c s t; set F₁ := mixedCutVal (starArcCap (t := t) uArc S uStar uSink)
    (starVertCap c) (some s) (some t)
  have hF₀le := mixedCutVal_le_unitStar hst hcap hc huStar huSink0
  by_cases hEq : F₁ = F₀
  · rw [unitStar_unsaturatedCutEntries_eq_empty_of_eq hst hcap hc huStar huSink f₀ hEq]; simp
  · obtain ⟨_, _, p, hp, _, _, _, _, _, hg₁toFun, hg₁Max⟩ :=
      exists_star_augmenting_path_of_lt hst hcap hc huStar huSink0 hf₀ (by omega)
    let g₀Lift := g₀LiftFlow hst huStar huSink0 hf₀.1
    let g₁ := g₀Lift.augmentBottleneck p hp.nodup_arrows (p.arrows_ne_nil (by simp))
    let cap₁ := starSplitCap (t := t) uArc c s S uStar uSink
    let R₁ := residualCapacity 0 cap₁ g₁.toFun
    have hsplit {v : V} (hv : v ∈ unsaturatedCutEntries uArc hcap c hc hst S uStar huStar uSink
        huSink0 f₀) : (⟨(some v, false), (some v, true), .inl (SplitHom.split (some v))⟩ :
          Σ x y, RStar Q t x y) ∈ p.arrows ∧ PositiveReachable R₁ (some s, true) (some v, false) ∧
        ¬PositiveReachable R₁ (some s, true) (some v, true) := by
      rw [mem_unsaturatedCutEntries_iff] at hv
      have h1 := (mem_canonicalSplitMinCut_of_isMax (starArcCap_nonneg (t := t) hcap huStar huSink0)
        (starVertCap_nonneg hc) (mt Option.some.inj hst) hg₁Max).1 hv.2.2.2.2.1
      have h2 : ¬PositiveReachable R₁ (some s, true) (some v, true) := fun h ↦ hv.2.2.2.2.2
        ((mem_canonicalSplitMinCut_of_isMax (starArcCap_nonneg (t := t) hcap huStar huSink0)
          (starVertCap_nonneg hc) (mt Option.some.inj hst) hg₁Max).2 h)
      refine ⟨?_, h1, h2⟩
      have hres : R₁ (.inl (SplitHom.split (some v))) ≤ 0 := by
        by_contra! hpos; exact h2 (h1.tail _ hpos)
      dsimp only [R₁, cap₁, starSplitCap] at hres
      rw [residualCapacity_inl, SplitHom.assignment_split,
        mixedSplitCapacity_of_ne (mt Option.some.inj hv.1) (mt Option.some.inj hv.2.1),
        starVertCap_some] at hres
      have h0 : g₀Lift.toFun (SplitHom.split (some v)) = arrowSum f₀.toFun univ {v} := by
        dsimp only [g₀Lift, g₀LiftFlow]
        rw [Flow.mixedSplitEquiv_apply_split (hv := mt Option.some.inj hv.2.1),
          arrowSum_star_univ_some]
        simp [liftBaseFlow, StarHom.orig, hv.2.1]
      have hup : g₁.toFun (SplitHom.split (some v)) = g₀Lift.toFun (SplitHom.split (some v)) +
          walkAssignment p (1 : ℤ) (.inl (SplitHom.split (some v))) -
          walkAssignment p (1 : ℤ) (.inr (SplitHom.split (some v))) := by
        dsimp only [g₁]; rw [hg₁toFun, residualUpdate_apply]
      have hwpos : 0 < walkAssignment p (1 : ℤ) (.inl (SplitHom.split (some v))) := by
        have hwnn : (0 : ℤ) ≤ walkAssignment p (1 : ℤ) (.inr (SplitHom.split (some v))) :=
          walkAssignment_nonneg p (zero_le_one : (0 : ℤ) ≤ 1) _ _ _
        have hlt : arrowSum f₀.toFun univ {v} < c v := hv.2.2.2.1; omega
      by_contra hnot; rw [walkAssignment_eq_zero_of_notMem p (1 : ℤ) hnot] at hwpos; omega
    have hnosub {a b : V} (ha : ¬PositiveReachable R₁ (some s, true) (some a, true))
        (hb : PositiveReachable R₁ (some s, true) (some b, false))
        (r : ArrowWalk (RStar Q t) (some a, true) (some b, false)) (hr : r.arrows ⊆ p.arrows) :
        False := ha (hb.trans (positiveReachable_symm_of_walk r <| by
      rintro ⟨u', v', x⟩ hx; change 0 < R₁ x.swap; have hxp := hr hx
      have hxswap := isPath_swap_notMem_arrows hp hxp (e' := x.swap)
      have hg0nn : (0 : ℤ) ≤ residualCapacity 0 cap₁ g₀Lift.toFun x.swap :=
        residualCapacity_nonneg g₀Lift.mem_Icc _ _ x.swap
      dsimp only [R₁, g₁, g₀Lift, cap₁] at hg0nn ⊢; rw [hg₁toFun, residualCapacity_residualUpdate,
        Sum.swap_swap, walkAssignment_eq_zero_of_notMem p (1 : ℤ) hxswap,
        walkAssignment_eq_of_mem hp.nodup_arrows (1 : ℤ) hxp]; omega))
    rw [Finset.card_le_one]; intro v₁ hv₁ v₂ hv₂; by_contra hne
    obtain ⟨hm₁, hr₁, hn₁⟩ := hsplit hv₁; obtain ⟨hm₂, hr₂, hn₂⟩ := hsplit hv₂
    obtain ⟨p₁, p₂, hp12⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hm₁
    have hm₂' := hm₂; rw [hp12, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil, List.nil_append, List.mem_append, List.mem_append, List.mem_singleton]
      at hm₂'
    rcases hm₂' with h_in₁ | h_eq | h_in₂
    · obtain ⟨_, r₂, hr12⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h_in₁
      exact hnosub hn₂ hr₁ r₂ fun x hx ↦ by
        simp only [hp12, hr12, ArrowWalk.arrows_comp, List.mem_append]; tauto
    · cases h_eq; exact hne rfl
    · obtain ⟨r₁, _, hr12⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h_in₂
      exact hnosub hn₁ hr₂ r₁ fun x hx ↦ by
        simp only [hp12, hr12, ArrowWalk.arrows_comp, List.mem_append]; tauto
end CutEntry

/-! ### 6. Sharpness witness (`Rem: unit_star_witnesses`) -/
section Witness
private def ex6Edge (x y : Fin 6) : Bool := (x == 0 && (y == 1 || y == 2 || y == 3)) ||
  ((x == 1 || x == 2 || x == 3) && y == 4) || (x == 4 && y == 5)

private abbrev Ex6Hom (x y : Fin 6) : Type := {_u : Unit // ex6Edge x y = true}

private lemma card_ex6 (x y : Fin 6) :
    Fintype.card (Ex6Hom x y) = if ex6Edge x y = true then 1 else 0 := by
  by_cases h : ex6Edge x y = true <;> simp [Ex6Hom, h]

private def ex6Cap : Assignment Ex6Hom ℤ := fun x y _ ↦ if x = 0 ∨ y = 5 then 2 else 1

private def ex6Vert : Fin 6 → ℤ := ![0, 1, 1, 1, 2, 0]

private def ex6F0Fun (x y : Fin 6) (_ : Ex6Hom x y) : ℤ :=
  if (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 4) then 1
  else if x = 4 ∧ y = 5 then 2 else 0

private def ex6F0 : Flow ex6Cap (0 : Fin 6) 5 where
  toFun := ex6F0Fun
  mem_Icc := ⟨fun x y _ ↦ by dsimp [ex6F0Fun]; revert x y; decide,
    fun x y _ ↦ by dsimp [ex6F0Fun, ex6Cap]; revert x y; decide⟩
  conserve v h0 h5 := by fin_cases v <;> first | exact absurd rfl h0 | exact absurd rfl h5 |
    (simp only [excessAt_def, ex6F0Fun, sum_const, card_univ, card_ex6, nsmul_eq_mul]; decide)
  excessAt_sink_nonneg := by
    rw [excessAt_def]; simp only [ex6F0Fun, sum_const, card_univ, card_ex6, nsmul_eq_mul]; decide

private def ex6F1Fun : Assignment (StarHom Ex6Hom (5 : Fin 6)) ℤ
  | some x, some y, _ => if (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ ((x = 2 ∨ x = 3) ∧ y = 4) then 1
      else if x = 4 ∧ y = 5 then 2 else 0
  | some 1, none, _ => 1 | some _, none, _ => 0 | none, some _, _ => 1 | none, none, e => e.elim

private def ex6F1 : Flow (starArcCap (t := (5 : Fin 6)) ex6Cap {1, 2} (fun _ ↦ 1) 1)
    (some 0) (some 5) where
  toFun := ex6F1Fun
  mem_Icc := ⟨by rintro (_ | x) (_ | y) e; exacts [e.elim, (by rcases e with ⟨⟨⟩, rfl⟩; decide),
      (by cases e; fin_cases x <;> decide), (by dsimp [ex6F1Fun]; revert x y; decide)],
    by rintro (_ | x) (_ | y) e; exacts [e.elim, (by rcases e with ⟨⟨⟩, rfl⟩; decide),
      (by cases e; fin_cases x <;> decide),
      (by dsimp [ex6F1Fun, starArcCap, ex6Cap]; revert x y; decide)]⟩
  conserve := by
    rintro (_ | v) h0 h5
    · rw [excessAt_star_none]; simp only [ex6F1Fun, StarHom.star]; decide
    · rw [excessAt_star_some]
      fin_cases v <;> first | exact absurd rfl h0 | exact absurd rfl h5 |
        (simp only [excessAt_def, ex6F1Fun, sum_const, card_univ, card_ex6, nsmul_eq_mul]
         decide)
  excessAt_sink_nonneg := by
    rw [excessAt_star_some, excessAt_def]; simp only [ex6F1Fun, sum_const, card_univ, card_ex6,
      nsmul_eq_mul]; decide

private lemma ex6_split_orig {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*} [Fintype V₀] [DecidableEq V₀]
    [∀ x y, Fintype (Q₀ x y)] {cap : Assignment Q₀ ℤ} {c : V₀ → ℤ} {s t : V₀} (hst : s ≠ t)
    {f : Flow cap s t} (hf : f.RespectsVertexCapacity c) {x y : V₀} (e : Q₀ x y) :
    (Flow.mixedSplitEquiv hst ⟨f, hf⟩).toFun (SplitHom.original e) = f.toFun e := by
  rw [← SplitHom.originalAssignment_apply (g := (Flow.mixedSplitEquiv hst ⟨f, hf⟩).toFun),
    Flow.originalAssignment_mixedSplitEquiv_apply]

/-- Sharpness witness on a 6-vertex integer network (`0 = α, 1 = i₁, 2 = i₂, 3 = i₃, 4 = z,
5 = ω`): `F₀ = 2`, `F₁ = 3`, both already-saturated source-side vertices `1` and `2` enter `C₁`
simultaneously, while `unsaturatedCutEntries = {3}` has cardinality `1`. -/
theorem exists_unitStar_saturated_cut_entry_ge_two :
    ∃ (Q : Fin 6 → Fin 6 → Type) (_ : ∀ x y, Fintype (Q x y)) (uArc : Assignment Q ℤ)
      (hcap : 0 ≤ uArc) (c : Fin 6 → ℤ) (hc : ∀ v, v ≠ 0 → v ≠ 5 → 0 ≤ c v) (S : Finset (Fin 6))
      (uStar : Fin 6 → ℤ) (huStar : ∀ i ∈ S, 0 ≤ uStar i) (uSink : ℤ) (huSink : 1 ≤ uSink)
      (f₀ : Flow uArc 0 5), 5 ∉ S ∧ IsMaxMixedFlow uArc c 0 5 f₀ ∧ mixedCutVal uArc c 0 5 = 2 ∧
      mixedCutVal (starArcCap (t := (5 : Fin 6)) uArc S uStar uSink) (starVertCap c) (some 0)
        (some 5) = 3 ∧ (∀ k ∈ ({1, 2} : Finset (Fin 6)), k ≠ 0 ∧ k ≠ 5 ∧
        ¬((k, false) ∈ canonicalSplitMinCut uArc hcap c hc (by decide) ∧
          (k, true) ∉ canonicalSplitMinCut uArc hcap c hc (by decide)) ∧
        arrowSum f₀.toFun univ {k} = c k ∧
        (some k, false) ∈ canonicalSplitMinCut (starArcCap (t := 5) uArc S uStar uSink)
          (starArcCap_nonneg hcap huStar (by omega)) (starVertCap c) (s := some 0) (t := some 5)
          (starVertCap_nonneg hc) (by decide) ∧
        (some k, true) ∉ canonicalSplitMinCut (starArcCap (t := 5) uArc S uStar uSink)
          (starArcCap_nonneg hcap huStar (by omega)) (starVertCap c) (s := some 0) (t := some 5)
          (starVertCap_nonneg hc) (by decide)) ∧
      unsaturatedCutEntries uArc hcap c hc (by decide) S uStar huStar uSink (by omega) f₀ =
        {3} := by
  have hcap : 0 ≤ ex6Cap := fun x y _ ↦ by dsimp [ex6Cap]; revert x y; decide
  have hc : ∀ v : Fin 6, v ≠ 0 → v ≠ 5 → 0 ≤ ex6Vert v := fun v _ _ ↦ by revert v; decide
  have huStar : ∀ i ∈ ({1, 2} : Finset (Fin 6)), 0 ≤ (1 : ℤ) := fun _ _ ↦ by omega
  let cap₁ := starArcCap (t := (5 : Fin 6)) ex6Cap {1, 2} (fun _ ↦ 1) 1
  have hcap₁ : 0 ≤ cap₁ := starArcCap_nonneg hcap huStar (by omega)
  have hf₀val : ex6F0.val = 2 := by
    rw [BoundedFlow.val_def, excessAt_def]
    simp only [ex6F0, ex6F0Fun, sum_const, card_univ, card_ex6, nsmul_eq_mul]; decide
  have hf₀in (k : Fin 6) : arrowSum ex6F0.toFun univ {k} =
      if k = 4 ∨ k = 5 then 2 else if k = 1 ∨ k = 2 then 1 else 0 := by
    fin_cases k <;> (rw [arrowSum_def]; simp only [ex6F0, ex6F0Fun, sum_singleton, sum_const,
      card_univ, card_ex6, nsmul_eq_mul]; decide)
  have hf₀vert : ex6F0.RespectsVertexCapacity ex6Vert :=
    Flow.respectsVertexCapacity_iff.2 fun v h0 h5 ↦ by
      rw [hf₀in]; fin_cases v <;> first | exact absurd rfl h0 | exact absurd rfl h5 | decide
  let K₀ : Finset (Fin 6 × Bool) :=
    {(0, true), (1, false), (1, true), (2, false), (2, true), (3, false), (3, true), (4, false)}
  have hK₀ : arrowSum (baseSplitCap ex6Cap ex6Vert 0 5) K₀ K₀ᶜ = 2 := by
    rw [SplitHom.arrowSum_assignment_compl_eq_weight (by decide) (by decide) fun _ ↦
      mixedSplitCapacity_of_ne]
    have hcv : SplitHom.cutVertices K₀ = {4} := by
      ext v; simp only [SplitHom.mem_cutVertices, mem_singleton]; fin_cases v <;> decide
    have hca : ∀ a ∈ SplitHom.cutArrows Ex6Hom K₀, ex6Cap a.2.2 = 0 := by
      rintro ⟨x, y, _⟩ h; rw [SplitHom.mem_cutArrows] at h; dsimp [ex6Cap]; revert x y h; decide
    rw [hcv, sum_singleton, sum_eq_zero hca, add_zero]; decide
  have hF₀ : mixedCutVal ex6Cap ex6Vert 0 5 = 2 := le_antisymm
    (hK₀ ▸ TerminalCut.minimumValue_le _ _
      (TerminalCut.isAdmissible_singleton.2 ⟨by decide, by decide⟩))
    (hf₀val ▸ val_le_mixedCutVal (by decide) hf₀vert)
  have hf₀max : IsMaxMixedFlow ex6Cap ex6Vert 0 5 ex6F0 :=
    ⟨hf₀vert, fun g hg ↦ (val_le_mixedCutVal (by decide) hg).trans_eq (hF₀.trans hf₀val.symm)⟩
  have hf₁val : ex6F1.val = 3 := by
    rw [BoundedFlow.val_def, excessAt_star_some, excessAt_def]
    simp only [ex6F1, ex6F1Fun, sum_const, card_univ, card_ex6, nsmul_eq_mul]; decide
  have hf₁vert : ex6F1.RespectsVertexCapacity (starVertCap ex6Vert) :=
    Flow.respectsVertexCapacity_iff.2 <| by
      rintro (_ | v) h0 h5
      · rw [arrowSum_star_univ_none]; simp only [ex6F1, ex6F1Fun, StarHom.star]; decide
      · rw [arrowSum_star_univ_some, starVertCap_some]
        fin_cases v <;> first | exact absurd rfl h0 | exact absurd rfl h5 |
          (simp only [arrowSum_def, ex6F1, ex6F1Fun, sum_singleton, sum_const, card_univ, card_ex6,
            nsmul_eq_mul]; decide)
  let K₁ : Finset (Option (Fin 6) × Bool) :=
    {(some 0, true), (some 1, false), (some 2, false), (some 3, false)}
  have hK₁ : arrowSum (SplitHom.assignment cap₁
      (mixedSplitCapacity cap₁ (starVertCap ex6Vert) (some 0) (some 5))) K₁ K₁ᶜ = 3 := by
    rw [SplitHom.arrowSum_assignment_compl_eq_weight (s := some 0) (t := some 5)
      (by decide) (by decide) fun _ ↦ mixedSplitCapacity_of_ne]
    have hcv : SplitHom.cutVertices K₁ = {some 1, some 2, some 3} := by
      ext (_ | v); · simp [K₁]
      · simp only [SplitHom.mem_cutVertices, mem_insert, mem_singleton]; fin_cases v <;> decide
    have hca : ∀ a ∈ SplitHom.cutArrows (StarHom Ex6Hom 5) K₁, cap₁ a.2.2 = 0 := by
      rintro ⟨_ | x, _ | y, e⟩ h; · exact e.elim
      · simp [SplitHom.mem_cutArrows, K₁] at h
      · rw [SplitHom.mem_cutArrows] at h; have hx : x = 0 := by revert x h; decide
        subst hx; rw [StarHom.eq_star 0 e]; simp [cap₁]
      · rw [SplitHom.mem_cutArrows] at h; dsimp [cap₁, starArcCap, ex6Cap]; revert x y h; decide
    rw [hcv, sum_eq_zero hca, add_zero, sum_insert (by decide), sum_insert (by decide),
      sum_singleton]; decide
  have hF₁ : mixedCutVal cap₁ (starVertCap ex6Vert) (some 0) (some 5) = 3 := le_antisymm
    (hK₁ ▸ TerminalCut.minimumValue_le _ _
      (TerminalCut.isAdmissible_singleton.2 ⟨by decide, by decide⟩))
    (hf₁val ▸ val_le_mixedCutVal (by decide) hf₁vert)
  have hf₁max : IsMaxMixedFlow cap₁ (starVertCap ex6Vert) (some 0) (some 5) ex6F1 :=
    ⟨hf₁vert, fun g hg ↦ (val_le_mixedCutVal (by decide) hg).trans_eq (hF₁.trans hf₁val.symm)⟩
  let C₀ := canonicalSplitMinCut ex6Cap hcap ex6Vert hc (by decide)
  let C₁ := canonicalSplitMinCut cap₁ hcap₁ (starVertCap ex6Vert) (s := some 0) (t := some 5)
    (starVertCap_nonneg hc) (by decide)
  have hC₁sub : C₁ ⊆ K₁ := (TerminalCut.isLeast_smallest _ (by decide)).2
    ((TerminalCut.isMinimum_iff_value_eq _ (by decide)).2 ⟨TerminalCut.isAdmissible_singleton.2
      ⟨by decide, by decide⟩, hK₁.trans hF₁.symm⟩)
  have hg₀Max := mixedSplitEquiv_isMax_of_isMaxMixed (by decide : (0 : Fin 6) ≠ 5) hf₀max
  have hg₁Max :=
    mixedSplitEquiv_isMax_of_isMaxMixed (by decide : (some (0 : Fin 6)) ≠ some 5) hf₁max
  have h0Fwd {x y : Fin 6} (h : ex6Edge x y = true)
      (hlt : ex6F0Fun x y ⟨(), h⟩ < ex6Cap (⟨(), h⟩ : Ex6Hom x y)) :
      0 < residualCapacity 0 (baseSplitCap ex6Cap ex6Vert 0 5)
        (Flow.mixedSplitEquiv (by decide : (0 : Fin 6) ≠ 5) ⟨ex6F0, hf₀vert⟩).toFun
        (.inl (SplitHom.original (⟨(), h⟩ : Ex6Hom x y))) := by
    dsimp only [baseSplitCap]; rw [residualCapacity_inl, SplitHom.assignment_original,
      ex6_split_orig]; simpa [ex6F0] using sub_pos.mpr hlt
  have h0Rev {x y : Fin 6} (h : ex6Edge x y = true) (hp : 0 < ex6F0Fun x y ⟨(), h⟩) :
      0 < residualCapacity 0 (baseSplitCap ex6Cap ex6Vert 0 5)
        (Flow.mixedSplitEquiv (by decide : (0 : Fin 6) ≠ 5) ⟨ex6F0, hf₀vert⟩).toFun
        (.inr (SplitHom.original (⟨(), h⟩ : Ex6Hom x y))) := by
    rw [residualCapacity_inr, ex6_split_orig]; simpa [ex6F0] using hp
  have hr03 : PositiveReachable (residualCapacity 0 (baseSplitCap ex6Cap ex6Vert 0 5)
      (Flow.mixedSplitEquiv (by decide : (0 : Fin 6) ≠ 5) ⟨ex6F0, hf₀vert⟩).toFun)
      (0, true) (4, false) :=
    ((PositiveReachable.single _ (h0Fwd (by decide : ex6Edge 0 3 = true)
      (by dsimp [ex6Cap, ex6F0Fun]; decide))).tail (.inl (SplitHom.split 3)) (by
      dsimp only [baseSplitCap]; rw [residualCapacity_inl, SplitHom.assignment_split,
        Flow.mixedSplitEquiv_apply_split (by decide) ⟨ex6F0, hf₀vert⟩ (by decide),
        mixedSplitCapacity_of_ne (by decide) (by decide), hf₀in 3]; decide)).tail
      _ (h0Fwd (by decide : ex6Edge 3 4 = true) (by dsimp [ex6Cap, ex6F0Fun]; decide))
  have hkC₀ : ∀ k ∈ ({1, 2, 3} : Finset (Fin 6)), (k, false) ∈ C₀ ∧ (k, true) ∈ C₀ := by
    intro k hk; dsimp only [C₀]; rw [mem_canonicalSplitMinCut_of_isMax hcap hc (by decide) hg₀Max,
      mem_canonicalSplitMinCut_of_isMax hcap hc (by decide) hg₀Max]
    have h0k : ex6Edge 0 k = true := by fin_cases hk <;> decide
    have hk4 : ex6Edge k 4 = true := by fin_cases hk <;> decide
    refine ⟨PositiveReachable.single _ (h0Fwd h0k
      (by fin_cases hk <;> (dsimp [ex6Cap, ex6F0Fun]; decide))), ?_⟩
    fin_cases hk
    · exact hr03.tail _ (h0Rev hk4 (by dsimp [ex6F0Fun]; decide))
    · exact hr03.tail _ (h0Rev hk4 (by dsimp [ex6F0Fun]; decide))
    · exact (PositiveReachable.single _ (h0Fwd h0k (by dsimp [ex6Cap, ex6F0Fun]; decide))).tail
        (.inl (SplitHom.split 3)) (by rw [residualCapacity_inl, SplitHom.assignment_split,
          Flow.mixedSplitEquiv_apply_split (by decide) ⟨ex6F0, hf₀vert⟩ (by decide),
          mixedSplitCapacity_of_ne (by decide) (by decide), hf₀in 3]; decide)
  have hkC₁ : ∀ k ∈ ({1, 2, 3} : Finset (Fin 6)),
      (some k, false) ∈ C₁ ∧ (some k, true) ∉ C₁ := by
    intro k hk; have h0k : ex6Edge 0 k = true := by fin_cases hk <;> decide
    refine ⟨(mem_canonicalSplitMinCut_of_isMax hcap₁ (starVertCap_nonneg hc) (by decide) hg₁Max).2
      (PositiveReachable.single (.inl (SplitHom.original (StarHom.orig (⟨(), h0k⟩ : Ex6Hom 0 k))))
        (by dsimp only [cap₁]
            rw [residualCapacity_inl, SplitHom.assignment_original, starArcCap_orig, ex6_split_orig]
            fin_cases hk <;> (dsimp [ex6Cap, ex6F1, ex6F1Fun]; decide))),
      fun h ↦ by have := hC₁sub h; fin_cases hk <;> simp [K₁] at this⟩
  refine ⟨Ex6Hom, inferInstance, ex6Cap, hcap, ex6Vert, hc, {1, 2}, fun _ ↦ 1, huStar, 1, le_rfl,
    ex6F0, by decide, hf₀max, hF₀, hF₁, ?_, ?_⟩
  · intro k hk; have hmem : k ∈ ({1, 2, 3} : Finset (Fin 6)) := by fin_cases hk <;> decide
    refine ⟨by fin_cases hk <;> decide, by fin_cases hk <;> decide, fun h ↦ h.2 (hkC₀ k hmem).2,
      by rw [hf₀in k]; fin_cases hk <;> decide, (hkC₁ k hmem).1, (hkC₁ k hmem).2⟩
  · ext v; rw [mem_unsaturatedCutEntries_iff, mem_singleton]; fin_cases v
    · simp
    · exact ⟨fun h ↦ absurd h.2.2.2.1 (by rw [hf₀in]; dsimp [ex6Vert]; decide), by simp⟩
    · exact ⟨fun h ↦ absurd h.2.2.2.1 (by rw [hf₀in]; dsimp [ex6Vert]; decide), by simp⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, by decide, fun h ↦ h.2 (hkC₀ 3 (by decide)).2,
        by rw [hf₀in]; dsimp [ex6Vert]; decide, (hkC₁ 3 (by decide)).1, (hkC₁ 3 (by decide)).2⟩⟩
    · exact ⟨fun h ↦ absurd (hC₁sub h.2.2.2.2.1) (by decide), by simp⟩
    · simp
end Witness
end Optimization.NetworkInterdiction
