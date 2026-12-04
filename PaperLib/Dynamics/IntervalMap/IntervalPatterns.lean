module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Dynamics.Interval.Covering
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Interval Cycle Patterns, $P$-Linear Maps, and Baldwin's Forcing Theorem
Combinatorial dynamics on $\mathbb{R}$: periodic cycles (`PaperLib.Dynamics.IsIntervalCycle`),
pattern equivalence (`PaperLib.Dynamics.SameCyclePattern`), pattern forcing
(`PaperLib.Dynamics.ForcesPattern`), canonical $P$-linear maps (`PaperLib.Dynamics.pLinearMap`),
Baldwin's forcing theorem (`PaperLib.Dynamics.forcesPattern_iff_cycle_pLinearMap`), and witnesses.

## Main declarations
- `PaperLib.Dynamics.IsIntervalCycle`, `PaperLib.Dynamics.SameCyclePattern`,
  `PaperLib.Dynamics.ForcesPattern`, `PaperLib.Dynamics.isIntervalCycle_orbit_of_minimalPeriod`,
  `PaperLib.Dynamics.forcesPattern_refl`, `PaperLib.Dynamics.ForcesPattern.trans`
- `PaperLib.Dynamics.leftEndpoint`, `PaperLib.Dynamics.rightEndpoint`,
  `PaperLib.Dynamics.sortedPoint`, `PaperLib.Dynamics.pBasicInterval`,
  `PaperLib.Dynamics.pLinearMap`, `PaperLib.Dynamics.continuous_pLinearMap`,
  `PaperLib.Dynamics.pLinearMap_apply_mem`, `PaperLib.Dynamics.mapsTo_pLinearMap_Icc`,
  `PaperLib.Dynamics.strictMonoOn_or_strictAntiOn_pLinearMap_pBasicInterval`
- `PaperLib.Dynamics.forcesPattern_iff_cycle_pLinearMap`,
  `PaperLib.Dynamics.forcesPattern_periodThree_periodTwo`
-/

public section
namespace PaperLib.Dynamics
open _root_.Dynamics Finset Function Set

section IntervalCycleAndPattern
/-- A finite set $P \subseteq \mathbb{R}$ is an interval cycle for $f : \mathbb{R} \to \mathbb{R}$
if $P$ is nonempty, forward-invariant under $f$, and every $x \in P$ has minimal period $|P|$. -/
@[expose] def IsIntervalCycle (f : ℝ → ℝ) (P : Finset ℝ) : Prop :=
  P.Nonempty ∧ MapsTo f P P ∧ ∀ x ∈ P, minimalPeriod f x = P.card
lemma isIntervalCycle_def (f : ℝ → ℝ) (P : Finset ℝ) : IsIntervalCycle f P =
    (P.Nonempty ∧ MapsTo f P P ∧ ∀ x ∈ P, minimalPeriod f x = P.card) := rfl
@[grind =] lemma isIntervalCycle_iff {f : ℝ → ℝ} {P : Finset ℝ} : IsIntervalCycle f P ↔
    P.Nonempty ∧ MapsTo f P P ∧ ∀ x ∈ P, minimalPeriod f x = P.card := Iff.rfl
namespace IsIntervalCycle
lemma nonempty {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) : P.Nonempty := h.1
lemma mapsTo {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) : MapsTo f P P := h.2.1
lemma minimalPeriod_eq {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) {x : ℝ} (hx : x ∈ P) :
    minimalPeriod f x = P.card := h.2.2 x hx
lemma card_pos {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) : 0 < P.card :=
  h.nonempty.card_pos
lemma isPeriodicPt {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) {x : ℝ} (hx : x ∈ P) :
    IsPeriodicPt f P.card x := (h.minimalPeriod_eq hx) ▸ isPeriodicPt_minimalPeriod f x
lemma iterate_card {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) {x : ℝ} (hx : x ∈ P) :
    (f^[P.card]) x = x := (h.isPeriodicPt hx).eq
lemma iterate_mem {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) {x : ℝ} (hx : x ∈ P)
    (k : ℕ) : (f^[k]) x ∈ P := h.mapsTo.iterate k hx
lemma injOn {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) : InjOn f P := by
  intro x hx y hy hxy
  have hi : ∀ k, (f^[k + 1]) x = (f^[k + 1]) y := fun k ↦ by simp [iterate_succ_apply, hxy]
  have heq := hi (P.card - 1)
  rwa [Nat.sub_add_cancel h.card_pos, h.iterate_card hx, h.iterate_card hy] at heq
/-- Replacing $f$ by a map equal to $f$ on $P$ preserves `PaperLib.Dynamics.IsIntervalCycle`. -/
theorem congr {f g : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) (heq : EqOn g f P) :
    IsIntervalCycle g P := by
  refine ⟨h.nonempty, fun x hx ↦ heq hx ▸ h.mapsTo hx, fun x hx ↦ ?_⟩
  have hiter : ∀ k, (g^[k]) x = (f^[k]) x := fun k ↦ by induction k with
    | zero => rfl | succ k ih => simp [iterate_succ_apply', ih, heq (h.iterate_mem hx k)]
  rw [← h.minimalPeriod_eq hx, minimalPeriod_eq_minimalPeriod_iff]
  intro k; simp [IsPeriodicPt, IsFixedPt, hiter k]
/-- The first $|P|$ forward iterates of any $x \in P$ cover all of $P$. -/
theorem orbit_eq {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) {x : ℝ} (hx : x ∈ P) :
    (Finset.range P.card).image (fun k ↦ (f^[k]) x) = P := by
  refine Finset.eq_of_subset_of_card_le (fun _ hz ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hz; hk ▸ h.iterate_mem hx k) ?_
  rw [Finset.card_image_of_injOn fun i hi j hj hij ↦ (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (h.minimalPeriod_eq hx ▸ Finset.mem_range.mp hi)
    (h.minimalPeriod_eq hx ▸ Finset.mem_range.mp hj)).mp hij, Finset.card_range]
/-- Any two points of an interval cycle $P$ are joined by a forward iterate $< |P|$. -/
theorem exists_iterate_eq {f : ℝ → ℝ} {P : Finset ℝ} (h : IsIntervalCycle f P) {x y : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) : ∃ k < P.card, (f^[k]) x = y := by
  rw [← h.orbit_eq hx] at hy
  exact let ⟨k, hk, hfx⟩ := Finset.mem_image.mp hy; ⟨k, Finset.mem_range.mp hk, hfx⟩
end IsIntervalCycle
lemma isIntervalCycle_singleton_iff {f : ℝ → ℝ} {x : ℝ} :
    IsIntervalCycle f {x} ↔ IsFixedPt f x := by
  refine ⟨fun h ↦ by simpa [IsFixedPt] using h.mapsTo (Finset.mem_singleton_self x),
    fun h ↦ ⟨singleton_nonempty x, fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rw [mem_coe, Finset.mem_singleton] at hy; subst hy; simpa [IsFixedPt] using h.eq
  · rw [Finset.mem_singleton] at hy; subst hy; simpa using minimalPeriod_eq_one_iff_isFixedPt.mpr h
/-- The forward orbit of a point of positive minimal period is an interval cycle of that size. -/
theorem isIntervalCycle_orbit_of_minimalPeriod {f : ℝ → ℝ} {x : ℝ} (hpos : 0 < minimalPeriod f x) :
    IsIntervalCycle f ((Finset.range (minimalPeriod f x)).image (fun k ↦ (f^[k]) x)) ∧
      ((Finset.range (minimalPeriod f x)).image (fun k ↦ (f^[k]) x)).card = minimalPeriod f x := by
  let n := minimalPeriod f x; let P := (Finset.range n).image (fun k ↦ (f^[k]) x)
  have hcard : P.card = n := by
    rw [Finset.card_image_of_injOn fun i hi j hj hij ↦ (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mp hij, Finset.card_range]
  refine ⟨⟨⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩⟩, ?_, ?_⟩, hcard⟩
  · rintro _ hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(k + 1) % n, Finset.mem_range.mpr (Nat.mod_lt _ hpos),
      by rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']⟩
  · intro _ hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hcard]; exact minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp hpos) k
/-- Order-isomorphism conjugacy equivalence of interval cycles $(f, P)$ and $(g, Q)$. -/
@[expose] def SameCyclePattern (f : ℝ → ℝ) (P : Finset ℝ) (g : ℝ → ℝ) (Q : Finset ℝ) : Prop :=
  IsIntervalCycle f P ∧ IsIntervalCycle g Q ∧
    ∃ e : P ≃o Q, ∀ (x : P) (hx : f x.1 ∈ P), (e ⟨f x.1, hx⟩).1 = g (e x).1
lemma sameCyclePattern_def (f : ℝ → ℝ) (P : Finset ℝ) (g : ℝ → ℝ) (Q : Finset ℝ) :
    SameCyclePattern f P g Q = (IsIntervalCycle f P ∧ IsIntervalCycle g Q ∧
      ∃ e : P ≃o Q, ∀ (x : P) (hx : f x.1 ∈ P), (e ⟨f x.1, hx⟩).1 = g (e x).1) := rfl
@[grind =] lemma sameCyclePattern_iff {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ} :
    SameCyclePattern f P g Q ↔ IsIntervalCycle f P ∧ IsIntervalCycle g Q ∧
      ∃ e : P ≃o Q, ∀ (x : P) (hx : f x.1 ∈ P), (e ⟨f x.1, hx⟩).1 = g (e x).1 := Iff.rfl
/-- Reflexivity of `PaperLib.Dynamics.SameCyclePattern` on any interval cycle. -/
theorem IsIntervalCycle.sameCyclePattern_self {f : ℝ → ℝ} {P : Finset ℝ}
    (h : IsIntervalCycle f P) : SameCyclePattern f P f P := ⟨h, h, OrderIso.refl P, fun _ _ ↦ rfl⟩
namespace SameCyclePattern
lemma isIntervalCycle_left {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) : IsIntervalCycle f P := h.1
lemma isIntervalCycle_right {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) : IsIntervalCycle g Q := h.2.1
theorem card_eq {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) : P.card = Q.card :=
  let ⟨_, _, e, _⟩ := h; by simpa using Fintype.card_congr e.toEquiv
/-- Symmetry of `PaperLib.Dynamics.SameCyclePattern`. -/
theorem symm {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) : SameCyclePattern g Q f P := by
  obtain ⟨hP, hQ, e, he⟩ := h; refine ⟨hQ, hP, e.symm, fun y hy ↦ ?_⟩
  have heq : (e ⟨f (e.symm y).1, hP.mapsTo (e.symm y).2⟩).1 = g y.1 := by
    rw [he (e.symm y) (hP.mapsTo (e.symm y).2), e.apply_symm_apply]
  have hinv := congr_arg e.symm (Subtype.ext heq : e ⟨f (e.symm y).1, _⟩ = ⟨g y.1, hy⟩)
  rw [e.symm_apply_apply] at hinv; exact (congr_arg Subtype.val hinv).symm
/-- Transitivity of `PaperLib.Dynamics.SameCyclePattern`. -/
theorem trans {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ} {k : ℝ → ℝ} {R : Finset ℝ}
    (h₁ : SameCyclePattern f P g Q) (h₂ : SameCyclePattern g Q k R) : SameCyclePattern f P k R := by
  obtain ⟨hP, hQ, e₁, he₁⟩ := h₁; obtain ⟨_, hR, e₂, he₂⟩ := h₂
  refine ⟨hP, hR, e₁.trans e₂, fun x hx ↦ ?_⟩
  have hsub : e₁ ⟨f x.1, hx⟩ = ⟨g (e₁ x).1, hQ.mapsTo (e₁ x).2⟩ := Subtype.ext (he₁ x hx)
  change (e₂ (e₁ ⟨f x.1, hx⟩)).1 = k (e₂ (e₁ x)).1; rw [hsub, he₂ (e₁ x) (hQ.mapsTo (e₁ x).2)]
theorem congr_left {f f' : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) (heq : EqOn f' f P) : SameCyclePattern f' P g Q := by
  obtain ⟨hP, hQ, e, he⟩ := h; refine ⟨hP.congr heq, hQ, e, fun x hx ↦ ?_⟩; have hfx := heq x.2
  rw [show (⟨f' x.1, hx⟩ : P) = ⟨f x.1, hfx ▸ hx⟩ from Subtype.ext hfx, he x (hfx ▸ hx)]
theorem congr_right {f : ℝ → ℝ} {P : Finset ℝ} {g g' : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) (heq : EqOn g' g Q) : SameCyclePattern f P g' Q :=
  (h.symm.congr_left heq).symm
end SameCyclePattern
/-- Pattern $(P, f)$ forces $(Q, g)$ on every continuous self-map of a closed interval. -/
@[expose] def ForcesPattern (P : Finset ℝ) (f : ℝ → ℝ) (Q : Finset ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (h : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn h (Icc a b) → MapsTo h (Icc a b) (Icc a b) →
    (∃ P' : Finset ℝ, (↑P' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern f P h P') →
    ∃ Q' : Finset ℝ, (↑Q' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern g Q h Q'
lemma forcesPattern_def (P : Finset ℝ) (f : ℝ → ℝ) (Q : Finset ℝ) (g : ℝ → ℝ) :
    ForcesPattern P f Q g = (∀ (h : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn h (Icc a b) →
      MapsTo h (Icc a b) (Icc a b) →
      (∃ P' : Finset ℝ, (↑P' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern f P h P') →
      ∃ Q' : Finset ℝ, (↑Q' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern g Q h Q') := rfl
@[grind =] lemma forcesPattern_iff {P : Finset ℝ} {f : ℝ → ℝ} {Q : Finset ℝ} {g : ℝ → ℝ} :
    ForcesPattern P f Q g ↔ ∀ (h : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn h (Icc a b) →
      MapsTo h (Icc a b) (Icc a b) →
      (∃ P' : Finset ℝ, (↑P' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern f P h P') →
      ∃ Q' : Finset ℝ, (↑Q' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern g Q h Q' := Iff.rfl
/-- Reflexivity of `PaperLib.Dynamics.ForcesPattern`. -/
theorem forcesPattern_refl (P : Finset ℝ) (f : ℝ → ℝ) : ForcesPattern P f P f :=
  fun _ _ _ _ _ _ h ↦ h
/-- Transitivity of `PaperLib.Dynamics.ForcesPattern`. -/
theorem ForcesPattern.trans {P : Finset ℝ} {f : ℝ → ℝ} {Q : Finset ℝ} {g : ℝ → ℝ} {R : Finset ℝ}
    {k : ℝ → ℝ} (h₁ : ForcesPattern P f Q g) (h₂ : ForcesPattern Q g R k) :
    ForcesPattern P f R k := fun h a b hab hc hm hP ↦ h₂ h a b hab hc hm (h₁ h a b hab hc hm hP)
/-- Equivalent cyclic patterns mutually force each other. -/
theorem SameCyclePattern.forcesPattern {f : ℝ → ℝ} {P : Finset ℝ} {g : ℝ → ℝ} {Q : Finset ℝ}
    (h : SameCyclePattern f P g Q) : ForcesPattern P f Q g :=
  fun _ _ _ _ _ _ ⟨P', hsub, hpat⟩ ↦ ⟨P', hsub, h.symm.trans hpat⟩

end IntervalCycleAndPattern

section PLinearMap
/-- Leftmost endpoint of $P \subseteq \mathbb{R}$ (defaulting to $0$ when empty). -/
@[expose] noncomputable def leftEndpoint (P : Finset ℝ) : ℝ :=
  if h : P.Nonempty then P.min' h else 0
/-- Rightmost endpoint of $P \subseteq \mathbb{R}$ (defaulting to $0$ when empty). -/
@[expose] noncomputable def rightEndpoint (P : Finset ℝ) : ℝ :=
  if h : P.Nonempty then P.max' h else 0
lemma leftEndpoint_def (P : Finset ℝ) :
    leftEndpoint P = if h : P.Nonempty then P.min' h else 0 := rfl
lemma rightEndpoint_def (P : Finset ℝ) :
    rightEndpoint P = if h : P.Nonempty then P.max' h else 0 := rfl
lemma leftEndpoint_of_nonempty {P : Finset ℝ} (h : P.Nonempty) : leftEndpoint P = P.min' h :=
  by simp only [leftEndpoint_def, h, ↓reduceDIte]
lemma rightEndpoint_of_nonempty {P : Finset ℝ} (h : P.Nonempty) : rightEndpoint P = P.max' h :=
  by simp only [rightEndpoint_def, h, ↓reduceDIte]
@[simp, grind =] lemma leftEndpoint_empty : leftEndpoint ∅ = 0 := by simp [leftEndpoint_def]
@[simp, grind =] lemma rightEndpoint_empty : rightEndpoint ∅ = 0 := by simp [rightEndpoint_def]
@[simp, grind =] lemma leftEndpoint_singleton (x : ℝ) : leftEndpoint {x} = x :=
  by rw [leftEndpoint_of_nonempty (singleton_nonempty x), min'_singleton]
@[simp, grind =] lemma rightEndpoint_singleton (x : ℝ) : rightEndpoint {x} = x :=
  by rw [rightEndpoint_of_nonempty (singleton_nonempty x), max'_singleton]
lemma leftEndpoint_mem {P : Finset ℝ} (h : P.Nonempty) : leftEndpoint P ∈ P :=
  leftEndpoint_of_nonempty h ▸ min'_mem P h
lemma rightEndpoint_mem {P : Finset ℝ} (h : P.Nonempty) : rightEndpoint P ∈ P :=
  rightEndpoint_of_nonempty h ▸ max'_mem P h
lemma leftEndpoint_le {P : Finset ℝ} {x : ℝ} (hx : x ∈ P) : leftEndpoint P ≤ x :=
  leftEndpoint_of_nonempty ⟨x, hx⟩ ▸ min'_le P x hx
lemma le_rightEndpoint {P : Finset ℝ} {x : ℝ} (hx : x ∈ P) : x ≤ rightEndpoint P :=
  rightEndpoint_of_nonempty ⟨x, hx⟩ ▸ le_max' P x hx
lemma mem_Icc_endpoints_of_mem {P : Finset ℝ} {x : ℝ} (hx : x ∈ P) :
    x ∈ Icc (leftEndpoint P) (rightEndpoint P) := ⟨leftEndpoint_le hx, le_rightEndpoint hx⟩
lemma subset_Icc_endpoints (P : Finset ℝ) :
    (↑P : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P) := fun _ hx ↦ mem_Icc_endpoints_of_mem hx
lemma leftEndpoint_le_rightEndpoint (P : Finset ℝ) : leftEndpoint P ≤ rightEndpoint P := by
  by_cases h : P.Nonempty; · exact leftEndpoint_le (rightEndpoint_mem h)
  · simp [leftEndpoint_def, rightEndpoint_def, h]
/-- The $i$-th sorted point of $P \subseteq \mathbb{R}$, via `Finset.orderEmbOfFin`. -/
@[expose] noncomputable def sortedPoint (P : Finset ℝ) (i : Fin P.card) : ℝ :=
  P.orderEmbOfFin rfl i
/-- Left endpoint $p_i$ of the $i$-th $P$-basic interval. -/
noncomputable abbrev pBasicLeft (P : Finset ℝ) (i : Fin (P.card - 1)) : ℝ :=
  sortedPoint P ⟨i.1, Nat.lt_of_lt_pred i.2⟩
/-- Right endpoint $p_{i+1}$ of the $i$-th $P$-basic interval. -/
noncomputable abbrev pBasicRight (P : Finset ℝ) (i : Fin (P.card - 1)) : ℝ :=
  sortedPoint P ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
lemma sortedPoint_def (P : Finset ℝ) (i : Fin P.card) : sortedPoint P i = P.orderEmbOfFin rfl i :=
  rfl
lemma sortedPoint_strictMono (P : Finset ℝ) : StrictMono (sortedPoint P) :=
  (P.orderEmbOfFin rfl).strictMono
lemma sortedPoint_mem (P : Finset ℝ) (i : Fin P.card) : sortedPoint P i ∈ P :=
  orderEmbOfFin_mem P rfl i
lemma exists_sortedPoint_eq {P : Finset ℝ} {x : ℝ} (hx : x ∈ P) :
    ∃ i : Fin P.card, sortedPoint P i = x :=
  Set.mem_range.mp ((range_orderEmbOfFin P rfl).symm ▸ Finset.mem_coe.mpr hx)
lemma sortedPoint_zero {P : Finset ℝ} (h : P.Nonempty) :
    sortedPoint P ⟨0, h.card_pos⟩ = leftEndpoint P :=
  by rw [sortedPoint_def, orderEmbOfFin_zero rfl h.card_pos, leftEndpoint_of_nonempty h]
lemma sortedPoint_last {P : Finset ℝ} (h : P.Nonempty) :
    sortedPoint P ⟨P.card - 1, Nat.sub_lt h.card_pos Nat.zero_lt_one⟩ = rightEndpoint P :=
  by rw [sortedPoint_def, orderEmbOfFin_last rfl h.card_pos, rightEndpoint_of_nonempty h]
/-- The $i$-th $P$-basic closed interval $[p_i, p_{i+1}]$. -/
@[expose] noncomputable def pBasicInterval (P : Finset ℝ) (i : Fin (P.card - 1)) : Set ℝ :=
  Icc (pBasicLeft P i) (pBasicRight P i)
lemma pBasicInterval_def (P : Finset ℝ) (i : Fin (P.card - 1)) :
    pBasicInterval P i = Icc (pBasicLeft P i) (pBasicRight P i) := rfl
@[simp, grind =] lemma mem_pBasicInterval_iff {P : Finset ℝ} {i : Fin (P.card - 1)} {x : ℝ} :
    x ∈ pBasicInterval P i ↔ pBasicLeft P i ≤ x ∧ x ≤ pBasicRight P i := Iff.rfl
lemma pBasicLeft_lt_pBasicRight (P : Finset ℝ) (i : Fin (P.card - 1)) :
    pBasicLeft P i < pBasicRight P i :=
  sortedPoint_strictMono P (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
lemma pBasicInterval_subset_Icc (P : Finset ℝ) (i : Fin (P.card - 1)) :
    pBasicInterval P i ⊆ Icc (leftEndpoint P) (rightEndpoint P) :=
  Icc_subset_Icc (leftEndpoint_le (sortedPoint_mem P _)) (le_rightEndpoint (sortedPoint_mem P _))
/-- No element of $P$ lies strictly inside a $P$-basic interval $(p_i, p_{i+1})$. -/
lemma notMem_Ioo_sortedPoint {P : Finset ℝ} (i : Fin (P.card - 1)) {x : ℝ} (hx : x ∈ P) :
    x ∉ Ioo (pBasicLeft P i) (pBasicRight P i) := by
  rintro ⟨hlo, hhi⟩; obtain ⟨j, rfl⟩ := exists_sortedPoint_eq hx
  have h1 : i.1 < j.1 := (sortedPoint_strictMono P).lt_iff_lt.mp hlo
  have h2 : j.1 < i.1 + 1 := (sortedPoint_strictMono P).lt_iff_lt.mp hhi; omega
/-- Every point between the endpoints of $P$ ($|P| \ge 2$) lies in some $P$-basic interval. -/
theorem exists_mem_pBasicInterval_of_mem_Icc {P : Finset ℝ} (h2 : 2 ≤ P.card) {x : ℝ}
    (hx : x ∈ Icc (leftEndpoint P) (rightEndpoint P)) :
    ∃ i : Fin (P.card - 1), x ∈ pBasicInterval P i := by
  let S : Finset (Fin P.card) := Finset.univ.filter fun j ↦ sortedPoint P j ≤ x
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [sortedPoint_zero (Finset.card_pos.mp (by omega))]; exact hx.1⟩⟩
  let j := S.max' hS; have hj_le := (Finset.mem_filter.mp (S.max'_mem hS)).2
  by_cases hj_last : j.1 = P.card - 1
  · have hlast : sortedPoint P j = rightEndpoint P := by
      rw [show j = ⟨P.card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ from Fin.ext hj_last,
        sortedPoint_last (Finset.card_pos.mp (by omega))]
    have hlt2 : P.card - 2 < P.card - 1 := by omega
    refine ⟨⟨P.card - 2, hlt2⟩, ?_⟩; rw [le_antisymm hx.2 (hlast ▸ hj_le), mem_pBasicInterval_iff]
    have htop : rightEndpoint P = pBasicRight P ⟨P.card - 2, hlt2⟩ := by
      rw [← sortedPoint_last (Finset.card_pos.mp (by omega))]
      exact congr_arg (sortedPoint P) (Fin.ext (show P.card - 1 = P.card - 2 + 1 by omega))
    rw [htop]; exact ⟨(pBasicLeft_lt_pBasicRight P ⟨P.card - 2, hlt2⟩).le, le_rfl⟩
  · have hj_lt : j.1 < P.card - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt j.2) hj_last
    refine ⟨⟨j.1, hj_lt⟩, mem_pBasicInterval_iff.mpr ⟨hj_le, ?_⟩⟩; by_contra! hgt
    have hle := S.le_max' ⟨j.1 + 1, Nat.add_lt_of_lt_sub hj_lt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    change j.1 + 1 ≤ j.1 at hle; omega
/-- Canonical $P$-linear map: piecewise-affine on $P$-basic intervals and constant outside. -/
@[expose] noncomputable def pLinearMap (f : ℝ → ℝ) (P : Finset ℝ) (x : ℝ) : ℝ :=
  if h : P.Nonempty then f (sortedPoint P ⟨0, h.card_pos⟩) + ∑ i : Fin (P.card - 1),
    (f (pBasicRight P i) - f (pBasicLeft P i)) * ((max (pBasicLeft P i) (min (pBasicRight P i) x) -
      pBasicLeft P i) / (pBasicRight P i - pBasicLeft P i)) else 0
lemma pLinearMap_def (f : ℝ → ℝ) (P : Finset ℝ) : pLinearMap f P = fun x ↦
    if h : P.Nonempty then f (sortedPoint P ⟨0, h.card_pos⟩) + ∑ i : Fin (P.card - 1),
      (f (pBasicRight P i) - f (pBasicLeft P i)) * ((max (pBasicLeft P i)
        (min (pBasicRight P i) x) - pBasicLeft P i) / (pBasicRight P i - pBasicLeft P i)) else 0 :=
  rfl
lemma pLinearMap_apply (f : ℝ → ℝ) (P : Finset ℝ) (x : ℝ) : pLinearMap f P x =
    if h : P.Nonempty then f (sortedPoint P ⟨0, h.card_pos⟩) + ∑ i : Fin (P.card - 1),
      (f (pBasicRight P i) - f (pBasicLeft P i)) * ((max (pBasicLeft P i)
        (min (pBasicRight P i) x) - pBasicLeft P i) / (pBasicRight P i - pBasicLeft P i)) else 0 :=
  rfl
@[simp, grind =] lemma pLinearMap_empty (f : ℝ → ℝ) (x : ℝ) : pLinearMap f ∅ x = 0 := by
  simp [pLinearMap_apply]
/-- `PaperLib.Dynamics.pLinearMap f P` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_pLinearMap (f : ℝ → ℝ) (P : Finset ℝ) : Continuous (pLinearMap f P) := by
  rw [pLinearMap_def]; by_cases h : P.Nonempty <;> simp only [h, ↓reduceDIte]
  · fun_prop
  · exact continuous_const
private lemma ramp_of_le {a b x : ℝ} (hx : x ≤ a) : (max a (min b x) - a) / (b - a) = 0 := by
  rw [max_eq_left ((min_le_right b x).trans hx), sub_self, zero_div]
private lemma ramp_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    (max a (min b x) - a) / (b - a) = 1 := by
  rw [min_eq_left hx, max_eq_right hab.le, div_self (sub_ne_zero.mpr hab.ne')]
private lemma ramp_of_mem {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    (max a (min b x) - a) / (b - a) = (x - a) / (b - a) := by
  rw [min_eq_right hxb, max_eq_right hxa]
private lemma sum_sortedPoint_diff (f : ℝ → ℝ) {P : Finset ℝ} (h : P.Nonempty) (k : ℕ)
    (hk : k < P.card) :
    f (sortedPoint P ⟨0, h.card_pos⟩) + ∑ i ∈ Finset.range k, (if hi : i + 1 < P.card then
      f (sortedPoint P ⟨i + 1, hi⟩) - f (sortedPoint P ⟨i, by omega⟩) else 0) =
    f (sortedPoint P ⟨k, hk⟩) := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega)]; simp only [hk, ↓reduceDIte]; ring
/-- Left-ray constancy of `PaperLib.Dynamics.pLinearMap f P`. -/
theorem pLinearMap_of_le_leftEndpoint (f : ℝ → ℝ) {P : Finset ℝ} (h : P.Nonempty) {x : ℝ}
    (hx : x ≤ leftEndpoint P) : pLinearMap f P x = f (leftEndpoint P) := by
  rw [pLinearMap_apply]; simp only [h, ↓reduceDIte, sortedPoint_zero h]
  rw [Finset.sum_eq_zero fun i _ ↦
    by rw [ramp_of_le (hx.trans (leftEndpoint_le (sortedPoint_mem P _))), mul_zero], add_zero]
/-- Right-ray constancy of `PaperLib.Dynamics.pLinearMap f P`. -/
theorem pLinearMap_of_rightEndpoint_le (f : ℝ → ℝ) {P : Finset ℝ} (h : P.Nonempty) {x : ℝ}
    (hx : rightEndpoint P ≤ x) : pLinearMap f P x = f (rightEndpoint P) := by
  rw [pLinearMap_apply]; simp only [h, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [ramp_of_ge (pBasicLeft_lt_pBasicRight P i)
    ((le_rightEndpoint (sortedPoint_mem P _)).trans hx), mul_one]]
  rw [show (∑ i : Fin (P.card - 1), (f (pBasicRight P i) - f (pBasicLeft P i))) =
      ∑ i ∈ Finset.range (P.card - 1), if hi : i + 1 < P.card then
        f (sortedPoint P ⟨i + 1, hi⟩) - f (sortedPoint P ⟨i, by omega⟩) else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [pBasicLeft, pBasicRight, Nat.add_lt_of_lt_sub i.2],
    sum_sortedPoint_diff f h (P.card - 1) (Nat.sub_lt h.card_pos Nat.zero_lt_one),
    sortedPoint_last h]
/-- Affine formula for `PaperLib.Dynamics.pLinearMap` on a $P$-basic interval $[p_k, p_{k+1}]$. -/
theorem pLinearMap_eq_on_pBasicInterval (f : ℝ → ℝ) {P : Finset ℝ} (k : Fin (P.card - 1))
    {x : ℝ} (hx : x ∈ pBasicInterval P k) :
    pLinearMap f P x = f (pBasicLeft P k) + (f (pBasicRight P k) - f (pBasicLeft P k)) *
      ((x - pBasicLeft P k) / (pBasicRight P k - pBasicLeft P k)) := by
  have hk_lt := k.2; have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  rw [pLinearMap_apply]; simp only [hne, ↓reduceDIte]
  let term : ℕ → ℝ := fun i ↦ if hi : i < P.card - 1 then
    (f (pBasicRight P ⟨i, hi⟩) - f (pBasicLeft P ⟨i, hi⟩)) *
      ((max (pBasicLeft P ⟨i, hi⟩) (min (pBasicRight P ⟨i, hi⟩) x) - pBasicLeft P ⟨i, hi⟩) /
        (pBasicRight P ⟨i, hi⟩ - pBasicLeft P ⟨i, hi⟩)) else 0
  have hfun : (fun i : Fin (P.card - 1) ↦ (f (pBasicRight P i) - f (pBasicLeft P i)) *
      ((max (pBasicLeft P i) (min (pBasicRight P i) x) - pBasicLeft P i) /
        (pBasicRight P i - pBasicLeft P i))) = fun i ↦ term i.1 := by ext i; simp [term, i.2]
  rw [hfun, Fin.sum_univ_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ hk_lt.le,
    Finset.sum_eq_sum_Ico_succ_bot hk_lt]
  have hleft : ∑ i ∈ Finset.range k.1, term i = ∑ i ∈ Finset.range k.1, (if hi : i + 1 < P.card then
      f (sortedPoint P ⟨i + 1, hi⟩) - f (sortedPoint P ⟨i, by omega⟩) else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hik := Finset.mem_range.mp hi; have hi' := hik.trans hk_lt
      simp only [term, hi', show i + 1 < P.card by omega, dite_true]
      rw [ramp_of_ge (pBasicLeft_lt_pBasicRight P ⟨i, hi'⟩)
        (((sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr hik)).trans hx.1), mul_one]
  have hright : ∑ i ∈ Finset.Ico (k.1 + 1) (P.card - 1), term i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; simp only [term, hi.2, dite_true]
      rw [ramp_of_le (hx.2.trans ((sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr hi.1))),
        mul_zero]
  have hmid : term k.1 = (f (pBasicRight P k) - f (pBasicLeft P k)) *
      ((x - pBasicLeft P k) / (pBasicRight P k - pBasicLeft P k)) := by
    simp only [term, hk_lt, dite_true]; rw [ramp_of_mem hx.1 hx.2]
  rw [show f (sortedPoint P ⟨0, hne.card_pos⟩) + (∑ i ∈ Finset.range k.1, term i +
      (term k.1 + ∑ i ∈ Finset.Ico (k.1 + 1) (P.card - 1), term i)) =
      (f (sortedPoint P ⟨0, hne.card_pos⟩) + ∑ i ∈ Finset.range k.1, term i) +
        ∑ i ∈ Finset.Ico (k.1 + 1) (P.card - 1), term i + term k.1 by ring,
    hleft, sum_sortedPoint_diff f hne k.1 (Nat.lt_of_lt_pred hk_lt), hright, add_zero, hmid]
/-- Difference formula on each $P$-basic interval $[p_k, p_{k+1}]$. -/
theorem pLinearMap_sub_eq_slope_mul (f : ℝ → ℝ) {P : Finset ℝ} (k : Fin (P.card - 1))
    {x y : ℝ} (hx : x ∈ pBasicInterval P k) (hy : y ∈ pBasicInterval P k) :
    pLinearMap f P x - pLinearMap f P y =
      ((f (pBasicRight P k) - f (pBasicLeft P k)) / (pBasicRight P k - pBasicLeft P k)) *
        (x - y) := by
  rw [pLinearMap_eq_on_pBasicInterval f k hx, pLinearMap_eq_on_pBasicInterval f k hy]; ring
/-- `PaperLib.Dynamics.pLinearMap f P` agrees with $f$ at every point of $P$. -/
@[simp, grind =] theorem pLinearMap_apply_mem (f : ℝ → ℝ) {P : Finset ℝ} {x : ℝ} (hx : x ∈ P) :
    pLinearMap f P x = f x := by
  have hne : P.Nonempty := ⟨x, hx⟩; obtain ⟨k, rfl⟩ := exists_sortedPoint_eq hx
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [show sortedPoint P k = leftEndpoint P from
      (sortedPoint_zero hne).symm ▸ congr_arg (sortedPoint P) (Fin.ext hk0),
      pLinearMap_of_le_leftEndpoint f hne le_rfl]
  · let i : Fin (P.card - 1) := ⟨k.1 - 1, by omega⟩
    have hi_r : pBasicRight P i = sortedPoint P k :=
      congr_arg (sortedPoint P) (Fin.ext (by dsimp [i]; omega))
    rw [pLinearMap_eq_on_pBasicInterval f i ⟨hi_r ▸ (pBasicLeft_lt_pBasicRight P i).le, hi_r.ge⟩,
      hi_r, div_self (sub_ne_zero.mpr (hi_r ▸ (pBasicLeft_lt_pBasicRight P i).ne')), mul_one,
      add_sub_cancel]
/-- Convex-hull self-mapping of `PaperLib.Dynamics.pLinearMap f P` when $f(P) \subseteq P$. -/
theorem mapsTo_pLinearMap_Icc {f : ℝ → ℝ} {P : Finset ℝ} (hP : P.Nonempty) (hmaps : MapsTo f P P) :
    MapsTo (pLinearMap f P) (Icc (leftEndpoint P) (rightEndpoint P))
      (Icc (leftEndpoint P) (rightEndpoint P)) := fun x hx ↦ by
  rcases Nat.lt_or_ge P.card 2 with hlt2 | hge2
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hP.card_pos)
    simp only [leftEndpoint_singleton, rightEndpoint_singleton, Set.mem_Icc] at hx
    rw [le_antisymm hx.2 hx.1, pLinearMap_apply_mem f (Finset.mem_singleton_self y)]
    exact mem_Icc_endpoints_of_mem (hmaps (Finset.mem_singleton_self y))
  · obtain ⟨k, hkx⟩ := exists_mem_pBasicInterval_of_mem_Icc hge2 hx
    rw [pLinearMap_eq_on_pBasicInterval f k hkx]
    have hden := sub_pos.mpr (pBasicLeft_lt_pBasicRight P k)
    set t := (x - pBasicLeft P k) / (pBasicRight P k - pBasicLeft P k)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hkx.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hkx.2 _)
    have hf0 := mem_Icc_endpoints_of_mem (hmaps (sortedPoint_mem P ⟨k.1, Nat.lt_of_lt_pred k.2⟩))
    have hf1 := mem_Icc_endpoints_of_mem
      (hmaps (sortedPoint_mem P ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩))
    rw [show f (pBasicLeft P k) + (f (pBasicRight P k) - f (pBasicLeft P k)) * t =
      (1 - t) * f (pBasicLeft P k) + t * f (pBasicRight P k) by ring]
    exact ⟨by nlinarith [hf0.1, hf1.1], by nlinarith [hf0.2, hf1.2]⟩
/-- Any interval cycle $P$ of $f$ is an interval cycle of `PaperLib.Dynamics.pLinearMap f P`. -/
theorem isIntervalCycle_pLinearMap {f : ℝ → ℝ} {P : Finset ℝ} (hP : IsIntervalCycle f P) :
    IsIntervalCycle (pLinearMap f P) P := hP.congr fun _ hx ↦ pLinearMap_apply_mem f hx
/-- Strict increase of `PaperLib.Dynamics.pLinearMap f P` on $I_k$ when $f(p_k) < f(p_{k+1})$. -/
theorem strictMonoOn_pLinearMap_pBasicInterval_of_lt {f : ℝ → ℝ} {P : Finset ℝ}
    (k : Fin (P.card - 1)) (hlt : f (pBasicLeft P k) < f (pBasicRight P k)) :
    StrictMonoOn (pLinearMap f P) (pBasicInterval P k) := fun _ hx _ hy hxy ↦ by
  rw [← sub_pos, pLinearMap_sub_eq_slope_mul f k hy hx]
  exact mul_pos (div_pos (sub_pos.mpr hlt) (sub_pos.mpr (pBasicLeft_lt_pBasicRight P k)))
    (sub_pos.mpr hxy)
/-- Strict decrease of `PaperLib.Dynamics.pLinearMap f P` on $I_k$ when $f(p_{k+1}) < f(p_k)$. -/
theorem strictAntiOn_pLinearMap_pBasicInterval_of_lt {f : ℝ → ℝ} {P : Finset ℝ}
    (k : Fin (P.card - 1)) (hlt : f (pBasicRight P k) < f (pBasicLeft P k)) :
    StrictAntiOn (pLinearMap f P) (pBasicInterval P k) := fun _ hx _ hy hxy ↦ by
  rw [← sub_pos, pLinearMap_sub_eq_slope_mul f k hx hy]; exact mul_pos_of_neg_of_neg
    (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (pBasicLeft_lt_pBasicRight P k)))
    (sub_neg.mpr hxy)
/-- Branchwise strict monotonicity of `PaperLib.Dynamics.pLinearMap f P` for a cycle $P$. -/
theorem strictMonoOn_or_strictAntiOn_pLinearMap_pBasicInterval {f : ℝ → ℝ} {P : Finset ℝ}
    (hP : IsIntervalCycle f P) (k : Fin (P.card - 1)) :
    StrictMonoOn (pLinearMap f P) (pBasicInterval P k) ∨
      StrictAntiOn (pLinearMap f P) (pBasicInterval P k) :=
  (lt_or_gt_of_ne fun heq ↦ (pBasicLeft_lt_pBasicRight P k).ne
    (hP.injOn (sortedPoint_mem P _) (sortedPoint_mem P _) heq)).imp
    (strictMonoOn_pLinearMap_pBasicInterval_of_lt k)
    (strictAntiOn_pLinearMap_pBasicInterval_of_lt k)
/-- Image of $[p_k, p_{k+1}]$ under `PaperLib.Dynamics.pLinearMap f P`. -/
theorem image_pLinearMap_pBasicInterval (f : ℝ → ℝ) {P : Finset ℝ} (k : Fin (P.card - 1)) :
    pLinearMap f P '' pBasicInterval P k = uIcc (f (pBasicLeft P k)) (f (pBasicRight P k)) := by
  have hlt := pBasicLeft_lt_pBasicRight P k; refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; rw [pLinearMap_eq_on_pBasicInterval f k hx]
    set t := (x - pBasicLeft P k) / (pBasicRight P k - pBasicLeft P k)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx.2 _)
    rw [show f (pBasicLeft P k) + (f (pBasicRight P k) - f (pBasicLeft P k)) * t =
      (1 - t) * f (pBasicLeft P k) + t * f (pBasicRight P k) by ring, Set.mem_uIcc]
    rcases le_total (f (pBasicLeft P k)) (f (pBasicRight P k)) with hle | hle <;>
      [exact Or.inl ⟨by nlinarith, by nlinarith⟩; exact Or.inr ⟨by nlinarith, by nlinarith⟩]
  · have hsurj := (continuous_pLinearMap f P).continuousOn.surjOn_uIcc
      (show pBasicLeft P k ∈ Icc (pBasicLeft P k) (pBasicRight P k) from ⟨le_rfl, hlt.le⟩)
      ⟨hlt.le, le_rfl⟩
    rwa [pLinearMap_apply_mem f (sortedPoint_mem P _),
      pLinearMap_apply_mem f (sortedPoint_mem P _)] at hsurj

end PLinearMap

section BaldwinTheorem
private noncomputable def basicIdx {P : Finset ℝ} (h2 : 2 ≤ P.card) (y : ℝ) : Fin (P.card - 1) :=
  by classical exact if h : ∃ i : Fin (P.card - 1), y ∈ Ioo (pBasicLeft P i) (pBasicRight P i)
       then h.choose else ⟨0, by omega⟩
private lemma mem_Ioo_basicIdx {P : Finset ℝ} (h2 : 2 ≤ P.card) {y : ℝ}
    (hy : y ∈ Icc (leftEndpoint P) (rightEndpoint P)) (hyP : y ∉ P) :
    y ∈ Ioo (pBasicLeft P (basicIdx h2 y)) (pBasicRight P (basicIdx h2 y)) := by
  classical
  obtain ⟨i, hi⟩ := exists_mem_pBasicInterval_of_mem_Icc h2 hy
  have hex : ∃ j : Fin (P.card - 1), y ∈ Ioo (pBasicLeft P j) (pBasicRight P j) :=
    ⟨i, hi.1.lt_of_ne fun h ↦ hyP (h ▸ sortedPoint_mem P _),
      hi.2.lt_of_ne fun h ↦ hyP (h ▸ sortedPoint_mem P _)⟩
  simpa only [basicIdx, hex, ↓reduceDIte] using hex.choose_spec
private lemma basicIdx_lt_of_lt {P : Finset ℝ} (h2 : 2 ≤ P.card) {y z : ℝ}
    (hy : y ∈ Icc (leftEndpoint P) (rightEndpoint P)) (hyP : y ∉ P)
    (hz : z ∈ Icc (leftEndpoint P) (rightEndpoint P)) (hzP : z ∉ P)
    (hyz : y < z) (hne : basicIdx h2 y ≠ basicIdx h2 z) : basicIdx h2 y < basicIdx h2 z := by
  by_contra! hle
  have hle' : pBasicRight P (basicIdx h2 z) ≤ pBasicLeft P (basicIdx h2 y) :=
    (sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr (lt_of_le_of_ne hle hne.symm))
  linarith [(mem_Ioo_basicIdx h2 hz hzP).2, (mem_Ioo_basicIdx h2 hy hyP).1]
private lemma pBasicInterval_subset_uIcc_of_step {f : ℝ → ℝ} {P : Finset ℝ}
    (i j : Fin (P.card - 1)) {y : ℝ} (hy : y ∈ pBasicInterval P i)
    (hfy : pLinearMap f P y ∈ Ioo (pBasicLeft P j) (pBasicRight P j))
    (hf0 : f (pBasicLeft P i) ∈ P) (hf1 : f (pBasicRight P i) ∈ P) :
    pBasicInterval P j ⊆ uIcc (f (pBasicLeft P i)) (f (pBasicRight P i)) := by
  have himg : pLinearMap f P y ∈ uIcc (f (pBasicLeft P i)) (f (pBasicRight P i)) :=
    image_pLinearMap_pBasicInterval f i ▸ mem_image_of_mem _ hy
  refine Set.Icc_subset_Icc ?_ ?_
  · by_contra! g; exact notMem_Ioo_sortedPoint j (min_rec' _ hf0 hf1) ⟨g, himg.1.trans_lt hfy.2⟩
  · by_contra! l; exact notMem_Ioo_sortedPoint j (max_rec' _ hf0 hf1) ⟨hfy.1.trans_le himg.2, l⟩
private lemma sameCyclePattern_of_iterate_order {f g : ℝ → ℝ} {P Q : Finset ℝ}
    (hP : IsIntervalCycle f P) (hQ : IsIntervalCycle g Q) (hcard : P.card = Q.card)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ P) (hy₀ : y₀ ∈ Q)
    (hord : ∀ j k : ℕ, j < P.card → k < P.card →
      ((f^[j]) x₀ < (f^[k]) x₀ ↔ (g^[j]) y₀ < (g^[k]) y₀)) : SameCyclePattern f P g Q := by
  let m := P.card; let φP : Fin m → P := fun r ↦ ⟨(f^[r.1]) x₀, hP.iterate_mem hx₀ r.1⟩
  let φQ : Fin m → Q := fun r ↦ ⟨(g^[r.1]) y₀, hQ.iterate_mem hy₀ r.1⟩
  have hφP_bij : Bijective φP := ⟨fun r₁ r₂ e ↦ Fin.ext
    ((iterate_eq_iterate_iff_of_lt_minimalPeriod (hP.minimalPeriod_eq hx₀ ▸ r₁.2)
      (hP.minimalPeriod_eq hx₀ ▸ r₂.2)).mp (congr_arg Subtype.val e)),
    fun x ↦ let ⟨k, hk, hfk⟩ := hP.exists_iterate_eq hx₀ x.2; ⟨⟨k, hk⟩, Subtype.ext hfk⟩⟩
  have hφQ_bij : Bijective φQ := ⟨fun r₁ r₂ e ↦ Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
    (by rw [hQ.minimalPeriod_eq hy₀, ← hcard]; exact r₁.2)
    (by rw [hQ.minimalPeriod_eq hy₀, ← hcard]; exact r₂.2)).mp (congr_arg Subtype.val e)),
    fun y ↦ let ⟨k, hk, hgk⟩ := hQ.exists_iterate_eq hy₀ y.2
      ⟨⟨k, by change k < P.card; rw [hcard]; exact hk⟩, Subtype.ext hgk⟩⟩
  let eEquiv : P ≃ Q := (Equiv.ofBijective φP hφP_bij).symm.trans (Equiv.ofBijective φQ hφQ_bij)
  have heEquiv_apply : ∀ r : Fin m, eEquiv (φP r) = φQ r := fun r ↦ by
    dsimp only [eEquiv, Equiv.trans_apply]; change Equiv.ofBijective φQ hφQ_bij
      ((Equiv.ofBijective φP hφP_bij).symm ((Equiv.ofBijective φP hφP_bij) r)) = φQ r
    rw [Equiv.symm_apply_apply]; rfl
  let e : P ≃o Q :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {x y} ↦ by
        obtain ⟨r₁, rfl⟩ := hφP_bij.2 x; obtain ⟨r₂, rfl⟩ := hφP_bij.2 y
        change (eEquiv (φP r₁)).1 ≤ (eEquiv (φP r₂)).1 ↔ (φP r₁).1 ≤ (φP r₂).1
        rw [heEquiv_apply, heEquiv_apply, ← not_lt, ← not_lt]
        exact (hord r₂.1 r₁.1 r₂.2 r₁.2).symm.not }
  refine ⟨hP, hQ, e, fun x hx ↦ ?_⟩; obtain ⟨r, rfl⟩ := hφP_bij.2 x
  let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ hP.card_pos⟩
  have hstepP : (⟨f (φP r).1, hx⟩ : P) = φP r' := Subtype.ext (by
    dsimp only [φP, r']; rw [← Function.iterate_succ_apply' f r.1 x₀, Nat.succ_eq_add_one,
      show (r.1 + 1) % m = (r.1 + 1) % minimalPeriod f x₀ from
        congr_arg ((r.1 + 1) % ·) (hP.minimalPeriod_eq hx₀).symm, iterate_mod_minimalPeriod_eq])
  rw [hstepP]; change (eEquiv (φP r')).1 = g (eEquiv (φP r)).1
  rw [heEquiv_apply, heEquiv_apply]; dsimp only [φQ, r']
  rw [show (r.1 + 1) % m = (r.1 + 1) % Q.card from congr_arg _ hcard, ← hQ.minimalPeriod_eq hy₀,
    iterate_mod_minimalPeriod_eq, ← Function.iterate_succ_apply' g r.1 y₀]
private lemma exists_oriented_pullback_single {h : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hc : ContinuousOn h (Icc a b)) (ha : h a ≤ c) (hb : d ≤ h b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ h a' = c ∧ h b' = d := by
  let B := Icc a b ∩ h ⁻¹' {d}
  have hBne : B.Nonempty :=
    let ⟨w, hw, hd⟩ := intermediate_value_Icc hab.le hc ⟨ha.trans hcd.le, hb⟩; ⟨w, hw, hd⟩
  have hb'mem := (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
    hBne (bddBelow_Icc.mono inter_subset_left)
  have hhb' : h (sInf B) = d := hb'mem.2
  let A := Icc a (sInf B) ∩ h ⁻¹' {c}; have hc_sub := hc.mono (Icc_subset_Icc_right hb'mem.1.2)
  have hAne : A.Nonempty :=
    let ⟨w, hw, hcw⟩ := intermediate_value_Icc hb'mem.1.1 hc_sub ⟨ha, hcd.le.trans hhb'.ge⟩
    ⟨w, hw, hcw⟩
  have ha'mem := (hc_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
    hAne (bddAbove_Icc.mono inter_subset_left)
  have hha' : h (sSup A) = c := ha'mem.2
  exact ⟨sSup A, sInf B, ha'mem.1.1,
    ha'mem.1.2.lt_of_ne fun heq ↦ by rw [heq] at hha'; linarith, hb'mem.1.2, hha', hhb'⟩
private lemma exists_oriented_pullback_multi_inc :
    ∀ (M : ℕ) {h : ℝ → ℝ} {a b : ℝ} (c d : Fin (M + 1) → ℝ),
      a < b → ContinuousOn h (Icc a b) → (∀ r : Fin (M + 1), c r < d r) →
      h a ≤ c 0 → d (Fin.last M) ≤ h b → (∀ r : Fin M, d r.castSucc ≤ c r.succ) →
      ∃ a' b' : Fin (M + 1) → ℝ, a ≤ a' 0 ∧ b' (Fin.last M) ≤ b ∧ (∀ r, a' r < b' r) ∧
        (∀ r₁ r₂, r₁ < r₂ → b' r₁ ≤ a' r₂) ∧ (∀ r, h (a' r) = c r ∧ h (b' r) = d r)
  | 0, _, a, b, c, d, hab, hc, hcd, ha, hb, _ => by
    obtain ⟨a₀, b₀, ha₀, hab₀, hb₀, hha, hhb⟩ :=
      exists_oriented_pullback_single hab (hcd 0) hc ha hb
    exact ⟨fun _ ↦ a₀, fun _ ↦ b₀, ha₀, hb₀, fun _ ↦ hab₀, fun r₁ r₂ h12 ↦
      (h12.ne ((Fin.eq_zero r₁).trans (Fin.eq_zero r₂).symm)).elim,
      fun r ↦ by rw [Fin.eq_zero r]; exact ⟨hha, hhb⟩⟩
  | M + 1, h, a, b, c, d, hab, hc, hcd, ha, hb, hord => by
    have hd_mono : ∀ k : ℕ, (hk : k ≤ M + 1) → d 0 ≤ d ⟨k, by omega⟩ := fun k hk ↦ by
      induction k with | zero => exact le_rfl | succ k ih =>
        have hk' : k < M + 1 := by omega
        exact (ih hk'.le).trans ((hord ⟨k, hk'⟩).trans (hcd ⟨k + 1, by omega⟩).le)
    have hd0_lt := (hd_mono M (by omega)).trans_lt
      ((hord (Fin.last M)).trans_lt (hcd (Fin.last (M + 1))))
    obtain ⟨a₀, b₀, ha₀, hab₀, hb₀, hha₀, hhb₀⟩ :=
      exists_oriented_pullback_single hab (hcd 0) hc ha (hd0_lt.le.trans hb)
    have hb₀_lt : b₀ < b := hb₀.lt_of_ne fun heq ↦ by rw [heq] at hhb₀; linarith
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hord₁, hval₁⟩ := exists_oriented_pullback_multi_inc M
      (fun r ↦ c r.succ) (fun r ↦ d r.succ) hb₀_lt
      (hc.mono (Icc_subset_Icc_left (ha₀.trans hab₀.le)))
      (fun r ↦ hcd r.succ) (hhb₀.symm ▸ hord 0) hb (fun r ↦ hord r.succ)
    refine ⟨Fin.cases a₀ a₁, Fin.cases b₀ b₁, by simpa using ha₀, ?_, Fin.cases hab₀ hab₁,
      fun r₁ r₂ h12 ↦ ?_, Fin.cases ⟨hha₀, hhb₀⟩ hval₁⟩
    · change Fin.cases b₀ b₁ (Fin.last M).succ ≤ b; rw [Fin.cases_succ]; exact hb₁
    · cases r₁ using Fin.cases with
      | zero => cases r₂ using Fin.cases with
        | zero => exact (lt_irrefl _ h12).elim
        | succ j₂ =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          rcases eq_or_lt_of_le (Fin.zero_le j₂) with h0 | hp
          · rw [← h0]; exact ha₁
          · exact ha₁.trans ((hab₁ 0).le.trans (hord₁ 0 j₂ hp))
      | succ j₁ => cases r₂ using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ h12).elim
        | succ j₂ => simp only [Fin.cases_succ]; exact hord₁ j₁ j₂ (Fin.succ_lt_succ_iff.mp h12)
private lemma exists_oriented_pullback_multi_dec {h : ℝ → ℝ} {a b : ℝ} (M : ℕ)
    (c d : Fin (M + 1) → ℝ) (hab : a < b) (hc : ContinuousOn h (Icc a b))
    (hcd : ∀ r : Fin (M + 1), c r < d r) (ha : d (Fin.last M) ≤ h a)
    (hb : h b ≤ c 0) (hord : ∀ r : Fin M, d r.castSucc ≤ c r.succ) :
    ∃ a' b' : Fin (M + 1) → ℝ, a ≤ a' (Fin.last M) ∧ b' 0 ≤ b ∧ (∀ r, a' r < b' r) ∧
      (∀ r₁ r₂, r₁ < r₂ → b' r₂ ≤ a' r₁) ∧ (∀ r, h (a' r) = d r ∧ h (b' r) = c r) := by
  obtain ⟨u, v, hu0, hvM, huv, hord_uv, hval⟩ :=
    exists_oriented_pullback_multi_inc M (fun r ↦ -d r.rev) (fun r ↦ -c r.rev) hab hc.neg
      (fun r ↦ neg_lt_neg (hcd r.rev)) (by simpa using ha) (by simpa using hb)
      (fun r ↦ by simpa [Fin.rev_castSucc, Fin.rev_succ] using hord r.rev)
  refine ⟨fun r ↦ u r.rev, fun r ↦ v r.rev, by simpa using hu0, by simpa using hvM,
    fun r ↦ huv r.rev, fun r₁ r₂ h12 ↦ hord_uv r₂.rev r₁.rev (Fin.rev_lt_rev.mpr h12), fun r ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hval r.rev; simp only [Fin.rev_rev, Pi.neg_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩
private lemma endpoints_of_uIcc_eq_Icc {x y c d : ℝ} (hcd : c < d) (heq : uIcc x y = Icc c d) :
    (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
  have hx : x ∈ Icc c d := heq ▸ left_mem_uIcc; have hy : y ∈ Icc c d := heq ▸ right_mem_uIcc
  have hc : c ∈ uIcc x y := heq.symm ▸ left_mem_Icc.mpr hcd.le
  have hd : d ∈ uIcc x y := heq.symm ▸ right_mem_Icc.mpr hcd.le
  rcases le_total x y with hle | hle
  · rw [uIcc_of_le hle] at hc hd; exact Or.inl ⟨le_antisymm hc.1 hx.1, le_antisymm hy.2 hd.2⟩
  · rw [uIcc_of_ge hle] at hc hd; exact Or.inr ⟨le_antisymm hx.2 hd.2, le_antisymm hc.1 hy.1⟩
private lemma prod_range_div_eq {g : ℕ → ℝ} (hg : ∀ r, g r ≠ 0) (m : ℕ) :
    ∏ r ∈ Finset.range m, (g (r + 1) / g r) = g m / g 0 := by induction m with
  | zero => simp [hg 0]
  | succ m ih => rw [Finset.prod_range_succ, ih, mul_comm, div_mul_div_cancel₀ (hg m)]
private lemma iterate_mod_eq_of_eq {α : Type*} {f : α → α} {x : α} {m : ℕ}
    (hper : (f^[m]) x = x) (t : ℕ) : (f^[t]) x = (f^[t % m]) x := by
  have hloop : ∀ q a, (f^[a + q * m]) x = (f^[a]) x := fun q a ↦ by induction q with
    | zero => simp | succ q ih => rw [Nat.succ_mul, ← add_assoc, iterate_add_apply, hper, ih]
  have := hloop (t / m) (t % m)
  rwa [Nat.add_comm, Nat.mul_comm (t / m) m, Nat.div_add_mod t m] at this
private lemma mem_pair_ne_other {a b x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hx : x ∈ ({a, b} : Set ℝ)) (hy : y ∈ ({a, b} : Set ℝ))
    (hz : z ∈ ({a, b} : Set ℝ)) : y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact (hxy rfl).elim | exact (hxz rfl).elim
private lemma pLinearMap_same_itinerary_orbit {f : ℝ → ℝ} {P : Finset ℝ}
    (hP : IsIntervalCycle f P) {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hne_uv : u ≠ v)
    (hFu : ((pLinearMap f P)^[m]) u = u) (hFv : ((pLinearMap f P)^[m]) v = v)
    (hmp_u : minimalPeriod (pLinearMap f P) u = m) (idx : ℕ → Fin (P.card - 1))
    (hper_idx : ∀ r, idx (r + m) = idx r)
    (hu_it : ∀ r, ((pLinearMap f P)^[r]) u ∈ Ioo (pBasicLeft P (idx r)) (pBasicRight P (idx r)))
    (hv_it : ∀ r, ((pLinearMap f P)^[r]) v ∈ pBasicInterval P (idx r)) :
    m = P.card ∧ (∀ r₁ r₂, idx r₁ = idx r₂ → idx (r₁ + 1) = idx (r₂ + 1)) ∧
      (∀ r, (f^[r]) (pBasicLeft P (idx 0)) ∈
          ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ) ∧
        (f^[r]) (pBasicRight P (idx 0)) ∈
          ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ) ∧
        (f^[r]) (pBasicRight P (idx 0)) - (f^[r]) (pBasicLeft P (idx 0)) =
          (∏ k ∈ Finset.range r, (f (pBasicRight P (idx k)) - f (pBasicLeft P (idx k))) /
            (pBasicRight P (idx k) - pBasicLeft P (idx k))) *
            (pBasicRight P (idx 0) - pBasicLeft P (idx 0))) ∧
      (∀ r, ((pLinearMap f P)^[r]) v - ((pLinearMap f P)^[r]) u =
        (∏ k ∈ Finset.range r, (f (pBasicRight P (idx k)) - f (pBasicLeft P (idx k))) /
          (pBasicRight P (idx k) - pBasicLeft P (idx k))) * (v - u)) := by
  let F := pLinearMap f P; let L : Fin (P.card - 1) → ℝ := fun k ↦ pBasicRight P k - pBasicLeft P k
  let s : Fin (P.card - 1) → ℝ := fun k ↦ (f (pBasicRight P k) - f (pBasicLeft P k)) / L k
  have hL_pos : ∀ k, 0 < L k := fun k ↦ sub_pos.mpr (pBasicLeft_lt_pBasicRight P k)
  have hdiff_uv : ∀ r, (F^[r]) v - (F^[r]) u = (∏ k ∈ Finset.range r, s (idx k)) * (v - u) :=
    fun r ↦ by induction r with | zero => simp | succ r ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ← ih, iterate_succ_apply', iterate_succ_apply']
      exact (pLinearMap_sub_eq_slope_mul f (idx r) (hv_it r) ⟨(hu_it r).1.le, (hu_it r).2.le⟩).trans
        (mul_comm _ _)
  have hprod_m : ∏ k ∈ Finset.range m, s (idx k) = 1 := mul_right_cancel₀
    (sub_ne_zero.mpr hne_uv.symm) (by have := hdiff_uv m; rw [hFu, hFv] at this; linarith)
  have hsub_uIcc : ∀ r, pBasicInterval P (idx (r + 1)) ⊆
      uIcc (f (pBasicLeft P (idx r))) (f (pBasicRight P (idx r))) := fun r ↦
    pBasicInterval_subset_uIcc_of_step (idx r) (idx (r + 1)) ⟨(hu_it r).1.le, (hu_it r).2.le⟩
      (by simpa [iterate_succ_apply'] using hu_it (r + 1))
      (hP.mapsTo (sortedPoint_mem P _)) (hP.mapsTo (sortedPoint_mem P _))
  have hlen_le : ∀ r, L (idx (r + 1)) / L (idx r) ≤ |s (idx r)| := fun r ↦ by
    rw [div_le_iff₀ (hL_pos _), abs_div, abs_of_pos (hL_pos _), div_mul_cancel₀ _ (hL_pos _).ne']
    have h1 := hsub_uIcc r (Set.left_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P (idx (r + 1))).le)
    have h2' := hsub_uIcc r (Set.right_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P (idx (r + 1))).le)
    rw [Set.mem_uIcc] at h1 h2'; have hLp := hL_pos (idx (r + 1))
    rcases h1 with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> rcases h2' with ⟨_, hb2⟩ | ⟨_, hb2⟩ <;>
      first | linarith | exact (sub_le_sub hb2 ha1).trans (le_abs_self _) |
        exact (sub_le_sub hb2 ha1).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hlen_eq_m : ∀ r < m, L (idx (r + 1)) / L (idx r) = |s (idx r)| := fun r hr ↦ by
    by_contra hne
    have hlt := Finset.prod_lt_prod₀ (fun k _ ↦ div_pos (hL_pos _) (hL_pos _)) (fun k _ ↦ hlen_le k)
      ⟨r, Finset.mem_range.mpr hr, lt_of_le_of_ne (hlen_le r) hne⟩
    rw [prod_range_div_eq (fun r ↦ (hL_pos (idx r)).ne') m,
      show idx m = idx 0 from by simpa using hper_idx 0, div_self (hL_pos _).ne',
      ← Finset.abs_prod, hprod_m, abs_one] at hlt; exact hlt.false
  have hper_f : ∀ a, idx (a % m) = idx a := fun a ↦ by
    have hloop : ∀ q b, idx (b + q * m) = idx b := fun q b ↦ by
      induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← add_assoc, hper_idx, ih]
    have := (hloop (a / m) (a % m)).symm
    rwa [Nat.add_comm (a % m), Nat.mul_comm (a / m) m, Nat.div_add_mod a m] at this
  have himg_eq : ∀ r, uIcc (f (pBasicLeft P (idx r))) (f (pBasicRight P (idx r))) =
      pBasicInterval P (idx (r + 1)) := fun r ↦ by
    have hrm := hlen_eq_m (r % m) (Nat.mod_lt r hm)
    rw [hper_f r, show idx (r % m + 1) = idx (r + 1) from by
      rw [← hper_f (r % m + 1), show (r % m + 1) % m = (r + 1) % m by simp [Nat.add_mod],
        hper_f]] at hrm
    have hlen : L (idx (r + 1)) = |f (pBasicRight P (idx r)) - f (pBasicLeft P (idx r))| := by
      have h' := congr_arg (· * L (idx r)) hrm
      rwa [div_mul_cancel₀ _ (hL_pos _).ne', abs_div, abs_of_pos (hL_pos _),
        div_mul_cancel₀ _ (hL_pos _).ne'] at h'
    refine Subset.antisymm ?_ (hsub_uIcc r)
    have ha := hsub_uIcc r (Set.left_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P (idx (r + 1))).le)
    have hb := hsub_uIcc r (Set.right_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P (idx (r + 1))).le)
    rw [Set.mem_uIcc] at ha hb; intro z hz; rw [Set.mem_uIcc] at hz
    rcases le_total (f (pBasicLeft P (idx r))) (f (pBasicRight P (idx r))) with hle | hle <;>
      [rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlen;
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlen] <;>
      (rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hz with _ | _ <;> exact ⟨by linarith, by linarith⟩)
  have hnext_inj : ∀ r₁ r₂, idx r₁ = idx r₂ → idx (r₁ + 1) = idx (r₂ + 1) := fun r₁ r₂ h12 ↦ by
    have heq : pBasicInterval P (idx (r₁ + 1)) = pBasicInterval P (idx (r₂ + 1)) := by
      rw [← himg_eq r₁, ← himg_eq r₂, h12]
    have hl1 : pBasicLeft P (idx (r₁ + 1)) ∈ pBasicInterval P (idx (r₂ + 1)) := by
      rw [← heq]; exact Set.left_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P _).le
    have hl2 : pBasicLeft P (idx (r₂ + 1)) ∈ pBasicInterval P (idx (r₁ + 1)) := by
      rw [heq]; exact Set.left_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P _).le
    exact Fin.ext (congr_arg (Fin.val : Fin P.card → ℕ)
      ((sortedPoint_strictMono P).injective (le_antisymm hl2.1 hl1.1)))
  let p₀ := pBasicLeft P (idx 0); let p₁ := pBasicRight P (idx 0)
  have hp_orb : ∀ r, (f^[r]) p₀ ∈ ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ) ∧
      (f^[r]) p₁ ∈ ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ) ∧
      (f^[r]) p₁ - (f^[r]) p₀ = (∏ k ∈ Finset.range r, s (idx k)) * (p₁ - p₀) := fun r ↦ by
    induction r with | zero => exact ⟨Or.inl rfl, Or.inr rfl, by simp⟩ | succ r ih =>
      have hpair := endpoints_of_uIcc_eq_Icc (pBasicLeft_lt_pBasicRight P (idx (r + 1))) (himg_eq r)
      have hmem : ∀ a ∈ ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ),
          a ∈ pBasicInterval P (idx r) := by rintro a (rfl | rfl) <;>
            simp [(pBasicLeft_lt_pBasicRight P _).le]
      have hmap : ∀ a ∈ ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ),
          f a ∈ ({pBasicLeft P (idx (r + 1)), pBasicRight P (idx (r + 1))} : Set ℝ) := by
        rintro a (rfl | rfl) <;> rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      refine ⟨iterate_succ_apply' f r p₀ ▸ hmap _ ih.1, iterate_succ_apply' f r p₁ ▸ hmap _ ih.2.1,
        ?_⟩
      rw [Finset.prod_range_succ, mul_right_comm, ← ih.2.2, iterate_succ_apply',
        iterate_succ_apply', ← pLinearMap_apply_mem f (hP.iterate_mem (sortedPoint_mem P _) r),
        ← pLinearMap_apply_mem f (hP.iterate_mem (sortedPoint_mem P _) r)]
      exact (pLinearMap_sub_eq_slope_mul f (idx r) (hmem _ ih.2.1) (hmem _ ih.1)).trans
        (mul_comm _ _)
  have hp0P : p₀ ∈ P := sortedPoint_mem P _
  have hfm_p0 : (f^[m]) p₀ = p₀ := by
    have hdiff := (hp_orb m).2.2; rw [hprod_m, one_mul] at hdiff
    have hm0 : idx m = idx 0 := by simpa using hper_idx 0
    have hmp0 : (f^[m]) p₀ = p₀ ∨ (f^[m]) p₀ = p₁ := by simpa [p₀, p₁, hm0] using (hp_orb m).1
    have hmp1 : (f^[m]) p₁ = p₀ ∨ (f^[m]) p₁ = p₁ := by simpa [p₀, p₁, hm0] using (hp_orb m).2.1
    rcases hmp0 with h | h; · exact h
    · have hlt := pBasicLeft_lt_pBasicRight P (idx 0)
      rcases hmp1 with h1 | h1 <;> [rw [h, h1] at hdiff; rw [h, h1] at hdiff] <;> linarith
  have hdiff_up : ∀ r, (F^[r]) u - (f^[r]) p₀ = (∏ k ∈ Finset.range r, s (idx k)) * (u - p₀) :=
    fun r ↦ by induction r with | zero => simp | succ r ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ← ih, iterate_succ_apply', iterate_succ_apply',
        ← pLinearMap_apply_mem f (hP.iterate_mem hp0P r)]
      have hmem_p : (f^[r]) p₀ ∈ pBasicInterval P (idx r) := by
        rcases (hp_orb r).1 with h | h <;> rw [h] <;> simp [(pBasicLeft_lt_pBasicRight P _).le]
      exact (pLinearMap_sub_eq_slope_mul f (idx r) ⟨(hu_it r).1.le, (hu_it r).2.le⟩ hmem_p).trans
        (mul_comm _ _)
  have hprod_card : ∏ k ∈ Finset.range P.card, s (idx k) = 1 := mul_right_cancel₀
    (sub_ne_zero.mpr (pBasicLeft_lt_pBasicRight P (idx 0)).ne') (by
      have := (hp_orb P.card).2.2
      rw [hP.iterate_card hp0P, hP.iterate_card (sortedPoint_mem P _)] at this; linarith)
  have hFu_card : (F^[P.card]) u = u := by
    have := hdiff_up P.card; rw [hprod_card, one_mul, hP.iterate_card hp0P] at this; linarith
  exact ⟨Nat.dvd_antisymm (hmp_u ▸ IsPeriodicPt.minimalPeriod_dvd hFu_card)
    (hP.minimalPeriod_eq hp0P ▸ IsPeriodicPt.minimalPeriod_dvd hfm_p0), hnext_inj, hp_orb, hdiff_uv⟩
private lemma pLinearMap_same_itinerary_rigidity {f : ℝ → ℝ} {P : Finset ℝ}
    (hP : IsIntervalCycle f P) {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hne_uv : u ≠ v)
    (hFu : ((pLinearMap f P)^[m]) u = u) (hFv : ((pLinearMap f P)^[m]) v = v)
    (hmp_u : minimalPeriod (pLinearMap f P) u = m) (idx : ℕ → Fin (P.card - 1))
    (hper_idx : ∀ r, idx (r + m) = idx r)
    (hu_it : ∀ r, ((pLinearMap f P)^[r]) u ∈ Ioo (pBasicLeft P (idx r)) (pBasicRight P (idx r)))
    (hv_it : ∀ r, ((pLinearMap f P)^[r]) v ∈ pBasicInterval P (idx r)) :
    m = P.card ∧ ∃ t : ℕ, 2 * t = P.card ∧ 0 < t ∧ (∀ r, idx (r + t) = idx r) ∧
      (f^[t]) (pBasicLeft P (idx 0)) = pBasicRight P (idx 0) ∧
      (∀ r, (f^[r]) (pBasicLeft P (idx 0)) ∈
        ({pBasicLeft P (idx r), pBasicRight P (idx r)} : Set ℝ)) ∧
      ∀ r, ∃ c : ℝ, c ≠ 0 ∧
        (f^[r + t]) (pBasicLeft P (idx 0)) - (f^[r]) (pBasicLeft P (idx 0)) =
          c * (pBasicRight P (idx 0) - pBasicLeft P (idx 0)) ∧
        ((pLinearMap f P)^[r]) v - ((pLinearMap f P)^[r]) u = c * (v - u) := by
  obtain ⟨hm_eq, hnext_inj, hp_orb, hdiff_uv⟩ := pLinearMap_same_itinerary_orbit hP hm hne_uv
    hFu hFv hmp_u idx hper_idx hu_it hv_it
  let p₀ := pBasicLeft P (idx 0); let p₁ := pBasicRight P (idx 0)
  have hp0P : p₀ ∈ P := sortedPoint_mem P _
  obtain ⟨r₀, s₀, hrs_ne, hrs_eq⟩ : ∃ r s : Fin P.card, r ≠ s ∧ idx r.1 = idx s.1 :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin P.card ↦ idx r.1)
      (by simpa using Nat.sub_lt hP.card_pos Nat.zero_lt_one)
  wlog hrs_lt : r₀.1 < s₀.1 generalizing r₀ s₀
  · exact this s₀ r₀ hrs_ne.symm hrs_eq.symm
      (lt_of_le_of_ne (not_lt.mp hrs_lt) (Fin.val_ne_of_ne hrs_ne).symm)
  let t := s₀.1 - r₀.1; have ht_pos : 0 < t := Nat.sub_pos_of_lt hrs_lt
  have ht_lt : t < P.card := by have := s₀.2; omega
  have hfs_p0 : (f^[s₀.1]) p₀ ≠ (f^[r₀.1]) p₀ := fun heq ↦ hrs_lt.ne'
    ((iterate_eq_iterate_iff_of_lt_minimalPeriod ((hP.minimalPeriod_eq hp0P).symm ▸ s₀.2)
      ((hP.minimalPeriod_eq hp0P).symm ▸ r₀.2)).mp heq)
  have hfs_p1_ne : (f^[r₀.1]) p₀ ≠ (f^[r₀.1]) p₁ := fun h ↦ (pBasicLeft_lt_pBasicRight P (idx 0)).ne
    (hP.injOn.iterate hP.mapsTo r₀.1 hp0P (sortedPoint_mem P _) h)
  have hfs_eq : (f^[s₀.1]) p₀ = (f^[r₀.1]) p₁ :=
    (mem_pair_ne_other hfs_p1_ne hfs_p0.symm (hp_orb r₀.1).1 (hp_orb r₀.1).2.1
      (hrs_eq ▸ (hp_orb s₀.1).1)).symm
  have hft_p0 : (f^[t]) p₀ = p₁ := hP.injOn.iterate hP.mapsTo r₀.1 (hP.iterate_mem hp0P t)
    (sortedPoint_mem P _) (by rw [← iterate_add_apply, show r₀.1 + t = s₀.1 by omega, hfs_eq])
  have hne_s : (f^[s₀.1]) p₀ ≠ (f^[s₀.1]) p₁ := fun heq ↦ (pBasicLeft_lt_pBasicRight P (idx 0)).ne
    (hP.injOn.iterate hP.mapsTo s₀.1 hp0P (sortedPoint_mem P _) heq)
  have hfs_p1 : (f^[s₀.1]) p₁ = (f^[r₀.1]) p₀ := mem_pair_ne_other hne_s hfs_p0
    (hrs_eq ▸ (hp_orb s₀.1).1) (hrs_eq ▸ (hp_orb s₀.1).2.1) (hp_orb r₀.1).1
  have hft_p1 : (f^[t]) p₁ = p₀ := hP.injOn.iterate hP.mapsTo r₀.1
    (hP.iterate_mem (sortedPoint_mem P _) t) hp0P
    (by rw [← iterate_add_apply, show r₀.1 + t = s₀.1 by omega, hfs_p1])
  have h2t_eq : 2 * t = P.card := by
    obtain ⟨q, hq⟩ := (hP.minimalPeriod_eq hp0P) ▸ IsPeriodicPt.minimalPeriod_dvd
      (show (f^[2 * t]) p₀ = p₀ by rw [two_mul, iterate_add_apply, hft_p0, hft_p1])
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
      rw [hq0, mul_zero] at hq; exact (Nat.mul_pos (by omega) ht_pos).ne' hq
    have hq_lt : q < 2 := by nlinarith [ht_lt]
    rw [show q = 1 by omega, mul_one] at hq; exact hq
  have hidx_P : ∀ n, idx (n + P.card) = idx n := fun n ↦ by
    have heq : n + P.card = n + m := by rw [hm_eq]
    rw [heq, hper_idx]
  have hidx_t : ∀ r, idx (r + t) = idx r := fun r ↦ by
    have hr_prop : ∀ k, idx (r₀.1 + k) = idx (r₀.1 + k + t) := fun k ↦ by
      induction k with | zero => simpa [show r₀.1 + t = s₀.1 by omega] using hrs_eq | succ k ih =>
        rw [show r₀.1 + (k + 1) = (r₀.1 + k) + 1 by omega,
          show (r₀.1 + k) + 1 + t = (r₀.1 + k + t) + 1 by omega]; exact hnext_inj _ _ ih
    have hmod_r : ∀ q k, idx (q + k * P.card) = idx q := fun q k ↦ by
      induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, ← add_assoc, hidx_P, ih]
    have hdiv := Nat.div_add_mod r₀.1 P.card; have hmod_lt := Nat.mod_lt r₀.1 hP.card_pos
    have hr₀_eq : r₀.1 + (P.card - r₀.1 % P.card) = (r₀.1 / P.card + 1) * P.card := by
      rw [Nat.add_mul, one_mul, mul_comm (r₀.1 / P.card) P.card]; omega
    have h1 := hr_prop (r + (P.card - r₀.1 % P.card))
    rw [show r₀.1 + (r + (P.card - r₀.1 % P.card)) = r + (r₀.1 + (P.card - r₀.1 % P.card)) by
        omega, show r + (r₀.1 + (P.card - r₀.1 % P.card)) + t =
        (r + t) + (r₀.1 + (P.card - r₀.1 % P.card)) by omega, hr₀_eq, hmod_r, hmod_r] at h1
    exact h1.symm
  refine ⟨hm_eq, t, h2t_eq, ht_pos, hidx_t, hft_p0, fun r ↦ (hp_orb r).1,
    fun r ↦ ⟨∏ k ∈ Finset.range r, (f (pBasicRight P (idx k)) - f (pBasicLeft P (idx k))) /
      (pBasicRight P (idx k) - pBasicLeft P (idx k)),
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (sub_ne_zero.mpr fun heq ↦
        (pBasicLeft_lt_pBasicRight P (idx k)).ne'
          (hP.injOn (sortedPoint_mem P _) (sortedPoint_mem P _) heq))
        (sub_pos.mpr (pBasicLeft_lt_pBasicRight P (idx k))).ne', ?_, hdiff_uv r⟩⟩
  rw [iterate_add_apply, show (f^[t]) p₀ = p₁ from hft_p0]; exact (hp_orb r).2.2
private lemma sameCyclePattern_of_same_itinerary {f : ℝ → ℝ} {P Q' : Finset ℝ}
    (hP : IsIntervalCycle f P) (h2 : 2 ≤ P.card) (hQ : IsIntervalCycle (pLinearMap f P) Q')
    (hQ_sub : (↑Q' : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P))
    (hdisj : Disjoint (Q' : Set ℝ) P) {u v : ℝ} (hu : u ∈ Q') (hv : v ∈ Q') (huv : u < v)
    (hsame : ∀ r : ℕ, basicIdx h2 (((pLinearMap f P)^[r]) u) =
      basicIdx h2 (((pLinearMap f P)^[r]) v)) :
    SameCyclePattern f P (pLinearMap f P) Q' := by
  let F := pLinearMap f P; let idx : ℕ → Fin (P.card - 1) := fun r ↦ basicIdx h2 ((F^[r]) u)
  have hmemQ : ∀ w ∈ Q', ∀ r, (F^[r]) w ∈ Icc (leftEndpoint P) (rightEndpoint P) ∧ (F^[r]) w ∉ P :=
    fun w hw r ↦ ⟨hQ_sub (hQ.iterate_mem hw r), Set.disjoint_left.mp hdisj (hQ.iterate_mem hw r)⟩
  have hper_idx : ∀ r, idx (r + Q'.card) = idx r := fun r ↦ by
    dsimp [idx]; rw [iterate_add_apply, hQ.iterate_card hu]
  have hu_it : ∀ r, (F^[r]) u ∈ Ioo (pBasicLeft P (idx r)) (pBasicRight P (idx r)) :=
    fun r ↦ mem_Ioo_basicIdx h2 (hmemQ u hu r).1 (hmemQ u hu r).2
  have hv_it : ∀ r, (F^[r]) v ∈ pBasicInterval P (idx r) := fun r ↦ by
    dsimp only [idx]; rw [hsame r]; have h := mem_Ioo_basicIdx h2 (hmemQ v hv r).1 (hmemQ v hv r).2
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨hcard_eq, t, _, ht_pos, hidx_t, hft_p0, hforb, hslope⟩ :=
    pLinearMap_same_itinerary_rigidity hP hQ.card_pos huv.ne (hQ.iterate_card hu)
      (hQ.iterate_card hv) (hQ.minimalPeriod_eq hu) idx hper_idx hu_it hv_it
  obtain ⟨s, hs_lt, hs_eq⟩ := hQ.exists_iterate_eq hu hv
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by rw [hs0] at hs_eq; simp at hs_eq; linarith
  let p₀ := pBasicLeft P (idx 0); let p₁ := pBasicRight P (idx 0)
  have hp0P : p₀ ∈ P := sortedPoint_mem P _
  have hidx_s : idx s = idx 0 := by dsimp [idx]; rw [hs_eq]; exact (hsame 0).symm
  have hs_eq_t : s = t := by
    rcases (by simpa [p₀, p₁, hidx_s] using hforb s : (f^[s]) p₀ ∈ ({p₀, p₁} : Set ℝ)) with
      h1 | h1
    · have := Nat.le_of_dvd hs_pos ((hP.minimalPeriod_eq hp0P) ▸ IsPeriodicPt.minimalPeriod_dvd h1)
      omega
    · exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        ((hP.minimalPeriod_eq hp0P).symm ▸ (hcard_eq ▸ hs_lt))
        ((hP.minimalPeriod_eq hp0P).symm ▸ (by omega : t < P.card))).mp (h1.trans hft_p0.symm)
  have hFtu : (F^[t]) u = v := hs_eq_t ▸ hs_eq
  refine sameCyclePattern_of_iterate_order hP hQ hcard_eq.symm hp0P hu fun j k hj hk ↦ ?_
  by_cases hidx_eq : idx j = idx k
  · by_cases hjk : j = k; · subst hjk; simp
    have hneP : (f^[j]) p₀ ≠ (f^[k]) p₀ := fun h ↦ hjk
      ((iterate_eq_iterate_iff_of_lt_minimalPeriod ((hP.minimalPeriod_eq hp0P).symm ▸ hj)
        ((hP.minimalPeriod_eq hp0P).symm ▸ hk)).mp h)
    have hnet : (f^[j]) p₀ ≠ (f^[j + t]) p₀ := fun h ↦
      (pBasicLeft_lt_pBasicRight P (idx 0)).ne (hP.injOn.iterate hP.mapsTo j hp0P
        (sortedPoint_mem P _) (by rw [← hft_p0, ← iterate_add_apply]; exact h))
    have hotherP : (f^[k]) p₀ = (f^[j + t]) p₀ := mem_pair_ne_other hneP hnet
      (hforb j) (hidx_eq ▸ hforb k) (by simpa [hidx_t j] using hforb (j + t))
    have hk_mod : k = (j + t) % P.card := (iterate_eq_iterate_iff_of_lt_minimalPeriod
      ((hP.minimalPeriod_eq hp0P).symm ▸ hk)
      ((hP.minimalPeriod_eq hp0P).symm ▸ Nat.mod_lt _ hP.card_pos)).mp
      (by have hmod : (f^[(j + t) % P.card]) p₀ = (f^[j + t]) p₀ := by
            rw [← hP.minimalPeriod_eq hp0P, iterate_mod_minimalPeriod_eq]
          rw [hmod, hotherP])
    have hotherQ : (F^[k]) u = (F^[j + t]) u := by
      rw [hk_mod, show (j + t) % P.card = (j + t) % Q'.card from congr_arg _ hcard_eq.symm,
        ← hQ.minimalPeriod_eq hu, iterate_mod_minimalPeriod_eq]
    obtain ⟨c, hc0, hcP, hcQ⟩ := hslope j; dsimp only [F] at hFtu
    have hv_pos : 0 < v - u := sub_pos.mpr huv; rw [← hFtu] at hv_pos
    rw [← hFtu, ← iterate_add_apply] at hcQ; rw [hotherP, hotherQ]
    have hp_pos := sub_pos.mpr (pBasicLeft_lt_pBasicRight P (idx 0))
    rcases lt_or_gt_of_ne hc0 with hcn | hcp
    · have h1 : (f^[j + t]) p₀ < (f^[j]) p₀ := sub_neg.mp (hcP ▸ mul_neg_of_neg_of_pos hcn hp_pos)
      have h2' : (F^[j + t]) u < (F^[j]) u := sub_neg.mp (hcQ ▸ mul_neg_of_neg_of_pos hcn hv_pos)
      exact ⟨fun h ↦ (h1.asymm h).elim, fun h ↦ (h2'.asymm h).elim⟩
    · exact ⟨fun _ ↦ sub_pos.mp (hcQ ▸ mul_pos hcp hv_pos),
        fun _ ↦ sub_pos.mp (hcP ▸ mul_pos hcp hp_pos)⟩
  · have hcross : ∀ a b : ℕ, a < P.card → b < P.card → idx a < idx b →
        (f^[a]) p₀ < (f^[b]) p₀ ∧ (F^[a]) u < (F^[b]) u := fun a b ha hb hab ↦ by
      have hp_le : pBasicRight P (idx a) ≤ pBasicLeft P (idx b) :=
        (sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr hab)
      have h1 : (f^[a]) p₀ ≤ pBasicRight P (idx a) := by
        rcases hforb a with h | h; · rw [h]; exact (pBasicLeft_lt_pBasicRight P _).le
        · rw [h]
      have h2' : pBasicLeft P (idx b) ≤ (f^[b]) p₀ := by
        rcases hforb b with h | h; · rw [h]
        · rw [h]; exact (pBasicLeft_lt_pBasicRight P _).le
      exact ⟨(h1.trans (hp_le.trans h2')).lt_of_ne fun h ↦ hab.ne (by
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod ((hP.minimalPeriod_eq hp0P).symm ▸ ha)
          ((hP.minimalPeriod_eq hp0P).symm ▸ hb)).mp h; rw [this]),
        (hu_it a).2.trans_le (hp_le.trans (hu_it b).1.le)⟩
    rcases lt_or_gt_of_ne hidx_eq with hlt | hgt
    · exact ⟨fun _ ↦ (hcross j k hj hk hlt).2, fun _ ↦ (hcross j k hj hk hlt).1⟩
    · exact ⟨fun h ↦ ((hcross k j hk hj hgt).1.asymm h).elim,
        fun h ↦ ((hcross k j hk hj hgt).2.asymm h).elim⟩
private lemma eval_class_pullback {h : ℝ → ℝ} {A₀ : Finset ℝ} {M : ℕ} (hM : A₀.card = M + 1)
    {cSeq : Fin (M + 1) → ℝ} (hc_eq : ∀ r : Fin (M + 1), cSeq r = sortedPoint A₀ ⟨r.1, by omega⟩)
    (idxOf : ∀ {c : ℝ}, c ∈ A₀ → Fin (M + 1)) (hidxOf : ∀ {c} (hc : c ∈ A₀), cSeq (idxOf hc) = c)
    {a₀ b₀ : ℝ} {a' b' : Fin (M + 1) → ℝ} {p q : ℝ → ℝ}
    (ha_bnd : ∀ r, a₀ ≤ a' r) (hb_bnd : ∀ r, b' r ≤ b₀) (hab' : ∀ r, a' r < b' r)
    (hval : ∀ r, h (a' r) = p (cSeq r) ∧ h (b' r) = q (cSeq r)) :
    let aOut := fun c ↦ if hcA : c ∈ A₀ then a' (idxOf hcA) else 0
    let bOut := fun c ↦ if hcA : c ∈ A₀ then b' (idxOf hcA) else 1
    (∀ c ∈ A₀, a₀ ≤ aOut c ∧ aOut c < bOut c ∧ bOut c ≤ b₀) ∧
    (∀ c ∈ A₀, h (aOut c) = p c ∧ h (bOut c) = q c) ∧
    (∀ {c₁ c₂} (hc₁ : c₁ ∈ A₀) (hc₂ : c₂ ∈ A₀), c₁ < c₂ → idxOf hc₁ < idxOf hc₂) := by
  refine ⟨fun c hcA ↦ by simp only [hcA, ↓reduceDIte]; exact ⟨ha_bnd _, hab' _, hb_bnd _⟩,
    fun c hcA ↦ by simpa only [hcA, ↓reduceDIte, hidxOf hcA] using hval (idxOf hcA),
    fun hc₁ hc₂ h12 ↦ (sortedPoint_strictMono A₀).lt_iff_lt.mp (by
      change sortedPoint A₀ ⟨(idxOf hc₁).1, by omega⟩ < sortedPoint A₀ ⟨(idxOf hc₂).1, by omega⟩
      rw [← hc_eq, ← hc_eq, hidxOf hc₁, hidxOf hc₂]; exact h12)⟩
private lemma exists_class_pullback {h : ℝ → ℝ} {a b a₀ b₀ : ℝ}
    (dOfA : ℝ → ℝ) (A₀ : Finset ℝ) (hab : a₀ < b₀) (hsub : Icc a₀ b₀ ⊆ Icc a b)
    (hc : ContinuousOn h (Icc a b)) (hAne : A₀.Nonempty) (hcd : ∀ c ∈ A₀, c < dOfA c)
    (hord : ∀ c₁ ∈ A₀, ∀ c₂ ∈ A₀, c₁ < c₂ → dOfA c₁ ≤ c₂)
    (hdir : let y₀ := sortedPoint A₀ ⟨0, hAne.card_pos⟩
      let y₁ := dOfA (sortedPoint A₀ ⟨A₀.card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
      (h a₀ ≤ y₀ ∧ y₁ ≤ h b₀) ∨ (h b₀ ≤ y₀ ∧ y₁ ≤ h a₀)) :
    ∃ aOut bOut : ℝ → ℝ, (∀ c ∈ A₀, a₀ ≤ aOut c ∧ aOut c < bOut c ∧ bOut c ≤ b₀) ∧
      let y₀ := sortedPoint A₀ ⟨0, hAne.card_pos⟩
      let y₁ := dOfA (sortedPoint A₀ ⟨A₀.card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
      (h a₀ ≤ y₀ ∧ y₁ ≤ h b₀ → (∀ c ∈ A₀, h (aOut c) = c ∧ h (bOut c) = dOfA c) ∧
        ∀ c₁ ∈ A₀, ∀ c₂ ∈ A₀, c₁ < c₂ → bOut c₁ ≤ aOut c₂) ∧
      (h b₀ ≤ y₀ ∧ y₁ ≤ h a₀ → (∀ c ∈ A₀, h (aOut c) = dOfA c ∧ h (bOut c) = c) ∧
        ∀ c₁ ∈ A₀, ∀ c₂ ∈ A₀, c₁ < c₂ → bOut c₂ ≤ aOut c₁) := by
  classical
  let M := A₀.card - 1; have hM : A₀.card = M + 1 := (Nat.sub_add_cancel hAne.card_pos).symm
  let cSeq : Fin (M + 1) → ℝ := fun r ↦ sortedPoint A₀ ⟨r.1, by omega⟩
  have hord' : ∀ r : Fin M, dOfA (cSeq r.castSucc) ≤ cSeq r.succ := fun r ↦ hord _
    (sortedPoint_mem A₀ _) _ (sortedPoint_mem A₀ _)
    (sortedPoint_strictMono A₀ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1)))
  let idxOf : ∀ {c : ℝ}, c ∈ A₀ → Fin (M + 1) := fun {c} hcA ↦
    ⟨(exists_sortedPoint_eq hcA).choose.1, by omega⟩
  have hidxOf_eq : ∀ {c : ℝ} (hcA : c ∈ A₀), cSeq (idxOf hcA) = c := fun hcA ↦
    (exists_sortedPoint_eq hcA).choose_spec
  let y₀ := sortedPoint A₀ ⟨0, hAne.card_pos⟩
  let y₁ := dOfA (sortedPoint A₀ ⟨A₀.card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
  by_cases hinc : h a₀ ≤ y₀ ∧ y₁ ≤ h b₀
  · obtain ⟨a', b', ha'0, hb'M, hab', hchain, hval'⟩ := exists_oriented_pullback_multi_inc M cSeq
      (fun r ↦ dOfA (cSeq r)) hab (hc.mono hsub) (fun r ↦ hcd _ (sortedPoint_mem A₀ _))
      hinc.1 hinc.2 hord'
    obtain ⟨hbnd, hv, hmono⟩ := eval_class_pullback (p := id) (q := dOfA) hM (fun _ ↦ rfl) idxOf
      hidxOf_eq (fun r ↦ ha'0.trans ((eq_or_lt_of_le (Fin.zero_le r)).elim (· ▸ le_rfl)
        fun lt ↦ (hab' 0).le.trans (hchain 0 r lt)))
      (fun r ↦ ((eq_or_lt_of_le (Fin.le_last r)).elim (· ▸ le_rfl)
        fun lt ↦ (hchain r _ lt).trans (hab' _).le).trans hb'M) hab' hval'
    refine ⟨_, _, hbnd, fun _ ↦ ⟨hv, fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_⟩, fun hdec ↦ ?_⟩
    · simp only [hc₁, hc₂, ↓reduceDIte]; exact hchain _ _ (hmono hc₁ hc₂ h12)
    · have h0le := (sortedPoint_strictMono A₀).monotone (Fin.mk_le_mk.mpr (by omega) :
        (⟨0, hAne.card_pos⟩ : Fin A₀.card) ≤
          ⟨A₀.card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
      have := hcd _ (sortedPoint_mem A₀ ⟨A₀.card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
      linarith [hinc.1, hinc.2, hdec.1, hdec.2, h0le]
  · have hdec : h b₀ ≤ y₀ ∧ y₁ ≤ h a₀ := hdir.resolve_left hinc
    obtain ⟨a', b', ha'M, hb'0, hab', hchain, hval'⟩ := exists_oriented_pullback_multi_dec M cSeq
      (fun r ↦ dOfA (cSeq r)) hab (hc.mono hsub) (fun r ↦ hcd _ (sortedPoint_mem A₀ _))
      hdec.2 hdec.1 hord'
    obtain ⟨hbnd, hv, hmono⟩ := eval_class_pullback (p := dOfA) (q := id) hM (fun _ ↦ rfl) idxOf
      hidxOf_eq (fun r ↦ ha'M.trans ((eq_or_lt_of_le (Fin.le_last r)).elim (· ▸ le_rfl)
        fun lt ↦ (hab' _).le.trans (hchain r _ lt)))
      (fun r ↦ ((eq_or_lt_of_le (Fin.zero_le r)).elim (· ▸ le_rfl)
        fun lt ↦ (hchain 0 r lt).trans (hab' 0).le).trans hb'0) hab' hval'
    refine ⟨_, _, hbnd, fun hinc' ↦ (hinc hinc').elim, fun _ ↦ ⟨hv, fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_⟩⟩
    simp only [hc₁, hc₂, ↓reduceDIte]; exact hchain _ _ (hmono hc₁ hc₂ h12)
private abbrev BaldwinLevelInv {f : ℝ → ℝ} (h : ℝ → ℝ) {P P' Q' : Finset ℝ} (h2 : 2 ≤ P.card)
    (he : P ≃o P') (hQ : IsIntervalCycle (pLinearMap f P) Q') (k : ℕ) (aL bR : Q' → ℝ) : Prop :=
  (∀ y : Q', aL y < bR y ∧ Icc (aL y) (bR y) ⊆
    Icc (he ⟨pBasicLeft P (basicIdx h2 y.1), sortedPoint_mem P _⟩).1
      (he ⟨pBasicRight P (basicIdx h2 y.1), sortedPoint_mem P _⟩).1) ∧
  (∀ y z : Q', (∀ t ≤ k, basicIdx h2 (((pLinearMap f P)^[t]) y.1) =
    basicIdx h2 (((pLinearMap f P)^[t]) z.1)) → aL y = aL z ∧ bR y = bR z) ∧
  (∀ y z : Q', y.1 < z.1 → (∃ t ≤ k, basicIdx h2 (((pLinearMap f P)^[t]) y.1) ≠
    basicIdx h2 (((pLinearMap f P)^[t]) z.1)) → bR y ≤ aL z) ∧
  (∀ y : Q', let y' : Q' := ⟨pLinearMap f P y.1, hQ.mapsTo y.2⟩; let i₀ := basicIdx h2 y.1
    (f (pBasicLeft P i₀) < f (pBasicRight P i₀) → h (aL y) ≤ aL y' ∧ bR y' ≤ h (bR y)) ∧
    (f (pBasicRight P i₀) < f (pBasicLeft P i₀) → h (bR y) ≤ aL y' ∧ bR y' ≤ h (aL y)))
private lemma baldwin_level_zero {f h : ℝ → ℝ} {P P' Q' : Finset ℝ} (hP : IsIntervalCycle f P)
    (h2 : 2 ≤ P.card) (he : P ≃o P')
    (hconj : ∀ (x : P) (hx : f x.1 ∈ P), (he ⟨f x.1, hx⟩).1 = h (he x).1)
    (hQ : IsIntervalCycle (pLinearMap f P) Q')
    (hQ_sub : (↑Q' : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P))
    (hdisj : Disjoint (Q' : Set ℝ) P) : ∃ aL bR : Q' → ℝ, BaldwinLevelInv h h2 he hQ 0 aL bR := by
  have hQ_notP : ∀ w : Q', w.1 ∉ P := fun w ↦ Set.disjoint_left.mp hdisj w.2
  let aL : Q' → ℝ := fun y ↦ (he ⟨pBasicLeft P (basicIdx h2 y.1), sortedPoint_mem P _⟩).1
  let bR : Q' → ℝ := fun y ↦ (he ⟨pBasicRight P (basicIdx h2 y.1), sortedPoint_mem P _⟩).1
  refine ⟨aL, bR, fun y ↦ ⟨he.strictMono (pBasicLeft_lt_pBasicRight P _), Subset.rfl⟩,
    fun y z hs ↦ by
      simp [aL, bR, show basicIdx h2 y.1 = basicIdx h2 z.1 by simpa using hs 0 le_rfl],
    fun y z hyz ⟨t, ht, hne⟩ ↦ ?_, fun y ↦ ?_⟩
  · rw [Nat.le_zero.mp ht] at hne; dsimp at hne
    exact he.monotone ((sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr
      (basicIdx_lt_of_lt h2 (hQ_sub y.2) (hQ_notP y) (hQ_sub z.2) (hQ_notP z) hyz hne)))
  · intro y' i₀
    have hy_oo := mem_Ioo_basicIdx h2 (hQ_sub y.2) (hQ_notP y)
    have hsub := pBasicInterval_subset_uIcc_of_step i₀ (basicIdx h2 y'.1)
      ⟨hy_oo.1.le, hy_oo.2.le⟩ (mem_Ioo_basicIdx h2 (hQ_sub y'.2) (hQ_notP y'))
      (hP.mapsTo (sortedPoint_mem P _)) (hP.mapsTo (sortedPoint_mem P _))
    have ha_e := hconj ⟨pBasicLeft P i₀, sortedPoint_mem P _⟩ (hP.mapsTo (sortedPoint_mem P _))
    have hb_e := hconj ⟨pBasicRight P i₀, sortedPoint_mem P _⟩ (hP.mapsTo (sortedPoint_mem P _))
    have hp0 := hsub (Set.left_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P _).le)
    have hp1 := hsub (Set.right_mem_Icc.mpr (pBasicLeft_lt_pBasicRight P _).le)
    refine ⟨fun hi ↦ ?_, fun hd ↦ ?_⟩ <;> [rw [uIcc_of_le hi.le] at hp0 hp1;
      rw [uIcc_of_ge hd.le] at hp0 hp1] <;>
      (dsimp [aL, bR, i₀] at *; rw [← ha_e, ← hb_e]; exact ⟨he.monotone hp0.1, he.monotone hp1.2⟩)
private lemma baldwin_level_succ {f h : ℝ → ℝ} {P P' Q' : Finset ℝ} {a b : ℝ}
    (hP : IsIntervalCycle f P) (h2 : 2 ≤ P.card) (he : P ≃o P')
    (hP'_sub : (↑P' : Set ℝ) ⊆ Icc a b) (hh_cont : ContinuousOn h (Icc a b))
    (hQ : IsIntervalCycle (pLinearMap f P) Q')
    (hQ_sub : (↑Q' : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P))
    (hdisj : Disjoint (Q' : Set ℝ) P) {k : ℕ} {aL bR : Q' → ℝ}
    (ih : BaldwinLevelInv h h2 he hQ k aL bR) :
    ∃ aL' bR' : Q' → ℝ, BaldwinLevelInv h h2 he hQ (k + 1) aL' bR' := by
  classical
  let F := pLinearMap f P
  have hQ_notP : ∀ w : Q', w.1 ∉ P := fun w ↦ Set.disjoint_left.mp hdisj w.2
  obtain ⟨h1, h2_eq, h3, h4⟩ := ih
  let sameP : Q' → Q' → Prop := fun y z ↦
    ∀ t ≤ k, basicIdx h2 ((F^[t]) y.1) = basicIdx h2 ((F^[t]) z.1)
  let C : Q' → Finset Q' := fun w₀ ↦ Finset.univ.filter (fun w ↦ sameP w w₀)
  let A : Q' → Finset ℝ := fun w₀ ↦ (C w₀).image (fun w ↦ aL ⟨F w.1, hQ.mapsTo w.2⟩)
  let dOfA : ℝ → ℝ := fun c ↦ if hc : ∃ u : Q', aL u = c then bR hc.choose else c + 1
  have h_aL_eq_same : ∀ u v : Q', aL u = aL v → sameP u v := fun u v heq ↦ by
    by_contra hnot; have hex : ∃ t ≤ k, basicIdx h2 ((F^[t]) u.1) ≠ basicIdx h2 ((F^[t]) v.1) :=
      by simpa [sameP] using hnot
    rcases lt_trichotomy u.1 v.1 with hlt | hveq | hgt
    · linarith [(h1 u).1, h3 u v hlt hex]
    · exact hnot fun t _ ↦ by rw [Subtype.ext hveq]
    · linarith [(h1 v).1, h3 v u hgt (let ⟨t, ht, hne⟩ := hex; ⟨t, ht, hne.symm⟩)]
  have hdOfA : ∀ u : Q', dOfA (aL u) = bR u := fun u ↦ by
    have hex : ∃ v : Q', aL v = aL u := ⟨u, rfl⟩; simp only [dOfA, hex, ↓reduceDIte]
    exact (h2_eq hex.choose u (h_aL_eq_same hex.choose u hex.choose_spec)).2
  let PullCond : ℝ → ℝ → Finset ℝ → Prop := fun a₀ b₀ A₀ ↦ ∃ hAne : A₀.Nonempty, a₀ < b₀ ∧
    Icc a₀ b₀ ⊆ Icc a b ∧ (∀ c ∈ A₀, c < dOfA c) ∧
    (∀ c₁ ∈ A₀, ∀ c₂ ∈ A₀, c₁ < c₂ → dOfA c₁ ≤ c₂) ∧
    let y₀ := sortedPoint A₀ ⟨0, hAne.card_pos⟩
    let y₁ := dOfA (sortedPoint A₀ ⟨A₀.card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
    (h a₀ ≤ y₀ ∧ y₁ ≤ h b₀) ∨ (h b₀ ≤ y₀ ∧ y₁ ≤ h a₀)
  have hdir_of : ∀ (w : Q') (hAne : (A w).Nonempty),
      let y₀ := sortedPoint (A w) ⟨0, hAne.card_pos⟩
      let y₁ := dOfA (sortedPoint (A w) ⟨(A w).card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
      (f (pBasicLeft P (basicIdx h2 w.1)) < f (pBasicRight P (basicIdx h2 w.1)) →
        h (aL w) ≤ y₀ ∧ y₁ ≤ h (bR w)) ∧
      (f (pBasicRight P (basicIdx h2 w.1)) < f (pBasicLeft P (basicIdx h2 w.1)) →
        h (bR w) ≤ y₀ ∧ y₁ ≤ h (aL w)) := fun w hAne ↦ by
    obtain ⟨wl, hwl, ewl⟩ := Finset.mem_image.mp (sortedPoint_mem (A w) ⟨0, hAne.card_pos⟩)
    obtain ⟨wh, hwh, ewh⟩ := Finset.mem_image.mp
      (sortedPoint_mem (A w) ⟨(A w).card - 1, Nat.sub_lt hAne.card_pos Nat.zero_lt_one⟩)
    have spl := (Finset.mem_filter.mp hwl).2; have sph := (Finset.mem_filter.mp hwh).2
    have il : basicIdx h2 wl.1 = basicIdx h2 w.1 := by simpa using spl 0 (Nat.zero_le k)
    have ih : basicIdx h2 wh.1 = basicIdx h2 w.1 := by simpa using sph 0 (Nat.zero_le k)
    refine ⟨fun hi ↦ ?_, fun hd ↦ ?_⟩
    · have l := (h4 wl).1 (il ▸ hi); have r := (h4 wh).1 (ih ▸ hi)
      rw [(h2_eq wl w spl).1, ewl] at l
      rw [(h2_eq wh w sph).2, ← hdOfA ⟨F wh.1, hQ.mapsTo wh.2⟩, ewh] at r; exact ⟨l.1, r.2⟩
    · have l := (h4 wl).2 (il ▸ hd); have r := (h4 wh).2 (ih ▸ hd)
      rw [(h2_eq wl w spl).2, ewl] at l
      rw [(h2_eq wh w sph).1, ← hdOfA ⟨F wh.1, hQ.mapsTo wh.2⟩, ewh] at r; exact ⟨l.1, r.2⟩
  have hcond : ∀ w₀ : Q', PullCond (aL w₀) (bR w₀) (A w₀) := fun w₀ ↦ by
    have hAne : (A w₀).Nonempty := ⟨aL ⟨F w₀.1, hQ.mapsTo w₀.2⟩,
      Finset.mem_image.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩, rfl⟩⟩
    refine ⟨hAne, (h1 w₀).1, (h1 w₀).2.trans (Icc_subset_Icc (hP'_sub (Subtype.coe_prop _)).1
      (hP'_sub (Subtype.coe_prop _)).2), fun c hcA ↦ ?_, fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_, ?_⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hcA; rw [hdOfA]; exact (h1 _).1
    · obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hc₁; obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hc₂
      rw [hdOfA]; have hne_sp : ¬ sameP ⟨F w₁.1, hQ.mapsTo w₁.2⟩ ⟨F w₂.1, hQ.mapsTo w₂.2⟩ :=
        fun hs ↦ h12.ne (h2_eq _ _ hs).1
      have hex : ∃ t ≤ k, basicIdx h2 ((F^[t]) (F w₁.1)) ≠ basicIdx h2 ((F^[t]) (F w₂.1)) := by
        simpa [sameP] using hne_sp
      have hlt_Fw : F w₁.1 < F w₂.1 := by
        by_contra! hge; rcases hge.eq_or_lt with heq | hgt
        · exact hne_sp ((Subtype.ext heq.symm :
            (⟨F w₁.1, hQ.mapsTo w₁.2⟩ : Q') = ⟨F w₂.1, hQ.mapsTo w₂.2⟩) ▸ fun _ _ ↦ rfl)
        · linarith [(h1 ⟨F w₂.1, hQ.mapsTo w₂.2⟩).1, h3 ⟨F w₂.1, hQ.mapsTo w₂.2⟩
            ⟨F w₁.1, hQ.mapsTo w₁.2⟩ hgt (let ⟨t, ht, hne⟩ := hex; ⟨t, ht, hne.symm⟩)]
      exact h3 _ _ hlt_Fw hex
    · exact (lt_or_gt_of_ne fun heq ↦ (pBasicLeft_lt_pBasicRight P _).ne
        (hP.injOn (sortedPoint_mem P _) (sortedPoint_mem P _) heq)).imp
        (hdir_of w₀ hAne).1 (hdir_of w₀ hAne).2
  let exPull (w : Q') := exists_class_pullback dOfA (A w) (hcond w).2.1 (hcond w).2.2.1 hh_cont
    (hcond w).1 (hcond w).2.2.2.1 (hcond w).2.2.2.2.1 (hcond w).2.2.2.2.2
  let pull : ℝ → ℝ → Finset ℝ → (ℝ → ℝ) × (ℝ → ℝ) := fun a₀ b₀ A₀ ↦
    if hp : PullCond a₀ b₀ A₀ then
      let hex := exists_class_pullback dOfA A₀ hp.2.1 hp.2.2.1 hh_cont hp.1 hp.2.2.2.1 hp.2.2.2.2.1
        hp.2.2.2.2.2
      (hex.choose, hex.choose_spec.choose)
    else (fun _ ↦ 0, fun _ ↦ 1)
  let aL' : Q' → ℝ := fun w ↦ (pull (aL w) (bR w) (A w)).1 (aL ⟨F w.1, hQ.mapsTo w.2⟩)
  let bR' : Q' → ℝ := fun w ↦ (pull (aL w) (bR w) (A w)).2 (aL ⟨F w.1, hQ.mapsTo w.2⟩)
  have hmem_A : ∀ w : Q', aL ⟨F w.1, hQ.mapsTo w.2⟩ ∈ A w := fun w ↦
    Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩, rfl⟩
  have hsub_step : ∀ w : Q', aL w ≤ aL' w ∧ aL' w < bR' w ∧ bR' w ≤ bR w := fun w ↦ by
    simpa only [aL', bR', pull, hcond w, ↓reduceDIte] using
      (exPull w).choose_spec.choose_spec.1 _ (hmem_A w)
  have h_same_CA : ∀ y z : Q', sameP y z → A y = A z ∧ aL y = aL z ∧ bR y = bR z := fun y z hyz ↦
    ⟨by simp only [A, show C y = C z by
        ext w; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hw t ht ↦ (hw t ht).trans (hyz t ht),
          fun hw t ht ↦ (hw t ht).trans (hyz t ht).symm⟩], h2_eq y z hyz⟩
  refine ⟨aL', bR', fun y ↦ ⟨(hsub_step y).2.1,
      (Icc_subset_Icc (hsub_step y).1 (hsub_step y).2.2).trans (h1 y).2⟩,
    fun y z hs ↦ ?_, fun y z hyz hne ↦ ?_, fun y ↦ ?_⟩
  · have hyz0 : sameP y z := fun t ht ↦ hs t (Nat.le_succ_of_le ht)
    have hFyFz : sameP ⟨F y.1, hQ.mapsTo y.2⟩ ⟨F z.1, hQ.mapsTo z.2⟩ := fun t ht ↦ by
      change basicIdx h2 ((F^[t]) (F y.1)) = basicIdx h2 ((F^[t]) (F z.1))
      rw [← iterate_succ_apply, ← iterate_succ_apply]; exact hs (t + 1) (Nat.succ_le_succ ht)
    obtain ⟨hA, haL_eq, hbR_eq⟩ := h_same_CA y z hyz0
    dsimp [aL', bR']; rw [hA, haL_eq, hbR_eq, (h2_eq _ _ hFyFz).1]; exact ⟨rfl, rfl⟩
  · by_cases hyz0 : sameP y z
    · obtain ⟨t, ht, hne_t⟩ := hne
      have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by
        rw [ht0] at hne_t; exact hne_t (hyz0 0 (Nat.zero_le k))
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
      have hFy_ne : ∃ q ≤ k, basicIdx h2 ((F^[q]) (F y.1)) ≠ basicIdx h2 ((F^[q]) (F z.1)) :=
        ⟨t', Nat.le_of_succ_le_succ ht,
          by rw [← iterate_succ_apply, ← iterate_succ_apply]; exact hne_t⟩
      obtain ⟨hA, haL_eq, hbR_eq⟩ := h_same_CA y z hyz0
      have hi0 : basicIdx h2 y.1 = basicIdx h2 z.1 := by simpa using hyz0 0 (Nat.zero_le k)
      have hy_oo := mem_Ioo_basicIdx h2 (hQ_sub y.2) (hQ_notP y)
      have hz_oo := mem_Ioo_basicIdx h2 (hQ_sub z.2) (hQ_notP z)
      have hne_f : f (pBasicLeft P (basicIdx h2 y.1)) ≠ f (pBasicRight P (basicIdx h2 y.1)) :=
        fun heq ↦ (pBasicLeft_lt_pBasicRight P _).ne
          (hP.injOn (sortedPoint_mem P _) (sortedPoint_mem P _) heq)
      have hsp := (exPull y).choose_spec.choose_spec
      dsimp [aL', bR']; rw [← hA, ← haL_eq, ← hbR_eq]; simp only [pull, hcond y, ↓reduceDIte]
      rcases lt_or_gt_of_ne hne_f with hi | hd
      · have hFy_lt := strictMonoOn_pLinearMap_pBasicInterval_of_lt _ hi ⟨hy_oo.1.le, hy_oo.2.le⟩
          ⟨(hi0 ▸ hz_oo).1.le, (hi0 ▸ hz_oo).2.le⟩ hyz
        exact (hsp.2.1 ((hdir_of y (hcond y).1).1 hi)).2 _ (hmem_A y) _ (hA ▸ hmem_A z)
          ((h1 _).1.trans_le (h3 _ _ hFy_lt hFy_ne))
      · have hFz_lt := strictAntiOn_pLinearMap_pBasicInterval_of_lt _ hd ⟨hy_oo.1.le, hy_oo.2.le⟩
          ⟨(hi0 ▸ hz_oo).1.le, (hi0 ▸ hz_oo).2.le⟩ hyz
        exact (hsp.2.2 ((hdir_of y (hcond y).1).2 hd)).2 _ (hA ▸ hmem_A z) _ (hmem_A y)
          ((h1 _).1.trans_le (h3 _ _ hFz_lt (let ⟨q, hq, hqn⟩ := hFy_ne; ⟨q, hq, hqn.symm⟩)))
    · exact ((hsub_step y).2.2.trans (h3 y z hyz (by simpa [sameP] using hyz0))).trans
        (hsub_step z).1
  · dsimp only; have hy'_sub := hsub_step ⟨F y.1, hQ.mapsTo y.2⟩
    have hsp := (exPull y).choose_spec.choose_spec; refine ⟨fun hi ↦ ?_, fun hd ↦ ?_⟩
    · have hv := (hsp.2.1 ((hdir_of y (hcond y).1).1 hi)).1 _ (hmem_A y)
      simp only [aL', bR', pull, hcond y, ↓reduceDIte, hdOfA] at hv ⊢
      exact ⟨hv.1.symm ▸ hy'_sub.1, hy'_sub.2.2.trans hv.2.ge⟩
    · have hv := (hsp.2.2 ((hdir_of y (hcond y).1).2 hd)).1 _ (hmem_A y)
      simp only [aL', bR', pull, hcond y, ↓reduceDIte, hdOfA] at hv ⊢
      exact ⟨hv.2.symm ▸ hy'_sub.1, hy'_sub.2.2.trans hv.1.ge⟩
private lemma baldwin_orbit_avoid_P' {f h : ℝ → ℝ} {P P' Q' : Finset ℝ}
    (hP : IsIntervalCycle f P) (h2 : 2 ≤ P.card) (he : P ≃o P')
    (hconj : ∀ (x : P) (hx : f x.1 ∈ P), (he ⟨f x.1, hx⟩).1 = h (he x).1)
    (hP' : IsIntervalCycle h P') (hQ' : IsIntervalCycle (pLinearMap f P) Q')
    (hQ'_sub : (↑Q' : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P))
    (hdisj : Disjoint (Q' : Set ℝ) P) {y₀ x₀ : ℝ} (hy₀ : y₀ ∈ Q')
    (hx₀_per : IsPeriodicPt h Q'.card x₀)
    (hsep : ∀ u ∈ Q', ∀ v ∈ Q', u ≠ v → ∃ r : ℕ,
      basicIdx h2 (((pLinearMap f P)^[r]) u) ≠ basicIdx h2 (((pLinearMap f P)^[r]) v))
    {aL bR : Q' → ℝ} (h1 : ∀ y : Q', aL y < bR y ∧ Icc (aL y) (bR y) ⊆
      Icc (he ⟨pBasicLeft P (basicIdx h2 y.1), sortedPoint_mem P _⟩).1
        (he ⟨pBasicRight P (basicIdx h2 y.1), sortedPoint_mem P _⟩).1)
    (hitin_all : ∀ t : ℕ, (h^[t]) x₀ ∈
      Icc (aL ⟨((pLinearMap f P)^[t]) y₀, hQ'.iterate_mem hy₀ t⟩)
        (bR ⟨((pLinearMap f P)^[t]) y₀, hQ'.iterate_mem hy₀ t⟩)) :
    ∀ t : ℕ, (h^[t]) x₀ ∉ P' := by
  let F := pLinearMap f P; let m := Q'.card; have hm_pos : 1 ≤ m := hQ'.card_pos
  have hx₀_notP' : x₀ ∉ P' := fun hx₀P' ↦ by
    let p := (he.symm ⟨x₀, hx₀P'⟩).1; have hpP := (he.symm ⟨x₀, hx₀P'⟩).2
    have hsymm_conj : ∀ y : P', f (he.symm y).1 = (he.symm ⟨h y.1, hP'.mapsTo y.2⟩).1 := fun y ↦ by
      have heq : he ⟨f (he.symm y).1, hP.mapsTo (he.symm y).2⟩ = ⟨h y.1, hP'.mapsTo y.2⟩ :=
        Subtype.ext (by rw [hconj (he.symm y) (hP.mapsTo (he.symm y).2), he.apply_symm_apply])
      simpa using congr_arg (Subtype.val ∘ he.symm) heq
    have hFp_eq : ∀ r, (F^[r]) p = (he.symm ⟨(h^[r]) x₀, hP'.iterate_mem hx₀P' r⟩).1 := fun r ↦ by
      induction r with | zero => simp [p] | succ r ih =>
        rw [iterate_succ_apply', ih, show F = pLinearMap f P from rfl,
          pLinearMap_apply_mem f (he.symm _).2, hsymm_conj]
        exact congr_arg (fun z ↦ (he.symm z).1) (Subtype.ext (iterate_succ_apply' h r x₀).symm)
    have hFp_it : ∀ r, (F^[r]) p ∈ pBasicInterval P (basicIdx h2 ((F^[r]) y₀)) := fun r ↦ by
      have hm := (h1 ⟨(F^[r]) y₀, hQ'.iterate_mem hy₀ r⟩).2 (hitin_all r); rw [hFp_eq r]
      have hl := he.symm.monotone (Subtype.coe_le_coe.mp (show
        (he ⟨pBasicLeft P (basicIdx h2 ((F^[r]) y₀)), sortedPoint_mem P _⟩).1 ≤
          (⟨(h^[r]) x₀, hP'.iterate_mem hx₀P' r⟩ : P').1 from hm.1))
      have hr := he.symm.monotone (Subtype.coe_le_coe.mp (show
        (⟨(h^[r]) x₀, hP'.iterate_mem hx₀P' r⟩ : P').1 ≤
          (he ⟨pBasicRight P (basicIdx h2 ((F^[r]) y₀)), sortedPoint_mem P _⟩).1 from hm.2))
      rw [he.symm_apply_apply] at hl hr
      exact ⟨Subtype.coe_le_coe.mpr hl, Subtype.coe_le_coe.mpr hr⟩
    have hy_it : ∀ r, (F^[r]) y₀ ∈ Ioo (pBasicLeft P (basicIdx h2 ((F^[r]) y₀)))
        (pBasicRight P (basicIdx h2 ((F^[r]) y₀))) := fun r ↦ mem_Ioo_basicIdx h2
      (hQ'_sub (hQ'.iterate_mem hy₀ r)) (Set.disjoint_left.mp hdisj (hQ'.iterate_mem hy₀ r))
    have hFp_m : (F^[m]) p = p := by
      rw [hFp_eq m]; have hsub : (⟨(h^[m]) x₀, hP'.iterate_mem hx₀P' m⟩ : P') = ⟨x₀, hx₀P'⟩ :=
        Subtype.ext hx₀_per.eq
      rw [hsub]
    have hne_yp : y₀ ≠ p := fun heq ↦ by
      dsimp only [p] at heq; rw [← heq] at hpP; exact Set.disjoint_left.mp hdisj hy₀ hpP
    obtain ⟨_, t, _, ht_pos, hidx_t, _, _, _⟩ := pLinearMap_same_itinerary_rigidity hP hm_pos
      hne_yp (hQ'.iterate_card hy₀) hFp_m (hQ'.minimalPeriod_eq hy₀)
      (fun r ↦ basicIdx h2 ((F^[r]) y₀)) (fun r ↦ by rw [iterate_add_apply, hQ'.iterate_card hy₀])
      hy_it hFp_it
    have hne_yt : y₀ ≠ (F^[t]) y₀ := fun heq ↦ by
      have hle := Nat.le_of_dvd ht_pos
        ((hQ'.minimalPeriod_eq hy₀) ▸ IsPeriodicPt.minimalPeriod_dvd heq.symm); omega
    obtain ⟨r, hr_ne⟩ := hsep y₀ hy₀ ((F^[t]) y₀) (hQ'.iterate_mem hy₀ t) hne_yt
    exact hr_ne (by dsimp only [F]; rw [← iterate_add_apply]; exact (hidx_t r).symm)
  intro t htP'; have hrem : (h^[t % m]) x₀ ∈ P' := (iterate_mod_eq_of_eq hx₀_per.eq t) ▸ htP'
  have hx_in := hP'.iterate_mem hrem (m - t % m)
  rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt t hm_pos).le, hx₀_per.eq] at hx_in
  exact hx₀_notP' hx_in
private lemma baldwin_distinct_orbit_case {f h : ℝ → ℝ} {P P' Q' : Finset ℝ} {a b : ℝ}
    (hP : IsIntervalCycle f P) (h2 : 2 ≤ P.card) (he : P ≃o P')
    (hconj : ∀ (x : P) (hx : f x.1 ∈ P), (he ⟨f x.1, hx⟩).1 = h (he x).1)
    (hP'_sub : (↑P' : Set ℝ) ⊆ Icc a b) (hh_cont : ContinuousOn h (Icc a b))
    (hP' : IsIntervalCycle h P') (hQ' : IsIntervalCycle (pLinearMap f P) Q')
    (hQ'_sub : (↑Q' : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P))
    (hdisj : Disjoint (Q' : Set ℝ) P) (hsep : ∀ u ∈ Q', ∀ v ∈ Q', u ≠ v → ∃ r : ℕ,
      basicIdx h2 (((pLinearMap f P)^[r]) u) ≠ basicIdx h2 (((pLinearMap f P)^[r]) v)) :
    ∃ Q'' : Finset ℝ, (↑Q'' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern (pLinearMap f P) Q' h Q'' := by
  classical
  let F := pLinearMap f P
  let sepIdx : Q' → Q' → ℕ := fun y z ↦
    if h : y ≠ z then (hsep y.1 y.2 z.1 z.2 (fun heq ↦ h (Subtype.ext heq))).choose else 0
  let K : ℕ := (Q'.attach.product Q'.attach).sup fun p ↦ sepIdx p.1 p.2
  have hK_sep : ∀ y z : Q', y ≠ z →
      ∃ t ≤ K, basicIdx h2 ((F^[t]) y.1) ≠ basicIdx h2 ((F^[t]) z.1) := fun y z hyz ↦ by
    have hmem : (y, z) ∈ Q'.attach.product Q'.attach :=
      Finset.mem_product.mpr ⟨Finset.mem_attach _ y, Finset.mem_attach _ z⟩
    have hle : sepIdx y z ≤ K := Finset.le_sup (f := fun p : Q' × Q' ↦ sepIdx p.1 p.2) hmem
    rw [show sepIdx y z = (hsep y.1 y.2 z.1 z.2 (fun heq ↦ hyz (Subtype.ext heq))).choose by
      dsimp only [sepIdx]; rw [dite_eq_left_of_eq_true (eq_true hyz)]] at hle
    exact ⟨_, hle, (hsep y.1 y.2 z.1 z.2 (fun heq ↦ hyz (Subtype.ext heq))).choose_spec⟩
  obtain ⟨aL, bR, h1, _, h3, h4⟩ : ∃ aL bR : Q' → ℝ, BaldwinLevelInv h h2 he hQ' K aL bR := by
    induction K with
    | zero => exact baldwin_level_zero hP h2 he hconj hQ' hQ'_sub hdisj
    | succ _ ih => exact let ⟨a, b, hi⟩ := ih
      baldwin_level_succ hP h2 he hP'_sub hh_cont hQ' hQ'_sub hdisj hi
  obtain ⟨y₀, hy₀⟩ := hQ'.nonempty; let m := Q'.card; have hm_pos : 1 ≤ m := hQ'.card_pos
  let A_seq : ℕ → ℝ := fun t ↦ aL ⟨(F^[t]) y₀, hQ'.iterate_mem hy₀ t⟩
  let B_seq : ℕ → ℝ := fun t ↦ bR ⟨(F^[t]) y₀, hQ'.iterate_mem hy₀ t⟩
  have hsub_ab : ∀ t, Icc (A_seq t) (B_seq t) ⊆ Icc a b := fun t ↦ (h1 _).2.trans
    (Icc_subset_Icc (hP'_sub (Subtype.coe_prop _)).1 (hP'_sub (Subtype.coe_prop _)).2)
  have hcov : ∀ t < m, IntervalCovers h (A_seq t) (B_seq t) (A_seq (t + 1)) (B_seq (t + 1)) :=
    fun t _ ↦ by
      let w : Q' := ⟨(F^[t]) y₀, hQ'.iterate_mem hy₀ t⟩; let w' : Q' := ⟨F w.1, hQ'.mapsTo w.2⟩
      rw [show A_seq (t + 1) = aL w' from congr_arg aL (Subtype.ext (iterate_succ_apply' F t y₀)),
        show B_seq (t + 1) = bR w' from congr_arg bR (Subtype.ext (iterate_succ_apply' F t y₀))]
      exact (lt_or_gt_of_ne fun heq ↦ (pBasicLeft_lt_pBasicRight P _).ne
        (hP.injOn (sortedPoint_mem P _) (sortedPoint_mem P _) heq)).elim
        (fun hi ↦ intervalCovers_of_le_of_le (h1 w).1.le (h1 w').1.le (hh_cont.mono (hsub_ab t))
          ((h4 w).1 hi).1 ((h4 w).1 hi).2)
        (fun hd ↦ intervalCovers_of_ge_of_ge (h1 w).1.le (h1 w').1.le (hh_cont.mono (hsub_ab t))
          ((h4 w).2 hd).1 ((h4 w).2 hd).2)
  have hm_sub : (⟨(F^[m]) y₀, hQ'.iterate_mem hy₀ m⟩ : Q') = ⟨y₀, hy₀⟩ :=
    Subtype.ext (hQ'.iterate_card hy₀)
  obtain ⟨x₀, _, hx₀_per, hitin⟩ := exists_periodic_orbit_of_cycle_intervalCovers hm_pos
    (fun t _ ↦ hh_cont.mono (hsub_ab t)) hcov (congr_arg aL hm_sub) (congr_arg bR hm_sub)
  have hitin_all : ∀ t : ℕ, (h^[t]) x₀ ∈ Icc (A_seq t) (B_seq t) := fun t ↦ by
    have hsub_t := (Subtype.ext (iterate_mod_eq_of_eq (hQ'.iterate_card hy₀) t) :
      (⟨(F^[t]) y₀, hQ'.iterate_mem hy₀ t⟩ : Q') = ⟨(F^[t % m]) y₀, hQ'.iterate_mem hy₀ (t % m)⟩)
    rw [iterate_mod_eq_of_eq hx₀_per.eq t, show A_seq t = A_seq (t % m) from congr_arg aL hsub_t,
      show B_seq t = B_seq (t % m) from congr_arg bR hsub_t]
    exact hitin (t % m) (Nat.mod_lt t hm_pos)
  have hitin_notP' :=
    baldwin_orbit_avoid_P' hP h2 he hconj hP' hQ' hQ'_sub hdisj hy₀ hx₀_per hsep h1 hitin_all
  have hord_x : ∀ j k : ℕ, j < m → k < m → ((F^[j]) y₀ < (F^[k]) y₀ ↔ (h^[j]) x₀ < (h^[k]) x₀) := by
    have hle_side : ∀ a₁ a₂ : ℕ, (F^[a₁]) y₀ < (F^[a₂]) y₀ → (h^[a₁]) x₀ < (h^[a₂]) x₀ := by
      intro a₁ a₂ h12; let u₁ : Q' := ⟨(F^[a₁]) y₀, hQ'.iterate_mem hy₀ a₁⟩
      let u₂ : Q' := ⟨(F^[a₂]) y₀, hQ'.iterate_mem hy₀ a₂⟩
      obtain ⟨t, htK, hne_t⟩ := hK_sep u₁ u₂ (fun heq ↦ h12.ne (congr_arg Subtype.val heq))
      have hle_x := ((hitin_all a₁).2.trans (h3 u₁ u₂ h12 ⟨t, htK, hne_t⟩)).trans (hitin_all a₂).1
      refine hle_x.lt_of_ne fun heq_x ↦ hne_t ?_
      have hx_eq : (h^[a₁ + t]) x₀ = (h^[a₂ + t]) x₀ := by
        rw [Nat.add_comm a₁ t, iterate_add_apply, heq_x, ← iterate_add_apply, Nat.add_comm t a₂]
      have hoo : ∀ (u : Q') (a' : ℕ), (h^[a' + t]) x₀ ∈ Icc (A_seq (a' + t)) (B_seq (a' + t)) →
          (F^[a' + t]) y₀ = (F^[t]) u.1 →
          (he ⟨pBasicLeft P (basicIdx h2 ((F^[t]) u.1)), sortedPoint_mem P _⟩).1 < (h^[a' + t]) x₀ ∧
          (h^[a' + t]) x₀ <
            (he ⟨pBasicRight P (basicIdx h2 ((F^[t]) u.1)), sortedPoint_mem P _⟩).1 :=
        fun u a' hm_a' hu_eq ↦ by
          have hm' := (h1 ⟨(F^[a' + t]) y₀, hQ'.iterate_mem hy₀ _⟩).2 hm_a'
          rw [show (⟨(F^[a' + t]) y₀, hQ'.iterate_mem hy₀ (a' + t)⟩ : Q') =
            ⟨(F^[t]) u.1, hQ'.iterate_mem u.2 t⟩ from Subtype.ext hu_eq] at hm'
          exact ⟨hm'.1.lt_of_ne fun e ↦ hitin_notP' (a' + t) (e ▸ Subtype.coe_prop _),
            hm'.2.lt_of_ne fun e ↦ hitin_notP' (a' + t) (e ▸ Subtype.coe_prop _)⟩
      have h1' := hoo u₁ a₁ (hitin_all (a₁ + t)) (by rw [Nat.add_comm a₁ t, iterate_add_apply])
      have h2' := hoo u₂ a₂ (hitin_all (a₂ + t)) (by rw [Nat.add_comm a₂ t, iterate_add_apply])
      rw [← hx_eq] at h2'; by_contra hne_i
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
      · have hle_pt : (he ⟨pBasicRight P (basicIdx h2 ((F^[t]) u₁.1)), sortedPoint_mem P _⟩).1 ≤
            (he ⟨pBasicLeft P (basicIdx h2 ((F^[t]) u₂.1)), sortedPoint_mem P _⟩).1 :=
          he.monotone ((sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr hlt))
        linarith [h1'.2, h2'.1, hle_pt]
      · have hle_pt : (he ⟨pBasicRight P (basicIdx h2 ((F^[t]) u₂.1)), sortedPoint_mem P _⟩).1 ≤
            (he ⟨pBasicLeft P (basicIdx h2 ((F^[t]) u₁.1)), sortedPoint_mem P _⟩).1 :=
          he.monotone ((sortedPoint_strictMono P).monotone (Fin.mk_le_mk.mpr hgt))
        linarith [h2'.2, h1'.1, hle_pt]
    intro j k hj hk; refine ⟨hle_side j k, fun hjk ↦ ?_⟩
    rcases lt_trichotomy ((F^[j]) y₀) ((F^[k]) y₀) with h | heq | h
    · exact h
    · have hjk' := (iterate_eq_iterate_iff_of_lt_minimalPeriod (hQ'.minimalPeriod_eq hy₀ ▸ hj)
        (hQ'.minimalPeriod_eq hy₀ ▸ hk)).mp heq; subst hjk'; exact (hjk.false).elim
    · exact (hjk.asymm (hle_side k j h)).elim
  have hmp_x : minimalPeriod h x₀ = m := Nat.le_antisymm (hx₀_per.minimalPeriod_le hm_pos) (by
    by_contra! hlt; have hd_pos := hx₀_per.minimalPeriod_pos hm_pos
    have hne_y : (F^[0]) y₀ ≠ (F^[minimalPeriod h x₀]) y₀ := fun heq ↦ hd_pos.ne'
      ((iterate_eq_iterate_iff_of_lt_minimalPeriod (hQ'.minimalPeriod_eq hy₀ ▸ hm_pos)
        (hQ'.minimalPeriod_eq hy₀ ▸ hlt)).mp heq).symm
    rcases lt_or_gt_of_ne hne_y with hy | hy
    · exact ((hord_x 0 _ hm_pos hlt |>.mp hy).ne' iterate_minimalPeriod).elim
    · exact ((hord_x _ 0 hlt hm_pos |>.mp hy).ne iterate_minimalPeriod).elim)
  obtain ⟨hQ'', hcard_Q''⟩ := isIntervalCycle_orbit_of_minimalPeriod (hmp_x ▸ hm_pos)
  rw [hmp_x] at hQ'' hcard_Q''
  refine ⟨(Finset.range m).image (fun t ↦ (h^[t]) x₀), fun z hz ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz; exact hsub_ab k (hitin_all k),
    sameCyclePattern_of_iterate_order hQ' hQ'' hcard_Q''.symm hy₀ (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩) hord_x⟩
/-- **Baldwin's / Alsedà--Llibre--Misiurewicz Forcing Theorem**: for any interval cycle $P$ of
$f : \mathbb{R} \to \mathbb{R}$, pattern $(P, f)$ forces pattern $(Q, g)$ if and only if the
$P$-linear map `PaperLib.Dynamics.pLinearMap f P` possesses a cycle $Q'$ in
$[\mathrm{leftEndpoint}(P), \mathrm{rightEndpoint}(P)]$ with the same pattern as $(g, Q)$. -/
theorem forcesPattern_iff_cycle_pLinearMap {f : ℝ → ℝ} {P : Finset ℝ} (hP : IsIntervalCycle f P)
    (Q : Finset ℝ) (g : ℝ → ℝ) : ForcesPattern P f Q g ↔ ∃ Q' : Finset ℝ,
      (↑Q' : Set ℝ) ⊆ Icc (leftEndpoint P) (rightEndpoint P) ∧
        SameCyclePattern g Q (pLinearMap f P) Q' := by
  refine ⟨fun hF ↦ hF (pLinearMap f P) (leftEndpoint P) (rightEndpoint P)
      (leftEndpoint_le_rightEndpoint P) (continuous_pLinearMap f P).continuousOn
      (mapsTo_pLinearMap_Icc hP.nonempty hP.mapsTo) ⟨P, subset_Icc_endpoints P,
        hP.sameCyclePattern_self.congr_right fun _ hx ↦ pLinearMap_apply_mem f hx⟩, ?_⟩
  rintro ⟨Q', hQ'_sub, hpatQ'⟩ h a b hab hh_cont _ ⟨P', hP'_sub, hpatP'⟩
  let F := pLinearMap f P; have hQ' := hpatQ'.isIntervalCycle_right
  suffices hbr : ∃ Q'' : Finset ℝ, (↑Q'' : Set ℝ) ⊆ Icc a b ∧ SameCyclePattern F Q' h Q'' from
    let ⟨Q'', hsub, hpat⟩ := hbr; ⟨Q'', hsub, hpatQ'.trans hpat⟩
  rcases Nat.lt_or_ge P.card 2 with hlt2 | h2
  · obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.mp
      (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hP.card_pos)
    obtain ⟨q₀, hq₀⟩ := hQ'.nonempty; have hq_eq : q₀ = p₀ := by simpa using hQ'_sub hq₀
    rw [show Q' = {p₀} from Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hq_eq ▸ hq₀, fun z hz ↦ by simpa using hQ'_sub hz⟩]
    exact ⟨P', hP'_sub, hpatP'.congr_left fun _ hx ↦ pLinearMap_apply_mem f hx⟩
  · by_cases hdisj : Disjoint (Q' : Set ℝ) P
    · by_cases hsame : ∃ u ∈ Q', ∃ v ∈ Q', u < v ∧
          ∀ r : ℕ, basicIdx h2 ((F^[r]) u) = basicIdx h2 ((F^[r]) v)
      · obtain ⟨u, hu, v, hv, huv, hs⟩ := hsame
        exact ⟨P', hP'_sub,
          (sameCyclePattern_of_same_itinerary hP h2 hQ' hQ'_sub hdisj hu hv huv hs).symm.trans
            hpatP'⟩
      · obtain ⟨_, hP', he, hconj⟩ := hpatP'
        exact baldwin_distinct_orbit_case hP h2 he hconj hP'_sub hh_cont hP' hQ' hQ'_sub hdisj
          fun u hu v hv huv ↦ by
            by_contra! hn; rcases lt_or_gt_of_ne huv with l | g
            · exact hsame ⟨u, hu, v, hv, l, hn⟩
            · exact hsame ⟨v, hv, u, hu, g, fun r ↦ (hn r).symm⟩
    · obtain ⟨z, hzQ, hzP⟩ := Set.not_disjoint_iff.mp hdisj
      have hiter_eq : ∀ k : ℕ, (F^[k]) z = (f^[k]) z := fun k ↦ by induction k with
        | zero => rfl | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih,
          show F = pLinearMap f P from rfl, pLinearMap_apply_mem f (hP.iterate_mem hzP k)]
      have hcard : Q'.card = P.card := by
        have := (isIntervalCycle_pLinearMap hP).minimalPeriod_eq hzP
        rwa [hQ'.minimalPeriod_eq hzQ] at this
      have hQP : Q' = P := calc
        Q' = (Finset.range Q'.card).image (fun k ↦ (F^[k]) z) := (hQ'.orbit_eq hzQ).symm
        _ = (Finset.range P.card).image (fun k ↦ (f^[k]) z) := by
          rw [hcard]; exact Finset.image_congr fun k _ ↦ hiter_eq k
        _ = P := hP.orbit_eq hzP
      rw [hQP]; exact ⟨P', hP'_sub, hpatP'.congr_left fun _ hx ↦ pLinearMap_apply_mem f hx⟩

end BaldwinTheorem

section ConcreteWitnesses
private lemma orderIso_finset_self_eq {P : Finset ℝ} (e : P ≃o P) (x : P) : e x = x := by
  let g : Fin P.card ↪o ℝ := (P.orderIsoOfFin rfl).toOrderEmbedding.trans
    (e.toOrderEmbedding.trans (OrderEmbedding.subtype _))
  have hg : g = P.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique' rfl (f := g) fun i ↦ (e (P.orderIsoOfFin rfl i)).2
  have hval := congrFun (congrArg DFunLike.coe hg) ((P.orderIsoOfFin rfl).symm x)
  simpa [g] using Subtype.ext hval
private lemma isIntervalCycle_two_of_swap {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hfa : f a = b) (hfb : f b = a) : IsIntervalCycle f ({a, b} : Finset ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨a, by simp⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hfa, hfb]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.card_pair hab]
    rcases hx with rfl | rfl <;> exact minimalPeriod_eq_prime
      (by simp [IsPeriodicPt, IsFixedPt, hfa, hfb]) fun heq ↦ by
        first | exact hab (hfa.symm.trans heq).symm | exact hab.symm (hfb.symm.trans heq).symm
/-- A period-$3$ orbit on $\mathbb{R}$ ($0 \mapsto 1 \mapsto 2 \mapsto 0$) forces period $2$. -/
theorem forcesPattern_periodThree_periodTwo :
    ForcesPattern ({0, 1, 2} : Finset ℝ) (fun x ↦ if x ≤ 1 then x + 1 else 4 - 2 * x)
      ({0, 1} : Finset ℝ) (fun x ↦ 1 - x) := by
  let f₃ : ℝ → ℝ := fun x ↦ if x ≤ 1 then x + 1 else 4 - 2 * x; let g₂ : ℝ → ℝ := fun x ↦ 1 - x
  have hP3 : IsIntervalCycle f₃ {0, 1, 2} := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨⟨0, by simp⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [f₃]
    · rw [show ({0, 1, 2} : Finset ℝ).card = 3 by norm_num]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact minimalPeriod_eq_prime
        (by simp [IsPeriodicPt, IsFixedPt, f₃]; norm_num) (by norm_num [IsFixedPt, f₃])
  rw [forcesPattern_iff_cycle_pLinearMap hP3]
  have hQ2 := isIntervalCycle_two_of_swap (f := g₂) (a := 0) (b := 1) (by norm_num)
    (by norm_num [g₂]) (by norm_num [g₂])
  let P₃ : Finset ℝ := {0, 1, 2}; have hP3_card : P₃.card = 3 := by norm_num [P₃]
  have hemb : (![(0 : ℝ), 1, 2] : Fin 3 → ℝ) = P₃.orderEmbOfFin hP3_card :=
    Finset.orderEmbOfFin_unique hP3_card (fun x ↦ by fin_cases x <;> simp [P₃]) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hs0 : sortedPoint P₃ ⟨0, by rw [hP3_card]; omega⟩ = 0 := (congrFun hemb 0).symm
  have hs1 : sortedPoint P₃ ⟨1, by rw [hP3_card]; omega⟩ = 1 := (congrFun hemb 1).symm
  have hs2 : sortedPoint P₃ ⟨2, by rw [hP3_card]; omega⟩ = 2 := (congrFun hemb 2).symm
  have hF_23 : pLinearMap f₃ P₃ (2 / 3) = 5 / 3 := by
    rw [pLinearMap_eq_on_pBasicInterval f₃ ⟨0, by rw [hP3_card]; omega⟩
      (by simp [pBasicInterval, pBasicLeft, pBasicRight, hs0, hs1]; norm_num)]
    simp [pBasicLeft, pBasicRight, hs0, hs1, f₃]; norm_num
  have hF_53 : pLinearMap f₃ P₃ (5 / 3) = 2 / 3 := by
    rw [pLinearMap_eq_on_pBasicInterval f₃ ⟨1, by rw [hP3_card]; omega⟩
      (by simp [pBasicInterval, pBasicLeft, pBasicRight, hs1, hs2]; norm_num)]
    simp [pBasicLeft, pBasicRight, hs1, hs2, f₃]; norm_num
  have hc22 : ({0, 1} : Finset ℝ).card = ({2 / 3, 5 / 3} : Finset ℝ).card := by
    rw [Finset.card_pair (by norm_num), Finset.card_pair (by norm_num)]
  refine ⟨{2 / 3, 5 / 3}, fun z hz ↦ ?_, sameCyclePattern_of_iterate_order hQ2
    (isIntervalCycle_two_of_swap (by norm_num) hF_23 hF_53) hc22
    (by simp : (0 : ℝ) ∈ ({0, 1} : Finset ℝ))
    (by simp : (2 / 3 : ℝ) ∈ ({2 / 3, 5 / 3} : Finset ℝ)) fun j k hj hk ↦ ?_⟩
  · have hle : leftEndpoint P₃ = 0 := by rw [← sortedPoint_zero hP3.nonempty, hs0]
    have hri : rightEndpoint P₃ = 2 := by
      have hP3' : ({0, 1, 2} : Finset ℝ) = P₃ := rfl; rw [← sortedPoint_last hP3.nonempty]
      rw [show (⟨({0, 1, 2} : Finset ℝ).card - 1,
          Nat.sub_lt hP3.nonempty.card_pos Nat.zero_lt_one⟩ : Fin ({0, 1, 2} : Finset ℝ).card) =
        ⟨2, by rw [hP3', hP3_card]; omega⟩ from Fin.ext (by
          change ({0, 1, 2} : Finset ℝ).card - 1 = 2; rw [hP3', hP3_card])]; exact hs2
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    change z ∈ Icc (leftEndpoint P₃) (rightEndpoint P₃)
    rw [hle, hri]; rcases hz with rfl | rfl <;> constructor <;> norm_num
  · rw [Finset.card_pair (by norm_num)] at hj hk
    have hj01 : j = 0 ∨ j = 1 := (by omega); have hk01 : k = 0 ∨ k = 1 := (by omega)
    have hF_23' : pLinearMap f₃ {0, 1, 2} (2 / 3) = 5 / 3 := hF_23
    rcases hj01 with rfl | rfl <;> rcases hk01 with rfl | rfl <;> norm_num [g₂, hF_23']
/-- A fixed point does not force a period-$2$ orbit. -/
theorem not_forcesPattern_fixedPt_periodTwo :
    ¬ ForcesPattern ({0} : Finset ℝ) id ({0, 1} : Finset ℝ) (fun x ↦ 1 - x) := fun hF ↦ by
  obtain ⟨Q', _, hpat⟩ := hF id 0 1 zero_le_one continuousOn_id (fun _ hx ↦ hx)
    ⟨{0}, by simp, (isIntervalCycle_singleton_iff.mpr (isFixedPt_id 0)).sameCyclePattern_self⟩
  have hcard := hpat.card_eq; rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)] at hcard
  obtain ⟨y, hy⟩ := hpat.isIntervalCycle_right.nonempty
  have hmp := hpat.isIntervalCycle_right.minimalPeriod_eq hy
  rw [minimalPeriod_id, ← hcard] at hmp; omega
/-- Distinct $4$-cycle patterns on $\{0, 1, 2, 3\}$ fail `PaperLib.Dynamics.SameCyclePattern`. -/
theorem not_sameCyclePattern_fourCycles :
    ¬ SameCyclePattern (fun x ↦ if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else 0)
      ({0, 1, 2, 3} : Finset ℝ)
      (fun x ↦ if x = 0 then 2 else if x = 2 then 1 else if x = 1 then 3 else 0)
      ({0, 1, 2, 3} : Finset ℝ) := fun ⟨_, _, e, he⟩ ↦ by
  have h0 := he ⟨0, by simp⟩ (by simp); dsimp only at h0
  rw [show (⟨if (0 : ℝ) = 0 then 1 else if (0 : ℝ) = 1 then 2 else if (0 : ℝ) = 2 then 3 else 0,
      by simp⟩ : ({0, 1, 2, 3} : Finset ℝ)) = ⟨1, by simp⟩ from Subtype.ext (by norm_num),
    orderIso_finset_self_eq e ⟨1, by simp⟩, orderIso_finset_self_eq e ⟨0, by simp⟩] at h0
  norm_num at h0
/-- Positive `[Nontrivial]` / $\mathbb{R}$ witness for `PaperLib.Dynamics.IsIntervalCycle`. -/
theorem exists_isIntervalCycle_real : ∃ (f : ℝ → ℝ) (P : Finset ℝ), IsIntervalCycle f P :=
  ⟨id, {0}, isIntervalCycle_singleton_iff.mpr (isFixedPt_id 0)⟩
/-- Negative `[Nontrivial]` / $\mathbb{R}$ witness for `PaperLib.Dynamics.IsIntervalCycle`. -/
theorem exists_not_isIntervalCycle_real : ∃ (f : ℝ → ℝ) (P : Finset ℝ), ¬ IsIntervalCycle f P :=
  ⟨id, {0, 1}, fun h ↦ by
    have hmp := h.minimalPeriod_eq (Finset.mem_insert_self 0 {1})
    rw [minimalPeriod_id, Finset.card_pair (by norm_num)] at hmp; omega⟩
/-- Positive `[Nontrivial]` / $\mathbb{R}$ witness for `PaperLib.Dynamics.SameCyclePattern`. -/
theorem exists_sameCyclePattern_real :
    ∃ (f : ℝ → ℝ) (P : Finset ℝ) (g : ℝ → ℝ) (Q : Finset ℝ), SameCyclePattern f P g Q :=
  ⟨id, {0}, id, {0}, (isIntervalCycle_singleton_iff.mpr (isFixedPt_id 0)).sameCyclePattern_self⟩
/-- Negative `[Nontrivial]` / $\mathbb{R}$ witness for `PaperLib.Dynamics.SameCyclePattern`. -/
theorem exists_not_sameCyclePattern_real :
    ∃ (f : ℝ → ℝ) (P : Finset ℝ) (g : ℝ → ℝ) (Q : Finset ℝ), ¬ SameCyclePattern f P g Q :=
  ⟨_, _, _, _, not_sameCyclePattern_fourCycles⟩
/-- Positive `[Nontrivial]` / $\mathbb{R}$ witness for `PaperLib.Dynamics.ForcesPattern`. -/
theorem exists_forcesPattern_real : ∃ (P : Finset ℝ) (f : ℝ → ℝ) (Q : Finset ℝ) (g : ℝ → ℝ),
    P.card = 3 ∧ Q.card = 2 ∧ ForcesPattern P f Q g :=
  ⟨{0, 1, 2}, _, {0, 1}, _, by norm_num, Finset.card_pair (by norm_num),
    forcesPattern_periodThree_periodTwo⟩
/-- Negative `[Nontrivial]` / $\mathbb{R}$ witness for `PaperLib.Dynamics.ForcesPattern`. -/
theorem exists_not_forcesPattern_real :
    ∃ (P : Finset ℝ) (f : ℝ → ℝ) (Q : Finset ℝ) (g : ℝ → ℝ), ¬ ForcesPattern P f Q g :=
  ⟨{0}, id, {0, 1}, fun x ↦ 1 - x, not_forcesPattern_fixedPt_periodTwo⟩

end ConcreteWitnesses

end PaperLib.Dynamics
