module

public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianNormalRulings
public import PaperLib.KnotTheory.Legendrian.ThurstonBennequinRuling.LegendrianFrontBennequin

import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingBennequin
import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingInvariance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Option.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Legendrian Maslov Potentials, Planar Reidemeister Invariance, and Graded Normal Rulings

Extends `LegendrianFrontDiagram`, `LegendrianReidemeisterMove`, `FrontMaslovPotential`,
`IsOrientedNormalRuling`, `IsMaslovGradedNormalRuling`, and `orientedRulingPolyCoeff`
(`PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin`) with:
- planar commutation plus Legendrian Reidemeister I/II/III equivalence
  (`LegendrianFrontPlanarEquiv`) and invariance of `(tb, rot)`,
- constructive `@[expose]` Maslov potential synthesis (`maslovPotential`) with soundness and the
  general Maslov rotation obstruction `FrontMaslovPotential.rotationNumber_eq_zero`, and
- computable Maslov-graded ruling enumeration (`maslovGradedRulings`), `2`-graded and `ℤ`-graded
  Laurent ruling polynomials (`twoGradedRulingPoly`, `zeroGradedRulingPoly`) with isotopy
  invariance, ruled Bennequin bounds, and a Chekanov-type pair separation witness under standard
  Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.IsLegendrianPlanarMove` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.LegendrianFrontPlanarEquiv`: planar commutation and
  Legendrian Reidemeister I/II/III equivalence on `LegendrianFrontDiagram`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.frontSlices`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.canonicalLeftMaslovLabels`, and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.maslovPotential`: constructive `FrontMaslovPotential`
  synthesis.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.maslovGradedRulings`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.twoGradedRulingPoly`, and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.zeroGradedRulingPoly`: Maslov-graded normal
  rulings and `2`-graded / `ℤ`-graded Fuchs–Rutherford ruling polynomials.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.legendrianFront_tbRotation_reidemeisterInv`:
  invariance of `thurstonBennequinNumber` and `rotationNumber` under
  `LegendrianFrontPlanarEquiv`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.maslovPotential_sound`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.FrontMaslovPotential.rotationNumber_eq_zero`, and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isEmpty_frontMaslovPotential_posStabilizedUnknot`:
  soundness of constructive Maslov potentials and the rotation obstruction on stabilized unknots.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.twoGradedRulingPoly_legendrianFrontIsotopic_inv`
  and `PaperLib.KnotTheory.ConcordanceUnknotLegend.twoGradedRulingPoly_eq_zero_of_rot_ne_zero`:
  isotopy invariance and rotation vanishing for `twoGradedRulingPoly`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.normalRuling_bennequinInequality_chekanovPair`:
  ruled Bennequin bounds, unknot/trefoil sharpness, and Chekanov pair separation.

## References

- Yu. Chekanov and P. Pushkar, *Combinatorics of fronts of Legendrian links and the Arnol'd
  4-conjectures*, Russian Math. Surveys **60** (2005), 95–149.
- D. Fuchs and T. Rutherford, *Generating families and Legendrian contact homology in the standard
  contact space*, J. Topol. **4** (2011), 190–226.
- J. B. Etnyre, *Legendrian and transversal knots*, in *Handbook of Knot Theory*, Elsevier, 2005,
  105–185.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open KnotTheory.LegendrianHyperbolicRandom

/-! ### Planar Commutation and Legendrian Reidemeister Invariance of `(tb, rot)` -/

/-- Base vertical index of a `FrontEvent`. -/
@[expose] def eventPos : FrontEvent → ℕ | .leftCusp p _ | .rightCusp p _ | .crossing p => p

/-- Number of incoming strands consumed by a `FrontEvent`. -/
@[expose] def eventInWidth : FrontEvent → ℕ | .leftCusp _ _ => 0 | _ => 2

/-- Number of outgoing strands produced by a `FrontEvent`. -/
@[expose] def eventOutWidth : FrontEvent → ℕ | .rightCusp _ _ => 0 | _ => 2

/-- Net change in strand count across a `FrontEvent`. -/
@[expose] def eventDelta : FrontEvent → ℤ
  | .leftCusp _ _ => 2 | .rightCusp _ _ => -2 | .crossing _ => 0

/-- Shift the vertical position of a `FrontEvent` by `Δ : ℤ`. -/
@[expose] def shiftEvent (e : FrontEvent) (Δ : ℤ) : FrontEvent := match e with
  | .leftCusp p u => .leftCusp (Int.toNat (p + Δ)) u
  | .rightCusp p u => .rightCusp (Int.toNat (p + Δ)) u
  | .crossing p => .crossing (Int.toNat (p + Δ))

/-- Elementary Legendrian front moves combining `LegendrianReidemeisterMove` (I, II, III) with
planar commutation of vertically disjoint events. -/
inductive IsLegendrianPlanarMove : LegendrianFrontDiagram → LegendrianFrontDiagram → Prop
  | rm {D₁ D₂ : LegendrianFrontDiagram} (h : LegendrianReidemeisterMove D₁ D₂) :
      IsLegendrianPlanarMove D₁ D₂
  | comm (D₁ D₂ : LegendrianFrontDiagram) (pre post : List FrontEvent) (e₁ e₂ : FrontEvent)
      (hdisj : eventPos e₁ + eventOutWidth e₁ ≤ eventPos e₂)
      (h1 : D₁.events = pre ++ e₁ :: e₂ :: post)
      (h2 : D₂.events = pre ++ shiftEvent e₂ (-eventDelta e₁) :: e₁ :: post) :
      IsLegendrianPlanarMove D₁ D₂

/-- Legendrian front equivalence relation generated by Reidemeister I/II/III moves and planar
commutation. -/
def LegendrianFrontPlanarEquiv : LegendrianFrontDiagram → LegendrianFrontDiagram → Prop :=
  Relation.EqvGen IsLegendrianPlanarMove

/-- Characterization of `LegendrianFrontPlanarEquiv`. -/
theorem legendrianFrontPlanarEquiv_iff (D₁ D₂ : LegendrianFrontDiagram) :
    LegendrianFrontPlanarEquiv D₁ D₂ ↔ Relation.EqvGen IsLegendrianPlanarMove D₁ D₂ := Iff.rfl

/-- Reflexivity of `LegendrianFrontPlanarEquiv`. -/
theorem LegendrianFrontPlanarEquiv.refl (D : LegendrianFrontDiagram) :
    LegendrianFrontPlanarEquiv D D :=
  Relation.EqvGen.refl D

/-- Symmetry of `LegendrianFrontPlanarEquiv`. -/
theorem LegendrianFrontPlanarEquiv.symm {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontPlanarEquiv D₁ D₂) : LegendrianFrontPlanarEquiv D₂ D₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `LegendrianFrontPlanarEquiv`. -/
theorem LegendrianFrontPlanarEquiv.trans {D₁ D₂ D₃ : LegendrianFrontDiagram}
    (h₁ : LegendrianFrontPlanarEquiv D₁ D₂) (h₂ : LegendrianFrontPlanarEquiv D₂ D₃) :
    LegendrianFrontPlanarEquiv D₁ D₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Inclusion of an elementary `LegendrianReidemeisterMove` into `LegendrianFrontPlanarEquiv`. -/
theorem LegendrianFrontPlanarEquiv.of_rm {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) : LegendrianFrontPlanarEquiv D₁ D₂ :=
  Relation.EqvGen.rel _ _ (.rm h)

/-- Inclusion of a planar commutation move into `LegendrianFrontPlanarEquiv`. -/
theorem LegendrianFrontPlanarEquiv.of_comm {D₁ D₂ : LegendrianFrontDiagram}
    (pre post : List FrontEvent) (e₁ e₂ : FrontEvent)
    (hdisj : eventPos e₁ + eventOutWidth e₁ ≤ eventPos e₂)
    (h1 : D₁.events = pre ++ e₁ :: e₂ :: post)
    (h2 : D₂.events = pre ++ shiftEvent e₂ (-eventDelta e₁) :: e₁ :: post) :
    LegendrianFrontPlanarEquiv D₁ D₂ :=
  Relation.EqvGen.rel _ _ (.comm D₁ D₂ pre post e₁ e₂ hdisj h1 h2)

/-- Every `LegendrianFrontIsotopic` equivalence embeds into `LegendrianFrontPlanarEquiv`. -/
theorem LegendrianFrontPlanarEquiv.of_isotopic {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) : LegendrianFrontPlanarEquiv D₁ D₂ := by
  induction h with
  | refl D => exact .refl D
  | step hrm _ ih => exact (LegendrianFrontPlanarEquiv.of_rm hrm).trans ih

/-- `LegendrianFrontPlanarEquiv` is an equivalence relation on `LegendrianFrontDiagram`. -/
theorem equivalence_legendrianFrontPlanarEquiv : Equivalence LegendrianFrontPlanarEquiv :=
  ⟨LegendrianFrontPlanarEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] private theorem shiftEvent_nat (e : FrontEvent) (n : ℕ) :
    shiftEvent e (n : ℤ) = match e with
      | .leftCusp p u => .leftCusp (p + n) u
      | .rightCusp p u => .rightCusp (p + n) u
      | .crossing p => .crossing (p + n) := by
  cases e <;> simp only [shiftEvent] <;> congr 1

private theorem shiftEvent_add (e : FrontEvent) (x y : ℤ) (hx : 0 ≤ (eventPos e : ℤ) + x) :
    shiftEvent (shiftEvent e x) y = shiftEvent e (x + y) := by
  cases e <;> simp only [shiftEvent, eventPos] at hx ⊢ <;> congr 1 <;> omega

private theorem eventOutWidth_sub_inWidth (e : FrontEvent) :
    (eventOutWidth e : ℤ) - eventInWidth e = eventDelta e := by cases e <;> rfl

private theorem getElem_frame {A w B : List FrontStrandDir} {i : ℕ} (hi : i < w.length)
    (h : i + A.length < (A ++ w ++ B).length) : (A ++ w ++ B)[i + A.length]'h = w[i]'hi := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  congr 1; omega

private theorem getElem_right {a b : List FrontStrandDir} {q : ℕ} (hq : q < b.length)
    (h : q + a.length < (a ++ b).length) : (a ++ b)[q + a.length]'h = b[q]'hq := by
  rw [List.getElem_append_right (by omega)]; congr 1; omega

private theorem stepFrontSlice_inWidth {s s' : List FrontStrandDir} {e : FrontEvent}
    (h : stepFrontSlice s e = some s') : eventPos e + eventInWidth e ≤ s.length := by
  cases e with
  | leftCusp p u => simpa [eventPos, eventInWidth] using step_leftCusp_le h
  | rightCusp p u => have := step_rightCusp_lt h; simp [eventPos, eventInWidth]; omega
  | crossing p => have := step_crossing_lt h; simp [eventPos, eventInWidth]; omega

private theorem stepFrontSlice_frame_opt {A w B : List FrontStrandDir} {e : FrontEvent}
    (hle : eventPos e + eventInWidth e ≤ w.length) :
    stepFrontSlice (A ++ w ++ B) (shiftEvent e A.length) =
      (stepFrontSlice w e).map (fun w' ↦ A ++ w' ++ B) := by
  have htake : ∀ k ≤ w.length, (A ++ w ++ B).take (k + A.length) = A ++ w.take k := fun k hk ↦ by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel,
      List.take_append_of_le_length hk]
  have hdrop : ∀ k ≤ w.length, (A ++ w ++ B).drop (k + A.length) = w.drop k ++ B := fun k hk ↦ by
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel,
      List.nil_append, List.drop_append_of_le_length hk]
  cases e with
  | leftCusp p u =>
      simp only [eventPos, eventInWidth] at hle
      simp only [shiftEvent_nat, stepFrontSlice_leftCusp, show p ≤ w.length by omega,
        show p + A.length ≤ (A ++ w ++ B).length by simp; omega, ↓reduceIte, Option.map_some]
      rw [htake p (by omega), hdrop p (by omega)]
      simp only [List.append_assoc]
  | rightCusp p u =>
      simp only [eventPos, eventInWidth] at hle; have hl : p + 1 < w.length := by omega
      have h0 := getElem_frame (A := A) (B := B) (by omega : p < w.length) (by simp; omega)
      have h1 : (A ++ w ++ B)[p + A.length + 1]'(by simp; omega) = w[p + 1]'hl := by
        convert getElem_frame (A := A) (B := B) hl (by simp; omega) using 2; omega
      simp only [shiftEvent_nat, stepFrontSlice_rightCusp,
        List.getElem?_eq_getElem (by omega : p < w.length),
        List.getElem?_eq_getElem hl,
        List.getElem?_eq_getElem (by simp; omega : p + A.length < (A ++ w ++ B).length),
        List.getElem?_eq_getElem (by simp; omega : p + A.length + 1 < (A ++ w ++ B).length),
        h0, h1]
      split_ifs
      · rw [htake p (by omega), show p + A.length + 2 = p + 2 + A.length by omega,
          hdrop (p + 2) hle]; simp only [Option.map_some, List.append_assoc]
      · rfl
  | crossing p =>
      simp only [eventPos, eventInWidth] at hle; have hl : p + 1 < w.length := by omega
      have h0 := getElem_frame (A := A) (B := B) (by omega : p < w.length) (by simp; omega)
      have h1 : (A ++ w ++ B)[p + A.length + 1]'(by simp; omega) = w[p + 1]'hl := by
        convert getElem_frame (A := A) (B := B) hl (by simp; omega) using 2; omega
      simp only [shiftEvent_nat, stepFrontSlice_crossing,
        List.getElem?_eq_getElem (by omega : p < w.length),
        List.getElem?_eq_getElem hl,
        List.getElem?_eq_getElem (by simp; omega : p + A.length < (A ++ w ++ B).length),
        List.getElem?_eq_getElem (by simp; omega : p + A.length + 1 < (A ++ w ++ B).length),
        h0, h1, Option.map_some]
      rw [htake p (by omega), show p + A.length + 2 = p + 2 + A.length by omega,
        hdrop (p + 2) hle]
      simp only [List.append_assoc]

private theorem stepFrontSlice_split_left {s s' : List FrontStrandDir} {e : FrontEvent}
    (h : stepFrontSlice s e = some s') : ∃ a', eventPos e + eventInWidth e ≤ s.length ∧
      stepFrontSlice (s.take (eventPos e + eventInWidth e)) e = some a' ∧
      a'.length = eventPos e + eventOutWidth e ∧
        s' = a' ++ s.drop (eventPos e + eventInWidth e) := by
  cases e with
  | leftCusp p u =>
      simp only [stepFrontSlice_leftCusp] at h; split_ifs at h with hp; obtain ⟨rfl⟩ := h
      refine ⟨s.take p ++ frontLeftPair u, hp, ?_, by simp [eventPos, eventOutWidth,
        List.length_take_of_le hp], by simp [eventPos, eventInWidth, List.append_assoc]⟩
      rw [stepFrontSlice_leftCusp]
      simp [eventPos, eventInWidth, List.length_take_of_le hp]
  | rightCusp p u =>
      obtain ⟨hl, _, _, hlen', _⟩ := stepFrontSlice_rightCusp_props h
      have h' := h; simp only [stepFrontSlice_rightCusp,
        List.getElem?_eq_getElem (Nat.lt_of_succ_lt hl), List.getElem?_eq_getElem hl] at h'
      split_ifs at h' with hpair; obtain ⟨rfl⟩ := h'
      have hlen : (s.take (p + 2)).length = p + 2 := List.length_take_of_le hl
      have ht : (s.take (p + 2)).take p = s.take p := by rw [List.take_take]; congr 1; omega
      refine ⟨s.take p, hl, ?_, by simp [eventPos, eventOutWidth,
        List.length_take_of_le (by omega : p ≤ s.length)], by simp [eventPos, eventInWidth]⟩
      simp only [eventPos, eventInWidth, stepFrontSlice_rightCusp,
        List.getElem?_eq_getElem (by omega : p < (s.take (p + 2)).length),
        List.getElem?_eq_getElem (by omega : p + 1 < (s.take (p + 2)).length),
        List.getElem_take, hpair, ↓reduceIte]
      simp [ht]
  | crossing p =>
      have hp := stepFrontSlice_crossing_props h
      have h' := h; simp only [stepFrontSlice_crossing,
        List.getElem?_eq_getElem (Nat.lt_of_succ_lt hp.1), List.getElem?_eq_getElem hp.1] at h'
      have hs'_eq : s' = s.take p ++ [s[p + 1]'hp.1, s[p]'(Nat.lt_of_succ_lt hp.1)] ++
          s.drop (p + 2) := by
        simpa [List.append_assoc] using (Option.some.inj h').symm
      have hlen : (s.take (p + 2)).length = p + 2 := List.length_take_of_le hp.1
      have ht : (s.take (p + 2)).take p = s.take p := by rw [List.take_take]; congr 1; omega
      refine ⟨s.take p ++ [s[p + 1]'hp.1, s[p]'(Nat.lt_of_succ_lt hp.1)], hp.1, ?_, by
        simp [eventPos, eventOutWidth, List.length_take_of_le (by omega : p ≤ s.length)],
        by simp [eventPos, eventInWidth, hs'_eq]⟩
      simp only [eventPos, eventInWidth, stepFrontSlice_crossing,
        List.getElem?_eq_getElem (by omega : p < (s.take (p + 2)).length),
        List.getElem?_eq_getElem (by omega : p + 1 < (s.take (p + 2)).length),
        List.getElem_take]
      simp [ht]

private theorem stepFrontSlice_split_right {a b s'' : List FrontStrandDir} {e : FrontEvent}
    (hle : a.length ≤ eventPos e) (h : stepFrontSlice (a ++ b) e = some s'') :
    ∃ e₀ b', e = shiftEvent e₀ a.length ∧ stepFrontSlice b e₀ = some b' ∧ s'' = a ++ b' := by
  have heq : ∃ e₀, e = shiftEvent e₀ a.length := by
    cases e with
    | leftCusp p u => exact ⟨.leftCusp (p - a.length) u, by
        simp [shiftEvent_nat, eventPos] at hle ⊢; omega⟩
    | rightCusp p u => exact ⟨.rightCusp (p - a.length) u, by
        simp [shiftEvent_nat, eventPos] at hle ⊢; omega⟩
    | crossing p => exact ⟨.crossing (p - a.length), by
        simp [shiftEvent_nat, eventPos] at hle ⊢; omega⟩
  rcases heq with ⟨e₀, rfl⟩; have hle' := stepFrontSlice_inWidth h
  have hbw : eventPos e₀ + eventInWidth e₀ ≤ b.length := by
    cases e₀ <;> simp [shiftEvent_nat, eventPos, eventInWidth] at hle' ⊢ <;> omega
  have hf := stepFrontSlice_frame_opt (A := a) (w := b) (B := []) hbw
  rw [List.append_nil, h] at hf
  cases hb : stepFrontSlice b e₀ with
  | none => simp [hb] at hf
  | some b' =>
      simp only [hb, Option.map_some, List.append_nil, Option.some.injEq] at hf
      exact ⟨e₀, b', rfl, hb, hf⟩

private def writheStep (s : List FrontStrandDir) : FrontEvent → ℤ
  | .crossing p => match s[p]?, s[p + 1]? with
      | some a, some b => frontCrossingSign a b | _, _ => 0
  | _ => 0

private theorem frontWritheAux_cons {s s' : List FrontStrandDir} {e : FrontEvent}
    {es : List FrontEvent} (h : stepFrontSlice s e = some s') :
    frontWritheAux s (e :: es) = writheStep s e + frontWritheAux s' es := by
  cases e with
  | leftCusp _ _ => simp [frontWritheAux_cons_leftCusp, h, writheStep]
  | rightCusp _ _ => simp [frontWritheAux_cons_rightCusp, h, writheStep]
  | crossing _ => rw [frontWritheAux_cons_crossing, h]; rfl

private theorem writheStep_eq_shift {s₁ s₂ : List FrontStrandDir} {e : FrontEvent} {Δ : ℕ}
    (h1 : eventPos e + Δ + eventInWidth e ≤ s₁.length)
    (h2 : eventPos e + eventInWidth e ≤ s₂.length)
    (heq : ∀ j (hj : j < eventInWidth e),
      s₁[eventPos e + Δ + j]'(by omega) = s₂[eventPos e + j]'(by omega)) :
    writheStep s₁ (shiftEvent e Δ) = writheStep s₂ e := by
  cases e with | leftCusp _ _ | rightCusp _ _ => rfl | crossing p =>
    simp only [eventPos, eventInWidth] at h1 h2 heq
    have e0 : s₁[p + Δ]'(by omega) = s₂[p]'(by omega) := by simpa using heq 0 (by omega)
    have e1 : s₁[p + Δ + 1]'(by omega) = s₂[p + 1]'(by omega) := heq 1 (by omega)
    simp only [shiftEvent_nat, writheStep,
      List.getElem?_eq_getElem (by omega : p + Δ < s₁.length),
      List.getElem?_eq_getElem (by omega : p + Δ + 1 < s₁.length),
      List.getElem?_eq_getElem (by omega : p < s₂.length),
      List.getElem?_eq_getElem (by omega : p + 1 < s₂.length), e0, e1]

private theorem stepFrontSlice_comm_disjoint {s s'' : List FrontStrandDir} {e₁ e₂ : FrontEvent}
    (hdisj : eventPos e₁ + eventOutWidth e₁ ≤ eventPos e₂)
    (h12 : runFrontEvents s [e₁, e₂] = some s'') :
    runFrontEvents s [shiftEvent e₂ (-eventDelta e₁), e₁] = some s'' ∧
      frontWritheAux s [e₁, e₂] =
        frontWritheAux s [shiftEvent e₂ (-eventDelta e₁), e₁] := by
  simp only [runFrontEvents_cons, runFrontEvents_nil] at h12
  cases hs1 : stepFrontSlice s e₁ with | none => simp [hs1] at h12 | some s' =>
    simp only [hs1, Option.bind_some] at h12
    obtain ⟨a', ha_le, ha_step, ha'_len, rfl⟩ := stepFrontSlice_split_left hs1
    set a := s.take (eventPos e₁ + eventInWidth e₁)
    set b := s.drop (eventPos e₁ + eventInWidth e₁)
    have ha_len : a.length = eventPos e₁ + eventInWidth e₁ := List.length_take_of_le ha_le
    have hs_eq : a ++ b = s := List.take_append_drop _ s
    cases hs2 : stepFrontSlice (a' ++ b) e₂ with | none => simp [hs2] at h12 | some s₂ =>
      simp only [hs2, Option.bind_some, Option.some.injEq] at h12; subst h12
      obtain ⟨e₀, b', he2_eq, hb_step, rfl⟩ := stepFrontSlice_split_right (by omega) hs2
      have hsh : shiftEvent e₂ (-eventDelta e₁) = shiftEvent e₀ a.length := by
        rw [he2_eq, shiftEvent_add _ _ _ (by omega), ha'_len, ha_len]
        congr 1; have := eventOutWidth_sub_inWidth e₁; omega
      have hs0 : shiftEvent e₁ (0 : ℕ) = e₁ := by cases e₁ <;> simp [shiftEvent]
      have hs_r : stepFrontSlice s (shiftEvent e₂ (-eventDelta e₁)) = some (a ++ b') := by
        rw [hsh, ← hs_eq]
        simpa [hb_step] using stepFrontSlice_frame_opt (A := a) (w := b) (B := [])
          (stepFrontSlice_inWidth hb_step)
      have hs_l : stepFrontSlice (a ++ b') e₁ = some (a' ++ b') := by
        have := stepFrontSlice_frame_opt (A := []) (w := a) (B := b')
          (by omega : eventPos e₁ + eventInWidth e₁ ≤ a.length)
        rw [List.length_nil, hs0, List.nil_append] at this; simpa [ha_step] using this
      refine ⟨by simp [runFrontEvents_cons, hs_r, hs_l], ?_⟩
      rw [frontWritheAux_cons hs1, frontWritheAux_cons hs2, frontWritheAux_cons hs_r,
        frontWritheAux_cons hs_l]
      have hw1 : writheStep s e₁ = writheStep (a ++ b') e₁ := by
        have h0 := writheStep_eq_shift (e := e₁) (Δ := 0) (s₁ := a ++ b') (s₂ := a ++ b)
          (by simp [ha_len]) (by simp [ha_len]) fun j hj ↦ by
            simp only [add_zero]; rw [List.getElem_append_left (by simp [ha_len]; omega),
              List.getElem_append_left (by simp [ha_len]; omega)]
        rw [hs0] at h0; rw [← hs_eq]; exact h0.symm
      have hbw := stepFrontSlice_inWidth hb_step
      have hw2 : writheStep (a' ++ b) e₂ = writheStep s (shiftEvent e₂ (-eventDelta e₁)) := by
        rw [hsh, he2_eq, ← hs_eq]
        have hL := writheStep_eq_shift (e := e₀) (Δ := a'.length) (s₁ := a' ++ b) (s₂ := b)
          (by simp; omega) hbw fun j hj ↦ by
            convert getElem_right (a := a') (by omega : eventPos e₀ + j < b.length)
              (by simp; omega) using 2; omega
        have hR := writheStep_eq_shift (e := e₀) (Δ := a.length) (s₁ := a ++ b) (s₂ := b)
          (by simp; omega) hbw fun j hj ↦ by
            convert getElem_right (a := a) (by omega : eventPos e₀ + j < b.length)
              (by simp; omega) using 2; omega
        exact hL.trans hR.symm
      rw [hw1, hw2]; simp only [frontWritheAux_nil]; ring

private theorem frontRightCuspCountList_shiftEvent (e : FrontEvent) (Δ : ℤ) :
    frontRightCuspCountList [shiftEvent e Δ] = frontRightCuspCountList [e] := by
  cases e <;> rfl

private theorem frontDownCuspCountList_shiftEvent (e : FrontEvent) (Δ : ℤ) :
    frontDownCuspCountList [shiftEvent e Δ] = frontDownCuspCountList [e] := by
  cases e with
  | leftCusp _ u | rightCusp _ u => cases u <;> rfl
  | crossing _ => rfl

private theorem tb_rot_planarMove {D₁ D₂ : LegendrianFrontDiagram}
    (hm : IsLegendrianPlanarMove D₁ D₂) :
    thurstonBennequinNumber D₁ = thurstonBennequinNumber D₂ ∧
      rotationNumber D₁ = rotationNumber D₂ := by
  cases hm with
  | rm h => exact tb_rot_legendrianReidemeister_inv h
  | comm pre post e₁ e₂ hdisj h1 h2 =>
      have h1' : D₁.events = pre ++ ([e₁, e₂] ++ post) := by simpa [List.append_assoc] using h1
      have h2' : D₂.events = pre ++ ([shiftEvent e₂ (-eventDelta e₁), e₁] ++ post) := by
        simpa [List.append_assoc] using h2
      obtain ⟨s₀, hp, h12p⟩ := runFrontEvents_prefix_isSome (h1' ▸ D₁.valid)
      obtain ⟨s₁, h12, _⟩ := runFrontEvents_prefix_isSome h12p
      obtain ⟨hm2, hwr⟩ := stepFrontSlice_comm_disjoint hdisj h12
      have hfw : frontWrithe D₁ = frontWrithe D₂ := by
        rw [frontWrithe_def, h1', frontWritheAux_append hp, frontWritheAux_append h12,
          frontWrithe_def, h2', frontWritheAux_append hp, frontWritheAux_append hm2, hwr]
      have hrc : frontRightCuspCount D₁ = frontRightCuspCount D₂ := by
        rw [frontRightCuspCount_def, h1', frontRightCuspCount_def, h2']
        simp only [frontRightCuspCountList_append]
        rw [show [e₁, e₂] = [e₁] ++ [e₂] by rfl,
          show [shiftEvent e₂ (-eventDelta e₁), e₁] =
            [shiftEvent e₂ (-eventDelta e₁)] ++ [e₁] by rfl,
          frontRightCuspCountList_append, frontRightCuspCountList_append,
          frontRightCuspCountList_shiftEvent]
        omega
      have hdc : frontDownCuspCount D₁ = frontDownCuspCount D₂ := by
        rw [frontDownCuspCount_def, h1', frontDownCuspCount_def, h2']
        simp only [frontDownCuspCountList_append]
        rw [show [e₁, e₂] = [e₁] ++ [e₂] by rfl,
          show [shiftEvent e₂ (-eventDelta e₁), e₁] =
            [shiftEvent e₂ (-eventDelta e₁)] ++ [e₁] by rfl,
          frontDownCuspCountList_append, frontDownCuspCountList_append,
          frontDownCuspCountList_shiftEvent]
        omega
      rw [thurstonBennequinNumber_def, thurstonBennequinNumber_def,
        rotationNumber_eq_down_sub_right, rotationNumber_eq_down_sub_right, hfw, hrc, hdc]
      exact ⟨rfl, rfl⟩

/-- **Legendrian Reidemeister invariance of `(tb, rot)`**: planar commutation and Legendrian
Reidemeister I/II/III equivalence preserves both `thurstonBennequinNumber` and `rotationNumber`. -/
theorem legendrianFront_tbRotation_reidemeisterInv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontPlanarEquiv D₁ D₂) :
    thurstonBennequinNumber D₁ = thurstonBennequinNumber D₂ ∧
      rotationNumber D₁ = rotationNumber D₂ := by
  induction h with
  | rel _ _ hm => exact tb_rot_planarMove hm
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

/-! ### Constructive `FrontMaslovPotential` Synthesis and Rotation Obstruction -/

/-- Sequence of strand-direction slices computed constructively via `stepFrontSlice`. -/
@[expose] def frontSlicesAux : List FrontStrandDir → List FrontEvent → List (List FrontStrandDir)
  | s, [] => [s]
  | s, e :: es => s :: match stepFrontSlice s e with
      | some s' => frontSlicesAux s' es | none => []

/-- List of vertical strand slices `0, …, D.events.length` for a `LegendrianFrontDiagram`. -/
@[expose] def frontSlices (D : LegendrianFrontDiagram) : List (List FrontStrandDir) :=
  frontSlicesAux [] D.events

/-- Total number of strand slice points summed across all vertical slices. -/
@[expose] def sliceCountAux (slices : List (List FrontStrandDir)) : ℕ :=
  (slices.map List.length).sum

/-- Orientation of strand port `(k, i)` in `slices`. -/
@[expose] def portDir (slices : List (List FrontStrandDir)) (v : ℕ × ℕ) :
    Option FrontStrandDir :=
  (slices[v.1]?.getD [])[v.2]?

/-- Oriented strand traversal step `(v ↦ nextPort)` together with its Maslov jump `Δμ ∈ {0, ±1}`.
-/
@[expose] def stepPortDelta (slices : List (List FrontStrandDir)) (events : List FrontEvent)
    (v : ℕ × ℕ) : Option ((ℕ × ℕ) × ℤ) :=
  match portDir slices v with
  | some .right => match events[v.1]? with
      | some (.leftCusp p _) => some ((v.1 + 1, if v.2 < p then v.2 else v.2 + 2), 0)
      | some (.crossing p) =>
          some ((v.1 + 1, if v.2 = p then p + 1 else if v.2 = p + 1 then p else v.2), 0)
      | some (.rightCusp p u) =>
          if v.2 = p then some ((v.1, p + 1), if u then 1 else -1)
          else if v.2 = p + 1 then some ((v.1, p), if u then 1 else -1)
          else some ((v.1 + 1, if v.2 < p then v.2 else v.2 - 2), 0)
      | none => none
  | some .left => if v.1 = 0 then none else match events[v.1 - 1]? with
      | some (.rightCusp p _) => some ((v.1 - 1, if v.2 < p then v.2 else v.2 + 2), 0)
      | some (.crossing p) =>
          some ((v.1 - 1, if v.2 = p then p + 1 else if v.2 = p + 1 then p else v.2), 0)
      | some (.leftCusp p u) =>
          if v.2 = p then some ((v.1, p + 1), if u then 1 else -1)
          else if v.2 = p + 1 then some ((v.1, p), if u then 1 else -1)
          else some ((v.1 - 1, if v.2 < p then v.2 else v.2 - 2), 0)
      | none => none
  | none => none

/-- Lexicographic order on slice ports `(k, i)`. -/
@[expose] def portLtBool (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Bounded search for the lexicographically minimal port along the orbit of `stepPortDelta`. -/
@[expose] def orbitMinPort (slices : List (List FrontStrandDir)) (events : List FrontEvent) :
    ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, best => best
  | n + 1, cur, best => match stepPortDelta slices events cur with
      | some (nxt, _) =>
          orbitMinPort slices events n nxt (if portLtBool cur best then cur else best)
      | none => best

/-- Bounded Maslov accumulator from `cur` along `stepPortDelta` until reaching `target`. -/
@[expose] def maslovAccumPort (slices : List (List FrontStrandDir)) (events : List FrontEvent)
    (target : ℕ × ℕ) : ℕ → ℕ × ℕ → ℤ → ℤ
  | 0, _, acc => acc
  | n + 1, cur, acc => if cur == target then acc else match stepPortDelta slices events cur with
      | some (nxt, δ) => maslovAccumPort slices events target n nxt (acc + δ)
      | none => acc

/-- Canonical `ℤ`-valued Maslov potential assigned to slice port `v = (k, i)` (initializing
`.right` orbit minima at `0` and `.left` orbit minima at `1`). -/
@[expose] def canonicalPortMaslov (D : LegendrianFrontDiagram) (v : ℕ × ℕ) : ℤ :=
  let slices := frontSlices D
  let n := sliceCountAux slices
  let base := orbitMinPort slices D.events n v v
  let baseVal : ℤ := match portDir slices base with
    | some .right => 0 | some .left => 1 | none => 0
  maslovAccumPort slices D.events v n base baseVal

/-- Helper extracting lower-strand canonical Maslov labels across left cusps starting at slice `k`.
-/
@[expose] def canonicalLeftMaslovLabelsAux (D : LegendrianFrontDiagram) (k : ℕ) :
    List FrontEvent → List ℤ
  | [] => []
  | .leftCusp p _ :: es =>
      canonicalPortMaslov D (k + 1, p) :: canonicalLeftMaslovLabelsAux D (k + 1) es
  | _ :: es => canonicalLeftMaslovLabelsAux D (k + 1) es

/-- Canonical lower-strand Maslov label list for all left cusps of `D`, left to right. -/
@[expose] def canonicalLeftMaslovLabels (D : LegendrianFrontDiagram) : List ℤ :=
  canonicalLeftMaslovLabelsAux D 0 D.events

/-- Constructive synthesis of a `FrontMaslovPotential D`, returning `none` when a component has
non-zero rotation obstruction. -/
@[expose] def maslovPotential (D : LegendrianFrontDiagram) : Option (FrontMaslovPotential D) :=
  let labels := canonicalLeftMaslovLabels D
  if h : runMaslov [] [] D.events labels = some [] then some ⟨labels, h⟩ else none

/-- Soundness of `maslovPotential`: any `some μ` output uses `canonicalLeftMaslovLabels D` and
satisfies `runMaslov [] [] D.events μ.leftLabels = some []`. -/
theorem maslovPotential_sound {D : LegendrianFrontDiagram} {μ : FrontMaslovPotential D}
    (h : maslovPotential D = some μ) :
    μ.leftLabels = canonicalLeftMaslovLabels D ∧
      runMaslov [] [] D.events μ.leftLabels = some [] := by
  dsimp only [maslovPotential] at h; split_ifs at h with hv; obtain ⟨rfl⟩ := h; exact ⟨rfl, hv⟩

/-- Characterization of when `maslovPotential` succeeds (`isSome`). -/
theorem isSome_maslovPotential_iff (D : LegendrianFrontDiagram) :
    (maslovPotential D).isSome ↔ runMaslov [] [] D.events (canonicalLeftMaslovLabels D) = some [] :=
  by dsimp only [maslovPotential]; split_ifs with hv <;> simp [hv]

/-- Characterization of when `maslovPotential` returns `none`. -/
theorem maslovPotential_eq_none_iff (D : LegendrianFrontDiagram) :
    maslovPotential D = none ↔ runMaslov [] [] D.events (canonicalLeftMaslovLabels D) ≠ some [] :=
  by dsimp only [maslovPotential]; split_ifs with hv <;> simp [hv]

private def signedMaslovSum : List FrontStrandDir → List ℤ → ℤ
  | [], _ | _, [] => 0
  | d :: ds, m :: ms => (match d with | .right => m | .left => -m) + signedMaslovSum ds ms

private theorem signedMaslovSum_append {s₁ s₂ : List FrontStrandDir} {μ₁ μ₂ : List ℤ}
    (h : s₁.length = μ₁.length) :
    signedMaslovSum (s₁ ++ s₂) (μ₁ ++ μ₂) = signedMaslovSum s₁ μ₁ + signedMaslovSum s₂ μ₂ := by
  induction s₁ generalizing μ₁ with
  | nil => cases μ₁ with | nil => simp [signedMaslovSum] | cons => simp at h
  | cons d ds ih => cases μ₁ with | nil => simp at h | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, signedMaslovSum, ih h, add_assoc]

private theorem signedMaslovSum_insert2 {s : List FrontStrandDir} {μ : List ℤ}
    (hlen : s.length = μ.length) {pos : ℕ} (hp : pos ≤ s.length) (u : Bool) (m : ℤ) :
    signedMaslovSum (s.take pos ++ frontLeftPair u ++ s.drop pos)
      (μ.take pos ++ [m, m + 1] ++ μ.drop pos) =
      signedMaslovSum s μ + if u then 1 else -1 := by
  have htake : (s.take pos).length = (μ.take pos).length := by
    simp [List.length_take_of_le hp, List.length_take_of_le (hlen ▸ hp)]
  rw [List.append_assoc, List.append_assoc, signedMaslovSum_append htake,
    signedMaslovSum_append (by simp [frontLeftPair_length]),
    show signedMaslovSum s μ =
      signedMaslovSum (s.take pos) (μ.take pos) + signedMaslovSum (s.drop pos) (μ.drop pos) by
      conv_lhs => rw [← List.take_append_drop pos s, ← List.take_append_drop pos μ]
      exact signedMaslovSum_append htake]
  cases u <;> simp [signedMaslovSum, frontLeftPair_true, frontLeftPair_false] <;> ring

private theorem list_split2_at {α : Type*} (L : List α) {p : ℕ} (hp : p + 1 < L.length) :
    L = L.take p ++ [L[p]'(Nat.lt_of_succ_lt hp), L[p + 1]'hp] ++ L.drop (p + 2) := by
  have h := (List.take_append_drop (p + 2) L).symm
  have ht : ∀ m (hm : m < L.length), L.take (m + 1) = L.take m ++ [L[m]] := fun m hm ↦ by
    rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some]
  rw [ht _ hp, ht _ (Nat.lt_of_succ_lt hp)] at h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

private theorem signedMaslovSum_remove2 {s : List FrontStrandDir} {μ : List ℤ}
    (hlen : s.length = μ.length) {pos : ℕ} (hp : pos + 1 < s.length) {u : Bool} {a b : ℤ}
    (hpair : [s[pos]'(Nat.lt_of_succ_lt hp), s[pos + 1]'hp] = frontRightPair u)
    (ha : μ[pos]'(hlen ▸ Nat.lt_of_succ_lt hp) = a) (hb : μ[pos + 1]'(hlen ▸ hp) = b)
    (hba : b = a + 1) :
    signedMaslovSum (s.take pos ++ s.drop (pos + 2)) (μ.take pos ++ μ.drop (pos + 2)) =
      signedMaslovSum s μ + if u then 1 else -1 := by
  have htake : (s.take pos).length = (μ.take pos).length := by
    simp [List.length_take_of_le (by omega : pos ≤ s.length),
      List.length_take_of_le (by omega : pos ≤ μ.length)]
  have hs_sp :
      s = s.take pos ++ [s[pos]'(Nat.lt_of_succ_lt hp), s[pos + 1]'hp] ++ s.drop (pos + 2) :=
    list_split2_at s hp
  have hμ_sp : μ = μ.take pos ++ [a, b] ++ μ.drop (pos + 2) := by
    rw [← ha, ← hb]; exact list_split2_at μ (hlen ▸ hp)
  conv_rhs => rw [hs_sp, hμ_sp, List.append_assoc, List.append_assoc]
  rw [signedMaslovSum_append htake, signedMaslovSum_append htake, signedMaslovSum_append (by simp),
    hpair, hba]
  cases u <;> simp [signedMaslovSum, frontRightPair_true, frontRightPair_false] <;> ring

private theorem signedMaslovSum_swap2 {s : List FrontStrandDir} {μ : List ℤ}
    (hlen : s.length = μ.length) {pos : ℕ} (hp : pos + 1 < s.length)
    {d₀ d₁ : FrontStrandDir} {a b : ℤ}
    (hd₀ : s[pos]'(Nat.lt_of_succ_lt hp) = d₀) (hd₁ : s[pos + 1]'hp = d₁)
    (ha : μ[pos]'(hlen ▸ Nat.lt_of_succ_lt hp) = a) (hb : μ[pos + 1]'(hlen ▸ hp) = b) :
    signedMaslovSum (s.take pos ++ [d₁, d₀] ++ s.drop (pos + 2))
      (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) = signedMaslovSum s μ := by
  have htake : (s.take pos).length = (μ.take pos).length := by
    simp [List.length_take_of_le (by omega : pos ≤ s.length),
      List.length_take_of_le (by omega : pos ≤ μ.length)]
  have hs_sp : s = s.take pos ++ [d₀, d₁] ++ s.drop (pos + 2) := by
    rw [← hd₀, ← hd₁]; exact list_split2_at s hp
  have hμ_sp : μ = μ.take pos ++ [a, b] ++ μ.drop (pos + 2) := by
    rw [← ha, ← hb]; exact list_split2_at μ (hlen ▸ hp)
  conv_rhs => rw [hs_sp, hμ_sp]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    signedMaslovSum_append htake, signedMaslovSum_append (by simp),
    signedMaslovSum_append htake, signedMaslovSum_append (by simp)]
  cases d₀ <;> cases d₁ <;> simp [signedMaslovSum] <;> ring

private theorem runMaslov_nil_nil (s : List FrontStrandDir) (μ : List ℤ) :
    runMaslov s μ [] [] = some μ := rfl

private theorem runMaslov_nil_cons (s : List FrontStrandDir) (μ : List ℤ) (m : ℤ) (ms : List ℤ) :
    runMaslov s μ [] (m :: ms) = none := rfl

private theorem runMaslov_leftCusp_nil (s : List FrontStrandDir) (μ : List ℤ) (pos : ℕ) (u : Bool)
    (es : List FrontEvent) :
    runMaslov s μ (.leftCusp pos u :: es) [] = none := rfl

private theorem runMaslov_leftCusp_cons (s : List FrontStrandDir) (μ : List ℤ) (pos : ℕ)
    (u : Bool) (es : List FrontEvent) (m : ℤ) (ms : List ℤ) :
    runMaslov s μ (.leftCusp pos u :: es) (m :: ms) =
      if m % 2 = (if u then 1 else 0) then
        match stepFrontSlice s (.leftCusp pos u) with
        | some s' => runMaslov s' (μ.take pos ++ [m, m + 1] ++ μ.drop pos) es ms
        | none => none
      else none := rfl

private theorem runMaslov_rightCusp (s : List FrontStrandDir) (μ : List ℤ) (pos : ℕ) (u : Bool)
    (es : List FrontEvent) (ms : List ℤ) :
    runMaslov s μ (.rightCusp pos u :: es) ms =
      match stepFrontSlice s (.rightCusp pos u), μ[pos]?, μ[pos + 1]? with
      | some s', some a, some b =>
          if b = a + 1 then runMaslov s' (μ.take pos ++ μ.drop (pos + 2)) es ms else none
      | _, _, _ => none := rfl

private theorem runMaslov_crossing (s : List FrontStrandDir) (μ : List ℤ) (pos : ℕ)
    (es : List FrontEvent) (ms : List ℤ) :
    runMaslov s μ (.crossing pos :: es) ms =
      match stepFrontSlice s (.crossing pos), μ[pos]?, μ[pos + 1]? with
      | some s', some a, some b =>
          runMaslov s' (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) es ms
      | _, _, _ => none := rfl

private theorem runMaslov_signedMaslovSum :
    ∀ {es : List FrontEvent} {s : List FrontStrandDir} {μ : List ℤ} {ms : List ℤ},
      s.length = μ.length → runMaslov s μ es ms = some [] →
      -signedMaslovSum s μ = (frontUpCuspCountList es : ℤ) - (frontDownCuspCountList es : ℤ)
  | [], s, _, [], hlen, h => by
      rw [runMaslov_nil_nil, Option.some.injEq] at h; subst h
      rw [show s = [] from List.eq_nil_of_length_eq_zero hlen]; simp [signedMaslovSum]
  | [], _, _, _ :: _, _, h => by rw [runMaslov_nil_cons] at h; cases h
  | .leftCusp _ _ :: _, _, _, [], _, h => by rw [runMaslov_leftCusp_nil] at h; cases h
  | .leftCusp pos u :: es, s, μ, m :: ms, hlen, h => by
      rw [runMaslov_leftCusp_cons] at h
      by_cases hm : m % 2 = if u then 1 else 0
      · simp only [hm, ↓reduceIte] at h
        cases hs : stepFrontSlice s (.leftCusp pos u) with
        | none => simp [hs] at h
        | some s' =>
            simp only [hs] at h
            have q := stepFrontSlice_leftCusp_props hs
            have hs'_eq : s' = s.take pos ++ frontLeftPair u ++ s.drop pos := by
              rw [stepFrontSlice_leftCusp] at hs
              simp only [q.1, ↓reduceIte, Option.some.injEq] at hs
              simpa [List.append_assoc] using hs.symm
            have hlen' : s'.length = (μ.take pos ++ [m, m + 1] ++ μ.drop pos).length := by
              rw [q.2.1, hlen]
              simp only [List.length_append, List.length_take_of_le (by omega : pos ≤ μ.length),
                List.length_cons, List.length_nil, List.length_drop]
              omega
            have ih := runMaslov_signedMaslovSum hlen' h
            rw [hs'_eq, signedMaslovSum_insert2 hlen q.1 u m] at ih
            rw [frontUpCuspCountList_cons_leftCusp, frontDownCuspCountList_cons]
            cases u <;> simp at ih ⊢ <;> omega
      · simp only [hm, ↓reduceIte] at h; cases h
  | .rightCusp pos u :: es, s, μ, ms, hlen, h => by
      rw [runMaslov_rightCusp] at h
      cases hs : stepFrontSlice s (.rightCusp pos u) <;>
        cases ha : μ[pos]? <;> cases hb : μ[pos + 1]? <;>
        simp only [hs, ha, hb] at h <;> try cases h
      rename_i s' a b; split_ifs at h with hba
      have hl : pos + 1 < s.length := step_rightCusp_lt hs
      have hs' := hs; rw [stepFrontSlice_rightCusp] at hs'
      have hs0 := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hl)
      have hs1 := List.getElem?_eq_getElem hl
      rw [hs0, hs1] at hs'; dsimp only at hs'; split_ifs at hs' with hpair
      have hs'_eq : s' = s.take pos ++ s.drop (pos + 2) := (Option.some.inj hs').symm
      have ha' : μ[pos]'(hlen ▸ Nat.lt_of_succ_lt hl) = a := by
        rw [List.getElem?_eq_getElem (hlen ▸ Nat.lt_of_succ_lt hl)] at ha
        exact Option.some.inj ha
      have hb' : μ[pos + 1]'(hlen ▸ hl) = b := by
        rw [List.getElem?_eq_getElem (hlen ▸ hl)] at hb; exact Option.some.inj hb
      have hlen' : s'.length = (μ.take pos ++ μ.drop (pos + 2)).length := by
        have hp := (stepFrontSlice_rightCusp_props hs).2.2.2.1
        rw [hp, hlen]
        simp only [List.length_append, List.length_take_of_le (by omega : pos ≤ μ.length),
          List.length_drop]
        omega
      have ih := runMaslov_signedMaslovSum hlen' h
      rw [hs'_eq, signedMaslovSum_remove2 hlen hl hpair ha' hb' hba] at ih
      rw [frontUpCuspCountList_cons_rightCusp, frontDownCuspCountList_cons]
      cases u <;> simp at ih ⊢ <;> omega
  | .crossing pos :: es, s, μ, ms, hlen, h => by
      rw [runMaslov_crossing] at h
      cases hs : stepFrontSlice s (.crossing pos) <;>
        cases ha : μ[pos]? <;> cases hb : μ[pos + 1]? <;>
        simp only [hs, ha, hb] at h <;> try cases h
      rename_i s' a b
      have hl : pos + 1 < s.length := step_crossing_lt hs
      have hs' := hs; rw [stepFrontSlice_crossing] at hs'
      have hs0 := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hl)
      have hs1 := List.getElem?_eq_getElem hl
      rw [hs0, hs1] at hs'; dsimp only at hs'
      have hs'_eq : s' = s.take pos ++ [s[pos + 1]'hl, s[pos]'(Nat.lt_of_succ_lt hl)] ++
          s.drop (pos + 2) := by
        simpa [List.append_assoc] using (Option.some.inj hs').symm
      have ha' : μ[pos]'(hlen ▸ Nat.lt_of_succ_lt hl) = a := by
        rw [List.getElem?_eq_getElem (hlen ▸ Nat.lt_of_succ_lt hl)] at ha
        exact Option.some.inj ha
      have hb' : μ[pos + 1]'(hlen ▸ hl) = b := by
        rw [List.getElem?_eq_getElem (hlen ▸ hl)] at hb; exact Option.some.inj hb
      have hlen' : s'.length = (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)).length := by
        have hp := (stepFrontSlice_crossing_props hs).2.1
        rw [hp, hlen]
        simp only [List.length_append, List.length_take_of_le (by omega : pos ≤ μ.length),
          List.length_cons, List.length_nil, List.length_drop]
        omega
      have ih := runMaslov_signedMaslovSum hlen' h
      rw [hs'_eq, signedMaslovSum_swap2 hlen hl rfl rfl ha' hb'] at ih
      rw [frontUpCuspCountList_cons_crossing, frontDownCuspCountList_cons]; exact ih

/-- **Maslov potential rotation obstruction**: every diagram admitting a `FrontMaslovPotential`
has `rotationNumber D = 0`. -/
theorem FrontMaslovPotential.rotationNumber_eq_zero {D : LegendrianFrontDiagram}
    (μ : FrontMaslovPotential D) : rotationNumber D = 0 := by
  have hsum := runMaslov_signedMaslovSum (s := []) (μ := []) rfl μ.valid
  simp only [signedMaslovSum, neg_zero, ← frontUpCuspCount_def, ← frontDownCuspCount_def] at hsum
  have h2 := two_mul_rotationNumber D; omega

/-- Any front diagram with non-zero rotation number admits no `FrontMaslovPotential`. -/
theorem isEmpty_frontMaslovPotential_of_rotationNumber_ne_zero {D : LegendrianFrontDiagram}
    (h : rotationNumber D ≠ 0) : IsEmpty (FrontMaslovPotential D) :=
  ⟨fun μ ↦ h (FrontMaslovPotential.rotationNumber_eq_zero μ)⟩

/-- Negative witness: the positively stabilized unknot `posStabilizedUnknotFront` (`rot = 1`)
admits no `FrontMaslovPotential`. -/
theorem isEmpty_frontMaslovPotential_posStabilizedUnknot :
    IsEmpty (FrontMaslovPotential posStabilizedUnknotFront) :=
  isEmpty_frontMaslovPotential_of_rotationNumber_ne_zero (by
    have h1 := stabilizedUnknotFront_invariants.2.1; omega)

/-! ### Fuchs–Rutherford Graded Normal Rulings and Ruling Polynomials -/

/-- Exact computable enumerator of all Maslov-graded (`0`-graded) normal ruling switch sequences
with respect to a `FrontMaslovPotential`. -/
@[expose] def maslovGradedRulings (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D) :
    List (List Bool) :=
  (normalRulingsAux true [] [] D.events).filter fun sws ↦
    decide (runMaslovNormalRuling [] [] [] D.events μ.leftLabels sws = some [])

/-- Express `maslovGradedRulings` as a filter on `orientedNormalRulings`. -/
theorem maslovGradedRulings_def (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D) :
    maslovGradedRulings D μ = (orientedNormalRulings D).filter fun sws ↦
      decide (runMaslovNormalRuling [] [] [] D.events μ.leftLabels sws = some []) := by
  rw [maslovGradedRulings, orientedNormalRulings_def]

/-- `maslovGradedRulings D μ` has no duplicate switch schedules. -/
theorem nodup_maslovGradedRulings (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D) :
    (maslovGradedRulings D μ).Nodup := by
  rw [maslovGradedRulings_def]; exact (nodup_orientedNormalRulings D).filter _

/-- Membership in `maslovGradedRulings D μ` characterizes `IsMaslovGradedNormalRuling D μ`. -/
theorem mem_maslovGradedRulings_iff (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D)
    (sws : List Bool) :
    sws ∈ maslovGradedRulings D μ ↔ IsMaslovGradedNormalRuling D μ sws := by
  rw [maslovGradedRulings_def, List.mem_filter, mem_orientedNormalRulings_iff, decide_eq_true_eq,
    ← isMaslovGradedNormalRuling_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isOrientedNormalRuling, h⟩⟩

/-- Fuchs–Rutherford `2`-graded normal ruling polynomial `R_D^2(z) ∈ ℤ[z, z⁻¹]`. -/
@[expose] noncomputable def twoGradedRulingPoly (D : LegendrianFrontDiagram) :
    LaurentPolynomial ℤ :=
  ((normalRulingsAux true [] [] D.events).map fun sws ↦
    LaurentPolynomial.T (rulingEulerDiff D sws + 1)).sum

/-- Formula for `twoGradedRulingPoly` over `orientedNormalRulings D`. -/
theorem twoGradedRulingPoly_eq (D : LegendrianFrontDiagram) : twoGradedRulingPoly D =
    ((orientedNormalRulings D).map fun sws ↦
      LaurentPolynomial.T (rulingEulerDiff D sws + 1)).sum := by
  rw [twoGradedRulingPoly, orientedNormalRulings_def]

/-- Fuchs–Rutherford `ℤ`-graded (`0`-graded) normal ruling polynomial `R_D^0(z; μ) ∈ ℤ[z, z⁻¹]`.
-/
@[expose] noncomputable def zeroGradedRulingPoly (D : LegendrianFrontDiagram)
    (μ : FrontMaslovPotential D) : LaurentPolynomial ℤ :=
  ((maslovGradedRulings D μ).map fun sws ↦
    LaurentPolynomial.T (rulingEulerDiff D sws + 1)).sum

/-- Unfolding formula for `zeroGradedRulingPoly`. -/
theorem zeroGradedRulingPoly_eq (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D) :
    zeroGradedRulingPoly D μ = ((maslovGradedRulings D μ).map fun sws ↦
      LaurentPolynomial.T (rulingEulerDiff D sws + 1)).sum := rfl

private theorem list_sum_T_eq_finset {α : Type*} (L : List α) (f : α → ℤ) (S : Finset ℤ)
    (hS : ∀ x ∈ L, f x ∈ S) :
    (L.map fun x ↦ (LaurentPolynomial.T (f x + 1) : LaurentPolynomial ℤ)).sum =
      ∑ j ∈ S, (L.countP (fun x ↦ decide (f x = j)) : ℤ) • LaurentPolynomial.T (j + 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha : f a ∈ S := hS a List.mem_cons_self
      have htail := ih fun x hx ↦ hS x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.countP_cons, htail]
      rw [← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase S _ ha]
      simp only [decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        add_assoc]
      rw [add_left_comm]; congr 1; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : f a ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp [hne]

/-- **Legendrian isotopy invariance of the `2`-graded ruling polynomial**. -/
theorem twoGradedRulingPoly_legendrianFrontIsotopic_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) :
    twoGradedRulingPoly D₁ = twoGradedRulingPoly D₂ := by
  classical
  let S : Finset ℤ := ((orientedNormalRulings D₁).map (rulingEulerDiff D₁)).toFinset ∪
    ((orientedNormalRulings D₂).map (rulingEulerDiff D₂)).toFinset
  rw [twoGradedRulingPoly_eq, twoGradedRulingPoly_eq,
    list_sum_T_eq_finset (orientedNormalRulings D₁) (rulingEulerDiff D₁) S
      (fun sw hsw ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨sw, hsw, rfl⟩))),
    list_sum_T_eq_finset (orientedNormalRulings D₂) (rulingEulerDiff D₂) S
      (fun sw hsw ↦ Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨sw, hsw, rfl⟩)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc := orientedRulingPolyCoeff_legendrianFrontIsotopic_inv h j
  rw [orientedRulingPolyCoeff_def, orientedRulingPolyCoeff_def] at hc
  rw [hc]

/-- Non-vanishing rotation number forces `twoGradedRulingPoly D = 0`. -/
theorem twoGradedRulingPoly_eq_zero_of_rot_ne_zero {D : LegendrianFrontDiagram}
    (h : rotationNumber D ≠ 0) : twoGradedRulingPoly D = 0 := by
  have hemp : orientedNormalRulings D = [] := by
    cases hl : orientedNormalRulings D with
    | nil => rfl
    | cons sws _ =>
        exact absurd ((mem_orientedNormalRulings_iff D sws).mp
          (hl ▸ List.mem_cons_self)).rotationNumber_eq_zero h
  simp [twoGradedRulingPoly_eq, hemp]

/-- Every diagram admitting an oriented (`2`-graded) normal ruling has `rot(D) = 0` and satisfies
the ruled Bennequin bound `tb(D) + |rot(D)| ≤ c_cross(D) - s(D)`. -/
theorem rot_eq_zero_and_tb_add_abs_rot_le_seifert {D : LegendrianFrontDiagram}
    {sws : List Bool} (h : IsOrientedNormalRuling D sws) :
    rotationNumber D = 0 ∧
      thurstonBennequinNumber D + |rotationNumber D| ≤
        (frontCrossingCount D : ℤ) - (seifertCircleCount D : ℤ) :=
  ⟨h.rotationNumber_eq_zero, KnotTheory.LegendrianHyperbolicRandom.tb_add_abs_rot_le_seifert D⟩

/-- The maximal Legendrian unknot `standardUnknotFront` has `tb = -1`, `rot = 0`, genus `0`, and
`2`-graded ruling polynomial `R^2(z) = 1`. -/
theorem standardUnknotFront_rulingPoly :
    thurstonBennequinNumber standardUnknotFront = -1 ∧
      rotationNumber standardUnknotFront = 0 ∧
      seifertFrontGenus standardUnknotFront = 0 ∧
      twoGradedRulingPoly standardUnknotFront = LaurentPolynomial.T 0 := by
  have hi := standardUnknotFront_invariants
  have hev : standardUnknotFront.events = [.leftCusp 0 true, .rightCusp 0 false] := rfl
  have hr : normalRulingsAux true [] [] standardUnknotFront.events = [[]] := by
    rw [hev]
    simp [normalRulingsAux_leftCusp, normalRulingsAux_rightCusp, normalRulingsAux_nil,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, pairingLeftCusp_def,
      pairingRightCusp_def]
  refine ⟨hi.1, hi.2.1, hi.2.2.2.1, ?_⟩
  rw [twoGradedRulingPoly, hr]
  simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def, hev,
    rulingSwitchCount_def]

/-- The maximal right trefoil `maxTbRightTrefoilFront` has `tb = 1`, `rot = 0`, genus `1`, and
`2`-graded ruling polynomial `R^2(z) = 2 + z^2`. -/
theorem maxTbRightTrefoilFront_rulingPoly :
    thurstonBennequinNumber maxTbRightTrefoilFront = 1 ∧
      rotationNumber maxTbRightTrefoilFront = 0 ∧
      seifertFrontGenus maxTbRightTrefoilFront = 1 ∧
      twoGradedRulingPoly maxTbRightTrefoilFront =
        2 * LaurentPolynomial.T 0 + LaurentPolynomial.T 2 := by
  have hi := maxTbRightTrefoilFront_invariants
  have hev : maxTbRightTrefoilFront.events =
      [.leftCusp 0 false, .leftCusp 1 false, .crossing 0, .crossing 0, .crossing 0,
        .rightCusp 1 true, .rightCusp 0 true] := rfl
  have hr : normalRulingsAux true [] [] maxTbRightTrefoilFront.events =
      [[false, false, true], [true, false, false], [true, true, true]] := by
    rw [hev]
    simp [normalRulingsAux_leftCusp, normalRulingsAux_rightCusp, normalRulingsAux_crossing,
      normalRulingsAux_nil, stepFrontSlice_leftCusp, stepFrontSlice_rightCusp,
      stepFrontSlice_crossing, pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def,
      pairingPass_def, isNormalSwitch_def, swapAdj_def]
  refine ⟨hi.1, hi.2.1, hi.2.2.2.1, ?_⟩
  rw [twoGradedRulingPoly, hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def, hev,
    rulingSwitchCount_def]
  norm_num [LaurentPolynomial.T_zero]
  ring

private theorem canonicalLeftMaslovLabels_chekanovFrontOne :
    canonicalLeftMaslovLabels chekanovFrontOne = [1, 2] := by decide

private theorem canonicalLeftMaslovLabels_chekanovFrontTwo :
    canonicalLeftMaslovLabels chekanovFrontTwo = [1, 2] := by decide

private theorem runMaslovNormalRuling_nil_nil (s : List FrontStrandDir) (μ : List ℤ) (p : List ℕ) :
    runMaslovNormalRuling s μ p [] [] [] = some p := rfl

private theorem runMaslovNormalRuling_leftCusp (s : List FrontStrandDir) (μ : List ℤ)
    (p : List ℕ) (pos : ℕ) (u : Bool) (es : List FrontEvent) (m : ℤ) (ms : List ℤ)
    (sws : List Bool) :
    runMaslovNormalRuling s μ p (.leftCusp pos u :: es) (m :: ms) sws =
      if m % 2 = (if u then 1 else 0) then
        match stepFrontSlice s (.leftCusp pos u) with
        | some s' =>
            runMaslovNormalRuling s' (μ.take pos ++ [m, m + 1] ++ μ.drop pos)
              (pairingLeftCusp pos p) es ms sws
        | none => none
      else none := rfl

private theorem runMaslovNormalRuling_rightCusp (s : List FrontStrandDir) (μ : List ℤ)
    (p : List ℕ) (pos : ℕ) (u : Bool) (es : List FrontEvent) (ms : List ℤ)
    (sws : List Bool) :
    runMaslovNormalRuling s μ p (.rightCusp pos u :: es) ms sws =
      match stepFrontSlice s (.rightCusp pos u), μ[pos]?, μ[pos + 1]?, pairingRightCusp pos p with
      | some s', some a, some b, some p' =>
          if b = a + 1 then
            runMaslovNormalRuling s' (μ.take pos ++ μ.drop (pos + 2)) p' es ms sws
          else none
      | _, _, _, _ => none := rfl

private theorem runMaslovNormalRuling_crossing_cons (s : List FrontStrandDir) (μ : List ℤ)
    (p : List ℕ) (pos : ℕ) (es : List FrontEvent) (ms : List ℤ) (sw : Bool)
    (sws : List Bool) :
    runMaslovNormalRuling s μ p (.crossing pos :: es) ms (sw :: sws) =
      match stepFrontSlice s (.crossing pos), μ[pos]?, μ[pos + 1]? with
      | some s', some a, some b =>
          if sw && !(a == b) then none
          else
            match stepCrossingPairing false s p pos sw with
            | some p' =>
                runMaslovNormalRuling s' (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) p' es ms sws
            | none => none
      | _, _, _ => none := rfl

/-- The Chekanov-type `m(5₂)` knot pair `(chekanovFrontOne, chekanovFrontTwo)` shares `(tb, rot) =
(1, 0)`, knot component count `1`, Seifert genus `2`, and `2`-graded ruling polynomial
`R^2(z) = 1 + z^2`, while admitting constructive `FrontMaslovPotential`s separated by
`zeroGradedRulingPoly`. -/
theorem chekanovFront_invariants_and_separation :
    (thurstonBennequinNumber chekanovFrontOne = 1 ∧
      rotationNumber chekanovFrontOne = 0 ∧
      frontComponentCount chekanovFrontOne = 1 ∧
      seifertFrontGenus chekanovFrontOne = 2 ∧
      twoGradedRulingPoly chekanovFrontOne = LaurentPolynomial.T 0 + LaurentPolynomial.T 2) ∧
    (thurstonBennequinNumber chekanovFrontTwo = 1 ∧
      rotationNumber chekanovFrontTwo = 0 ∧
      frontComponentCount chekanovFrontTwo = 1 ∧
      seifertFrontGenus chekanovFrontTwo = 2 ∧
      twoGradedRulingPoly chekanovFrontTwo = LaurentPolynomial.T 0 + LaurentPolynomial.T 2) ∧
    ∃ (μ₁ : FrontMaslovPotential chekanovFrontOne) (μ₂ : FrontMaslovPotential chekanovFrontTwo),
      maslovPotential chekanovFrontOne = some μ₁ ∧
      maslovPotential chekanovFrontTwo = some μ₂ ∧
      zeroGradedRulingPoly chekanovFrontOne μ₁ = LaurentPolynomial.T 0 + LaurentPolynomial.T 2 ∧
      zeroGradedRulingPoly chekanovFrontTwo μ₂ = LaurentPolynomial.T 0 ∧
      zeroGradedRulingPoly chekanovFrontOne μ₁ ≠ zeroGradedRulingPoly chekanovFrontTwo μ₂ := by
  have hev1 : chekanovFrontOne.events =
      [.leftCusp 0 true, .leftCusp 2 false, .crossing 1, .crossing 1, .crossing 0,
        .crossing 0, .crossing 1, .crossing 1, .crossing 1, .rightCusp 0 false,
        .rightCusp 0 true] := rfl
  have hev2 : chekanovFrontTwo.events =
      [.leftCusp 0 true, .leftCusp 2 false, .crossing 1, .crossing 1, .crossing 0,
        .crossing 2, .crossing 1, .crossing 1, .crossing 1, .rightCusp 0 true,
        .rightCusp 0 false] := rfl
  have hcomp1 : frontComponentCount chekanovFrontOne = 1 := by
    rw [frontComponentCount_def, hev1]
    simp [runArcs_cons, stepArcs_leftCusp, stepArcs_rightCusp, stepArcs_crossing,
      shiftUp2_def, swapAdj_def]
  have hgen1 : seifertFrontGenus chekanovFrontOne = 2 := by
    rw [seifertFrontGenus_def, seifertCircleCount_def]
    simp only [frontComponentCount_def]
    rw [orientedResolution_events, frontCrossingCount_def, hev1]
    simp [stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      runArcs_cons, stepArcs_leftCusp, stepArcs_rightCusp, stepArcs_crossing, shiftUp2_def,
      swapAdj_def]
  have hcomp2 : frontComponentCount chekanovFrontTwo = 1 := by
    rw [frontComponentCount_def, hev2]
    simp [runArcs_cons, stepArcs_leftCusp, stepArcs_rightCusp, stepArcs_crossing,
      shiftUp2_def, swapAdj_def]
  have hgen2 : seifertFrontGenus chekanovFrontTwo = 2 := by
    rw [seifertFrontGenus_def, seifertCircleCount_def]
    simp only [frontComponentCount_def]
    rw [orientedResolution_events, frontCrossingCount_def, hev2]
    simp [stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      runArcs_cons, stepArcs_leftCusp, stepArcs_rightCusp, stepArcs_crossing, shiftUp2_def,
      swapAdj_def]
  have hn1 : normalRulingsAux true [] [] chekanovFrontOne.events =
      [[true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true]] := by
    rw [hev1]
    simp [normalRulingsAux_leftCusp, normalRulingsAux_rightCusp, normalRulingsAux_crossing,
      normalRulingsAux_nil, stepFrontSlice_leftCusp, stepFrontSlice_rightCusp,
      stepFrontSlice_crossing, pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def,
      pairingPass_def, isNormalSwitch_def, swapAdj_def]
  have hn2 : normalRulingsAux true [] [] chekanovFrontTwo.events =
      [[true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true]] := by
    rw [hev2]
    simp [normalRulingsAux_leftCusp, normalRulingsAux_rightCusp, normalRulingsAux_crossing,
      normalRulingsAux_nil, stepFrontSlice_leftCusp, stepFrontSlice_rightCusp,
      stepFrontSlice_crossing, pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def,
      pairingPass_def, isNormalSwitch_def, swapAdj_def]
  have h1 := canonicalLeftMaslovLabels_chekanovFrontOne
  have hv1 : runMaslov [] [] chekanovFrontOne.events [1, 2] = some [] := by decide
  have h2 := canonicalLeftMaslovLabels_chekanovFrontTwo
  have hv2 : runMaslov [] [] chekanovFrontTwo.events [1, 2] = some [] := by decide
  let μ₁ : FrontMaslovPotential chekanovFrontOne := ⟨[1, 2], hv1⟩
  let μ₂ : FrontMaslovPotential chekanovFrontTwo := ⟨[1, 2], hv2⟩
  have hm1 : maslovGradedRulings chekanovFrontOne μ₁ =
      [[true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true]] := by
    rw [maslovGradedRulings, hn1, hev1]
    simp [μ₁, runMaslovNormalRuling_leftCusp, runMaslovNormalRuling_rightCusp,
      runMaslovNormalRuling_crossing_cons, runMaslovNormalRuling_nil_nil,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def, pairingPass_def,
      isNormalSwitch_def, swapAdj_def]
  have hm2 : maslovGradedRulings chekanovFrontTwo μ₂ =
      [[true, false, false, false, false, false, false]] := by
    rw [maslovGradedRulings, hn2, hev2]
    simp [μ₂, runMaslovNormalRuling_leftCusp, runMaslovNormalRuling_rightCusp,
      runMaslovNormalRuling_crossing_cons, runMaslovNormalRuling_nil_nil,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def, pairingPass_def,
      isNormalSwitch_def, swapAdj_def]
  have hz1 : zeroGradedRulingPoly chekanovFrontOne μ₁ =
      LaurentPolynomial.T 0 + LaurentPolynomial.T 2 := by
    rw [zeroGradedRulingPoly, hm1]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def, hev1,
      rulingSwitchCount_def]
  have hz2 : zeroGradedRulingPoly chekanovFrontTwo μ₂ = LaurentPolynomial.T 0 := by
    rw [zeroGradedRulingPoly, hm2]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def, hev2,
      rulingSwitchCount_def]
  refine ⟨⟨by decide, by decide, hcomp1, hgen1, ?_⟩,
      ⟨by decide, by decide, hcomp2, hgen2, ?_⟩,
      μ₁, μ₂, ?_, ?_, hz1, hz2, ?_⟩
  · rw [twoGradedRulingPoly, hn1]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def, hev1,
      rulingSwitchCount_def]
  · rw [twoGradedRulingPoly, hn2]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def, hev2,
      rulingSwitchCount_def]
  · simp [maslovPotential, h1, hv1]; rfl
  · simp [maslovPotential, h2, hv2]; rfl
  · intro heq; rw [hz1, hz2] at heq
    exact (LaurentPolynomial.isUnit_T (R := ℤ) 2).ne_zero (add_eq_left.mp heq)

/-- **Ruled Bennequin bound and Chekanov-pair separation**: every `2`-graded normal ruling enforces
`rot(D) = 0` and `tb(D) + |rot(D)| ≤ -χ(D)` (`≤ 2g(D) - 1` for knots), sharp on the maximal unknot
and trefoil, while the Chekanov-type `m(5₂)` pair shares `(tb, rot) = (1, 0)` and `R^2(z) = 1 + z^2`
but is separated by `R^0(z; μ)`. -/
theorem normalRuling_bennequinInequality_chekanovPair :
    (∀ {D : LegendrianFrontDiagram} {sws : List Bool}, IsOrientedNormalRuling D sws →
      rotationNumber D = 0 ∧
        thurstonBennequinNumber D + |rotationNumber D| ≤
          (frontCrossingCount D : ℤ) - (seifertCircleCount D : ℤ)) ∧
    (∀ {D : LegendrianFrontDiagram} {sws : List Bool}, IsOrientedNormalRuling D sws →
      frontComponentCount D = 1 →
        rotationNumber D = 0 ∧
          thurstonBennequinNumber D + |rotationNumber D| ≤ 2 * seifertFrontGenus D - 1) ∧
    (thurstonBennequinNumber standardUnknotFront = -1 ∧
      rotationNumber standardUnknotFront = 0 ∧
      seifertFrontGenus standardUnknotFront = 0 ∧
      twoGradedRulingPoly standardUnknotFront = LaurentPolynomial.T 0) ∧
    (thurstonBennequinNumber maxTbRightTrefoilFront = 1 ∧
      rotationNumber maxTbRightTrefoilFront = 0 ∧
      seifertFrontGenus maxTbRightTrefoilFront = 1 ∧
      twoGradedRulingPoly maxTbRightTrefoilFront =
        2 * LaurentPolynomial.T 0 + LaurentPolynomial.T 2) ∧
    ((thurstonBennequinNumber chekanovFrontOne = 1 ∧
        rotationNumber chekanovFrontOne = 0 ∧
        frontComponentCount chekanovFrontOne = 1 ∧
        seifertFrontGenus chekanovFrontOne = 2 ∧
        twoGradedRulingPoly chekanovFrontOne = LaurentPolynomial.T 0 + LaurentPolynomial.T 2) ∧
      (thurstonBennequinNumber chekanovFrontTwo = 1 ∧
        rotationNumber chekanovFrontTwo = 0 ∧
        frontComponentCount chekanovFrontTwo = 1 ∧
        seifertFrontGenus chekanovFrontTwo = 2 ∧
        twoGradedRulingPoly chekanovFrontTwo = LaurentPolynomial.T 0 + LaurentPolynomial.T 2) ∧
      ∃ (μ₁ : FrontMaslovPotential chekanovFrontOne) (μ₂ : FrontMaslovPotential chekanovFrontTwo),
        maslovPotential chekanovFrontOne = some μ₁ ∧
        maslovPotential chekanovFrontTwo = some μ₂ ∧
        zeroGradedRulingPoly chekanovFrontOne μ₁ = LaurentPolynomial.T 0 + LaurentPolynomial.T 2 ∧
        zeroGradedRulingPoly chekanovFrontTwo μ₂ = LaurentPolynomial.T 0 ∧
        zeroGradedRulingPoly chekanovFrontOne μ₁ ≠ zeroGradedRulingPoly chekanovFrontTwo μ₂) :=
  ⟨fun h ↦ rot_eq_zero_and_tb_add_abs_rot_le_seifert h,
    fun h hk ↦ ⟨(chekanovNormalRuling_implies_bennequin h hk).1,
      (chekanovNormalRuling_implies_bennequin h hk).2.1⟩,
    standardUnknotFront_rulingPoly, maxTbRightTrefoilFront_rulingPoly,
    chekanovFront_invariants_and_separation⟩

/-- Any closed Legendrian front with `rotationNumber D ≠ 0` admits no oriented normal ruling. -/
theorem isEmpty_orientedNormalRuling_of_rotationNumber_ne_zero {D : LegendrianFrontDiagram}
    (hrot : rotationNumber D ≠ 0) :
    IsEmpty { sws : List Bool // IsOrientedNormalRuling D sws } :=
  ⟨fun ⟨_, h⟩ ↦ hrot h.rotationNumber_eq_zero⟩

/-- Both the positively and negatively stabilized unknots have `twoGradedRulingPoly = 0`. -/
theorem twoGradedRulingPoly_posStabilizedUnknotFront :
    twoGradedRulingPoly posStabilizedUnknotFront = 0 ∧
      twoGradedRulingPoly negStabilizedUnknotFront = 0 :=
  ⟨twoGradedRulingPoly_eq_zero_of_rot_ne_zero
      (by rw [stabilizedUnknotFront_invariants.2.1]; decide),
    twoGradedRulingPoly_eq_zero_of_rot_ne_zero
      (by rw [stabilizedUnknotFront_invariants.2.2.2.2.1]; decide)⟩

/-- Positive and negative stabilizations shift `(tb, rot)` by `(-1, +1)` and `(-1, -1)`
respectively, and whenever `rot(D) = 0` both stabilizations have `twoGradedRulingPoly = 0` and
empty `FrontMaslovPotential` and oriented normal ruling types. -/
theorem tb_rot_stabilization_shifts (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    (thurstonBennequinNumber (posStabilize D k i hi) = thurstonBennequinNumber D - 1 ∧
      rotationNumber (posStabilize D k i hi) = rotationNumber D + 1) ∧
    (thurstonBennequinNumber (negStabilize D k i hi) = thurstonBennequinNumber D - 1 ∧
      rotationNumber (negStabilize D k i hi) = rotationNumber D - 1) ∧
    (rotationNumber D = 0 →
      twoGradedRulingPoly (posStabilize D k i hi) = 0 ∧
      twoGradedRulingPoly (negStabilize D k i hi) = 0 ∧
      IsEmpty (FrontMaslovPotential (posStabilize D k i hi)) ∧
      IsEmpty (FrontMaslovPotential (negStabilize D k i hi)) ∧
      IsEmpty { sws : List Bool // IsOrientedNormalRuling (posStabilize D k i hi) sws } ∧
      IsEmpty { sws : List Bool // IsOrientedNormalRuling (negStabilize D k i hi) sws }) := by
  obtain ⟨hp_tb, hp_rot⟩ := tb_rot_posStabilize D k i hi
  obtain ⟨hn_tb, hn_rot⟩ := tb_rot_negStabilize D k i hi
  refine ⟨⟨hp_tb, hp_rot⟩, ⟨hn_tb, hn_rot⟩, fun h0 ↦ ?_⟩
  have hp_ne : rotationNumber (posStabilize D k i hi) ≠ 0 := by omega
  have hn_ne : rotationNumber (negStabilize D k i hi) ≠ 0 := by omega
  exact ⟨twoGradedRulingPoly_eq_zero_of_rot_ne_zero hp_ne,
    twoGradedRulingPoly_eq_zero_of_rot_ne_zero hn_ne,
    isEmpty_frontMaslovPotential_of_rotationNumber_ne_zero hp_ne,
    isEmpty_frontMaslovPotential_of_rotationNumber_ne_zero hn_ne,
    isEmpty_orientedNormalRuling_of_rotationNumber_ne_zero hp_ne,
    isEmpty_orientedNormalRuling_of_rotationNumber_ne_zero hn_ne⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
