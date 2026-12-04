module

public import PaperLib.Geometry.Contact.LegendrianOvertwisted
public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianSeifertBennequin
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingMoves
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contact Front Crossing Order, Seifert Permutations, and Strong Front Bennequin Bounds

Extends `PaperLib.Geometry.Contact.frontLift3D`
(`PaperLib.Geometry.Contact.LegendrianOvertwisted`) and
`LegendrianFrontDiagram` (`PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin`) with:
- contact crossing height ordering for negative-slope over positive-slope front branches,
- the Chekanov-type `m(5₂)` Legendrian pair (`chekanovFrontOne`, `chekanovFrontTwo`),
- the strong negative-crossing Bennequin inequality `tb(D) + c_-(D) ≤ c_cross(D) - s(D)`, and
- the slice-point traversal and Seifert-smoothing permutations (`stepPerm`, `seifertPerm`) with
  the permutation-sign component parity theorem `|π₀(D)| ≡ s(D) + c_cross(D) (mod 2)` under
  standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.chekanovFrontOne`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.chekanovFrontTwo`: Chekanov-type Legendrian knot
  fronts sharing `(tb, rot) = (1, 0)`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.frontNegCrossingCount`: negative front crossing
  count.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.SlicePoint`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.dirAtPoint`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.stepPerm`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertPerm`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.portEventIdx`: oriented traversal and
  Seifert-smoothing permutations on vertical slices of a `LegendrianFrontDiagram`.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.hasDerivAt_frontLift3D_contact_crossing` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isHorizontalMap_darboux3D_crossing_order`:
  canonical contact crossing order on `PaperLib.Geometry.Contact.frontLift3D` and horizontal
  Darboux curves.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.tb_add_frontNegCrossingCount_le_seifert`:
  strong front Bennequin inequality `tb(D) + c_-(D) ≤ c_cross(D) - s(D)`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.orbitCount_stepPerm_modEq_seifertPerm_add_cross`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertPerm_at_leftCusp`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertPerm_at_rightCusp`, and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertPerm_at_crossing`: local Seifert-smoothing
  actions and permutation-sign link component parity.

## References

- J. B. Etnyre, *Legendrian and transversal knots*, in *Handbook of Knot Theory*, Elsevier, 2005,
  105–185.
- D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque **107–108** (1983), 87–161.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open KnotTheory.LegendrianHyperbolicRandom

/-! ### Contact `(ℝ³_{xyz}, dz - y dx)` Front Crossing Order -/

/-- Contact `1`-form vanishing and canonical crossing `y`-ordering for negative-slope versus
positive-slope branches lifted via `PaperLib.Geometry.Contact.frontLift3D`. -/
theorem hasDerivAt_frontLift3D_contact_crossing {x₁ z₁ x₂ z₂ : ℝ → ℝ}
    {x₁' z₁' x₂' z₂' t₁ t₂ : ℝ} (hx₁ : HasDerivAt x₁ x₁' t₁) (hz₁ : HasDerivAt z₁ z₁' t₁)
    (hx₁' : x₁' ≠ 0) (hx₂ : HasDerivAt x₂ x₂' t₂) (hz₂ : HasDerivAt z₂ z₂' t₂) (hx₂' : x₂' ≠ 0)
    (hneg : z₁' / x₁' < 0) (hpos : 0 < z₂' / x₂') :
    z₁' - (PaperLib.Geometry.Contact.frontLift3D x₁ z₁ t₁).2.1 * x₁' = 0 ∧
      z₂' - (PaperLib.Geometry.Contact.frontLift3D x₂ z₂ t₂).2.1 * x₂' = 0 ∧
      (PaperLib.Geometry.Contact.frontLift3D x₁ z₁ t₁).2.1 <
        (PaperLib.Geometry.Contact.frontLift3D x₂ z₂ t₂).2.1 ∧
      -(PaperLib.Geometry.Contact.frontLift3D x₂ z₂ t₂).2.1 <
        -(PaperLib.Geometry.Contact.frontLift3D x₁ z₁ t₁).2.1 := by
  simp only [PaperLib.Geometry.Contact.frontLift3D_apply, hx₁.deriv, hz₁.deriv, hx₂.deriv,
    hz₂.deriv]
  exact ⟨by rw [div_mul_cancel₀ _ hx₁', sub_self], by rw [div_mul_cancel₀ _ hx₂', sub_self],
    hneg.trans hpos, neg_lt_neg (hneg.trans hpos)⟩

section

open scoped Manifold

/-- Along any pair of horizontal curves in the standard Darboux contact structure on `ℝ³`, a
negative-slope branch lies strictly above a positive-slope branch in the `-y` front coordinate. -/
theorem isHorizontalMap_darboux3D_crossing_order {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hγ₁ : DifferentiableAt ℝ γ₁ t₁) (hγ₂ : DifferentiableAt ℝ γ₂ t₂)
    (hhor₁ : TauCeti.IsHorizontalMap 𝓘(ℝ) (TauCeti.innerProductContactForm ℝ).kerDistribution γ₁)
    (hhor₂ : TauCeti.IsHorizontalMap 𝓘(ℝ) (TauCeti.innerProductContactForm ℝ).kerDistribution γ₂)
    (hx₁ : deriv (fun s ↦ (γ₁ s).1) t₁ ≠ 0) (hx₂ : deriv (fun s ↦ (γ₂ s).1) t₂ ≠ 0)
    (hneg : deriv (fun s ↦ (γ₁ s).2.2) t₁ / deriv (fun s ↦ (γ₁ s).1) t₁ < 0)
    (hpos : 0 < deriv (fun s ↦ (γ₂ s).2.2) t₂ / deriv (fun s ↦ (γ₂ s).1) t₂) :
    (γ₁ t₁).2.1 < (γ₂ t₂).2.1 ∧ -(γ₂ t₂).2.1 < -(γ₁ t₁).2.1 := by
  rw [PaperLib.Geometry.Contact.snd_fst_eq_div_deriv_of_isHorizontalMap_darboux3D hγ₁ hhor₁ hx₁,
    PaperLib.Geometry.Contact.snd_fst_eq_div_deriv_of_isHorizontalMap_darboux3D hγ₂ hhor₂ hx₂]
  exact ⟨hneg.trans hpos, neg_lt_neg (hneg.trans hpos)⟩

end

/-! ### Chekanov-Type Front Models and Strong Negative-Crossing Bennequin Bound -/

/-- First front of a Chekanov-type `m(5₂)` Legendrian knot pair (`tb = 1`, `rot = 0`). -/
@[expose] def chekanovFrontOne : LegendrianFrontDiagram where
  events := [.leftCusp 0 true, .leftCusp 2 false, .crossing 1, .crossing 1, .crossing 0,
    .crossing 0, .crossing 1, .crossing 1, .crossing 1, .rightCusp 0 false, .rightCusp 0 true]
  valid := rfl

/-- Second front of a Chekanov-type `m(5₂)` Legendrian knot pair (`tb = 1`, `rot = 0`). -/
@[expose] def chekanovFrontTwo : LegendrianFrontDiagram where
  events := [.leftCusp 0 true, .leftCusp 2 false, .crossing 1, .crossing 1, .crossing 0,
    .crossing 2, .crossing 1, .crossing 1, .crossing 1, .rightCusp 0 true, .rightCusp 0 false]
  valid := rfl

/-- Auxiliary negative-crossing counter along an event list starting from strand orientations `s`.
-/
@[expose] def frontNegCrossingCountAux : List FrontStrandDir → List FrontEvent → ℕ
  | _, [] => 0
  | s, e :: es =>
      let n := match e with
        | .crossing pos => match s[pos]?, s[pos + 1]? with
            | some a, some b => if a = b then 0 else 1
            | _, _ => 0
        | _ => 0
      match stepFrontSlice s e with
      | some s' => n + frontNegCrossingCountAux s' es
      | none => 0

/-- Number of negative crossings of a closed Legendrian front diagram `D`. -/
@[expose] def frontNegCrossingCount (D : LegendrianFrontDiagram) : ℕ :=
  frontNegCrossingCountAux [] D.events

private theorem frontNegCrossingCountAux_two_mul {s : List FrontStrandDir} {es : List FrontEvent}
    (h : ∃ s', runFrontEvents s es = some s') :
    (frontCrossingCountList es : ℤ) - frontWritheAux s es =
      2 * (frontNegCrossingCountAux s es : ℤ) := by
  induction es generalizing s with
  | nil => simp [frontNegCrossingCountAux]
  | cons e es ih =>
      rcases h with ⟨s', hrun⟩
      rcases run_split_one_step hrun with ⟨s₁, hstep, htail⟩
      have ih1 := ih ⟨s', htail⟩
      cases e with
      | leftCusp p u =>
          simp only [frontCrossingCountList_cons_leftCusp, frontWritheAux_cons_leftCusp,
            frontNegCrossingCountAux, hstep, zero_add]
          exact ih1
      | rightCusp p u =>
          simp only [frontCrossingCountList_cons_rightCusp, frontWritheAux_cons_rightCusp,
            frontNegCrossingCountAux, hstep, zero_add]
          exact ih1
      | crossing p =>
          have hstep' := hstep; rw [stepFrontSlice_crossing] at hstep'
          cases ha : s[p]? with
          | none => simp [ha] at hstep'
          | some a =>
              cases hb : s[p + 1]? with
              | none => simp [ha, hb] at hstep'
              | some b =>
                  simp only [frontCrossingCountList_cons_crossing, frontWritheAux_cons_crossing,
                    frontNegCrossingCountAux, hstep, ha, hb, Nat.cast_add]
                  cases a <;> cases b <;> simp [frontCrossingSign_def] <;> linarith

/-- Twice the negative crossing count equals `frontCrossingCount D - frontWrithe D`. -/
theorem frontNegCrossingCount_two_mul (D : LegendrianFrontDiagram) :
    (frontCrossingCount D : ℤ) - frontWrithe D = 2 * (frontNegCrossingCount D : ℤ) :=
  frontNegCrossingCountAux_two_mul ⟨[], D.valid⟩

/-- **Strong front Bennequin inequality**: `tb(D) + c_-(D) ≤ c_cross(D) - s(D)`. -/
theorem tb_add_frontNegCrossingCount_le_seifert (D : LegendrianFrontDiagram) :
    thurstonBennequinNumber D + (frontNegCrossingCount D : ℤ) ≤
      (frontCrossingCount D : ℤ) - (seifertCircleCount D : ℤ) := by
  have h1 := two_mul_seifertCircleCount_le D
  have h2 := frontNegCrossingCount_two_mul D
  have htb := thurstonBennequinNumber_def D
  omega

/-! ### Slice-Step API and Slice-Point Traversal / Seifert Permutations -/

/-- Initial vertical slice of a `LegendrianFrontDiagram` is empty. -/
@[simp] theorem sliceAt_zero (D : LegendrianFrontDiagram) : D.sliceAt 0 = [] := by
  simp [LegendrianFrontDiagram.sliceAt_def]

/-- Terminal vertical slice of a `LegendrianFrontDiagram` is empty. -/
@[simp] theorem sliceAt_length (D : LegendrianFrontDiagram) : D.sliceAt D.events.length = [] := by
  simp [LegendrianFrontDiagram.sliceAt_def, D.valid]

/-- Executing event `k` advances `D.sliceAt k` to `D.sliceAt (k + 1)`. -/
theorem stepFrontSlice_sliceAt {D : LegendrianFrontDiagram} {k : ℕ} (hk : k < D.events.length) :
    stepFrontSlice (D.sliceAt k) D.events[k] = some (D.sliceAt (k + 1)) := by
  have h1 := D.runFrontEvents_take (k + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, runFrontEvents_append,
    D.runFrontEvents_take k, Option.bind_some, runFrontEvents_cons] at h1
  simp only [runFrontEvents_nil] at h1
  cases hs : stepFrontSlice (D.sliceAt k) D.events[k] with
  | none => simp [hs] at h1
  | some s' => simp only [hs, Option.bind_some, Option.some.injEq] at h1; exact congrArg some h1

/-- Structural and orientation invariants of a valid `leftCusp` slice step. -/
theorem stepFrontSlice_leftCusp_props {s s' : List FrontStrandDir} {p : ℕ} {u : Bool}
    (h : stepFrontSlice s (.leftCusp p u) = some s') :
    p ≤ s.length ∧ s'.length = s.length + 2 ∧
      (∀ (h0 : p < s'.length), s'[p] = if u then .left else .right) ∧
      (∀ (h1 : p + 1 < s'.length), s'[p + 1] = if u then .right else .left) ∧
      (∀ i (hi : i < s.length) (hi' : shiftUp2 p i < s'.length),
        s'[shiftUp2 p i] = s[i]) := by
  have hp := step_leftCusp_le h
  have hlen : s'.length = s.length + 2 := by
    have := stepFrontSlice_length h; simp only at this; omega
  refine ⟨hp, hlen, fun h0 ↦ ?_, fun h1 ↦ ?_, fun i hi hi' ↦ ?_⟩
  · have hg := stepFrontSlice_getElem?_leftCusp h p
    rw [List.getElem?_eq_getElem h0] at hg
    simp only [lt_irrefl, ↓reduceIte] at hg; exact Option.some.inj hg
  · have hg := stepFrontSlice_getElem?_leftCusp h (p + 1)
    rw [List.getElem?_eq_getElem h1] at hg
    simp only [show ¬(p + 1 < p) by omega, show p + 1 ≠ p by omega, ↓reduceIte] at hg
    exact Option.some.inj hg
  · have hg := stepFrontSlice_getElem?_leftCusp h (shiftUp2 p i)
    rw [List.getElem?_eq_getElem hi'] at hg
    by_cases hip : i < p
    · conv at hg => rhs; rw [shiftUp2_of_lt hip]
      simp only [hip, ↓reduceIte, List.getElem?_eq_getElem hi] at hg
      exact Option.some.inj hg
    · have hge : p ≤ i := by omega
      conv at hg => rhs; rw [shiftUp2_of_le hge]
      simp only [show ¬(i + 2 < p) by omega, show i + 2 ≠ p by omega,
        show i + 2 ≠ p + 1 by omega, ↓reduceIte, show i + 2 - 2 = i by omega,
        List.getElem?_eq_getElem hi] at hg
      exact Option.some.inj hg

/-- Structural and orientation invariants of a valid `rightCusp` slice step. -/
theorem stepFrontSlice_rightCusp_props {s s' : List FrontStrandDir} {p : ℕ} {u : Bool}
    (h : stepFrontSlice s (.rightCusp p u) = some s') :
    ∃ (hl : p + 1 < s.length), s[p] = (if u then .right else .left) ∧
      s[p + 1] = (if u then .left else .right) ∧ s'.length = s.length - 2 ∧
      (∀ i (hi : i < s.length) (_ : i ≠ p) (_ : i ≠ p + 1) (hi' : unshift2 p i < s'.length),
        s'[unshift2 p i] = s[i]) := by
  have hl := step_rightCusp_lt h
  have hlen : s'.length = s.length - 2 := by
    have := stepFrontSlice_length h; simp only at this; omega
  have hstep := h; rw [stepFrontSlice_rightCusp] at hstep
  rw [List.getElem?_eq_getElem (by omega : p < s.length),
    List.getElem?_eq_getElem hl] at hstep
  dsimp only at hstep; split_ifs at hstep with heq
  have h01 : s[p] = (if u then .right else .left) ∧
      s[p + 1] = (if u then .left else .right) := by
    cases u <;> simp only [frontRightPair_true, frontRightPair_false, List.cons.injEq,
      and_true] at heq <;> exact heq
  refine ⟨hl, h01.1, h01.2, hlen, fun i hi h0 h1 hi' ↦ ?_⟩
  have hg := stepFrontSlice_getElem?_rightCusp h (unshift2 p i)
  rw [List.getElem?_eq_getElem hi'] at hg
  by_cases hip : i < p
  · conv at hg => rhs; rw [unshift2_of_lt hip]
    simp only [hip, ↓reduceIte, List.getElem?_eq_getElem hi] at hg
    exact Option.some.inj hg
  · have hge : p ≤ i := by omega
    conv at hg => rhs; rw [unshift2_of_le hge]
    simp only [show ¬(i - 2 < p) by omega, ↓reduceIte, show i - 2 + 2 = i by omega,
      List.getElem?_eq_getElem hi] at hg
    exact Option.some.inj hg

/-- Structural and orientation invariants of a valid `crossing` slice step. -/
theorem stepFrontSlice_crossing_props {s s' : List FrontStrandDir} {p : ℕ}
    (h : stepFrontSlice s (.crossing p) = some s') :
    p + 1 < s.length ∧ s'.length = s.length ∧
      (∀ i (hi : i < s.length) (hi' : swapAdj p i < s'.length),
        s'[swapAdj p i] = s[i]) := by
  have hl := step_crossing_lt h
  have hlen : s'.length = s.length := by
    have := stepFrontSlice_length h; simp only at this; omega
  refine ⟨hl, hlen, fun i hi hi' ↦ ?_⟩
  have hg := stepFrontSlice_getElem?_crossing h (swapAdj p i)
  rw [List.getElem?_eq_getElem hi', swapAdj_swapAdj, List.getElem?_eq_getElem hi] at hg
  exact Option.some.inj hg

/-- A strand intersection point `(k, i)` at vertical slice `k` and height `i`. -/
abbrev SlicePoint (D : LegendrianFrontDiagram) : Type :=
  Σ k : Fin (D.events.length + 1), Fin (D.sliceAt k).length

private theorem slicePoint_pos_lt {D : LegendrianFrontDiagram} (v : SlicePoint D) :
    0 < v.1.1 ∧ v.1.1 < D.events.length := by
  refine ⟨?_, ?_⟩ <;> by_contra h
  · have : (D.sliceAt v.1.1).length = 0 := by rw [show v.1.1 = 0 by omega, sliceAt_zero]; rfl
    exact absurd v.2.isLt (by omega)
  · have := v.1.isLt
    have : (D.sliceAt v.1.1).length = 0 := by
      rw [show v.1.1 = D.events.length by omega, sliceAt_length]; rfl
    exact absurd v.2.isLt (by omega)

/-- Horizontal orientation (`.right` or `.left`) at `v : SlicePoint D`. -/
@[expose] def dirAtPoint (D : LegendrianFrontDiagram) (v : SlicePoint D) : FrontStrandDir :=
  (D.sliceAt v.1.1)[v.2.1]'v.2.isLt

private def portDir {d d' : List FrontStrandDir} (x : Fin d.length ⊕ Fin d'.length) :
    FrontStrandDir :=
  match x with
  | .inl i => d[i]
  | .inr j => d'[j].flip

private def eventMatch (d d' : List FrontStrandDir) :
    (e : FrontEvent) → stepFrontSlice d e = some d' →
    Fin d.length ⊕ Fin d'.length → Fin d.length ⊕ Fin d'.length
  | .leftCusp p _, hs => have q := stepFrontSlice_leftCusp_props hs; fun
      | .inl i => .inr ⟨shiftUp2 p i.1, by rw [q.2.1]; exact shiftUp2_lt_add_two i.2⟩
      | .inr j => if h0 : j.1 = p then .inr ⟨p + 1, by omega⟩
          else if h1 : j.1 = p + 1 then .inr ⟨p, by omega⟩
          else .inl ⟨unshift2 p j.1, by
            have := unshift2_lt_sub_two (p := p) (n := d'.length) (by omega) j.2 h0 h1; omega⟩
  | .rightCusp p _, hs => have q := stepFrontSlice_rightCusp_props hs; fun
      | .inr j => .inl ⟨shiftUp2 p j.1, by
          have := q.1; have := q.2.2.2.1; have := shiftUp2_lt_add_two (p := p) j.2; omega⟩
      | .inl i => if h0 : i.1 = p then .inl ⟨p + 1, q.1⟩
          else if h1 : i.1 = p + 1 then .inl ⟨p, Nat.lt_of_succ_lt q.1⟩
          else .inr ⟨unshift2 p i.1, by
            rw [q.2.2.2.1]; exact unshift2_lt_sub_two q.1 i.2 h0 h1⟩
  | .crossing p, hs => have q := stepFrontSlice_crossing_props hs; fun
      | .inl i => .inr ⟨swapAdj p i.1, by rw [q.2.1]; exact swapAdj_lt q.1 i.2⟩
      | .inr j => .inl ⟨swapAdj p j.1, swapAdj_lt q.1 (by rw [← q.2.1]; exact j.2)⟩
where
  shiftUp2_lt_add_two {p n i : ℕ} (hi : i < n) : shiftUp2 p i < n + 2 := by
    rw [shiftUp2_def]; split_ifs <;> omega
  unshift2_lt_sub_two {p n i : ℕ} (hp : p + 1 < n) (hi : i < n) (h1 : i ≠ p) (h2 : i ≠ p + 1) :
      unshift2 p i < n - 2 := by
    rw [unshift2_def]; split_ifs <;> omega
  swapAdj_lt {p n i : ℕ} (hp : p + 1 < n) (hi : i < n) : swapAdj p i < n := by
    rw [swapAdj_def]; split_ifs <;> omega

private theorem shiftUp2_ne {p i : ℕ} : shiftUp2 p i ≠ p ∧ shiftUp2 p i ≠ p + 1 := by
  rw [shiftUp2_def]; split_ifs <;> omega

private theorem shiftUp2_unshift2 {p i : ℕ} (h1 : i ≠ p) (h2 : i ≠ p + 1) :
    shiftUp2 p (unshift2 p i) = i := by
  rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega

private theorem eventMatch_invol {d d' : List FrontStrandDir} {e : FrontEvent}
    (hs : stepFrontSlice d e = some d') (x : Fin d.length ⊕ Fin d'.length) :
    eventMatch d d' e hs (eventMatch d d' e hs x) = x := by
  cases e with
  | leftCusp p _ =>
      rcases x with i | j <;> dsimp only [eventMatch]
      · simp [shiftUp2_ne.1, shiftUp2_ne.2, unshift2_shiftUp2]
      · split_ifs with h0 h1 <;> [simp [h0, Fin.ext_iff];
          simp [h1, Fin.ext_iff]; simp [shiftUp2_unshift2 h0 h1]]
  | rightCusp p _ =>
      rcases x with i | j <;> dsimp only [eventMatch]
      · split_ifs with h0 h1 <;> [simp [h0, Fin.ext_iff];
          simp [h1, Fin.ext_iff]; simp [shiftUp2_unshift2 h0 h1]]
      · simp [shiftUp2_ne.1, shiftUp2_ne.2, unshift2_shiftUp2]
  | crossing p => rcases x with i | j <;> simp [eventMatch, swapAdj_swapAdj]

private theorem eventMatch_dir {d d' : List FrontStrandDir} {e : FrontEvent}
    (hs : stepFrontSlice d e = some d') (x : Fin d.length ⊕ Fin d'.length) :
    portDir (eventMatch d d' e hs x) = (portDir x).flip := by
  cases e with
  | leftCusp p u =>
      have q := stepFrontSlice_leftCusp_props hs
      rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;> dsimp only [eventMatch, portDir]
      · simp [q.2.2.2.2 i hi]
      · split_ifs with h0 h1
        · subst h0
          simp only [Fin.getElem_fin, q.2.2.1 (by omega : j < d'.length),
            q.2.2.2.1 (by omega : j + 1 < d'.length)]
          cases u <;> rfl
        · subst h1
          simp only [Fin.getElem_fin, q.2.2.1 (by omega : p < d'.length), q.2.2.2.1 hj]
          cases u <;> rfl
        · have hlt : p + 1 < d'.length := by omega
          have hj' : unshift2 p j < d.length := by
            have := eventMatch.unshift2_lt_sub_two hlt hj h0 h1
            omega
          have hm := q.2.2.2.2 (unshift2 p j) hj' (by simpa [shiftUp2_unshift2 h0 h1] using hj)
          simp only [shiftUp2_unshift2 h0 h1] at hm
          simp only [Fin.getElem_fin, hm, FrontStrandDir.flip_flip]
  | rightCusp p u =>
      obtain ⟨hp, hp0_eq, hp1_eq, hl, hm⟩ := stepFrontSlice_rightCusp_props hs
      have hp0 := Nat.lt_of_succ_lt hp
      rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;> dsimp only [eventMatch, portDir]
      · split_ifs with h0 h1
        · subst h0; simp only [Fin.getElem_fin, hp0_eq, hp1_eq]; cases u <;> rfl
        · subst h1; simp only [Fin.getElem_fin, hp0_eq, hp1_eq]; cases u <;> rfl
        · simp [hm i hi h0 h1]
      · have hs' : shiftUp2 p j < d.length := by
          have := eventMatch.shiftUp2_lt_add_two (p := p) hj; omega
        have := hm (shiftUp2 p j) hs' shiftUp2_ne.1 shiftUp2_ne.2
          (by simpa [unshift2_shiftUp2] using hj)
        simp only [unshift2_shiftUp2] at this; simp [this]
  | crossing p =>
      have hp := stepFrontSlice_crossing_props hs
      rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;> simp only [eventMatch, portDir]
      · simp [hp.2.2 i hi]
      · have := hp.2.2 (swapAdj p j) (eventMatch.swapAdj_lt hp.1 (hp.2.1 ▸ hj))
          (by simpa [swapAdj_swapAdj] using hj)
        simp only [swapAdj_swapAdj] at this; simp [this]

private def sliceOfPort {D : LegendrianFrontDiagram} {k : ℕ} (hk : k < D.events.length) :
    Fin (D.sliceAt k).length ⊕ Fin (D.sliceAt (k + 1)).length → SlicePoint D
  | .inl i => ⟨⟨k, by omega⟩, ⟨i.1, i.2⟩⟩
  | .inr j => ⟨⟨k + 1, by omega⟩, ⟨j.1, j.2⟩⟩

/-- Extensionality for `SlicePoint D` by slice index and strand height. -/
theorem slicePoint_ext {D : LegendrianFrontDiagram} {a b : SlicePoint D}
    (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases b with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  dsimp only at h1 h2; subst h1 h2; rfl

private theorem dirAtPoint_sliceOfPort {D : LegendrianFrontDiagram} {k : ℕ}
    (hk : k < D.events.length)
    (x : Fin (D.sliceAt k).length ⊕ Fin (D.sliceAt (k + 1)).length) :
    dirAtPoint D (sliceOfPort hk x) = match x with
      | .inl _ => portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) x
      | .inr _ => (portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) x).flip := by
  rcases x with i | j <;> simp [sliceOfPort, dirAtPoint, portDir]

private def isRight : FrontStrandDir → Bool | .right => true | .left => false

private def stepFun (rev : Bool) (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    SlicePoint D :=
  if _ : isRight (dirAtPoint D v) != rev then
    let hk := (slicePoint_pos_lt v).2
    sliceOfPort hk (eventMatch (D.sliceAt v.1.1) (D.sliceAt (v.1.1 + 1))
      D.events[v.1.1] (stepFrontSlice_sliceAt hk) (.inl ⟨v.2.1, v.2.isLt⟩))
  else
    let hpos := (slicePoint_pos_lt v).1
    have hk1 : v.1.1 - 1 < D.events.length := by omega
    sliceOfPort hk1 (eventMatch (D.sliceAt (v.1.1 - 1)) (D.sliceAt (v.1.1 - 1 + 1))
      D.events[v.1.1 - 1] (stepFrontSlice_sliceAt hk1)
      (.inr ⟨v.2.1, by rw [Nat.sub_add_cancel hpos]; exact v.2.isLt⟩))

private theorem stepFun_sliceOfPort (rev : Bool) (D : LegendrianFrontDiagram) {k : ℕ}
    (hk : k < D.events.length)
    (x : Fin (D.sliceAt k).length ⊕ Fin (D.sliceAt (k + 1)).length)
    (hx : (isRight (portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) x) != rev) = true) :
    stepFun rev D (sliceOfPort hk x) = sliceOfPort hk (eventMatch
      (D.sliceAt k) (D.sliceAt (k + 1)) D.events[k] (stepFrontSlice_sliceAt hk) x) := by
  rcases x with i | j
  · have hd : (isRight (dirAtPoint D (sliceOfPort hk (.inl i))) != rev) = true := by
      simpa [dirAtPoint_sliceOfPort hk (.inl i)] using hx
    dsimp only [stepFun]; rw [dite_eq_left hd]; rfl
  · have hd : ¬((isRight (dirAtPoint D (sliceOfPort hk (.inr j))) != rev) = true) := by
      rw [dirAtPoint_sliceOfPort hk (.inr j)]; dsimp only
      cases rev <;> cases h : portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) (.inr j) <;>
        simp_all [isRight]
    dsimp only [stepFun]; rw [dite_eq_right hd]; rfl

private theorem stepFun_invol (rev : Bool) (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    stepFun (!rev) D (stepFun rev D v) = v := by
  have step_aux : ∀ {k : ℕ} (hk : k < D.events.length)
      (x : Fin (D.sliceAt k).length ⊕ Fin (D.sliceAt (k + 1)).length),
      v = sliceOfPort hk x →
      isRight (portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) x) = !rev →
      stepFun (!rev) D (stepFun rev D v) = v := by
    intro k hk x hv hpe
    have hx : (isRight (portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) x) != rev) =
        true := by rw [hpe]; cases rev <;> rfl
    set y := eventMatch (D.sliceAt k) (D.sliceAt (k + 1))
      D.events[k] (stepFrontSlice_sliceAt hk) x
    have hy : (isRight (portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) y) != !rev) =
        true := by
      have hed := eventMatch_dir (stepFrontSlice_sliceAt hk) x
      change portDir y = (portDir x).flip at hed
      rw [hed]; revert hpe
      cases portDir (d := D.sliceAt k) (d' := D.sliceAt (k + 1)) x <;> cases rev <;>
        simp [isRight]
    rw [hv, stepFun_sliceOfPort rev D hk x hx, stepFun_sliceOfPort (!rev) D hk y hy]
    simp [y, eventMatch_invol]
  by_cases hdir : (isRight (dirAtPoint D v) != rev) = true
  · refine step_aux (slicePoint_pos_lt v).2 (.inl ⟨v.2.1, v.2.isLt⟩) (slicePoint_ext rfl rfl) ?_
    have : isRight (dirAtPoint D v) = !rev := by
      revert hdir; cases dirAtPoint D v <;> cases rev <;> decide
    simpa [portDir, dirAtPoint] using this
  · have hpos := (slicePoint_pos_lt v).1; have hk1 : v.1.1 - 1 < D.events.length := by omega
    have h_eq : v.1.1 - 1 + 1 = v.1.1 := by omega
    let x : Fin (D.sliceAt (v.1.1 - 1)).length ⊕
        Fin (D.sliceAt (v.1.1 - 1 + 1)).length :=
      .inr ⟨v.2.1, by rw [h_eq]; exact v.2.isLt⟩
    let hv : v = sliceOfPort hk1 x := slicePoint_ext h_eq.symm rfl
    refine step_aux hk1 x hv ?_
    have hdv : isRight (dirAtPoint D v) = rev := by
      revert hdir; cases dirAtPoint D v <;> cases rev <;> decide
    have hdp := dirAtPoint_sliceOfPort hk1 (.inr ⟨v.2.1, by rw [h_eq]; exact v.2.isLt⟩)
    change dirAtPoint D (sliceOfPort hk1 (.inr ⟨v.2.1, by rw [h_eq]; exact v.2.isLt⟩)) =
      (portDir (d := D.sliceAt (v.1.1 - 1)) (d' := D.sliceAt (v.1.1 - 1 + 1)) x).flip
      at hdp
    rw [← hv] at hdp; revert hdv hdp
    cases dirAtPoint D v <;> cases portDir (d := D.sliceAt (v.1.1 - 1))
      (d' := D.sliceAt (v.1.1 - 1 + 1)) x <;> cases rev <;> simp [isRight]

/-- Oriented traversal permutation on `SlicePoint D` whose cycles are link components. -/
def stepPerm (D : LegendrianFrontDiagram) : Equiv.Perm (SlicePoint D) :=
  ⟨stepFun false D, stepFun true D, stepFun_invol false D, stepFun_invol true D⟩

private def crossPorts (D : LegendrianFrontDiagram) (k : Fin D.events.length) :
    Option (SlicePoint D × SlicePoint D) :=
  match he : D.events[k.1] with
  | .crossing p =>
      let hp := stepFrontSlice_crossing_props (he ▸ stepFrontSlice_sliceAt k.2)
      some (
        if (D.sliceAt k.1)[p]'(Nat.lt_of_succ_lt hp.1) = .right
          then sliceOfPort k.2 (.inl ⟨p, Nat.lt_of_succ_lt hp.1⟩)
          else sliceOfPort k.2 (.inr ⟨p + 1, hp.2.1 ▸ hp.1⟩),
        if (D.sliceAt k.1)[p + 1]'hp.1 = .right
          then sliceOfPort k.2 (.inl ⟨p + 1, hp.1⟩)
          else sliceOfPort k.2 (.inr ⟨p, hp.2.1 ▸ Nat.lt_of_succ_lt hp.1⟩))
  | _ => none

private def crossingSwapAt (D : LegendrianFrontDiagram) (k : Fin D.events.length) :
    Equiv.Perm (SlicePoint D) :=
  match crossPorts D k with | none => 1 | some (p₁, p₂) => Equiv.swap p₁ p₂

/-- Oriented Seifert-smoothing permutation on `SlicePoint D` whose cycles are Seifert circles. -/
def seifertPerm (D : LegendrianFrontDiagram) : Equiv.Perm (SlicePoint D) :=
  stepPerm D * ((List.finRange D.events.length).map (crossingSwapAt D)).prod

/-- Event index traversed by moving forward from slice point `v`. -/
@[expose] def portEventIdx (D : LegendrianFrontDiagram) (v : SlicePoint D) : ℕ :=
  match dirAtPoint D v with | .right => v.1.1 | .left => v.1.1 - 1

/-- Every slice point exits through a valid event index `< D.events.length`. -/
theorem portEventIdx_lt (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    portEventIdx D v < D.events.length := by
  have := slicePoint_pos_lt v; unfold portEventIdx
  cases dirAtPoint D v <;> dsimp only <;> omega

private theorem crossPorts_ne {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    {p₁ p₂ : SlicePoint D} (hcp : crossPorts D k = some (p₁, p₂)) : p₁ ≠ p₂ := by
  dsimp only [crossPorts] at hcp; split at hcp
  · rename_i pos heq; obtain ⟨rfl⟩ := hcp
    have hp := stepFrontSlice_crossing_props (heq ▸ stepFrontSlice_sliceAt k.2); intro h
    have h1 := congrArg (fun z : SlicePoint D ↦ z.1.1) h
    have h2 := congrArg (fun z : SlicePoint D ↦ z.2.1) h
    revert h1 h2; cases (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) <;>
      cases (D.sliceAt k.1)[pos + 1]'hp.1 <;> simp [sliceOfPort]
  · cases hcp

private theorem neg_one_pow_eq_iff_modEq {a b : ℕ} :
    ((-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) ↔ (a : ℤ) ≡ b [ZMOD 2] := by
  have h : ∀ n : ℕ, (-1 : ℤˣ) ^ n = if n % 2 = 0 then 1 else -1 := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [pow_succ, ih]; rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm, Nat.add_mod]
  rw [h a, h b, Int.ModEq]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] <;> omega

/-- Permutation-sign parity on slice points:
`orbitCount (stepPerm D) ≡ orbitCount (seifertPerm D) + frontCrossingCount D (mod 2)`. -/
theorem orbitCount_stepPerm_modEq_seifertPerm_add_cross (D : LegendrianFrontDiagram) :
    (TauCeti.orbitCount (stepPerm D) : ℤ) ≡
      (TauCeti.orbitCount (seifertPerm D) : ℤ) + (frontCrossingCount D : ℤ) [ZMOD 2] := by
  have hsign : Equiv.Perm.sign (seifertPerm D) = Equiv.Perm.sign (stepPerm D) *
      ((List.finRange D.events.length).map
        (fun k ↦ Equiv.Perm.sign (crossingSwapAt D k))).prod := by
    rw [seifertPerm, Equiv.Perm.sign_mul, map_list_prod, List.map_map]; rfl
  let crossStep : FrontEvent → ℕ := fun | .crossing _ => 1 | _ => 0
  have hcross : ∀ k : Fin D.events.length,
      Equiv.Perm.sign (crossingSwapAt D k) = (-1 : ℤˣ) ^ (crossStep D.events[k.1]) := by
    intro k; dsimp only [crossingSwapAt]; cases hcp : crossPorts D k with
    | none =>
        have hnot : ∀ pos, D.events[k.1] ≠ .crossing pos := fun pos he ↦ by
          dsimp only [crossPorts] at hcp; split at hcp <;> simp_all
        cases he : D.events[k.1] with
        | leftCusp _ _ | rightCusp _ _ => simp [crossStep]
        | crossing pos => exact absurd he (hnot pos)
    | some _ =>
        have hce : ∃ pos, D.events[k.1] = .crossing pos := by
          dsimp only [crossPorts] at hcp; split at hcp <;> simp_all
        rcases hce with ⟨pos, he⟩; rw [Equiv.Perm.sign_swap (crossPorts_ne hcp), he]; rfl
  have hprod : ((List.finRange D.events.length).map
      (fun k ↦ Equiv.Perm.sign (crossingSwapAt D k))).prod =
      (-1 : ℤˣ) ^ frontCrossingCount D := by
    rw [List.map_congr_left fun k _ ↦ hcross k]
    have hsum : ∀ es : List FrontEvent, (es.countP fun | .crossing _ => true | _ => false) =
        ((List.finRange es.length).map (fun k : Fin es.length ↦ crossStep es[k.1])).sum := by
      intro es; induction es with
      | nil => simp
      | cons e es ih =>
          simp only [List.countP_cons, List.length_cons, List.finRange_succ, List.map_cons,
            List.sum_cons, List.map_map, Function.comp_def, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ, ← ih]
          cases e <;> simp [crossStep, Nat.add_comm]
    have hc : frontCrossingCount D =
        ((List.finRange D.events.length).map (fun k ↦ crossStep D.events[k.1])).sum := by
      rw [frontCrossingCount_def, frontCrossingCountList_def]; exact hsum D.events
    rw [hc]; induction (List.finRange D.events.length) with
    | nil => simp | cons a l ih => simp [pow_add, ih]
  rw [hprod, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add] at hsign
  have hmod := neg_one_pow_eq_iff_modEq.mp hsign
  have h1 : TauCeti.orbitCount (stepPerm D) ≤ Fintype.card (SlicePoint D) := by
    rw [← Nat.card_eq_fintype_card]; exact Equiv.Perm.orbitCount_le_card (stepPerm D)
  have h2 : TauCeti.orbitCount (seifertPerm D) ≤ Fintype.card (SlicePoint D) := by
    rw [← Nat.card_eq_fintype_card]; exact Equiv.Perm.orbitCount_le_card (seifertPerm D)
  rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub h2] at hmod
  rw [Int.ModEq] at hmod ⊢; omega

private theorem crossPorts_eventIdx {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    {p₁ p₂ : SlicePoint D} (h : crossPorts D k = some (p₁, p₂)) :
    portEventIdx D p₁ = k.1 ∧ portEventIdx D p₂ = k.1 := by
  dsimp only [crossPorts] at h; split at h
  · rename_i pos he; obtain ⟨rfl⟩ := h
    have hp := stepFrontSlice_crossing_props (he ▸ stepFrontSlice_sliceAt k.2)
    have h0 := hp.2.2 pos (Nat.lt_of_succ_lt hp.1)
      (by rw [hp.2.1]; exact eventMatch.swapAdj_lt hp.1 (Nat.lt_of_succ_lt hp.1))
    have h1 := hp.2.2 (pos + 1) hp.1 (by rw [hp.2.1]; exact eventMatch.swapAdj_lt hp.1 hp.1)
    simp only [swapAdj_left, swapAdj_right] at h0 h1
    constructor
    · cases ha : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) <;>
        simp [portEventIdx, sliceOfPort, dirAtPoint, ha, h0]
    · cases ha : (D.sliceAt k.1)[pos + 1]'hp.1 <;>
        simp [portEventIdx, sliceOfPort, dirAtPoint, ha, h1]
  · cases h

private theorem crossingSwapAt_eq_of_ne (D : LegendrianFrontDiagram) (k : Fin D.events.length)
    {v : SlicePoint D} (hne : portEventIdx D v ≠ k.1) : crossingSwapAt D k v = v := by
  dsimp only [crossingSwapAt]; cases h : crossPorts D k with
  | none => rfl
  | some pq =>
      obtain ⟨h1, h2⟩ := crossPorts_eventIdx h
      exact Equiv.swap_apply_of_ne_of_ne (fun e ↦ hne (e ▸ h1)) (fun e ↦ hne (e ▸ h2))

private theorem portEventIdx_crossingSwapAt (D : LegendrianFrontDiagram) (k : Fin D.events.length)
    (v : SlicePoint D) : portEventIdx D (crossingSwapAt D k v) = portEventIdx D v := by
  by_cases h : portEventIdx D v = k.1
  · dsimp only [crossingSwapAt]; cases hc : crossPorts D k with
    | none => rfl
    | some pq =>
        obtain ⟨h1, h2⟩ := crossPorts_eventIdx hc
        by_cases e1 : v = pq.1; · subst e1; simp [h1, h2]
        by_cases e2 : v = pq.2; · subst e2; simp [h1, h2]
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
  · rw [crossingSwapAt_eq_of_ne D k h]

private theorem seifertPerm_apply (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    seifertPerm D v = stepPerm D (crossingSwapAt D ⟨portEventIdx D v, portEventIdx_lt D v⟩ v) := by
  have hprod : ∀ (l : List (Fin D.events.length)), l.Nodup →
      ∀ (k : Fin D.events.length), k ∈ l → ∀ w, portEventIdx D w = k.1 →
        (l.map (crossingSwapAt D)).prod w = crossingSwapAt D k w := by
    intro l hnd; induction l with
    | nil => intro _ hk; cases hk
    | cons a t ih =>
        obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd; intro k hk w hw
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
        rcases List.mem_cons.mp hk with rfl | hkt
        · have hfix : ∀ (m : List (Fin D.events.length)), (∀ b ∈ m, b ≠ k) →
              (m.map (crossingSwapAt D)).prod w = w := fun m hm ↦ by
            induction m with
            | nil => rfl
            | cons b s ihs =>
                simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
                rw [ihs fun c hc ↦ hm c (List.mem_cons_of_mem _ hc)]
                exact crossingSwapAt_eq_of_ne D b fun he ↦
                  hm b List.mem_cons_self (Fin.ext (hw ▸ he).symm)
          rw [hfix t fun b hb he ↦ ha (he ▸ hb)]
        · rw [ih ht k hkt w hw]
          exact crossingSwapAt_eq_of_ne D a fun he ↦ by
            rw [portEventIdx_crossingSwapAt, hw] at he; exact ha (Fin.ext he ▸ hkt)
  rw [seifertPerm, Equiv.Perm.coe_mul, Function.comp_apply]
  exact congrArg (stepPerm D) (hprod _ (List.nodup_finRange _)
    ⟨portEventIdx D v, portEventIdx_lt D v⟩ (List.mem_finRange _) v rfl)

private theorem stepPerm_at_port (D : LegendrianFrontDiagram) (k : Fin D.events.length)
    (w : SlicePoint D) (hw : portEventIdx D w = k.1) :
    ∃ x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length,
      w = sliceOfPort k.2 x ∧
      portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right ∧
      stepPerm D w = sliceOfPort k.2 (eventMatch (D.sliceAt k.1) (D.sliceAt (k.1 + 1))
        D.events[k.1] (stepFrontSlice_sliceAt k.2) x) := by
  cases hd : dirAtPoint D w with
  | right =>
      have hk1 : w.1.1 = k.1 := by simpa [portEventIdx, hd] using hw
      let x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length :=
        .inl ⟨w.2.1, by rw [← hk1]; exact w.2.isLt⟩
      have hwx : w = sliceOfPort k.2 x := slicePoint_ext hk1 rfl
      have hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right := by
        simpa [hwx, dirAtPoint_sliceOfPort] using hd
      exact ⟨x, hwx, hpx, by
        change stepFun false D w = _
        rw [hwx, stepFun_sliceOfPort false D k.2 x (by simp [hpx, isRight])]⟩
  | left =>
      have hpos := (slicePoint_pos_lt w).1
      have hk1 : w.1.1 = k.1 + 1 := by simp [portEventIdx, hd] at hw; omega
      let x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length :=
        .inr ⟨w.2.1, by rw [← hk1]; exact w.2.isLt⟩
      have hwx : w = sliceOfPort k.2 x := slicePoint_ext hk1 rfl
      have hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right := by
        have := dirAtPoint_sliceOfPort k.2 (.inr ⟨w.2.1, by rw [← hk1]; exact w.2.isLt⟩)
        dsimp only at this; change dirAtPoint D (sliceOfPort k.2 x) = (portDir x).flip at this
        rw [← hwx, hd] at this
        cases h : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x
        · rfl
        · rw [h] at this; cases this
      exact ⟨x, hwx, hpx, by
        change stepFun false D w = _
        rw [hwx, stepFun_sliceOfPort false D k.2 x (by simp [hpx, isRight])]⟩

/-- Taking one backward step of `seifertPerm D` from a leftward slice point `(k, i)` exits
through event `k`. -/
theorem portEventIdx_seifertPerm_inv_of_left {D : LegendrianFrontDiagram} {v : SlicePoint D}
    (hv : dirAtPoint D v = .left) : portEventIdx D ((seifertPerm D)⁻¹ v) = v.1.1 := by
  set w := (seifertPerm D)⁻¹ v
  set k : Fin D.events.length := ⟨portEventIdx D w, portEventIdx_lt D w⟩
  have hstep := seifertPerm_apply D w
  rw [show seifertPerm D w = v from by
    dsimp only [w]; rw [Equiv.Perm.inv_def]; exact (seifertPerm D).apply_symm_apply v] at hstep
  obtain ⟨x, _, hpx, hsw⟩ := stepPerm_at_port D k (crossingSwapAt D k w)
    (portEventIdx_crossingSwapAt D k w)
  rw [hsw] at hstep
  set y := eventMatch (D.sliceAt k.1) (D.sliceAt (k.1 + 1)) D.events[k.1]
    (stepFrontSlice_sliceAt k.2) x
  have hyd := eventMatch_dir (stepFrontSlice_sliceAt k.2) x; rw [hpx] at hyd
  cases hy : y with
  | inl i =>
      have hv1 : v.1.1 = k.1 := by
        have := congrArg (fun z : SlicePoint D ↦ z.1.1) hstep
        simpa [hy, sliceOfPort] using this
      exact hv1.symm
  | inr j =>
      have hdt : dirAtPoint D v = .right := by
        rw [hstep, hy, dirAtPoint_sliceOfPort]
        dsimp only; rw [← hy, hyd]; rfl
      rw [hv] at hdt; cases hdt

private theorem sliceOfPort_eventMatch_congr {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    {e : FrontEvent} (he : D.events[k.1] = e) (hs : stepFrontSlice (D.sliceAt k.1) e =
      some (D.sliceAt (k.1 + 1)))
    (x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length) :
    sliceOfPort k.2 (eventMatch (D.sliceAt k.1) (D.sliceAt (k.1 + 1))
      D.events[k.1] (stepFrontSlice_sliceAt k.2) x) =
    sliceOfPort k.2 (eventMatch (D.sliceAt k.1) (D.sliceAt (k.1 + 1)) e hs x) := by
  subst e; rfl

private theorem portEventIdx_sliceOfPort {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    (x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length)
    (hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right) :
    portEventIdx D (sliceOfPort k.2 x) = k.1 := by
  rcases x with i | j
  · have hd : dirAtPoint D (sliceOfPort k.2 (.inl i)) = .right := by
      rw [dirAtPoint_sliceOfPort]; exact hpx
    rw [portEventIdx, hd]; rfl
  · have hd : dirAtPoint D (sliceOfPort k.2 (.inr j)) = .left := by
      rw [dirAtPoint_sliceOfPort]; dsimp only; rw [hpx]; rfl
    rw [portEventIdx, hd]; simp [sliceOfPort]

private theorem seifertPerm_eq_stepFun_of_noCross {D : LegendrianFrontDiagram}
    {k : Fin D.events.length} (hcp : crossPorts D k = none)
    (x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length)
    (hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right) :
    seifertPerm D (sliceOfPort k.2 x) = sliceOfPort k.2 (eventMatch (D.sliceAt k.1)
      (D.sliceAt (k.1 + 1)) D.events[k.1] (stepFrontSlice_sliceAt k.2) x) := by
  rw [seifertPerm_apply, show (⟨portEventIdx D _, portEventIdx_lt D _⟩ : Fin D.events.length) = k
    from Fin.ext (portEventIdx_sliceOfPort x hpx)]
  simp only [crossingSwapAt, hcp]; change stepFun false D (sliceOfPort k.2 x) = _
  rw [stepFun_sliceOfPort false D k.2 x (by simp [hpx, isRight])]

/-- Explicit action of `seifertPerm D` on incoming ports of a `leftCusp` event. -/
theorem seifertPerm_at_leftCusp {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    {pos : ℕ} {u : Bool} (he : D.events[k.1] = .leftCusp pos u) :
    (∀ i (hi : i < (D.sliceAt k.1).length) (_ : (D.sliceAt k.1)[i] = .right),
      ∃ hi' : shiftUp2 pos i < (D.sliceAt (k.1 + 1)).length,
        seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k.1 + 1, by omega⟩, ⟨shiftUp2 pos i, hi'⟩⟩) ∧
    (∀ j (hj : j < (D.sliceAt (k.1 + 1)).length) (_ : (D.sliceAt (k.1 + 1))[j] = .left),
      if j = pos ∨ j = pos + 1 then
        ∃ h' : (if j = pos then pos + 1 else pos) < (D.sliceAt (k.1 + 1)).length,
          seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ =
            ⟨⟨k.1 + 1, by omega⟩, ⟨if j = pos then pos + 1 else pos, h'⟩⟩ ∧
          portEventIdx D (seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩) = k.1 + 1
      else ∃ hj' : unshift2 pos j < (D.sliceAt k.1).length,
        seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨unshift2 pos j, hj'⟩⟩) := by
  have hs := he ▸ stepFrontSlice_sliceAt k.2; have q := stepFrontSlice_leftCusp_props hs
  have hcp : crossPorts D k = none := by
    dsimp only [crossPorts]; split
    · rename_i _ he'; rw [he] at he'; cases he'
    · rfl
  refine ⟨fun i hi hdt ↦ ⟨q.2.1 ▸ eventMatch.shiftUp2_lt_add_two hi, ?_⟩, fun j hj hdf ↦ ?_⟩
  · change seifertPerm D (sliceOfPort k.2 (.inl ⟨i, hi⟩)) = _
    rw [seifertPerm_eq_stepFun_of_noCross hcp (.inl ⟨i, hi⟩) (by simpa [portDir] using hdt),
      sliceOfPort_eventMatch_congr he hs]
    rfl
  · have hsw := seifertPerm_eq_stepFun_of_noCross hcp (.inr ⟨j, hj⟩)
      (by simp only [portDir, Fin.getElem_fin, hdf]; rfl)
    change seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ = _ at hsw
    rw [sliceOfPort_eventMatch_congr he hs] at hsw
    by_cases hp : j = pos ∨ j = pos + 1
    · simp only [hp, ↓reduceIte]
      rcases hp with hjp | hjp1
      · subst j
        have hu : u = true := by
          have h1 := q.2.2.1 hj; rw [hdf] at h1; cases u
          · cases h1
          · rfl
        have hdt1 : (D.sliceAt (k.1 + 1))[pos + 1]'(by rw [q.2.1]; omega) = .right := by
          rw [q.2.2.2.1 (by rw [q.2.1]; omega), hu]; rfl
        simp only [↓reduceIte]; simp only [eventMatch, ↓reduceDIte] at hsw
        refine ⟨by rw [q.2.1]; omega, ?_, ?_⟩
        · rw [hsw]; rfl
        · rw [hsw]; dsimp only [sliceOfPort, portEventIdx, dirAtPoint]; rw [hdt1]
      · subst j
        have hu : u = false := by
          have h2 := q.2.2.2.1 hj; rw [hdf] at h2; cases u
          · rfl
          · cases h2
        have hdt0 : (D.sliceAt (k.1 + 1))[pos]'(by omega) = .right := by
          rw [q.2.2.1 (by omega), hu]; rfl
        simp only [Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte]
        simp only [eventMatch, Nat.add_eq_left, Nat.one_ne_zero, ↓reduceDIte] at hsw
        refine ⟨by omega, ?_, ?_⟩
        · rw [hsw]; rfl
        · rw [hsw]; dsimp only [sliceOfPort, portEventIdx, dirAtPoint]; rw [hdt0]
    · simp only [hp, ↓reduceIte]; obtain ⟨hn0, hn1⟩ := not_or.mp hp
      have hj' : unshift2 pos j < (D.sliceAt k.1).length := by
        have := eventMatch.unshift2_lt_sub_two (p := pos) (n := (D.sliceAt (k.1 + 1)).length)
          (by omega) hj hn0 hn1
        omega
      refine ⟨hj', ?_⟩
      rw [hsw]; simp [eventMatch, hn0, hn1, sliceOfPort]

/-- Explicit action of `seifertPerm D` on incoming ports of a `rightCusp` event. -/
theorem seifertPerm_at_rightCusp {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    {pos : ℕ} {u : Bool} (he : D.events[k.1] = .rightCusp pos u) :
    (∀ i (hi : i < (D.sliceAt k.1).length) (_ : (D.sliceAt k.1)[i] = .right),
      if i = pos then seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨pos + 1, (stepFrontSlice_rightCusp_props
            (he ▸ stepFrontSlice_sliceAt k.2)).1⟩⟩
      else if i = pos + 1 then seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨pos, Nat.lt_of_succ_lt
            (stepFrontSlice_rightCusp_props (he ▸ stepFrontSlice_sliceAt k.2)).1⟩⟩
      else ∃ hi' : unshift2 pos i < (D.sliceAt (k.1 + 1)).length,
        seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k.1 + 1, by omega⟩, ⟨unshift2 pos i, hi'⟩⟩) ∧
    (∀ j (hj : j < (D.sliceAt (k.1 + 1)).length) (_ : (D.sliceAt (k.1 + 1))[j] = .left),
      ∃ hj' : shiftUp2 pos j < (D.sliceAt k.1).length,
        seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨shiftUp2 pos j, hj'⟩⟩) := by
  have hs := he ▸ stepFrontSlice_sliceAt k.2
  obtain ⟨hl, _, _, hlen', _⟩ := stepFrontSlice_rightCusp_props hs
  have hcp : crossPorts D k = none := by
    dsimp only [crossPorts]; split
    · rename_i _ he'; rw [he] at he'; cases he'
    · rfl
  refine ⟨fun i hi hdt ↦ ?_,
    fun j hj hdf ↦ ⟨by have := eventMatch.shiftUp2_lt_add_two (p := pos) hj; omega, ?_⟩⟩
  · have hsw := seifertPerm_eq_stepFun_of_noCross hcp (.inl ⟨i, hi⟩) (by simpa [portDir] using hdt)
    change seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ = _ at hsw
    rw [sliceOfPort_eventMatch_congr he hs] at hsw
    split_ifs with h0 h1
    · subst i; rw [hsw]; simp [eventMatch, sliceOfPort]
    · subst i; rw [hsw]; simp [eventMatch, sliceOfPort]
    · exact ⟨hlen' ▸ eventMatch.unshift2_lt_sub_two hl hi h0 h1,
        by rw [hsw]; simp [eventMatch, h0, h1, sliceOfPort]⟩
  · change seifertPerm D (sliceOfPort k.2 (.inr ⟨j, hj⟩)) = _
    rw [seifertPerm_eq_stepFun_of_noCross hcp (.inr ⟨j, hj⟩)
      (by simp only [portDir, Fin.getElem_fin, hdf]; rfl), sliceOfPort_eventMatch_congr he hs]
    rfl

/-- Explicit action of `seifertPerm D` on incoming ports of a `crossing` event. -/
theorem seifertPerm_at_crossing {D : LegendrianFrontDiagram} {k : Fin D.events.length} {pos : ℕ}
    (he : D.events[k.1] = .crossing pos) :
    have hp := stepFrontSlice_crossing_props (he ▸ stepFrontSlice_sliceAt k.2)
    if (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) =
      (D.sliceAt k.1)[pos + 1]'hp.1 then
      (∀ i (hi : i < (D.sliceAt k.1).length) (_ : (D.sliceAt k.1)[i] = .right),
        seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ = ⟨⟨k.1 + 1, by omega⟩, ⟨i, hp.2.1 ▸ hi⟩⟩) ∧
      (∀ j (hj : j < (D.sliceAt (k.1 + 1)).length) (_ : (D.sliceAt (k.1 + 1))[j] = .left),
        seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ = ⟨⟨k.1, by omega⟩, ⟨j, hp.2.1.symm ▸ hj⟩⟩)
    else
      (∀ i (hi : i < (D.sliceAt k.1).length) (_ : (D.sliceAt k.1)[i] = .right),
        if i = pos then seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨pos + 1, hp.1⟩⟩
        else if i = pos + 1 then seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨pos, Nat.lt_of_succ_lt hp.1⟩⟩
        else seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩ = ⟨⟨k.1 + 1, by omega⟩, ⟨i, hp.2.1 ▸ hi⟩⟩) ∧
      (∀ j (hj : j < (D.sliceAt (k.1 + 1)).length) (_ : (D.sliceAt (k.1 + 1))[j] = .left),
        if j = pos ∨ j = pos + 1 then
          ∃ h' : (if j = pos then pos + 1 else pos) < (D.sliceAt (k.1 + 1)).length,
            seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ =
              ⟨⟨k.1 + 1, by omega⟩, ⟨if j = pos then pos + 1 else pos, h'⟩⟩ ∧
            portEventIdx D (seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩) = k.1 + 1
        else seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨j, hp.2.1.symm ▸ hj⟩⟩) := by
  intro hp
  have hs := he ▸ stepFrontSlice_sliceAt k.2
  have hcp : crossPorts D k = some (
      if (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .right
        then sliceOfPort k.2 (.inl ⟨pos, Nat.lt_of_succ_lt hp.1⟩)
        else sliceOfPort k.2 (.inr ⟨pos + 1, hp.2.1 ▸ hp.1⟩),
      if (D.sliceAt k.1)[pos + 1]'hp.1 = .right
        then sliceOfPort k.2 (.inl ⟨pos + 1, hp.1⟩)
        else sliceOfPort k.2 (.inr ⟨pos, hp.2.1 ▸ Nat.lt_of_succ_lt hp.1⟩)) := by
    dsimp only [crossPorts]; split
    · rename_i pos' he'; cases he.symm.trans he'; rfl
    · rename_i hno; exact absurd he (hno pos)
  have happly_in : ∀ (x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length),
      portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right →
      seifertPerm D (sliceOfPort k.2 x) =
        stepPerm D (crossingSwapAt D k (sliceOfPort k.2 x)) := fun x hpx ↦ by
    rw [seifertPerm_apply, show (⟨portEventIdx D _, portEventIdx_lt D _⟩ : Fin D.events.length) = k
      from Fin.ext (portEventIdx_sliceOfPort x hpx)]
  have hsw_step : ∀ (x : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length),
      portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1)) x = .right →
      stepPerm D (sliceOfPort k.2 x) = sliceOfPort k.2 (eventMatch (D.sliceAt k.1)
        (D.sliceAt (k.1 + 1)) (.crossing pos) hs x) := fun x hpx ↦ by
    change stepFun false D (sliceOfPort k.2 x) = _
    rw [stepFun_sliceOfPort false D k.2 x (by simp [hpx, isRight]),
      sliceOfPort_eventMatch_congr he hs]
  have hsp_ne : ∀ (a b : Fin (D.sliceAt k.1).length ⊕ Fin (D.sliceAt (k.1 + 1)).length),
      (sliceOfPort k.2 a = sliceOfPort k.2 b) ↔ a = b := fun a b ↦ by
    rcases a with ia | ja <;> rcases b with ib | jb <;> simp [sliceOfPort, Fin.ext_iff]
  have hd0_eq : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) =
      (D.sliceAt (k.1 + 1))[pos + 1]'(hp.2.1 ▸ hp.1) := by
    have h := hp.2.2 pos (Nat.lt_of_succ_lt hp.1)
      (by rw [hp.2.1]; exact eventMatch.swapAdj_lt hp.1 (Nat.lt_of_succ_lt hp.1))
    simp only [swapAdj_left] at h; exact h.symm
  have hd1_eq : (D.sliceAt k.1)[pos + 1]'hp.1 =
      (D.sliceAt (k.1 + 1))[pos]'(hp.2.1 ▸ Nat.lt_of_succ_lt hp.1) := by
    have h := hp.2.2 (pos + 1) hp.1 (by rw [hp.2.1]; exact eventMatch.swapAdj_lt hp.1 hp.1)
    simp only [swapAdj_right] at h; exact h.symm
  split_ifs with hsame
  · refine ⟨fun i hi hdt ↦ ?_, fun j hj hdf ↦ ?_⟩
    · have hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1))
          (.inl ⟨i, hi⟩) = .right := by simpa [portDir] using hdt
      have h0 := happly_in (.inl ⟨i, hi⟩) hpx
      dsimp only [crossingSwapAt] at h0; rw [hcp] at h0; dsimp only at h0
      change seifertPerm D (sliceOfPort k.2 (.inl ⟨i, hi⟩)) =
        sliceOfPort k.2 (.inr ⟨i, hp.2.1 ▸ hi⟩)
      rw [h0]
      by_cases hi0 : i = pos
      · subst i; have hd1 : (D.sliceAt k.1)[pos + 1]'hp.1 = .right := hsame ▸ hdt
        simp only [hdt, hd1, ↓reduceIte, Equiv.swap_apply_left]
        rw [hsw_step _ (by simpa [portDir] using hd1)]; simp [eventMatch, sliceOfPort]
      · by_cases hi1 : i = pos + 1
        · subst i
          have hd0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .right := hsame.trans hdt
          simp only [hd0, hdt, ↓reduceIte, Equiv.swap_apply_right]
          rw [hsw_step _ (by simpa [portDir] using hd0)]; simp [eventMatch, sliceOfPort]
        · rw [Equiv.swap_apply_of_ne_of_ne
            (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hi0])
            (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hi1]), hsw_step _ hpx]
          simp [eventMatch, swapAdj_def, hi0, hi1, sliceOfPort]
    · have hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1))
          (.inr ⟨j, hj⟩) = .right := by simp only [portDir, Fin.getElem_fin, hdf]; rfl
      have h0 := happly_in (.inr ⟨j, hj⟩) hpx
      dsimp only [crossingSwapAt] at h0; rw [hcp] at h0; dsimp only at h0
      change seifertPerm D (sliceOfPort k.2 (.inr ⟨j, hj⟩)) =
        sliceOfPort k.2 (.inl ⟨j, hp.2.1.symm ▸ hj⟩)
      rw [h0]
      by_cases hj0 : j = pos
      · subst j
        have hdf1 : (D.sliceAt k.1)[pos + 1]'hp.1 = .left := hd1_eq.trans hdf
        have hdf0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .left := hsame.trans hdf1
        simp only [hdf0, hdf1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_right]
        rw [hsw_step _ (by simp only [portDir, Fin.getElem_fin, hd0_eq.symm.trans hdf0]; rfl)]
        simp [eventMatch, sliceOfPort]
      · by_cases hj1 : j = pos + 1
        · subst j
          have hdf0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .left := hd0_eq.trans hdf
          have hdf1 : (D.sliceAt k.1)[pos + 1]'hp.1 = .left := hsame.symm.trans hdf0
          simp only [hdf0, hdf1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_left]
          rw [hsw_step _ (by simp only [portDir, Fin.getElem_fin, hd1_eq.symm.trans hdf1]; rfl)]
          simp [eventMatch, sliceOfPort]
        · rw [Equiv.swap_apply_of_ne_of_ne
            (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hj1])
            (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hj0]), hsw_step _ hpx]
          simp [eventMatch, swapAdj_def, hj0, hj1, sliceOfPort]
  · refine ⟨fun i hi hdt ↦ ?_, fun j hj hdf ↦ ?_⟩
    · have hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1))
          (.inl ⟨i, hi⟩) = .right := by simpa [portDir] using hdt
      have h0 := happly_in (.inl ⟨i, hi⟩) hpx
      dsimp only [crossingSwapAt] at h0; rw [hcp] at h0; dsimp only at h0
      split_ifs with hi0 hi1
      · subst i
        have hd1 : (D.sliceAt k.1)[pos + 1]'hp.1 = .left := by
          cases hc : (D.sliceAt k.1)[pos + 1]'hp.1
          · exact False.elim (hsame (hdt.trans hc.symm))
          · rfl
        change seifertPerm D (sliceOfPort k.2 (.inl ⟨pos, hi⟩)) =
          sliceOfPort k.2 (.inl ⟨pos + 1, hp.1⟩)
        rw [h0]; simp only [hdt, hd1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_left]
        have hpx' : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1))
            (.inr ⟨pos, hp.2.1 ▸ Nat.lt_of_succ_lt hp.1⟩) = .right := by
          simp only [portDir, Fin.getElem_fin, ← hd1_eq, hd1]; rfl
        rw [hsw_step _ hpx']; simp [eventMatch, sliceOfPort]
      · subst i
        have hd0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .left := by
          cases hc : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1)
          · exact False.elim (hsame (hc.trans hdt.symm))
          · rfl
        change seifertPerm D (sliceOfPort k.2 (.inl ⟨pos + 1, hi⟩)) =
          sliceOfPort k.2 (.inl ⟨pos, Nat.lt_of_succ_lt hp.1⟩)
        rw [h0]; simp only [hd0, hdt, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_right]
        have hpx' : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1))
            (.inr ⟨pos + 1, hp.2.1 ▸ hp.1⟩) = .right := by
          simp only [portDir, Fin.getElem_fin, ← hd0_eq, hd0]; rfl
        rw [hsw_step _ hpx']; simp [eventMatch, sliceOfPort]
      · change seifertPerm D (sliceOfPort k.2 (.inl ⟨i, hi⟩)) =
          sliceOfPort k.2 (.inr ⟨i, hp.2.1 ▸ hi⟩)
        rw [h0, Equiv.swap_apply_of_ne_of_ne
          (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hi0])
          (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hi1]), hsw_step _ hpx]
        simp [eventMatch, swapAdj_def, hi0, hi1, sliceOfPort]
    · have hpx : portDir (d := D.sliceAt k.1) (d' := D.sliceAt (k.1 + 1))
          (.inr ⟨j, hj⟩) = .right := by simp only [portDir, Fin.getElem_fin, hdf]; rfl
      have h0 := happly_in (.inr ⟨j, hj⟩) hpx
      dsimp only [crossingSwapAt] at h0; rw [hcp] at h0; dsimp only at h0
      by_cases hj_mem : j = pos ∨ j = pos + 1
      · simp only [hj_mem, ↓reduceIte]
        rcases hj_mem with hjp | hjp1
        · subst j
          have hd1 : (D.sliceAt k.1)[pos + 1]'hp.1 = .left := hd1_eq.trans hdf
          have hd0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .right := by
            cases hc : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1)
            · rfl
            · exact False.elim (hsame (hc.trans hd1.symm))
          simp only [↓reduceIte]
          refine ⟨by rw [hp.2.1]; exact hp.1, ?_, ?_⟩
          · change seifertPerm D (sliceOfPort k.2 (.inr ⟨pos, hj⟩)) =
              sliceOfPort k.2 (.inr ⟨pos + 1, by rw [hp.2.1]; exact hp.1⟩)
            rw [h0]; simp only [hd0, hd1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_right]
            rw [hsw_step _ (by simpa [portDir] using hd0)]; simp [eventMatch, sliceOfPort]
          · change portEventIdx D (seifertPerm D (sliceOfPort k.2 (.inr ⟨pos, hj⟩))) = k.1 + 1
            rw [h0]; simp only [hd0, hd1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_right]
            rw [hsw_step _ (by simpa [portDir] using hd0)]
            simp [eventMatch, sliceOfPort, portEventIdx, dirAtPoint, hd0_eq.symm.trans hd0]
        · subst j
          have hd0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .left := hd0_eq.trans hdf
          have hd1 : (D.sliceAt k.1)[pos + 1]'hp.1 = .right := by
            cases hc : (D.sliceAt k.1)[pos + 1]'hp.1
            · rfl
            · exact False.elim (hsame (hd0.trans hc.symm))
          simp only [Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte]
          refine ⟨by rw [hp.2.1]; exact Nat.lt_of_succ_lt hp.1, ?_, ?_⟩
          · change seifertPerm D (sliceOfPort k.2 (.inr ⟨pos + 1, hj⟩)) =
              sliceOfPort k.2 (.inr ⟨pos, by rw [hp.2.1]; exact Nat.lt_of_succ_lt hp.1⟩)
            rw [h0]; simp only [hd0, hd1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_left]
            rw [hsw_step _ (by simpa [portDir] using hd1)]; simp [eventMatch, sliceOfPort]
          · change portEventIdx D (seifertPerm D (sliceOfPort k.2 (.inr ⟨pos + 1, hj⟩))) = k.1 + 1
            rw [h0]; simp only [hd0, hd1, reduceCtorEq, ↓reduceIte, Equiv.swap_apply_left]
            rw [hsw_step _ (by simpa [portDir] using hd1)]
            simp [eventMatch, sliceOfPort, portEventIdx, dirAtPoint, hd1_eq.symm.trans hd1]
      · simp only [hj_mem, ↓reduceIte]; obtain ⟨hn0, hn1⟩ := not_or.mp hj_mem
        change seifertPerm D (sliceOfPort k.2 (.inr ⟨j, hj⟩)) =
          sliceOfPort k.2 (.inl ⟨j, hp.2.1.symm ▸ hj⟩)
        rw [h0, Equiv.swap_apply_of_ne_of_ne
          (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hn1])
          (by split_ifs <;> simp [hsp_ne, Fin.ext_iff, hn0]), hsw_step _ hpx]
        simp [eventMatch, swapAdj_def, hn0, hn1, sliceOfPort]

-- Non-degenerate witness: Chekanov-type fronts have `tb = 1, rot = 0` and satisfy the strong
-- Bennequin inequality.
example : thurstonBennequinNumber chekanovFrontOne = 1 ∧
    rotationNumber chekanovFrontOne = 0 ∧
    thurstonBennequinNumber chekanovFrontOne + (frontNegCrossingCount chekanovFrontOne : ℤ) ≤
      (frontCrossingCount chekanovFrontOne : ℤ) - (seifertCircleCount chekanovFrontOne : ℤ) :=
  ⟨rfl, rfl, tb_add_frontNegCrossingCount_le_seifert chekanovFrontOne⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
