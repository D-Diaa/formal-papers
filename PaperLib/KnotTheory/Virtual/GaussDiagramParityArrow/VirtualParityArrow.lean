module

public import PaperLib.KnotTheory.Virtual.GaussParity.Reidemeister
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Defs

import PaperLib.KnotTheory.Virtual.GaussParity.Linking
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Virtual Knot Index Polynomials and Manturov Gaussian Parity

This module develops the foundational definitions and invariants for `1`-component closed-circle
Gauss diagrams modulo Reidemeister moves (`Ω₁`, `Ω₂`, `Ω₃`, strictly increasing reparametrization,
and cyclic basepoint shift):

1. **Henrich--Turaev Index Polynomial and Kauffman's Odd Writhe** (`crossingIndex`, `indexPoly`):
   the crossing index `Ind(a; D)` agrees modulo `2` with Manturov's inner endpoint count
   `ν(a; D)` on well-formed diagrams, and `W_D(T) = ∑_{a ∈ D} σ(a)(T^{Ind(a; D)} - 1)` is a
   closed-`S¹` Reidemeister invariant satisfying `W_D(1) = 0`, `W_D(-1) = -2 w_odd(D)`, mirror
   reflection `W_{D*}(T) = -W_D(T⁻¹)`, and orientation reversal `W_{-D}(T) = W_D(T⁻¹)`.
2. **Manturov's Gaussian Parity Axioms and Parity Projection** (`IsManturovParity`,
   `gaussianParity`, `parityProjection`): verifies all five Manturov parity axioms for
   `gaussianParity` and defines the parity projection `Π(D)` retaining even crossings.

## Main declarations

* `KnotTheory.Virtual.inForwardArc`,
  `KnotTheory.Virtual.crossingIndex`,
  `KnotTheory.Virtual.indexPoly`,
  `KnotTheory.Virtual.mirrorDiagram`,
  `KnotTheory.Virtual.reverseDiagram`,
  `KnotTheory.Virtual.indexPoly_eq_of_closedCircleReidemeisterEquiv`,
  `KnotTheory.Virtual.eval_neg_one_indexPoly`,
  `KnotTheory.Virtual.indexPoly_mirrorDiagram`,
  `KnotTheory.Virtual.indexPoly_reverseDiagram`.
* `KnotTheory.Virtual.IsManturovParity`,
  `KnotTheory.Virtual.gaussianParity`,
  `KnotTheory.Virtual.isManturovParity_gaussianParity`,
  `KnotTheory.Virtual.parityProjection`.
-/

public section

namespace KnotTheory.Virtual

open PaperLib.KnotTheory.Virtual

/-! ### Part 1: Henrich--Turaev Index Polynomial and Kauffman's Odd Writhe -/

/-- Forward-arc indicator testing whether position `p` lies in the directed open arc from
`a.tailPos` to `a.headPos` along the closed circle. -/
def inForwardArc (a : GaussArrow 1) (p : ℕ) : Bool :=
  if a.tailPos < a.headPos then decide (a.tailPos < p ∧ p < a.headPos)
  else decide (p < a.headPos ∨ a.tailPos < p)

lemma inForwardArc_def (a : GaussArrow 1) (p : ℕ) :
    inForwardArc a p =
      if a.tailPos < a.headPos then decide (a.tailPos < p ∧ p < a.headPos)
      else decide (p < a.headPos ∨ a.tailPos < p) := by
  rfl

lemma inForwardArc_reparam {f : Fin 1 → ℕ → ℕ} (hf : StrictMono (f 0))
    (a : GaussArrow 1) (p : ℕ) :
    inForwardArc (a.reparam f) (f 0 p) = inForwardArc a p := by
  have hlt : ∀ x y : ℕ, f 0 x < f 0 y ↔ x < y := fun _ _ ↦ hf.lt_iff_lt
  simp only [inForwardArc_def, GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
    Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0, hlt]

private lemma inForwardArc_of_lt {a : GaussArrow 1} (h : a.tailPos < a.headPos) (p : ℕ) :
    inForwardArc a p = decide (a.tailPos < p ∧ p < a.headPos) := by
  rw [inForwardArc_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

private lemma inForwardArc_of_not_lt {a : GaussArrow 1} (h : ¬a.tailPos < a.headPos) (p : ℕ) :
    inForwardArc a p = decide (p < a.headPos ∨ a.tailPos < p) := by
  rw [inForwardArc_def, ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp))]

/-- Henrich--Turaev crossing index `Ind(a; D) ∈ ℤ` counting signed crossing arrows whose
endpoints enter and exit the forward arc of `a`. -/
def crossingIndex (a : GaussArrow 1) (D : GaussDiagram 1) : ℤ :=
  ∑ b ∈ D.erase a,
    b.signInt * ((if inForwardArc a b.tailPos then 1 else 0) -
      (if inForwardArc a b.headPos then 1 else 0))

lemma crossingIndex_def (a : GaussArrow 1) (D : GaussDiagram 1) :
    crossingIndex a D =
      ∑ b ∈ D.erase a,
        b.signInt * ((if inForwardArc a b.tailPos then 1 else 0) -
          (if inForwardArc a b.headPos then 1 else 0)) := by
  rfl

@[simp, grind =]
lemma crossingIndex_empty (a : GaussArrow 1) : crossingIndex a ∅ = 0 := by
  simp [crossingIndex_def]

lemma crossingIndex_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    (a : GaussArrow 1) (D : GaussDiagram 1) :
    crossingIndex (a.reparam f) (reparamDiagram f D) = crossingIndex a D := by
  have hinj := GaussArrow.reparam_injective (fun i ↦ (hf i).injective)
  rw [crossingIndex_def, reparamDiagram_def, ← Finset.image_erase hinj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), crossingIndex_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have htc : b.tailComp = 0 := Subsingleton.elim _ _
  have hhc : b.headComp = 0 := Subsingleton.elim _ _
  simp [htc, hhc, inForwardArc_reparam (hf 0)]

private lemma int_ite_sub_ite_mod_two (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : ℤ) else 0) - (if q then 1 else 0)) % 2 =
      ((if p then (1 : ℤ) else 0) + (if q then 1 else 0)) % 2 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma signInt_mul_mod_two (b : GaussArrow 1) (z : ℤ) :
    (b.signInt * z) % 2 = z % 2 := by
  rw [GaussArrow.signInt_def]
  cases b.isPositive <;> simp

/-- On any well-formed `1`-component diagram, the Henrich--Turaev crossing index agrees modulo `2`
with Manturov's inner endpoint count. -/
theorem crossingIndex_mod_two_eq {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {a : GaussArrow 1} (ha : a ∈ D) :
    crossingIndex a D % 2 = (innerEndpointCount a D : ℤ) % 2 := by
  have hne : a.tailPos ≠ a.headPos := fun hp ↦
    (GaussArrow.isNonDegenerate_iff a).mp (hD.isNonDegenerate ha) <|
      Prod.ext (Subsingleton.elim _ _) hp
  have hsum_mod : crossingIndex a D % 2 =
      (∑ b ∈ D.erase a,
        ((if inForwardArc a b.tailPos then (1 : ℤ) else 0) +
          (if inForwardArc a b.headPos then 1 else 0))) % 2 := by
    conv_lhs => rw [crossingIndex_def, Finset.sum_int_mod]
    conv_rhs => rw [Finset.sum_int_mod]
    refine congrArg (· % 2) (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [signInt_mul_mod_two, int_ite_sub_ite_mod_two]
  rw [hsum_mod]
  by_cases hlt : a.tailPos < a.headPos
  · have hind (p : ℕ) : (if inForwardArc a p = true then (1 : ℤ) else 0) =
        (innerPointIndicator a 0 p : ℤ) := by
      rw [inForwardArc_of_lt hlt, innerPointIndicator_def]
      simp only [Subsingleton.elim a.tailComp a.headComp, Subsingleton.elim a.headComp 0,
        true_and, min_eq_left hlt.le, max_eq_right hlt.le]
      by_cases hp : a.tailPos < p ∧ p < a.headPos <;> simp [hp]
    have hinner : (innerEndpointCount a D : ℤ) = ∑ b ∈ D.erase a,
        ((if inForwardArc a b.tailPos = true then (1 : ℤ) else 0) +
          (if inForwardArc a b.headPos = true then 1 else 0)) := by
      rw [innerEndpointCount_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [innerContrib_def, Nat.cast_add, Subsingleton.elim b.tailComp 0,
        Subsingleton.elim b.headComp 0, hind, hind]
    rw [hinner]
  · have hgt : a.headPos < a.tailPos := by omega
    have hout (p : ℕ) : (if inForwardArc a p = true then (1 : ℤ) else 0) =
        (outerPointIndicator a 0 p : ℤ) := by
      rw [inForwardArc_of_not_lt hlt, outerPointIndicator_def]
      simp only [Subsingleton.elim a.tailComp a.headComp, Subsingleton.elim a.headComp 0,
        true_and, min_eq_right hgt.le, max_eq_left hgt.le]
      by_cases hp : p < a.headPos ∨ a.tailPos < p <;> simp [hp]
    have houter : (outerEndpointCount a D : ℤ) = ∑ b ∈ D.erase a,
        ((if inForwardArc a b.tailPos = true then (1 : ℤ) else 0) +
          (if inForwardArc a b.headPos = true then 1 else 0)) := by
      rw [outerEndpointCount_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [outerContrib_def, Nat.cast_add, Subsingleton.elim b.tailComp 0,
        Subsingleton.elim b.headComp 0, hout, hout]
    have hpart := innerEndpointCount_add_outerEndpointCount (D := D)
      (Subsingleton.elim a.tailComp 0) (Subsingleton.elim a.headComp 0)
      (fun b hb ↦ hD.disjointEndpoints_of_mem_erase ha hb)
    have hsum2 : ∑ b ∈ D.erase a, endpointIncidence 0 b = 2 * (D.erase a).card := by
      simp [endpointIncidence_zero_one, mul_comm]
    rw [← houter]; omega

/-- On a well-formed `1`-component diagram, `crossingIndex a D` is even if and only if
`innerEndpointCount a D` is even. -/
theorem even_crossingIndex_iff_even_innerEndpointCount {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {a : GaussArrow 1} (ha : a ∈ D) :
    Even (crossingIndex a D) ↔ Even (innerEndpointCount a D) := by
  have hmod := crossingIndex_mod_two_eq hD ha
  rw [Int.even_iff, Nat.even_iff]
  omega

/-- Henrich--Turaev index polynomial `W_D(T) = ∑_{a ∈ D} σ(a) • (T^{Ind(a; D)} - 1) ∈ ℤ[T;T⁻¹]`. -/
noncomputable def indexPoly (D : GaussDiagram 1) : LaurentPolynomial ℤ :=
  ∑ a ∈ D, a.signInt • (LaurentPolynomial.T (crossingIndex a D) - 1)

lemma indexPoly_def (D : GaussDiagram 1) :
    indexPoly D = ∑ a ∈ D, a.signInt • (LaurentPolynomial.T (crossingIndex a D) - 1) := by
  rfl

@[simp, grind =]
lemma indexPoly_empty : indexPoly ∅ = 0 := by simp [indexPoly_def]

/-- Planar mirror reflection `D*` of a `1`-component Gauss diagram `D`, reversing every crossing
sign while preserving over/under strand assignments and cyclic traversal order. -/
def mirrorDiagram (D : GaussDiagram 1) : GaussDiagram 1 :=
  D.image fun a ↦ ⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩

lemma mirrorDiagram_def (D : GaussDiagram 1) :
    mirrorDiagram D =
      D.image fun a ↦ ⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩ := by
  rfl

@[simp, grind =]
lemma mirrorDiagram_empty : mirrorDiagram ∅ = ∅ := Finset.image_empty _

@[simp, grind =]
lemma mirrorDiagram_mirrorDiagram (D : GaussDiagram 1) :
    mirrorDiagram (mirrorDiagram D) = D := by
  ext a
  simp only [mirrorDiagram_def, Finset.mem_image]
  refine ⟨?_, fun ha ↦ ⟨⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩,
    ⟨a, ha, rfl⟩, by cases a; simp⟩⟩
  rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  cases b; simpa using hb

private lemma mirrorArrow_injective :
    Function.Injective fun a : GaussArrow 1 ↦
      (⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩ : GaussArrow 1) := by
  rintro ⟨tc₁, tp₁, hc₁, hp₁, s₁⟩ ⟨tc₂, tp₂, hc₂, hp₂, s₂⟩ h
  simp only [GaussArrow.mk.injEq, Bool.not_inj_iff] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Orientation reversal `-D` of a `1`-component Gauss diagram `D`, reversing cyclic position
order along the circle while preserving over/under strand assignments and crossing signs. -/
def reverseDiagram (D : GaussDiagram 1) : GaussDiagram 1 :=
  let M := D.sup fun a ↦ max a.tailPos a.headPos
  D.image fun a ↦ ⟨a.tailComp, M - a.tailPos, a.headComp, M - a.headPos, a.isPositive⟩

lemma reverseDiagram_def (D : GaussDiagram 1) :
    reverseDiagram D =
      let M := D.sup fun a ↦ max a.tailPos a.headPos
      D.image fun a ↦ ⟨a.tailComp, M - a.tailPos, a.headComp, M - a.headPos, a.isPositive⟩ := by
  rfl

@[simp, grind =]
lemma reverseDiagram_empty : reverseDiagram ∅ = ∅ := Finset.image_empty _

private lemma inForwardArc_eq_of_avoids {b : GaussArrow 1} {p q : ℕ}
    (hav : AvoidsSegment b 0 p q) :
    inForwardArc b p = inForwardArc b q := by
  have h1 := hav.1 (Subsingleton.elim b.tailComp 0)
  have h2 := hav.2 (Subsingleton.elim b.headComp 0)
  rw [inForwardArc_def, inForwardArc_def]
  rcases le_total p q with hpq | hpq
  · rw [min_eq_left hpq, max_eq_right hpq] at h1 h2
    split_ifs <;> simp only [decide_eq_decide]
    · exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
    · exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun _ ↦ by omega),
        fun h ↦ h.elim (fun _ ↦ by omega) (fun _ ↦ by omega)⟩
  · rw [min_eq_right hpq, max_eq_left hpq] at h1 h2
    split_ifs <;> simp only [decide_eq_decide]
    · exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
    · exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun _ ↦ by omega),
        fun h ↦ h.elim (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

private lemma inForwardArc_slide_avoids {a₁ a₂ : GaussArrow 1} {p : ℕ}
    (hdir : a₁.tailPos < a₁.headPos ↔ a₂.tailPos < a₂.headPos)
    (hpt : p < min a₁.tailPos a₂.tailPos ∨ max a₁.tailPos a₂.tailPos < p)
    (hph : p < min a₁.headPos a₂.headPos ∨ max a₁.headPos a₂.headPos < p) :
    inForwardArc a₁ p = inForwardArc a₂ p := by
  rw [inForwardArc_def, inForwardArc_def]
  have ht : p < a₁.tailPos ∧ p < a₂.tailPos ∨ a₁.tailPos < p ∧ a₂.tailPos < p := by
    rcases hpt with h | h <;> [left; right] <;> constructor <;> omega
  have hh : p < a₁.headPos ∧ p < a₂.headPos ∨ a₁.headPos < p ∧ a₂.headPos < p := by
    rcases hph with h | h <;> [left; right] <;> constructor <;> omega
  by_cases h1 : a₁.tailPos < a₁.headPos <;> by_cases h2 : a₂.tailPos < a₂.headPos
  · simp only [h1, h2, ↓reduceIte, decide_eq_decide]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
  · exact False.elim (h2 (hdir.mp h1))
  · exact False.elim (h1 (hdir.mpr h2))
  · simp only [h1, h2, ↓reduceIte, decide_eq_decide]
    exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun _ ↦ by omega),
      fun h ↦ h.elim (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

private lemma crossingIndex_omega1 {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) :
    crossingIndex a (insert a D) = 0 ∧
      ∀ b ∈ D, crossingIndex b (insert a D) = crossingIndex b D := by
  rcases h with ⟨haD, _, hne, hav⟩
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [crossingIndex_def, Finset.erase_insert haD]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb1 := (hav b hb).1 (Subsingleton.elim _ _)
    have hb2 := (hav b hb).2 (Subsingleton.elim _ _)
    have hfl (p : ℕ) (hp : p < min a.tailPos a.headPos ∨ max a.tailPos a.headPos < p) :
        inForwardArc a p = decide (a.headPos < a.tailPos) := by
      rw [inForwardArc_def]
      by_cases ha : a.tailPos < a.headPos <;> simp only [ha, ↓reduceIte, decide_eq_decide]
      · exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ by omega⟩
      · exact ⟨fun _ ↦ by omega, fun _ ↦ by rcases hp with _ | _ <;> [left; right] <;> omega⟩
    rw [hfl b.tailPos hb1, hfl b.headPos hb2, sub_self, mul_zero]
  · have hba : b ≠ a := fun heq ↦ haD (heq ▸ hb)
    rw [crossingIndex_def, Finset.erase_insert_of_ne hba.symm,
      Finset.sum_insert (fun hmem ↦ haD (Finset.mem_of_mem_erase hmem)), ← crossingIndex_def]
    have havb : AvoidsSegment b 0 a.tailPos a.headPos := by
      rw [← Subsingleton.elim a.tailComp 0]; exact hav b hb
    simp [inForwardArc_eq_of_avoids havb]

private lemma indexPoly_omega1 {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) : indexPoly (insert a D) = indexPoly D := by
  obtain ⟨ha0, hbg⟩ := crossingIndex_omega1 h
  rw [indexPoly_def, Finset.sum_insert h.1, ha0, LaurentPolynomial.T_zero, sub_self, smul_zero,
    zero_add, indexPoly_def]
  exact Finset.sum_congr rfl fun b hb ↦ by rw [hbg b hb]

private lemma indexPoly_omega2 {aPos aNeg : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsOmega2Pair aPos aNeg D) :
    indexPoly (insert aPos (insert aNeg D)) = indexPoly D := by
  rcases h with ⟨hpD, hnD, hsPos, hsNeg, _, _, _, _, hdisj, hav⟩
  have hds := hdisj (Subsingleton.elim _ _)
  have hpne : aPos ≠ aNeg := fun heq ↦ by
    have := congrArg GaussArrow.isPositive heq; rw [hsPos, hsNeg] at this; cases this
  have hp_not : aPos ∉ insert aNeg D := by simp [hpne, hpD]
  let D' := insert aPos (insert aNeg D)
  have hdir : aPos.tailPos < aPos.headPos ↔ aNeg.tailPos < aNeg.headPos := by
    rcases hds with ⟨_, _, hord | hord⟩ <;> exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hpair : crossingIndex aPos D' = crossingIndex aNeg D' := by
    rw [crossingIndex_def, Finset.erase_insert hp_not, Finset.sum_insert hnD,
      crossingIndex_def, Finset.erase_insert_of_ne hpne, Finset.erase_insert hnD,
      Finset.sum_insert hpD]
    have hmut : aNeg.signInt * ((if inForwardArc aPos aNeg.tailPos then (1 : ℤ) else 0) -
        (if inForwardArc aPos aNeg.headPos then 1 else 0)) =
        aPos.signInt * ((if inForwardArc aNeg aPos.tailPos then 1 else 0) -
        (if inForwardArc aNeg aPos.headPos then 1 else 0)) := by
      rw [GaussArrow.signInt_def, GaussArrow.signInt_def, hsPos, hsNeg]
      have hflip (x y : Bool) (h : x = !y) (u v : Bool) (h' : u = !v) :
          (-1 : ℤ) * ((if x = true then 1 else 0) - (if u = true then 1 else 0)) =
            1 * ((if y = true then 1 else 0) - (if v = true then 1 else 0)) := by
        subst h h'; cases y <;> cases v <;> simp
      refine hflip _ _ ?_ _ _ ?_
      · rcases hds with ⟨_, _, h12 | h21⟩
        · rw [inForwardArc_of_lt (a := aPos) (by omega), inForwardArc_of_lt (a := aNeg) (by omega)]
          have h1 : aNeg.tailPos < aPos.headPos := by omega
          have h2 : aPos.tailPos < aNeg.headPos := by omega
          by_cases ht : aPos.tailPos < aNeg.tailPos <;>
            simp [ht, h1, h2, show aNeg.tailPos < aPos.tailPos ↔ ¬aPos.tailPos < aNeg.tailPos by
              omega]
        · rw [inForwardArc_of_not_lt (a := aPos) (by omega),
            inForwardArc_of_not_lt (a := aNeg) (by omega)]
          have h1 : ¬aNeg.tailPos < aPos.headPos := by omega
          have h2 : ¬aPos.tailPos < aNeg.headPos := by omega
          by_cases ht : aPos.tailPos < aNeg.tailPos <;>
            simp [ht, h1, h2, show aNeg.tailPos < aPos.tailPos ↔ ¬aPos.tailPos < aNeg.tailPos by
              omega]
      · rcases hds with ⟨_, _, h12 | h21⟩
        · rw [inForwardArc_of_lt (a := aPos) (by omega), inForwardArc_of_lt (a := aNeg) (by omega)]
          have h1 : aPos.tailPos < aNeg.headPos := by omega
          have h2 : aNeg.tailPos < aPos.headPos := by omega
          by_cases hh : aNeg.headPos < aPos.headPos <;>
            simp [hh, h1, h2, show aPos.headPos < aNeg.headPos ↔ ¬aNeg.headPos < aPos.headPos by
              omega]
        · rw [inForwardArc_of_not_lt (a := aPos) (by omega),
            inForwardArc_of_not_lt (a := aNeg) (by omega)]
          have h1 : ¬aPos.tailPos < aNeg.headPos := by omega
          have h2 : ¬aNeg.tailPos < aPos.headPos := by omega
          by_cases hh : aNeg.headPos < aPos.headPos <;>
            simp [hh, h1, h2, show aPos.headPos < aNeg.headPos ↔ ¬aNeg.headPos < aPos.headPos by
              omega]
    rw [hmut]; congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨ht, hh⟩ := hav b hb
    rw [inForwardArc_slide_avoids hdir (ht.1 (Subsingleton.elim _ _))
      (hh.1 (Subsingleton.elim _ _)),
      inForwardArc_slide_avoids hdir (ht.2 (Subsingleton.elim _ _)) (hh.2 (Subsingleton.elim _ _))]
  rw [indexPoly_def, Finset.sum_insert hp_not, Finset.sum_insert hnD, ← add_assoc]
  have hcancel : aPos.signInt • (LaurentPolynomial.T (crossingIndex aPos D') - 1) +
      aNeg.signInt • (LaurentPolynomial.T (crossingIndex aNeg D') - 1) =
        (0 : LaurentPolynomial ℤ) := by
    simp [← hpair, GaussArrow.signInt_def, hsPos, hsNeg]
  rw [hcancel, zero_add, indexPoly_def]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨ht, hh⟩ := hav b hb
  have ht0 : AvoidsSegment b 0 aPos.tailPos aNeg.tailPos := by
    rw [← Subsingleton.elim aPos.tailComp 0]; exact ht
  have hh0 : AvoidsSegment b 0 aPos.headPos aNeg.headPos := by
    rw [← Subsingleton.elim aPos.headComp 0]; exact hh
  have hbp : aPos ≠ b := fun heq ↦ hpD (heq.symm ▸ hb)
  have hbn : aNeg ≠ b := fun heq ↦ hnD (heq.symm ▸ hb)
  have hpa : aPos ∉ insert aNeg (D.erase b) := fun hm ↦
    (Finset.mem_insert.mp hm).elim hpne fun hm' ↦ hpD (Finset.mem_of_mem_erase hm')
  have h_eq : crossingIndex b D' = crossingIndex b D := by
    rw [crossingIndex_def, Finset.erase_insert_of_ne hbp, Finset.erase_insert_of_ne hbn,
      Finset.sum_insert hpa, Finset.sum_insert (fun hm ↦ hnD (Finset.mem_of_mem_erase hm)),
      ← add_assoc, ← crossingIndex_def, GaussArrow.signInt_def, GaussArrow.signInt_def,
      hsPos, hsNeg, inForwardArc_eq_of_avoids ht0, inForwardArc_eq_of_avoids hh0]
    simp
  rw [h_eq]

private lemma omega3_sign_pair_cancel {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (hc : Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃) :
    segmentSign p₂ q₂ * (if s₂₃ then (1 : ℤ) else -1) =
      segmentSign p₁ q₁ * (if s₁₃ then (1 : ℤ) else -1) ∧
    segmentSign p₂ q₂ * (if s₁₂ then (1 : ℤ) else -1) =
      segmentSign p₃ q₃ * (if s₁₃ then (1 : ℤ) else -1) ∧
    segmentSign p₁ q₁ * (if s₁₂ then (1 : ℤ) else -1) =
      segmentSign p₃ q₃ * (if s₂₃ then (1 : ℤ) else -1) := by
  rcases hc with ⟨h1, h2⟩; dsimp only at h1 h2
  have h3 : segmentSign p₁ q₁ * segmentSign p₂ q₂ * (if s₁₂ then (1 : ℤ) else -1) =
      segmentSign p₁ q₁ * segmentSign p₃ q₃ * (if s₁₃ then (1 : ℤ) else -1) := h1.trans h2
  simp only [segmentSign_def] at h1 h2 h3 ⊢
  split_ifs at h1 h2 h3 ⊢ <;> omega

private lemma inForwardArc_diff_endpoints {p₁ q₁ p₂ q₂ : ℕ} {s : Bool}
    (hds : DisjointSegments p₁ q₁ p₂ q₂) :
    ((if inForwardArc ⟨0, p₁, 0, p₂, s⟩ q₁ then (1 : ℤ) else 0) -
      (if inForwardArc ⟨0, q₁, 0, q₂, s⟩ p₁ then 1 else 0) = segmentSign p₁ q₁) ∧
    ((if inForwardArc ⟨0, p₁, 0, p₂, s⟩ q₂ then (1 : ℤ) else 0) -
      (if inForwardArc ⟨0, q₁, 0, q₂, s⟩ p₂ then 1 else 0) = -segmentSign p₂ q₂) := by
  rcases hds with ⟨hp1, hp2, h12 | h21⟩ <;> simp only [inForwardArc_def, segmentSign_def]
  · simp only [show p₁ < p₂ by omega, show q₁ < q₂ by omega, ↓reduceIte]
    constructor <;> split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega
  · simp only [show ¬p₁ < p₂ by omega, show ¬q₁ < q₂ by omega, ↓reduceIte]
    constructor <;> split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega

private lemma sum_triple {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} {s : Finset α} (f : α → β)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) :
    ∑ x ∈ insert a (insert b (insert c s)), f x = f a + f b + f c + ∑ x ∈ s, f x := by
  rw [Finset.sum_insert (by simp [hab, hac, ha]), Finset.sum_insert (by simp [hbc, hb]),
    Finset.sum_insert hc, add_assoc, add_assoc]

private lemma sum_erase_triple_1 {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} {s : Finset α} (f : α → β)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) :
    ∑ x ∈ (insert a (insert b (insert c s))).erase a, f x = f b + f c + ∑ x ∈ s, f x := by
  rw [Finset.erase_insert (by simp [hab, hac, ha]), Finset.sum_insert (by simp [hbc, hb]),
    Finset.sum_insert hc, add_assoc]

private lemma sum_erase_triple_2 {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} {s : Finset α} (f : α → β)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) :
    ∑ x ∈ (insert a (insert b (insert c s))).erase b, f x = f a + f c + ∑ x ∈ s, f x := by
  have h1 : (insert a (insert b (insert c s))).erase b = insert a (insert c s) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert]; constructor <;> intro h
    · rcases h with ⟨_, rfl | rfl | rfl | h⟩ <;> tauto
    · rcases h with rfl | rfl | h <;> [exact ⟨hab, Or.inl rfl⟩;
        exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩;
        exact ⟨fun h0 ↦ hb (h0 ▸ h), Or.inr (Or.inr (Or.inr h))⟩]
  rw [h1, Finset.sum_insert (by simp [hac, ha]), Finset.sum_insert hc, add_assoc]

private lemma sum_erase_triple_3 {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} {s : Finset α} (f : α → β)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) :
    ∑ x ∈ (insert a (insert b (insert c s))).erase c, f x = f a + f b + ∑ x ∈ s, f x := by
  have h1 : (insert a (insert b (insert c s))).erase c = insert a (insert b s) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert]; constructor <;> intro h
    · rcases h with ⟨_, rfl | rfl | rfl | h⟩ <;> tauto
    · rcases h with rfl | rfl | h <;> [exact ⟨hac, Or.inl rfl⟩;
        exact ⟨hbc, Or.inr (Or.inl rfl)⟩;
        exact ⟨fun h0 ↦ hc (h0 ▸ h), Or.inr (Or.inr (Or.inr h))⟩]
  rw [h1, Finset.sum_insert (by simp [hab, ha]), Finset.sum_insert hb, add_assoc]

private lemma sum_erase_triple_mem {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c y : α} {s : Finset α} (f : α → β) (hy : y ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) :
    ∑ x ∈ (insert a (insert b (insert c s))).erase y, f x =
      f a + f b + f c + ∑ x ∈ s.erase y, f x := by
  have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
  have hyb : y ≠ b := fun h ↦ hb (h ▸ hy)
  have hyc : y ≠ c := fun h ↦ hc (h ▸ hy)
  have h1 : (insert a (insert b (insert c s))).erase y =
      insert a (insert b (insert c (s.erase y))) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert]
    exact ⟨by rintro ⟨hx, rfl | rfl | rfl | h⟩ <;> tauto,
      by rintro (rfl | rfl | rfl | ⟨hx, h⟩); exacts [⟨hya.symm, Or.inl rfl⟩,
        ⟨hyb.symm, Or.inr (Or.inl rfl)⟩, ⟨hyc.symm, Or.inr (Or.inr (Or.inl rfl))⟩,
        ⟨hx, Or.inr (Or.inr (Or.inr h))⟩]⟩
  rw [h1]
  exact sum_triple f hab hac hbc (fun h ↦ ha (Finset.mem_of_mem_erase h))
    (fun h ↦ hb (Finset.mem_of_mem_erase h)) (fun h ↦ hc (Finset.mem_of_mem_erase h))

private lemma segmentSign_swap {p q : ℕ} (hne : p ≠ q) :
    segmentSign q p = -segmentSign p q := by
  rw [segmentSign_def, segmentSign_def]; split_ifs <;> omega

private lemma disjointSegments_dir {p₁ q₁ p₂ q₂ : ℕ} (hds : DisjointSegments p₁ q₁ p₂ q₂) :
    p₁ < p₂ ↔ q₁ < q₂ := by
  rcases hds with ⟨_, _, hord | hord⟩ <;> exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma inForwardArc_slide_pair {x₁ y₁ x₂ y₂ z w : ℕ} {s : Bool}
    (h12 : DisjointSegments x₁ y₁ x₂ y₂) (h13 : DisjointSegments x₁ y₁ z w)
    (h23 : DisjointSegments x₂ y₂ z w) :
    inForwardArc ⟨(0 : Fin 1), x₁, 0, x₂, s⟩ w =
      inForwardArc ⟨(0 : Fin 1), y₁, 0, y₂, s⟩ z := by
  have hz : AvoidsSegment ⟨(0 : Fin 1), y₁, 0, y₂, s⟩ 0 w z := by
    rcases h13 with ⟨_, _, _⟩; rcases h23 with ⟨_, _, _⟩
    exact ⟨fun _ ↦ by dsimp only; omega, fun _ ↦ by dsimp only; omega⟩
  refine (inForwardArc_slide_avoids (disjointSegments_dir h12) ?_ ?_).trans
    (inForwardArc_eq_of_avoids hz) <;>
  · rcases h13 with ⟨_, _, _⟩; rcases h23 with ⟨_, _, _⟩; dsimp only; omega

private lemma sum_bg_crossingIndex_slide {D₀ : GaussDiagram 1} {x₁ y₁ x₂ y₂ : ℕ} {s : Bool}
    (hdir : x₁ < x₂ ↔ y₁ < y₂)
    (hav : ∀ b ∈ D₀, AvoidsSegment b 0 x₁ y₁ ∧ AvoidsSegment b 0 x₂ y₂) :
    ∑ b ∈ D₀, b.signInt *
        ((if inForwardArc ⟨(0 : Fin 1), x₁, 0, x₂, s⟩ b.tailPos then (1 : ℤ) else 0) -
        (if inForwardArc ⟨(0 : Fin 1), x₁, 0, x₂, s⟩ b.headPos then 1 else 0)) =
      ∑ b ∈ D₀, b.signInt *
        ((if inForwardArc ⟨(0 : Fin 1), y₁, 0, y₂, s⟩ b.tailPos then 1 else 0) -
        (if inForwardArc ⟨(0 : Fin 1), y₁, 0, y₂, s⟩ b.headPos then 1 else 0)) := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨h1, h2⟩ := hav b hb
  rw [inForwardArc_slide_avoids (a₁ := ⟨(0 : Fin 1), x₁, 0, x₂, s⟩)
      (a₂ := ⟨(0 : Fin 1), y₁, 0, y₂, s⟩) hdir
      (h1.1 (Subsingleton.elim _ _)) (h2.1 (Subsingleton.elim _ _)),
    inForwardArc_slide_avoids (a₁ := ⟨(0 : Fin 1), x₁, 0, x₂, s⟩)
      (a₂ := ⟨(0 : Fin 1), y₁, 0, y₂, s⟩) hdir
      (h1.2 (Subsingleton.elim _ _)) (h2.2 (Subsingleton.elim _ _))]

private lemma indexPoly_omega3 {D D' : GaussDiagram 1} (h : IsOmega3Move D D') :
    indexPoly D = indexPoly D' := by
  rcases h with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, hrest⟩
  dsimp only at hrest
  have hc1 : c₁ = 0 := Subsingleton.elim _ _; subst hc1
  have hc2 : c₂ = 0 := Subsingleton.elim _ _; subst hc2
  have hc3 : c₃ = 0 := Subsingleton.elim _ _; subst hc3
  set a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩; set a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
  set a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩; set a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩; set a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
  rcases hrest with ⟨hD, hD', ha12, ha23, ha13, ha'12, ha'23, ha'13,
    hp1, hp2, hp3, hds12, hds23, hds13, hcoh, hav⟩
  have h12 := hds12 rfl; have h23 := hds23 rfl; have h13 := hds13 rfl
  have hne₁₂_₂₃ : a₁₂ ≠ a₂₃ := fun heq ↦ by
    rcases h12 with ⟨_, _, _⟩; have : p₁ = q₂ := congrArg GaussArrow.tailPos heq; omega
  have hne'₁₂_₂₃ : a'₁₂ ≠ a'₂₃ := fun heq ↦ by
    rcases h12 with ⟨_, _, _⟩; have : q₁ = p₂ := congrArg GaussArrow.tailPos heq; omega
  have hne₁₂_₁₃ : a₁₂ ≠ a₁₃ := fun heq ↦ hp1 (congrArg GaussArrow.tailPos heq)
  have hne₂₃_₁₃ : a₂₃ ≠ a₁₃ := fun heq ↦ hp3.symm (congrArg GaussArrow.headPos heq)
  have hne'₁₂_₁₃ : a'₁₂ ≠ a'₁₃ := fun heq ↦ hp1.symm (congrArg GaussArrow.tailPos heq)
  have hne'₂₃_₁₃ : a'₂₃ ≠ a'₁₃ := fun heq ↦ hp3 (congrArg GaussArrow.headPos heq)
  obtain ⟨hc_23_13, hc_12_13, hc_12_23⟩ := omega3_sign_pair_cancel hcoh
  have hbg_idx (b : GaussArrow 1) (hb : b ∈ D₀) : crossingIndex b D = crossingIndex b D' := by
    rw [crossingIndex_def, hD, sum_erase_triple_mem _ hb hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
      crossingIndex_def, hD', sum_erase_triple_mem _ hb hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃
        ha'12 ha'23 ha'13]
    obtain ⟨hav1, hav2, hav3⟩ := hav b hb
    simp only [a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, GaussArrow.signInt_mk,
      inForwardArc_eq_of_avoids hav1, inForwardArc_eq_of_avoids hav2,
      inForwardArc_eq_of_avoids hav3]
  have hidx_12 : crossingIndex a₁₂ D = crossingIndex a'₁₂ D' := by
    rw [crossingIndex_def, hD, sum_erase_triple_1 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
      crossingIndex_def, hD', sum_erase_triple_1 _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃ ha'12 ha'23 ha'13,
      sum_bg_crossingIndex_slide (disjointSegments_dir h12) (fun b hb ↦ ⟨(hav b hb).1,
        (hav b hb).2.1⟩)]
    have hp3_1 := inForwardArc_slide_pair (s := s₁₂) h12 h13 h23
    have hp3_2 := inForwardArc_slide_pair (s := s₁₂) h12 h13.swap_right h23.swap_right
    obtain ⟨hdt, hdh⟩ := inForwardArc_diff_endpoints (s := s₁₂) h12
    simp only [a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, GaussArrow.signInt_mk] at hp3_1 hp3_2 ⊢
    rw [← hp3_1, ← hp3_2]; cases s₂₃ <;> cases s₁₃ <;> simp at hc_23_13 ⊢ <;> linarith
  have hidx_23 : crossingIndex a₂₃ D = crossingIndex a'₂₃ D' := by
    rw [crossingIndex_def, hD, sum_erase_triple_2 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
      crossingIndex_def, hD', sum_erase_triple_2 _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃ ha'12 ha'23 ha'13,
      sum_bg_crossingIndex_slide (disjointSegments_dir h23.swap_left.swap_right)
        (fun b hb ↦ ⟨(hav b hb).2.1.swap, (hav b hb).2.2.swap⟩)]
    have hp1_1 := inForwardArc_slide_pair (s := s₂₃) h23.swap_left.swap_right h12.symm.swap_left
      h13.symm.swap_left
    have hp1_2 := inForwardArc_slide_pair (s :=
      s₂₃) h23.swap_left.swap_right h12.symm.swap_left.swap_right
      h13.symm.swap_left.swap_right
    obtain ⟨hdt, hdh⟩ := inForwardArc_diff_endpoints (s := s₂₃) h23.swap_left.swap_right
    have hsw2 := segmentSign_swap hp2; have hsw3 := segmentSign_swap hp3
    simp only [a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, GaussArrow.signInt_mk] at hp1_1 hp1_2 ⊢
    rw [← hp1_1, ← hp1_2]; cases s₁₂ <;> cases s₁₃ <;> simp at hc_12_13 ⊢ <;> linarith
  have hidx_13 : crossingIndex a₁₃ D = crossingIndex a'₁₃ D' := by
    rw [crossingIndex_def, hD, sum_erase_triple_3 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
      crossingIndex_def, hD', sum_erase_triple_3 _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃ ha'12 ha'23 ha'13,
      sum_bg_crossingIndex_slide (disjointSegments_dir h13.swap_left)
        (fun b hb ↦ ⟨(hav b hb).1.swap, (hav b hb).2.2⟩)]
    have hp2_1 := inForwardArc_slide_pair (s := s₁₃) h13.swap_left h12.swap_left h23.symm
    have hp2_2 := inForwardArc_slide_pair (s := s₁₃) h13.swap_left
      h12.swap_left.swap_right h23.symm.swap_right
    obtain ⟨hdt, hdh⟩ := inForwardArc_diff_endpoints (s := s₁₃) h13.swap_left
    have hsw := segmentSign_swap hp1
    simp only [a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, GaussArrow.signInt_mk] at hp2_1 hp2_2 ⊢
    rw [← hp2_1, ← hp2_2]; cases s₁₂ <;> cases s₂₃ <;> simp at hc_12_23 ⊢ <;> linarith
  rw [indexPoly_def, hD, sum_triple _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
    indexPoly_def, hD', sum_triple _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃ ha'12 ha'23 ha'13]
  simp only [← hD, ← hD']
  rw [show a₁₂.signInt = a'₁₂.signInt from rfl, show a₂₃.signInt = a'₂₃.signInt from rfl,
    show a₁₃.signInt = a'₁₃.signInt from rfl, hidx_12, hidx_23, hidx_13,
    Finset.sum_congr rfl fun b hb ↦ by rw [hbg_idx b hb]]

private lemma inForwardArc_cyclicShift {pMin pMax : ℕ} (hp : pMin < pMax)
    {a : GaussArrow 1} (ha_ne : a.tailPos ≠ a.headPos)
    (hat : pMin ≤ a.tailPos ∧ a.tailPos < pMax) (hah : pMin ≤ a.headPos ∧ a.headPos < pMax)
    {p : ℕ} (hp_bnd : pMin ≤ p ∧ p < pMax) (hpt : p ≠ a.tailPos) (hph : p ≠ a.headPos) :
    inForwardArc (a.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax))
      (cyclicShiftCoord (0 : Fin 1) pMin pMax 0 p) = inForwardArc a p := by
  rw [inForwardArc_def, inForwardArc_def, GaussArrow.tailPos_reparam,
    GaussArrow.headPos_reparam, Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
    cyclicShiftCoord_def, cyclicShiftCoord_def, cyclicShiftCoord_def]
  by_cases hat0 : a.tailPos = pMin
  · have hnt1 : ¬a.headPos = pMin := by omega
    have hnt2 : ¬p = pMin := by omega
    simp only [hat0, hnt1, hnt2, and_true, and_false, ↓reduceIte,
      show ¬pMax < a.headPos by omega, show pMin < a.headPos by omega, decide_eq_decide]
    exact ⟨fun h ↦ ⟨by omega, h.elim id (fun _ ↦ by omega)⟩, fun h ↦ Or.inl h.2⟩
  · by_cases hah0 : a.headPos = pMin
    · have hnt2 : ¬p = pMin := by omega
      simp only [hat0, hah0, hnt2, and_true, and_false, ↓reduceIte,
        show a.tailPos < pMax by omega, show ¬a.tailPos < pMin by omega, decide_eq_decide]
      exact ⟨fun h ↦ Or.inr h.1, fun h ↦ ⟨h.elim (fun _ ↦ by omega) id, by omega⟩⟩
    · by_cases hp0 : p = pMin
      · simp only [hat0, hah0, hp0, and_true, and_false, ↓reduceIte]
        by_cases hth : a.tailPos < a.headPos <;> simp only [hth, ↓reduceIte, decide_eq_decide]
        · exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ ⟨by omega, by omega⟩⟩
        · exact ⟨fun _ ↦ Or.inl (by omega), fun _ ↦ Or.inr (by omega)⟩
      · simp [hat0, hah0, hp0]

private lemma finset_erase_image_injOn {α : Type*} [DecidableEq α] {f : α → α} {s : Finset α}
    {a : α} (ha : a ∈ s) (hinj : Set.InjOn f s) :
    (s.image f).erase (f a) = (s.erase a).image f := by
  ext y; simp only [Finset.mem_erase, Finset.mem_image]
  exact ⟨fun ⟨hne, b, hb, hby⟩ ↦ ⟨b, ⟨fun hba ↦ hne (by rw [← hby, hba]), hb⟩, hby⟩,
    fun ⟨b, ⟨hba, hb⟩, hby⟩ ↦ ⟨fun hya ↦ hba (hinj hb ha (hby.trans hya)), b, hb, hby⟩⟩

private lemma indexPoly_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) :
    indexPoly (cyclicBasepointShift 0 pMin pMax D) = indexPoly D := by
  let τ := GaussArrow.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax)
  have hinj : Set.InjOn τ (D : Set (GaussArrow 1)) := by
    rintro a ha b hb heq; by_contra hne
    have h1 := h.2.2 a ha; have h2 := h.2.2 b hb
    have htp := congrArg GaussArrow.tailPos heq
    simp only [τ, GaussArrow.tailPos_reparam, Subsingleton.elim a.tailComp 0,
      Subsingleton.elim b.tailComp 0, cyclicShiftCoord_def] at htp
    have := h1.1 (Subsingleton.elim _ _); have := h2.1 (Subsingleton.elim _ _)
    have hdt : a.tailPos ≠ b.tailPos := fun hp ↦
      (h.1.2 a ha b hb hne).1 (Prod.ext (Subsingleton.elim _ _) hp)
    split_ifs at htp <;> omega
  rw [indexPoly_def, cyclicBasepointShift_def, reparamDiagram_def, Finset.sum_image hinj,
    indexPoly_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hidx : crossingIndex (τ a) (D.image τ) = crossingIndex a D := by
    rw [crossingIndex_def, finset_erase_image_injOn ha hinj,
      Finset.sum_image (hinj.mono fun _ hx ↦ Finset.mem_of_mem_erase hx), crossingIndex_def]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have ha_ne : a.tailPos ≠ a.headPos := fun hp ↦
      (GaussArrow.isNonDegenerate_iff a).mp (h.1.isNonDegenerate ha) <|
        Prod.ext (Subsingleton.elim _ _) hp
    have hdisj := h.1.disjointEndpoints_of_mem_erase ha hb
    have ha_b := h.2.2 a ha; have hb_b := h.2.2 b (Finset.mem_of_mem_erase hb)
    have htb : (τ b).tailPos = cyclicShiftCoord (0 : Fin 1) pMin pMax 0 b.tailPos := by
      simp [τ, GaussArrow.tailPos_reparam, Subsingleton.elim b.tailComp 0]
    have hhb : (τ b).headPos = cyclicShiftCoord (0 : Fin 1) pMin pMax 0 b.headPos := by
      simp [τ, GaussArrow.headPos_reparam, Subsingleton.elim b.headComp 0]
    rw [show (τ b).signInt = b.signInt from GaussArrow.signInt_reparam _ b, htb, hhb,
      inForwardArc_cyclicShift h.2.1 ha_ne (ha_b.1 (Subsingleton.elim _ _))
        (ha_b.2 (Subsingleton.elim _ _)) (hb_b.1 (Subsingleton.elim _ _))
        (fun hp ↦ hdisj.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
        (fun hp ↦ hdisj.2.2.1.symm (Prod.ext (Subsingleton.elim _ _) hp)),
      inForwardArc_cyclicShift h.2.1 ha_ne (ha_b.1 (Subsingleton.elim _ _))
        (ha_b.2 (Subsingleton.elim _ _)) (hb_b.2 (Subsingleton.elim _ _))
        (fun hp ↦ hdisj.2.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
        (fun hp ↦ hdisj.2.2.2.symm (Prod.ext (Subsingleton.elim _ _) hp))]
  rw [show (τ a).signInt = a.signInt from GaussArrow.signInt_reparam _ a, hidx]

/-- Closed-`S¹` Reidemeister invariance of the Henrich--Turaev index polynomial. -/
theorem indexPoly_eq_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') : indexPoly D = indexPoly D' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ofBased hb =>
    induction hb with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | omega1 h₁ => exact (indexPoly_omega1 h₁).symm
    | omega2 h₂ => exact (indexPoly_omega2 h₂).symm
    | omega3 h₃ => exact indexPoly_omega3 h₃
    | reparam hf =>
      simp only [indexPoly_def]
      have hinj := GaussArrow.reparam_injective (fun i ↦ (hf i).injective)
      rw [reparamDiagram_def, Finset.sum_image (fun _ _ _ _ heq ↦ hinj heq)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← reparamDiagram_def, crossingIndex_reparamDiagram hf, GaussArrow.signInt_reparam]
  | cyclicShift hsh => exact (indexPoly_cyclicBasepointShift hsh).symm

/-- Evaluating `W_D(T)` at `T = 1` always gives `0`. -/
@[simp, grind =]
theorem eval_one_indexPoly (D : GaussDiagram 1) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (indexPoly D) = 0 := by
  rw [indexPoly_def, map_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, map_sub, LaurentPolynomial.eval₂_T,
      one_zpow, Units.val_one, map_one, sub_self, mul_zero]

private lemma neg_one_zpow_of_even {n : ℤ} (h : Even n) : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = 1 := by
  rcases h with ⟨k, rfl⟩
  rw [← two_mul, zpow_mul, show ((-1 : ℤˣ) ^ (2 : ℤ) : ℤˣ) = 1 from by decide,
    one_zpow, Units.val_one]

private lemma neg_one_zpow_of_odd {n : ℤ} (h : Odd n) : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = -1 := by
  rcases h with ⟨k, rfl⟩
  rw [zpow_add, zpow_mul, show ((-1 : ℤˣ) ^ (2 : ℤ) : ℤˣ) = 1 from by decide,
    one_zpow, one_mul, zpow_one, Units.val_neg, Units.val_one]

/-- Evaluating `W_D(T)` at `T = -1` on a well-formed diagram recovers `-2 * w_odd(D)`. -/
theorem eval_neg_one_indexPoly {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (indexPoly D) = -2 * oddParityWrithe D := by
  rw [indexPoly_def, map_sum, oddParityWrithe_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    map_sub, LaurentPolynomial.eval₂_T, map_one]
  have hmod : crossingIndex a D % 2 = (innerEndpointCount a D : ℤ) % 2 :=
    crossingIndex_mod_two_eq hD ha
  by_cases hodd : Odd (innerEndpointCount a D)
  · have hind : Odd (crossingIndex a D) := by
      rw [Nat.odd_iff] at hodd; rw [Int.odd_iff]; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hodd), neg_one_zpow_of_odd hind]
    ring
  · have heven : Even (crossingIndex a D) := by
      rw [Nat.not_odd_iff_even, Nat.even_iff] at hodd; rw [Int.even_iff]; omega
    rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hodd hp), neg_one_zpow_of_even heven]
    ring

/-- Planar mirror reflection sends `W_D(T)` to `-W_D(T⁻¹)`. -/
theorem indexPoly_mirrorDiagram (D : GaussDiagram 1) :
    indexPoly (mirrorDiagram D) = -LaurentPolynomial.invert (indexPoly D) := by
  let f : GaussArrow 1 → GaussArrow 1 :=
    fun a ↦ ⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩
  have hmir : ∀ a : GaussArrow 1, (f a).signInt = -a.signInt := fun a ↦ by
    cases h : a.isPositive <;> simp [f, GaussArrow.signInt_def, h]
  have hidx (a : GaussArrow 1) : crossingIndex (f a) (mirrorDiagram D) = -crossingIndex a D := by
    rw [crossingIndex_def, mirrorDiagram_def, ← Finset.image_erase mirrorArrow_injective,
      Finset.sum_image (fun _ _ _ _ heq ↦ mirrorArrow_injective heq),
      crossingIndex_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinf : ∀ p, inForwardArc (f a) p = inForwardArc a p := fun _ ↦ rfl
    simp only [hmir, hinf, f]; ring
  rw [indexPoly_def, mirrorDiagram_def,
    Finset.sum_image (fun _ _ _ _ heq ↦ mirrorArrow_injective heq), indexPoly_def,
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mirrorDiagram_def, hmir, hidx, map_zsmul, map_sub, LaurentPolynomial.invert_T, map_one]
  simp only [zsmul_eq_mul, Int.cast_neg, neg_mul]

/-- Orientation reversal sends `W_D(T)` to `W_D(T⁻¹)` on well-formed diagrams. -/
theorem indexPoly_reverseDiagram {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    indexPoly (reverseDiagram D) = LaurentPolynomial.invert (indexPoly D) := by
  let M := D.sup fun a ↦ max a.tailPos a.headPos
  let r : GaussArrow 1 → GaussArrow 1 :=
    fun a ↦ ⟨a.tailComp, M - a.tailPos, a.headComp, M - a.headPos, a.isPositive⟩
  have hbnd {a : GaussArrow 1} (ha : a ∈ D) : a.tailPos ≤ M ∧ a.headPos ≤ M :=
    have hle : max a.tailPos a.headPos ≤ M := Finset.le_sup (f :=
      fun x ↦ max x.tailPos x.headPos) ha
    ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  have hinj : Set.InjOn r (D : Set (GaussArrow 1)) := by
    intro a ha b hb heq
    have ha_b := hbnd ha; have hb_b := hbnd hb
    simp only [r, GaussArrow.mk.injEq] at heq
    rcases heq with ⟨hc1, htp, hc2, hhp, hs⟩
    exact GaussArrow.ext hc1 (by omega) hc2 (by omega) hs
  have hidx {a : GaussArrow 1} (ha : a ∈ D) :
      crossingIndex (r a) (reverseDiagram D) = -crossingIndex a D := by
    rw [crossingIndex_def, reverseDiagram_def, finset_erase_image_injOn ha hinj,
      Finset.sum_image (hinj.mono fun _ hx ↦ Finset.mem_of_mem_erase hx), crossingIndex_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have ha_b := hbnd ha; have hb_b := hbnd (Finset.mem_of_mem_erase hb)
    have ha_ne : a.tailPos ≠ a.headPos := fun hp ↦
      (GaussArrow.isNonDegenerate_iff a).mp (hD.isNonDegenerate ha) <|
        Prod.ext (Subsingleton.elim _ _) hp
    have hdisj := hD.disjointEndpoints_of_mem_erase ha hb
    have hflip {p : ℕ} (hp_le : p ≤ M) (hpt : p ≠ a.tailPos) (hph : p ≠ a.headPos) :
        inForwardArc (r a) (M - p) = !inForwardArc a p := by
      have ha_t := ha_b.1; have ha_h := ha_b.2
      rw [inForwardArc_def, inForwardArc_def]; dsimp only [r]
      split_ifs
      · exfalso; omega
      · by_cases hA : p < a.headPos ∨ a.tailPos < p
        · rw [decide_eq_true hA]; simp only [Bool.not_true, decide_eq_false_iff_not]; omega
        · rw [decide_eq_false hA]; simp only [Bool.not_false, decide_eq_true_eq]; omega
      · by_cases hA : a.tailPos < p ∧ p < a.headPos
        · rw [decide_eq_true hA]; simp only [Bool.not_true, decide_eq_false_iff_not]; omega
        · rw [decide_eq_false hA]; simp only [Bool.not_false, decide_eq_true_eq]
          by_cases hp : p < a.tailPos <;> omega
      · exfalso; omega
    have hft := hflip hb_b.1 (fun hp ↦ hdisj.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
      (fun hp ↦ hdisj.2.2.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
    have hfh := hflip hb_b.2 (fun hp ↦ hdisj.2.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
      (fun hp ↦ hdisj.2.2.2.symm (Prod.ext (Subsingleton.elim _ _) hp))
    change b.signInt * ((if inForwardArc (r a) (M - b.tailPos) then 1 else 0) -
        (if inForwardArc (r a) (M - b.headPos) then 1 else 0)) =
      -(b.signInt * ((if inForwardArc a b.tailPos then 1 else 0) -
        (if inForwardArc a b.headPos then 1 else 0)))
    rw [hft, hfh]; cases inForwardArc a b.tailPos <;> cases inForwardArc a b.headPos <;> simp
  rw [indexPoly_def, reverseDiagram_def, Finset.sum_image hinj, indexPoly_def, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← reverseDiagram_def, hidx ha, show (r a).signInt = a.signInt from rfl,
    map_zsmul, map_sub, LaurentPolynomial.invert_T, map_one]

/-- Every diagram whose crossings all have crossing index `0` has vanishing `indexPoly`. -/
theorem indexPoly_eq_zero_of_allZeroIndex {D : GaussDiagram 1}
    (h0 : ∀ a ∈ D, crossingIndex a D = 0) : indexPoly D = 0 := by
  rw [indexPoly_def]
  exact Finset.sum_eq_zero fun a ha ↦ by simp [h0 a ha]

/-! ### Part 2: Manturov's Gaussian Parity Axioms and Functorial Parity Projection -/

/-- Manturov's Gaussian parity axioms for a `ℤ/2ℤ`-valued crossing parity on `1`-component
Gauss diagrams (`Ω₁` vanishing, `Ω₂` bigon pairing, `Ω₃` conservation and mod-`2` triangle sum
vanishing, reparametrization invariance, and cyclic basepoint shift invariance). -/
def IsManturovParity (p : GaussDiagram 1 → GaussArrow 1 → ZMod 2) : Prop :=
  (∀ {a D}, IsIsolatedArrow a D → p (insert a D) a = 0 ∧ ∀ b ∈ D, p (insert a D) b = p D b) ∧
  (∀ {aPos aNeg D}, IsOmega2Pair aPos aNeg D →
    p (insert aPos (insert aNeg D)) aPos = p (insert aPos (insert aNeg D)) aNeg ∧
      ∀ b ∈ D, p (insert aPos (insert aNeg D)) b = p D b) ∧
  (∀ {D D' D₀ : GaussDiagram 1} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool},
    let a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩
    let a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
    let a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩
    let a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
    let a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩
    let a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
    D = insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)) →
    D' = insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀)) →
    a₁₂ ∉ D₀ → a₂₃ ∉ D₀ → a₁₃ ∉ D₀ → a'₁₂ ∉ D₀ → a'₂₃ ∉ D₀ → a'₁₃ ∉ D₀ →
    p₁ ≠ q₁ → p₂ ≠ q₂ → p₃ ≠ q₃ →
    DisjointSegments p₁ q₁ p₂ q₂ → DisjointSegments p₂ q₂ p₃ q₃ →
    DisjointSegments p₁ q₁ p₃ q₃ → Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃ →
    (∀ b ∈ D₀, AvoidsSegment b 0 p₁ q₁ ∧ AvoidsSegment b 0 p₂ q₂ ∧ AvoidsSegment b 0 p₃ q₃) →
    p D a₁₂ = p D' a'₁₂ ∧ p D a₂₃ = p D' a'₂₃ ∧ p D a₁₃ = p D' a'₁₃ ∧
      p D a₁₂ + p D a₂₃ + p D a₁₃ = 0 ∧ ∀ b ∈ D₀, p D b = p D' b) ∧
  (∀ {f : Fin 1 → ℕ → ℕ} {D}, (∀ i, StrictMono (f i)) →
    ∀ a ∈ D, p (reparamDiagram f D) (a.reparam f) = p D a) ∧
  (∀ {pMin pMax D}, AdmitsCyclicShift 0 pMin pMax D →
    ∀ a ∈ D, p (cyclicBasepointShift 0 pMin pMax D)
      (a.reparam (cyclicShiftCoord 0 pMin pMax)) = p D a)

lemma isManturovParity_iff (p : GaussDiagram 1 → GaussArrow 1 → ZMod 2) :
    IsManturovParity p ↔
      (∀ {a D}, IsIsolatedArrow a D → p (insert a D) a = 0 ∧ ∀ b ∈ D, p (insert a D) b = p D b) ∧
      (∀ {aPos aNeg D}, IsOmega2Pair aPos aNeg D →
        p (insert aPos (insert aNeg D)) aPos = p (insert aPos (insert aNeg D)) aNeg ∧
          ∀ b ∈ D, p (insert aPos (insert aNeg D)) b = p D b) ∧
      (∀ {D D' D₀ : GaussDiagram 1} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool},
        let a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩
        let a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
        let a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩
        let a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
        let a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩
        let a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
        D = insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)) →
        D' = insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀)) →
        a₁₂ ∉ D₀ → a₂₃ ∉ D₀ → a₁₃ ∉ D₀ → a'₁₂ ∉ D₀ → a'₂₃ ∉ D₀ → a'₁₃ ∉ D₀ →
        p₁ ≠ q₁ → p₂ ≠ q₂ → p₃ ≠ q₃ →
        DisjointSegments p₁ q₁ p₂ q₂ → DisjointSegments p₂ q₂ p₃ q₃ →
        DisjointSegments p₁ q₁ p₃ q₃ → Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃ →
        (∀ b ∈ D₀,
          AvoidsSegment b 0 p₁ q₁ ∧ AvoidsSegment b 0 p₂ q₂ ∧ AvoidsSegment b 0 p₃ q₃) →
        p D a₁₂ = p D' a'₁₂ ∧ p D a₂₃ = p D' a'₂₃ ∧ p D a₁₃ = p D' a'₁₃ ∧
          p D a₁₂ + p D a₂₃ + p D a₁₃ = 0 ∧ ∀ b ∈ D₀, p D b = p D' b) ∧
      (∀ {f : Fin 1 → ℕ → ℕ} {D}, (∀ i, StrictMono (f i)) →
        ∀ a ∈ D, p (reparamDiagram f D) (a.reparam f) = p D a) ∧
      (∀ {pMin pMax D}, AdmitsCyclicShift 0 pMin pMax D →
        ∀ a ∈ D, p (cyclicBasepointShift 0 pMin pMax D)
          (a.reparam (cyclicShiftCoord 0 pMin pMax)) = p D a) := Iff.rfl

/-- Manturov's Gaussian parity `p(a; D) = ν(a; D) mod 2 ∈ ℤ/2ℤ`. -/
def gaussianParity (D : GaussDiagram 1) (a : GaussArrow 1) : ZMod 2 :=
  (innerEndpointCount a D : ZMod 2)

lemma gaussianParity_def (D : GaussDiagram 1) (a : GaussArrow 1) :
    gaussianParity D a = (innerEndpointCount a D : ZMod 2) := by rfl

private lemma zmod2_eq_of_even_add {m n : ℕ} (h : Even (m + n)) :
    (m : ZMod 2) = (n : ZMod 2) := by
  have hm : (m + n : ℕ) % 2 = 0 := Nat.even_iff.mp h
  exact (ZMod.natCast_eq_natCast_iff' m n 2).mpr (by omega)

private lemma innerPointIndicator_mk_eq {x y r : ℕ} {s : Bool} :
    innerPointIndicator ⟨(0 : Fin 1), x, 0, y, s⟩ 0 r =
      if (x < r ∧ r < y) ∨ (y < r ∧ r < x) then 1 else 0 := by
  rw [innerPointIndicator_def]; dsimp only
  refine if_ctx_congr ⟨fun ⟨_, _, h1, h2⟩ ↦ by omega, fun h ↦ ⟨rfl, rfl, by omega⟩⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma even_innerContrib_add_symm {a b : GaussArrow 1} (h : a.DisjointEndpoints b) :
    Even (innerContrib a b + innerContrib b a) := by
  rw [innerContrib_def, innerContrib_def, innerPointIndicator_def, innerPointIndicator_def,
    innerPointIndicator_def, innerPointIndicator_def,
    Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
    Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0]
  simp only [true_and]
  have h1 : a.tailPos ≠ b.tailPos := fun hp ↦ h.1 (Prod.ext (Subsingleton.elim _ _) hp)
  have h2 : a.tailPos ≠ b.headPos := fun hp ↦ h.2.1 (Prod.ext (Subsingleton.elim _ _) hp)
  have h3 : a.headPos ≠ b.tailPos := fun hp ↦ h.2.2.1 (Prod.ext (Subsingleton.elim _ _) hp)
  have h4 : a.headPos ≠ b.headPos := fun hp ↦ h.2.2.2 (Prod.ext (Subsingleton.elim _ _) hp)
  split_ifs
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | (exfalso; omega)

private lemma innerPointIndicator_mk_avoids_seg {a₁ a₂ b₁ b₂ r : ℕ} {s : Bool}
    (hds : DisjointSegments a₁ a₂ b₁ b₂)
    (hra : r < min a₁ a₂ ∨ max a₁ a₂ < r) (hrb : r < min b₁ b₂ ∨ max b₁ b₂ < r) :
    innerPointIndicator ⟨(0 : Fin 1), a₁, 0, b₁, s⟩ 0 r =
      if (decide (max a₁ a₂ < r) != decide (max b₁ b₂ < r)) then 1 else 0 := by
  rw [innerPointIndicator_mk_eq]
  rcases hds with ⟨_, _, hord⟩
  have h1 : (a₁ < r ∧ r < b₁) ∨ (b₁ < r ∧ r < a₁) ↔
      (decide (max a₁ a₂ < r) != decide (max b₁ b₂ < r)) = true := by
    rcases hra with hra | hra <;> rcases hrb with hrb | hrb <;> rcases hord with hord | hord <;>
      simp only [bne_iff_ne, ne_eq, decide_eq_decide]
    all_goals
      refine ⟨fun h heq ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> by_cases hm1 : max a₁ a₂ < r <;>
          by_cases hm2 : max b₁ b₂ < r <;> simp_all <;> omega
      · by_cases hm1 : max a₁ a₂ < r <;> by_cases hm2 : max b₁ b₂ < r <;> simp_all
  rw [if_ctx_congr h1 (fun _ ↦ rfl) (fun _ ↦ rfl)]

private lemma even_three_inner_pt {p₁ q₁ p₂ q₂ p₃ q₃ r : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃)
    (hr1 : r < min p₁ q₁ ∨ max p₁ q₁ < r) (hr2 : r < min p₂ q₂ ∨ max p₂ q₂ < r)
    (hr3 : r < min p₃ q₃ ∨ max p₃ q₃ < r) :
    Even (innerPointIndicator ⟨(0 : Fin 1), p₁, 0, p₂, s₁₂⟩ 0 r +
      innerPointIndicator ⟨(0 : Fin 1), q₂, 0, q₃, s₂₃⟩ 0 r +
      innerPointIndicator ⟨(0 : Fin 1), q₁, 0, p₃, s₁₃⟩ 0 r) := by
  rw [innerPointIndicator_mk_avoids_seg h12 hr1 hr2,
    innerPointIndicator_mk_avoids_seg h23.swap_left.swap_right
      (by simpa [min_comm, max_comm] using hr2) (by simpa [min_comm, max_comm] using hr3),
    innerPointIndicator_mk_avoids_seg h13.swap_left
      (by simpa [min_comm, max_comm] using hr1) hr3,
    max_comm q₁ p₁, max_comm q₂ p₂, max_comm q₃ p₃]
  cases decide (max p₁ q₁ < r) <;> cases decide (max p₂ q₂ < r) <;>
    cases decide (max p₃ q₃ < r) <;> decide

private lemma innerPointIndicator_mk_disj_pt {x u y v : ℕ} {s : Bool}
    (hds : DisjointSegments x u y v) :
    innerPointIndicator ⟨(0 : Fin 1), x, 0, y, s⟩ 0 v =
      if (decide (max x u < min y v) != decide (y < v)) then 1 else 0 := by
  rw [innerPointIndicator_mk_eq]
  rcases hds with ⟨_, _, hord | hord⟩
  · have h1 : (x < v ∧ v < y) ∨ (y < v ∧ v < x) ↔
        (decide (max x u < min y v) != decide (y < v)) = true := by
      rw [show decide (max x u < min y v) = true from decide_eq_true (by omega)]
      by_cases hy : y < v
      · rw [decide_eq_true hy]; exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
      · rw [decide_eq_false hy]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl ⟨by omega, by omega⟩⟩
    rw [if_ctx_congr h1 (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · have h1 : (x < v ∧ v < y) ∨ (y < v ∧ v < x) ↔
        (decide (max x u < min y v) != decide (y < v)) = true := by
      rw [show decide (max x u < min y v) = false from decide_eq_false (by omega)]
      by_cases hy : y < v
      · rw [decide_eq_true hy]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr ⟨hy, by omega⟩⟩
      · rw [decide_eq_false hy]; exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    rw [if_ctx_congr h1 (fun _ ↦ rfl) (fun _ ↦ rfl)]

private lemma innerPointIndicator_mk_disj_pt_left {x u y v : ℕ} {s : Bool}
    (hds : DisjointSegments x u y v) :
    innerPointIndicator ⟨(0 : Fin 1), x, 0, y, s⟩ 0 u =
      if (decide (max x u < min y v) == decide (x < u)) then 1 else 0 := by
  rw [innerPointIndicator_mk_eq]
  rcases hds with ⟨_, _, hord | hord⟩
  · have h1 : (x < u ∧ u < y) ∨ (y < u ∧ u < x) ↔
        (decide (max x u < min y v) == decide (x < u)) = true := by
      rw [show decide (max x u < min y v) = true from decide_eq_true (by omega)]
      by_cases hx : x < u
      · rw [decide_eq_true hx]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl ⟨hx, by omega⟩⟩
      · rw [decide_eq_false hx]; exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    rw [if_ctx_congr h1 (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · have h1 : (x < u ∧ u < y) ∨ (y < u ∧ u < x) ↔
        (decide (max x u < min y v) == decide (x < u)) = true := by
      rw [show decide (max x u < min y v) = false from decide_eq_false (by omega)]
      by_cases hx : x < u
      · rw [decide_eq_true hx]; exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
      · rw [decide_eq_false hx]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr ⟨by omega, by omega⟩⟩
    rw [if_ctx_congr h1 (fun _ ↦ rfl) (fun _ ↦ rfl)]

private lemma innerPointIndicator_mk_between {x u y v z w : ℕ} {s : Bool}
    (h12 : DisjointSegments x u y v) (h13 : DisjointSegments x u z w)
    (h23 : DisjointSegments y v z w) :
    innerPointIndicator ⟨(0 : Fin 1), x, 0, y, s⟩ 0 z =
      if (decide (max x u < min z w) != decide (max y v < min z w)) then 1 else 0 := by
  have hz1 : z < min x u ∨ max x u < z := by rcases h13 with ⟨_, _, _⟩; omega
  have hz2 : z < min y v ∨ max y v < z := by rcases h23 with ⟨_, _, _⟩; omega
  rw [innerPointIndicator_mk_avoids_seg h12 hz1 hz2]
  have heq1 : decide (max x u < z) = decide (max x u < min z w) := by
    rcases h13 with ⟨_, _, _⟩; simp only [decide_eq_decide]; exact ⟨fun _ ↦ by omega,
      fun _ ↦ by omega⟩
  have heq2 : decide (max y v < z) = decide (max y v < min z w) := by
    rcases h23 with ⟨_, _, _⟩; simp only [decide_eq_decide]; exact ⟨fun _ ↦ by omega,
      fun _ ↦ by omega⟩
  rw [heq1, heq2]

private lemma even_omega3_cross_mutual {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁ s₂ s₃ s'₂ s'₃ : Bool}
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃) :
    Even ((innerContrib ⟨(0 : Fin 1), p₁, 0, p₂, s₁⟩ ⟨0, q₂, 0, q₃, s₂⟩ +
        innerContrib ⟨(0 : Fin 1), p₁, 0, p₂, s₁⟩ ⟨0, q₁, 0, p₃, s₃⟩) +
      (innerContrib ⟨(0 : Fin 1), q₁, 0, q₂, s₁⟩ ⟨0, p₂, 0, p₃, s'₂⟩ +
        innerContrib ⟨(0 : Fin 1), q₁, 0, q₂, s₁⟩ ⟨0, p₁, 0, q₃, s'₃⟩)) := by
  rw [innerContrib_def, innerContrib_def, innerContrib_def, innerContrib_def]; dsimp only
  rw [innerPointIndicator_mk_disj_pt h12,
    innerPointIndicator_mk_between h12 h13.swap_right h23.swap_right,
    innerPointIndicator_mk_disj_pt_left h12,
    innerPointIndicator_mk_between h12 h13 h23,
    innerPointIndicator_mk_disj_pt h12.swap_left.swap_right,
    innerPointIndicator_mk_between h12.swap_left.swap_right h13.swap_left h23.swap_left,
    innerPointIndicator_mk_disj_pt_left h12.swap_left.swap_right,
    innerPointIndicator_mk_between h12.swap_left.swap_right h13.swap_left.swap_right
      h23.swap_left.swap_right]
  have hd1 : decide (p₁ < q₁) = !decide (q₁ < p₁) := by
    rcases h12 with ⟨_, _, _⟩
    by_cases h : p₁ < q₁ <;> [simp [h, show ¬q₁ < p₁ by omega]; simp [h, show q₁ < p₁ by omega]]
  have hd2 : decide (p₂ < q₂) = !decide (q₂ < p₂) := by
    rcases h12 with ⟨_, _, _⟩
    by_cases h : p₂ < q₂ <;> [simp [h, show ¬q₂ < p₂ by omega]; simp [h, show q₂ < p₂ by omega]]
  simp only [max_comm q₁ p₁, max_comm q₂ p₂, min_comm q₂ p₂, min_comm q₃ p₃, hd1, hd2]
  cases decide (max p₁ q₁ < min p₂ q₂) <;> cases decide (max p₁ q₁ < min p₃ q₃) <;>
    cases decide (max p₂ q₂ < min p₃ q₃) <;> cases decide (q₁ < p₁) <;>
    cases decide (q₂ < p₂) <;> decide

/-- Manturov's Gaussian parity satisfies all five Manturov parity axioms. -/
theorem isManturovParity_gaussianParity : IsManturovParity gaussianParity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a D ⟨haD, _, _, hav⟩
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [gaussianParity_def, innerEndpointCount_def, Finset.erase_insert haD]
      have hz : ∑ b ∈ D, innerContrib a b = 0 := Finset.sum_eq_zero fun b hb ↦ by
        obtain ⟨h1, h2⟩ := hav b hb
        rw [innerContrib_def, innerPointIndicator_def, innerPointIndicator_def,
          Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
          Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0]
        have := h1 (Subsingleton.elim _ _); have := h2 (Subsingleton.elim _ _)
        split_ifs <;> omega
      rw [hz, Nat.cast_zero]
    · apply zmod2_eq_of_even_add
      have hba : a ≠ b := fun h0 ↦ haD (h0.symm ▸ hb)
      rw [innerEndpointCount_def, Finset.erase_insert_of_ne hba,
        Finset.sum_insert (fun hm ↦ haD (Finset.mem_of_mem_erase hm)), ← innerEndpointCount_def]
      obtain ⟨h1, h2⟩ := hav b hb
      rw [innerContrib_def, innerPointIndicator_def, innerPointIndicator_def,
        Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0,
        Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0]
      have := h1 (Subsingleton.elim _ _); have := h2 (Subsingleton.elim _ _)
      split_ifs <;> [exact ⟨1 + innerEndpointCount b D, by omega⟩; (exfalso; omega);
        (exfalso; omega); exact ⟨innerEndpointCount b D, by omega⟩]
  · intro aPos aNeg D ⟨hpD, hnD, hsPos, hsNeg, htc, hhc, htp, hhp, hdisj, hav⟩
    have hpne : aPos ≠ aNeg := fun heq ↦ by
      have := congrArg GaussArrow.isPositive heq; rw [hsPos, hsNeg] at this; cases this
    have hp_not : aPos ∉ insert aNeg D := by simp [hpne, hpD]
    have hds := hdisj (Subsingleton.elim _ _)
    refine ⟨?_, fun b hb ↦ ?_⟩
    · apply zmod2_eq_of_even_add
      rw [innerEndpointCount_def, Finset.erase_insert hp_not, Finset.sum_insert hnD,
        innerEndpointCount_def, Finset.erase_insert_of_ne hpne, Finset.erase_insert hnD,
        Finset.sum_insert hpD]
      have hbg : ∑ b ∈ D, innerContrib aNeg b = ∑ b ∈ D, innerContrib aPos b := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        obtain ⟨ht, hh⟩ := hav b hb
        have hpt (p : ℕ) (h1 : p < min aPos.tailPos aNeg.tailPos ∨
          max aPos.tailPos aNeg.tailPos < p)
            (h2 : p < min aPos.headPos aNeg.headPos ∨ max aPos.headPos aNeg.headPos < p) :
            innerPointIndicator aNeg 0 p = innerPointIndicator aPos 0 p := by
          rw [innerPointIndicator_def, innerPointIndicator_def,
            Subsingleton.elim aNeg.tailComp 0, Subsingleton.elim aNeg.headComp 0,
            Subsingleton.elim aPos.tailComp 0, Subsingleton.elim aPos.headComp 0]
          split_ifs <;> first | rfl | omega
        rw [innerContrib_def, innerContrib_def, Subsingleton.elim b.tailComp 0,
          Subsingleton.elim b.headComp 0,
          hpt b.tailPos (ht.1 (Subsingleton.elim _ _)) (hh.1 (Subsingleton.elim _ _)),
          hpt b.headPos (ht.2 (Subsingleton.elim _ _)) (hh.2 (Subsingleton.elim _ _))]
      have hdisjE : aPos.DisjointEndpoints aNeg := by
        rw [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
          GaussArrow.headEndpoint_def, GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def]
        simp only [ne_eq, Prod.mk.injEq, not_and]
        rcases hds with ⟨_, _, _⟩
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
      obtain ⟨k, hk⟩ := even_innerContrib_add_symm hdisjE
      rw [hbg]; exact ⟨k + ∑ b ∈ D, innerContrib aPos b, by omega⟩
    · apply zmod2_eq_of_even_add
      have hpa : aPos ∉ insert aNeg (D.erase b) := fun hm ↦
        (Finset.mem_insert.mp hm).elim hpne fun hm' ↦ hpD (Finset.mem_of_mem_erase hm')
      have hba1 : aPos ≠ b := fun h0 ↦ hpD (h0.symm ▸ hb)
      have hba2 : aNeg ≠ b := fun h0 ↦ hnD (h0.symm ▸ hb)
      rw [innerEndpointCount_def, Finset.erase_insert_of_ne hba1,
        Finset.erase_insert_of_ne hba2, Finset.sum_insert hpa,
        Finset.sum_insert (fun hm ↦ hnD (Finset.mem_of_mem_erase hm)), ← innerEndpointCount_def]
      obtain ⟨ht, hh⟩ := hav b hb
      have hc : innerContrib b aPos = innerContrib b aNeg := by
        rw [innerContrib_def, innerContrib_def,
          Subsingleton.elim aPos.tailComp 0, Subsingleton.elim aPos.headComp 0,
          Subsingleton.elim aNeg.tailComp 0, Subsingleton.elim aNeg.headComp 0,
          innerPointIndicator_def, innerPointIndicator_def,
          innerPointIndicator_def, innerPointIndicator_def]
        have := ht.1 (Subsingleton.elim _ _); have := ht.2 (Subsingleton.elim _ _)
        have := hh.1 (Subsingleton.elim _ _); have := hh.2 (Subsingleton.elim _ _)
        split_ifs <;> first | rfl | omega
      rw [hc]; exact ⟨innerContrib b aNeg + innerEndpointCount b D, by omega⟩
  · intro D D' D₀ p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃
    dsimp only
    intro hD hD' ha12 ha23 ha13 ha'12 ha'23 ha'13 hp1 hp2 hp3 h12 h23 h13 _ hav
    set a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩; set a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
    set a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩; set a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
    set a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩; set a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
    have hne₁₂_₂₃ : a₁₂ ≠ a₂₃ := fun heq ↦ by
      have ⟨_, _, _⟩ := h12; have : p₁ = q₂ := congrArg GaussArrow.tailPos heq; omega
    have hne'₁₂_₂₃ : a'₁₂ ≠ a'₂₃ := fun heq ↦ by
      have ⟨_, _, _⟩ := h12; have : q₁ = p₂ := congrArg GaussArrow.tailPos heq; omega
    have hne₁₂_₁₃ : a₁₂ ≠ a₁₃ := fun heq ↦ hp1 (congrArg GaussArrow.tailPos heq)
    have hne₂₃_₁₃ : a₂₃ ≠ a₁₃ := fun heq ↦ hp3.symm (congrArg GaussArrow.headPos heq)
    have hne'₁₂_₁₃ : a'₁₂ ≠ a'₁₃ := fun heq ↦ hp1.symm (congrArg GaussArrow.tailPos heq)
    have hne'₂₃_₁₃ : a'₂₃ ≠ a'₁₃ := fun heq ↦ hp3 (congrArg GaussArrow.headPos heq)
    have hbg_eq (x x' : GaussArrow 1) (p q r s' : ℕ) (sx : Bool)
        (hx : x = ⟨0, p, 0, r, sx⟩) (hx' : x' = ⟨0, q, 0, s', sx⟩)
        (hbg_av : ∀ b ∈ D₀, AvoidsSegment b 0 p q ∧ AvoidsSegment b 0 r s')
        (b : GaussArrow 1) (hb : b ∈ D₀) : innerContrib x b = innerContrib x' b := by
      obtain ⟨h_1, h_2⟩ := hbg_av b hb; subst hx hx'
      have hpt (t : ℕ) (ht1 : t < min p q ∨ max p q < t) (ht2 : t < min r s' ∨ max r s' < t) :
          innerPointIndicator ⟨(0 : Fin 1), p, 0, r, sx⟩ 0 t =
            innerPointIndicator ⟨(0 : Fin 1), q, 0, s', sx⟩ 0 t := by
        rw [innerPointIndicator_mk_eq, innerPointIndicator_mk_eq]
        rcases ht1 with _ | _ <;> rcases ht2 with _ | _ <;> split_ifs <;> first | rfl | omega
      rw [innerContrib_def, innerContrib_def,
        Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0,
        hpt b.tailPos (h_1.1 (Subsingleton.elim _ _)) (h_2.1 (Subsingleton.elim _ _)),
        hpt b.headPos (h_1.2 (Subsingleton.elim _ _)) (h_2.2 (Subsingleton.elim _ _))]
    have hsw (u v x y : ℕ) (su sv : Bool) :
        innerContrib ⟨(0 : Fin 1), u, 0, v, su⟩ ⟨0, x, 0, y, sv⟩ =
          innerContrib ⟨(0 : Fin 1), u, 0, v, su⟩ ⟨0, y, 0, x, sv⟩ := by
      simp only [innerContrib_def, add_comm]
    have he12 : gaussianParity D a₁₂ = gaussianParity D' a'₁₂ := by
      apply zmod2_eq_of_even_add
      rw [innerEndpointCount_def, hD, sum_erase_triple_1 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23
          ha13, innerEndpointCount_def, hD', sum_erase_triple_1 _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃
          ha'12 ha'23 ha'13, Finset.sum_congr rfl (hbg_eq a₁₂ a'₁₂ p₁ q₁ p₂ q₂ s₁₂ rfl rfl
          (fun b hb ↦ ⟨(hav b hb).1, (hav b hb).2.1⟩))]
      obtain ⟨k, hk⟩ := even_omega3_cross_mutual (s₁ := s₁₂) (s₂ := s₂₃) (s₃ := s₁₃)
        (s'₂ := s₂₃) (s'₃ := s₁₃) h12 h23 h13
      exact ⟨k + ∑ b ∈ D₀, innerContrib a'₁₂ b, by linarith [hk]⟩
    have he23 : gaussianParity D a₂₃ = gaussianParity D' a'₂₃ := by
      apply zmod2_eq_of_even_add
      rw [innerEndpointCount_def, hD, sum_erase_triple_2 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23
          ha13, innerEndpointCount_def, hD', sum_erase_triple_2 _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃
          ha'12 ha'23 ha'13, Finset.sum_congr rfl (hbg_eq a₂₃ a'₂₃ q₂ p₂ q₃ p₃ s₂₃ rfl rfl
          (fun b hb ↦ ⟨(hav b hb).2.1.swap, (hav b hb).2.2.swap⟩))]
      have hm := even_omega3_cross_mutual (s₁ := s₂₃) (s₂ := s₁₃) (s₃ := s₁₂)
        (s'₂ := s₁₃) (s'₃ := s₁₂) h23.swap_left.swap_right h13.symm.swap_left h12.symm.swap_left
      simp only [hsw q₂ q₃ p₃ q₁, hsw q₂ q₃ p₂ p₁, hsw p₂ p₃ q₃ p₁, hsw p₂ p₃ q₂ q₁] at hm
      obtain ⟨k, hk⟩ := hm; exact ⟨k + ∑ b ∈ D₀, innerContrib a'₂₃ b, by linarith [hk]⟩
    have he13 : gaussianParity D a₁₃ = gaussianParity D' a'₁₃ := by
      apply zmod2_eq_of_even_add
      rw [innerEndpointCount_def, hD, sum_erase_triple_3 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23
          ha13, innerEndpointCount_def, hD', sum_erase_triple_3 _ hne'₁₂_₂₃ hne'₁₂_₁₃ hne'₂₃_₁₃
          ha'12 ha'23 ha'13, Finset.sum_congr rfl (hbg_eq a₁₃ a'₁₃ q₁ p₁ p₃ q₃ s₁₃ rfl rfl
          (fun b hb ↦ ⟨(hav b hb).1.swap, (hav b hb).2.2⟩))]
      have hm := even_omega3_cross_mutual (s₁ := s₁₃) (s₂ := s₂₃) (s₃ := s₁₂)
        (s'₂ := s₂₃) (s'₃ := s₁₂) h13.swap_left h23.symm h12.swap_left
      simp only [hsw q₁ p₃ q₃ q₂, hsw p₁ q₃ p₃ p₂] at hm
      obtain ⟨k, hk⟩ := hm; exact ⟨k + ∑ b ∈ D₀, innerContrib a'₁₃ b, by linarith [hk]⟩
    refine ⟨he12, he23, he13, ?_, fun b hb ↦ ?_⟩
    · rw [gaussianParity_def, gaussianParity_def, gaussianParity_def, ← Nat.cast_add,
        ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even, innerEndpointCount_def,
        innerEndpointCount_def, innerEndpointCount_def, hD,
        sum_erase_triple_1 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
        sum_erase_triple_2 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13,
        sum_erase_triple_3 _ hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃ ha12 ha23 ha13]
      have hdisj3 (x y : GaussArrow 1)
          (ht : x.tailPos ≠ y.tailPos ∧ x.tailPos ≠ y.headPos ∧
            x.headPos ≠ y.tailPos ∧ x.headPos ≠ y.headPos) : x.DisjointEndpoints y := by
        rw [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
          GaussArrow.headEndpoint_def, GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def]
        simp only [ne_eq, Prod.mk.injEq, not_and]
        exact ⟨fun _ ↦ ht.1, fun _ ↦ ht.2.1, fun _ ↦ ht.2.2.1, fun _ ↦ ht.2.2.2⟩
      have ⟨_, _, _⟩ := h12; have ⟨_, _, _⟩ := h23; have ⟨_, _, _⟩ := h13
      obtain ⟨k1, hk1⟩ := even_innerContrib_add_symm (hdisj3 a₁₂ a₂₃ (by
        dsimp only [a₁₂, a₂₃]; exact ⟨by omega, by omega, by omega, by omega⟩))
      obtain ⟨k2, hk2⟩ := even_innerContrib_add_symm (hdisj3 a₁₂ a₁₃ (by
        dsimp only [a₁₂, a₁₃]; exact ⟨by omega, by omega, by omega, by omega⟩))
      obtain ⟨k3, hk3⟩ := even_innerContrib_add_symm (hdisj3 a₂₃ a₁₃ (by
        dsimp only [a₂₃, a₁₃]; exact ⟨by omega, by omega, by omega, by omega⟩))
      have hbg : Even (∑ b ∈ D₀, (innerContrib a₁₂ b + innerContrib a₂₃ b +
          innerContrib a₁₃ b)) := by
        refine Finset.sum_induction _ Even (fun _ _ h₁ h₂ ↦ h₁.add h₂) ⟨0, rfl⟩ fun b hb ↦ ?_
        obtain ⟨hav1, hav2, hav3⟩ := hav b hb
        have ht := even_three_inner_pt (s₁₂ := s₁₂) (s₂₃ := s₂₃) (s₁₃ := s₁₃)
          h12 h23 h13 (hav1.1 (Subsingleton.elim _ _)) (hav2.1 (Subsingleton.elim _ _))
          (hav3.1 (Subsingleton.elim _ _))
        have hh := even_three_inner_pt (s₁₂ := s₁₂) (s₂₃ := s₂₃) (s₁₃ := s₁₃)
          h12 h23 h13 (hav1.2 (Subsingleton.elim _ _)) (hav2.2 (Subsingleton.elim _ _))
          (hav3.2 (Subsingleton.elim _ _))
        rw [innerContrib_def, innerContrib_def, innerContrib_def,
          Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0]
        dsimp only [a₁₂, a₂₃, a₁₃]
        rcases ht with ⟨kt, hkt⟩; rcases hh with ⟨kh, hkh⟩
        exact ⟨kt + kh, by linarith [hkt, hkh]⟩
      rcases hbg with ⟨kb, hkb⟩; simp only [Finset.sum_add_distrib] at hkb
      exact ⟨k1 + k2 + k3 + kb, by omega⟩
    · have hcnt : innerEndpointCount b D = innerEndpointCount b D' := by
        rw [innerEndpointCount_def, hD, sum_erase_triple_mem _ hb hne₁₂_₂₃ hne₁₂_₁₃ hne₂₃_₁₃
            ha12 ha23 ha13, innerEndpointCount_def, hD', sum_erase_triple_mem _ hb hne'₁₂_₂₃
            hne'₁₂_₁₃ hne'₂₃_₁₃ ha'12 ha'23 ha'13]
        obtain ⟨hav1, hav2, hav3⟩ := hav b hb
        have h_eq {p q : ℕ} (havpq : AvoidsSegment b 0 p q) :
            innerPointIndicator b 0 p = innerPointIndicator b 0 q := by
          rw [innerPointIndicator_def, innerPointIndicator_def]
          have := havpq.1 (Subsingleton.elim _ _); have := havpq.2 (Subsingleton.elim _ _)
          split_ifs <;> first | rfl | omega
        simp only [innerContrib_def, a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃,
          h_eq hav1, h_eq hav2, h_eq hav3]
      rw [gaussianParity_def, gaussianParity_def, hcnt]
  · intro f D hf a _
    rw [gaussianParity_def, gaussianParity_def, innerEndpointCount_reparamDiagram hf]
  · intro pMin pMax D hsh a ha
    let τ := GaussArrow.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax)
    have hinj : Set.InjOn τ (D : Set (GaussArrow 1)) := by
      rintro x hx y hy heq; by_contra hne
      have hx_b := hsh.2.2 x hx; have hy_b := hsh.2.2 y hy
      have htp := congrArg GaussArrow.tailPos heq
      simp only [τ, GaussArrow.tailPos_reparam, Subsingleton.elim x.tailComp 0,
        Subsingleton.elim y.tailComp 0, cyclicShiftCoord_def] at htp
      have := hx_b.1 (Subsingleton.elim _ _); have := hy_b.1 (Subsingleton.elim _ _)
      have hdt : x.tailPos ≠ y.tailPos := fun hp ↦
        (hsh.1.2 x hx y hy hne).1 (Prod.ext (Subsingleton.elim _ _) hp)
      split_ifs at htp <;> omega
    have herase := finset_erase_image_injOn ha hinj
    have hpt_ind (p : ℕ) (hp_b : pMin ≤ p ∧ p < pMax) (hpt : p ≠ a.tailPos)
        (hph : p ≠ a.headPos) :
        (if a.tailPos = pMin ∨ a.headPos = pMin then outerPointIndicator a 0 p
          else innerPointIndicator a 0 p) =
            innerPointIndicator (τ a) 0 (cyclicShiftCoord (0 : Fin 1) pMin pMax 0 p) := by
      obtain ⟨ha_t1, ha_t2⟩ := (hsh.2.2 a ha).1 (Subsingleton.elim _ _)
      obtain ⟨ha_h1, ha_h2⟩ := (hsh.2.2 a ha).2 (Subsingleton.elim _ _)
      obtain ⟨hp1, hp2⟩ := hp_b
      have ha_ne : a.tailPos ≠ a.headPos := fun hp ↦
        (GaussArrow.isNonDegenerate_iff a).mp (hsh.1.isNonDegenerate ha) <|
          Prod.ext (Subsingleton.elim _ _) hp
      have hlt := hsh.2.1
      split_ifs with hinc
      · rw [outerPointIndicator_def, innerPointIndicator_def]
        simp only [τ, GaussArrow.tailComp_reparam, GaussArrow.headComp_reparam,
          GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, cyclicShiftCoord_def,
          Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0, true_and]
        split_ifs <;> first | rfl | omega
      · rw [innerPointIndicator_def, innerPointIndicator_def]
        simp only [τ, GaussArrow.tailComp_reparam, GaussArrow.headComp_reparam,
          GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, cyclicShiftCoord_def,
          Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0, true_and]
        split_ifs <;> first | rfl | omega
    have hpt (b : GaussArrow 1) (hb : b ∈ D.erase a) :
        (if a.tailPos = pMin ∨ a.headPos = pMin then outerContrib a b else innerContrib a b) =
          innerContrib (τ a) (τ b) := by
      have hb_b := hsh.2.2 b (Finset.mem_of_mem_erase hb)
      have hdisj := hsh.1.disjointEndpoints_of_mem_erase ha hb
      have ht1 := hpt_ind b.tailPos (hb_b.1 (Subsingleton.elim _ _))
        (fun hp ↦ hdisj.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
        (fun hp ↦ hdisj.2.2.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
      have ht2 := hpt_ind b.headPos (hb_b.2 (Subsingleton.elim _ _))
        (fun hp ↦ hdisj.2.1.symm (Prod.ext (Subsingleton.elim _ _) hp))
        (fun hp ↦ hdisj.2.2.2.symm (Prod.ext (Subsingleton.elim _ _) hp))
      simp only [τ, outerContrib_def, innerContrib_def, Subsingleton.elim (τ b).tailComp 0,
        Subsingleton.elim (τ b).headComp 0, GaussArrow.tailPos_reparam,
        GaussArrow.headPos_reparam, Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0]
      split_ifs at ht1 ht2 ⊢ <;> rw [← ht1, ← ht2]
    rw [gaussianParity_def, gaussianParity_def, cyclicBasepointShift_def, reparamDiagram_def,
      innerEndpointCount_def, herase,
      Finset.sum_image (hinj.mono fun _ hx ↦ Finset.mem_of_mem_erase hx)]
    by_cases hinc : a.tailPos = pMin ∨ a.headPos = pMin
    · have hout : ∑ b ∈ D.erase a, innerContrib (τ a) (τ b) = outerEndpointCount a D := by
        rw [outerEndpointCount_def]
        exact Finset.sum_congr rfl fun b hb ↦ by simpa [hinc] using (hpt b hb).symm
      rw [hout]
      have hpart := innerEndpointCount_add_outerEndpointCount (D := D)
        (Subsingleton.elim a.tailComp 0) (Subsingleton.elim a.headComp 0)
        (fun b hb ↦ hsh.1.disjointEndpoints_of_mem_erase ha hb)
      have hsum2 : ∑ b ∈ D.erase a, endpointIncidence 0 b = 2 * (D.erase a).card := by
        simp [endpointIncidence_zero_one, mul_comm]
      exact zmod2_eq_of_even_add ⟨(D.erase a).card, by omega⟩
    · have hin : ∑ b ∈ D.erase a, innerContrib (τ a) (τ b) = innerEndpointCount a D := by
        rw [innerEndpointCount_def]
        exact Finset.sum_congr rfl fun b hb ↦ by simpa [hinc] using (hpt b hb).symm
      rw [hin]

/-- Manturov's parity projection `Π(D) = {a ∈ D : p(a; D) = 0}` retaining only even crossings. -/
def parityProjection (D : GaussDiagram 1) : GaussDiagram 1 :=
  D.filter fun a ↦ gaussianParity D a = 0

lemma parityProjection_def (D : GaussDiagram 1) :
    parityProjection D = D.filter fun a ↦ gaussianParity D a = 0 := by rfl

@[simp, grind =]
lemma parityProjection_empty : parityProjection ∅ = ∅ := Finset.filter_empty _

end KnotTheory.Virtual
