module

public import PaperLib.KnotTheory.Virtual.GaussParity.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gauss Reidemeister Moves, Cyclic Basepoint Shifts, and the Virtual Trefoil

Based Gauss Reidemeister moves (`Ω₁`, `Ω₂`, `Ω₃`, and strictly increasing componentwise
reparametrizations), Manturov's odd-parity writhe invariance on based diagrams, elementary cyclic
basepoint shifts under even component endpoint incidence (with an explicit `2`-component odd
incidence counterexample), closed-`S¹` Reidemeister invariance for `1`-component diagrams, and
non-planarity of the virtual trefoil knot `K_{3.1}`.

## Main definitions

* `PaperLib.KnotTheory.Virtual.AvoidsSegment`, `PaperLib.KnotTheory.Virtual.DisjointSegments`,
  `PaperLib.KnotTheory.Virtual.IsIsolatedArrow`, `PaperLib.KnotTheory.Virtual.IsOmega2Pair`,
  `PaperLib.KnotTheory.Virtual.segmentSign`, `PaperLib.KnotTheory.Virtual.Omega3SignCoherent`,
  `PaperLib.KnotTheory.Virtual.IsOmega3Move`,
  `PaperLib.KnotTheory.Virtual.GaussReidemeisterEquiv`: based Gauss Reidemeister conditions and
  equivalence relation on `c`-component Gauss diagrams.
* `PaperLib.KnotTheory.Virtual.cyclicShiftCoord`,
  `PaperLib.KnotTheory.Virtual.cyclicBasepointShift`,
  `PaperLib.KnotTheory.Virtual.AdmitsCyclicShift`,
  `PaperLib.KnotTheory.Virtual.oddIncidenceExample`: elementary cyclic basepoint shifts and the
  `2`-component odd-incidence witness.
* `PaperLib.KnotTheory.Virtual.ClosedCircleReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.virtualTrefoilDiagram`: closed-`S¹` Reidemeister equivalence on
  `1`-component diagrams and the virtual trefoil Gauss diagram `K_{3.1}`.

## Main results

* `PaperLib.KnotTheory.Virtual.equivalence_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_eq_of_gaussReidemeisterEquiv`: equivalence property
  and invariance of Manturov's odd-parity writhe under based Gauss Reidemeister moves.
* `PaperLib.KnotTheory.Virtual.oddParityWrithe_cyclicBasepointShift`,
  `PaperLib.KnotTheory.Virtual.admitsCyclicShift_oddIncidenceExample`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_oddIncidenceExample`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_cyclicBasepointShift_oddIncidenceExample`: cyclic
  basepoint shift invariance under even endpoint incidence and its failure for odd incidence.
* `PaperLib.KnotTheory.Virtual.equivalence_closedCircleReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_eq_of_closedCircleReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.isWellFormed_virtualTrefoilDiagram`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_virtualTrefoilDiagram`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_virtualTrefoilDiagram_ne_zero`,
  `PaperLib.KnotTheory.Virtual.not_closedCircleReidemeisterEquiv_virtualTrefoilDiagram_of_isAllEven`
  : closed-`S¹` Reidemeister invariance and non-planarity of the virtual trefoil.

## References

* L. H. Kauffman, *Virtual knot theory*, European J. Combin. **20** (1999), 663–690,
  DOI `10.1006/eujc.1999.0314`.
* M. Goussarov, M. Polyak, and O. Viro, *Finite-type invariants of classical and virtual knots*,
  Topology **39** (2000), no. 5, 1045–1068, DOI `10.1016/s0040-9383(99)00054-3`.
* L. H. Kauffman, *A self-linking invariant of virtual knots*, Fund. Math. **184** (2004),
  135–158, DOI `10.4064/fm184-0-10`.
* V. O. Manturov, *Parity in knot theory*, Mat. Sb. **201** (2010), no. 5, 65–110; English
  transl. in Sb. Math. **201** (2010), no. 5, 693–733, DOI `10.1070/sm2010v201n05abeh004089`.

## Tags

virtual knot, Gauss diagram, Reidemeister moves, Manturov parity, odd-parity writhe, virtual trefoil
-/

public section

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 3: Based Gauss Reidemeister Moves and Odd-Parity Writhe Invariance -/

/-- An arrow `b` avoids the closed segment `[min(p, q), max(p, q)]` on component `k`. -/
@[expose] def AvoidsSegment {c : ℕ} (b : GaussArrow c) (k : Fin c) (p q : ℕ) : Prop :=
  (b.tailComp = k → b.tailPos < min p q ∨ max p q < b.tailPos) ∧
    (b.headComp = k → b.headPos < min p q ∨ max p q < b.headPos)

@[grind =]
lemma avoidsSegment_iff {c : ℕ} (b : GaussArrow c) (k : Fin c) (p q : ℕ) :
    AvoidsSegment b k p q ↔ (b.tailComp = k → b.tailPos < min p q ∨ max p q < b.tailPos) ∧
      (b.headComp = k → b.headPos < min p q ∨ max p q < b.headPos) := Iff.rfl

/-- Computable decidability of `AvoidsSegment`. -/
@[instance_reducible]
instance instDecidableAvoidsSegment {c : ℕ} (b : GaussArrow c) (k : Fin c) (p q : ℕ) :
    Decidable (AvoidsSegment b k p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- `AvoidsSegment` is symmetric in `p` and `q`. -/
lemma AvoidsSegment.swap {c : ℕ} {b : GaussArrow c} {k : Fin c} {p q : ℕ}
    (h : AvoidsSegment b k p q) : AvoidsSegment b k q p :=
  ⟨fun h0 ↦ (h.1 h0).elim (fun hl ↦ Or.inl (by simpa [min_comm] using hl))
    (fun hr ↦ Or.inr (by simpa [max_comm] using hr)),
   fun h0 ↦ (h.2 h0).elim (fun hl ↦ Or.inl (by simpa [min_comm] using hl))
    (fun hr ↦ Or.inr (by simpa [max_comm] using hr))⟩

/-- Two non-degenerate position pairs `(p₁, q₁)` and `(p₂, q₂)` form disjoint segments on a ray. -/
@[expose] def DisjointSegments (p₁ q₁ p₂ q₂ : ℕ) : Prop :=
  p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ (max p₁ q₁ < min p₂ q₂ ∨ max p₂ q₂ < min p₁ q₁)

@[grind =]
lemma disjointSegments_iff (p₁ q₁ p₂ q₂ : ℕ) :
    DisjointSegments p₁ q₁ p₂ q₂ ↔
      p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ (max p₁ q₁ < min p₂ q₂ ∨ max p₂ q₂ < min p₁ q₁) := Iff.rfl

/-- Computable decidability of `DisjointSegments`. -/
@[instance_reducible]
instance instDecidableDisjointSegments (p₁ q₁ p₂ q₂ : ℕ) :
    Decidable (DisjointSegments p₁ q₁ p₂ q₂) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `DisjointSegments` is symmetric in the two segments. -/
lemma DisjointSegments.symm {p₁ q₁ p₂ q₂ : ℕ} (h : DisjointSegments p₁ q₁ p₂ q₂) :
    DisjointSegments p₂ q₂ p₁ q₁ := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Swapping the endpoints of the second segment preserves `DisjointSegments`. -/
lemma DisjointSegments.swap_right {p₁ q₁ p₂ q₂ : ℕ} (h : DisjointSegments p₁ q₁ p₂ q₂) :
    DisjointSegments p₁ q₁ q₂ p₂ :=
  ⟨h.1, h.2.1.symm, h.2.2.elim
    (fun hl ↦ Or.inl (by simpa [min_comm p₂ q₂, max_comm p₂ q₂] using hl))
    (fun hr ↦ Or.inr (by simpa [min_comm p₂ q₂, max_comm p₂ q₂] using hr))⟩

/-- Swapping the endpoints of the first segment preserves `DisjointSegments`. -/
lemma DisjointSegments.swap_left {p₁ q₁ p₂ q₂ : ℕ} (h : DisjointSegments p₁ q₁ p₂ q₂) :
    DisjointSegments q₁ p₁ p₂ q₂ := (h.symm.swap_right).symm

/-- Reidemeister I (`Ω₁`) condition: `a ∉ D` is an isolated same-component non-degenerate arrow. -/
@[expose] def IsIsolatedArrow {c : ℕ} (a : GaussArrow c) (D : GaussDiagram c) : Prop :=
  a ∉ D ∧ a.tailComp = a.headComp ∧ a.tailPos ≠ a.headPos ∧
    ∀ b ∈ D, AvoidsSegment b a.tailComp a.tailPos a.headPos

@[grind =]
lemma isIsolatedArrow_iff {c : ℕ} (a : GaussArrow c) (D : GaussDiagram c) :
    IsIsolatedArrow a D ↔ a ∉ D ∧ a.tailComp = a.headComp ∧ a.tailPos ≠ a.headPos ∧
      ∀ b ∈ D, AvoidsSegment b a.tailComp a.tailPos a.headPos := Iff.rfl

/-- Reidemeister II (`Ω₂`) condition: `aPos, aNeg ∉ D` form an opposite-sign bigon pair. -/
@[expose] def IsOmega2Pair {c : ℕ} (aPos aNeg : GaussArrow c) (D : GaussDiagram c) : Prop :=
  aPos ∉ D ∧ aNeg ∉ D ∧ aPos.isPositive = true ∧ aNeg.isPositive = false ∧
    aPos.tailComp = aNeg.tailComp ∧ aPos.headComp = aNeg.headComp ∧
    aPos.tailPos ≠ aNeg.tailPos ∧ aPos.headPos ≠ aNeg.headPos ∧
    (aPos.tailComp = aPos.headComp →
      DisjointSegments aPos.tailPos aNeg.tailPos aPos.headPos aNeg.headPos) ∧
    ∀ b ∈ D, AvoidsSegment b aPos.tailComp aPos.tailPos aNeg.tailPos ∧
      AvoidsSegment b aPos.headComp aPos.headPos aNeg.headPos

@[grind =]
lemma isOmega2Pair_iff {c : ℕ} (aPos aNeg : GaussArrow c) (D : GaussDiagram c) :
    IsOmega2Pair aPos aNeg D ↔
      aPos ∉ D ∧ aNeg ∉ D ∧ aPos.isPositive = true ∧ aNeg.isPositive = false ∧
        aPos.tailComp = aNeg.tailComp ∧ aPos.headComp = aNeg.headComp ∧
        aPos.tailPos ≠ aNeg.tailPos ∧ aPos.headPos ≠ aNeg.headPos ∧
        (aPos.tailComp = aPos.headComp →
          DisjointSegments aPos.tailPos aNeg.tailPos aPos.headPos aNeg.headPos) ∧
        ∀ b ∈ D, AvoidsSegment b aPos.tailComp aPos.tailPos aNeg.tailPos ∧
          AvoidsSegment b aPos.headComp aPos.headPos aNeg.headPos := Iff.rfl

/-- Traversal orientation sign `η(p, q) ∈ {+1, -1}` of an ordered segment pair `(p, q)` in `ℕ`. -/
@[expose] def segmentSign (p q : ℕ) : ℤ := if p < q then 1 else -1

lemma segmentSign_def (p q : ℕ) : segmentSign p q = if p < q then 1 else -1 := rfl

/-- Sign-orientation coherence for a planar Reidemeister III (`Ω₃`) triangle move. -/
@[expose] def Omega3SignCoherent (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ) (s₁₂ s₂₃ s₁₃ : Bool) : Prop :=
  let η₁ := segmentSign p₁ q₁; let η₂ := segmentSign p₂ q₂; let η₃ := segmentSign p₃ q₃
  let σ (s : Bool) : ℤ := if s then 1 else -1
  η₁ * η₂ * σ s₁₂ = η₂ * η₃ * σ s₂₃ ∧ η₂ * η₃ * σ s₂₃ = η₁ * η₃ * σ s₁₃

/-- Reidemeister III (`Ω₃`) triangle move sliding three sign-coherent arrows across 3 segments. -/
@[expose] def IsOmega3Move {c : ℕ} (D D' : GaussDiagram c) : Prop :=
  ∃ (D₀ : GaussDiagram c) (c₁ c₂ c₃ : Fin c) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ) (s₁₂ s₂₃ s₁₃ : Bool),
    let a₁₂ : GaussArrow c := ⟨c₁, p₁, c₂, p₂, s₁₂⟩
    let a₂₃ : GaussArrow c := ⟨c₂, q₂, c₃, q₃, s₂₃⟩
    let a₁₃ : GaussArrow c := ⟨c₁, q₁, c₃, p₃, s₁₃⟩
    let a'₁₂ : GaussArrow c := ⟨c₁, q₁, c₂, q₂, s₁₂⟩
    let a'₂₃ : GaussArrow c := ⟨c₂, p₂, c₃, p₃, s₂₃⟩
    let a'₁₃ : GaussArrow c := ⟨c₁, p₁, c₃, q₃, s₁₃⟩
    D = insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)) ∧ D' = insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀)) ∧
    a₁₂ ∉ D₀ ∧ a₂₃ ∉ D₀ ∧ a₁₃ ∉ D₀ ∧ a'₁₂ ∉ D₀ ∧ a'₂₃ ∉ D₀ ∧ a'₁₃ ∉ D₀ ∧
    p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ p₃ ≠ q₃ ∧
    (c₁ = c₂ → DisjointSegments p₁ q₁ p₂ q₂) ∧ (c₂ = c₃ → DisjointSegments p₂ q₂ p₃ q₃) ∧
    (c₁ = c₃ → DisjointSegments p₁ q₁ p₃ q₃) ∧ Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃ ∧
    ∀ b ∈ D₀, AvoidsSegment b c₁ p₁ q₁ ∧ AvoidsSegment b c₂ p₂ q₂ ∧ AvoidsSegment b c₃ p₃ q₃

/-- Based Gauss Reidemeister equivalence `D ~ D'` on `D_c`. -/
inductive GaussReidemeisterEquiv {c : ℕ} : GaussDiagram c → GaussDiagram c → Prop
  | refl (D) : GaussReidemeisterEquiv D D
  | symm {D D'} : GaussReidemeisterEquiv D D' → GaussReidemeisterEquiv D' D
  | trans {D₁ D₂ D₃} :
      GaussReidemeisterEquiv D₁ D₂ → GaussReidemeisterEquiv D₂ D₃ → GaussReidemeisterEquiv D₁ D₃
  | omega1 {a D} : IsIsolatedArrow a D → GaussReidemeisterEquiv D (insert a D)
  | omega2 {aPos aNeg D} :
      IsOmega2Pair aPos aNeg D → GaussReidemeisterEquiv D (insert aPos (insert aNeg D))
  | omega3 {D D'} : IsOmega3Move D D' → GaussReidemeisterEquiv D D'
  | reparam {f D} : (∀ i, StrictMono (f i)) → GaussReidemeisterEquiv D (reparamDiagram f D)

/-- `GaussReidemeisterEquiv` is an equivalence relation on `GaussDiagram c`. -/
theorem equivalence_gaussReidemeisterEquiv (c : ℕ) : Equivalence (@GaussReidemeisterEquiv c) :=
  ⟨GaussReidemeisterEquiv.refl, GaussReidemeisterEquiv.symm, GaussReidemeisterEquiv.trans⟩

private lemma innerPointIndicator_eq_of_avoids {c : ℕ} (x : GaussArrow c) (m : Fin c) {p q : ℕ}
    (hav : AvoidsSegment x m p q) : innerPointIndicator x m p = innerPointIndicator x m q := by
  rw [innerPointIndicator_def, innerPointIndicator_def]
  exact if_ctx_congr ⟨fun ⟨hth, htm, _, _⟩ ↦ ⟨hth, htm, by
    have := hav.1 htm; have := hav.2 (hth.symm.trans htm); omega⟩,
    fun ⟨hth, htm, _, _⟩ ↦ ⟨hth, htm, by
    have := hav.1 htm; have := hav.2 (hth.symm.trans htm); omega⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma innerContrib_eq_zero_of_avoids {c : ℕ} {a b : GaussArrow c}
    (hav : AvoidsSegment b a.tailComp a.tailPos a.headPos) : innerContrib a b = 0 := by
  have h1 : innerPointIndicator a b.tailComp b.tailPos = 0 := by
    rw [innerPointIndicator_def]
    exact ite_eq_right_iff.mpr fun ⟨_, htm, _, _⟩ ↦ by have := hav.1 htm.symm; omega
  have h2 : innerPointIndicator a b.headComp b.headPos = 0 := by
    rw [innerPointIndicator_def]
    exact ite_eq_right_iff.mpr fun ⟨_, hhm, _, _⟩ ↦ by have := hav.2 hhm.symm; omega
  rw [innerContrib_def, h1, h2]

private lemma innerEndpointCount_insert_self {c : ℕ} {a : GaussArrow c} {D : GaussDiagram c}
    (ha : a ∉ D) : innerEndpointCount a (insert a D) = ∑ b ∈ D, innerContrib a b := by
  rw [innerEndpointCount_def, Finset.erase_insert ha]

private lemma innerEndpointCount_insert_of_ne {c : ℕ} {a b : GaussArrow c} {D : GaussDiagram c}
    (ha : a ∉ D) (hba : b ≠ a) :
    innerEndpointCount b (insert a D) = innerContrib b a + innerEndpointCount b D := by
  rw [innerEndpointCount_def, Finset.erase_insert_of_ne hba.symm,
    Finset.sum_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), innerEndpointCount_def]

private lemma odd_add_even_iff {m n : ℕ} (hn : Even n) : Odd (m + n) ↔ Odd m := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
  exact not_congr (Nat.even_add.trans ⟨fun h ↦ h.mpr hn, fun hm ↦ ⟨fun _ ↦ hn, fun _ ↦ hm⟩⟩)

private lemma odd_iff_of_even_add {m n : ℕ} (h : Even (m + n)) : Odd m ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, Nat.even_add.mp h]

private lemma ite_odd_congr {m n : ℕ} (h : Odd m ↔ Odd n) (v : ℤ) :
    (if Odd m then v else 0) = (if Odd n then v else 0) :=
  if_ctx_congr h (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma oddParityWrithe_omega1 {c : ℕ} {a : GaussArrow c} {D : GaussDiagram c}
    (h : IsIsolatedArrow a D) : oddParityWrithe (insert a D) = oddParityWrithe D := by
  rcases h with ⟨haD, hth, _, hav⟩
  rw [oddParityWrithe_def, Finset.sum_insert haD]
  have ha0 : innerEndpointCount a (insert a D) = 0 := by
    rw [innerEndpointCount_insert_self haD]
    exact Finset.sum_eq_zero fun b hb ↦ innerContrib_eq_zero_of_avoids (hav b hb)
  have hnotOdd : ¬Odd (innerEndpointCount a (insert a D)) := by simp [ha0]
  rw [ite_eq_right_iff.mpr (fun ho ↦ absurd ho hnotOdd), zero_add, oddParityWrithe_def]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have heq_pt :
      innerPointIndicator b a.tailComp a.tailPos = innerPointIndicator b a.headComp a.headPos := by
    have h1 := innerPointIndicator_eq_of_avoids b a.tailComp (hav b hb); rwa [← hth]
  apply ite_odd_congr
  rw [innerEndpointCount_insert_of_ne haD (fun hEq ↦ haD (hEq ▸ hb)), add_comm]
  exact odd_add_even_iff
    ⟨innerPointIndicator b a.headComp a.headPos, by rw [innerContrib_def, heq_pt]⟩

private lemma innerPointIndicator_slide {c : ℕ} {a₁ a₂ : GaussArrow c}
    (htc : a₁.tailComp = a₂.tailComp) (hhc : a₁.headComp = a₂.headComp) (m : Fin c) (r : ℕ)
    (hrt : a₁.tailComp = m → r < min a₁.tailPos a₂.tailPos ∨ max a₁.tailPos a₂.tailPos < r)
    (hrh : a₁.headComp = m → r < min a₁.headPos a₂.headPos ∨ max a₁.headPos a₂.headPos < r) :
    innerPointIndicator a₁ m r = innerPointIndicator a₂ m r := by
  rw [innerPointIndicator_def, innerPointIndicator_def]
  exact if_ctx_congr ⟨fun ⟨hth, htm, _, _⟩ ↦ by
    have := hrt htm; have := hrh (hth.symm.trans htm)
    exact ⟨htc.symm.trans (hth.trans hhc), htc.symm.trans htm, by omega, by omega⟩,
    fun ⟨hth', htm', _, _⟩ ↦ by
    have hth := htc.trans (hth'.trans hhc.symm); have htm := htc.trans htm'
    have := hrt htm; have := hrh (hth.symm.trans htm); exact ⟨hth, htm, by omega, by omega⟩⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma innerContrib_slide_bg {c : ℕ} {a₁ a₂ b : GaussArrow c}
    (htc : a₁.tailComp = a₂.tailComp) (hhc : a₁.headComp = a₂.headComp)
    (havt : AvoidsSegment b a₁.tailComp a₁.tailPos a₂.tailPos)
    (havh : AvoidsSegment b a₁.headComp a₁.headPos a₂.headPos) :
    innerContrib a₁ b = innerContrib a₂ b := by
  rw [innerContrib_def, innerContrib_def,
    innerPointIndicator_slide htc hhc b.tailComp b.tailPos
      (fun h ↦ havt.1 h.symm) (fun h ↦ havh.1 h.symm),
    innerPointIndicator_slide htc hhc b.headComp b.headPos
      (fun h ↦ havt.2 h.symm) (fun h ↦ havh.2 h.symm)]

private lemma indicator_disjoint_segments_sum_one {p₁ q₁ p₂ q₂ : ℕ}
    (hds : DisjointSegments p₁ q₁ p₂ q₂) :
    (if min p₁ p₂ < q₁ ∧ q₁ < max p₁ p₂ then 1 else 0) +
      (if min q₁ q₂ < p₁ ∧ p₁ < max q₁ q₂ then 1 else 0) = 1 := by
  rcases hds with ⟨_, _, _⟩; split_ifs with h1 h2 <;> first | rfl | omega

private lemma same_comp_slide_sum {c : ℕ} {c₁ c₂ : Fin c} {p₁ q₁ p₂ q₂ : ℕ} {s₁ s₂ : Bool}
    (hc12 : c₁ = c₂) (hds : DisjointSegments p₁ q₁ p₂ q₂) :
    (innerPointIndicator (⟨c₁, p₁, c₂, p₂, s₁⟩ : GaussArrow c) c₁ q₁ +
      innerPointIndicator (⟨c₁, p₁, c₂, p₂, s₁⟩ : GaussArrow c) c₂ q₂) +
    (innerPointIndicator (⟨c₁, q₁, c₂, q₂, s₂⟩ : GaussArrow c) c₁ p₁ +
      innerPointIndicator (⟨c₁, q₁, c₂, q₂, s₂⟩ : GaussArrow c) c₂ p₂) = 2 := by
  have hpt (x y r : ℕ) (s : Bool) (m : Fin c) (hm : c₁ = m) :
      innerPointIndicator (⟨c₁, x, c₂, y, s⟩ : GaussArrow c) m r =
        if min x y < r ∧ r < max x y then 1 else 0 := by
    rw [innerPointIndicator_def]
    exact if_ctx_congr ⟨fun h ↦ h.2.2, fun h ↦ ⟨hc12, hm, h⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h1 := indicator_disjoint_segments_sum_one hds
  have h2 : (if min p₁ p₂ < q₂ ∧ q₂ < max p₁ p₂ then 1 else 0) +
      (if min q₁ q₂ < p₂ ∧ p₂ < max q₁ q₂ then 1 else 0) = 1 := by
    simpa only [min_comm p₂ p₁, max_comm p₂ p₁, min_comm q₂ q₁, max_comm q₂ q₁] using
      indicator_disjoint_segments_sum_one hds.symm
  rw [hpt p₁ p₂ q₁ s₁ c₁ rfl, hpt p₁ p₂ q₂ s₁ c₂ hc12,
    hpt q₁ q₂ p₁ s₂ c₁ rfl, hpt q₁ q₂ p₂ s₂ c₂ hc12]; omega

private lemma oddParityWrithe_omega2 {c : ℕ} {aPos aNeg : GaussArrow c} {D : GaussDiagram c}
    (h : IsOmega2Pair aPos aNeg D) :
    oddParityWrithe (insert aPos (insert aNeg D)) = oddParityWrithe D := by
  rcases h with ⟨hpD, hnD, hsPos, hsNeg, htc, hhc, _, _, hdisj, hav⟩
  have hpne : aPos ≠ aNeg := fun heq ↦ by
    have hs := congrArg GaussArrow.isPositive heq; rw [hsPos, hsNeg] at hs; cases hs
  have hp_not_ins : aPos ∉ insert aNeg D := by simp [hpne, hpD]
  let D' := insert aPos (insert aNeg D)
  have hmut_even : Even (innerContrib aPos aNeg + innerContrib aNeg aPos) := by
    by_cases hth : aPos.tailComp = aPos.headComp
    · rcases aPos with ⟨c₁, p₁, c₂, p₂, sp⟩; rcases aNeg with ⟨c₁', q₁, c₂', q₂, sn⟩
      dsimp only at htc hhc hth hdisj; subst htc hhc
      have hsum2 : innerContrib ⟨c₁, p₁, c₂, p₂, sp⟩ ⟨c₁, q₁, c₂, q₂, sn⟩ +
          innerContrib ⟨c₁, q₁, c₂, q₂, sn⟩ ⟨c₁, p₁, c₂, p₂, sp⟩ = 2 := by
        rw [innerContrib_def, innerContrib_def]
        exact same_comp_slide_sum hth (hdisj hth)
      exact hsum2 ▸ ⟨1, rfl⟩
    · have hth' : aNeg.tailComp ≠ aNeg.headComp := fun h0 ↦ hth (htc.trans (h0.trans hhc.symm))
      simp [hth, hth']
  have hpair_parity : Odd (innerEndpointCount aPos D') ↔ Odd (innerEndpointCount aNeg D') := by
    apply odd_iff_of_even_add
    rw [innerEndpointCount_insert_self hp_not_ins, Finset.sum_insert hnD,
      innerEndpointCount_insert_of_ne hp_not_ins hpne.symm, innerEndpointCount_insert_self hnD,
      Finset.sum_congr rfl fun b hb ↦
        (innerContrib_slide_bg htc hhc (hav b hb).1 (hav b hb).2).symm]
    have hrew : (innerContrib aPos aNeg + ∑ b ∈ D, innerContrib aPos b) +
        (innerContrib aNeg aPos + ∑ b ∈ D, innerContrib aPos b) =
        (innerContrib aPos aNeg + innerContrib aNeg aPos) +
        2 * ∑ b ∈ D, innerContrib aPos b := by omega
    rw [hrew]; exact hmut_even.add (even_two_mul _)
  rw [oddParityWrithe_def, Finset.sum_insert hp_not_ins, Finset.sum_insert hnD, ← add_assoc]
  have hcancel : (if Odd (innerEndpointCount aPos D') then aPos.signInt else 0) +
      (if Odd (innerEndpointCount aNeg D') then aNeg.signInt else 0) = 0 := by
    rw [ite_odd_congr hpair_parity.symm]
    by_cases hodd : Odd (innerEndpointCount aPos D') <;>
      simp [hodd, GaussArrow.signInt_def, hsPos, hsNeg]
  rw [hcancel, zero_add, oddParityWrithe_def]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨havt, havh⟩ := hav b hb
  have hcontrib_eq : innerContrib b aPos = innerContrib b aNeg := by
    rw [innerContrib_def, innerContrib_def, innerPointIndicator_eq_of_avoids b aPos.tailComp havt,
      innerPointIndicator_eq_of_avoids b aPos.headComp havh, htc, hhc]
  have hcnt_b : innerEndpointCount b D' = innerEndpointCount b D + 2 * innerContrib b aNeg := by
    rw [innerEndpointCount_insert_of_ne hp_not_ins (fun h0 ↦ hpD (h0 ▸ hb)),
      innerEndpointCount_insert_of_ne hnD (fun h0 ↦ hnD (h0 ▸ hb)), hcontrib_eq]; omega
  apply ite_odd_congr; rw [hcnt_b]; exact odd_add_even_iff (even_two_mul _)

private lemma innerPointIndicator_third_seg {c : ℕ} {c₁ c₂ c₃ : Fin c} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    {s : Bool} (hds₁₃ : c₁ = c₃ → DisjointSegments p₁ q₁ p₃ q₃)
    (hds₂₃ : c₂ = c₃ → DisjointSegments p₂ q₂ p₃ q₃) :
    innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₃ p₃ =
      innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₃ q₃ := by
  rw [innerPointIndicator_def, innerPointIndicator_def]; dsimp only
  refine if_ctx_congr ⟨fun ⟨hc, hc13, _, _⟩ ↦ ⟨hc, hc13, ?_⟩,
    fun ⟨hc, hc13, _, _⟩ ↦ ⟨hc, hc13, ?_⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) <;>
  · rcases hds₁₃ hc13 with ⟨_, _, _⟩; rcases hds₂₃ (hc.symm.trans hc13) with ⟨_, _, _⟩; omega

private lemma omega3_pair_even {c : ℕ} {c₁ c₂ c₃ : Fin c} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s : Bool}
    (hds₁₂ : c₁ = c₂ → DisjointSegments p₁ q₁ p₂ q₂)
    (hds₁₃ : c₁ = c₃ → DisjointSegments p₁ q₁ p₃ q₃)
    (hds₂₃ : c₂ = c₃ → DisjointSegments p₂ q₂ p₃ q₃) :
    Even ((innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₁ q₁ +
        innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₂ q₂ +
        innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₃ p₃ +
        innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₃ q₃) +
      (innerPointIndicator (⟨c₁, q₁, c₂, q₂, s⟩ : GaussArrow c) c₁ p₁ +
        innerPointIndicator (⟨c₁, q₁, c₂, q₂, s⟩ : GaussArrow c) c₂ p₂ +
        innerPointIndicator (⟨c₁, q₁, c₂, q₂, s⟩ : GaussArrow c) c₃ p₃ +
        innerPointIndicator (⟨c₁, q₁, c₂, q₂, s⟩ : GaussArrow c) c₃ q₃)) := by
  by_cases hc12 : c₁ = c₂
  · have hs := same_comp_slide_sum (c := c) (s₁ := s) (s₂ := s) hc12 (hds₁₂ hc12)
    rw [innerPointIndicator_third_seg (s := s) hds₁₃ hds₂₃,
      innerPointIndicator_third_seg (s := s)
        (fun h ↦ (hds₁₃ h).swap_left) (fun h ↦ (hds₂₃ h).swap_left)]
    exact ⟨1 + innerPointIndicator (⟨c₁, p₁, c₂, p₂, s⟩ : GaussArrow c) c₃ q₃ +
      innerPointIndicator (⟨c₁, q₁, c₂, q₂, s⟩ : GaussArrow c) c₃ q₃, by omega⟩
  · have hzero (x y : ℕ) (m : Fin c) (r : ℕ) :
        innerPointIndicator (⟨c₁, x, c₂, y, s⟩ : GaussArrow c) m r = 0 := by
      rw [innerPointIndicator_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc12
    simp [hzero]

private lemma omega3_chord_parity {c : ℕ} {D D' D₀ : GaussDiagram c}
    {x x' y z y' z' : GaussArrow c} {c₁ c₂ c₃ : Fin c} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s : Bool}
    (hx : x = ⟨c₁, p₁, c₂, p₂, s⟩) (hx' : x' = ⟨c₁, q₁, c₂, q₂, s⟩)
    (hc1 : innerEndpointCount x D =
      (innerContrib x y + innerContrib x z) + ∑ b ∈ D₀, innerContrib x b)
    (hc2 : innerEndpointCount x' D' =
      (innerContrib x' y' + innerContrib x' z') + ∑ b ∈ D₀, innerContrib x' b)
    (hexp1 : innerContrib x y + innerContrib x z = innerPointIndicator x c₁ q₁ +
      innerPointIndicator x c₂ q₂ + innerPointIndicator x c₃ p₃ + innerPointIndicator x c₃ q₃)
    (hexp2 : innerContrib x' y' + innerContrib x' z' = innerPointIndicator x' c₁ p₁ +
      innerPointIndicator x' c₂ p₂ + innerPointIndicator x' c₃ p₃ + innerPointIndicator x' c₃ q₃)
    (hds₁₂ : c₁ = c₂ → DisjointSegments p₁ q₁ p₂ q₂)
    (hds₁₃ : c₁ = c₃ → DisjointSegments p₁ q₁ p₃ q₃)
    (hds₂₃ : c₂ = c₃ → DisjointSegments p₂ q₂ p₃ q₃)
    (hav : ∀ b ∈ D₀, AvoidsSegment b c₁ p₁ q₁ ∧ AvoidsSegment b c₂ p₂ q₂) :
    Odd (innerEndpointCount x D) ↔ Odd (innerEndpointCount x' D') := by
  have hbg : ∑ b ∈ D₀, innerContrib x' b = ∑ b ∈ D₀, innerContrib x b :=
    Finset.sum_congr rfl fun b hb ↦ by
      subst hx hx'
      exact (innerContrib_slide_bg (a₁ := ⟨c₁, p₁, c₂, p₂, s⟩) (a₂ := ⟨c₁, q₁, c₂, q₂, s⟩)
        rfl rfl (hav b hb).1 (hav b hb).2).symm
  apply odd_iff_of_even_add; rw [hc1, hc2, hbg]
  have hrew : ((innerContrib x y + innerContrib x z) + ∑ b ∈ D₀, innerContrib x b) +
      ((innerContrib x' y' + innerContrib x' z') + ∑ b ∈ D₀, innerContrib x b) =
      ((innerContrib x y + innerContrib x z) + (innerContrib x' y' + innerContrib x' z')) +
      2 * ∑ b ∈ D₀, innerContrib x b := by omega
  rw [hrew, hexp1, hexp2, hx, hx']; exact (omega3_pair_even hds₁₂ hds₁₃ hds₂₃).add (even_two_mul _)

private lemma oddParityWrithe_omega3 {c : ℕ} {D D' : GaussDiagram c} (h : IsOmega3Move D D') :
    oddParityWrithe D = oddParityWrithe D' := by
  rcases h with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, hrest⟩; dsimp only at hrest
  set a₁₂ : GaussArrow c := ⟨c₁, p₁, c₂, p₂, s₁₂⟩; set a₂₃ : GaussArrow c := ⟨c₂, q₂, c₃, q₃, s₂₃⟩
  set a₁₃ : GaussArrow c := ⟨c₁, q₁, c₃, p₃, s₁₃⟩; set a'₁₂ : GaussArrow c := ⟨c₁, q₁, c₂, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow c := ⟨c₂, p₂, c₃, p₃, s₂₃⟩; set a'₁₃ : GaussArrow c := ⟨c₁, p₁, c₃, q₃, s₁₃⟩
  rcases hrest with ⟨hD, hD', ha₁₂D, ha₂₃D, ha₁₃D, ha'₁₂D, ha'₂₃D, ha'₁₃D,
    hp1, _, hp3, hds₁₂, hds₂₃, hds₁₃, _, hav⟩
  have hne₁₂_₂₃ : a₁₂ ≠ a₂₃ := fun heq ↦ by
    rcases hds₁₂ (congrArg GaussArrow.tailComp heq) with ⟨_, _, _⟩
    have : p₁ = q₂ := congrArg GaussArrow.tailPos heq; omega
  have hne'₁₂_₂₃ : a'₁₂ ≠ a'₂₃ := fun heq ↦ by
    rcases hds₁₂ (congrArg GaussArrow.tailComp heq) with ⟨_, _, _⟩
    have : q₁ = p₂ := congrArg GaussArrow.tailPos heq; omega
  have hne₁₂_₁₃ : a₁₂ ≠ a₁₃ := fun heq ↦ hp1 (congrArg GaussArrow.tailPos heq)
  have hne₂₃_₁₃ : a₂₃ ≠ a₁₃ := fun heq ↦ hp3.symm (congrArg GaussArrow.headPos heq)
  have hne'₁₂_₁₃ : a'₁₂ ≠ a'₁₃ := fun heq ↦ hp1.symm (congrArg GaussArrow.tailPos heq)
  have hne'₂₃_₁₃ : a'₂₃ ≠ a'₁₃ := fun heq ↦ hp3 (congrArg GaussArrow.headPos heq)
  have hm₂₃ : a₂₃ ∉ insert a₁₃ D₀ := fun hm ↦ (Finset.mem_insert.mp hm).elim hne₂₃_₁₃ ha₂₃D
  have hm₁₂ : a₁₂ ∉ insert a₂₃ (insert a₁₃ D₀) := fun hm ↦
    (Finset.mem_insert.mp hm).elim hne₁₂_₂₃ fun hm' ↦ (Finset.mem_insert.mp hm').elim hne₁₂_₁₃ ha₁₂D
  have hm'₂₃ : a'₂₃ ∉ insert a'₁₃ D₀ := fun hm ↦ (Finset.mem_insert.mp hm).elim hne'₂₃_₁₃ ha'₂₃D
  have hm'₁₂ : a'₁₂ ∉ insert a'₂₃ (insert a'₁₃ D₀) := fun hm ↦
    (Finset.mem_insert.mp hm).elim hne'₁₂_₂₃ fun hm' ↦
      (Finset.mem_insert.mp hm').elim hne'₁₂_₁₃ ha'₁₂D
  have hpar₁₂ : Odd (innerEndpointCount a₁₂ D) ↔ Odd (innerEndpointCount a'₁₂ D') :=
    omega3_chord_parity rfl rfl
      (by rw [hD, innerEndpointCount_insert_self hm₁₂, Finset.sum_insert hm₂₃,
            Finset.sum_insert ha₁₃D, add_assoc])
      (by rw [hD', innerEndpointCount_insert_self hm'₁₂, Finset.sum_insert hm'₂₃,
            Finset.sum_insert ha'₁₃D, add_assoc])
      (by simp only [innerContrib_def, a₂₃, a₁₃]; omega)
      (by simp only [innerContrib_def, a'₂₃, a'₁₃]; omega)
      hds₁₂ hds₁₃ hds₂₃ (fun b hb ↦ ⟨(hav b hb).1, (hav b hb).2.1⟩)
  have hpar₂₃ : Odd (innerEndpointCount a₂₃ D) ↔ Odd (innerEndpointCount a'₂₃ D') :=
    omega3_chord_parity (c₁ := c₂) (c₂ := c₃) (c₃ := c₁)
      (p₁ := q₂) (q₁ := p₂) (p₂ := q₃) (q₂ := p₃) (p₃ := p₁) (q₃ := q₁) rfl rfl
      (by rw [hD, innerEndpointCount_insert_of_ne hm₁₂ hne₁₂_₂₃.symm,
            innerEndpointCount_insert_self hm₂₃, Finset.sum_insert ha₁₃D, add_assoc])
      (by rw [hD', innerEndpointCount_insert_of_ne hm'₁₂ hne'₁₂_₂₃.symm,
            innerEndpointCount_insert_self hm'₂₃, Finset.sum_insert ha'₁₃D, add_assoc])
      (by simp only [innerContrib_def, a₁₂, a₁₃]; omega)
      (by simp only [innerContrib_def, a'₁₂, a'₁₃]; omega)
      (fun h ↦ (hds₂₃ h).swap_right.swap_left) (fun h ↦ (hds₁₂ h.symm).symm.swap_left)
      (fun h ↦ (hds₁₃ h.symm).symm.swap_left)
      (fun b hb ↦ ⟨(hav b hb).2.1.swap, (hav b hb).2.2.swap⟩)
  have hpar₁₃ : Odd (innerEndpointCount a₁₃ D) ↔ Odd (innerEndpointCount a'₁₃ D') :=
    omega3_chord_parity (c₁ := c₁) (c₂ := c₃) (c₃ := c₂)
      (p₁ := q₁) (q₁ := p₁) (p₂ := p₃) (q₂ := q₃) (p₃ := p₂) (q₃ := q₂) rfl rfl
      (by rw [hD, innerEndpointCount_insert_of_ne hm₁₂ hne₁₂_₁₃.symm,
            innerEndpointCount_insert_of_ne hm₂₃ hne₂₃_₁₃.symm,
            innerEndpointCount_insert_self ha₁₃D, add_assoc])
      (by rw [hD', innerEndpointCount_insert_of_ne hm'₁₂ hne'₁₂_₁₃.symm,
            innerEndpointCount_insert_of_ne hm'₂₃ hne'₂₃_₁₃.symm,
            innerEndpointCount_insert_self ha'₁₃D, add_assoc])
      (by simp only [innerContrib_def, a₁₂, a₂₃]; omega)
      (by simp only [innerContrib_def, a'₁₂, a'₂₃]; omega)
      (fun h ↦ (hds₁₃ h).swap_left) (fun h ↦ (hds₁₂ h).swap_left) (fun h ↦ (hds₂₃ h.symm).symm)
      (fun b hb ↦ ⟨(hav b hb).1.swap, (hav b hb).2.2⟩)
  have hbg_cnt (b : GaussArrow c) (hb : b ∈ D₀) :
      innerEndpointCount b D = innerEndpointCount b D' := by
    rw [hD, innerEndpointCount_insert_of_ne hm₁₂ (fun h0 ↦ ha₁₂D (h0 ▸ hb)),
      innerEndpointCount_insert_of_ne hm₂₃ (fun h0 ↦ ha₂₃D (h0 ▸ hb)),
      innerEndpointCount_insert_of_ne ha₁₃D (fun h0 ↦ ha₁₃D (h0 ▸ hb)),
      hD', innerEndpointCount_insert_of_ne hm'₁₂ (fun h0 ↦ ha'₁₂D (h0 ▸ hb)),
      innerEndpointCount_insert_of_ne hm'₂₃ (fun h0 ↦ ha'₂₃D (h0 ▸ hb)),
      innerEndpointCount_insert_of_ne ha'₁₃D (fun h0 ↦ ha'₁₃D (h0 ▸ hb))]
    simp only [innerContrib_def, a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃]; omega
  conv_lhs => rw [oddParityWrithe_def, hD, Finset.sum_insert hm₁₂, Finset.sum_insert hm₂₃,
    Finset.sum_insert ha₁₃D]
  conv_rhs => rw [oddParityWrithe_def, hD', Finset.sum_insert hm'₁₂, Finset.sum_insert hm'₂₃,
    Finset.sum_insert ha'₁₃D]
  simp only [← hD, ← hD']
  rw [show a₁₂.signInt = a'₁₂.signInt from rfl, show a₂₃.signInt = a'₂₃.signInt from rfl,
    show a₁₃.signInt = a'₁₃.signInt from rfl, ite_odd_congr hpar₁₂, ite_odd_congr hpar₂₃,
    ite_odd_congr hpar₁₃]
  congr 3; exact Finset.sum_congr rfl fun b hb ↦ by rw [hbg_cnt b hb]

/-- Manturov's theorem on based Gauss diagrams: `D ~ D' → w_odd(D) = w_odd(D')`. -/
theorem oddParityWrithe_eq_of_gaussReidemeisterEquiv {c : ℕ} {D D' : GaussDiagram c}
    (h : GaussReidemeisterEquiv D D') : oddParityWrithe D = oddParityWrithe D' := by
  induction h with
  | refl => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | omega1 h₁ => exact (oddParityWrithe_omega1 h₁).symm
  | omega2 h₂ => exact (oddParityWrithe_omega2 h₂).symm
  | omega3 h₃ => exact oddParityWrithe_omega3 h₃
  | reparam hf => exact (oddParityWrithe_reparamDiagram hf _).symm

/-! ### Part 4: Cyclic Basepoint Shifts, Closed-Circle Invariance, and the Virtual Trefoil -/

/-- Coordinate-level elementary cyclic basepoint shift sending `(k, pMin) ↦ pMax`. -/
@[expose] def cyclicShiftCoord {c : ℕ} (k : Fin c) (pMin pMax : ℕ) (m : Fin c) (p : ℕ) : ℕ :=
  if m = k ∧ p = pMin then pMax else p

lemma cyclicShiftCoord_def {c : ℕ} (k : Fin c) (pMin pMax : ℕ) (m : Fin c) (p : ℕ) :
    cyclicShiftCoord k pMin pMax m p = if m = k ∧ p = pMin then pMax else p := rfl

/-- Elementary cyclic basepoint shift `τ_{k, pMin, pMax}(D)` on a based Gauss diagram `D`. -/
@[expose] def cyclicBasepointShift {c : ℕ} (k : Fin c) (pMin pMax : ℕ) (D : GaussDiagram c) :
    GaussDiagram c := reparamDiagram (cyclicShiftCoord k pMin pMax) D

lemma cyclicBasepointShift_def {c : ℕ} (k : Fin c) (pMin pMax : ℕ) (D : GaussDiagram c) :
    cyclicBasepointShift k pMin pMax D = reparamDiagram (cyclicShiftCoord k pMin pMax) D := rfl

@[simp, grind =]
lemma cyclicBasepointShift_empty {c : ℕ} (k : Fin c) (pMin pMax : ℕ) :
    cyclicBasepointShift k pMin pMax (∅ : GaussDiagram c) = ∅ := reparamDiagram_empty _

/-- Predicate asserting that `D` is well-formed, `pMin < pMax`, and every component-`k` endpoint of
`D` lies in `[pMin, pMax)`. -/
@[expose] def AdmitsCyclicShift {c : ℕ} (k : Fin c) (pMin pMax : ℕ) (D : GaussDiagram c) : Prop :=
  GaussDiagram.IsWellFormed D ∧ pMin < pMax ∧
    ∀ a ∈ D, (a.tailComp = k → pMin ≤ a.tailPos ∧ a.tailPos < pMax) ∧
      (a.headComp = k → pMin ≤ a.headPos ∧ a.headPos < pMax)

@[grind =]
lemma admitsCyclicShift_iff {c : ℕ} (k : Fin c) (pMin pMax : ℕ)
    (D : GaussDiagram c) :
    AdmitsCyclicShift k pMin pMax D ↔ GaussDiagram.IsWellFormed D ∧ pMin < pMax ∧
      ∀ a ∈ D, (a.tailComp = k → pMin ≤ a.tailPos ∧ a.tailPos < pMax) ∧
        (a.headComp = k → pMin ≤ a.headPos ∧ a.headPos < pMax) := Iff.rfl

/-- Computable decidability of `AdmitsCyclicShift`. -/
@[instance_reducible]
instance instDecidableAdmitsCyclicShift {c : ℕ} (k : Fin c) (pMin pMax : ℕ)
    (D : GaussDiagram c) : Decidable (AdmitsCyclicShift k pMin pMax D) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma cyclicShiftCoord_inj_of_lt {c : ℕ} {k : Fin c} {pMin pMax : ℕ}
    {m₁ m₂ : Fin c} {p₁ p₂ : ℕ} (hp₁ : m₁ = k → p₁ < pMax) (hp₂ : m₂ = k → p₂ < pMax)
    (hm : m₁ = m₂)
    (heq : cyclicShiftCoord k pMin pMax m₁ p₁ = cyclicShiftCoord k pMin pMax m₂ p₂) :
    p₁ = p₂ := by
  subst hm; rw [cyclicShiftCoord, cyclicShiftCoord] at heq
  by_cases h1 : m₁ = k ∧ p₁ = pMin <;> by_cases h2 : m₁ = k ∧ p₂ = pMin
  · exact h1.2.trans h2.2.symm
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2] at heq
    have := hp₂ h1.1; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at heq
    have := hp₁ h2.1; omega
  · rwa [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2] at heq

private lemma injOn_reparam_cyclicShiftCoord {c : ℕ} {k : Fin c} {pMin pMax : ℕ}
    {D : GaussDiagram c} (h : AdmitsCyclicShift k pMin pMax D) :
    Set.InjOn (GaussArrow.reparam (cyclicShiftCoord k pMin pMax)) (D : Set (GaussArrow c)) := by
  rintro ⟨tc₁, tp₁, hc₁, hp₁, s₁⟩ ha ⟨tc₂, tp₂, hc₂, hp₂, s₂⟩ hb heq
  have ha_b := h.2.2 _ ha; have hb_b := h.2.2 _ hb
  simp only [GaussArrow.reparam_def, GaussArrow.mk.injEq] at heq ⊢
  rcases heq with ⟨rfl, htp, rfl, hhp, rfl⟩
  exact ⟨rfl, cyclicShiftCoord_inj_of_lt (fun h0 ↦ (ha_b.1 h0).2) (fun h0 ↦ (hb_b.1 h0).2) rfl htp,
    rfl, cyclicShiftCoord_inj_of_lt (fun h0 ↦ (ha_b.2 h0).2) (fun h0 ↦ (hb_b.2 h0).2) rfl hhp, rfl⟩

private lemma innerContrib_cyclicShift_nonincident {c : ℕ} {k : Fin c} {pMin pMax : ℕ}
    {D : GaussDiagram c} (h : AdmitsCyclicShift k pMin pMax D) {a b : GaussArrow c}
    (ha : a ∈ D) (ht_ne : ¬(a.tailComp = k ∧ a.tailPos = pMin))
    (hh_ne : ¬(a.headComp = k ∧ a.headPos = pMin)) :
    let τ := GaussArrow.reparam (cyclicShiftCoord k pMin pMax)
    innerContrib (τ a) (τ b) = innerContrib a b := by
  intro τ; have ha_b := h.2.2 a ha
  have hpt (m : Fin c) (r : ℕ) :
      innerPointIndicator (τ a) m (cyclicShiftCoord k pMin pMax m r) =
        innerPointIndicator a m r := by
    simp only [innerPointIndicator_def, τ, cyclicShiftCoord, GaussArrow.tailComp_reparam,
      GaussArrow.headComp_reparam, GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
      ht_ne, hh_ne, ↓reduceIte]
    refine if_ctx_congr ⟨fun ⟨hth, htm, hlo, hhi⟩ ↦ ⟨hth, htm, ?_⟩,
      fun ⟨hth, htm, hlo, hhi⟩ ↦ ⟨hth, htm, ?_⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    · split_ifs at hlo hhi with hmr
      · have := (ha_b.1 (htm.trans hmr.1)).2
        have := (ha_b.2 (hth.symm.trans (htm.trans hmr.1))).2; omega
      · exact ⟨hlo, hhi⟩
    · split_ifs with hmr
      · have := lt_of_le_of_ne (ha_b.1 (htm.trans hmr.1)).1
          (fun p ↦ ht_ne ⟨htm.trans hmr.1, p.symm⟩)
        have := lt_of_le_of_ne (ha_b.2 (hth.symm.trans (htm.trans hmr.1))).1
          (fun p ↦ hh_ne ⟨hth.symm.trans (htm.trans hmr.1), p.symm⟩); omega
      · exact ⟨hlo, hhi⟩
  simp only [innerContrib_def, τ, GaussArrow.tailComp_reparam, GaussArrow.tailPos_reparam,
    GaussArrow.headComp_reparam, GaussArrow.headPos_reparam, hpt]

private lemma innerContrib_cyclicShift_incident {c : ℕ} {k : Fin c} {pMin pMax : ℕ}
    {D : GaussDiagram c} (h : AdmitsCyclicShift k pMin pMax D) {a b : GaussArrow c}
    (ha : a ∈ D) (hb : b ∈ D.erase a)
    (htk : a.tailComp = k) (hhk : a.headComp = k) (hinc : a.tailPos = pMin ∨ a.headPos = pMin) :
    let τ := GaussArrow.reparam (cyclicShiftCoord k pMin pMax)
    innerContrib (τ a) (τ b) = outerContrib a b := by
  intro τ
  have hdisj := h.1.disjointEndpoints_of_mem_erase ha hb
  have ha_b := h.2.2 a ha; have hb_b := h.2.2 b (Finset.mem_of_mem_erase hb)
  have ht_ne_h : a.tailPos ≠ a.headPos := fun hp ↦ by
    have hnd := h.1.isNonDegenerate ha
    rw [GaussArrow.isNonDegenerate_iff, GaussArrow.tailEndpoint_def,
      GaussArrow.headEndpoint_def] at hnd
    exact hnd (Prod.ext (htk.trans hhk.symm) hp)
  have hpt (m : Fin c) (r : ℕ) (hr : m = k → pMin ≤ r ∧ r < pMax)
      (hnet : (m, r) ≠ a.tailEndpoint) (hneh : (m, r) ≠ a.headEndpoint) :
      innerPointIndicator (τ a) m (cyclicShiftCoord k pMin pMax m r) =
        outerPointIndicator a m r := by
    by_cases hmk : m = k
    · subst hmk
      have hrt : r ≠ a.tailPos := fun hp ↦
        hnet (by rw [GaussArrow.tailEndpoint_def, htk, hp])
      have hrh : r ≠ a.headPos := fun hp ↦
        hneh (by rw [GaussArrow.headEndpoint_def, hhk, hp])
      have hrm : r ≠ pMin := fun hr0 ↦ hinc.elim (fun ht0 ↦ hrt (hr0.trans ht0.symm))
        (fun hh0 ↦ hrh (hr0.trans hh0.symm))
      have hbnd := hr rfl; have hat := ha_b.1 htk; have hah := ha_b.2 hhk
      simp only [innerPointIndicator_def, outerPointIndicator_def, τ, cyclicShiftCoord,
        GaussArrow.tailComp_reparam, GaussArrow.headComp_reparam, GaussArrow.tailPos_reparam,
        GaussArrow.headPos_reparam, htk, hhk, hrm, true_and, and_false, ↓reduceIte]
      rcases hinc with htmin | hhmin
      · have hne' : a.headPos ≠ pMin := fun hh0 ↦ ht_ne_h (htmin.trans hh0.symm)
        simp only [htmin, hne', ↓reduceIte]
        exact if_ctx_congr ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      · have hne' : a.tailPos ≠ pMin := fun ht0 ↦ ht_ne_h (ht0.trans hhmin.symm)
        simp only [hhmin, hne', ↓reduceIte]
        exact if_ctx_congr ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    · simp [innerPointIndicator_def, outerPointIndicator_def, τ, htk, Ne.symm hmk]
  rw [innerContrib_def, outerContrib_def, GaussArrow.tailComp_reparam, GaussArrow.tailPos_reparam,
    GaussArrow.headComp_reparam, GaussArrow.headPos_reparam,
    hpt b.tailComp b.tailPos hb_b.1
      (by simpa [GaussArrow.tailEndpoint_def] using hdisj.1.symm)
      (by simpa [GaussArrow.tailEndpoint_def] using hdisj.2.2.1.symm),
    hpt b.headComp b.headPos hb_b.2
      (by simpa [GaussArrow.headEndpoint_def] using hdisj.2.1.symm)
      (by simpa [GaussArrow.headEndpoint_def] using hdisj.2.2.2.symm)]

/-- Cyclic basepoint shift invariance under even component-`k` endpoint incidence. -/
theorem oddParityWrithe_cyclicBasepointShift {c : ℕ} {k : Fin c} {pMin pMax : ℕ}
    {D : GaussDiagram c} (h : AdmitsCyclicShift k pMin pMax D)
    (heven : Even (∑ b ∈ D, endpointIncidence k b)) :
    oddParityWrithe (cyclicBasepointShift k pMin pMax D) = oddParityWrithe D := by
  let τ := GaussArrow.reparam (cyclicShiftCoord k pMin pMax)
  have hinj : Set.InjOn τ (D : Set (GaussArrow c)) := injOn_reparam_cyclicShiftCoord h
  rw [oddParityWrithe_def, cyclicBasepointShift, reparamDiagram_def, Finset.sum_image hinj,
    oddParityWrithe_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have herase_eq : (D.image τ).erase (τ a) = (D.erase a).image τ := by
    ext y; simp only [Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hne, b, hb, hby⟩ ↦ ⟨b, ⟨fun hba ↦ hne (by rw [← hby, hba]), hb⟩, hby⟩,
      fun ⟨b, ⟨hba, hb⟩, hby⟩ ↦ ⟨fun hya ↦ hba (hinj hb ha (hby.trans hya)), b, hb, hby⟩⟩
  have hinj_erase : Set.InjOn τ (D.erase a : Set (GaussArrow c)) :=
    hinj.mono fun x hx ↦ Finset.mem_of_mem_erase hx
  rw [show (τ a).signInt = a.signInt from GaussArrow.signInt_reparam _ a]
  apply ite_odd_congr
  by_cases hth : a.tailComp = a.headComp
  · by_cases hinc : (a.tailComp = k ∧ a.tailPos = pMin) ∨ (a.headComp = k ∧ a.headPos = pMin)
    · have htk : a.tailComp = k := hinc.elim (fun h0 ↦ h0.1) (fun h0 ↦ hth.trans h0.1)
      have hhk : a.headComp = k := hth.symm.trans htk
      rw [innerEndpointCount_def, herase_eq, Finset.sum_image hinj_erase,
        Finset.sum_congr rfl fun b hb ↦ innerContrib_cyclicShift_incident h ha hb htk hhk
          (hinc.elim (fun h0 ↦ Or.inl h0.2) (fun h0 ↦ Or.inr h0.2)), ← outerEndpointCount_def]
      have ha_inc : endpointIncidence k a = 2 := by simp [endpointIncidence_def, htk, hhk]
      have htot : ∑ b ∈ D, endpointIncidence k b =
          2 + ∑ b ∈ D.erase a, endpointIncidence k b := by
        rw [← Finset.add_sum_erase D (endpointIncidence k) ha, ha_inc]
      have heven_rem : Even (∑ b ∈ D.erase a, endpointIncidence k b) := by
        rw [htot, Nat.even_add] at heven; exact heven.mp ⟨1, rfl⟩
      have hpart := innerEndpointCount_add_outerEndpointCount htk hhk
        (fun b hb ↦ h.1.disjointEndpoints_of_mem_erase ha hb)
      exact (odd_iff_of_even_add (hpart.symm ▸ heven_rem)).symm
    · rw [innerEndpointCount_def, herase_eq, Finset.sum_image hinj_erase, innerEndpointCount_def,
        Finset.sum_congr rfl fun b _ ↦ innerContrib_cyclicShift_nonincident h ha
          (fun h0 ↦ hinc (Or.inl h0)) (fun h0 ↦ hinc (Or.inr h0))]
  · have hth' : (τ a).tailComp ≠ (τ a).headComp := hth
    rw [innerEndpointCount_def,
      Finset.sum_eq_zero fun b _ ↦ innerContrib_eq_zero_of_tailComp_ne_headComp hth' b,
      innerEndpointCount_def,
      Finset.sum_eq_zero fun b _ ↦ innerContrib_eq_zero_of_tailComp_ne_headComp hth b]

/-- Explicit `2`-component well-formed Gauss diagram `{(0, 0, 0, 2, +), (0, 1, 1, 0, +)}` having odd
total endpoint incidence (`3`) on component `0`. -/
@[expose] def oddIncidenceExample : GaussDiagram 2 := {⟨0, 0, 0, 2, true⟩, ⟨0, 1, 1, 0, true⟩}

/-- `oddIncidenceExample` admits the shift `(0, 0) ↦ (0, 3)` and has odd incidence `3` on `0`. -/
theorem admitsCyclicShift_oddIncidenceExample :
    AdmitsCyclicShift 0 0 3 oddIncidenceExample ∧
      Odd (∑ b ∈ oddIncidenceExample, endpointIncidence 0 b) := by
  have hne : (⟨0, 0, 0, 2, true⟩ : GaussArrow 2) ≠ ⟨0, 1, 1, 0, true⟩ := fun h ↦ by cases h
  refine ⟨⟨⟨?_, ?_⟩, by decide, ?_⟩, ?_⟩
  · intro a ha; simp only [oddIncidenceExample, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [GaussArrow.isNonDegenerate_iff]
  · intro a ha b hb hab
    simp only [oddIncidenceExample, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | simp [GaussArrow.disjointEndpoints_iff]
  · intro a ha; simp only [oddIncidenceExample, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  · rw [oddIncidenceExample, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
      Finset.sum_singleton, endpointIncidence_def, endpointIncidence_def]
    decide

/-- Before shifting `(0, 0) ↦ (0, 3)`, `oddIncidenceExample` has `w_odd = 1`. -/
@[simp, grind =]
theorem oddParityWrithe_oddIncidenceExample :
    oddParityWrithe oddIncidenceExample = 1 := by
  have hne : (⟨0, 0, 0, 2, true⟩ : GaussArrow 2) ≠ ⟨0, 1, 1, 0, true⟩ := fun h ↦ by cases h
  have he2 : ({⟨0, 0, 0, 2, true⟩, ⟨0, 1, 1, 0, true⟩} : GaussDiagram 2).erase
      ⟨0, 1, 1, 0, true⟩ = {⟨0, 0, 0, 2, true⟩} := by
    rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton]; rfl
  rw [oddParityWrithe_def, oddIncidenceExample,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
  simp [innerEndpointCount_def, Finset.erase_insert (Finset.notMem_singleton.mpr hne), he2,
    innerContrib_def, innerPointIndicator_def, GaussArrow.signInt_def]

/-- After shifting `(0, 0) ↦ (0, 3)` on component `0`, `oddIncidenceExample` has `w_odd = 0`. -/
@[simp, grind =]
theorem oddParityWrithe_cyclicBasepointShift_oddIncidenceExample :
    oddParityWrithe (cyclicBasepointShift 0 0 3 oddIncidenceExample) = 0 := by
  have hne : (⟨0, 3, 0, 2, true⟩ : GaussArrow 2) ≠ ⟨0, 1, 1, 0, true⟩ := fun h ↦ by cases h
  have himg : cyclicBasepointShift 0 0 3 oddIncidenceExample =
      {⟨0, 3, 0, 2, true⟩, ⟨0, 1, 1, 0, true⟩} := by
    rw [cyclicBasepointShift_def, reparamDiagram_def, oddIncidenceExample, Finset.image_insert,
      Finset.image_singleton]; rfl
  have he2 : ({⟨0, 3, 0, 2, true⟩, ⟨0, 1, 1, 0, true⟩} : GaussDiagram 2).erase
      ⟨0, 1, 1, 0, true⟩ = {⟨0, 3, 0, 2, true⟩} := by
    rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton]; rfl
  rw [himg, oddParityWrithe_def, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton]
  simp [innerEndpointCount_def, Finset.erase_insert (Finset.notMem_singleton.mpr hne), he2,
    innerContrib_def, innerPointIndicator_def]

/-- Closed-`S¹` Gauss Reidemeister equivalence `D ~_{S¹} D'` on `1`-component diagrams `D_1`. -/
inductive ClosedCircleReidemeisterEquiv : GaussDiagram 1 → GaussDiagram 1 → Prop
  | refl (D) : ClosedCircleReidemeisterEquiv D D
  | symm {D D'} : ClosedCircleReidemeisterEquiv D D' → ClosedCircleReidemeisterEquiv D' D
  | trans {D₁ D₂ D₃} : ClosedCircleReidemeisterEquiv D₁ D₂ →
      ClosedCircleReidemeisterEquiv D₂ D₃ → ClosedCircleReidemeisterEquiv D₁ D₃
  | ofBased {D D'} : GaussReidemeisterEquiv D D' → ClosedCircleReidemeisterEquiv D D'
  | cyclicShift {pMin pMax D} :
      AdmitsCyclicShift 0 pMin pMax D →
        ClosedCircleReidemeisterEquiv D (cyclicBasepointShift 0 pMin pMax D)

/-- `ClosedCircleReidemeisterEquiv` is an equivalence relation on `GaussDiagram 1`. -/
theorem equivalence_closedCircleReidemeisterEquiv : Equivalence ClosedCircleReidemeisterEquiv :=
  ⟨ClosedCircleReidemeisterEquiv.refl, ClosedCircleReidemeisterEquiv.symm,
    ClosedCircleReidemeisterEquiv.trans⟩

/-- Closed-`S¹` Reidemeister invariance of Manturov's odd-parity writhe for `c = 1`. -/
theorem oddParityWrithe_eq_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') : oddParityWrithe D = oddParityWrithe D' := by
  induction h with
  | refl => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ofBased hb => exact oddParityWrithe_eq_of_gaussReidemeisterEquiv hb
  | @cyclicShift _ _ D₀ hsh => exact (oddParityWrithe_cyclicBasepointShift hsh
      ⟨D₀.card, by simp [endpointIncidence_zero_one, mul_two]⟩).symm

/-- Based `1`-component Gauss diagram `K_{3.1} = {(0, 0, 0, 2, +), (0, 1, 0, 3, +)}` of the virtual
trefoil knot. -/
@[expose] def virtualTrefoilDiagram : GaussDiagram 1 := {⟨0, 0, 0, 2, true⟩, ⟨0, 1, 0, 3, true⟩}

/-- The virtual trefoil diagram `K_{3.1}` is well-formed. -/
theorem isWellFormed_virtualTrefoilDiagram :
    GaussDiagram.IsWellFormed virtualTrefoilDiagram := by
  refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · simp only [virtualTrefoilDiagram, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [GaussArrow.isNonDegenerate_iff]
  · simp only [virtualTrefoilDiagram, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | simp [GaussArrow.disjointEndpoints_iff]

/-- The virtual trefoil diagram `K_{3.1}` has odd-parity writhe `w_odd(K_{3.1}) = 2`. -/
@[simp, grind =]
theorem oddParityWrithe_virtualTrefoilDiagram :
    oddParityWrithe virtualTrefoilDiagram = 2 := by
  have hne : (⟨0, 0, 0, 2, true⟩ : GaussArrow 1) ≠ ⟨0, 1, 0, 3, true⟩ := fun h ↦ by cases h
  have he2 : ({⟨0, 0, 0, 2, true⟩, ⟨0, 1, 0, 3, true⟩} : GaussDiagram 1).erase
      ⟨0, 1, 0, 3, true⟩ = {⟨0, 0, 0, 2, true⟩} := by
    rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton]; rfl
  rw [oddParityWrithe_def, virtualTrefoilDiagram,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
  simp [innerEndpointCount_def, Finset.erase_insert (Finset.notMem_singleton.mpr hne), he2,
    innerContrib_def, innerPointIndicator_def, GaussArrow.signInt_def]

/-- `w_odd(K_{3.1}) = 2 ≠ 0`. -/
theorem oddParityWrithe_virtualTrefoilDiagram_ne_zero :
    oddParityWrithe virtualTrefoilDiagram ≠ 0 := by
  rw [oddParityWrithe_virtualTrefoilDiagram]; decide

/-- Non-planarity of the virtual trefoil: `K_{3.1}` is not closed-`S¹` Reidemeister equivalent to
any all-even `1`-component Gauss diagram `D₀`. -/
theorem not_closedCircleReidemeisterEquiv_virtualTrefoilDiagram_of_isAllEven
    {D₀ : GaussDiagram 1} (hD₀ : IsAllEven D₀) :
    ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram D₀ := fun heq ↦ by
  have hw := oddParityWrithe_eq_of_closedCircleReidemeisterEquiv heq
  rw [oddParityWrithe_virtualTrefoilDiagram, oddParityWrithe_eq_zero_of_isAllEven hD₀] at hw; omega

end PaperLib.KnotTheory.Virtual
