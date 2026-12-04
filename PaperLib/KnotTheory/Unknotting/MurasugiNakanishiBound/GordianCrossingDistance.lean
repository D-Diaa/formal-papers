module

public import PaperLib.KnotTheory.BraidWord.SeifertEquivalence
public import PaperLib.KnotTheory.Braid.HalfTwist
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
public import Mathlib.Data.ENat.Basic
public import TauCeti.KnotTheory.Markov.Basic
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Equivalence
import TauCeti.KnotTheory.Markov.Components
import TauCeti.KnotTheory.SeifertMatrix.Alexander

/-!
# Gordian Crossing Distance and Unknotting Number for Seifert Matrices and Closed Braids

Defines Seifert crossing changes (`IsSeifertCrossingChange`), Seifert Gordian distance and
unknotting number (`seifertGordianDist`, `seifertUnknottingNumber`), closed-braid crossing changes
(`IsBraidCrossingChange`), and braid Gordian distance and unknotting number (`braidGordianDist`,
`braidUnknottingNumber`) directly on the canonical carriers
`TauCeti.KnotTheory.IntegralSquareMatrix.IsKnotSeifertMatrix`, `PaperLib.MarkovQuotient`, and
`TauCeti.BraidWord.integralSeifertMatrix`. Proves triangle-inequality and graph-distance APIs, the
braid-to-Seifert crossing-change rank-1 update identity, and evenness of Seifert loop count for
single-component closed braids under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.IsSeifertCrossingChange`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertGordianDist`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertUnknottingNumber`: Gordian crossing-change
  graph and distance on `S`-equivalence classes of knot Seifert matrices.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.IsBraidCrossingChange`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.braidGordianDist`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.braidUnknottingNumber`: braid crossing-change
  graph and distance on `PaperLib.MarkovQuotient`.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.exists_seifertMatrix_flipLetter_eq_add_vecMulVec`:
  single-letter sign flip induces a rank-`1` symmetric Seifert matrix update.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.le_seifertUnknottingNumber_of_step`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.half_natAbs_le_seifertUnknottingNumber_of_step`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.half_natAbs_le_braidUnknottingNumber_of_step`:
  general crossing-change step lower bounds on unknotting numbers.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.even_card_seifertLoops_of_componentCount_eq_one`:
  evenness of Seifert-loop count for knots.

## References

- J. Murakami, *Some metrics on classical knots*, Math. Ann. **270** (1985), 35–45.
- K. Murasugi, *On a certain numerical invariant of link types*, Trans. Amer. Math. Soc. **117**
  (1965), 387–422.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 6.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open Matrix TauCeti TauCeti.KnotTheory PaperLib
open IntegralSquareMatrix (SEquivalent)
open PaperLib.MarkovBraid (toMarkovQuotient)

/-! ### 1. Seifert Crossing Changes and Seifert Gordian Distance -/

/-- Two Seifert matrices differ by a **Seifert crossing change** via `ε • vecMulVec u u`. -/
def IsSeifertCrossingChange (X Y : IntegralSquareMatrix) : Prop :=
  X.IsKnotSeifertMatrix ∧ Y.IsKnotSeifertMatrix ∧ ∃ (m : ℕ)
    (V₁ V₂ : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1 ∨ ε = 0) ∧
    SEquivalent X ⟨m, V₁⟩ ∧ SEquivalent Y ⟨m, V₂⟩ ∧ V₂ = V₁ + ε • vecMulVec u u

/-- Defining formula for `IsSeifertCrossingChange`. -/
theorem isSeifertCrossingChange_def (X Y : IntegralSquareMatrix) :
    IsSeifertCrossingChange X Y = (X.IsKnotSeifertMatrix ∧ Y.IsKnotSeifertMatrix ∧ ∃ (m : ℕ)
      (V₁ V₂ : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1 ∨ ε = 0) ∧
      SEquivalent X ⟨m, V₁⟩ ∧ SEquivalent Y ⟨m, V₂⟩ ∧ V₂ = V₁ + ε • vecMulVec u u) := (rfl)

/-- Definitional characterization of `IsSeifertCrossingChange`. -/
@[grind =] theorem isSeifertCrossingChange_iff (X Y : IntegralSquareMatrix) :
    IsSeifertCrossingChange X Y ↔ X.IsKnotSeifertMatrix ∧ Y.IsKnotSeifertMatrix ∧ ∃ (m : ℕ)
      (V₁ V₂ : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1 ∨ ε = 0) ∧
      SEquivalent X ⟨m, V₁⟩ ∧ SEquivalent Y ⟨m, V₂⟩ ∧ V₂ = V₁ + ε • vecMulVec u u := Iff.rfl

/-- Symmetry of Seifert crossing changes. -/
theorem IsSeifertCrossingChange.symm {X Y : IntegralSquareMatrix}
    (h : IsSeifertCrossingChange X Y) : IsSeifertCrossingChange Y X := by
  rcases h with ⟨hX, hY, m, V₁, _, u, ε, hε, hXV₁, hYV₂, rfl⟩
  exact ⟨hY, hX, m, V₁ + ε • vecMulVec u u, V₁, u, -ε, by rcases hε with rfl | rfl | rfl <;> simp,
    hYV₂, hXV₁, by ext; simp [add_assoc]⟩

/-- Seifert crossing change is symmetric. -/
theorem isSeifertCrossingChange_comm (X Y : IntegralSquareMatrix) :
    IsSeifertCrossingChange X Y ↔ IsSeifertCrossingChange Y X := ⟨.symm, .symm⟩

private lemma isSeifertCrossingChange_congr {X X' Y Y' : IntegralSquareMatrix}
    (hX : SEquivalent X X') (hY : SEquivalent Y Y') :
    IsSeifertCrossingChange X Y = IsSeifertCrossingChange X' Y' :=
  have imp : ∀ {A A' B B'}, SEquivalent A A' → SEquivalent B B' → IsSeifertCrossingChange A B →
      IsSeifertCrossingChange A' B' := fun hA hB ⟨h1, h2, m, V₁, V₂, u, ε, hε, a, b, hV⟩ ↦
    ⟨hA.isKnotSeifertMatrix_iff.1 h1, hB.isKnotSeifertMatrix_iff.1 h2, m, V₁, V₂, u, ε, hε,
      hA.symm.trans a, hB.symm.trans b, hV⟩
  propext ⟨imp hX hY, imp hX.symm hY.symm⟩

private def seifertGordianGraph : SimpleGraph (Quot SEquivalent) where
  Adj x y := x ≠ y ∧ Quot.liftOn₂ x y IsSeifertCrossingChange
    (fun _ _ _ ↦ isSeifertCrossingChange_congr (.refl _))
    (fun _ _ _ h ↦ isSeifertCrossingChange_congr h (.refl _))
  symm := ⟨fun x y h ↦ ⟨h.1.symm, Quot.induction_on₂ x y (fun _ _ hxy ↦ hxy.symm) h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The **Seifert Gordian distance** between two integral Seifert matrices. -/
noncomputable def seifertGordianDist (X Y : IntegralSquareMatrix) : ℕ∞ :=
  seifertGordianGraph.edist (Quot.mk _ X) (Quot.mk _ Y)

/-- The **Seifert unknotting number** of `X`: its Gordian distance to `⟨0, 0⟩`. -/
noncomputable def seifertUnknottingNumber (X : IntegralSquareMatrix) : ℕ∞ :=
  seifertGordianDist X ⟨0, 0⟩

/-- Defining formula for `seifertUnknottingNumber`. -/
theorem seifertUnknottingNumber_def (X : IntegralSquareMatrix) :
    seifertUnknottingNumber X = seifertGordianDist X ⟨0, 0⟩ := (rfl)

/-- Seifert Gordian distance is symmetric. -/
theorem seifertGordianDist_comm (X Y : IntegralSquareMatrix) :
    seifertGordianDist X Y = seifertGordianDist Y X := SimpleGraph.edist_comm

/-- Triangle inequality for Seifert Gordian distance. -/
theorem seifertGordianDist_triangle (X Y Z : IntegralSquareMatrix) : seifertGordianDist X Z ≤
    seifertGordianDist X Y + seifertGordianDist Y Z := SimpleGraph.edist_triangle

/-- Seifert Gordian distance from a matrix to itself is zero. -/
@[simp, grind =] theorem seifertGordianDist_self (X : IntegralSquareMatrix) :
    seifertGordianDist X X = 0 := SimpleGraph.edist_self

/-- Seifert Gordian distance vanishes iff the two matrices are S-equivalent. -/
@[simp, grind =] theorem seifertGordianDist_eq_zero_iff (X Y : IntegralSquareMatrix) :
    seifertGordianDist X Y = 0 ↔ SEquivalent X Y := by
  rw [seifertGordianDist, SimpleGraph.edist_eq_zero_iff]
  exact ⟨fun h ↦ Relation.EqvGen.eqvGen_le (fun _ _ hxy ↦ hxy) X Y (Quot.eq.mp h), Quot.sound⟩

/-- S-equivalent matrices have equal Seifert unknotting number. -/
theorem SEquivalent.seifertUnknottingNumber_eq {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    seifertUnknottingNumber X = seifertUnknottingNumber Y := by
  simp [seifertUnknottingNumber, seifertGordianDist, Quot.sound h]

/-- The empty unknot Seifert matrix `⟨0, 0⟩` has Seifert unknotting number `0`. -/
@[simp, grind =] theorem seifertUnknottingNumber_zero : seifertUnknottingNumber ⟨0, 0⟩ = 0 :=
  seifertGordianDist_self _

/-- A Seifert matrix has Seifert unknotting number `0` iff it is S-equivalent to `⟨0, 0⟩`. -/
@[simp, grind =] theorem seifertUnknottingNumber_eq_zero_iff (X : IntegralSquareMatrix) :
    seifertUnknottingNumber X = 0 ↔ SEquivalent X ⟨0, 0⟩ := seifertGordianDist_eq_zero_iff X ⟨0, 0⟩

/-- One Seifert crossing change has Gordian distance at most `1`. -/
theorem IsSeifertCrossingChange.seifertGordianDist_le_one {X Y : IntegralSquareMatrix}
    (h : IsSeifertCrossingChange X Y) : seifertGordianDist X Y ≤ 1 :=
  SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| (em _).elim Or.inr fun hne ↦ Or.inl ⟨hne, h⟩

/-- A Seifert crossing change changes the Seifert unknotting number by at most `1`. -/
theorem IsSeifertCrossingChange.seifertUnknottingNumber_le {X Y : IntegralSquareMatrix}
    (h : IsSeifertCrossingChange X Y) : seifertUnknottingNumber X ≤ seifertUnknottingNumber Y + 1 :=
  (seifertGordianDist_triangle X Y ⟨0, 0⟩).trans ((add_le_add h.seifertGordianDist_le_one (le_refl
    _)).trans_eq (add_comm _ _))

/-- Any matrix with finite `seifertUnknottingNumber` is an integral knot Seifert matrix. -/
theorem isKnotSeifertMatrix_of_seifertUnknottingNumber_ne_top {X : IntegralSquareMatrix}
    (h : seifertUnknottingNumber X ≠ ⊤) : X.IsKnotSeifertMatrix := by
  obtain ⟨p⟩ := SimpleGraph.reachable_of_edist_ne_top h
  let P : Quot SEquivalent → Prop := Quot.lift IntegralSquareMatrix.IsKnotSeifertMatrix
    fun (_ _ : IntegralSquareMatrix) (e : SEquivalent _ _) ↦
      propext (SEquivalent.isKnotSeifertMatrix_iff e)
  have hp : ∀ {u v}, seifertGordianGraph.Walk u v → P v → P u := fun {u _} w hv ↦ by
    cases w with | nil => exact hv | @cons _ b _ hadj _ =>
      exact Quot.induction_on₂ u b (fun _ _ h ↦ h.1) hadj.2
  exact hp p (IntegralSquareMatrix.isKnotSeifertMatrix_iff.mpr (isKnotSeifertMatrix_of_isEmpty _))

/-! ### 2. Closed-Braid Gordian Distance and Braid-to-Seifert Update -/

/-- Two Markov classes differ by a **braid crossing change** via `(i, ε) ↔ (i, -ε)`. -/
def IsBraidCrossingChange (x y : MarkovQuotient) : Prop :=
  ∃ (n : ℕ) (u v : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (ε : ℤˣ),
    x = toMarkovQuotient ⟨n, (u ++ (i, ε) :: v).toBraid⟩ ∧
    y = toMarkovQuotient ⟨n, (u ++ (i, -ε) :: v).toBraid⟩

/-- Defining formula for `IsBraidCrossingChange`. -/
theorem isBraidCrossingChange_def (x y : MarkovQuotient) : IsBraidCrossingChange x y =
    ∃ (n : ℕ) (u v : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (ε : ℤˣ),
      x = toMarkovQuotient ⟨n, (u ++ (i, ε) :: v).toBraid⟩ ∧
      y = toMarkovQuotient ⟨n, (u ++ (i, -ε) :: v).toBraid⟩ := (rfl)

/-- Definitional characterization of `IsBraidCrossingChange`. -/
@[grind =] theorem isBraidCrossingChange_iff (x y : MarkovQuotient) :
    IsBraidCrossingChange x y ↔
      ∃ (n : ℕ) (u v : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (ε : ℤˣ),
        x = toMarkovQuotient ⟨n, (u ++ (i, ε) :: v).toBraid⟩ ∧
        y = toMarkovQuotient ⟨n, (u ++ (i, -ε) :: v).toBraid⟩ := Iff.rfl

/-- Closed-braid crossing changes are symmetric. -/
theorem IsBraidCrossingChange.symm {x y : MarkovQuotient} (h : IsBraidCrossingChange x y) :
    IsBraidCrossingChange y x := by
  rcases h with ⟨n, u, v, i, ε, rfl, rfl⟩; exact ⟨n, u, v, i, -ε, rfl, by simp⟩

/-- Closed-braid crossing change is symmetric. -/
theorem isBraidCrossingChange_comm (x y : MarkovQuotient) :
    IsBraidCrossingChange x y ↔ IsBraidCrossingChange y x := ⟨.symm, .symm⟩

private def braidGordianGraph : SimpleGraph MarkovQuotient where
  Adj x y := x ≠ y ∧ IsBraidCrossingChange x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The **braid Gordian distance** on `PaperLib.MarkovQuotient`. -/
noncomputable def braidGordianDist (x y : MarkovQuotient) : ℕ∞ := braidGordianGraph.edist x y

/-- The **braid unknotting number** of `x`: its Gordian distance to the `1`-strand unknot. -/
noncomputable def braidUnknottingNumber (x : MarkovQuotient) : ℕ∞ :=
  braidGordianDist x (toMarkovQuotient ⟨0, 1⟩)

/-- Defining formula for `braidUnknottingNumber`. -/
theorem braidUnknottingNumber_def (x : MarkovQuotient) :
    braidUnknottingNumber x = braidGordianDist x (toMarkovQuotient ⟨0, 1⟩) := (rfl)

/-- Braid Gordian distance is symmetric. -/
theorem braidGordianDist_comm (x y : MarkovQuotient) : braidGordianDist x y =
    braidGordianDist y x := SimpleGraph.edist_comm

/-- Triangle inequality for braid Gordian distance. -/
theorem braidGordianDist_triangle (x y z : MarkovQuotient) : braidGordianDist x z ≤
    braidGordianDist x y + braidGordianDist y z := SimpleGraph.edist_triangle

/-- Braid Gordian distance from a class to itself is `0`. -/
@[simp, grind =] theorem braidGordianDist_self (x : MarkovQuotient) :
    braidGordianDist x x = 0 := SimpleGraph.edist_self

/-- Braid Gordian distance vanishes iff the Markov equivalence classes coincide. -/
@[simp, grind =] theorem braidGordianDist_eq_zero_iff (x y : MarkovQuotient) :
    braidGordianDist x y = 0 ↔ x = y := SimpleGraph.edist_eq_zero_iff

/-- The unknot braid `⟨0, 1⟩` has braid unknotting number `0`. -/
@[simp, grind =] theorem braidUnknottingNumber_unknot :
    braidUnknottingNumber (toMarkovQuotient ⟨0, 1⟩) = 0 := braidGordianDist_self _

/-- A Markov class has braid unknotting number `0` iff it equals the unknot class `⟨0, 1⟩`. -/
@[simp, grind =] theorem braidUnknottingNumber_eq_zero_iff (x : MarkovQuotient) :
    braidUnknottingNumber x = 0 ↔ x = toMarkovQuotient ⟨0, 1⟩ :=
  braidGordianDist_eq_zero_iff x _

/-- One closed-braid crossing change has Gordian distance at most `1`. -/
theorem IsBraidCrossingChange.braidGordianDist_le_one {x y : MarkovQuotient}
    (h : IsBraidCrossingChange x y) : braidGordianDist x y ≤ 1 :=
  SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| (em _).elim Or.inr fun hne ↦ Or.inl ⟨hne, h⟩

/-- A closed-braid crossing change changes the braid unknotting number by at most `1`. -/
theorem IsBraidCrossingChange.braidUnknottingNumber_le {x y : MarkovQuotient}
    (h : IsBraidCrossingChange x y) : braidUnknottingNumber x ≤ braidUnknottingNumber y + 1 :=
  (braidGordianDist_triangle x y _).trans ((add_le_add h.braidGordianDist_le_one (le_refl
    _)).trans_eq (add_comm _ _))

/-- Closed-braid crossing changes preserve the number of components of the closure. -/
theorem IsBraidCrossingChange.componentCount_eq {x y : MarkovQuotient}
    (h : IsBraidCrossingChange x y) : x.componentCount = y.componentCount := by
  rcases h with ⟨n, u, v, i, ε, rfl, rfl⟩
  simp only [MarkovQuotient.componentCount_toMarkovQuotient,
    MarkovBraid.componentCount_eq_orbitCount, BraidWord.toBraid_append, BraidWord.toBraid_cons,
    map_mul, map_zpow, BraidGroup.permHom_sigma]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [inv_eq_iff_mul_eq_one.mpr (BraidGroup.transposition_mul_self i)]

/-- Every Markov class with finite braid unknotting number closes to a single-component knot. -/
theorem componentCount_eq_one_of_braidUnknottingNumber_ne_top {x : MarkovQuotient}
    (h : braidUnknottingNumber x ≠ ⊤) : x.componentCount = 1 := by
  obtain ⟨p⟩ := SimpleGraph.reachable_of_edist_ne_top h
  have hp : ∀ {a b : MarkovQuotient},
      braidGordianGraph.Walk a b → a.componentCount = b.componentCount := fun q ↦ by
    induction q with | nil => rfl | cons h _ ih => exact h.2.componentCount_eq.trans ih
  rw [hp p, MarkovQuotient.componentCount_toMarkovQuotient, MarkovBraid.componentCount_one]

private lemma getElem?_append_cons_of_ne {α : Type*} (u v : List α) (x y : α) {k : ℕ}
    (hk : k ≠ u.length) : (u ++ x :: v)[k]? = (u ++ y :: v)[k]? := by
  rcases lt_or_gt_of_ne hk with h | h; · simp [List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    show k - u.length = (k - u.length - 1) + 1 by omega]; rfl

private lemma levelAt_append_cons_flip {m : ℕ} (u v : BraidWord m) (i : Fin (m - 1))
    (ε ε' : ℤˣ) (k : ℕ) : (u ++ (i, ε) :: v).levelAt k = (u ++ (i, ε') :: v).levelAt k := by
  simp only [BraidWord.levelAt_def]; rcases eq_or_ne k u.length with rfl | hk; · simp
  exact congrArg (Option.map fun x : Fin (m - 1) × ℤˣ ↦ (x.1 : ℕ)) (getElem?_append_cons_of_ne u v
    _ _ hk)

private lemma seifertLoop_ne_snd_of_eq_fst {m : ℕ} {w : BraidWord m} {a b : w.seifertLoops}
    (hab : a ≠ b) (hlev : w.levelAt a.1.1 = w.levelAt b.1.1) : a.1.2 ≠ b.1.2 := fun heq ↦ by
  have ha := w.isSeifertLoop_iff.1 (w.mem_seifertLoops.1 a.2)
  have hb := w.isSeifertLoop_iff.1 (w.mem_seifertLoops.1 b.2)
  rcases lt_trichotomy a.1.1 b.1.1 with h1 | h1 | h1
  · exact ha.2.2.2 b.1.1 (heq.symm ▸ hb.1) h1 hlev.symm
  · exact hab (Subtype.ext <| (w.mem_seifertLoops.1 a.2).eq_of_fst_eq (w.mem_seifertLoops.1 b.2) h1)
  · exact hb.2.2.2 a.1.1 (heq ▸ ha.1) h1 hlev

/-- **Braid-to-Seifert crossing change**: flipping a sign adds `(ε : ℤ) • vecMulVec v v`. -/
theorem exists_seifertMatrix_flipLetter_eq_add_vecMulVec {m : ℕ} (u v : BraidWord m)
    (i : Fin (m - 1)) (ε : ℤˣ) :
    ∃ (e : (u ++ (i, ε) :: v).seifertLoops ≃ (u ++ (i, -ε) :: v).seifertLoops)
      (vec : (u ++ (i, ε) :: v).seifertLoops → ℤ),
      (u ++ (i, -ε) :: v).seifertMatrix.submatrix e e =
        (u ++ (i, ε) :: v).seifertMatrix + (ε : ℤ) • vecMulVec vec vec := by
  let w₁ := u ++ (i, ε) :: v; let w₂ := u ++ (i, -ε) :: v
  let e : w₁.seifertLoops ≃ w₂.seifertLoops := Equiv.subtypeEquivRight fun _ ↦ by simp only [w₁,
    w₂, BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff, List.length_append,
    List.length_cons, levelAt_append_cons_flip u v i ε (-ε)]
  let vec : w₁.seifertLoops → ℤ := fun a ↦
    (if a.1.2 = u.length then (1 : ℤ) else 0) - (if a.1.1 = u.length then (1 : ℤ) else 0)
  have hlev : ∀ k, w₂.levelAt k = w₁.levelAt k := levelAt_append_cons_flip u v i (-ε) ε
  have hs1 : w₁.signAt u.length = (ε : ℤ) := by simp [w₁]
  have hs2 : w₂.signAt u.length = -(ε : ℤ) := by simp [w₂]
  have hs_ne : ∀ {k}, k ≠ u.length → w₂.signAt k = w₁.signAt k := fun hk ↦ by
    rw [BraidWord.signAt_def, BraidWord.signAt_def, getElem?_append_cons_of_ne u v _ _ hk]
  have hε : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ⟨e, vec, Matrix.ext fun a b ↦ ?_⟩
  change w₂.seifertMatrix (e a) (e b) = w₁.seifertMatrix a b + (ε : ℤ) * (vec a * vec b)
  have := (w₁.mem_seifertLoops.1 a.2).fst_lt_snd; have := (w₁.mem_seifertLoops.1 b.2).fst_lt_snd
  have he_val : ∀ c : w₁.seifertLoops, (e c).1 = c.1 := fun _ ↦ rfl; by_cases hab : a = b
  · subst hab; simp only [BraidWord.seifertMatrix_apply_self, he_val]
    have ha' := w₁.mem_seifertLoops.1 a.2
    by_cases ha1 : a.1.1 = u.length <;> by_cases ha2 : a.1.2 = u.length; · omega
    · rcases hε with h | h <;> rcases w₁.signAt_eq_one_or_eq_neg_one ha'.snd_lt_length with
        hs | hs <;> simp [vec, ha1, ha2, hs2, hs1, hs_ne ha2, h, hs]
    · rcases hε with h | h <;> rcases w₁.signAt_eq_one_or_eq_neg_one ha'.fst_lt_length with
        hs | hs <;> simp [vec, ha1, ha2, hs2, hs1, hs_ne ha1, h, hs]
    · simp [vec, ha1, ha2, hs_ne ha1, hs_ne ha2]
  · have hmem : ∀ x : w₁.seifertLoops, vec x ≠ 0 → x.1.1 = u.length ∨ x.1.2 = u.length :=
      fun x hx ↦ by_contra fun h ↦ hx <| by push Not at h; simp [vec, h.1, h.2]
    rw [BraidWord.seifertMatrix_apply, BraidWord.seifertMatrix_apply, ite_eq_right_iff.mpr fun h ↦
      absurd (e.injective h) hab, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    simp only [he_val, hlev]; by_cases hl : w₁.levelAt a.1.1 = w₁.levelAt b.1.1
    · simp only [hl, ↓reduceIte]; by_cases h1 : a.1.2 = u.length ∧ b.1.1 = u.length
      · have ⟨ha1, hb2⟩ : a.1.1 ≠ u.length ∧ b.1.2 ≠ u.length := ⟨by omega, by omega⟩
        rcases hε with hε | hε <;> simp [vec, h1.1, h1.2, ha1, hb2, hs2, hs1, hε]
      · by_cases h2 : b.1.2 = u.length ∧ a.1.1 = u.length
        · have ⟨ha2, hb1, hne⟩ : a.1.2 ≠ u.length ∧ b.1.1 ≠ u.length ∧ a.1.2 ≠ b.1.1 :=
            ⟨by omega, by omega, by omega⟩
          rcases hε with hε | hε <;> simp [vec, h2.1, h2.2, ha2, hb1, hne, hs2, hs1, hε]
        · have hzu : vec a * vec b = 0 := by_contra fun hnz ↦ by
            rcases hmem a (left_ne_zero_of_mul hnz) with ha1 | ha2 <;> rcases hmem b
              (right_ne_zero_of_mul hnz) with hb1 | hb2 <;> [exact hab (Subtype.ext
              ((w₁.mem_seifertLoops.1 a.2).eq_of_fst_eq (w₁.mem_seifertLoops.1 b.2)
                (ha1.trans hb1.symm))); exact h2 ⟨hb2, ha1⟩; exact h1 ⟨ha2, hb1⟩;
              exact seifertLoop_ne_snd_of_eq_fst hab hl (ha2.trans hb2.symm)]
          rw [hzu, mul_zero, add_zero]; by_cases h12 : a.1.2 = b.1.1
          · simp [h12, hs_ne (k := b.1.1) fun hu ↦ h1 ⟨h12 ▸ hu, hu⟩]
          · by_cases h21 : b.1.2 = a.1.1 <;> [simp [h12, h21, hs_ne fun hu ↦ h2 ⟨h21.trans hu, hu⟩];
              simp [h12, h21]]
    · have hu_lev : ∀ c : w₁.seifertLoops, c.1.1 = u.length ∨ c.1.2 = u.length → w₁.levelAt c.1.1 =
          w₁.levelAt u.length := fun c hc ↦ hc.elim (· ▸ rfl) fun h ↦
        (w₁.isSeifertLoop_iff.1 (w₁.mem_seifertLoops.1 c.2)).2.2.1.symm.trans (congrArg _ h)
      simp [hl, show vec a * vec b = 0 from by_contra fun hnz ↦ hl <| (hu_lev a (hmem a
        (left_ne_zero_of_mul hnz))).trans (hu_lev b (hmem b (right_ne_zero_of_mul hnz))).symm]

/-- `Fin`-reindexed version of `exists_seifertMatrix_flipLetter_eq_add_vecMulVec`. -/
theorem exists_seifertMatrixFin_flipLetter_eq_add_vecMulVec {m₀ : ℕ} (u v : BraidWord m₀)
    (i : Fin (m₀ - 1)) (ε : ℤˣ) : ∃ (m : ℕ) (e₁ : Fin m ≃ (u ++ (i, ε) :: v).seifertLoops)
      (e₂ : Fin m ≃ (u ++ (i, -ε) :: v).seifertLoops) (vec : Fin m → ℤ),
      (u ++ (i, -ε) :: v).seifertMatrix.submatrix e₂ e₂ =
        (u ++ (i, ε) :: v).seifertMatrix.submatrix e₁ e₁ + (ε : ℤ) • vecMulVec vec vec := by
  obtain ⟨e, vec₀, heq⟩ := exists_seifertMatrix_flipLetter_eq_add_vecMulVec u v i ε
  let e₁ := (Fintype.equivFin (u ++ (i, ε) :: v).seifertLoops).symm
  refine ⟨_, e₁, e₁.trans e, vec₀ ∘ e₁, Matrix.ext fun a b ↦ ?_⟩
  simpa only [Matrix.submatrix_apply, Equiv.trans_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Function.comp_apply] using
    congrArg (fun M : Matrix _ _ ℤ ↦ M (e₁ a) (e₁ b)) heq

/-! ### 3. Graph-Distance Lower Bound Lemmas and Seifert-Loop Parity -/

private lemma enat_le_edist_of_step {V : Type*} (G : SimpleGraph V) (f : V → ℕ∞)
    (hf : ∀ {u v}, G.Adj u v → f u ≤ f v + 1) {x y : V} (hy : f y = 0) : f x ≤ G.edist x y := by
  by_cases htop : G.edist x y = ⊤; · simp [htop]
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
  have hw : ∀ {a b} (q : G.Walk a b), f a ≤ f b + (q.length : ℕ∞) := fun q ↦ SimpleGraph.Walk.rec
    (by simp) (fun h _ ih ↦ (hf h).trans ((add_le_add ih (le_refl 1)).trans_eq <| by
      simp [add_assoc])) q
  exact (hw p).trans_eq (by rw [hy, zero_add, hp])

private lemma natAbs_div_two_le_edist_of_step {V : Type*} (G : SimpleGraph V) (f : V → ℤ)
    (hf : ∀ {u v}, G.Adj u v → |f u| - |f v| ≤ 2) {x y : V} (hy : f y = 0) :
    (((f x).natAbs / 2 : ℕ) : ℕ∞) ≤ G.edist x y :=
  enat_le_edist_of_step G (fun v ↦ ((f v).natAbs / 2 : ℕ)) (fun {u v} h ↦ by
    have := hf h; have := Int.natCast_natAbs (f u); have := Int.natCast_natAbs (f v)
    norm_cast; omega) (by simp [hy])

/-- Any `S`-equivalence invariant vanishing at `⟨0, 0⟩` and increasing by at most `1` per Seifert
crossing change is bounded above by `seifertUnknottingNumber`. -/
theorem le_seifertUnknottingNumber_of_step (g : IntegralSquareMatrix → ℕ∞)
    (hg_eq : ∀ {A B}, SEquivalent A B → g A = g B)
    (hg_step : ∀ {A B}, IsSeifertCrossingChange A B → g A ≤ g B + 1)
    (hg0 : g ⟨0, 0⟩ = 0) (X : IntegralSquareMatrix) :
    g X ≤ seifertUnknottingNumber X :=
  enat_le_edist_of_step seifertGordianGraph (Quot.lift g fun _ _ h ↦ hg_eq h)
    (fun {u v} hadj ↦ Quot.induction_on₂ u v (fun _ _ h ↦ hg_step h.2) hadj) hg0
    (x := Quot.mk _ X) (y := Quot.mk _ ⟨0, 0⟩)

/-- Any integer-valued `S`-equivalence invariant vanishing at `⟨0, 0⟩` with crossing-change
absolute jump at most `2` satisfies `|f X| / 2 ≤ seifertUnknottingNumber X`. -/
theorem half_natAbs_le_seifertUnknottingNumber_of_step (f : IntegralSquareMatrix → ℤ)
    (hf_eq : ∀ {A B}, SEquivalent A B → f A = f B)
    (hf_step : ∀ {A B}, IsSeifertCrossingChange A B → |f A| - |f B| ≤ 2) (hf0 : f ⟨0, 0⟩ = 0)
    (X : IntegralSquareMatrix) : (((f X).natAbs / 2 : ℕ) : ℕ∞) ≤ seifertUnknottingNumber X :=
  natAbs_div_two_le_edist_of_step seifertGordianGraph (Quot.lift f fun _ _ h ↦ hf_eq h)
    (fun {u v} hadj ↦ Quot.induction_on₂ u v (fun _ _ h ↦ hf_step h.2) hadj) hf0
    (x := Quot.mk _ X) (y := Quot.mk _ ⟨0, 0⟩)

/-- Any integer-valued Markov invariant vanishing at the `1`-strand unknot with crossing-change
absolute jump at most `2` satisfies `|f x| / 2 ≤ braidUnknottingNumber x`. -/
theorem half_natAbs_le_braidUnknottingNumber_of_step (f : MarkovQuotient → ℤ)
    (hf_step : ∀ {x y}, IsBraidCrossingChange x y → |f x| - |f y| ≤ 2)
    (hf0 : f (toMarkovQuotient ⟨0, 1⟩) = 0) (x : MarkovQuotient) :
    (((f x).natAbs / 2 : ℕ) : ℕ∞) ≤ braidUnknottingNumber x :=
  natAbs_div_two_le_edist_of_step braidGordianGraph f (fun hadj ↦ hf_step hadj.2) hf0 (x := x)

private lemma sign_permHom_toBraid {n : ℕ} (w : BraidWord n) :
    Equiv.Perm.sign (BraidGroup.permHom n w.toBraid) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => simp [BraidWord.toBraid_nil]
  | cons x v ih =>
    have hs := BraidGroup.transposition_eq_swap x.1 ▸
      Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc x.1)
    rw [BraidWord.toBraid_cons, map_mul, map_zpow, BraidGroup.permHom_sigma, Equiv.Perm.sign_mul,
      ih, List.length_cons, pow_succ']; rcases Int.units_eq_one_or x.2 with hx | hx <;>
      simp [hx, hs]

private lemma permHom_le_iff_of_notMem {n : ℕ} {w : BraidWord (n + 1)} {i : Fin n}
    (hni : ∀ x ∈ w, x.1 ≠ i) (p : Fin (n + 1)) :
    (BraidGroup.permHom (n + 1) w.toBraid p : ℕ) ≤ i ↔ (p : ℕ) ≤ i := by
  induction w generalizing p with
  | nil => rw [BraidWord.toBraid_nil, map_one, Equiv.Perm.one_apply]
  | cons x v ih =>
    have hxp : BraidGroup.transposition x.1 ^ (x.2 : ℤ) = BraidGroup.transposition x.1 := by
      rcases Int.units_eq_one_or x.2 with hx | hx <;>
        simp [hx, inv_eq_iff_mul_eq_one.mpr (BraidGroup.transposition_mul_self x.1)]
    rw [BraidWord.toBraid_cons, map_mul, map_zpow, BraidGroup.permHom_sigma, hxp,
      Equiv.Perm.mul_apply, BraidGroup.val_transposition_apply]
    have hne : (x.1 : ℕ) ≠ (i : ℕ) := fun h ↦ hni x (by simp) (Fin.ext h)
    have ihp := ih (fun y hy ↦ hni y (by simp [hy])) p
    change (if ((BraidGroup.permHom (n + 1) (BraidWord.toBraid v) p : Fin (n + 1)) : ℕ) = x.1
      then _ else _) ≤ _ ↔ _ at *; split_ifs at * <;> omega

private lemma forall_mem_usedLevels_of_orbitCount_eq_one {n : ℕ} {w : BraidWord (n + 1)}
    (hc : orbitCount (BraidGroup.permHom (n + 1) w.toBraid) = 1) (i : Fin n) :
    ∃ x ∈ w, x.1 = i := by
  by_contra hno; push Not at hno; let σ := BraidGroup.permHom (n + 1) w.toBraid
  obtain ⟨k, hk⟩ := (orbitCount_le_one_iff.mp (Nat.le_of_eq hc)) 0 (Fin.last n)
  have h1 := permHom_le_iff_of_notMem hno
  have hnat : ∀ (τ : Equiv.Perm (Fin (n + 1))), (∀ q, (τ q : ℕ) ≤ i ↔ (q : ℕ) ≤ i) →
      ∀ r q, ((τ ^ r) q : ℕ) ≤ i ↔ (q : ℕ) ≤ i := fun τ hτ r ↦ Nat.rec (by simp)
    (fun _ ih q ↦ by rw [pow_succ', Equiv.Perm.mul_apply, hτ, ih]) r
  have hk0 : ((σ ^ k) 0 : ℕ) ≤ i := Int.casesOn k (fun r ↦ (hnat _ h1 r 0).mpr (by simp))
    (fun r ↦ by
      rw [zpow_negSucc, ← inv_pow]
      exact (hnat σ⁻¹ (fun p ↦ by simpa [σ] using (h1 (σ⁻¹ p)).symm) (r + 1) 0).mpr (by simp))
  rw [show (σ ^ k) 0 = Fin.last n from hk, Fin.val_last] at hk0; exact absurd i.isLt (by omega)

/-- If the closure of `w : BraidWord (n + 1)` is a knot, `w.seifertLoops` has even cardinality. -/
theorem even_card_seifertLoops_of_componentCount_eq_one {n : ℕ} (w : BraidWord (n + 1))
    (hc : (toMarkovQuotient ⟨n, w.toBraid⟩).componentCount = 1) :
    Even (Fintype.card w.seifertLoops) := by
  rw [MarkovQuotient.componentCount_toMarkovQuotient, MarkovBraid.componentCount_eq_orbitCount]
    at hc
  have hcard := BraidWord.card_seifertLoops_add_card_usedLevels w
  rw [(Finset.eq_univ_iff_forall (s := w.usedLevels)).mpr fun i ↦
    BraidWord.mem_usedLevels.mpr (forall_mem_usedLevels_of_orbitCount_eq_one hc i),
    Finset.card_univ, Fintype.card_fin, ← Fintype.card_coe] at hcard
  have hsign : (-1 : ℤˣ) ^ w.length = (-1 : ℤˣ) ^ n := by
    rw [← sign_permHom_toBraid w, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
      Fintype.card_fin, hc, Nat.add_sub_cancel]
  have hpow : (-1 : ℤ) ^ Fintype.card w.seifertLoops * (-1 : ℤ) ^ n = (-1 : ℤ) ^ n := by
    rw [← pow_add, show Fintype.card w.seifertLoops + n = w.length by omega]
    simpa using congrArg (Units.val : ℤˣ → ℤ) hsign
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).mp
    (mul_right_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℤ) ≠ 0)) (hpow.trans (one_mul _).symm))

end PaperLib.KnotTheory.ConcordanceUnknotLegend
