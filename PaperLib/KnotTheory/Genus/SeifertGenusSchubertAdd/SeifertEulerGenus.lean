/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Grid.SeifertComponentGridInterop.SeifertGraphBridge
public import TauCeti.KnotTheory.Markov.Conway

import TauCeti.KnotTheory.BraidWord.SeifertCircle
import TauCeti.KnotTheory.Markov.Alexander
import TauCeti.LinearAlgebra.Matrix.Triangular

import all TauCeti.KnotTheory.Markov.Basic

/-!
# Seifert's Algorithm Euler-Genus Formula, Alexander Degree Bounds, and Crowell–Murasugi Tightness

This module develops two foundational pillars of classical knot genus theory unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Seifert's Smoothing Algorithm Euler-Genus Bridges and Diagram Symmetries** on oriented planar
   diagram codes `D : TauCeti.OrientedPDCode n`. Extending
   `KnotTheory.GridRecutPairingInterop.{seifertSurfaceEulerChar, seifertSurfaceGenus}`, we prove
   `PaperLib.KnotTheory.Genus.seifertSurface_genusFromCirclesCrossings_eq`, the Euler-characteristic
   decomposition, mirror, orientation-reversal, and crossing-rotation invariances, the empty-diagram
   evaluation, and closed-braid formulas.
2. **Alexander/Conway Degree Bounds and Crowell–Murasugi Tightness on Homogeneous Braid Closures**.
   For every square integral matrix `V`, we prove `V.conwayPolynomial.natDegree ≤ Fintype.card ι`
   and identify the top Laurent coefficient of `V.seifertConwayDeterminant` with `V.det`. For knot
   Markov braids `β`, every representative word uses all levels, has even `w.length - m`, satisfies
   `β.conwayPolynomial.eval 0 = 1`, and obeys `algebraicGenus β ≤ braidSeifertGenus β`. For
   homogeneous (hence alternating or positive/negative) braid words, ordering Seifert loops by
   `(level, sign(level) * start)` makes `w.seifertMatrix` triangular with `±1` diagonal,
   establishing `algebraicGenus = braidSeifertGenus` and `IsAlexanderTightKnot`.

## Main definitions

* `PaperLib.KnotTheory.Genus.IsKnotMarkov`: predicate that a Markov braid closure has one
  component.
* `PaperLib.KnotTheory.Genus.UsesAllLevels`: predicate that a braid word on `n + 1` strands uses
  all `n` generator levels.
* `PaperLib.KnotTheory.Genus.IsHomogeneousWord`, `PaperLib.KnotTheory.Genus.IsAlternatingWord`:
  Stallings homogeneous and alternating braid word classes.
* `PaperLib.KnotTheory.Genus.algebraicGenus`: half the degree of the Conway polynomial `∇_β`.
* `PaperLib.KnotTheory.Genus.braidSeifertGenus`: minimum `(w.length - m) / 2` over level-covering
  braid words Markov-equivalent to `β`.
* `PaperLib.KnotTheory.Genus.IsAlexanderTightKnot`: knots satisfying
  `algebraicGenus β = braidSeifertGenus β`.

## Main results

* `PaperLib.KnotTheory.Genus.seifertSurface_genusFromCirclesCrossings_eq`,
  `PaperLib.KnotTheory.Genus.seifertSurfaceEulerChar_eq_two_mul_components_sub`,
  `PaperLib.KnotTheory.Genus.seifertSurfaceGenus_braidClosure_of_knot`: Seifert Euler-genus
  bridges and symmetries on oriented PD-codes and braid closures.
* `PaperLib.KnotTheory.Genus.natDegree_conwayPolynomial_le_card`,
  `PaperLib.KnotTheory.Genus.natDegree_conwayPolynomial_eq_card_of_det_ne_zero`: Conway polynomial
  degree bound and top-coefficient formula from the Seifert matrix.
* `PaperLib.KnotTheory.Genus.algebraicGenus_le_braidSeifertGenus`: Alexander/Conway lower bound on
  the braid Seifert genus of any knot Markov braid.
* `PaperLib.KnotTheory.Genus.det_seifertMatrix_of_isHomogeneousWord`,
  `PaperLib.KnotTheory.Genus.two_mul_braidSeifertGenus_of_isHomogeneousWord`,
  `PaperLib.KnotTheory.Genus.isAlexanderTightKnot_of_isAlternatingWord`: Crowell–Murasugi
  tightness for homogeneous and alternating knot words, witnessed on the unknot, `(2, 2k + 1)`
  torus knots, and the figure-eight knot.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, Chapters 2, 6, and 8, ISBN 0-387-98254-X.
* G. Burde and H. Zieschang, *Knots* (2003), 2nd ed., De Gruyter Studies in Mathematics 5,
  Walter de Gruyter, Berlin, Chapters 2, 3, and 8, ISBN 3-11-017005-1.
* J. S. Birman, *Braids, Links, and Mapping Class Groups* (1974), Annals of Mathematics Studies 82,
  Princeton University Press, Chapters 1 and 3, ISBN 0-691-08149-2.

## Tags

knot theory, Seifert surface, Seifert genus, Conway polynomial, Crowell-Murasugi, homogeneous braid
-/

public section

namespace PaperLib.KnotTheory.Genus

open Equiv Equiv.Perm LaurentPolynomial Matrix Polynomial TauCeti TauCeti.BraidGroup

/-! ## Section 1: Seifert's Smoothing Algorithm Euler-Genus Bridges and Symmetries -/

section SeifertEulerGenus

open KnotTheory.GridRecutPairingInterop

/-- **Exact Seifert Euler-genus formula**:
`2 g(Σ_D) + s(D) + |L(D)| = 2 b₀(D) + n` for every `D : OrientedPDCode n`. -/
theorem seifertSurface_genusFromCirclesCrossings_eq {n : ℕ} (D : OrientedPDCode n) :
    2 * seifertSurfaceGenus D + D.seifertCircleCount + D.toPDCode.componentCount =
      2 * D.seifertComponentCount + n := by
  have h := seifertGenus_from_crossings_and_circles D
  omega

/-- Euler-characteristic decomposition of the canonical Seifert surface of `D`. -/
theorem seifertSurfaceEulerChar_eq_two_mul_components_sub {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceEulerChar D = 2 * (D.seifertComponentCount : ℤ) -
      2 * (seifertSurfaceGenus D : ℤ) - D.toPDCode.componentCount := by
  have h := seifertSurface_genusFromCirclesCrossings_eq D
  rw [seifertSurfaceEulerChar_def]
  omega

/-- Mirror invariance of `seifertSurfaceEulerChar`. -/
@[simp] theorem seifertSurfaceEulerChar_mirror {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceEulerChar D.mirror = seifertSurfaceEulerChar D := by
  simp [seifertSurfaceEulerChar_def]

/-- Mirror invariance of `seifertSurfaceGenus`. -/
@[simp] theorem seifertSurfaceGenus_mirror {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceGenus D.mirror = seifertSurfaceGenus D := by
  simp [seifertSurfaceGenus_def, OrientedPDCode.mirror_toPDCode, PDCode.componentCount_mirror]

/-- Orientation-reversal invariance of `seifertSurfaceEulerChar`. -/
@[simp] theorem seifertSurfaceEulerChar_reverse {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceEulerChar D.reverse = seifertSurfaceEulerChar D := by
  simp [seifertSurfaceEulerChar_def]

/-- Orientation-reversal invariance of `seifertSurfaceGenus`. -/
@[simp] theorem seifertSurfaceGenus_reverse {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceGenus D.reverse = seifertSurfaceGenus D := by
  simp [seifertSurfaceGenus_def, OrientedPDCode.reverse_toPDCode]

/-- Crossing-rotation invariance of `seifertSurfaceEulerChar`. -/
@[simp] theorem seifertSurfaceEulerChar_rotateCrossing {n : ℕ} (D : OrientedPDCode n)
    (i : Fin n) :
    seifertSurfaceEulerChar (D.rotateCrossing i) = seifertSurfaceEulerChar D := by
  simp [seifertSurfaceEulerChar_def]

/-- Crossing-rotation invariance of `seifertSurfaceGenus`. -/
@[simp] theorem seifertSurfaceGenus_rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    seifertSurfaceGenus (D.rotateCrossing i) = seifertSurfaceGenus D := by
  simp [seifertSurfaceGenus_def, OrientedPDCode.toPDCode_rotateCrossing,
    PDCode.componentCount_rotateCrossing]

/-- The empty oriented PD-code has Seifert surface genus `0`. -/
theorem seifertSurfaceGenus_empty : seifertSurfaceGenus OrientedPDCode.empty = 0 := by
  have h := seifertSurface_genusFromCirclesCrossings_eq OrientedPDCode.empty
  have h0 : OrientedPDCode.empty.toPDCode.componentCount = 0 := by
    rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero,
      ← OrientedPDCode.seifertCircleCount_eq_crossinglessComponentCount,
      OrientedPDCode.seifertCircleCount_empty]
  rw [OrientedPDCode.seifertCircleCount_empty, OrientedPDCode.seifertComponentCount_empty,
    h0] at h
  omega

/-- Seifert Euler characteristic of the closure of a braid word `w : BraidWord n`. -/
theorem seifertSurfaceEulerChar_braidClosure {n : ℕ} (w : BraidWord n) :
    seifertSurfaceEulerChar w.closure = (n : ℤ) - w.length := by
  rw [seifertSurfaceEulerChar_def, OrientedPDCode.seifertCircleCount_eq_card,
    w.card_seifertCircle_closure]

/-- Seifert surface genus of a braid word closure representing a connected knot. -/
theorem seifertSurfaceGenus_braidClosure_of_knot {n : ℕ} {w : BraidWord n}
    (hconn : w.closure.seifertGraph.Connected) (hknot : w.closure.toPDCode.componentCount = 1) :
    2 * seifertSurfaceGenus w.closure + n = 1 + w.length := by
  have h := seifertGenus_from_crossings_and_circles_of_connected_knot w.closure hconn hknot
  rw [OrientedPDCode.seifertCircleCount_eq_card, w.card_seifertCircle_closure] at h
  omega

end SeifertEulerGenus

/-! ## Section 2: Knot Markov Braids, Seifert Matrix Degree Bounds, and Algebraic Genus -/

section AlexanderDegreeBounds

/-- A Markov braid represents a **knot** when its closure has one component. -/
def IsKnotMarkov (β : MarkovBraid) : Prop := β.componentCount = 1

/-- Definitional characterization of `IsKnotMarkov`. -/
theorem isKnotMarkov_def (β : MarkovBraid) : IsKnotMarkov β ↔ β.componentCount = 1 := Iff.rfl

/-- A braid word on `n + 1` strands **uses all levels** when every `i : Fin n` occurs in `w`. -/
def UsesAllLevels {n : ℕ} (w : BraidWord (n + 1)) : Prop := ∀ i : Fin n, ∃ x ∈ w, x.1 = i

/-- Definitional characterization of `UsesAllLevels`. -/
theorem usesAllLevels_def {n : ℕ} (w : BraidWord (n + 1)) :
    UsesAllLevels w ↔ ∀ i : Fin n, ∃ x ∈ w, x.1 = i := Iff.rfl

/-- A braid word is **homogeneous** (Stallings) when every strand level has a constant sign. -/
def IsHomogeneousWord {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ i : Fin (n - 1), (∀ x ∈ w, x.1 = i → x.2 = 1) ∨ (∀ x ∈ w, x.1 = i → x.2 = -1)

/-- Definitional characterization of `IsHomogeneousWord`. -/
theorem isHomogeneousWord_def {n : ℕ} (w : BraidWord n) : IsHomogeneousWord w ↔
    ∀ i : Fin (n - 1), (∀ x ∈ w, x.1 = i → x.2 = 1) ∨ (∀ x ∈ w, x.1 = i → x.2 = -1) := Iff.rfl

/-- A braid word is **alternating** when it is homogeneous with level signs `(-1)^i * s`. -/
def IsAlternatingWord {n : ℕ} (w : BraidWord n) : Prop :=
  IsHomogeneousWord w ∧
    ∃ s : ℤˣ, ∀ i : Fin (n - 1), ∀ x ∈ w, x.1 = i → x.2 = (-1 : ℤˣ) ^ (i : ℕ) * s

/-- Definitional characterization of `IsAlternatingWord`. -/
theorem isAlternatingWord_def {n : ℕ} (w : BraidWord n) :
    IsAlternatingWord w ↔ IsHomogeneousWord w ∧
      ∃ s : ℤˣ, ∀ i : Fin (n - 1), ∀ x ∈ w, x.1 = i → x.2 = (-1 : ℤˣ) ^ (i : ℕ) * s := Iff.rfl

/-- Every alternating braid word is homogeneous. -/
theorem isHomogeneousWord_of_isAlternatingWord {n : ℕ} {w : BraidWord n}
    (h : IsAlternatingWord w) : IsHomogeneousWord w := h.1

/-- Every all-positive braid word is homogeneous. -/
theorem isHomogeneousWord_of_all_pos {n : ℕ} {w : BraidWord n} (h : ∀ x ∈ w, x.2 = 1) :
    IsHomogeneousWord w := fun _ ↦ Or.inl fun x hx _ ↦ h x hx

/-- Every all-negative braid word is homogeneous. -/
theorem isHomogeneousWord_of_all_neg {n : ℕ} {w : BraidWord n} (h : ∀ x ∈ w, x.2 = -1) :
    IsHomogeneousWord w := fun _ ↦ Or.inr fun x hx _ ↦ h x hx

/-- The **algebraic genus** `deg(∇_β) / 2` extracted from the Conway polynomial of `β`. -/
noncomputable def algebraicGenus (β : MarkovBraid) : ℕ := β.conwayPolynomial.natDegree / 2

/-- Defining formula for `algebraicGenus`. -/
theorem algebraicGenus_def (β : MarkovBraid) :
    algebraicGenus β = β.conwayPolynomial.natDegree / 2 := (rfl)

/-- The **braid Seifert genus** of `β`, the minimum `(w.length - m) / 2` over level-covering
braid-word representatives `w : BraidWord (m + 1)` Markov-equivalent to `β`. -/
noncomputable def braidSeifertGenus (β : MarkovBraid) : ℕ :=
  sInf {g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
    MarkovEquiv ⟨m, w.toBraid⟩ β ∧ UsesAllLevels w ∧ w.length - m = 2 * g}

/-- Defining formula for `braidSeifertGenus`. -/
theorem braidSeifertGenus_def (β : MarkovBraid) :
    braidSeifertGenus β = sInf {g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
      MarkovEquiv ⟨m, w.toBraid⟩ β ∧ UsesAllLevels w ∧ w.length - m = 2 * g} := (rfl)

/-- A Markov braid is an **Alexander-tight knot** when `IsKnotMarkov β` and
`algebraicGenus β = braidSeifertGenus β`. -/
def IsAlexanderTightKnot (β : MarkovBraid) : Prop :=
  IsKnotMarkov β ∧ algebraicGenus β = braidSeifertGenus β

/-- Definitional characterization of `IsAlexanderTightKnot`. -/
theorem isAlexanderTightKnot_def (β : MarkovBraid) :
    IsAlexanderTightKnot β ↔ IsKnotMarkov β ∧ algebraicGenus β = braidSeifertGenus β := Iff.rfl

/-- Markov equivalence preserves `IsKnotMarkov`. -/
theorem isKnotMarkov_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    (hβ : IsKnotMarkov β) : IsKnotMarkov γ := h.componentCount_eq.symm.trans hβ

/-- Markov equivalence preserves `algebraicGenus`. -/
theorem algebraicGenus_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    algebraicGenus β = algebraicGenus γ := by
  rw [algebraicGenus_def, algebraicGenus_def, h.conwayPolynomial_eq]

/-- Markov equivalence preserves `braidSeifertGenus`. -/
theorem braidSeifertGenus_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidSeifertGenus β = braidSeifertGenus γ := by
  rw [braidSeifertGenus_def, braidSeifertGenus_def]; congr 1; ext g
  exact ⟨fun ⟨m, w, heq, hall, hlen⟩ ↦ ⟨m, w, heq.trans h, hall, hlen⟩,
         fun ⟨m, w, heq, hall, hlen⟩ ↦ ⟨m, w, heq.trans h.symm, hall, hlen⟩⟩

/-- Markov equivalence preserves `IsAlexanderTightKnot`. -/
theorem isAlexanderTightKnot_iff_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    IsAlexanderTightKnot β ↔ IsAlexanderTightKnot γ := by
  rw [isAlexanderTightKnot_def, isAlexanderTightKnot_def, algebraicGenus_eq_of_markovEquiv h,
    braidSeifertGenus_eq_of_markovEquiv h]
  exact ⟨fun ⟨hk, hg⟩ ↦ ⟨isKnotMarkov_of_markovEquiv h hk, hg⟩,
         fun ⟨hk, hg⟩ ↦ ⟨isKnotMarkov_of_markovEquiv h.symm hk, hg⟩⟩

private theorem laurent_coeff_finset_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[T;T⁻¹]) (k : ℤ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

private theorem laurent_coeff_mul_bound {R : Type*} [CommRing R] {f g : R[T;T⁻¹]} {a b : ℤ}
    (hf : ∀ k, a < k → f.coeff k = 0) (hg : ∀ k, b < k → g.coeff k = 0) :
    (∀ k, a + b < k → (f * g).coeff k = 0) ∧ (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  have hle1 : ∀ m₁ ∈ f.coeff.support, m₁ ≤ a :=
    fun m₁ hm₁ ↦ le_of_not_gt fun hlt ↦ Finsupp.mem_support_iff.1 hm₁ (hf m₁ hlt)
  have hle2 : ∀ m₂ ∈ g.coeff.support, m₂ ≤ b :=
    fun m₂ hm₂ ↦ le_of_not_gt fun hlt ↦ Finsupp.mem_support_iff.1 hm₂ (hg m₂ hlt)
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    dsimp only; split_ifs with heq
    · exact absurd (by linarith [hle1 m₁ hm₁, hle2 m₂ hm₂]) (ne_of_lt hk)
    · rfl
  · rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    have h1 : ∀ m₁ ∈ f.coeff.support,
        (g.coeff.sum fun m₂ r₂ ↦ if m₁ + m₂ = a + b then f.coeff m₁ * r₂ else 0) =
          if m₁ = a then f.coeff a * g.coeff b else 0 := fun m₁ hm₁ ↦ by
      split_ifs with hma
      · subst hma; rw [Finsupp.sum_eq_single b]
        · simp
        · intro m₂ _ hne; split_ifs <;> first | omega | rfl
        · simp
      · refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
        dsimp only; split_ifs with heq
        · exact absurd (by linarith [hle1 m₁ hm₁, hle2 m₂ hm₂]) hma
        · rfl
    rw [Finset.sum_congr rfl h1]
    by_cases ha : a ∈ f.coeff.support
    · rw [Finset.sum_eq_single a
        (fun m₁ _ hne ↦ by split_ifs <;> first | exact (hne ‹_›).elim | rfl)
        (fun h ↦ absurd ha h)]
      simp
    · rw [Finset.sum_eq_zero fun m₁ hm₁ ↦ by
          split_ifs with h
          · exact (ha (h ▸ hm₁)).elim
          · rfl,
        Finsupp.notMem_support_iff.1 ha, zero_mul]

private theorem laurent_coeff_prod_bound {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R[T;T⁻¹]) (hf : ∀ i ∈ s, ∀ k : ℤ, 1 < k → (f i).coeff k = 0) :
    (∀ k : ℤ, (s.card : ℤ) < k → (∏ i ∈ s, f i).coeff k = 0) ∧
      (∏ i ∈ s, f i).coeff (s.card : ℤ) = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun k hk ↦ ?_, by simp⟩
    simp only [Finset.prod_empty, LaurentPolynomial.coeff_one, Finset.card_empty,
      Nat.cast_zero] at hk ⊢
    split_ifs <;> first | omega | rfl
  | @insert a s has ih =>
    obtain ⟨hgt, htop⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨h1, h2⟩ := laurent_coeff_mul_bound (hf a (Finset.mem_insert_self a s)) hgt
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has,
      Nat.cast_add, Nat.cast_one, add_comm (s.card : ℤ) 1]
    exact ⟨h1, h2.trans (by rw [htop])⟩

private theorem coeff_seifertConwayMatrix_entry {ι R : Type*} [CommRing R]
    (V : Matrix ι ι R) (i j : ι) :
    (∀ k : ℤ, 1 < k → (V.seifertConwayMatrix i j).coeff k = 0) ∧
      (V.seifertConwayMatrix i j).coeff 1 = V i j := by
  have hC (r : R) (m k : ℤ) :
      (T m * LaurentPolynomial.C r : R[T;T⁻¹]).coeff k = if k = m then r else 0 := by
    rw [LaurentPolynomial.coeff_T_mul, ← mul_one (LaurentPolynomial.C r),
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_one]
    by_cases h : k = m; · subst h; simp
    · simp [h, sub_eq_zero.not.2 h]
  have h1 (k : ℤ) : (V.seifertConwayMatrix i j).coeff k =
      (if k = 1 then V i j else 0) - (if k = -1 then V j i else 0) := by
    rw [V.seifertConwayMatrix_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hC, hC]
  exact ⟨fun k hk ↦ by rw [h1]; split_ifs <;> first | omega | simp, by rw [h1]; simp⟩

/-- All Laurent coefficients of `V.seifertConwayDeterminant` strictly above `Fintype.card ι`
vanish. -/
theorem coeff_seifertConwayDeterminant_eq_zero_of_gt {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (V : Matrix ι ι R) {k : ℤ} (hk : (Fintype.card ι : ℤ) < k) :
    V.seifertConwayDeterminant.coeff k = 0 := by
  rw [V.seifertConwayDeterminant_def, Matrix.det_apply, laurent_coeff_finset_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    (laurent_coeff_prod_bound Finset.univ (fun i ↦ V.seifertConwayMatrix (σ i) i)
      (fun i _ ↦ (coeff_seifertConwayMatrix_entry V (σ i) i).1)).1 k (by simpa using hk),
    smul_zero]

/-- The degree-`Fintype.card ι` coefficient of `V.seifertConwayDeterminant` equals `V.det`. -/
theorem coeff_seifertConwayDeterminant_card_eq_det {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (V : Matrix ι ι R) :
    V.seifertConwayDeterminant.coeff (Fintype.card ι : ℤ) = V.det := by
  rw [V.seifertConwayDeterminant_def, Matrix.det_apply, Matrix.det_apply, laurent_coeff_finset_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hb := (laurent_coeff_prod_bound Finset.univ (fun i ↦ V.seifertConwayMatrix (σ i) i)
    (fun i _ ↦ (coeff_seifertConwayMatrix_entry V (σ i) i).1)).2
  simp only [Finset.card_univ] at hb
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hb]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ (coeff_seifertConwayMatrix_entry V (σ i) i).2

private theorem eval₂_T_neg_sub_T_eq_comp (p : ℤ[X]) :
    Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1 : ℤ[T;T⁻¹]) p =
      Polynomial.eval₂ LaurentPolynomial.C
        (T 1 + LaurentPolynomial.C (-1 : ℤ) * T (-1) + LaurentPolynomial.C 0)
        (p.comp (-Polynomial.X)) := by
  rw [Polynomial.eval₂_comp]; congr 1
  simp only [Polynomial.eval₂_neg, Polynomial.eval₂_X, map_neg, map_one, map_zero, add_zero,
    neg_mul, one_mul, neg_add, neg_neg]; ring

private theorem coeff_eval₂_T_neg_sub_T_natDegree (p : ℤ[X]) :
    (Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1 : ℤ[T;T⁻¹]) p).coeff (p.natDegree : ℤ) =
      (-1 : ℤ) ^ p.natDegree * p.leadingCoeff := by
  rw [eval₂_T_neg_sub_T_eq_comp]
  have hdeg : (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  have hlc : (p.comp (-Polynomial.X)).leadingCoeff = (-1 : ℤ) ^ p.natDegree * p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_neg,
      Polynomial.leadingCoeff_X, mul_comm]
  rw [← hdeg, LaurentPolynomial.coeff_eval₂_T_add_C_mul_T_neg_add_C, hlc, hdeg]

/-- **Conway polynomial degree bound**: `V.conwayPolynomial.natDegree ≤ Fintype.card ι`. -/
theorem natDegree_conwayPolynomial_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : V.conwayPolynomial.natDegree ≤ Fintype.card ι := by
  by_cases hp : V.conwayPolynomial = 0
  · simp [hp]
  · by_contra hgt
    have h0 := coeff_seifertConwayDeterminant_eq_zero_of_gt V (k := V.conwayPolynomial.natDegree)
      (by omega)
    rw [← V.eval₂_C_conwayPolynomial, coeff_eval₂_T_neg_sub_T_natDegree] at h0
    exact mul_ne_zero (by positivity) (Polynomial.leadingCoeff_ne_zero.2 hp) h0

/-- When `V.det ≠ 0`, `V.conwayPolynomial` has degree `Fintype.card ι` and top coefficient
satisfying `(-1) ^ (Fintype.card ι) * V.conwayPolynomial.leadingCoeff = V.det`. -/
theorem natDegree_conwayPolynomial_eq_card_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hdet : V.det ≠ 0) :
    V.conwayPolynomial.natDegree = Fintype.card ι ∧
      (-1 : ℤ) ^ Fintype.card ι * V.conwayPolynomial.leadingCoeff = V.det := by
  have hle := natDegree_conwayPolynomial_le_card V
  have htop := coeff_seifertConwayDeterminant_card_eq_det V
  have hge : Fintype.card ι ≤ V.conwayPolynomial.natDegree := by
    by_contra hlt
    have hzero : (Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1 : ℤ[T;T⁻¹])
        V.conwayPolynomial).coeff (Fintype.card ι : ℤ) = 0 := by
      rw [eval₂_T_neg_sub_T_eq_comp, Polynomial.eval₂_eq_sum_range, laurent_coeff_finset_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < Fintype.card ι := by
        have h1 := Finset.mem_range.1 hj
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
          mul_one] at h1; omega
      rw [LaurentPolynomial.coeff_C_mul,
        LaurentPolynomial.coeff_pow_T_add_C_mul_T_neg_add_C_of_le (-1) 0 j (Fintype.card ι)
          (by omega), ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
    rw [V.eval₂_C_conwayPolynomial, htop] at hzero; exact hdet hzero
  have heq : V.conwayPolynomial.natDegree = Fintype.card ι := le_antisymm hle hge
  exact ⟨heq, by rw [← htop, ← V.eval₂_C_conwayPolynomial, ← heq,
    coeff_eval₂_T_neg_sub_T_natDegree]⟩

-- Local adapter from `Matrix.BlockTriangular.det_eq_prod_diag` to `key a < key b → M a b = 0`.
private theorem det_eq_prod_diag_of_key_lt {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing R] (M : Matrix ι ι R) (key : ι → α)
    (hinj : Function.Injective key) (hzero : ∀ a b : ι, key a < key b → M a b = 0) :
    M.det = ∏ a : ι, M a a :=
  Matrix.BlockTriangular.det_eq_prod_diag (b := OrderDual.toDual ∘ key)
    (fun _ _ h ↦ hzero _ _ h) (OrderDual.toDual.injective.comp hinj)

/-- For any braid word `w : BraidWord (m + 1)` using all `m` levels,
`Fintype.card w.seifertLoops = w.length - m`. -/
theorem card_seifertLoops_eq_length_sub {m : ℕ} {w : BraidWord (m + 1)} (hall : UsesAllLevels w) :
    Fintype.card w.seifertLoops = w.length - m := by
  classical
  have hlast (i : Fin m) :=
    w.exists_last_levelAt (let ⟨x, hx, hxi⟩ := hall i; ⟨x, hx, congrArg Fin.val hxi⟩)
  let lastIdx (i : Fin m) : Fin w.length := ⟨(hlast i).choose, (hlast i).choose_spec.1⟩
  have hlast_lev (i : Fin m) : w.levelAt (lastIdx i).1 = some (i : ℕ) := (hlast i).choose_spec.2.1
  have hlast_max (i : Fin m) (k : ℕ) (hk : (lastIdx i).1 < k) : w.levelAt k ≠ some (i : ℕ) :=
    (hlast i).choose_spec.2.2 k hk
  let φ : w.seifertLoops ⊕ Fin m → Fin w.length :=
    Sum.elim (fun a ↦ ⟨a.1.1, ((w.mem_seifertLoops).1 a.2).fst_lt_length⟩) lastIdx
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (a | i) (b | j) hab
      · exact congrArg Sum.inl (Subtype.ext (((w.mem_seifertLoops).1 a.2).eq_of_fst_eq
          ((w.mem_seifertLoops).1 b.2) (congrArg Fin.val hab)))
      · have ha := (w.isSeifertLoop_iff).1 ((w.mem_seifertLoops).1 a.2)
        have heq : a.1.1 = (lastIdx j).1 := congrArg Fin.val hab
        exact absurd (by rw [ha.2.2.1, heq, hlast_lev j]) (hlast_max j a.1.2 (heq ▸ ha.1))
      · have hb := (w.isSeifertLoop_iff).1 ((w.mem_seifertLoops).1 b.2)
        have heq : (lastIdx i).1 = b.1.1 := congrArg Fin.val hab
        exact absurd (by rw [hb.2.2.1, ← heq, hlast_lev i]) (hlast_max i b.1.2 (heq.symm ▸ hb.1))
      · have hlev : w.levelAt (lastIdx i).1 = w.levelAt (lastIdx j).1 :=
          congrArg w.levelAt (congrArg Fin.val hab)
        rw [hlast_lev i, hlast_lev j, Option.some.injEq] at hlev
        exact congrArg Sum.inr (Fin.ext hlev)
    · intro k; obtain ⟨l, hl, hlev⟩ := w.exists_levelAt_eq_some_lt k.2
      by_cases hex : ∃ j, k.1 < j ∧ j < w.length ∧ w.levelAt j = some l
      · have hj := Nat.find_spec hex
        have hloop : w.IsSeifertLoop (k.1, Nat.find hex) := (w.isSeifertLoop_iff).2
          ⟨hj.1, hj.2.1, by rw [hj.2.2, hlev],
            fun t htj hkt htl ↦ Nat.find_min hex htj ⟨hkt, htj.trans hj.2.1, hlev ▸ htl⟩⟩
        exact ⟨Sum.inl ⟨(k.1, Nat.find hex), (w.mem_seifertLoops).2 hloop⟩, rfl⟩
      · refine ⟨Sum.inr ⟨l, hl⟩, Fin.ext ?_⟩; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlast_max ⟨l, hl⟩ k.1 hlt hlev
        · exact hex ⟨(lastIdx ⟨l, hl⟩).1, hgt, (lastIdx ⟨l, hl⟩).2, hlast_lev ⟨l, hl⟩⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard; omega

private theorem markovBraid_componentCount_eq (β : MarkovBraid) :
    β.componentCount = orbitCount (permHom (β.predStrands + 1) β.braid) := (rfl)

private theorem permHom_word_preserves_le {m : ℕ} {w : BraidWord (m + 1)} {i : Fin m}
    (hmiss : ∀ x ∈ w, x.1 ≠ i) (p : Fin (m + 1)) (hp : (p : ℕ) ≤ i) :
    (permHom (m + 1) w.toBraid p : ℕ) ≤ i := by
  induction w generalizing p with
  | nil => rw [BraidWord.toBraid_nil, map_one, Perm.one_apply]; exact hp
  | cons x v ih =>
    have hx : (x.1 : ℕ) ≠ (i : ℕ) := fun h ↦ hmiss x (List.mem_cons_self ..) (Fin.ext h)
    have hperm : permHom (m + 1) (sigma x.1 ^ (x.2 : ℤ)) = transposition x.1 := by
      rw [map_zpow, permHom_sigma]; rcases Int.units_eq_one_or x.2 with h1 | h1 <;> rw [h1]
      · simp
      · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one, transposition_eq_swap,
          Equiv.swap_inv, ← transposition_eq_swap]
    rw [BraidWord.toBraid_cons, map_mul, Perm.coe_mul, Function.comp_apply, hperm,
      val_transposition_apply]
    have hrec := ih (fun y hy ↦ hmiss y (List.mem_cons_of_mem _ hy)) p hp
    split_ifs <;> omega

/-- Every braid word representing a knot Markov braid uses all strand levels. -/
theorem usesAllLevels_of_isKnotMarkov {β : MarkovBraid} (hβ : IsKnotMarkov β) {m : ℕ}
    {w : BraidWord (m + 1)} (hw : MarkovEquiv ⟨m, w.toBraid⟩ β) : UsesAllLevels w := by
  intro i; by_contra hmiss; push Not at hmiss
  have h1 : orbitCount (permHom (m + 1) w.toBraid) = 1 := by
    rw [← markovBraid_componentCount_eq ⟨m, w.toBraid⟩, hw.componentCount_eq, hβ]
  obtain ⟨k, hk⟩ :=
    ((orbitCount_le_one_iff.1 h1.le) (0 : Fin (m + 1)) (Fin.last m)).exists_nat_pow_eq
  have hpres : ∀ t : ℕ, ((permHom (m + 1) w.toBraid ^ t) 0 : ℕ) ≤ i := fun t ↦ by
    induction t with | zero => simp | succ t ih =>
      rw [pow_succ', Perm.coe_mul, Function.comp_apply]; exact permHom_word_preserves_le hmiss _ ih
  have hle := hpres k; rw [hk, Fin.val_last] at hle; omega

private theorem sign_permHom_toBraid {n : ℕ} (w : BraidWord n) :
    Equiv.Perm.sign (permHom n w.toBraid) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => rw [BraidWord.toBraid_nil, map_one, map_one, List.length_nil, pow_zero]
  | cons x v ih =>
    have hx : Equiv.Perm.sign (permHom n (sigma x.1 ^ (x.2 : ℤ))) = -1 := by
      rw [map_zpow, permHom_sigma, map_zpow, transposition_eq_swap,
        Equiv.Perm.sign_swap (strand_ne_strandSucc x.1)]
      rcases Int.units_eq_one_or x.2 with h | h <;> simp [h]
    rw [BraidWord.toBraid_cons, map_mul, map_mul, hx, ih, List.length_cons, pow_succ']

/-- For any braid word `w : BraidWord (m + 1)` representing a knot, `w.length - m` is even. -/
theorem even_length_sub_of_isKnotMarkov {β : MarkovBraid} (hβ : IsKnotMarkov β) {m : ℕ}
    {w : BraidWord (m + 1)} (hw : MarkovEquiv ⟨m, w.toBraid⟩ β) : Even (w.length - m) := by
  have hall := usesAllLevels_of_isKnotMarkov hβ hw
  have hml : m ≤ w.length := by
    have hsurj : Function.Surjective (fun j : Fin w.length ↦ w[j].1) := fun i ↦ by
      rcases hall i with ⟨x, hx, hxi⟩
      rcases List.mem_iff_getElem.1 hx with ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, hxi⟩
    simpa using Fintype.card_le_of_surjective _ hsurj
  have h1 : orbitCount (permHom (m + 1) w.toBraid) = 1 := by
    rw [← markovBraid_componentCount_eq ⟨m, w.toBraid⟩, hw.componentCount_eq, hβ]
  have hs2 := Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount (permHom (m + 1) w.toBraid)
  rw [Fintype.card_fin, h1, sign_permHom_toBraid] at hs2
  have hsub : (-1 : ℤˣ) ^ (w.length - m) = 1 := mul_right_cancel (b := (-1 : ℤˣ) ^ m) <| by
    rw [← pow_add, Nat.sub_add_cancel hml, one_mul, hs2]; simp
  rcases Nat.even_or_odd (w.length - m) with hev | ⟨k, hk⟩
  · exact hev
  · rw [hk, pow_add, pow_mul] at hsub; norm_num at hsub

private theorem det_permMatrixHom_sub_one_minor_of_orbitCount_eq_one {n : ℕ}
    {σ : Perm (Fin (n + 1))} (hσ : orbitCount σ = 1) :
    ((Matrix.permMatrixHom (R := ℤ) σ - 1).submatrix Fin.castSucc Fin.castSucc).det =
      (-1 : ℤ) ^ n := by
  -- Step 1: Since `σ` is a single `(n + 1)`-cycle, `σ^(k+1) (Fin.last n)` enumerates `Fin n`.
  have hall := (orbitCount_le_one_iff.1 hσ.le) (Fin.last n)
  have hper : Function.minimalPeriod (⇑σ) (Fin.last n) = n + 1 := by
    rw [σ.minimalPeriod_eq_natCard_of_forall_sameCycle hall (Fin.last n),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hpow_ne_last : ∀ k : Fin n, (σ ^ (k.1 + 1)) (Fin.last n) ≠ Fin.last n := fun k hk ↦ by
    have h1 : Function.IsPeriodicPt (⇑σ) (k.1 + 1) (Fin.last n) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hk
    have hdvd := h1.minimalPeriod_dvd; rw [hper] at hdvd
    have := Nat.le_of_dvd (Nat.succ_pos k.1) hdvd; have := k.isLt; omega
  have hpow_inj : Function.Injective (fun k : Fin n ↦ (σ ^ (k.1 + 1)) (Fin.last n)) :=
    fun k₁ k₂ hk ↦ Fin.ext <| by
      have h1 : (⇑σ)^[k₁.1 + 1] (Fin.last n) = (⇑σ)^[k₂.1 + 1] (Fin.last n) := by
        rw [← Perm.coe_pow, ← Perm.coe_pow]; exact hk
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by rw [hper]; omega) (by rw [hper]; omega)).1 h1; omega
  let x : Fin n → Fin n := fun k ↦ ⟨((σ ^ (k.1 + 1)) (Fin.last n)).1, by
    have hlt := ((σ ^ (k.1 + 1)) (Fin.last n)).2
    have hne : ((σ ^ (k.1 + 1)) (Fin.last n)).1 ≠ n := fun h ↦ hpow_ne_last k (Fin.ext h); omega⟩
  have hx_cast (k : Fin n) : Fin.castSucc (x k) = (σ ^ (k.1 + 1)) (Fin.last n) := Fin.ext rfl
  let e : Fin n ≃ Fin n := Equiv.ofBijective x (Finite.injective_iff_bijective.1
    fun k₁ k₂ h ↦ hpow_inj (by dsimp only; rw [← hx_cast k₁, ← hx_cast k₂, h]))
  -- Step 2: Conjugating by `e` makes the principal `n × n` minor upper-triangular with `-1` diag.
  have hM := det_eq_prod_diag_of_key_lt
    (((Matrix.permMatrixHom (R := ℤ) σ - 1).submatrix Fin.castSucc Fin.castSucc).submatrix e e)
    (fun k : Fin n ↦ k.1) (fun _ _ h ↦ Fin.ext h) (fun a b hab ↦ ?_)
  · rw [Matrix.det_submatrix_equiv_self] at hM; rw [hM]
    refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    split_ifs with heq
    · exfalso
      have hfix : σ (Fin.castSucc (e k)) = Fin.castSucc (e k) := by
        simpa using (congrArg σ heq).symm
      have hstep : (σ ^ (k.1 + 1)) (σ (Fin.last n)) = (σ ^ (k.1 + 1)) (Fin.last n) := by
        rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply]; exact hfix
      have hmp1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 ((σ ^ (k.1 + 1)).injective hstep)
      rw [hper] at hmp1; have := k.isLt; omega
    · ring
  · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    have hne_ab : Fin.castSucc (e a) ≠ Fin.castSucc (e b) :=
      fun h ↦ (ne_of_lt hab) (congrArg Fin.val (e.injective (Fin.castSucc_injective n h)))
    rw [ite_eq_right_iff.mpr fun h ↦ (hne_ab h).elim, sub_zero]
    by_cases h1 : σ.symm (Fin.castSucc (e a)) = Fin.castSucc (e b)
    · exfalso
      have h' : Fin.castSucc (x a) = σ (Fin.castSucc (x b)) := by simpa [e] using (congrArg σ h1)
      rw [hx_cast a, hx_cast b, ← Perm.mul_apply, ← pow_succ'] at h'
      by_cases hb_last : b.1 + 1 = n
      · have hbn : (σ ^ (b.1 + 1 + 1)) (Fin.last n) = Fin.last n := by
          have h2 : (σ ^ (b.1 + 1 + 1)) (Fin.last n) =
              (⇑σ)^[Function.minimalPeriod (⇑σ) (Fin.last n)] (Fin.last n) := by
            rw [hper, ← Perm.coe_pow, hb_last]
          exact h2.trans Function.iterate_minimalPeriod
        exact hpow_ne_last a (h'.trans hbn)
      · have hiter : (⇑σ)^[a.1 + 1] (Fin.last n) = (⇑σ)^[b.1 + 1 + 1] (Fin.last n) := by
          rw [← Perm.coe_pow, ← Perm.coe_pow]; exact h'
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (by rw [hper]; omega) (by rw [hper]; omega)).1 hiter
        have := a.isLt; have := b.isLt; omega
    · simp [h1]

/-- Every knot Markov braid satisfies `β.conwayPolynomial.eval 0 = 1`. -/
theorem eval_zero_conwayPolynomial_eq_one_of_isKnotMarkov {β : MarkovBraid}
    (hβ : IsKnotMarkov β) : β.conwayPolynomial.eval 0 = 1 := by
  have hbur := β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial (R := ℤ) (1 : ℤˣ)
  simp only [inv_one, Units.val_one, sub_self, Int.castRingHom_int, Polynomial.eval₂_id] at hbur
  rw [← hbur, β.normalizedBurauAlexander_def (1 : ℤˣ), _root_.one_zpow, Units.val_one, mul_one,
    one_pow, β.burauAlexander_def (1 : ℤˣ), TauCeti.KnotTheory.coe_burau_one_eq_permMatrix,
    det_permMatrixHom_sub_one_minor_of_orbitCount_eq_one hβ, ← mul_pow]; norm_num

/-- The Conway polynomial of every knot Markov braid is nonzero. -/
theorem conwayPolynomial_ne_zero_of_isKnotMarkov {β : MarkovBraid} (hβ : IsKnotMarkov β) :
    β.conwayPolynomial ≠ 0 := fun h0 ↦ by
  have h1 := eval_zero_conwayPolynomial_eq_one_of_isKnotMarkov hβ
  rw [h0, Polynomial.eval_zero] at h1; norm_num at h1

/-- The Conway polynomial of every knot Markov braid has even degree. -/
theorem even_natDegree_conwayPolynomial_of_isKnotMarkov {β : MarkovBraid}
    (hβ : IsKnotMarkov β) : Even β.conwayPolynomial.natDegree := by
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  have hm : MarkovEquiv ⟨β.predStrands, w.toBraid⟩ β := by
    rw [show (⟨β.predStrands, w.toBraid⟩ : MarkovBraid) = β from by cases β; simp [hw]]
  have hall := usesAllLevels_of_isKnotMarkov hβ hm
  have hev_card : Even (Fintype.card w.seifertLoops) := by
    rw [card_seifertLoops_eq_length_sub hall]; exact even_length_sub_of_isKnotMarkov hβ hm
  have hcon : β.conwayPolynomial = w.seifertMatrix.conwayPolynomial := by
    rw [β.conwayPolynomial_eq_of_toBraid_eq hw, w.conwayPolynomial_of_forall hall]
  rcases Nat.even_or_odd β.conwayPolynomial.natDegree with hev | hodd
  · exact hev
  · exfalso
    have hlc : β.conwayPolynomial.coeff β.conwayPolynomial.natDegree = 0 := by
      have hodd' : Odd w.seifertMatrix.conwayPolynomial.natDegree := by rwa [← hcon]
      rw [hcon]; exact w.seifertMatrix.coeff_conwayPolynomial_eq_zero_of_odd hev_card _ hodd'
    exact Polynomial.leadingCoeff_ne_zero.2 (conwayPolynomial_ne_zero_of_isKnotMarkov hβ) hlc

/-- Twice the algebraic genus equals the degree of the Conway polynomial for every knot. -/
theorem two_mul_algebraicGenus_eq_natDegree {β : MarkovBraid} (hβ : IsKnotMarkov β) :
    2 * algebraicGenus β = β.conwayPolynomial.natDegree := by
  rcases even_natDegree_conwayPolynomial_of_isKnotMarkov hβ with ⟨k, hk⟩
  rw [algebraicGenus_def, hk]; omega

/-- The defining set of `braidSeifertGenus β` is nonempty for every knot Markov braid `β`. -/
theorem braidSeifertGenus_set_nonempty {β : MarkovBraid} (hβ : IsKnotMarkov β) :
    {g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
      MarkovEquiv ⟨m, w.toBraid⟩ β ∧ UsesAllLevels w ∧ w.length - m = 2 * g}.Nonempty := by
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  have hm : MarkovEquiv ⟨β.predStrands, w.toBraid⟩ β := by
    rw [show (⟨β.predStrands, w.toBraid⟩ : MarkovBraid) = β from by cases β; simp [hw]]
  rcases even_length_sub_of_isKnotMarkov hβ hm with ⟨g, hg⟩
  exact ⟨g, β.predStrands, w, hm, usesAllLevels_of_isKnotMarkov hβ hm, by omega⟩

/-- **Alexander/Conway lower bound on braid Seifert genus**:
`algebraicGenus β ≤ braidSeifertGenus β` for every knot Markov braid `β`. -/
theorem algebraicGenus_le_braidSeifertGenus {β : MarkovBraid} (hβ : IsKnotMarkov β) :
    algebraicGenus β ≤ braidSeifertGenus β := by
  rw [braidSeifertGenus_def]
  refine le_csInf (braidSeifertGenus_set_nonempty hβ) ?_
  rintro g ⟨m, w, hw, hall, hlen⟩
  have hcon : β.conwayPolynomial = w.seifertMatrix.conwayPolynomial := by
    rw [← hw.conwayPolynomial_eq, MarkovBraid.conwayPolynomial_mk,
      w.conwayPolynomial_of_forall hall]
  have hdeg := natDegree_conwayPolynomial_le_card w.seifertMatrix
  rw [← hcon, card_seifertLoops_eq_length_sub hall, hlen] at hdeg
  have h2 := two_mul_algebraicGenus_eq_natDegree hβ; omega

end AlexanderDegreeBounds

/-! ## Section 3: Crowell–Murasugi Tightness on Homogeneous and Alternating Braid Closures -/

section CrowellMurasugi

private def loopLevel {n : ℕ} (w : BraidWord n) (a : w.seifertLoops) : ℕ :=
  (w[a.1.1]'((w.mem_seifertLoops).1 a.2).fst_lt_length).1.1

private theorem levelAt_loop_fst {n : ℕ} (w : BraidWord n) (a : w.seifertLoops) :
    w.levelAt a.1.1 = some (loopLevel w a) := by
  rw [w.levelAt_of_lt ((w.mem_seifertLoops).1 a.2).fst_lt_length]; rfl

private theorem homogeneous_signAt_eq {n : ℕ} {w : BraidWord n} (hhom : IsHomogeneousWord w)
    {j k : ℕ} (hj : j < w.length) (hk : k < w.length) (hlev : w.levelAt j = w.levelAt k) :
    w.signAt j = w.signAt k := by
  rw [w.levelAt_of_lt hj, w.levelAt_of_lt hk, Option.some.injEq] at hlev
  have hfin : w[j].1 = w[k].1 := Fin.ext hlev
  rw [w.signAt_of_lt hj, w.signAt_of_lt hk]
  rcases hhom w[j].1 with hpos | hneg
  · rw [hpos w[j] (List.getElem_mem hj) rfl, hpos w[k] (List.getElem_mem hk) hfin.symm]
  · rw [hneg w[j] (List.getElem_mem hj) rfl, hneg w[k] (List.getElem_mem hk) hfin.symm]

/-- Ordering `w.seifertLoops` by `(level, sign(level) * start)` makes the Seifert matrix of any
homogeneous braid word lower-triangular, so `w.seifertMatrix.det = ∏ a, w.seifertMatrix a a`. -/
theorem det_seifertMatrix_of_isHomogeneousWord {n : ℕ} {w : BraidWord n}
    (hhom : IsHomogeneousWord w) :
    w.seifertMatrix.det = ∏ a : w.seifertLoops, w.seifertMatrix a a := by
  let key : w.seifertLoops → ℕ ×ₗ ℤ :=
    fun a ↦ toLex (loopLevel w a, w.signAt a.1.1 * (a.1.1 : ℤ))
  refine det_eq_prod_diag_of_key_lt w.seifertMatrix key ?_ ?_
  · intro a b hab
    have hpair : (loopLevel w a, w.signAt a.1.1 * (a.1.1 : ℤ)) =
        (loopLevel w b, w.signAt b.1.1 * (b.1.1 : ℤ)) := congrArg ofLex hab
    have hlev : w.levelAt a.1.1 = w.levelAt b.1.1 := by
      rw [levelAt_loop_fst, levelAt_loop_fst, (Prod.mk.inj hpair).1]
    have hsgn := homogeneous_signAt_eq hhom ((w.mem_seifertLoops).1 a.2).fst_lt_length
      ((w.mem_seifertLoops).1 b.2).fst_lt_length hlev
    have hmul := (Prod.mk.inj hpair).2; rw [hsgn] at hmul
    have hsne : w.signAt b.1.1 ≠ 0 := by
      rcases w.signAt_eq_one_or_eq_neg_one ((w.mem_seifertLoops).1 b.2).fst_lt_length with h | h <;>
        omega
    exact Subtype.ext (((w.mem_seifertLoops).1 a.2).eq_of_fst_eq ((w.mem_seifertLoops).1 b.2)
      (Int.ofNat.inj (mul_left_cancel₀ hsne hmul)))
  · intro a b hlt
    have hab : a ≠ b := fun h ↦ (ne_of_lt hlt) (congrArg key h)
    rw [w.seifertMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
    rcases Prod.Lex.lt_iff.1 hlt with hlev_lt | ⟨hlev_eq, hpos_lt⟩
    · dsimp only [key, ofLex_toLex] at hlev_lt
      have hne1 : w.levelAt a.1.1 ≠ w.levelAt b.1.1 := by
        rw [levelAt_loop_fst, levelAt_loop_fst]; intro h; rw [Option.some.injEq] at h; omega
      have hne2 : w.levelAt a.1.1 ≠ (w.levelAt b.1.1).map (· + 1) := by
        rw [levelAt_loop_fst, levelAt_loop_fst, Option.map_some]
        intro h; rw [Option.some.injEq] at h; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hne2 h).elim]
    · dsimp only [key, ofLex_toLex] at hlev_eq hpos_lt
      have ha := (w.mem_seifertLoops).1 a.2; have hb := (w.mem_seifertLoops).1 b.2
      have ha' := (w.isSeifertLoop_iff).1 ha
      have hlev_ab : w.levelAt a.1.1 = w.levelAt b.1.1 := by
        rw [levelAt_loop_fst, levelAt_loop_fst, hlev_eq]
      have hsab := homogeneous_signAt_eq hhom ha.fst_lt_length hb.fst_lt_length hlev_ab
      have hsa2 := homogeneous_signAt_eq hhom ha.snd_lt_length ha.fst_lt_length ha'.2.2.1
      rw [ite_eq_left_iff.mpr fun h ↦ (h hlev_ab).elim]; rw [hsab] at hpos_lt
      rcases w.signAt_eq_one_or_eq_neg_one hb.fst_lt_length with hs1 | hs1 <;>
        rw [hs1] at hpos_lt hsab
      · have hlt_nat : a.1.1 < b.1.1 := by linarith
        have hz1 : (if w.signAt a.1.2 = -1 then (-1 : ℤ) else 0) = 0 := by
          rw [hsa2, hsab]; norm_num
        have hz2 : b.1.2 ≠ a.1.1 := fun h ↦ by have := hb.fst_lt_snd; omega
        rw [hz1, ite_eq_right_iff.mpr fun h ↦ (hz2 h).elim, ite_self]
      · have hgt_nat : b.1.1 < a.1.1 := by linarith
        have hz1 : a.1.2 ≠ b.1.1 := fun h ↦ by have := ha.fst_lt_snd; omega
        have hz2 : (if w.signAt a.1.1 = 1 then (1 : ℤ) else 0) = 0 := by
          rw [hsab]; norm_num
        rw [hz2, ite_self, ite_eq_right_iff.mpr fun h ↦ (hz1 h).elim]

/-- For every homogeneous braid word `w`, `(w.seifertMatrix).det ^ 2 = 1`. -/
theorem det_seifertMatrix_sq_eq_one_of_isHomogeneousWord {n : ℕ} {w : BraidWord n}
    (hhom : IsHomogeneousWord w) : w.seifertMatrix.det ^ 2 = 1 := by
  rw [det_seifertMatrix_of_isHomogeneousWord hhom, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have ha := (w.mem_seifertLoops).1 a.2; have ha' := (w.isSeifertLoop_iff).1 ha
  have hs := homogeneous_signAt_eq hhom ha.fst_lt_length ha.snd_lt_length ha'.2.2.1.symm
  rw [w.seifertMatrix_apply_self, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
  rcases w.signAt_eq_one_or_eq_neg_one ha.fst_lt_length with h1 | h1 <;> simp [h1]

/-- **Crowell–Murasugi degree and monicity theorem for homogeneous braid words**. -/
theorem natDegree_and_leadingCoeff_conwayPolynomial_of_isHomogeneousWord {m : ℕ}
    {w : BraidWord (m + 1)} (hall : UsesAllLevels w) (hhom : IsHomogeneousWord w) :
    w.conwayPolynomial.natDegree = w.length - m ∧
      (w.conwayPolynomial.leadingCoeff = 1 ∨ w.conwayPolynomial.leadingCoeff = -1) := by
  have hsq := det_seifertMatrix_sq_eq_one_of_isHomogeneousWord hhom
  have hdet : w.seifertMatrix.det ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
  obtain ⟨hdeg, hlc⟩ := natDegree_conwayPolynomial_eq_card_of_det_ne_zero hdet
  rw [w.conwayPolynomial_of_forall hall, hdeg, card_seifertLoops_eq_length_sub hall]
  refine ⟨rfl, sq_eq_one_iff.1 ?_⟩
  have hpow : ((-1 : ℤ) ^ Fintype.card w.seifertLoops) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have := congrArg (· ^ 2) hlc; rwa [mul_pow, hpow, one_mul, hsq] at this

/-- **Crowell–Murasugi tightness on homogeneous knot braids**:
`2 * braidSeifertGenus ⟨m, w.toBraid⟩ = w.length - m = deg(∇)` and `IsAlexanderTightKnot`. -/
theorem two_mul_braidSeifertGenus_of_isHomogeneousWord {m : ℕ} {w : BraidWord (m + 1)}
    (hknot : IsKnotMarkov ⟨m, w.toBraid⟩) (hhom : IsHomogeneousWord w) :
    2 * braidSeifertGenus ⟨m, w.toBraid⟩ = w.length - m ∧
      (⟨m, w.toBraid⟩ : MarkovBraid).conwayPolynomial.natDegree = w.length - m ∧
      IsAlexanderTightKnot ⟨m, w.toBraid⟩ := by
  have hall := usesAllLevels_of_isKnotMarkov hknot (MarkovEquiv.refl _)
  obtain ⟨hdeg, _⟩ := natDegree_and_leadingCoeff_conwayPolynomial_of_isHomogeneousWord hall hhom
  have hcon_deg : (⟨m, w.toBraid⟩ : MarkovBraid).conwayPolynomial.natDegree = w.length - m := by
    rw [MarkovBraid.conwayPolynomial_mk, hdeg]
  have h2alg := two_mul_algebraicGenus_eq_natDegree hknot
  have hle : braidSeifertGenus ⟨m, w.toBraid⟩ ≤ algebraicGenus ⟨m, w.toBraid⟩ :=
    Nat.sInf_le ⟨m, w, MarkovEquiv.refl _, hall, by omega⟩
  have heq := le_antisymm (algebraicGenus_le_braidSeifertGenus hknot) hle
  exact ⟨by omega, hcon_deg, ⟨hknot, heq⟩⟩

/-- Every alternating knot braid word is Alexander-tight. -/
theorem isAlexanderTightKnot_of_isAlternatingWord {m : ℕ} {w : BraidWord (m + 1)}
    (hknot : IsKnotMarkov ⟨m, w.toBraid⟩) (halt : IsAlternatingWord w) :
    IsAlexanderTightKnot ⟨m, w.toBraid⟩ :=
  (two_mul_braidSeifertGenus_of_isHomogeneousWord hknot
    (isHomogeneousWord_of_isAlternatingWord halt)).2.2

/-- The unknot `⟨0, 1⟩` is Alexander-tight with genus `0`. -/
theorem isAlexanderTightKnot_unknot :
    algebraicGenus ⟨0, 1⟩ = 0 ∧ braidSeifertGenus ⟨0, 1⟩ = 0 ∧ IsAlexanderTightKnot ⟨0, 1⟩ := by
  have h := two_mul_braidSeifertGenus_of_isHomogeneousWord (w := ([] : BraidWord 1))
    (by rw [BraidWord.toBraid_nil, isKnotMarkov_def, MarkovBraid.componentCount_one])
    (fun i ↦ Fin.elim0 i)
  rw [BraidWord.toBraid_nil, show ([] : BraidWord 1).length = 0 from rfl] at h
  rcases h with ⟨h1, _, h3⟩; exact ⟨by rw [h3.2]; omega, by omega, h3⟩

/-- For every `k : ℕ`, the `(2, 2k + 1)` torus knot `⟨1, sigma 0 ^ (2k + 1)⟩` is Alexander-tight
of genus `k`. -/
theorem isAlexanderTightKnot_torusTwoOdd (k : ℕ) :
    IsKnotMarkov ⟨1, sigma (n := 2) 0 ^ (2 * k + 1)⟩ ∧
      algebraicGenus ⟨1, sigma (n := 2) 0 ^ (2 * k + 1)⟩ = k ∧
      braidSeifertGenus ⟨1, sigma (n := 2) 0 ^ (2 * k + 1)⟩ = k ∧
      IsAlexanderTightKnot ⟨1, sigma (n := 2) 0 ^ (2 * k + 1)⟩ := by
  let w : BraidWord 2 := List.replicate (2 * k + 1) ((0 : Fin 1), (1 : ℤˣ))
  have htoBraid : w.toBraid = sigma (n := 2) 0 ^ (2 * k + 1) := by
    have hrep (r : ℕ) : BraidWord.toBraid (n := 2) (List.replicate r ((0 : Fin 1), (1 : ℤˣ))) =
        sigma (n := 2) 0 ^ r := by
      induction r with
      | zero => rw [List.replicate_zero, BraidWord.toBraid_nil, pow_zero]
      | succ r ih =>
        rw [List.replicate_succ, BraidWord.toBraid_cons, Units.val_one, zpow_one, ih, pow_succ']
    exact hrep (2 * k + 1)
  have hperm : permHom 2 (sigma (n := 2) 0 ^ (2 * k + 1)) = Equiv.swap 0 1 := by
    rw [map_pow, permHom_sigma, transposition_eq_swap,
      show strand (n := 2) 0 = 0 from Fin.ext (val_strand 0),
      show strandSucc (n := 2) 0 = 1 from Fin.ext (val_strandSucc 0),
      pow_succ, pow_mul, pow_two, Equiv.swap_mul_self, one_pow, one_mul]
  have hk : IsKnotMarkov ⟨1, sigma (n := 2) 0 ^ (2 * k + 1)⟩ := by
    rw [isKnotMarkov_def, markovBraid_componentCount_eq, hperm]
    exact orbitCount_eq_one_of_forall_sameCycle fun x y ↦ by
      fin_cases x <;> fin_cases y <;> first | exact SameCycle.refl _ _ | exact ⟨1, by simp⟩
  have h := two_mul_braidSeifertGenus_of_isHomogeneousWord (w := w)
    (by rwa [htoBraid]) (isHomogeneousWord_of_all_pos fun x hx ↦ (List.mem_replicate.1 hx).2 ▸ rfl)
  rw [htoBraid, show w.length = 2 * k + 1 from List.length_replicate] at h
  rcases h with ⟨h1, _, h3⟩; exact ⟨hk, by rw [h3.2]; omega, by omega, h3⟩

/-- The figure-eight braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is alternating and Alexander-tight of
genus `1`. -/
theorem isAlexanderTightKnot_figureEight :
    let w : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]
    IsAlternatingWord w ∧ IsKnotMarkov ⟨2, w.toBraid⟩ ∧
      algebraicGenus ⟨2, w.toBraid⟩ = 1 ∧ braidSeifertGenus ⟨2, w.toBraid⟩ = 1 ∧
      IsAlexanderTightKnot ⟨2, w.toBraid⟩ := by
  intro w
  have hmem : ∀ x ∈ w, (x.1 = 0 ∧ x.2 = 1) ∨ (x.1 = 1 ∧ x.2 = -1) := fun x hx ↦ by
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hhom : IsHomogeneousWord w := fun i ↦ by
    fin_cases i
    · exact .inl fun x hx hxi ↦ (hmem x hx).elim And.right fun h ↦ by simp [h.1] at hxi
    · exact .inr fun x hx hxi ↦ (hmem x hx).elim (fun h ↦ by simp [h.1] at hxi) And.right
  have halt : IsAlternatingWord w := ⟨hhom, 1, fun i x hx hxi ↦ by
    fin_cases i <;> rcases hmem x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩
  have hperm : permHom 3 w.toBraid =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
    have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 := by
      rw [transposition_eq_swap]; congr 1 <;> apply Fin.ext <;> simp [val_strand, val_strandSucc]
    have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 := by
      rw [transposition_eq_swap]; congr 1 <;> apply Fin.ext <;> simp [val_strand, val_strandSucc]
    change permHom 3 (BraidWord.toBraid ((0, 1) :: (1, -1) :: (0, 1) :: (1, -1) :: [])) = _
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, map_mul, Units.val_one,
      zpow_one, Units.val_neg, _root_.zpow_neg_one, map_inv, permHom_sigma, h0, h1, Equiv.swap_inv,
      mul_assoc]
  have hk : IsKnotMarkov ⟨2, w.toBraid⟩ := by
    rw [isKnotMarkov_def, markovBraid_componentCount_eq, hperm]
    refine orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    set ρ : Perm (Fin 3) :=
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2
    have h02 : ρ 0 = 2 := by decide
    have h21 : ρ 2 = 1 := by decide
    have hreach (a : Fin 3) : ρ.SameCycle 0 a := by
      fin_cases a
      · exact SameCycle.refl _ _
      · exact ⟨2, by simp [pow_two, h02, h21]⟩
      · exact ⟨1, by simp [h02]⟩
    exact (hreach x).symm.trans (hreach y)
  have h := two_mul_braidSeifertGenus_of_isHomogeneousWord hk hhom
  rw [show w.length - 2 = 2 from rfl] at h
  rcases h with ⟨h1, _, h3⟩; exact ⟨halt, hk, by rw [h3.2]; omega, by omega, h3⟩

end CrowellMurasugi

end PaperLib.KnotTheory.Genus
