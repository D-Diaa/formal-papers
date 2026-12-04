module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Young.Corner

/-!
# Stripe Representation of Bounded Young Diagrams and Step/Corner Enumerations

This module develops the stripe representation of bounded Young diagrams of width `w` and height
`h`, step counts (distinct stripe lengths), `k`-step and step-parity enumerations, and finite sets
of canonical `YoungDiagram`s of fixed width and height partitioned by removable (inner/southeast)
corner count and parity, proved unconditionally under standard Lean axioms:

1. **Stripe diagrams of size `w × h` (`PaperLib.YoungStripeDiagram`)**:
   - `PaperLib.YoungStripeDiagram w h`: a weakly increasing sequence of `h ≥ 1` positive integers
     `1 ≤ x_0 ≤ ... ≤ x_{h - 1} = w` representing horizontal stripe lengths from top to bottom,
     equipped with decidable equality (`PaperLib.YoungStripeDiagram.instDecidableEq`), computable
     finiteness (`PaperLib.YoungStripeDiagram.instFintype`), row bounds
     (`PaperLib.YoungStripeDiagram.stripe_le_width`), and positivity
     (`PaperLib.YoungStripeDiagram.width_pos`).
   - `PaperLib.YoungStripeDiagram.steps`: the number of steps (corresponding to removable, i.e.,
     inner/southeast, corners), defined as the cardinality of the image of `D.stripe`, with
     `PaperLib.YoungStripeDiagram.steps_pos` showing `0 < D.steps`.
   - `PaperLib.YoungStripeDiagram.stepDiagrams`, `PaperLib.YoungStripeDiagram.stepCount`,
     `PaperLib.YoungStripeDiagram.oddStepDiagrams`, `PaperLib.YoungStripeDiagram.evenStepDiagrams`,
     `PaperLib.YoungStripeDiagram.oddStepCount`, and `PaperLib.YoungStripeDiagram.evenStepCount`:
     finite subsets and cardinalities of `PaperLib.YoungStripeDiagram w h` sliced by exact step
     count `k` or partitioned by the parity of `D.steps`, together with boundary vanishing lemmas
     at `w = 0`, `h = 0`, and `k = 0`.
2. **Canonical `YoungDiagram` finite sets by width, height, and removable-corner count**:
   - `PaperLib.YoungDiagram.diagramsOfSize w h`: the finite set of canonical `YoungDiagram`s `μ`
     with first row length `μ.rowLen 0 = w` and first column length `μ.colLen 0 = h`.
   - `PaperLib.YoungDiagram.cornerDiagrams w h k`, `PaperLib.YoungDiagram.oddCornerDiagrams w h`,
     and `PaperLib.YoungDiagram.evenCornerDiagrams w h`: subsets of
     `PaperLib.YoungDiagram.diagramsOfSize w h` sliced by exact value or parity of
     `(_root_.YoungDiagram.corners μ).card`, which counts removable (inner/southeast) corners
     (as opposed to addable outer corners), with exact evaluations at `w = 0` and `h = 0`.

## Main definitions

- `PaperLib.YoungStripeDiagram`, `PaperLib.YoungStripeDiagram.instDecidableEq`,
  `PaperLib.YoungStripeDiagram.instFintype`, `PaperLib.YoungStripeDiagram.steps`,
  `PaperLib.YoungStripeDiagram.stepDiagrams`, `PaperLib.YoungStripeDiagram.stepCount`,
  `PaperLib.YoungStripeDiagram.oddStepDiagrams`, `PaperLib.YoungStripeDiagram.evenStepDiagrams`,
  `PaperLib.YoungStripeDiagram.oddStepCount`, `PaperLib.YoungStripeDiagram.evenStepCount`
- `PaperLib.YoungDiagram.diagramsOfSize`, `PaperLib.YoungDiagram.cornerDiagrams`,
  `PaperLib.YoungDiagram.oddCornerDiagrams`, `PaperLib.YoungDiagram.evenCornerDiagrams`

## Main results

- `PaperLib.YoungStripeDiagram.stripe_le_width`, `PaperLib.YoungStripeDiagram.width_pos`,
  `PaperLib.YoungStripeDiagram.steps_def`, `PaperLib.YoungStripeDiagram.steps_pos`,
  `PaperLib.YoungStripeDiagram.mem_stepDiagrams`, `PaperLib.YoungStripeDiagram.stepCount_def`,
  `PaperLib.YoungStripeDiagram.stepDiagrams_zero_steps`,
  `PaperLib.YoungStripeDiagram.stepDiagrams_zero_left`,
  `PaperLib.YoungStripeDiagram.stepDiagrams_zero_right`,
  `PaperLib.YoungStripeDiagram.stepCount_zero_steps`,
  `PaperLib.YoungStripeDiagram.stepCount_zero_left`,
  `PaperLib.YoungStripeDiagram.stepCount_zero_right`,
  `PaperLib.YoungStripeDiagram.mem_oddStepDiagrams`,
  `PaperLib.YoungStripeDiagram.mem_evenStepDiagrams`,
  `PaperLib.YoungStripeDiagram.oddStepCount_def`,
  `PaperLib.YoungStripeDiagram.evenStepCount_def`,
  `PaperLib.YoungStripeDiagram.oddStepDiagrams_zero_left`,
  `PaperLib.YoungStripeDiagram.evenStepDiagrams_zero_left`,
  `PaperLib.YoungStripeDiagram.oddStepDiagrams_zero_right`,
  `PaperLib.YoungStripeDiagram.evenStepDiagrams_zero_right`,
  `PaperLib.YoungStripeDiagram.oddStepCount_zero_left`,
  `PaperLib.YoungStripeDiagram.evenStepCount_zero_left`,
  `PaperLib.YoungStripeDiagram.oddStepCount_zero_right`,
  `PaperLib.YoungStripeDiagram.evenStepCount_zero_right`
- `PaperLib.YoungDiagram.mem_diagramsOfSize`, `PaperLib.YoungDiagram.mem_cornerDiagrams`,
  `PaperLib.YoungDiagram.mem_oddCornerDiagrams`,
  `PaperLib.YoungDiagram.mem_evenCornerDiagrams`,
  `PaperLib.YoungDiagram.diagramsOfSize_zero_left`,
  `PaperLib.YoungDiagram.diagramsOfSize_zero_right`,
  `PaperLib.YoungDiagram.diagramsOfSize_zero_zero`,
  `PaperLib.YoungDiagram.cornerDiagrams_zero_left`,
  `PaperLib.YoungDiagram.cornerDiagrams_zero_right`,
  `PaperLib.YoungDiagram.cornerDiagrams_zero_zero_zero`,
  `PaperLib.YoungDiagram.cornerDiagrams_zero_zero_of_pos`,
  `PaperLib.YoungDiagram.oddCornerDiagrams_zero_left`,
  `PaperLib.YoungDiagram.evenCornerDiagrams_zero_left`,
  `PaperLib.YoungDiagram.oddCornerDiagrams_zero_right`,
  `PaperLib.YoungDiagram.evenCornerDiagrams_zero_right`,
  `PaperLib.YoungDiagram.oddCornerDiagrams_zero_zero`,
  `PaperLib.YoungDiagram.evenCornerDiagrams_zero_zero`

## References

* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Springer-Verlag,
  Berlin, doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry* (1997),
  London Mathematical Society Student Texts 35, Cambridge University Press, Section 1.1.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions* (2001), 2nd ed., Graduate Texts in Mathematics 203, Springer-Verlag,
  Sections 1.7, 3.10.

## Tags

Young diagram, stripe diagram, removable corner, parity, combinatorics
-/

public section

namespace PaperLib

/-- A **Young stripe diagram of size `w × h`**: a sequence of `h ≥ 1` positive integers
`1 ≤ x_0 ≤ ... ≤ x_{h - 1} = w` representing horizontal stripe lengths from top to bottom. -/
@[ext]
structure YoungStripeDiagram (w h : ℕ) where
  /-- Height positivity `h ≥ 1` ensuring the bottom stripe `x_{h - 1}` exists. -/
  height_pos : 0 < h
  /-- Stripe lengths `x_0, ..., x_{h - 1}` from top to bottom. -/
  stripe : Fin h → ℕ
  /-- Every stripe length is a positive integer. -/
  stripe_pos : ∀ i : Fin h, 1 ≤ stripe i
  /-- Stripe lengths increase weakly from top to bottom. -/
  mono : Monotone stripe
  /-- The bottom stripe has length `w`. -/
  last_eq : stripe ⟨h - 1, Nat.sub_lt height_pos zero_lt_one⟩ = w

namespace YoungStripeDiagram

/-- Decidable equality on `YoungStripeDiagram w h` induced by stripe-sequence equality. -/
instance instDecidableEq {w h : ℕ} : DecidableEq (YoungStripeDiagram w h) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.stripe = D₂.stripe) YoungStripeDiagram.ext_iff.symm

/-- Every stripe of `D : YoungStripeDiagram w h` has length at most `w`. -/
theorem stripe_le_width {w h : ℕ} (D : YoungStripeDiagram w h) (i : Fin h) : D.stripe i ≤ w := by
  have hle : i ≤ ⟨h - 1, Nat.sub_lt D.height_pos zero_lt_one⟩ := by
    change i.val ≤ h - 1
    omega
  exact (D.mono hle).trans D.last_eq.le

/-- Any `YoungStripeDiagram w h` implies `1 ≤ w`. -/
theorem width_pos {w h : ℕ} (D : YoungStripeDiagram w h) : 0 < w := by
  have h1 := D.stripe_pos ⟨h - 1, Nat.sub_lt D.height_pos zero_lt_one⟩
  rwa [D.last_eq] at h1

/-- Finiteness of `YoungStripeDiagram w h` via equivalence with monotone bounded tuples in
`Fin h → Fin (w + 1)`. -/
instance instFintype (w h : ℕ) : Fintype (YoungStripeDiagram w h) := by
  by_cases hh : 0 < h
  · exact Fintype.ofEquiv
      { f : Fin h → Fin (w + 1) //
          (∀ i : Fin h, 1 ≤ (f i : ℕ)) ∧ (∀ i j : Fin h, i ≤ j → f i ≤ f j) ∧
            (f ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩ : ℕ) = w }
      { toFun := fun f ↦
          { height_pos := hh
            stripe := fun i ↦ (f.1 i : ℕ)
            stripe_pos := f.2.1
            mono := fun _ _ hij ↦ Fin.le_def.mp (f.2.2.1 _ _ hij)
            last_eq := f.2.2.2 }
        invFun := fun D ↦
          ⟨fun i ↦ ⟨D.stripe i, Nat.lt_succ_of_le (D.stripe_le_width i)⟩,
            D.stripe_pos, fun _ _ hij ↦ Fin.mk_le_mk.mpr (D.mono hij), D.last_eq⟩
        left_inv := fun f ↦ Subtype.ext (funext fun i ↦ Fin.eta (f.1 i) (f.1 i).isLt)
        right_inv := fun _ ↦ YoungStripeDiagram.ext rfl }
  · exact ⟨∅, fun D ↦ (hh D.height_pos).elim⟩

/-- The **number of steps** of a Young stripe diagram `D` (corresponding to removable, i.e.,
inner/southeast, corners): the number of distinct stripe lengths among `x_0, ..., x_{h - 1}`. -/
def steps {w h : ℕ} (D : YoungStripeDiagram w h) : ℕ :=
  (Finset.univ.image D.stripe).card

/-- Definitional formula for `YoungStripeDiagram.steps`. -/
theorem steps_def {w h : ℕ} (D : YoungStripeDiagram w h) :
    D.steps = (Finset.univ.image D.stripe).card := by
  rfl

/-- Any `YoungStripeDiagram w h` has at least one step (`1 ≤ D.steps`). -/
theorem steps_pos {w h : ℕ} (D : YoungStripeDiagram w h) : 0 < D.steps := by
  rw [steps_def, Finset.card_pos]
  exact ⟨D.stripe ⟨0, D.height_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Finite set of Young stripe diagrams of size `w × h` with exactly `k` steps. -/
def stepDiagrams (w h k : ℕ) : Finset (YoungStripeDiagram w h) :=
  Finset.univ.filter fun D ↦ D.steps = k

/-- Membership characterization for `stepDiagrams`. -/
@[simp, grind =]
theorem mem_stepDiagrams {w h k : ℕ} {D : YoungStripeDiagram w h} :
    D ∈ stepDiagrams w h k ↔ D.steps = k := by
  simp only [stepDiagrams, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of Young stripe diagrams of size `w × h` with exactly `k` steps. -/
def stepCount (w h k : ℕ) : ℕ :=
  (stepDiagrams w h k).card

/-- Definitional formula for `stepCount`. -/
theorem stepCount_def (w h k : ℕ) : stepCount w h k = (stepDiagrams w h k).card := by
  rfl

/-- `stepDiagrams w h 0` is empty because every stripe diagram has at least one step. -/
theorem stepDiagrams_zero_steps (w h : ℕ) : stepDiagrams w h 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun D hD ↦ ?_
  rw [mem_stepDiagrams] at hD
  have hpos := D.steps_pos
  omega

/-- `stepDiagrams 0 h k` is empty for every `h` and `k`. -/
theorem stepDiagrams_zero_left (h k : ℕ) : stepDiagrams 0 h k = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D _ ↦ Nat.not_lt_zero 0 D.width_pos

/-- `stepDiagrams w 0 k` is empty for every `w` and `k`. -/
theorem stepDiagrams_zero_right (w k : ℕ) : stepDiagrams w 0 k = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D _ ↦ Nat.not_lt_zero 0 D.height_pos

/-- `stepCount w h 0 = 0` for every `w` and `h`. -/
theorem stepCount_zero_steps (w h : ℕ) : stepCount w h 0 = 0 := by
  rw [stepCount_def, stepDiagrams_zero_steps, Finset.card_empty]

/-- `stepCount 0 h k = 0` for every `h` and `k`. -/
theorem stepCount_zero_left (h k : ℕ) : stepCount 0 h k = 0 := by
  rw [stepCount_def, stepDiagrams_zero_left, Finset.card_empty]

/-- `stepCount w 0 k = 0` for every `w` and `k`. -/
theorem stepCount_zero_right (w k : ℕ) : stepCount w 0 k = 0 := by
  rw [stepCount_def, stepDiagrams_zero_right, Finset.card_empty]

/-- Finite set of Young stripe diagrams of size `w × h` with an odd number of steps. -/
def oddStepDiagrams (w h : ℕ) : Finset (YoungStripeDiagram w h) :=
  Finset.univ.filter fun D ↦ Odd D.steps

/-- Finite set of Young stripe diagrams of size `w × h` with an even number of steps. -/
def evenStepDiagrams (w h : ℕ) : Finset (YoungStripeDiagram w h) :=
  Finset.univ.filter fun D ↦ Even D.steps

/-- Membership characterization for `oddStepDiagrams`. -/
@[simp, grind =]
theorem mem_oddStepDiagrams {w h : ℕ} {D : YoungStripeDiagram w h} :
    D ∈ oddStepDiagrams w h ↔ Odd D.steps := by
  simp only [oddStepDiagrams, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `evenStepDiagrams`. -/
@[simp, grind =]
theorem mem_evenStepDiagrams {w h : ℕ} {D : YoungStripeDiagram w h} :
    D ∈ evenStepDiagrams w h ↔ Even D.steps := by
  simp only [evenStepDiagrams, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of Young stripe diagrams of size `w × h` with an odd number of steps. -/
def oddStepCount (w h : ℕ) : ℕ :=
  (oddStepDiagrams w h).card

/-- Number of Young stripe diagrams of size `w × h` with an even number of steps. -/
def evenStepCount (w h : ℕ) : ℕ :=
  (evenStepDiagrams w h).card

/-- Definitional formula for `oddStepCount`. -/
theorem oddStepCount_def (w h : ℕ) : oddStepCount w h = (oddStepDiagrams w h).card := by
  rfl

/-- Definitional formula for `evenStepCount`. -/
theorem evenStepCount_def (w h : ℕ) : evenStepCount w h = (evenStepDiagrams w h).card := by
  rfl

/-- `oddStepDiagrams 0 h` is empty for every `h`. -/
theorem oddStepDiagrams_zero_left (h : ℕ) : oddStepDiagrams 0 h = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D _ ↦ Nat.not_lt_zero 0 D.width_pos

/-- `evenStepDiagrams 0 h` is empty for every `h`. -/
theorem evenStepDiagrams_zero_left (h : ℕ) : evenStepDiagrams 0 h = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D _ ↦ Nat.not_lt_zero 0 D.width_pos

/-- `oddStepDiagrams w 0` is empty for every `w`. -/
theorem oddStepDiagrams_zero_right (w : ℕ) : oddStepDiagrams w 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D _ ↦ Nat.not_lt_zero 0 D.height_pos

/-- `evenStepDiagrams w 0` is empty for every `w`. -/
theorem evenStepDiagrams_zero_right (w : ℕ) : evenStepDiagrams w 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D _ ↦ Nat.not_lt_zero 0 D.height_pos

/-- `oddStepCount 0 h = 0` for every `h`. -/
theorem oddStepCount_zero_left (h : ℕ) : oddStepCount 0 h = 0 := by
  rw [oddStepCount_def, oddStepDiagrams_zero_left, Finset.card_empty]

/-- `evenStepCount 0 h = 0` for every `h`. -/
theorem evenStepCount_zero_left (h : ℕ) : evenStepCount 0 h = 0 := by
  rw [evenStepCount_def, evenStepDiagrams_zero_left, Finset.card_empty]

/-- `oddStepCount w 0 = 0` for every `w`. -/
theorem oddStepCount_zero_right (w : ℕ) : oddStepCount w 0 = 0 := by
  rw [oddStepCount_def, oddStepDiagrams_zero_right, Finset.card_empty]

/-- `evenStepCount w 0 = 0` for every `w`. -/
theorem evenStepCount_zero_right (w : ℕ) : evenStepCount w 0 = 0 := by
  rw [evenStepCount_def, evenStepDiagrams_zero_right, Finset.card_empty]

end YoungStripeDiagram

namespace YoungDiagram

private def isLowerSetFinset (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ s, (0 < c.1 → (c.1 - 1, c.2) ∈ s) ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ s)

private instance instDecidableIsLowerSetFinset (s : Finset (ℕ × ℕ)) :
    Decidable (isLowerSetFinset s) :=
  decidable_of_iff
    (∀ c ∈ s, (0 < c.1 → (c.1 - 1, c.2) ∈ s) ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ s))
    Iff.rfl

private theorem mem_of_add_fst {s : Finset (ℕ × ℕ)} (hs : isLowerSetFinset s) {i j : ℕ} :
    ∀ d, (i + d, j) ∈ s → (i, j) ∈ s
  | 0, hc => hc
  | d + 1, hc => mem_of_add_fst hs d ((hs (i + d + 1, j) hc).1 (Nat.succ_pos _))

private theorem mem_of_add_snd {s : Finset (ℕ × ℕ)} (hs : isLowerSetFinset s) {i j : ℕ} :
    ∀ d, (i, j + d) ∈ s → (i, j) ∈ s
  | 0, hc => hc
  | d + 1, hc => mem_of_add_snd hs d ((hs (i, j + d + 1) hc).2 (Nat.succ_pos _))

private theorem isLowerSet_iff_isLowerSetFinset {s : Finset (ℕ × ℕ)} :
    IsLowerSet (s : Set (ℕ × ℕ)) ↔ isLowerSetFinset s := by
  refine ⟨fun h c hc ↦ ⟨fun _ ↦ h (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩) hc,
    fun _ ↦ h (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩) hc⟩, ?_⟩
  rintro hs ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc
  rw [Finset.mem_coe] at hc ⊢
  have hc' : (i₁ + (i₂ - i₁), j₁ + (j₂ - j₁)) ∈ s := by
    rwa [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
  exact mem_of_add_snd hs (j₂ - j₁) (mem_of_add_fst hs (i₂ - i₁) hc')

/-- Canonical `YoungDiagram`s of width `μ.rowLen 0 = w` and height `μ.colLen 0 = h` as a finite
set. -/
def diagramsOfSize (w h : ℕ) : Finset _root_.YoungDiagram :=
  let lowerCells : Finset (Finset (ℕ × ℕ)) :=
    (Finset.range h ×ˢ Finset.range w).powerset.filter isLowerSetFinset
  (lowerCells.attach.map
    ⟨fun sub ↦
        ⟨sub.val, isLowerSet_iff_isLowerSetFinset.mpr (Finset.mem_filter.mp sub.property).2⟩,
      fun _ _ heq ↦ Subtype.ext (congrArg _root_.YoungDiagram.cells heq)⟩).filter
    fun μ ↦ μ.rowLen 0 = w ∧ μ.colLen 0 = h

/-- Membership characterization for `diagramsOfSize`. -/
@[simp, grind =]
theorem mem_diagramsOfSize {w h : ℕ} {μ : _root_.YoungDiagram} :
    μ ∈ diagramsOfSize w h ↔ μ.rowLen 0 = w ∧ μ.colLen 0 = h := by
  unfold diagramsOfSize
  rw [Finset.mem_filter]
  refine ⟨fun ⟨_, hμ⟩ ↦ hμ, fun ⟨hr, hc⟩ ↦ ⟨?_, hr, hc⟩⟩
  rw [Finset.mem_map]
  have hcells : μ.cells ∈ (Finset.range h ×ˢ Finset.range w).powerset.filter isLowerSetFinset := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun p hp ↦ ?_, isLowerSet_iff_isLowerSetFinset.mp μ.isLowerSet⟩
    rw [_root_.YoungDiagram.mem_cells] at hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hp0 : (p.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le p.2) hp
    have h0p : (0, p.2) ∈ μ := μ.up_left_mem (Nat.zero_le p.1) le_rfl hp
    exact ⟨hc ▸ _root_.YoungDiagram.mem_iff_lt_colLen.mp hp0,
      hr ▸ _root_.YoungDiagram.mem_iff_lt_rowLen.mp h0p⟩
  exact ⟨⟨μ.cells, hcells⟩, Finset.mem_attach _ _, rfl⟩

/-- Canonical `YoungDiagram`s of width `w` and height `h` having exactly `k` removable
(inner/southeast) corners `(_root_.YoungDiagram.corners μ).card`. -/
def cornerDiagrams (w h k : ℕ) : Finset _root_.YoungDiagram :=
  (diagramsOfSize w h).filter fun μ ↦ (_root_.YoungDiagram.corners μ).card = k

/-- Membership characterization for `cornerDiagrams`. -/
@[simp, grind =]
theorem mem_cornerDiagrams {w h k : ℕ} {μ : _root_.YoungDiagram} :
    μ ∈ cornerDiagrams w h k ↔
      μ ∈ diagramsOfSize w h ∧ (_root_.YoungDiagram.corners μ).card = k := by
  simp only [cornerDiagrams, Finset.mem_filter]

/-- Canonical `YoungDiagram`s of width `w` and height `h` having an odd number of removable
(inner/southeast) corners `(_root_.YoungDiagram.corners μ).card`. -/
def oddCornerDiagrams (w h : ℕ) : Finset _root_.YoungDiagram :=
  (diagramsOfSize w h).filter fun μ ↦ Odd (_root_.YoungDiagram.corners μ).card

/-- Canonical `YoungDiagram`s of width `w` and height `h` having an even number of removable
(inner/southeast) corners `(_root_.YoungDiagram.corners μ).card`. -/
def evenCornerDiagrams (w h : ℕ) : Finset _root_.YoungDiagram :=
  (diagramsOfSize w h).filter fun μ ↦ Even (_root_.YoungDiagram.corners μ).card

/-- Membership characterization for `oddCornerDiagrams`. -/
@[simp, grind =]
theorem mem_oddCornerDiagrams {w h : ℕ} {μ : _root_.YoungDiagram} :
    μ ∈ oddCornerDiagrams w h ↔
      μ ∈ diagramsOfSize w h ∧ Odd (_root_.YoungDiagram.corners μ).card := by
  simp only [oddCornerDiagrams, Finset.mem_filter]

/-- Membership characterization for `evenCornerDiagrams`. -/
@[simp, grind =]
theorem mem_evenCornerDiagrams {w h : ℕ} {μ : _root_.YoungDiagram} :
    μ ∈ evenCornerDiagrams w h ↔
      μ ∈ diagramsOfSize w h ∧ Even (_root_.YoungDiagram.corners μ).card := by
  simp only [evenCornerDiagrams, Finset.mem_filter]

/-- `diagramsOfSize 0 h = ∅` whenever `0 < h`. -/
theorem diagramsOfSize_zero_left {h : ℕ} (hh : 0 < h) : diagramsOfSize 0 h = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  rw [mem_diagramsOfSize] at hμ
  have hmem : (0, 0) ∈ μ := _root_.YoungDiagram.mem_iff_lt_colLen.mpr (hμ.2.symm ▸ hh)
  have hlt := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hmem
  omega

/-- `diagramsOfSize w 0 = ∅` whenever `0 < w`. -/
theorem diagramsOfSize_zero_right {w : ℕ} (hw : 0 < w) : diagramsOfSize w 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  rw [mem_diagramsOfSize] at hμ
  have hmem : (0, 0) ∈ μ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr (hμ.1.symm ▸ hw)
  have hlt := _root_.YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- `diagramsOfSize 0 0 = {⊥}`. -/
theorem diagramsOfSize_zero_zero : diagramsOfSize 0 0 = {⊥} := by
  ext μ
  rw [mem_diagramsOfSize, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hc⟩
    ext ⟨i, j⟩
    refine ⟨fun hmem ↦ ?_, fun hbot ↦ (_root_.YoungDiagram.notMem_bot _ hbot).elim⟩
    have hlt := _root_.YoungDiagram.lt_colLen_zero_of_mem hmem
    omega
  · rintro rfl
    exact ⟨_root_.YoungDiagram.rowLen_bot 0, _root_.YoungDiagram.colLen_bot 0⟩

private lemma card_corners_bot : (_root_.YoungDiagram.corners (⊥ : _root_.YoungDiagram)).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.subset_empty.mp (_root_.YoungDiagram.corners_subset_cells ⊥))

/-- `oddCornerDiagrams 0 h = ∅` for every `h`. -/
theorem oddCornerDiagrams_zero_left (h : ℕ) : oddCornerDiagrams 0 h = ∅ := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
    rw [mem_oddCornerDiagrams, diagramsOfSize_zero_zero, Finset.mem_singleton] at hμ
    rcases hμ with ⟨rfl, hodd⟩
    rw [card_corners_bot] at hodd
    exact Nat.not_odd_zero hodd
  · refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
    rw [mem_oddCornerDiagrams, diagramsOfSize_zero_left hh] at hμ
    exact Finset.notMem_empty μ hμ.1

/-- `evenCornerDiagrams 0 h = ∅` whenever `0 < h`. -/
theorem evenCornerDiagrams_zero_left {h : ℕ} (hh : 0 < h) :
    evenCornerDiagrams 0 h = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  rw [mem_evenCornerDiagrams, diagramsOfSize_zero_left hh] at hμ
  exact Finset.notMem_empty μ hμ.1

/-- `oddCornerDiagrams w 0 = ∅` for every `w`. -/
theorem oddCornerDiagrams_zero_right (w : ℕ) : oddCornerDiagrams w 0 = ∅ := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact oddCornerDiagrams_zero_left 0
  · refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
    rw [mem_oddCornerDiagrams, diagramsOfSize_zero_right hw] at hμ
    exact Finset.notMem_empty μ hμ.1

/-- `evenCornerDiagrams w 0 = ∅` whenever `0 < w`. -/
theorem evenCornerDiagrams_zero_right {w : ℕ} (hw : 0 < w) :
    evenCornerDiagrams w 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  rw [mem_evenCornerDiagrams, diagramsOfSize_zero_right hw] at hμ
  exact Finset.notMem_empty μ hμ.1

/-- `oddCornerDiagrams 0 0 = ∅`. -/
theorem oddCornerDiagrams_zero_zero : oddCornerDiagrams 0 0 = ∅ :=
  oddCornerDiagrams_zero_left 0

/-- `evenCornerDiagrams 0 0 = {⊥}`. -/
theorem evenCornerDiagrams_zero_zero : evenCornerDiagrams 0 0 = {⊥} := by
  ext μ
  rw [mem_evenCornerDiagrams, diagramsOfSize_zero_zero, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  rw [card_corners_bot]
  exact Even.zero

end YoungDiagram

section Examples

-- Non-degeneracy witnesses: both step-parity classes are inhabited in size `2 × 3`, and both
-- outer-corner parity classes are inhabited among canonical `YoungDiagram`s of size `2 × 2`.
private def twoStepStripe : YoungStripeDiagram 2 3 where
  height_pos := by decide
  stripe
    | 0 => 1
    | 1 => 2
    | 2 => 2
  stripe_pos
    | 0 => by decide
    | 1 => by decide
    | 2 => by decide
  mono := Fin.monotone_iff_le_succ.mpr (by decide)
  last_eq := rfl

private def oneStepStripe : YoungStripeDiagram 2 3 where
  height_pos := by decide
  stripe _ := 2
  stripe_pos _ := by decide
  mono _ _ _ := le_rfl
  last_eq := rfl

example :
    twoStepStripe ∈ YoungStripeDiagram.evenStepDiagrams 2 3 ∧
      oneStepStripe ∈ YoungStripeDiagram.oddStepDiagrams 2 3 ∧
      0 < YoungStripeDiagram.evenStepCount 2 3 ∧
      0 < YoungStripeDiagram.oddStepCount 2 3 := by
  have heven_img : Finset.univ.image twoStepStripe.stripe = {1, 2} := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    change (1 = n ∨ 2 = n ∨ 2 = n) ↔ n = 1 ∨ n = 2
    omega
  have hodd_img : Finset.univ.image oneStepStripe.stripe = {2} := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  have heven_steps : twoStepStripe.steps = 2 := by
    rw [YoungStripeDiagram.steps_def, heven_img]
    decide
  have hodd_steps : oneStepStripe.steps = 1 := by
    rw [YoungStripeDiagram.steps_def, hodd_img]
    decide
  have heven : twoStepStripe ∈ YoungStripeDiagram.evenStepDiagrams 2 3 :=
    YoungStripeDiagram.mem_evenStepDiagrams.mpr (by rw [heven_steps]; exact even_two)
  have hodd : oneStepStripe ∈ YoungStripeDiagram.oddStepDiagrams 2 3 :=
    YoungStripeDiagram.mem_oddStepDiagrams.mpr (by rw [hodd_steps]; exact odd_one)
  refine ⟨heven, hodd, ?_, ?_⟩
  · rw [YoungStripeDiagram.evenStepCount_def]
    exact Finset.card_pos.mpr ⟨_, heven⟩
  · rw [YoungStripeDiagram.oddStepCount_def]
    exact Finset.card_pos.mpr ⟨_, hodd⟩

example :
    _root_.YoungDiagram.ofRowLens [2, 1] (by decide) ∈ YoungDiagram.evenCornerDiagrams 2 2 ∧
      _root_.YoungDiagram.ofRowLens [2, 2] (by decide) ∈ YoungDiagram.oddCornerDiagrams 2 2 := by
  let μ21 : _root_.YoungDiagram := _root_.YoungDiagram.ofRowLens [2, 1] (by decide)
  let μ22 : _root_.YoungDiagram := _root_.YoungDiagram.ofRowLens [2, 2] (by decide)
  have hμ21_row0 : μ21.rowLen 0 = 2 :=
    _root_.YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
  have hμ21_col0 : μ21.colLen 0 = 2 := by
    rw [← _root_.YoungDiagram.length_rowLens,
      _root_.YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  have hμ22_row0 : μ22.rowLen 0 = 2 :=
    _root_.YoungDiagram.rowLen_ofRowLens (w := [2, 2]) (hw := by decide) ⟨0, by decide⟩
  have hμ22_col0 : μ22.colLen 0 = 2 := by
    rw [← _root_.YoungDiagram.length_rowLens,
      _root_.YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  have hμ21_corners : _root_.YoungDiagram.corners μ21 = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [_root_.YoungDiagram.mem_corners, _root_.YoungDiagram.isCorner_def,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hr, hb⟩
      rw [show μ21 = _root_.YoungDiagram.ofRowLens [2, 1] (by decide) from rfl,
        _root_.YoungDiagram.mem_ofRowLens] at hij hr hb
      rcases hij with ⟨hi, hj⟩
      rcases i with _ | _ | i
      · have hright : ¬ (0 < 2 ∧ j + 1 < [2, 1][0]) := fun h ↦ hr ⟨h.1, h.2⟩
        change j < 2 at hj
        change ¬ (0 < 2 ∧ j + 1 < 2) at hright
        omega
      · change j < 1 at hj
        omega
      · change i + 2 < 2 at hi
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [μ21, _root_.YoungDiagram.mem_ofRowLens]
  have hμ22_corners : _root_.YoungDiagram.corners μ22 = {(1, 1)} := by
    ext ⟨i, j⟩
    simp only [_root_.YoungDiagram.mem_corners, _root_.YoungDiagram.isCorner_def,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hr, hb⟩
      rw [show μ22 = _root_.YoungDiagram.ofRowLens [2, 2] (by decide) from rfl,
        _root_.YoungDiagram.mem_ofRowLens] at hij hr hb
      rcases hij with ⟨hi, hj⟩
      rcases i with _ | _ | i
      · have hbelow : ¬ (1 < 2 ∧ j < [2, 2][1]) := fun h ↦ hb ⟨h.1, h.2⟩
        change j < 2 at hj
        change ¬ (1 < 2 ∧ j < 2) at hbelow
        omega
      · have hright : ¬ (1 < 2 ∧ j + 1 < [2, 2][1]) := fun h ↦ hr ⟨h.1, h.2⟩
        change j < 2 at hj
        change ¬ (1 < 2 ∧ j + 1 < 2) at hright
        omega
      · change i + 2 < 2 at hi
        omega
    · rintro ⟨rfl, rfl⟩
      simp [μ22, _root_.YoungDiagram.mem_ofRowLens]
  have h21_card : (_root_.YoungDiagram.corners μ21).card = 2 := by
    rw [hμ21_corners]
    decide
  have h22_card : (_root_.YoungDiagram.corners μ22).card = 1 := by
    rw [hμ22_corners]
    decide
  exact ⟨YoungDiagram.mem_evenCornerDiagrams.mpr
      ⟨YoungDiagram.mem_diagramsOfSize.mpr ⟨hμ21_row0, hμ21_col0⟩,
        by rw [h21_card]; exact even_two⟩,
    YoungDiagram.mem_oddCornerDiagrams.mpr
      ⟨YoungDiagram.mem_diagramsOfSize.mpr ⟨hμ22_row0, hμ22_col0⟩,
        by rw [h22_card]; exact odd_one⟩⟩

end Examples

end PaperLib
