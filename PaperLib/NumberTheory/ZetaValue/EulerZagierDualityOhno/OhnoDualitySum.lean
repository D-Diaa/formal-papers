module

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra
import PaperLib.NumberTheory.MultipleZeta.EulerSum
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Multiple Zeta Iterated Integrals, Kontsevich Duality, Ohno's Relation, and Sum Theorem

Develops three foundational results for Euler–Zagier multiple zeta values on
`MultipleZeta.multipleZeta` and `MultipleZeta.HoffmanLetter` under standard Lean axioms:
(1) Kontsevich iterated-integral representation and `t ↦ 1 - t` duality `ζ(k) = ζ(k*)`;
(2) Seki–Yamamoto connected-sum proof of Ohno's relation and the Granville–Zagier sum theorem;
(3) Zagier's `ζ(2, …, 2) = π^{2n}/(2n+1)!`, adjacent-depth recurrence, and `sin(π q)/(π q)`
generating function.

## Main definitions

* `PaperLib.NumberTheory.OhnoKummerPocklington.IsAdmissibleIndex`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.IsAdmissibleKontsevichWord`: admissibility
  predicates for index tuples and Hoffman words.
* `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichWordOfIndex`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichIndexOfWord`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichDualWord`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichDualIndex`: encoding/decoding between
  index tuples and Hoffman words and the Kontsevich duality involution.
* `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichSimplex`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichForm`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichIntegral`: the open descending simplex,
  Kontsevich differential form density, and Kontsevich iterated integral.
* `PaperLib.NumberTheory.OhnoKummerPocklington.shiftIndex`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.shiftCompositions`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.admissibleIndicesOfWeightDepth`: entrywise shifts,
  weak compositions, and finite sets of admissible indices of fixed weight and depth.

## Main results

* `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichIntegral_dualWord`: `t ↦ 1 - t`
  change-of-variables duality `I(w*) = I(w)` for all Hoffman words.
* `PaperLib.NumberTheory.OhnoKummerPocklington.kontsevichIntegral_wordOfIndex`: Kontsevich
  iterated-integral representation `I(W(k)) = ζ(k)` for admissible indices.
* `PaperLib.NumberTheory.OhnoKummerPocklington.mzvKontsevichWord_tToOneMinusT_dualityEq`:
  Kontsevich duality `ζ(k) = ζ(k*)` and specializations (`ζ(2, 1) = ζ(3)`,
  `ζ(2, 1, …, 1) = ζ(n + 2)`).
* `PaperLib.NumberTheory.OhnoKummerPocklington.ohnoRelation_multipleZeta`: Ohno's generalized
  duality relation proved via the Seki–Yamamoto connected-sum transport method.
* `PaperLib.NumberTheory.OhnoKummerPocklington.granvilleZagier_mzvFixedWeightDepth_sumEqZeta`:
  the Granville–Zagier fixed-weight, fixed-depth sum theorem.
* `PaperLib.NumberTheory.OhnoKummerPocklington.zagierZetaTwoTwoN_generatingFunction`,
  `PaperLib.NumberTheory.OhnoKummerPocklington.zagierZetaTwoTwoN_rationalPiPow_recurrence`:
  generating function and exact evaluation/recurrence for `ζ(2, …, 2)`.

## References

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer, 1990,
  `doi:10.1007/978-1-4612-0999-7`.
* D. Zagier, *Values of Zeta Functions and Their Applications*, in *First European Congress of
  Mathematics, Vol. II*, Birkhäuser, 1994, pp. 497–512, `doi:10.1007/978-3-0348-9112-7_23`.
* M. E. Hoffman, *The Algebra of Multiple Harmonic Series*, Journal of Algebra 194(2), 1997,
  pp. 477–495, `doi:10.1006/jabr.1997.7127`.
* Y. Ohno, *A Generalization of the Duality and Sum Formulas on the Multiple Zeta Values*,
  Journal of Number Theory 74(1), 1999, pp. 39–43, `doi:10.1006/jnth.1998.2314`.
* J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, World
  Scientific, 2015, `doi:10.1142/9634`.
* S. Seki and S. Yamamoto, *A new proof of the duality of multiple zeta values and its
  generalizations*, International Journal of Number Theory 15(6), 2019, pp. 1261–1265,
  `doi:10.1142/s1793042119500702`.
-/

open MeasureTheory Set Filter Topology MultipleZeta
open scoped ENNReal BigOperators

namespace PaperLib.NumberTheory.OhnoKummerPocklington

public section

/-! ### Part 1: Admissible Indices, Kontsevich Words, and Duality Combinatorics -/

/-- An index tuple `k : List ℕ` is admissible when every entry is at least `1` and, if nonempty,
its leading entry is at least `2` (matching `MultipleZeta.multipleZeta`'s `StrictAnti` order). -/
def IsAdmissibleIndex (k : List ℕ) : Prop :=
  (∀ c ∈ k, 1 ≤ c) ∧ ∀ hne : k ≠ [], 2 ≤ k.head hne
theorem isAdmissibleIndex_def (k : List ℕ) :
    IsAdmissibleIndex k ↔ (∀ c ∈ k, 1 ≤ c) ∧ ∀ hne : k ≠ [], 2 ≤ k.head hne := Iff.rfl
@[simp] theorem isAdmissibleIndex_nil : IsAdmissibleIndex [] := ⟨by simp, by simp⟩
@[simp] theorem isAdmissibleIndex_cons (c : ℕ) (ks : List ℕ) :
    IsAdmissibleIndex (c :: ks) ↔ 2 ≤ c ∧ ∀ d ∈ ks, 1 ≤ d := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 (List.cons_ne_nil c ks), fun d hd ↦ h1 d (List.mem_cons_of_mem c hd)⟩,
    fun ⟨hc, hks⟩ ↦ ⟨fun d hd ↦ ?_, fun _ ↦ hc⟩⟩
  rcases List.mem_cons.mp hd with rfl | hd' <;> [omega; exact hks d hd']
theorem isAdmissibleIndex_two_one : IsAdmissibleIndex [2, 1] := by simp
theorem not_isAdmissibleIndex_one_two : ¬ IsAdmissibleIndex [1, 2] := by simp
theorem not_isAdmissibleIndex_zero : ¬ IsAdmissibleIndex [0] := by simp

/-- A word in `{.x, .y}` is Kontsevich-admissible when empty or starting with `.x` and ending
with `.y`. -/
def IsAdmissibleKontsevichWord (w : List HoffmanLetter) : Prop :=
  w = [] ∨ (w.head? = some .x ∧ w.getLast? = some .y)
theorem isAdmissibleKontsevichWord_def (w : List HoffmanLetter) :
    IsAdmissibleKontsevichWord w ↔ w = [] ∨ (w.head? = some .x ∧ w.getLast? = some .y) := Iff.rfl
@[simp] theorem isAdmissibleKontsevichWord_nil : IsAdmissibleKontsevichWord [] := Or.inl rfl
theorem isAdmissibleKontsevichWord_xy : IsAdmissibleKontsevichWord [.x, .y] := Or.inr ⟨rfl, rfl⟩
theorem not_isAdmissibleKontsevichWord_yx : ¬ IsAdmissibleKontsevichWord [.y, .x] := by
  simp [IsAdmissibleKontsevichWord]
theorem not_isAdmissibleKontsevichWord_x : ¬ IsAdmissibleKontsevichWord [.x] := by
  simp [IsAdmissibleKontsevichWord]

/-- Encode an index tuple `k` into its Kontsevich word: each entry `c` becomes `c - 1` copies of
`.x` followed by `.y`. -/
def kontsevichWordOfIndex (k : List ℕ) : List HoffmanLetter :=
  (k.map fun c ↦ List.replicate (c - 1) .x ++ [.y]).flatten
theorem kontsevichWordOfIndex_def (k : List ℕ) :
    kontsevichWordOfIndex k = (k.map fun c ↦ List.replicate (c - 1) .x ++ [.y]).flatten := by rfl
@[simp] theorem kontsevichWordOfIndex_nil : kontsevichWordOfIndex [] = [] := by rfl
@[simp] theorem kontsevichWordOfIndex_cons (c : ℕ) (ks : List ℕ) :
    kontsevichWordOfIndex (c :: ks) =
      List.replicate (c - 1) .x ++ [.y] ++ kontsevichWordOfIndex ks := by
  simp [kontsevichWordOfIndex]
theorem kontsevichWordOfIndex_length {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    (kontsevichWordOfIndex k).length = k.sum := by
  induction k with
  | nil => simp
  | cons c ks ih =>
    have hc : 1 ≤ c := hk c List.mem_cons_self
    simp [ih fun d hd ↦ hk d (List.mem_cons_of_mem c hd)]; omega
private lemma kontsevichWordOfIndex_getLast? (k : List ℕ) :
    kontsevichWordOfIndex k = [] ∨ (kontsevichWordOfIndex k).getLast? = some .y := by
  induction k with
  | nil => exact Or.inl rfl
  | cons c ks ih =>
    right; rw [kontsevichWordOfIndex_cons]
    rcases ih with hnil | hlast
    · simp [hnil]
    · rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by simp [h] at hlast)]; exact hlast
theorem isAdmissibleKontsevichWord_wordOfIndex {k : List ℕ} (hk : IsAdmissibleIndex k) :
    IsAdmissibleKontsevichWord (kontsevichWordOfIndex k) := by
  cases k with
  | nil => exact isAdmissibleKontsevichWord_nil
  | cons c ks =>
    rw [isAdmissibleIndex_cons] at hk; right; refine ⟨?_, ?_⟩
    · rw [kontsevichWordOfIndex_cons, show c - 1 = (c - 2) + 1 by omega, List.replicate_succ]; simp
    · rcases kontsevichWordOfIndex_getLast? (c :: ks) with hnil | hlast
      · have hlen := congrArg List.length hnil; simp [kontsevichWordOfIndex_cons] at hlen
      · exact hlast
private def swapHoffmanLetter : HoffmanLetter → HoffmanLetter | .x => .y | .y => .x

/-- Kontsevich duality involution on words: reverse the word and swap `.x ↔ .y`. -/
def kontsevichDualWord (w : List HoffmanLetter) : List HoffmanLetter :=
  w.reverse.map (fun l ↦ match l with | .x => .y | .y => .x)
theorem kontsevichDualWord_def (w : List HoffmanLetter) :
    kontsevichDualWord w = w.reverse.map (fun l ↦ match l with | .x => .y | .y => .x) := by rfl
@[simp] theorem kontsevichDualWord_nil : kontsevichDualWord [] = [] := by rfl
theorem kontsevichDualWord_cons (l : HoffmanLetter) (w : List HoffmanLetter) :
    kontsevichDualWord (l :: w) =
      kontsevichDualWord w ++ [match l with | .x => .y | .y => .x] := by
  cases l <;> simp [kontsevichDualWord]
@[simp] theorem kontsevichDualWord_length (w : List HoffmanLetter) :
    (kontsevichDualWord w).length = w.length := by simp [kontsevichDualWord]
@[simp] theorem kontsevichDualWord_involutive (w : List HoffmanLetter) :
    kontsevichDualWord (kontsevichDualWord w) = w := by
  simp only [kontsevichDualWord, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun l _ ↦ by cases l <;> rfl
theorem isAdmissibleKontsevichWord_dualWord {w : List HoffmanLetter}
    (hw : IsAdmissibleKontsevichWord w) : IsAdmissibleKontsevichWord (kontsevichDualWord w) := by
  rcases hw with rfl | ⟨hhead, hlast⟩
  · exact isAdmissibleKontsevichWord_nil
  · exact Or.inr ⟨by simp [kontsevichDualWord, List.head?_reverse, hlast],
      by simp [kontsevichDualWord, List.getLast?_reverse, hhead]⟩
private def kontsevichIndexOfWordAux (acc : ℕ) : List HoffmanLetter → List ℕ
  | [] => []
  | .x :: ws => kontsevichIndexOfWordAux (acc + 1) ws
  | .y :: ws => (acc + 1) :: kontsevichIndexOfWordAux 0 ws

/-- Decode a Kontsevich word back into an index tuple by counting runs of `.x` terminated by
`.y`. -/
def kontsevichIndexOfWord (w : List HoffmanLetter) : List ℕ := kontsevichIndexOfWordAux 0 w
@[simp] theorem kontsevichIndexOfWord_nil : kontsevichIndexOfWord [] = [] := by rfl

private lemma kontsevichIndexOfWordAux_replicate_x (a b : ℕ) (ws : List HoffmanLetter) :
    kontsevichIndexOfWordAux a (List.replicate b .x ++ .y :: ws) =
      (a + b + 1) :: kontsevichIndexOfWordAux 0 ws := by
  induction b generalizing a with
  | zero => simp [kontsevichIndexOfWordAux]
  | succ b ih =>
    simp only [List.replicate_succ, List.cons_append, kontsevichIndexOfWordAux]
    rw [ih (a + 1)]; congr 1; omega
theorem kontsevichIndexOfWord_replicate_x_cons_y (b : ℕ) (ws : List HoffmanLetter) :
    kontsevichIndexOfWord (List.replicate b .x ++ .y :: ws) =
      (b + 1) :: kontsevichIndexOfWord ws := by
  simpa [kontsevichIndexOfWord] using kontsevichIndexOfWordAux_replicate_x 0 b ws
theorem kontsevichIndexOfWord_wordOfIndex {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    kontsevichIndexOfWord (kontsevichWordOfIndex k) = k := by
  induction k with
  | nil => exact kontsevichIndexOfWord_nil
  | cons c ks ih =>
    have hc : 1 ≤ c := hk c List.mem_cons_self
    rw [kontsevichWordOfIndex_cons, List.append_assoc, List.singleton_append,
      kontsevichIndexOfWord_replicate_x_cons_y, show c - 1 + 1 = c by omega]
    exact congrArg (c :: ·) (ih fun d hd ↦ hk d (List.mem_cons_of_mem c hd))
private lemma kontsevichIndexOfWordAux_props {acc : ℕ} {w : List HoffmanLetter}
    (hlast : w.getLast? = some .y) :
    kontsevichWordOfIndex (kontsevichIndexOfWordAux acc w) = List.replicate acc .x ++ w ∧
    (∀ c ∈ kontsevichIndexOfWordAux acc w, 1 ≤ c) ∧
    ∃ c cs, kontsevichIndexOfWordAux acc w = c :: cs ∧ acc + 1 ≤ c := by
  induction w generalizing acc with
  | nil => simp at hlast
  | cons l ws ih =>
    cases l with
    | y =>
      refine ⟨?_, ?_, acc + 1, kontsevichIndexOfWordAux 0 ws, rfl, le_rfl⟩
      · simp only [kontsevichIndexOfWordAux, kontsevichWordOfIndex_cons, Nat.add_sub_cancel]
        cases ws with
        | nil => simp [kontsevichIndexOfWordAux]
        | cons _ _ =>
          simp only [List.getLast?_cons_cons] at hlast; rw [(ih hlast (acc := 0)).1]; simp
      · intro c hc; simp only [kontsevichIndexOfWordAux, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · omega
        · cases ws with
          | nil => simp [kontsevichIndexOfWordAux] at hc'
          | cons _ _ =>
            simp only [List.getLast?_cons_cons] at hlast; exact (ih hlast (acc := 0)).2.1 c hc'
    | x =>
      cases ws with
      | nil => simp at hlast
      | cons _ _ =>
        simp only [List.getLast?_cons_cons] at hlast
        obtain ⟨hw, hpos, c, cs, heq, hle⟩ := ih hlast (acc := acc + 1)
        refine ⟨?_, hpos, c, cs, heq, by omega⟩
        simp only [kontsevichIndexOfWordAux]; rw [hw, List.replicate_succ', List.append_assoc]; rfl
theorem kontsevichWordOfIndex_indexOfWord {w : List HoffmanLetter}
    (hw : IsAdmissibleKontsevichWord w) : kontsevichWordOfIndex (kontsevichIndexOfWord w) = w := by
  rcases hw with rfl | ⟨_, hlast⟩
  · rfl
  · simpa [kontsevichIndexOfWord] using (kontsevichIndexOfWordAux_props (acc := 0) hlast).1
theorem isAdmissibleIndex_indexOfWord {w : List HoffmanLetter}
    (hw : IsAdmissibleKontsevichWord w) : IsAdmissibleIndex (kontsevichIndexOfWord w) := by
  rcases hw with rfl | ⟨hhead, hlast⟩
  · exact isAdmissibleIndex_nil
  · cases w with
    | nil => simp at hhead
    | cons _ ws =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases ws with
      | nil => simp at hlast
      | cons _ _ =>
        simp only [List.getLast?_cons_cons] at hlast
        obtain ⟨_, hpos, c, cs, heq, hle⟩ := kontsevichIndexOfWordAux_props (acc := 1) hlast
        unfold kontsevichIndexOfWord; rw [kontsevichIndexOfWordAux, heq]
        exact (isAdmissibleIndex_cons c cs).mpr
          ⟨by omega, fun d hd ↦ hpos d (by rw [heq]; exact List.mem_cons_of_mem c hd)⟩

/-- Kontsevich dual index of an index tuple `k`. -/
def kontsevichDualIndex (k : List ℕ) : List ℕ :=
  kontsevichIndexOfWord (kontsevichDualWord (kontsevichWordOfIndex k))
theorem kontsevichDualIndex_def (k : List ℕ) :
    kontsevichDualIndex k =
      kontsevichIndexOfWord (kontsevichDualWord (kontsevichWordOfIndex k)) := by rfl
@[simp] theorem kontsevichDualIndex_nil : kontsevichDualIndex [] = [] := by rfl
theorem kontsevichWordOfIndex_dualIndex {k : List ℕ} (hk : IsAdmissibleIndex k) :
    kontsevichWordOfIndex (kontsevichDualIndex k) =
      kontsevichDualWord (kontsevichWordOfIndex k) :=
  kontsevichWordOfIndex_indexOfWord
    (isAdmissibleKontsevichWord_dualWord (isAdmissibleKontsevichWord_wordOfIndex hk))
theorem isAdmissibleIndex_dualIndex {k : List ℕ} (hk : IsAdmissibleIndex k) :
    IsAdmissibleIndex (kontsevichDualIndex k) :=
  isAdmissibleIndex_indexOfWord
    (isAdmissibleKontsevichWord_dualWord (isAdmissibleKontsevichWord_wordOfIndex hk))
theorem kontsevichDualIndex_involutive {k : List ℕ} (hk : IsAdmissibleIndex k) :
    kontsevichDualIndex (kontsevichDualIndex k) = k := by
  rw [kontsevichDualIndex_def, kontsevichWordOfIndex_dualIndex hk, kontsevichDualWord_involutive]
  exact kontsevichIndexOfWord_wordOfIndex hk.1
theorem kontsevichDualIndex_sum {k : List ℕ} (hk : IsAdmissibleIndex k) :
    (kontsevichDualIndex k).sum = k.sum := by
  rw [← kontsevichWordOfIndex_length (isAdmissibleIndex_dualIndex hk).1,
    kontsevichWordOfIndex_dualIndex hk, kontsevichDualWord_length,
    kontsevichWordOfIndex_length hk.1]
theorem kontsevichDualIndex_two_one : kontsevichDualIndex [2, 1] = [3] := by decide
theorem kontsevichDualIndex_two_cons_replicate_one (n : ℕ) :
    kontsevichDualIndex (2 :: List.replicate n 1) = [n + 2] := by
  have hrep : kontsevichWordOfIndex (List.replicate n 1) = List.replicate n .y := by
    induction n with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]
  have hw : kontsevichWordOfIndex (2 :: List.replicate n 1) = .x :: List.replicate (n + 1) .y := by
    rw [kontsevichWordOfIndex_cons, hrep]; simp [List.replicate_succ]
  have hdw : kontsevichDualWord (.x :: List.replicate (n + 1) .y) =
      List.replicate (n + 1) .x ++ [.y] := by
    rw [kontsevichDualWord_cons]; simp [kontsevichDualWord]
  rw [kontsevichDualIndex_def, hw, hdw, kontsevichIndexOfWord_replicate_x_cons_y,
    kontsevichIndexOfWord_nil]

/-! ### Part 2: Kontsevich Open Simplex, Differential Forms, and `t ↦ 1 - t` Duality -/

/-- The open descending `m`-simplex `{t : Fin m → ℝ | 1 > t 0 > t 1 > … > t (m - 1) > 0}`. -/
def kontsevichSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {t | (∀ i, t i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictAnti t}
theorem kontsevichSimplex_def (m : ℕ) :
    kontsevichSimplex m = {t | (∀ i, t i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictAnti t} := by rfl
theorem mem_kontsevichSimplex_iff {m : ℕ} {t : Fin m → ℝ} :
    t ∈ kontsevichSimplex m ↔ (∀ i, t i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictAnti t := Iff.rfl
theorem half_mem_kontsevichSimplex_one : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ kontsevichSimplex 1 :=
  ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ hij ↦ by omega⟩
theorem zero_notMem_kontsevichSimplex_one : (fun _ : Fin 1 ↦ (0 : ℝ)) ∉ kontsevichSimplex 1 :=
  fun h ↦ by have h0 := (h.1 0).1; norm_num at h0

private def subSimplex (s : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {t | (∀ i, t i ∈ Set.Ioo (0 : ℝ) s) ∧ StrictAnti t}
private lemma measurableSet_subSimplex (s : ℝ) (m : ℕ) : MeasurableSet (subSimplex s m) := by
  have heq : subSimplex s m = (⋂ i : Fin m, (fun t : Fin m → ℝ ↦ t i) ⁻¹' Set.Ioo 0 s) ∩
      (⋂ p : {p : Fin m × Fin m // p.1 < p.2}, {t : Fin m → ℝ | t p.1.2 < t p.1.1}) := by
    ext t; simp [subSimplex, StrictAnti]
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun p ↦
      measurableSet_lt (measurable_pi_apply p.1.2) (measurable_pi_apply p.1.1))
theorem measurableSet_kontsevichSimplex (m : ℕ) : MeasurableSet (kontsevichSimplex m) :=
  measurableSet_subSimplex 1 m

/-- The Kontsevich 1-form density: `1 / t` for `.x` and `1 / (1 - t)` for `.y`. -/
noncomputable def kontsevichForm (l : HoffmanLetter) (t : ℝ) : ℝ :=
  match l with | .x => 1 / t | .y => 1 / (1 - t)
theorem kontsevichForm_def (l : HoffmanLetter) (t : ℝ) :
    kontsevichForm l t = match l with | .x => 1 / t | .y => 1 / (1 - t) := by rfl
@[simp] theorem kontsevichForm_x (t : ℝ) : kontsevichForm .x t = 1 / t := by rfl
@[simp] theorem kontsevichForm_y (t : ℝ) : kontsevichForm .y t = 1 / (1 - t) := by rfl
theorem kontsevichForm_pos (l : HoffmanLetter) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < kontsevichForm l t := by
  cases l <;> [exact one_div_pos.mpr ht.1; exact one_div_pos.mpr (sub_pos.mpr ht.2)]

/-- The Kontsevich iterated integral of a word `w` over the open descending simplex. -/
noncomputable def kontsevichIntegral (w : List HoffmanLetter) : ℝ :=
  ∫ t in kontsevichSimplex w.length, ∏ i : Fin w.length, kontsevichForm w[i] (t i)
theorem kontsevichIntegral_def (w : List HoffmanLetter) :
    kontsevichIntegral w =
      ∫ t in kontsevichSimplex w.length, ∏ i : Fin w.length, kontsevichForm w[i] (t i) := by rfl
@[simp] theorem kontsevichIntegral_nil : kontsevichIntegral [] = 1 := by
  have hsim : kontsevichSimplex 0 = Set.univ := by ext t; simp [kontsevichSimplex, StrictAnti]
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ =
      1; rw [Measure.pi_univ]; simp
  simp [kontsevichIntegral, hsim, Measure.real, hvol]
private lemma kontsevichForm_swap (l : HoffmanLetter) (u : ℝ) :
    kontsevichForm (swapHoffmanLetter l) (1 - u) = kontsevichForm l u := by
  cases l <;> simp [swapHoffmanLetter, kontsevichForm]

/-- Kontsevich `t ↦ 1 - t` duality holds for every word `w` in `{.x, .y}`. -/
theorem kontsevichIntegral_dualWord (w : List HoffmanLetter) :
    kontsevichIntegral (kontsevichDualWord w) = kontsevichIntegral w := by
  rw [kontsevichIntegral_def, kontsevichIntegral_def]
  have hlen : (kontsevichDualWord w).length = w.length := kontsevichDualWord_length w
  let e : Fin w.length ≃ Fin (kontsevichDualWord w).length := Fin.revPerm.trans (finCongr hlen.symm)
  let φ : (Fin w.length → ℝ) ≃ᵐ (Fin (kontsevichDualWord w).length → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).trans (MeasurableEquiv.subLeft (fun _ ↦ (1 : ℝ)))
  have hφ : ∀ t j, φ t j = 1 - t (e.symm j) := fun t j ↦ by
    change (1 : ℝ) - Equiv.piCongrLeft (fun _ ↦ ℝ) e t j = 1 - t (e.symm j)
    rw [show Equiv.piCongrLeft (fun _ ↦ ℝ) e t j = t (e.symm j) by
      simpa using Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e t (e.symm j)]
  have hmp_full : MeasurePreserving φ volume volume :=
    (Measure.measurePreserving_sub_left volume (fun _ ↦ (1 : ℝ))).comp
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e)
  have hpre : φ ⁻¹' kontsevichSimplex (kontsevichDualWord w).length =
      kontsevichSimplex w.length := by
    ext t; simp only [Set.mem_preimage, mem_kontsevichSimplex_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨hm, ha⟩; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hi := hm (e i); rw [hφ, Equiv.symm_apply_apply] at hi
        exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
      · have hlt := ha (show e j < e i from Fin.rev_lt_rev.mpr hij)
        rw [hφ, hφ, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt; linarith
    · rintro ⟨hm, ha⟩; refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
      · rw [hφ]; have hi := hm (e.symm j); exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
      · rw [hφ, hφ]; linarith [ha (show e.symm j < e.symm i from Fin.rev_lt_rev.mpr hij)]
  have hmp : MeasurePreserving φ (volume.restrict (kontsevichSimplex w.length))
      (volume.restrict (kontsevichSimplex (kontsevichDualWord w).length)) := by
    simpa [hpre] using hmp_full.restrict_preimage
      (measurableSet_kontsevichSimplex (kontsevichDualWord w).length)
  rw [← hmp.integral_comp']
  refine setIntegral_congr_fun (measurableSet_kontsevichSimplex w.length) fun t _ ↦
    Fintype.prod_equiv e.symm _ _ fun j ↦ ?_
  rw [hφ]
  have hj : j.1 < w.reverse.length := by rw [List.length_reverse, ← hlen]; exact j.2
  have hget : (kontsevichDualWord w)[j] = swapHoffmanLetter w[e.symm j] := by
    change (kontsevichDualWord w)[j.1] = _
    rw [show (kontsevichDualWord w)[j.1] = swapHoffmanLetter (w.reverse[j.1]'hj) by
      unfold kontsevichDualWord; rw [List.getElem_map]; rfl, List.getElem_reverse]; congr 1
    exact congrArg (fun n : Fin w.length ↦ w[n]) (Fin.ext (a := ⟨w.length - 1 - j.1, by omega⟩)
      (b := e.symm j) (by simp only [e, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
        Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]; omega))
  rw [hget, kontsevichForm_swap]

/-! ### Part 3: Seki–Yamamoto Connected Sums, Word Weights, and `ENNReal` Iterated Integrals -/

private lemma tsum_tsum_add_one_add (F : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' a : ℕ, F n (n + 1 + a)) =
      ∑' k : ℕ, if k = 0 then 0 else ∑ n ∈ Finset.range k, F n k := by
  let e : ℕ × ℕ ≃ Σ k : ℕ, Fin k :=
    { toFun := fun p ↦ ⟨p.1 + 1 + p.2, ⟨p.1, by omega⟩⟩, invFun := fun q ↦ (q.2.1, q.1 - q.2.1 - 1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; omega)
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦
        Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl) }
  rw [← tsum_prod (f := fun n a ↦ F n (n + 1 + a)), ← Equiv.tsum_eq e.symm, tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  cases k with | zero => simp | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [e, show i.1 + 1 + (k' + 1 - i.1 - 1) = k' + 1 by omega]
private noncomputable def connectorReal (x : ℝ) (m n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range m, ((j : ℝ) + 1 - x)) /
    (∏ j ∈ Finset.range m, ((n : ℝ) + (j : ℝ) + 1 - x))
private noncomputable def connector (x : ℝ) (m n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (connectorReal x m n)
private lemma connectorReal_pos {x : ℝ} (hx1 : x < 1) (m n : ℕ) : 0 < connectorReal x m n :=
  div_pos (Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
    (Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j])
private lemma connector_zero_right {x : ℝ} (hx1 : x < 1) (m : ℕ) : connector x m 0 = 1 := by
  have h1 : connectorReal x m 0 = 1 := by
    unfold connectorReal; simp only [Nat.cast_zero, zero_add]
    exact div_self (Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]).ne'
  simp [connector, h1]
private lemma connectorReal_symm {x : ℝ} (hx1 : x < 1) (m n : ℕ) :
    connectorReal x m n = connectorReal x n m := by
  let P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, ((j : ℝ) + 1 - x)
  have hP_pos : ∀ k, 0 < P k := fun k ↦
    Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hform : ∀ a b : ℕ, connectorReal x a b = P a * P b / P (b + a) := fun a b ↦ by
    unfold connectorReal
    have hs : P b * (∏ j ∈ Finset.range a, ((b : ℝ) + (j : ℝ) + 1 - x)) = P (b + a) := by
      dsimp only [P]; rw [Finset.prod_range_add]; congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    rw [← hs]; dsimp only [P]; rw [mul_comm (P b), mul_div_mul_right _ _ (hP_pos b).ne']
  rw [hform m n, hform n m, mul_comm (P m) (P n), add_comm n m]
private lemma connector_symm {x : ℝ} (hx1 : x < 1) (m n : ℕ) :
    connector x m n = connector x n m := by simp [connector, connectorReal_symm hx1]
private lemma connectorReal_telescope {x : ℝ} (hx1 : x < 1) {m a : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) :
    connectorReal x m a / ((a : ℝ) - x) =
      (connectorReal x m (a - 1) - connectorReal x m a) / (m : ℝ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  let Q : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range (m' + 1), ((k : ℝ) + (j : ℝ) + 1 - x)
  have hQ_pos : ∀ k, 0 < Q k := fun k ↦ Finset.prod_pos fun j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j]
  have hQa : Q a' = ((a' : ℝ) + 1 - x) * ∏ j ∈ Finset.range m', ((a' : ℝ) + (j : ℝ) + 2 - x) := by
    dsimp only [Q]; rw [Finset.prod_range_succ', mul_comm]
    exact congrArg₂ (· * ·) (by push_cast; ring)
      (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)
  have hQa1 : Q (a' + 1) = (∏ j ∈ Finset.range m', ((a' : ℝ) + (j : ℝ) + 2 - x)) *
      ((a' : ℝ) + (m' : ℝ) + 2 - x) := by
    dsimp only [Q]; rw [Finset.prod_range_succ]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)
      (by push_cast; ring)
  have hrel : Q (a' + 1) * ((a' : ℝ) + 1 - x) = Q a' * ((a' : ℝ) + (m' : ℝ) + 2 - x) := by
    rw [hQa, hQa1]; ring
  have hconn : ∀ k, connectorReal x (m' + 1) k = Q 0 / Q k := fun k ↦ by
    unfold connectorReal; congr 1; dsimp only [Q]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [Nat.add_sub_cancel, hconn (a' + 1), hconn a']
  have hax_ne : ((a' + 1 : ℕ) : ℝ) - x ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) a']
  field_simp [(hQ_pos a').ne', (hQ_pos (a' + 1)).ne', hax_ne,
    (by positivity : ((m' + 1 : ℕ) : ℝ) ≠ 0)]
  push_cast; linear_combination -Q 0 * hrel
private lemma tendsto_connectorReal {x : ℝ} (hx1 : x < 1) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ connectorReal x m n) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, connectorReal x m n ≤ (1 - x) / ((n : ℝ) + 1 - x) := fun n ↦ by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold connectorReal; rw [← Finset.prod_div_distrib, Finset.prod_range_succ', mul_comm]
    have hprod_le : (∏ j ∈ Finset.range m',
        (((j + 1 : ℕ) : ℝ) + 1 - x) / ((n : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 - x)) ≤ 1 := by
      induction m' with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have hd : (0 : ℝ) < (n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 - x := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
        have hf0 : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1 - x) / ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 - x) :=
          div_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hd.le
        have hf1 : (((k + 1 : ℕ) : ℝ) + 1 - x) / ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 - x) ≤ 1 :=
          (div_le_one hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        nlinarith [ih (by omega)]
    simpa using mul_le_mul_of_nonneg_left hprod_le
      (div_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hupper : Tendsto (fun n : ℕ ↦ (1 - x) / ((n : ℝ) + 1 - x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, add_sub_assoc] using (tendsto_const_nhds (x := 1 - x)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ (connectorReal_pos hx1 m n).le) hle
private lemma connector_transport_right {x : ℝ} (hx1 : x < 1) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑' a : ℕ, connector x m (n + 1 + a) / ENNReal.ofReal ((n + 1 + a : ℝ) - x)) =
      connector x m n / ENNReal.ofReal (m : ℝ) := by
  let f : ℕ → ℝ := fun a ↦ connectorReal x m (n + 1 + a) / ((n + 1 + a : ℝ) - x)
  have hf_nn : ∀ a, 0 ≤ f a := fun a ↦ div_nonneg (connectorReal_pos hx1 m _).le
    (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) a])
  have hsum : ∀ N : ℕ, (∑ a ∈ Finset.range N, f a) =
      (connectorReal x m n - connectorReal x m (n + N)) / (m : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 := connectorReal_telescope hx1 hm (a := n + 1 + N) (by omega)
      rw [show n + 1 + N - 1 = n + N by omega] at h1
      have htel : f N =
          (connectorReal x m (n + N) - connectorReal x m (n + (N + 1))) / (m : ℝ) := by
        dsimp only [f]; rw [show n + 1 + N = n + (N + 1) by omega] at h1 ⊢
        convert h1 using 2; push_cast; ring
      rw [htel]; ring
  have htend : Tendsto (fun N : ℕ ↦ ∑ a ∈ Finset.range N, f a) atTop
      (𝓝 (connectorReal x m n / (m : ℝ))) := by
    simp_rw [hsum]
    simpa using ((tendsto_const_nhds (x := connectorReal x m n)).sub
      ((tendsto_connectorReal hx1 hm).comp
        ((tendsto_add_atTop_nat n).congr fun N ↦ add_comm N n))).div_const (m : ℝ)
  have hHasSum := (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr htend
  have htsum := congrArg ENNReal.ofReal hHasSum.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg hf_nn hHasSum.summable,
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < m)] at htsum
  unfold connector; rw [← htsum]
  refine tsum_congr fun a ↦ by
    simpa [f] using (ENNReal.ofReal_div_of_pos (by
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) a] :
        0 < (n : ℝ) + 1 + (a : ℝ) - x)).symm
private noncomputable def wordWeight (x : ℝ) : List HoffmanLetter → ℕ → ℝ≥0∞
  | [], m => if m = 0 then 1 else 0
  | .x :: u, m => if m = 0 then 0 else wordWeight x u m / ENNReal.ofReal (m : ℝ)
  | .y :: u, m =>
      if m = 0 then 0 else (∑ j ∈ Finset.range m, wordWeight x u j) / ENNReal.ofReal ((m : ℝ) - x)
private lemma wordWeight_zero_of_ne_nil (x : ℝ) {u : List HoffmanLetter} (hu : u ≠ []) :
    wordWeight x u 0 = 0 := by
  cases u with | nil => exact (hu rfl).elim | cons l _ => cases l <;> simp [wordWeight]
private noncomputable def connectedSum (x : ℝ) (u v : List HoffmanLetter) : ℝ≥0∞ :=
  ∑' m : ℕ, ∑' n : ℕ, wordWeight x u m * connector x m n * wordWeight x v n
private lemma connectedSum_symm {x : ℝ} (hx1 : x < 1) (u v : List HoffmanLetter) :
    connectedSum x u v = connectedSum x v u := by
  unfold connectedSum; rw [tsum_comm]
  exact tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [connector_symm hx1 m n]; ring
private lemma connectedSum_nil_right {x : ℝ} (hx1 : x < 1) (u : List HoffmanLetter) :
    connectedSum x u [] = ∑' m : ℕ, wordWeight x u m :=
  tsum_congr fun m ↦ by
    rw [tsum_eq_single 0] <;> [simp [wordWeight, connector_zero_right hx1];
      exact fun _ hn ↦ by simp [wordWeight, hn]]
private lemma connectedSum_x_cons {x : ℝ} (hx1 : x < 1)
    {u : List HoffmanLetter} (hu : u ≠ []) (v : List HoffmanLetter) :
    connectedSum x (.x :: u) v = connectedSum x u (.y :: v) := by
  refine tsum_congr fun m ↦ ?_
  cases m with
  | zero => simp [wordWeight, wordWeight_zero_of_ne_nil x hu]
  | succ m' =>
    have hstep :
        (∑' n : ℕ, wordWeight x (.x :: u) (m' + 1) * connector x (m' + 1) n * wordWeight x v n) =
        wordWeight x u (m' + 1) * ∑' n : ℕ,
          (connector x (m' + 1) n / ENNReal.ofReal ((m' + 1 : ℕ) : ℝ)) * wordWeight x v n := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [wordWeight, Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv]; ring
    have htrans :
        (∑' n : ℕ, (connector x (m' + 1) n / ENNReal.ofReal ((m' + 1 : ℕ) : ℝ)) *
          wordWeight x v n) =
        ∑' k : ℕ, connector x (m' + 1) k * wordWeight x (.y :: v) k := by
      calc
        _ = ∑' n : ℕ, ∑' a : ℕ, connector x (m' + 1) (n + 1 + a) /
              ENNReal.ofReal ((n + 1 + a : ℝ) - x) * wordWeight x v n :=
            tsum_congr fun n ↦ by
              rw [← connector_transport_right hx1 (Nat.succ_pos m') n, ← ENNReal.tsum_mul_right]
        _ = ∑' k : ℕ, if k = 0 then 0 else ∑ n ∈ Finset.range k,
              connector x (m' + 1) k / ENNReal.ofReal ((k : ℝ) - x) * wordWeight x v n := by
            simpa [Nat.cast_add] using tsum_tsum_add_one_add (fun n k ↦
              connector x (m' + 1) k / ENNReal.ofReal ((k : ℝ) - x) * wordWeight x v n)
        _ = _ := tsum_congr fun k ↦ by
            cases k with
            | zero => simp [wordWeight]
            | succ k' =>
              simp only [wordWeight, Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv]
              rw [← Finset.mul_sum]; ring
    rw [hstep, htrans, ← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by ring
private lemma connectedSum_y_cons {x : ℝ} (hx1 : x < 1)
    (u : List HoffmanLetter) {v : List HoffmanLetter} (hv : v ≠ []) :
    connectedSum x (.y :: u) v = connectedSum x u (.x :: v) := by
  rw [connectedSum_symm hx1 (.y :: u) v, ← connectedSum_x_cons hx1 hv u,
    connectedSum_symm hx1 (.x :: v) u]
private lemma connectedSum_move_all {x : ℝ} (hx1 : x < 1)
    (u v : List HoffmanLetter) (hu : u = [] ∨ u.getLast? = some .y) (hv : v ≠ []) :
    connectedSum x u v = connectedSum x [] (kontsevichDualWord u ++ v) := by
  induction u generalizing v with
  | nil => simp
  | cons l u' ih =>
    cases l with
    | x =>
      rcases hu with hnil | hlast
      · exact (List.cons_ne_nil _ _ hnil).elim
      · cases u' with
        | nil => simp at hlast
        | cons l' u'' =>
          simp only [List.getLast?_cons_cons] at hlast
          rw [connectedSum_x_cons hx1 (List.cons_ne_nil l' u'') v,
            ih (.y :: v) (Or.inr hlast) (List.cons_ne_nil .y v)]
          simp [kontsevichDualWord_cons, List.append_assoc]
    | y =>
      rw [connectedSum_y_cons hx1 u' hv]
      have hu' : u' = [] ∨ u'.getLast? = some .y := by
        cases u' with
        | nil => exact Or.inl rfl
        | cons _ _ =>
          rcases hu with hnil | hlast
          · exact (List.cons_ne_nil _ _ hnil).elim
          · exact Or.inr (by simpa only [List.getLast?_cons_cons] using hlast)
      rw [ih (.x :: v) hu' (List.cons_ne_nil .x v)]
      simp [kontsevichDualWord_cons, List.append_assoc]
private lemma connectedSum_dualWord {x : ℝ} (hx1 : x < 1)
    {w : List HoffmanLetter} (hw : IsAdmissibleKontsevichWord w) :
    connectedSum x w [] = connectedSum x (kontsevichDualWord w) [] := by
  rcases hw with rfl | ⟨hhead, hlast⟩
  · simp
  · cases w with
    | nil => simp at hhead
    | cons _ u =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases u with
      | nil => simp at hlast
      | cons l' u' =>
        simp only [List.getLast?_cons_cons] at hlast
        rw [connectedSum_x_cons hx1 (List.cons_ne_nil l' u') [],
          connectedSum_move_all hx1 (l' :: u') [.y] (Or.inr hlast)
            (List.cons_ne_nil HoffmanLetter.y []),
          connectedSum_symm hx1 [] _, ← kontsevichDualWord_cons .x (l' :: u')]
private noncomputable def factorENN (x : ℝ) (c m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (((m : ℝ) ^ (c - 1)) * ((m : ℝ) - x)))
private lemma wordWeight_replicate_x_cons_y {x : ℝ} (hx1 : x < 1) (c : ℕ)
    (v : List HoffmanLetter) (m : ℕ) :
    wordWeight x (List.replicate (c - 1) .x ++ .y :: v) m =
      if m = 0 then 0 else (∑ j ∈ Finset.range m, wordWeight x v j) * factorENN x c m := by
  have hrep : ∀ a : ℕ, wordWeight x (List.replicate a .x ++ .y :: v) m =
      if m = 0 then 0 else wordWeight x (.y :: v) m / (ENNReal.ofReal (m : ℝ) ^ a) := fun a ↦ by
    induction a with
    | zero => cases m <;> simp [wordWeight]
    | succ a ih =>
      rw [List.replicate_succ, List.cons_append]
      cases m with
      | zero => simp [wordWeight]
      | succ m' =>
        change wordWeight x (List.replicate a .x ++ .y :: v) (m' + 1) /
          ENNReal.ofReal ((m' + 1 : ℕ) : ℝ) = _
        rw [ih]
        have hm0 : ENNReal.ofReal ((m' + 1 : ℕ) : ℝ) ≠ 0 :=
          ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
        simp only [Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv, pow_succ,
          ENNReal.mul_inv (Or.inl (pow_ne_zero a hm0))
            (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]; ring
  rw [hrep (c - 1)]
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, wordWeight, factorENN]
    have hm_pos : (0 : ℝ) < (m' + 1 : ℕ) := by positivity
    have hmx_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) - x := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m']
    have hpow_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) ^ (c - 1) := pow_pos hm_pos _
    rw [ENNReal.ofReal_div_of_pos (mul_pos hpow_pos hmx_pos), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hpow_pos.le, ENNReal.ofReal_pow hm_pos.le, div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, one_mul,
      ENNReal.mul_inv (Or.inl (pow_ne_zero (c - 1) (ENNReal.ofReal_ne_zero_iff.mpr hm_pos)))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]; ring
private def strictAntiConsEquiv (r m' : ℕ) :
    (Σ j : Fin (m' + 1), {n' : Fin (r + 1) → ℕ // StrictAnti n' ∧ n' 0 + 1 = j.1}) ≃
      {n : Fin (r + 2) → ℕ // StrictAnti n ∧ n 0 + 1 = m' + 1} where
  toFun := fun ⟨_, n'⟩ ↦
    ⟨Fin.cons m' n'.1, ⟨fun a b ↦ by
      refine Fin.cases ?_ (fun _ ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · exact fun h ↦ (lt_irrefl _ h).elim
      · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
        have hle := n'.2.1.antitone (Fin.zero_le b'); have _ := n'.2.2; omega
      · exact fun h ↦ absurd h (Fin.not_lt_zero _)
      · exact fun h ↦ by simpa only [Fin.cons_succ] using n'.2.1 (Fin.succ_lt_succ_iff.mp h), rfl⟩⟩
  invFun := fun n ↦
    ⟨⟨n.1 (Fin.succ 0) + 1, by
        have hlt := n.2.1 (Fin.succ_pos 0); have _ := n.2.2; omega⟩,
      ⟨fun i ↦ n.1 i.succ, fun _ _ hij ↦ n.2.1 (Fin.succ_lt_succ_iff.mpr hij), rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _, h0⟩⟩ ↦ by dsimp at h0; subst h0; rfl
  right_inv := fun n ↦ by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun _ ↦ by simp) i
    simp only [Fin.cons_zero]; have _ := n.2.2; omega
private lemma strictAntiConsEquiv_apply_val (r m' : ℕ)
    (p : Σ j : Fin (m' + 1), {n' : Fin (r + 1) → ℕ // StrictAnti n' ∧ n' 0 + 1 = j.1}) :
    (strictAntiConsEquiv r m' p).1 = Fin.cons m' p.2.1 := rfl
private lemma wordWeight_kontsevichWordOfIndex {x : ℝ} (hx1 : x < 1)
    (c : ℕ) (ks : List ℕ) (hk : ∀ b ∈ c :: ks, 1 ≤ b) (m : ℕ) :
    wordWeight x (kontsevichWordOfIndex (c :: ks)) m =
      ∑' (n : {n : Fin (c :: ks).length → ℕ // StrictAnti n ∧ n 0 + 1 = m}),
        ∏ i : Fin (c :: ks).length, factorENN x (c :: ks)[i] (n.1 i + 1) := by
  induction ks generalizing c m with
  | nil =>
    rw [kontsevichWordOfIndex_cons, kontsevichWordOfIndex_nil, List.append_nil,
      wordWeight_replicate_x_cons_y hx1 c [] m]
    cases m with
    | zero =>
      have : IsEmpty {n : Fin [c].length → ℕ // StrictAnti n ∧ n 0 + 1 = 0} :=
        ⟨fun n ↦ Nat.succ_ne_zero _ n.2.2⟩
      simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [show (∑ j ∈ Finset.range (m' + 1), wordWeight x [] j) = 1 by
        rw [Finset.sum_eq_single 0] <;> simp [wordWeight], one_mul]
      let n0 : {n : Fin [c].length → ℕ // StrictAnti n ∧ n 0 + 1 = m' + 1} :=
        ⟨fun _ ↦ m', fun i j hij ↦ by
          have := i.2; have := j.2; simp only [List.length_singleton] at *; omega, rfl⟩
      rw [tsum_eq_single n0]
      · simp [n0]
      · intro n hn; exfalso; apply hn; apply Subtype.ext; funext i; fin_cases i
        have _ := n.2.2; dsimp [n0]; omega
  | cons d ds ih =>
    have hks : ∀ b ∈ d :: ds, 1 ≤ b := fun b hb ↦ hk b (List.mem_cons_of_mem c hb)
    rw [kontsevichWordOfIndex_cons, List.append_assoc, List.singleton_append,
      wordWeight_replicate_x_cons_y hx1 c (kontsevichWordOfIndex (d :: ds)) m]
    cases m with
    | zero =>
      have : IsEmpty {n : Fin (c :: d :: ds).length → ℕ // StrictAnti n ∧ n 0 + 1 = 0} :=
        ⟨fun n ↦ Nat.succ_ne_zero _ n.2.2⟩
      simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      simp_rw [ih d hks, ← ENNReal.tsum_mul_right]
      let F : (Σ j : Fin (m' + 1), {n' : Fin (d :: ds).length → ℕ //
          StrictAnti n' ∧ n' 0 + 1 = j.1}) → ℝ≥0∞ :=
        fun p ↦ (∏ i : Fin (d :: ds).length, factorENN x (d :: ds)[i] (p.2.1 i + 1)) *
          factorENN x c (m' + 1)
      have htsum_fin : (∑ j : Fin (m' + 1), ∑' n', F ⟨j, n'⟩) =
          ∑' (j : Fin (m' + 1)), ∑' n', F ⟨j, n'⟩ := (tsum_fintype _).symm
      change (∑ j : Fin (m' + 1), ∑' n', F ⟨j, n'⟩) =
        ∑' (n : {n : Fin (ds.length + 2) → ℕ // StrictAnti n ∧ n 0 + 1 = m' + 1}),
          ∏ i : Fin (ds.length + 2), factorENN x (c :: d :: ds)[i] (n.1 i + 1)
      rw [htsum_fin, ← tsum_sigma' (f := F), ← Equiv.tsum_eq (strictAntiConsEquiv ds.length m')
        (fun n ↦ ∏ i : Fin (ds.length + 2), factorENN x (c :: d :: ds)[i] (n.1 i + 1))]
      exact tsum_congr fun p ↦ by
        dsimp only [F]; rw [strictAntiConsEquiv_apply_val, Fin.prod_univ_succ, mul_comm]; rfl
private lemma tsum_wordWeight_kontsevichWordOfIndex {x : ℝ} (hx1 : x < 1)
    (c : ℕ) (ks : List ℕ) (hk : ∀ b ∈ c :: ks, 1 ≤ b) :
    (∑' m : ℕ, wordWeight x (kontsevichWordOfIndex (c :: ks)) m) =
      ∑' (n : {n : Fin (c :: ks).length → ℕ // StrictAnti n}),
        ∏ i : Fin (c :: ks).length, factorENN x (c :: ks)[i] (n.1 i + 1) := by
  simp_rw [wordWeight_kontsevichWordOfIndex hx1 c ks hk]
  rw [← tsum_sigma' (f := fun p : Σ m : ℕ,
      {n : Fin (c :: ks).length → ℕ // StrictAnti n ∧ n 0 + 1 = m} ↦
      ∏ i : Fin (c :: ks).length, factorENN x (c :: ks)[i] (p.2.1 i + 1))]
  let e : (Σ m : ℕ, {n : Fin (c :: ks).length → ℕ // StrictAnti n ∧ n 0 + 1 = m}) ≃
      {n : Fin (c :: ks).length → ℕ // StrictAnti n} :=
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩, invFun := fun n ↦ ⟨n.1 0 + 1, ⟨n.1, n.2, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, hm⟩⟩ ↦ by subst hm; rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Equiv.tsum_eq e (fun n ↦ ∏ i : Fin (c :: ks).length, factorENN x (c :: ks)[i] (n.1 i + 1))

/-! #### Part 1 Completion: `ENNReal` Tonelli Evaluation of Kontsevich Integrals -/

private noncomputable def formENN (l : HoffmanLetter) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kontsevichForm l t)
private lemma measurable_formENN (l : HoffmanLetter) : Measurable (formENN l) := by
  cases l with
  | x => exact (measurable_const.div measurable_id).ennreal_ofReal
  | y => exact (measurable_const.div (measurable_const.sub measurable_id)).ennreal_ofReal
private noncomputable def wordIntegrandENN (w : List HoffmanLetter) (t : Fin w.length → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin w.length, formENN w[i] (t i)
private lemma measurable_wordIntegrandENN (w : List HoffmanLetter) :
    Measurable (wordIntegrandENN w) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_formENN w[i]).comp (measurable_pi_apply i)
private noncomputable def wordLIntegral (w : List HoffmanLetter) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in subSimplex s w.length, wordIntegrandENN w t
private lemma wordLIntegral_nil (s : ℝ) : wordLIntegral [] s = 1 := by
  have hsim : subSimplex s 0 = Set.univ := by ext t; simp [subSimplex, StrictAnti]
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]; simp
  simp [wordLIntegral, wordIntegrandENN, hsim, hvol]
private lemma wordLIntegral_cons (a : HoffmanLetter) (u : List HoffmanLetter) (s : ℝ) :
    wordLIntegral (a :: u) s =
      ∫⁻ x in Set.Ioo (0 : ℝ) s, formENN a x * wordLIntegral u x := by
  unfold wordLIntegral
  let e : (Fin (u.length + 1) → ℝ) ≃ᵐ ℝ × (Fin u.length → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (u.length + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (u.length + 1) ↦ ℝ) 0
  let S : Set (ℝ × (Fin u.length → ℝ)) :=
    {p | p.1 ∈ Set.Ioo (0 : ℝ) s ∧ p.2 ∈ subSimplex p.1 u.length}
  have hS_meas : MeasurableSet S := by
    have heq : S = (Prod.fst ⁻¹' Set.Ioo (0 : ℝ) s) ∩
        (⋂ i : Fin u.length, {p : ℝ × (Fin u.length → ℝ) | 0 < p.2 i ∧ p.2 i < p.1}) ∩
        (⋂ i : Fin u.length, ⋂ j : Fin u.length,
          {p : ℝ × (Fin u.length → ℝ) | i < j → p.2 j < p.2 i}) := by
      ext ⟨x, t⟩; simp only [S, mem_ofPred_eq, subSimplex, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter, Set.mem_Ioo, StrictAnti]; tauto
    rw [heq]
    refine ((measurableSet_Ioo.preimage measurable_fst).inter
      (MeasurableSet.iInter fun i ↦ (measurableSet_lt measurable_const
        ((measurable_pi_apply i).comp measurable_snd)).inter
        (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst))).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
    by_cases hij : i < j
    · simpa [hij] using measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_snd)
    · simp [hij]
  have hpre : e ⁻¹' S = subSimplex s (u.length + 1) := by
    ext t
    have h1 : (e t).1 = t 0 := rfl
    have h2 : ∀ i : Fin u.length, (e t).2 i = t i.succ := fun _ ↦ rfl
    simp only [Set.mem_preimage, S, mem_ofPred_eq, subSimplex, Set.mem_Ioo, StrictAnti, h1, h2]
    refine ⟨fun ⟨⟨ht0, ht1⟩, hm, ha⟩ ↦ ⟨fun i ↦ Fin.cases ⟨ht0, ht1⟩
        (fun j ↦ ⟨(hm j).1, (hm j).2.trans ht1⟩) i, fun i j ↦ ?_⟩,
      fun ⟨hm, ha⟩ ↦ ⟨hm 0, fun i ↦ ⟨(hm i.succ).1, ha (Fin.succ_pos i)⟩,
        fun _ _ hij ↦ ha (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact fun h ↦ (lt_irrefl _ h).elim
    · exact fun _ ↦ (hm j').2
    · exact fun h ↦ absurd h (Fin.not_lt_zero _)
    · exact fun h ↦ ha (Fin.succ_lt_succ_iff.mp h)
  let g : ℝ × (Fin u.length → ℝ) → ℝ≥0∞ :=
    Set.indicator S fun p ↦ formENN a p.1 * wordIntegrandENN u p.2
  have hg_meas : Measurable g :=
    ((measurable_formENN a).comp measurable_fst |>.mul
      ((measurable_wordIntegrandENN u).comp measurable_snd)).indicator hS_meas
  have hcomp : ∀ t : Fin (u.length + 1) → ℝ,
      Set.indicator (subSimplex s (u.length + 1)) (wordIntegrandENN (a :: u)) t = g (e t) := by
    intro t; have hmem : t ∈ subSimplex s (u.length + 1) ↔ e t ∈ S := by rw [← hpre]; rfl
    dsimp only [g]
    by_cases ht : t ∈ subSimplex s (u.length + 1)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
      change (∏ i : Fin (u.length + 1), formENN (a :: u)[i] (t i)) = _; rw [Fin.prod_univ_succ]; rfl
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
  change (∫⁻ t in subSimplex s (u.length + 1), wordIntegrandENN (a :: u) t) = _
  rw [← lintegral_indicator (measurableSet_subSimplex s (u.length + 1))]; simp_rw [hcomp]
  rw [hmp.lintegral_comp hg_meas, lintegral_prod g hg_meas.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) s
  · rw [Set.indicator_of_mem hx, ← lintegral_const_mul _ (measurable_wordIntegrandENN u),
      ← lintegral_indicator (measurableSet_subSimplex x u.length)]
    refine lintegral_congr fun t' ↦ ?_
    by_cases ht' : t' ∈ subSimplex x u.length <;> [have hp : (x, t') ∈ S := ⟨hx, ht'⟩;
      have hp : (x, t') ∉ S := fun h ↦ ht' h.2] <;> simp [g, hp, ht']
  · rw [Set.indicator_of_notMem hx]
    simp [show ∀ t' : Fin u.length → ℝ, g (x, t') = 0 from fun t' ↦ by
      have hp : (x, t') ∉ S := fun h ↦ hx h.1; simp [g, hp]]
private lemma lintegral_Ioo_pow_ennreal (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ u in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (u ^ n)) =
      ENNReal.ofReal (s ^ (n + 1) / (n + 1 : ℝ)) := by
  have hInt : IntegrableOn (fun u : ℝ ↦ u ^ n) (Set.Ioo 0 s) volume :=
    (continuous_pow n).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) s)] (fun u : ℝ ↦ u ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact pow_nonneg hu.1.le n
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs, integral_pow]; simp
private lemma lintegral_Ioo_pow_div_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (j : ℕ) :
    (∫⁻ u in Set.Ioo (0 : ℝ) s, formENN .y u * ENNReal.ofReal (u ^ j)) =
      ∑' a : ℕ, ENNReal.ofReal (s ^ (j + 1 + a)) / ENNReal.ofReal ((j + 1 + a : ℕ) : ℝ) := by
  have hfun : EqOn (fun u : ℝ ↦ formENN .y u * ENNReal.ofReal (u ^ j))
      (fun u : ℝ ↦ ∑' a : ℕ, ENNReal.ofReal (u ^ (j + a))) (Set.Ioo (0 : ℝ) s) := fun u hu ↦ by
    have hu1 : u < 1 := hu.2.trans_le hs1
    have hgeom : HasSum (fun a : ℕ ↦ u ^ a) (1 / (1 - u)) := by
      simpa [one_div] using hasSum_geometric_of_lt_one hu.1.le hu1
    have hmul : HasSum (fun a : ℕ ↦ u ^ (j + a)) (1 / (1 - u) * u ^ j) :=
      (hgeom.mul_right (u ^ j)).congr_fun fun a ↦ by rw [pow_add, mul_comm]
    dsimp only; unfold formENN
    rw [kontsevichForm_y, ← ENNReal.ofReal_mul (div_nonneg zero_le_one (sub_nonneg.mpr hu1.le)),
      ← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun a ↦ pow_nonneg hu.1.le _) hmul.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioo hfun,
    lintegral_tsum (f := fun a u ↦ ENNReal.ofReal (u ^ (j + a)))
      (fun a ↦ ((continuous_pow (j + a)).measurable.ennreal_ofReal).aemeasurable)]
  exact tsum_congr fun a ↦ by
    rw [lintegral_Ioo_pow_ennreal (j + a) hs0,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (j + a : ℕ) + 1),
      show j + a + 1 = j + 1 + a by omega,
      show ((j + a : ℕ) : ℝ) + 1 = ((j + 1 + a : ℕ) : ℝ) by push_cast; ring]
private lemma lintegral_form_mul_wordLIntegral (l : HoffmanLetter) (u : List HoffmanLetter)
    {s : ℝ} (hs1 : s ≤ 1)
    (ih : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 →
      wordLIntegral u x = ∑' m : ℕ, wordWeight 0 u m * ENNReal.ofReal (x ^ m)) :
    (∫⁻ x in Set.Ioo (0 : ℝ) s, formENN l x * wordLIntegral u x) =
      ∑' m : ℕ, wordWeight 0 u m *
        ∫⁻ x in Set.Ioo (0 : ℝ) s, formENN l x * ENNReal.ofReal (x ^ m) := by
  have hcongr : EqOn (fun x : ℝ ↦ formENN l x * wordLIntegral u x)
      (fun x : ℝ ↦ ∑' m : ℕ, wordWeight 0 u m * (formENN l x * ENNReal.ofReal (x ^ m)))
      (Set.Ioo (0 : ℝ) s) := fun x hx ↦ by
    dsimp only; rw [ih hx.1.le (hx.2.le.trans hs1), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun m ↦ by ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_tsum (f := fun m x ↦ wordWeight 0 u m * (formENN l x * ENNReal.ofReal (x ^ m)))
      (fun m ↦ (measurable_const.mul ((measurable_formENN l).mul
        (continuous_pow m).measurable.ennreal_ofReal)).aemeasurable)]
  exact tsum_congr fun m ↦ lintegral_const_mul (wordWeight 0 u m)
    (f := fun x ↦ formENN l x * ENNReal.ofReal (x ^ m))
    ((measurable_formENN l).mul (continuous_pow m).measurable.ennreal_ofReal)
private lemma wordLIntegral_eq_tsum_wordWeight_zero (w : List HoffmanLetter)
    (hw : w = [] ∨ w.getLast? = some .y) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    wordLIntegral w s = ∑' m : ℕ, wordWeight 0 w m * ENNReal.ofReal (s ^ m) := by
  induction w generalizing s with
  | nil =>
    rw [wordLIntegral_nil, tsum_eq_single 0] <;> [simp [wordWeight];
      exact fun _ hm ↦ by simp [wordWeight, hm]]
  | cons l u ih =>
    rw [wordLIntegral_cons]
    cases l with
    | x =>
      rcases hw with hnil | hlast
      · exact (List.cons_ne_nil _ _ hnil).elim
      · cases u with
        | nil => simp at hlast
        | cons l' u' =>
          simp only [List.getLast?_cons_cons] at hlast
          rw [lintegral_form_mul_wordLIntegral .x (l' :: u') hs1 (ih (Or.inr hlast))]
          refine tsum_congr fun m ↦ ?_
          cases m with
          | zero => simp [wordWeight, wordWeight_zero_of_ne_nil 0 (List.cons_ne_nil l' u')]
          | succ m' =>
            have hpow : EqOn (fun x : ℝ ↦ formENN .x x * ENNReal.ofReal (x ^ (m' + 1)))
                (fun x : ℝ ↦ ENNReal.ofReal (x ^ m')) (Set.Ioo (0 : ℝ) s) := fun x hx ↦ by
              dsimp only; unfold formENN
              rw [kontsevichForm_x, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hx.1.le),
                pow_succ', one_div, inv_mul_cancel_left₀ hx.1.ne']
            rw [setLIntegral_congr_fun measurableSet_Ioo hpow, lintegral_Ioo_pow_ennreal m' hs0,
              ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (m' : ℝ) + 1)]
            simp only [wordWeight, Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv, Nat.cast_add,
              Nat.cast_one]; ring
    | y =>
      have hu : u = [] ∨ u.getLast? = some .y := by
        cases u with
        | nil => exact Or.inl rfl
        | cons _ _ =>
          rcases hw with hnil | hlast
          · exact (List.cons_ne_nil _ _ hnil).elim
          · exact Or.inr (by simpa only [List.getLast?_cons_cons] using hlast)
      rw [lintegral_form_mul_wordLIntegral .y u hs1 (ih hu)]
      calc
        _ = ∑' j : ℕ, ∑' a : ℕ, wordWeight 0 u j *
              (ENNReal.ofReal (s ^ (j + 1 + a)) / ENNReal.ofReal ((j + 1 + a : ℕ) : ℝ)) :=
            tsum_congr fun j ↦ by
              rw [lintegral_Ioo_pow_div_one_sub hs0 hs1 j, ← ENNReal.tsum_mul_left]
        _ = ∑' m : ℕ, if m = 0 then 0 else ∑ j ∈ Finset.range m,
              wordWeight 0 u j * (ENNReal.ofReal (s ^ m) / ENNReal.ofReal (m : ℝ)) :=
            tsum_tsum_add_one_add (fun j m ↦
              wordWeight 0 u j * (ENNReal.ofReal (s ^ m) / ENNReal.ofReal (m : ℝ)))
        _ = _ := tsum_congr fun m ↦ by
            cases m with
            | zero => simp [wordWeight]
            | succ _ =>
              simp only [wordWeight, Nat.succ_ne_zero, ↓reduceIte, sub_zero, div_eq_mul_inv]
              rw [← Finset.sum_mul]; ring
private lemma wordLIntegral_kontsevichWordOfIndex_one {k : List ℕ} (hk : IsAdmissibleIndex k) :
    wordLIntegral (kontsevichWordOfIndex k) 1 = ENNReal.ofReal (multipleZeta k) := by
  cases k with
  | nil => rw [kontsevichWordOfIndex_nil, wordLIntegral_nil, multipleZeta_nil, ENNReal.ofReal_one]
  | cons c ks =>
    rw [wordLIntegral_eq_tsum_wordWeight_zero _ (kontsevichWordOfIndex_getLast? _) zero_le_one
      le_rfl]
    simp only [one_pow, ENNReal.ofReal_one, mul_one]
    rw [tsum_wordWeight_kontsevichWordOfIndex zero_lt_one c ks hk.1, multipleZeta_def,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        (summable_multipleZeta hk.1 hk.2)]
    refine tsum_congr fun n ↦ ?_; rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow : ((n.1 i + 1 : ℝ) ^ ((c :: ks)[i] - 1)) * ((n.1 i + 1 : ℝ) - 0) =
        (n.1 i + 1 : ℝ) ^ (c :: ks)[i] := by
      have hi : 1 ≤ (c :: ks)[i] := hk.1 _ (List.getElem_mem i.2)
      rw [sub_zero, ← pow_succ, Nat.sub_add_cancel hi]
    simp only [factorENN, Nat.cast_add, Nat.cast_one, hpow]

/-- The Kontsevich integrand of any admissible index `k` is integrable on the open simplex. -/
theorem integrableOn_kontsevichWordOfIndex {k : List ℕ} (hk : IsAdmissibleIndex k) :
    IntegrableOn
      (fun t : Fin (kontsevichWordOfIndex k).length → ℝ ↦
        ∏ i : Fin (kontsevichWordOfIndex k).length,
          kontsevichForm (kontsevichWordOfIndex k)[i] (t i))
      (kontsevichSimplex (kontsevichWordOfIndex k).length) volume := by
  let w := kontsevichWordOfIndex k
  have hf_meas : Measurable (fun t : Fin w.length → ℝ ↦
      ∏ i : Fin w.length, kontsevichForm w[i] (t i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ by
      cases w[i] with
      | x => exact measurable_const.div (measurable_pi_apply i)
      | y => exact measurable_const.div (measurable_const.sub (measurable_pi_apply i))
  have hnorm : (∫⁻ t in kontsevichSimplex w.length,
      ‖∏ i : Fin w.length, kontsevichForm w[i] (t i)‖ₑ) = wordLIntegral w 1 :=
    setLIntegral_congr_fun (measurableSet_kontsevichSimplex w.length) fun t ht ↦ by
      rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ (kontsevichForm_pos w[i] (ht.1 i)).le),
        wordIntegrandENN,
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (kontsevichForm_pos w[i] (ht.1 i)).le)]; rfl
  exact ⟨hf_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, hnorm, wordLIntegral_kontsevichWordOfIndex_one hk]
    exact ENNReal.ofReal_lt_top⟩
private lemma multipleZeta_nonneg (k : List ℕ) : 0 ≤ multipleZeta k := by
  rw [multipleZeta_def]; exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- The Kontsevich iterated integral of `kontsevichWordOfIndex k` equals `multipleZeta k` for
every admissible index `k`. -/
theorem kontsevichIntegral_wordOfIndex {k : List ℕ} (hk : IsAdmissibleIndex k) :
    kontsevichIntegral (kontsevichWordOfIndex k) = multipleZeta k := by
  let w := kontsevichWordOfIndex k
  have hnn : 0 ≤ᵐ[volume.restrict (kontsevichSimplex w.length)]
      (fun t : Fin w.length → ℝ ↦ ∏ i : Fin w.length, kontsevichForm w[i] (t i)) := by
    filter_upwards [ae_restrict_mem (measurableSet_kontsevichSimplex w.length)] with t ht
    exact Finset.prod_nonneg fun i _ ↦ (kontsevichForm_pos w[i] (ht.1 i)).le
  have hof : ENNReal.ofReal (kontsevichIntegral w) = ENNReal.ofReal (multipleZeta k) := by
    rw [kontsevichIntegral_def, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_kontsevichWordOfIndex hk) hnn, ← wordLIntegral_kontsevichWordOfIndex_one hk]
    exact setLIntegral_congr_fun (measurableSet_kontsevichSimplex w.length) fun t ht ↦ by
      rw [wordIntegrandENN,
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (kontsevichForm_pos w[i] (ht.1 i)).le)]; rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (multipleZeta_nonneg k)).mp hof

/-- **Kontsevich Iterated-Integral Representation and `t ↦ 1 - t` Duality Theorem**:
For every admissible index `k`, the Kontsevich open-simplex integral equals `ζ(k)`, is invariant
under `t ↦ 1 - t` duality, and therefore yields `ζ(k) = ζ(k*)`. -/
theorem mzvKontsevichWord_tToOneMinusT_dualityEq {k : List ℕ} (hk : IsAdmissibleIndex k) :
    kontsevichIntegral (kontsevichWordOfIndex k) = multipleZeta k ∧
    kontsevichIntegral (kontsevichWordOfIndex k) =
      kontsevichIntegral (kontsevichDualWord (kontsevichWordOfIndex k)) ∧
    multipleZeta k = multipleZeta (kontsevichDualIndex k) := by
  have h1 := kontsevichIntegral_wordOfIndex hk
  have h2 := (kontsevichIntegral_dualWord (kontsevichWordOfIndex k)).symm
  refine ⟨h1, h2, ?_⟩
  rw [← h1, h2, ← kontsevichWordOfIndex_dualIndex hk,
    kontsevichIntegral_wordOfIndex (isAdmissibleIndex_dualIndex hk)]
theorem multipleZeta_two_one_eq_three_of_duality : multipleZeta [2, 1] = multipleZeta [3] := by
  simpa [kontsevichDualIndex_two_one] using
    (mzvKontsevichWord_tToOneMinusT_dualityEq isAdmissibleIndex_two_one).2.2
theorem multipleZeta_two_cons_replicate_one_eq (n : ℕ) :
    multipleZeta (2 :: List.replicate n 1) = multipleZeta [n + 2] := by
  have hk : IsAdmissibleIndex (2 :: List.replicate n 1) := by simp
  simpa [kontsevichDualIndex_two_cons_replicate_one n] using
    (mzvKontsevichWord_tToOneMinusT_dualityEq hk).2.2

/-! ### Part 4: Shift Compositions, Ohno's Generalized Relation, and Granville–Zagier Sum Theorem -/

/-- Entrywise addition of a shift vector `e` to an index tuple `k`. -/
def shiftIndex (k e : List ℕ) : List ℕ := List.zipWith (· + ·) k e
theorem shiftIndex_def (k e : List ℕ) : shiftIndex k e = List.zipWith (· + ·) k e := by rfl
@[simp] theorem shiftIndex_nil_left (e : List ℕ) : shiftIndex [] e = [] := by rfl
@[simp] theorem shiftIndex_nil_right (k : List ℕ) : shiftIndex k [] = [] := by cases k <;> rfl
@[simp] theorem shiftIndex_cons (a b : ℕ) (k e : List ℕ) :
    shiftIndex (a :: k) (b :: e) = (a + b) :: shiftIndex k e := by rfl
theorem shiftIndex_length (k e : List ℕ) :
    (shiftIndex k e).length = min k.length e.length := by simp [shiftIndex]
theorem shiftIndex_sum {k e : List ℕ} (hlen : k.length = e.length) :
    (shiftIndex k e).sum = k.sum + e.sum := by
  induction k generalizing e with
  | nil => cases e <;> simp_all
  | cons _ _ ih =>
    cases e with | nil => simp at hlen | cons _ _ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp [ih hlen]; omega
theorem isAdmissibleIndex_shiftIndex {k e : List ℕ}
    (hk : IsAdmissibleIndex k) (hlen : k.length = e.length) :
    IsAdmissibleIndex (shiftIndex k e) := by
  cases k with | nil => simp | cons _ ks =>
    cases e with | nil => simp at hlen | cons _ _ =>
      rw [isAdmissibleIndex_cons] at hk; rw [shiftIndex_cons, isAdmissibleIndex_cons]
      refine ⟨by omega, fun d hd ↦ ?_⟩
      rw [shiftIndex_def, List.mem_iff_getElem] at hd; obtain ⟨i, hi, rfl⟩ := hd
      have hi1 : i < ks.length := by simp only [List.length_zipWith] at hi; omega
      have h1 := hk.2 _ (List.getElem_mem hi1); simp only [List.getElem_zipWith]; omega

/-- The finite set of weak compositions of `m` into `r` nonnegative parts. -/
def shiftCompositions : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | r + 1, m => (Finset.range (m + 1)).biUnion fun a ↦ (shiftCompositions r (m - a)).image (a :: ·)
@[simp] theorem mem_shiftCompositions_iff (r m : ℕ) (e : List ℕ) :
    e ∈ shiftCompositions r m ↔ e.length = r ∧ e.sum = m := by
  induction r generalizing m e with
  | zero =>
    cases m with
    | zero =>
      simp only [shiftCompositions, Finset.mem_singleton]
      exact ⟨by rintro rfl; simp, fun ⟨h, _⟩ ↦ List.eq_nil_of_length_eq_zero h⟩
    | succ _ =>
      simp only [shiftCompositions, Finset.notMem_empty, false_iff, not_and]
      intro hlen hsum; rw [List.eq_nil_of_length_eq_zero hlen] at hsum; simp at hsum
  | succ _ ih =>
    simp only [shiftCompositions, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    refine ⟨by rintro ⟨a, _, _, ⟨hl, hs⟩, rfl⟩; exact ⟨by simp [hl], by simp [hs]; omega⟩, ?_⟩
    rintro ⟨hlen, hsum⟩
    cases e with | nil => simp at hlen | cons a e' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.sum_cons] at hsum; exact ⟨a, by omega, e', ⟨hlen, by omega⟩, rfl⟩
theorem zero_one_mem_shiftCompositions : [0, 1] ∈ shiftCompositions 2 1 := by simp
theorem one_one_notMem_shiftCompositions : [1, 1] ∉ shiftCompositions 2 1 := by simp
private lemma prod_tsum_ennreal {r : ℕ} (f : Fin r → ℕ → ℝ≥0∞) :
    (∏ i : Fin r, ∑' e : ℕ, f i e) = ∑' (e : Fin r → ℕ), ∏ i : Fin r, f i (e i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, ih, ← ENNReal.tsum_mul_right]; simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod (f := fun e₀ (e' : Fin r → ℕ) ↦ f 0 e₀ * ∏ i : Fin r, f i.succ (e' i)),
      ← Equiv.tsum_eq (Fin.insertNthEquiv (fun _ : Fin (r + 1) ↦ ℕ) 0).symm]
    exact tsum_congr fun e ↦ by rw [Fin.prod_univ_succ]; rfl
private lemma tsum_fin_eq_tsum_shiftCompositions (r : ℕ) (G : List ℕ → ℝ≥0∞) :
    (∑' (e : Fin r → ℕ), G (List.ofFn e)) = ∑' m : ℕ, ∑ e ∈ shiftCompositions r m, G e := by
  let eqv : (Fin r → ℕ) ≃ Σ m : ℕ, {e : List ℕ // e ∈ shiftCompositions r m} :=
    { toFun := fun e ↦ ⟨∑ i : Fin r, e i, ⟨List.ofFn e, (mem_shiftCompositions_iff r _ _).mpr
        ⟨List.length_ofFn, by simp [List.sum_ofFn]⟩⟩⟩
      invFun := fun p i ↦ p.2.1[i.1]'(by
        have h := ((mem_shiftCompositions_iff r p.1 p.2.1).mp p.2.2).1; omega)
      left_inv := fun _ ↦ by funext _; simp
      right_inv := fun ⟨m, ⟨e, he⟩⟩ ↦ by
        obtain ⟨hlen, hsum⟩ := (mem_shiftCompositions_iff r m e).mp he
        have hof : List.ofFn (fun i : Fin r ↦ e[i.1]'(by omega)) = e :=
          List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
        have hm : (∑ i : Fin r, e[i.1]'(by omega)) = m := by rw [← List.sum_ofFn, hof, hsum]
        exact Sigma.ext hm ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hm])).mpr hof) }
  rw [← Equiv.tsum_eq eqv.symm, tsum_sigma']; refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort (shiftCompositions r m)]
  exact Finset.sum_congr rfl fun e _ ↦ by
    have hlen := ((mem_shiftCompositions_iff r m e.1).mp e.2).1
    have hof : List.ofFn (fun i : Fin r ↦ e.1[i.1]'(by omega)) = e.1 :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    simp [eqv, hof]
private lemma factorENN_eq_tsum_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {c m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) :
    factorENN x c m = ∑' e : ℕ, ENNReal.ofReal (x ^ e / ((m : ℝ) ^ (c + e))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hgeom : HasSum (fun e : ℕ ↦ (x / (m : ℝ)) ^ e) (1 / (1 - x / (m : ℝ))) := by
    simpa [one_div] using hasSum_geometric_of_lt_one (div_nonneg hx0 hm_pos.le)
      ((div_lt_one hm_pos).mpr (hx1.trans_le hm_ge))
  have hmul : HasSum (fun e : ℕ ↦ x ^ e / ((m : ℝ) ^ (c + e)))
      (1 / ((m : ℝ) ^ c) * (1 / (1 - x / (m : ℝ)))) :=
    (hgeom.mul_left (1 / ((m : ℝ) ^ c))).congr_fun fun e ↦ by rw [div_pow, pow_add]; ring
  have hsum_eq : 1 / ((m : ℝ) ^ c) * (1 / (1 - x / (m : ℝ))) =
      1 / (((m : ℝ) ^ (c - 1)) * ((m : ℝ) - x)) := by
    rw [show (m : ℝ) ^ c = (m : ℝ) ^ (c - 1) * (m : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hc]]
    field_simp [(by linarith : (m : ℝ) - x ≠ 0), hm_pos.ne']
  rw [factorENN, ← hsum_eq, ← hmul.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun e ↦ div_nonneg (pow_nonneg hx0 e) (pow_nonneg hm_pos.le _))
      hmul.summable]
private lemma connectedSum_eq_ohnoSeries_ennreal {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {k : List ℕ} (hk : IsAdmissibleIndex k) :
    connectedSum x (kontsevichWordOfIndex k) [] =
      ∑' m : ℕ, ENNReal.ofReal
        ((∑ e ∈ shiftCompositions k.length m, multipleZeta (shiftIndex k e)) * x ^ m) := by
  cases k with
  | nil =>
    rw [kontsevichWordOfIndex_nil, connectedSum_nil_right hx1, tsum_eq_single 0, tsum_eq_single 0]
    · simp [wordWeight, shiftCompositions, multipleZeta_nil]
    · intro m hm
      cases m with
      | zero => exact (hm rfl).elim
      | succ _ => simp [List.length_nil, shiftCompositions]
    · exact fun _ hm ↦ by simp [wordWeight, hm]
  | cons c ks =>
    rw [connectedSum_nil_right hx1, tsum_wordWeight_kontsevichWordOfIndex hx1 c ks hk.1]
    calc
      _ = ∑' (n : {n : Fin (c :: ks).length → ℕ // StrictAnti n}),
            ∑' (e : Fin (c :: ks).length → ℕ), ENNReal.ofReal (x ^ (∑ i, e i)) *
              ∏ i : Fin (c :: ks).length,
                ENNReal.ofReal (1 / ((n.1 i + 1 : ℝ) ^ ((c :: ks)[i] + e i))) := by
          refine tsum_congr fun n ↦ ?_
          have hfac : ∀ i : Fin (c :: ks).length, factorENN x (c :: ks)[i] (n.1 i + 1) =
              ∑' a : ℕ, ENNReal.ofReal (x ^ a / (((n.1 i + 1 : ℕ) : ℝ) ^ ((c :: ks)[i] + a))) :=
            fun i ↦ factorENN_eq_tsum_geom hx0 hx1 (hk.1 _ (List.getElem_mem i.2)) (Nat.succ_pos _)
          simp_rw [hfac]; rw [prod_tsum_ennreal]; refine tsum_congr fun e ↦ ?_
          rw [← Finset.prod_pow_eq_pow_sum,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg hx0 _), ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by
            rw [← ENNReal.ofReal_mul (pow_nonneg hx0 _)]; congr 1; push_cast; ring
      _ = ∑' (e : Fin (c :: ks).length → ℕ),
            ENNReal.ofReal (multipleZeta (shiftIndex (c :: ks) (List.ofFn e)) *
              x ^ (List.ofFn e).sum) := by
          rw [tsum_comm]; refine tsum_congr fun e ↦ ?_
          have hadm := isAdmissibleIndex_shiftIndex hk
            (by simp : (c :: ks).length = (List.ofFn e).length)
          rw [ENNReal.tsum_mul_left, List.sum_ofFn, mul_comm,
            ENNReal.ofReal_mul (multipleZeta_nonneg _)]; congr 1
          rw [multipleZeta_def,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
              (summable_multipleZeta hadm.1 hadm.2)]
          have hlen_sh : (shiftIndex (c :: ks) (List.ofFn e)).length = (c :: ks).length := by
            simp [shiftIndex]
          let eqv : {n : Fin (c :: ks).length → ℕ // StrictAnti n} ≃
              {n : Fin (shiftIndex (c :: ks) (List.ofFn e)).length → ℕ // StrictAnti n} :=
            { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen_sh), fun _ _ hij ↦ n.2 hij⟩
              invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen_sh.symm), fun _ _ hij ↦ n.2 hij⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [← Equiv.tsum_eq eqv]; refine tsum_congr fun n ↦ ?_
          rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
          refine Fintype.prod_equiv (finCongr hlen_sh.symm) _ _ fun i ↦ ?_
          have hget : (shiftIndex (c :: ks) (List.ofFn e))[(i.cast hlen_sh.symm).1] =
              (c :: ks)[i.1] + e i := by
            simp only [shiftIndex, List.getElem_zipWith, List.getElem_ofFn]; rfl
          have hcast : (i.cast hlen_sh.symm).cast hlen_sh = i := Fin.ext rfl
          simp only [eqv, Equiv.coe_fn_mk, Fin.getElem_fin, finCongr_apply, hcast]; rw [hget]
      _ = _ := by
          rw [tsum_fin_eq_tsum_shiftCompositions (c :: ks).length
            (fun e ↦ ENNReal.ofReal (multipleZeta (shiftIndex (c :: ks) e) * x ^ e.sum))]
          refine tsum_congr fun m ↦ ?_
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
            (fun _ _ ↦ mul_nonneg (multipleZeta_nonneg _) (pow_nonneg hx0 m))]
          exact Finset.sum_congr rfl fun e he ↦ by
            rw [((mem_shiftCompositions_iff (c :: ks).length m e).mp he).2]
private lemma connectedSum_lt_top {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {k : List ℕ} (hk : IsAdmissibleIndex k) : connectedSum x (kontsevichWordOfIndex k) [] < ⊤ := by
  cases k with
  | nil =>
    rw [kontsevichWordOfIndex_nil, connectedSum_nil_right hx1, tsum_eq_single 0] <;>
      [simp [wordWeight]; exact fun _ hm ↦ by simp [wordWeight, hm]]
  | cons c ks =>
    rw [connectedSum_nil_right hx1, tsum_wordWeight_kontsevichWordOfIndex hx1 c ks hk.1]
    have hbound : (∑' (n : {n : Fin (c :: ks).length → ℕ // StrictAnti n}),
        ∏ i : Fin (c :: ks).length, factorENN x (c :: ks)[i] (n.1 i + 1)) ≤
        ENNReal.ofReal ((1 / (1 - x)) ^ (c :: ks).length * multipleZeta (c :: ks)) := by
      have h1x_nn : 0 ≤ 1 / (1 - x) := one_div_nonneg.mpr (sub_nonneg.mpr hx1.le)
      rw [multipleZeta_def, ENNReal.ofReal_mul (pow_nonneg h1x_nn _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          (summable_multipleZeta hk.1 hk.2), ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      have hcard : ENNReal.ofReal (1 / (1 - x)) ^ (c :: ks).length =
          ∏ _i : Fin (c :: ks).length, ENNReal.ofReal (1 / (1 - x)) := by simp
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity), ENNReal.ofReal_pow h1x_nn,
        hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      rw [factorENN, ← ENNReal.ofReal_mul h1x_nn]; refine ENNReal.ofReal_le_ofReal ?_
      have hi : 1 ≤ (c :: ks)[i] := hk.1 _ (List.getElem_mem i.2)
      have _ : (1 : ℝ) ≤ (n.1 i + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n.1 i)]
      have hpow : (n.1 i + 1 : ℝ) ^ (c :: ks)[i] =
          (n.1 i + 1 : ℝ) ^ ((c :: ks)[i] - 1) * (n.1 i + 1 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hi]
      rw [one_div_mul_one_div, hpow, Nat.cast_add, Nat.cast_one]
      refine one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hx1) (by positivity)) ?_
      have hpow_pos : 0 < (n.1 i + 1 : ℝ) ^ ((c :: ks)[i] - 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show (1 - x) * (n.1 i + 1 : ℝ) ≤
        (n.1 i + 1 : ℝ) - x by nlinarith) hpow_pos.le]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
private lemma hasSum_ohnoSeries {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {k : List ℕ} (hk : IsAdmissibleIndex k) :
    HasSum
      (fun m : ℕ ↦ (∑ e ∈ shiftCompositions k.length m, multipleZeta (shiftIndex k e)) * x ^ m)
      (connectedSum x (kontsevichWordOfIndex k) []).toReal := by
  let a : ℕ → ℝ :=
    fun m ↦ (∑ e ∈ shiftCompositions k.length m, multipleZeta (shiftIndex k e)) * x ^ m
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ multipleZeta_nonneg _) (pow_nonneg hx0 m)
  have heq := connectedSum_eq_ohnoSeries_ennreal hx0 hx1 hk
  have hlt : (∑' m : ℕ, ENNReal.ofReal (a m)) < ⊤ := heq ▸ connectedSum_lt_top hx0 hx1 hk
  have hsum : Summable a :=
    summable_of_sum_le (c := (∑' m : ℕ, ENNReal.ofReal (a m)).toReal) ha_nn fun s ↦
      (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
        (by rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ ha_nn m)]; exact sum_le_tsum s)
  simpa [show (∑' m : ℕ, a m) = (connectedSum x (kontsevichWordOfIndex k) []).toReal by
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg ha_nn hsum, ENNReal.toReal_ofReal (tsum_nonneg ha_nn)]]
    using hsum.hasSum

/-- **Ohno's Generalized Relation**: For every admissible index `k` and every shift weight `m`,
the sum of `ζ(k + e)` over all weak compositions `e` of `m` of length `k.length` equals the
corresponding sum for the Kontsevich dual index `k*`. -/
theorem ohnoRelation_multipleZeta {k : List ℕ} (hk : IsAdmissibleIndex k) (m : ℕ) :
    (∑ e ∈ shiftCompositions k.length m, multipleZeta (shiftIndex k e)) =
      ∑ f ∈ shiftCompositions (kontsevichDualIndex k).length m,
        multipleZeta (shiftIndex (kontsevichDualIndex k) f) := by
  refine eq_of_hasSum_mul_pow_two_mul
    (a := fun m ↦ ∑ e ∈ shiftCompositions k.length m, multipleZeta (shiftIndex k e))
    (b := fun m ↦ ∑ f ∈ shiftCompositions (kontsevichDualIndex k).length m,
      multipleZeta (shiftIndex (kontsevichDualIndex k) f))
    (g := fun q ↦ (connectedSum (q ^ 2) (kontsevichWordOfIndex k) []).toReal) ?_ ?_ m
  · exact fun {q} hq0 hq1 ↦ by
      simpa [pow_mul] using hasSum_ohnoSeries (sq_nonneg q) (by nlinarith) hk
  · intro q hq0 hq1; have hq2_lt : q ^ 2 < 1 := by nlinarith
    have hcs : connectedSum (q ^ 2) (kontsevichWordOfIndex (kontsevichDualIndex k)) [] =
        connectedSum (q ^ 2) (kontsevichWordOfIndex k) [] := by
      rw [kontsevichWordOfIndex_dualIndex hk,
        ← connectedSum_dualWord hq2_lt (isAdmissibleKontsevichWord_wordOfIndex hk)]
    simpa [pow_mul, hcs] using
      hasSum_ohnoSeries (sq_nonneg q) hq2_lt (isAdmissibleIndex_dualIndex hk)

/-- The finite set of all admissible index tuples of weight `w` and depth `r`. -/
def admissibleIndicesOfWeightDepth (w r : ℕ) : Finset (List ℕ) :=
  if r = 0 then if w = 0 then {[]} else ∅
  else if w < r + 1 then ∅
  else (shiftCompositions r (w - r - 1)).image (shiftIndex (2 :: List.replicate (r - 1) 1))
theorem admissibleIndicesOfWeightDepth_def (w r : ℕ) :
    admissibleIndicesOfWeightDepth w r =
      if r = 0 then if w = 0 then {[]} else ∅
      else if w < r + 1 then ∅
      else (shiftCompositions r (w - r - 1)).image
        (shiftIndex (2 :: List.replicate (r - 1) 1)) := by rfl
private lemma list_sum_sub_one_add_len {ks : List ℕ} (hks : ∀ d ∈ ks, 1 ≤ d) :
    (ks.map (· - 1)).sum + ks.length = ks.sum := by
  induction ks with
  | nil => simp
  | cons b _ ih =>
    have hb := hks b List.mem_cons_self; have h1 := ih fun d hd ↦ hks d (List.mem_cons_of_mem b hd)
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
private lemma shiftIndex_base_eq {r : ℕ} (hr : 1 ≤ r) {k : List ℕ}
    (hk : IsAdmissibleIndex k) (hlen : k.length = r) :
    ∃ e : List ℕ, e.length = r ∧ e.sum = k.sum - r - 1 ∧
      shiftIndex (2 :: List.replicate (r - 1) 1) e = k := by
  cases k with
  | nil => simp at hlen; omega
  | cons a ks =>
    rw [isAdmissibleIndex_cons] at hk; simp only [List.length_cons] at hlen
    have hms := list_sum_sub_one_add_len hk.2
    refine ⟨(a - 2) :: ks.map (· - 1), by simp; omega, by simp only [List.sum_cons]; omega, ?_⟩
    rw [shiftIndex_cons]; refine congrArg₂ List.cons (by omega) ?_
    refine List.ext_getElem (by simp [shiftIndex]; omega) fun i _ hi2 ↦ ?_
    simp only [shiftIndex_def, List.getElem_zipWith, List.getElem_replicate, List.getElem_map]
    have h1 := hk.2 _ (List.getElem_mem hi2); omega
theorem mem_admissibleIndicesOfWeightDepth_iff (w r : ℕ) (k : List ℕ) :
    k ∈ admissibleIndicesOfWeightDepth w r ↔
      IsAdmissibleIndex k ∧ k.length = r ∧ k.sum = w := by
  rw [admissibleIndicesOfWeightDepth_def]; split_ifs with hr0 hw0 hlt
  · subst hr0 hw0; simp only [Finset.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨_, hlen, _⟩ ↦ List.eq_nil_of_length_eq_zero hlen⟩
  · subst hr0; simp only [Finset.notMem_empty, false_iff, not_and]
    intro _ hlen hsum; rw [List.eq_nil_of_length_eq_zero hlen] at hsum; exact hw0 hsum.symm
  · simp only [Finset.notMem_empty, false_iff, not_and]; intro hk hlen hsum
    cases k with | nil => simp at hlen; exact hr0 hlen.symm | cons _ ks =>
      rw [isAdmissibleIndex_cons] at hk; have hms := list_sum_sub_one_add_len hk.2
      simp only [List.length_cons, List.sum_cons] at hlen hsum; omega
  · simp only [Finset.mem_image, mem_shiftCompositions_iff]
    have hbase_adm : IsAdmissibleIndex (2 :: List.replicate (r - 1) 1) := by simp
    have hbase_len : (2 :: List.replicate (r - 1) 1).length = r := by simp; omega
    have hbase_sum : (2 :: List.replicate (r - 1) 1).sum = r + 1 := by simp; omega
    refine ⟨by rintro ⟨e, ⟨hl, hs⟩, rfl⟩; exact ⟨isAdmissibleIndex_shiftIndex hbase_adm (by omega),
      by rw [shiftIndex_length, hbase_len, hl, min_self],
      by rw [shiftIndex_sum (by omega), hbase_sum, hs]; omega⟩, fun ⟨hk, hlen, hsum⟩ ↦ ?_⟩
    obtain ⟨e, helen, hesum, heq⟩ := shiftIndex_base_eq (Nat.pos_of_ne_zero hr0) hk hlen
    exact ⟨e, ⟨helen, by rw [hesum, hsum]⟩, heq⟩
theorem two_one_mem_admissibleIndicesOfWeightDepth :
    [2, 1] ∈ admissibleIndicesOfWeightDepth 3 2 := by
  simp [mem_admissibleIndicesOfWeightDepth_iff]
theorem one_two_notMem_admissibleIndicesOfWeightDepth :
    [1, 2] ∉ admissibleIndicesOfWeightDepth 3 2 := by
  simp [mem_admissibleIndicesOfWeightDepth_iff]
private lemma shiftIndex_injective_on_len {b : List ℕ} :
    ∀ {e₁ e₂ : List ℕ}, e₁.length = b.length → e₂.length = b.length →
      shiftIndex b e₁ = shiftIndex b e₂ → e₁ = e₂ := by
  induction b with
  | nil =>
    intro _ _ h1 h2 _; rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | cons _ _ ih =>
    intro e₁ e₂ h1 h2 heq
    cases e₁ with | nil => simp at h1 | cons _ _ =>
      cases e₂ with | nil => simp at h2 | cons _ _ =>
        simp only [shiftIndex_cons, List.cons.injEq] at heq
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        exact congrArg₂ List.cons (by omega) (ih h1 h2 heq.2)

/-- **Granville–Zagier Fixed-Weight, Fixed-Depth Sum Theorem**: For all `1 ≤ r < w`, the sum of
all admissible multiple zeta values of weight `w` and depth `r` equals `ζ(w)`. -/
theorem granvilleZagier_mzvFixedWeightDepth_sumEqZeta {w r : ℕ} (hr : 1 ≤ r) (hrw : r < w) :
    (∑ k ∈ admissibleIndicesOfWeightDepth w r, multipleZeta k) = multipleZeta [w] := by
  rw [admissibleIndicesOfWeightDepth_def, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  let k₀ : List ℕ := 2 :: List.replicate (r - 1) 1
  have hk₀_adm : IsAdmissibleIndex k₀ := by simp [k₀]
  have hk₀_len : k₀.length = r := by simp [k₀]; omega
  rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ heq ↦ shiftIndex_injective_on_len
    (by have := ((mem_shiftCompositions_iff r (w - r - 1) e₁).mp he₁).1; simp; omega)
    (by have := ((mem_shiftCompositions_iff r (w - r - 1) e₂).mp he₂).1; simp; omega) heq)]
  have hohno := ohnoRelation_multipleZeta hk₀_adm (w - r - 1)
  rw [hk₀_len] at hohno; rw [hohno, show kontsevichDualIndex k₀ = [r + 1] by
    rw [show k₀ = 2 :: List.replicate (r - 1) 1 from rfl,
      kontsevichDualIndex_two_cons_replicate_one (r - 1)]; congr 1; omega]
  have hcomp1 : shiftCompositions 1 (w - r - 1) = {[w - r - 1]} := by
    ext f; simp only [mem_shiftCompositions_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hl, hs⟩ ↦ ?_, by rintro rfl; simp⟩
    cases f with | nil => simp at hl | cons _ t =>
      simp only [List.length_cons] at hl
      rw [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)] at hs ⊢; simpa using hs
  simp only [List.length_singleton, hcomp1, Finset.sum_singleton, shiftIndex_cons,
    shiftIndex_nil_left]; congr 2; omega

/-! ### Part 5: Zagier's `ζ(2, …, 2) = π^{2n} / (2n + 1)!` and Recurrence -/

/-- The generating function of `ζ(2, …, 2)` is `sin(π q) / (π q)` on `(0, 1)`. -/
theorem zagierZetaTwoTwoN_generatingFunction {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * multipleZeta (List.replicate m 2) * q ^ (2 * m))
      (Real.sin (Real.pi * q) / (Real.pi * q)) :=
  hasSum_neg_one_pow_mul_multipleZeta_replicate_two_real_sin hq0 hq1

/-- Zagier's exact evaluation `ζ(2, …, 2) = π^{2n} / (2n + 1)!` together with the adjacent-depth
recurrence `(2n + 2)(2n + 3) ζ(2_{n+1}) = π² ζ(2_n)`. -/
theorem zagierZetaTwoTwoN_rationalPiPow_recurrence (n : ℕ) :
    multipleZeta (List.replicate n 2) = Real.pi ^ (2 * n) / ((2 * n + 1).factorial : ℝ) ∧
    ((2 * n + 2 : ℝ) * (2 * n + 3 : ℝ)) * multipleZeta (List.replicate (n + 1) 2) =
      Real.pi ^ 2 * multipleZeta (List.replicate n 2) := by
  have h0 := multipleZeta_replicate_two n; have h1 := multipleZeta_replicate_two (n + 1)
  refine ⟨h0, ?_⟩; rw [h0, h1]
  have hfac : ((2 * (n + 1) + 1).factorial : ℝ) =
      ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) * ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast (show (2 * (n + 1) + 1).factorial =
        (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]; ring)
  rw [hfac, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n + 1)),
    show (2 * n + 2 : ℝ) ≠ 0 by positivity, show (2 * n + 3 : ℝ) ≠ 0 by positivity]
theorem zagierZetaTwoTwoN_zero : multipleZeta (List.replicate 0 2) = 1 := by simp
theorem zagierZetaTwoTwoN_one : multipleZeta [2] = Real.pi ^ 2 / 6 := by
  simpa [Nat.factorial] using (zagierZetaTwoTwoN_rationalPiPow_recurrence 1).1
theorem zagierZetaTwoTwoN_two : multipleZeta [2, 2] = Real.pi ^ 4 / 120 := by
  have h := (zagierZetaTwoTwoN_rationalPiPow_recurrence 2).1
  norm_num [List.replicate, Nat.factorial] at h ⊢; exact h
end
end PaperLib.NumberTheory.OhnoKummerPocklington
