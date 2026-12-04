module

public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Permutation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Extreme

/-!
# Peeling Sequences of Finite Point Sets in Euclidean Space

This module develops, strictly under standard Lean axioms, the combinatorial geometry of
convex-hull peeling sequences (shellings by successive extreme-point deletions) for finite point
configurations $P \subset \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`:

1. **Peeling chains and peeling sequences**: `EuclideanSpace.IsPeelingChain` and
   `EuclideanSpace.IsPeelingSequence`, step-by-step characterization
   `EuclideanSpace.isPeelingSequence_iff_forall_step`, tail heredity, and affine-equivalence
   invariance `EuclideanSpace.IsPeelingSequence.map_affineEquiv_iff`.
2. **Peeling sequence enumeration and counts**: `EuclideanSpace.peelingSequences` and
   `EuclideanSpace.peelingCount`, small-set evaluations (`0`, `1`, `2` points), factorial upper
   bound `EuclideanSpace.peelingCount_le_factorial`, equality `P.card.factorial` for
   general-position sets of size at most $d + 1$
   (`EuclideanSpace.peelingCount_eq_factorial_of_card_le`), unconditional positivity
   `EuclideanSpace.peelingCount_pos` via Krein--Milman, affine-equivalence invariance
   `EuclideanSpace.peelingCount_map_affineEquiv`, point-insertion monotonicity
   `EuclideanSpace.peelingCount_le_insert`, and the exact one-dimensional evaluation
   `EuclideanSpace.peelingCount_dim_one` ($\mathrm{peel}(P) = 2^{|P|-1}$ for $|P| \ge 1$).
3. **Minimum peeling count and open lower-bound conjecture**: `EuclideanSpace.minPeelingCount`,
   realization via moment-curve configurations `EuclideanSpace.exists_eq_minPeelingCount`,
   positivity `EuclideanSpace.one_le_minPeelingCount`, exact dimension-$1$ formula
   `EuclideanSpace.minPeelingCount_one`, the open exponential lower-bound conjecture
   `EuclideanSpace.PeelingLowerBoundConjecture` (Dumitrescu--Tóth 2023; Simon 2025), and its
   dimension-$1$ refutation `EuclideanSpace.not_peelingLowerBoundConjecture_one`.

## Main declarations

* `EuclideanSpace.IsPeelingChain`, `EuclideanSpace.isPeelingChain_nil`,
  `EuclideanSpace.isPeelingChain_cons`, `EuclideanSpace.IsPeelingChain.tail`
* `EuclideanSpace.IsPeelingSequence`, `EuclideanSpace.isPeelingSequence_def`,
  `EuclideanSpace.isPeelingSequence_iff`, `EuclideanSpace.IsPeelingSequence.length_eq`,
  `EuclideanSpace.IsPeelingSequence.mem_toFinset`, `EuclideanSpace.IsPeelingSequence.tail`,
  `EuclideanSpace.isPeelingSequence_iff_forall_step`,
  `EuclideanSpace.IsPeelingSequence.map_affineEquiv_iff`
* `EuclideanSpace.peelingSequences`, `EuclideanSpace.mem_peelingSequences_iff`
* `EuclideanSpace.peelingCount`, `EuclideanSpace.peelingCount_def`,
  `EuclideanSpace.peelingCount_empty`, `EuclideanSpace.peelingCount_singleton`,
  `EuclideanSpace.peelingCount_pair`, `EuclideanSpace.peelingCount_le_factorial`,
  `EuclideanSpace.peelingCount_eq_factorial_of_card_le`, `EuclideanSpace.peelingCount_pos`,
  `EuclideanSpace.peelingCount_map_affineEquiv`, `EuclideanSpace.peelingCount_le_insert`,
  `EuclideanSpace.peelingCount_dim_one`
* `EuclideanSpace.minPeelingCount`, `EuclideanSpace.minPeelingCount_def`,
  `EuclideanSpace.minPeelingCount_le_peelingCount`, `EuclideanSpace.exists_eq_minPeelingCount`,
  `EuclideanSpace.one_le_minPeelingCount`, `EuclideanSpace.minPeelingCount_one`
* `EuclideanSpace.PeelingLowerBoundConjecture`, `EuclideanSpace.peelingLowerBoundConjecture_def`,
  `EuclideanSpace.peelingLowerBoundConjecture_iff`,
  `EuclideanSpace.not_peelingLowerBoundConjecture_one`
-/

public section

namespace EuclideanSpace

open Finset Set PaperLib.EuclideanSpace

section PeelingChainAndSequence

/-- A list `π` of points in `EuclideanSpace ℝ (Fin d)` is a **peeling chain** if each entry is
an extreme point of the convex hull of itself and all remaining entries. -/
def IsPeelingChain {d : ℕ} : List (EuclideanSpace ℝ (Fin d)) → Prop
  | [] => True
  | x :: xs =>
      x ∈ (convexHull ℝ (insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin d))))).extremePoints
        ℝ ∧ IsPeelingChain xs

/-- The empty list is a peeling chain. -/
@[simp]
theorem isPeelingChain_nil {d : ℕ} : IsPeelingChain (d := d) [] :=
  trivial

/-- Definitional unfolding of `EuclideanSpace.IsPeelingChain` on `x :: xs`. -/
theorem isPeelingChain_cons_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (xs : List (EuclideanSpace ℝ (Fin d))) :
    IsPeelingChain (x :: xs) ↔
      x ∈ (convexHull ℝ
        (insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ ∧
        IsPeelingChain xs :=
  Iff.rfl

/-- Simplification characterization of `EuclideanSpace.IsPeelingChain` on `x :: xs`. -/
@[simp, grind =]
theorem isPeelingChain_cons {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (xs : List (EuclideanSpace ℝ (Fin d))) :
    IsPeelingChain (x :: xs) ↔
      x ∈ (convexHull ℝ (insert x {y | y ∈ xs})).extremePoints ℝ ∧ IsPeelingChain xs := by
  simp [isPeelingChain_cons_def]

/-- Every tail of a peeling chain is a peeling chain. -/
theorem IsPeelingChain.tail {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {xs : List (EuclideanSpace ℝ (Fin d))} (h : IsPeelingChain (x :: xs)) :
    IsPeelingChain xs :=
  ((isPeelingChain_cons_def x xs).mp h).2

/-- A list `π` is a **peeling sequence** of a finite set `P ⊂ ℝ^d` if `π` has no duplicates,
its elements form `P`, and `π` is a peeling chain. -/
def IsPeelingSequence {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (π : List (EuclideanSpace ℝ (Fin d))) : Prop :=
  π.Nodup ∧ π.toFinset = P ∧ IsPeelingChain π

/-- Definitional unfolding of `EuclideanSpace.IsPeelingSequence`. -/
theorem isPeelingSequence_def {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (π : List (EuclideanSpace ℝ (Fin d))) :
    IsPeelingSequence P π = (π.Nodup ∧ π.toFinset = P ∧ IsPeelingChain π) := by
  unfold IsPeelingSequence
  rfl

/-- Characterization of `EuclideanSpace.IsPeelingSequence`. -/
@[simp, grind =]
theorem isPeelingSequence_iff {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {π : List (EuclideanSpace ℝ (Fin d))} :
    IsPeelingSequence P π ↔ π.Nodup ∧ π.toFinset = P ∧ IsPeelingChain π := by
  rw [isPeelingSequence_def]

/-- Any peeling sequence of `P` has length equal to `P.card`. -/
theorem IsPeelingSequence.length_eq {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {π : List (EuclideanSpace ℝ (Fin d))} (h : IsPeelingSequence P π) :
    π.length = P.card := by
  have hnd : π.Nodup := (isPeelingSequence_iff.mp h).1
  have htf : π.toFinset = P := (isPeelingSequence_iff.mp h).2.1
  rw [← List.toFinset_card_of_nodup hnd, htf]

/-- Membership in a peeling sequence `π` of `P` coincides with membership in `P`. -/
theorem IsPeelingSequence.mem_toFinset {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {π : List (EuclideanSpace ℝ (Fin d))} (h : IsPeelingSequence P π)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ π ↔ x ∈ P := by
  have htf : π.toFinset = P := (isPeelingSequence_iff.mp h).2.1
  rw [← List.mem_toFinset, htf]

/-- Removing the head of a peeling sequence for `P` yields a peeling sequence for `P.erase x`. -/
theorem IsPeelingSequence.tail {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {xs : List (EuclideanSpace ℝ (Fin d))}
    (h : IsPeelingSequence P (x :: xs)) :
    IsPeelingSequence (P.erase x) xs := by
  rcases isPeelingSequence_iff.mp h with ⟨hnd, htf, hch⟩
  rw [List.nodup_cons] at hnd
  refine isPeelingSequence_iff.mpr ⟨hnd.2, ?_, hch.tail⟩
  rw [← htf, List.toFinset_cons, Finset.erase_insert]
  simpa using hnd.1

private lemma isPeelingChain_iff_forall_step {d : ℕ}
    (π : List (EuclideanSpace ℝ (Fin d))) :
    π.Nodup → ∀ P : Finset (EuclideanSpace ℝ (Fin d)), π.toFinset = P →
      (IsPeelingChain π ↔
        ∀ k : Fin π.length,
          π[k] ∈ (convexHull ℝ
            ((P \ (π.take k.1).toFinset : Finset (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ) := by
  induction π with
  | nil =>
    intro _ P _
    simp
  | cons x xs ih =>
    intro hnd P htf
    rw [List.nodup_cons] at hnd
    have hP_eq : P = insert x xs.toFinset := by
      rw [← htf, List.toFinset_cons]
    have hx_not_xs : x ∉ xs.toFinset := by
      simpa using hnd.1
    rw [isPeelingChain_cons_def]
    constructor
    · intro ⟨hx_ext, hxs⟩ k
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · have hs : P \ ((x :: xs).take (0 : Fin (x :: xs).length).1).toFinset =
            insert x xs.toFinset := by
          simp [hP_eq]
        rw [hs, Finset.coe_insert]
        exact hx_ext
      · have hsub : P \ ((x :: xs).take i.succ.1).toFinset =
            xs.toFinset \ (xs.take i.1).toFinset := by
          ext y
          simp only [Fin.val_succ, List.take_succ_cons, List.toFinset_cons, Finset.mem_sdiff,
            Finset.mem_insert, hP_eq]
          rcases eq_or_ne y x with rfl | hyx
          · simp [hx_not_xs]
          · simp [hyx]
        have ih_inst := (ih hnd.2 xs.toFinset rfl).mp hxs i
        have helem : (x :: xs)[i.succ] = xs[i] := rfl
        rw [helem, hsub]
        exact ih_inst
    · intro hforall
      refine ⟨?_, ?_⟩
      · have h0 := hforall 0
        have hs : P \ ((x :: xs).take (0 : Fin (x :: xs).length).1).toFinset =
            insert x xs.toFinset := by
          simp [hP_eq]
        rw [hs, Finset.coe_insert] at h0
        exact h0
      · refine (ih hnd.2 xs.toFinset rfl).mpr fun i ↦ ?_
        have hi := hforall i.succ
        have hsub : P \ ((x :: xs).take i.succ.1).toFinset =
            xs.toFinset \ (xs.take i.1).toFinset := by
          ext y
          simp only [Fin.val_succ, List.take_succ_cons, List.toFinset_cons, Finset.mem_sdiff,
            Finset.mem_insert, hP_eq]
          rcases eq_or_ne y x with rfl | hyx
          · simp [hx_not_xs]
          · simp [hyx]
        have helem : (x :: xs)[i.succ] = xs[i] := rfl
        rw [helem, hsub] at hi
        exact hi

/-- Stepwise characterization of `EuclideanSpace.IsPeelingSequence`: `π` is a peeling sequence of
`P` iff `π` is duplicate-free with elements `P` and every entry `π[k]` is an extreme point of the
convex hull of `P` minus the prefix `π.take k`. -/
theorem isPeelingSequence_iff_forall_step {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} {π : List (EuclideanSpace ℝ (Fin d))} :
    IsPeelingSequence P π ↔
      π.Nodup ∧ π.toFinset = P ∧
        ∀ k : Fin π.length,
          π[k] ∈ (convexHull ℝ
            ((P \ (π.take k.1).toFinset : Finset (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ := by
  rw [isPeelingSequence_iff]
  constructor
  · rintro ⟨hnd, htf, hch⟩
    exact ⟨hnd, htf, (isPeelingChain_iff_forall_step π hnd P htf).mp hch⟩
  · rintro ⟨hnd, htf, hstep⟩
    exact ⟨hnd, htf, (isPeelingChain_iff_forall_step π hnd P htf).mpr hstep⟩

private lemma image_extremePoints_affineEquiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (T : E ≃ᵃ[ℝ] F) (s : Set E) :
    T '' s.extremePoints ℝ = (T '' s).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  have hseg : ∀ a b : E, T '' openSegment ℝ a b = openSegment ℝ (T a) (T b) :=
    fun a b ↦ image_openSegment ℝ T.toAffineMap a b
  simp only [mem_extremePoints, T.injective.mem_set_image, T.surjective.forall,
    ← hseg, T.injective.eq_iff]

private lemma isPeelingChain_map_affineEquiv_iff {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (π : List (EuclideanSpace ℝ (Fin d))) :
    IsPeelingChain (π.map T) ↔ IsPeelingChain π := by
  induction π with
  | nil =>
    simp
  | cons x xs ih =>
    rw [List.map_cons, isPeelingChain_cons_def, isPeelingChain_cons_def, ih]
    have himg : insert (T x) ((xs.map T).toFinset : Set (EuclideanSpace ℝ (Fin d))) =
        T '' insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin d))) := by
      ext y
      simp [Set.mem_image]
    have hconv : T '' convexHull ℝ (insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin d)))) =
        convexHull ℝ (T '' insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin d)))) :=
      AffineMap.image_convexHull T.toAffineMap _
    rw [himg, ← hconv, ← image_extremePoints_affineEquiv T, T.injective.mem_set_image]

/-- An affine equivalence `T` preserves and reflects peeling sequences. -/
theorem IsPeelingSequence.map_affineEquiv_iff {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Finset (EuclideanSpace ℝ (Fin d))) (π : List (EuclideanSpace ℝ (Fin d))) :
    IsPeelingSequence (P.map T.toEquiv.toEmbedding) (π.map T) ↔ IsPeelingSequence P π := by
  rw [isPeelingSequence_iff, isPeelingSequence_iff, List.nodup_map_iff T.injective,
    isPeelingChain_map_affineEquiv_iff]
  have htf : (π.map T).toFinset = P.map T.toEquiv.toEmbedding ↔ π.toFinset = P := by
    constructor
    · intro h
      ext x
      have hx : T x ∈ (π.map T).toFinset ↔ T x ∈ P.map T.toEquiv.toEmbedding := by rw [h]
      simpa [T.injective.eq_iff] using hx
    · intro h
      ext y
      obtain ⟨x, rfl⟩ := T.surjective y
      have hx : x ∈ π.toFinset ↔ x ∈ P := by rw [h]
      simpa [T.injective.eq_iff] using hx
  rw [htf]

end PeelingChainAndSequence


section PeelingSequencesAndCount

private lemma mem_permutations_finset_toList_iff {α : Type*} [DecidableEq α]
    (P : Finset α) (π : List α) :
    π ∈ P.toList.permutations ↔ π.Nodup ∧ π.toFinset = P := by
  rw [List.mem_permutations]
  constructor
  · intro hperm
    refine ⟨hperm.nodup_iff.mpr P.nodup_toList, ?_⟩
    ext x
    simp only [List.mem_toFinset]
    rw [hperm.mem_iff, Finset.mem_toList]
  · rintro ⟨hnd, htf⟩
    refine (List.perm_ext_iff_of_nodup hnd P.nodup_toList).mpr fun x ↦ ?_
    rw [← List.mem_toFinset, htf, Finset.mem_toList]

/-- The finite set of all peeling sequences of a finite point set `P` in `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def peelingSequences {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (List (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact P.toList.permutations.toFinset.filter (IsPeelingSequence P)

/-- Membership in `EuclideanSpace.peelingSequences P` characterizes peeling sequences of `P`. -/
@[simp, grind =]
theorem mem_peelingSequences_iff {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (π : List (EuclideanSpace ℝ (Fin d))) :
    π ∈ peelingSequences P ↔ IsPeelingSequence P π := by
  classical
  unfold peelingSequences
  rw [Finset.mem_filter, List.mem_toFinset, mem_permutations_finset_toList_iff]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro h
    exact ⟨⟨(isPeelingSequence_iff.mp h).1, (isPeelingSequence_iff.mp h).2.1⟩, h⟩

/-- The number of peeling sequences of a finite point set `P` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def peelingCount {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (peelingSequences P).card

/-- Definitional unfolding of `EuclideanSpace.peelingCount`. -/
theorem peelingCount_def {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    peelingCount P = (peelingSequences P).card := by
  unfold peelingCount
  rfl

/-- The empty point set has a unique peeling sequence `[]`, so `peelingCount ∅ = 1`. -/
@[simp]
theorem peelingCount_empty (d : ℕ) :
    peelingCount (∅ : Finset (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hseq : peelingSequences (∅ : Finset (EuclideanSpace ℝ (Fin d))) = {[]} := by
    ext π
    rw [mem_peelingSequences_iff, Finset.mem_singleton, isPeelingSequence_iff]
    constructor
    · rintro ⟨_, htf, _⟩
      cases π with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ (∅ : Finset (EuclideanSpace ℝ (Fin d))) := by
          rw [← htf]
          simp
        simp at hx
    · rintro rfl
      simp
  rw [peelingCount_def, hseq, Finset.card_singleton]

/-- Every singleton point set `{x}` has a unique peeling sequence `[x]`, so `peelingCount {x} = 1`.
-/
@[simp]
theorem peelingCount_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    peelingCount ({x} : Finset (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hseq : peelingSequences ({x} : Finset (EuclideanSpace ℝ (Fin d))) = {[x]} := by
    ext π
    rw [mem_peelingSequences_iff, Finset.mem_singleton, isPeelingSequence_iff]
    constructor
    · rintro ⟨hnd, htf, _⟩
      have hlen : π.length = 1 := by
        rw [← List.toFinset_card_of_nodup hnd, htf, Finset.card_singleton]
      rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
      have ha : a ∈ ({x} : Finset (EuclideanSpace ℝ (Fin d))) := by
        rw [← htf]
        simp
      rw [Finset.mem_singleton] at ha
      subst ha
      rfl
    · rintro rfl
      refine ⟨by simp, by simp, ?_⟩
      simp [isPeelingChain_cons]
  rw [peelingCount_def, hseq, Finset.card_singleton]

private lemma mem_extremePoints_convexHull_of_affineIndependent {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    x ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ := by
  have hext := hS.isExtreme_convexHull ({⟨x, hx⟩} : Set S)
  have hrange : Set.range ((↑) : S → EuclideanSpace ℝ (Fin d)) = (S : Set _) :=
    Subtype.range_coe
  have himg : ((↑) : S → EuclideanSpace ℝ (Fin d)) '' ({⟨x, hx⟩} : Set S) = {x} := by
    simp
  rw [hrange, himg, convexHull_singleton] at hext
  exact isExtreme_singleton.mp hext

/-- Any pair of distinct points `{x, y}` has exactly two peeling sequences `[x, y]` and `[y, x]`.
-/
theorem peelingCount_pair {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    peelingCount ({x, y} : Finset (EuclideanSpace ℝ (Fin d))) = 2 := by
  have hS : ∀ {a b : EuclideanSpace ℝ (Fin d)}, a ≠ b →
      a ∈ (convexHull ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ := by
    intro a b hab
    let p : Fin 2 → EuclideanSpace ℝ (Fin d) := ![a, b]
    have hp : AffineIndependent ℝ p := by
      rw [affineIndependent_iff_of_fintype]
      intro w hw hsum i
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw a,
        Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two] at hsum
      rw [Fin.sum_univ_two] at hw
      have hw0 : w 0 = -w 1 := by linarith
      have hw1 : w 1 • (b - a) = 0 := by simpa [p] using hsum
      rcases smul_eq_zero.mp hw1 with h0 | hba
      · fin_cases i <;> simp [hw0, h0]
      · exact absurd (eq_of_sub_eq_zero hba).symm hab
    have hext := hp.isExtreme_convexHull ({0} : Set (Fin 2))
    have hrange : Set.range p = ({a, b} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext z
      simp [p, or_comm]
    have himg : p '' ({0} : Set (Fin 2)) = {a} := by
      simp [p]
    rw [hrange, himg, convexHull_singleton] at hext
    exact isExtreme_singleton.mp hext
  have hseq : peelingSequences ({x, y} : Finset (EuclideanSpace ℝ (Fin d))) = {[x, y], [y, x]} := by
    ext π
    rw [mem_peelingSequences_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases isPeelingSequence_iff.mp h with ⟨hnd, htf, _⟩
      have hperm : List.Perm π [x, y] := by
        refine (List.perm_ext_iff_of_nodup hnd (by simp [hxy])).mpr fun z ↦ ?_
        rw [← List.mem_toFinset, htf]
        simp
      exact List.perm_pair.mp hperm
    · rintro (rfl | rfl)
      · refine isPeelingSequence_iff.mpr ⟨by simp [hxy], ?_, ?_⟩
        · ext z
          simp
        · rw [isPeelingChain_cons_def]
          refine ⟨?_, ?_⟩
          · simpa using hS hxy
          · simp [isPeelingChain_cons]
      · refine isPeelingSequence_iff.mpr ⟨by simp [hxy.symm], ?_, ?_⟩
        · ext z
          simp [or_comm]
        · rw [isPeelingChain_cons_def]
          refine ⟨?_, ?_⟩
          · simpa using hS hxy.symm
          · simp [isPeelingChain_cons]
  have hne : ([x, y] : List (EuclideanSpace ℝ (Fin d))) ≠ [y, x] := by
    intro h
    exact hxy (List.cons.inj h).1
  rw [peelingCount_def, hseq, Finset.card_pair hne]

/-- The number of peeling sequences of `P` is at most `P.card.factorial`. -/
theorem peelingCount_le_factorial {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    peelingCount P ≤ P.card.factorial := by
  classical
  have hsub : peelingSequences P ⊆ P.toList.permutations.toFinset := by
    intro π hπ
    rw [mem_peelingSequences_iff] at hπ
    rw [List.mem_toFinset, mem_permutations_finset_toList_iff]
    exact ⟨(isPeelingSequence_iff.mp hπ).1, (isPeelingSequence_iff.mp hπ).2.1⟩
  calc
    peelingCount P = (peelingSequences P).card := peelingCount_def P
    _ ≤ P.toList.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.toList.permutations.length := List.toFinset_card_le _
    _ = P.toList.length.factorial := List.length_permutations _
    _ = P.card.factorial := by rw [Finset.length_toList]

/-- If `P` is in general position and `P.card ≤ d + 1`, then every permutation of `P` is a
peeling sequence, so `peelingCount P = P.card.factorial`. -/
theorem peelingCount_eq_factorial_of_card_le {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsInGeneralPositionSet P)
    (hcard : P.card ≤ d + 1) :
    peelingCount P = P.card.factorial := by
  have hchain : ∀ π : List (EuclideanSpace ℝ (Fin d)),
      π.Nodup → π.toFinset ⊆ P → IsPeelingChain π := by
    intro π
    induction π with
    | nil =>
      intro _ _
      exact isPeelingChain_nil
    | cons x xs ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      let S : Finset (EuclideanSpace ℝ (Fin d)) := insert x xs.toFinset
      have hxsub : S ⊆ P := by
        simpa [S, List.toFinset_cons] using hsub
      have hxcard : S.card ≤ d + 1 :=
        (Finset.card_le_card hxsub).trans hcard
      have haf : AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)) :=
        isInGeneralPositionSet_iff.mp hgp S hxsub hxcard
      have hx_ext := mem_extremePoints_convexHull_of_affineIndependent haf
        (Finset.mem_insert_self x xs.toFinset)
      have hxs_sub : xs.toFinset ⊆ P :=
        (Finset.subset_insert x xs.toFinset).trans hxsub
      rw [isPeelingChain_cons_def]
      exact ⟨by simpa [S] using hx_ext, ih hnd.2 hxs_sub⟩
  have hseq : peelingSequences P = P.toList.permutations.toFinset := by
    ext π
    rw [mem_peelingSequences_iff, List.mem_toFinset, mem_permutations_finset_toList_iff,
      isPeelingSequence_iff]
    constructor
    · exact fun ⟨hnd, htf, _⟩ ↦ ⟨hnd, htf⟩
    · rintro ⟨hnd, htf⟩
      exact ⟨hnd, htf, hchain π hnd (by rw [htf])⟩
  have hnodup : P.toList.permutations.Nodup :=
    List.nodup_permutations _ P.nodup_toList
  rw [peelingCount_def, hseq, List.toFinset_card_of_nodup hnodup, List.length_permutations,
    Finset.length_toList]

/-- Every finite point set `P` in `EuclideanSpace ℝ (Fin d)` admits at least one peeling sequence.
-/
theorem peelingCount_pos {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    0 < peelingCount P := by
  classical
  suffices h : ∀ n : ℕ, ∀ Q : Finset (EuclideanSpace ℝ (Fin d)), Q.card = n →
      ∃ π, π ∈ peelingSequences Q by
    obtain ⟨π, hπ⟩ := h P.card P rfl
    exact Finset.card_pos.mpr ⟨π, hπ⟩
  intro n
  induction n with
  | zero =>
    intro Q hQ
    rw [Finset.card_eq_zero] at hQ
    subst hQ
    refine ⟨[], (mem_peelingSequences_iff _ _).mpr ?_⟩
    simp
  | succ m ih =>
    intro Q hQ
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    have hKcomp : IsCompact (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
      Q.finite_toSet.isCompact_convexHull ℝ
    have hKne : (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
      hQne.to_set.convexHull
    obtain ⟨x, hx_ext⟩ := hKcomp.extremePoints_nonempty hKne
    have hxQ : x ∈ Q := extremePoints_convexHull_subset hx_ext
    have hcard_erase : (Q.erase x).card = m := by
      rw [Finset.card_erase_of_mem hxQ, hQ]
      rfl
    obtain ⟨xs, hxs⟩ := ih (Q.erase x) hcard_erase
    rw [mem_peelingSequences_iff, isPeelingSequence_iff] at hxs
    rcases hxs with ⟨hnd, htf, hch⟩
    have hx_notMem : x ∉ xs := by
      intro hmem
      have : x ∈ Q.erase x := by
        rw [← htf, List.mem_toFinset]
        exact hmem
      exact (Finset.notMem_erase x Q) this
    refine ⟨x :: xs, (mem_peelingSequences_iff _ _).mpr ?_⟩
    rw [isPeelingSequence_iff, List.nodup_cons, List.toFinset_cons, htf,
      Finset.insert_erase hxQ, isPeelingChain_cons_def]
    refine ⟨⟨hx_notMem, hnd⟩, rfl, ?_, hch⟩
    have hset : insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin d))) =
        (Q : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← Finset.coe_insert, htf, Finset.insert_erase hxQ]
    rw [hset]
    exact hx_ext

/-- The peeling count is invariant under any affine equivalence of `EuclideanSpace ℝ (Fin d)`. -/
theorem peelingCount_map_affineEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    peelingCount (P.map T.toEquiv.toEmbedding) = peelingCount P := by
  have hinj : Function.Injective (List.map (T : EuclideanSpace ℝ (Fin d) → _)) :=
    List.map_injective_iff.mpr T.injective
  let f : List (EuclideanSpace ℝ (Fin d)) ↪ List (EuclideanSpace ℝ (Fin d)) :=
    ⟨List.map T, hinj⟩
  have hseq : peelingSequences (P.map T.toEquiv.toEmbedding) = (peelingSequences P).map f := by
    ext π'
    rw [mem_peelingSequences_iff, Finset.mem_map]
    constructor
    · intro h
      refine ⟨π'.map T.symm, ?_, ?_⟩
      · rw [mem_peelingSequences_iff, ← IsPeelingSequence.map_affineEquiv_iff T]
        have hcomp : (π'.map T.symm).map T = π' := by
          simp [List.map_map, Function.comp_def]
        simpa [hcomp] using h
      · simp [f, List.map_map, Function.comp_def]
    · rintro ⟨π, hπ, rfl⟩
      rw [mem_peelingSequences_iff] at hπ
      exact (IsPeelingSequence.map_affineEquiv_iff T P π).mpr hπ
  rw [peelingCount_def, peelingCount_def, hseq, Finset.card_map]

private lemma convexHull_insert_eq_of_notMem_extremePoints {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite)
    (hx : x ∉ (convexHull ℝ (insert x S)).extremePoints ℝ) :
    convexHull ℝ (insert x S) = convexHull ℝ S := by
  refine Subset.antisymm ?_
    (convexHull_min (Set.Subset.trans (Set.subset_insert x S) (subset_convexHull ℝ _))
      (convex_convexHull ℝ _))
  have hKcomp : IsCompact (convexHull ℝ (insert x S)) :=
    (hS.insert x).isCompact_convexHull ℝ
  have hSclosed : IsClosed (convexHull ℝ S) := (hS.isCompact_convexHull ℝ).isClosed
  have hext_sub : (convexHull ℝ (insert x S)).extremePoints ℝ ⊆ S := by
    intro y hy
    rcases extremePoints_convexHull_subset hy with rfl | hyS
    · exact absurd hy hx
    · exact hyS
  rw [← closure_convexHull_extremePoints hKcomp (convex_convexHull ℝ _)]
  exact closure_minimal
    (convexHull_min (Set.Subset.trans hext_sub (subset_convexHull ℝ _)) (convex_convexHull ℝ _))
    hSclosed

private noncomputable def insExt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    List (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d))
  | [] => [x]
  | y :: ys => by
    classical
    exact if x ∈ (convexHull ℝ
        (insert x (insert y (ys.toFinset : Set (EuclideanSpace ℝ (Fin d)))))).extremePoints ℝ
      then x :: y :: ys
      else y :: insExt x ys

private lemma insExt_perm {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (π : List (EuclideanSpace ℝ (Fin d))) :
    List.Perm (insExt x π) (x :: π) := by
  induction π with
  | nil =>
    simp [insExt]
  | cons y ys ih =>
    classical
    rw [insExt]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma insExt_erase {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {π : List (EuclideanSpace ℝ (Fin d))} (hx : x ∉ π) :
    (insExt x π).erase x = π := by
  induction π with
  | nil =>
    simp [insExt]
  | cons y ys ih =>
    classical
    simp only [List.mem_cons, not_or] at hx
    rw [insExt]
    split_ifs
    · exact List.erase_cons_head x (y :: ys)
    · rw [List.erase_cons_tail (by simpa using Ne.symm hx.1), ih hx.2]

private lemma isPeelingChain_insExt {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {π : List (EuclideanSpace ℝ (Fin d))} (hπ : IsPeelingChain π) :
    IsPeelingChain (insExt x π) := by
  induction π with
  | nil =>
    simp [insExt, isPeelingChain_cons]
  | cons y ys ih =>
    classical
    rw [isPeelingChain_cons_def] at hπ
    rw [insExt]
    split_ifs with hcond
    · rw [isPeelingChain_cons_def]
      refine ⟨?_, ?_⟩
      · simpa [List.toFinset_cons] using hcond
      · rw [isPeelingChain_cons_def]
        exact hπ
    · rw [isPeelingChain_cons_def]
      refine ⟨?_, ih hπ.2⟩
      have htf : (insExt x ys).toFinset = insert x ys.toFinset := by
        ext z
        simp only [List.mem_toFinset, Finset.mem_insert]
        exact (insExt_perm x ys).mem_iff.trans List.mem_cons
      have hset : insert y ((insExt x ys).toFinset : Set (EuclideanSpace ℝ (Fin d))) =
          insert x (insert y (ys.toFinset : Set (EuclideanSpace ℝ (Fin d)))) := by
        ext z
        simp [htf, or_left_comm]
      have hfin : (insert y (ys.toFinset : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
        (ys.toFinset.finite_toSet).insert y
      rw [hset, convexHull_insert_eq_of_notMem_extremePoints hfin hcond]
      exact hπ.1

/-- Inserting a new point `x ∉ P` cannot decrease the number of peeling sequences. -/
theorem peelingCount_le_insert {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hx : x ∉ P) :
    peelingCount P ≤ peelingCount (insert x P) := by
  rw [peelingCount_def, peelingCount_def]
  refine Finset.card_le_card_of_injOn (insExt x) ?_ ?_
  · intro π hπ
    rw [Finset.mem_coe, mem_peelingSequences_iff] at hπ
    rcases isPeelingSequence_iff.mp hπ with ⟨hnd, htf, hch⟩
    have hperm := insExt_perm x π
    have hxπ : x ∉ π := by
      intro hmem
      exact hx (htf ▸ List.mem_toFinset.mpr hmem)
    rw [Finset.mem_coe, mem_peelingSequences_iff, isPeelingSequence_iff]
    refine ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hxπ, hnd⟩), ?_,
      isPeelingChain_insExt x hch⟩
    ext z
    simp only [List.mem_toFinset, Finset.mem_insert]
    rw [hperm.mem_iff, List.mem_cons, ← List.mem_toFinset, htf]
  · intro π₁ hπ₁ π₂ hπ₂ heq
    rw [Finset.mem_coe, mem_peelingSequences_iff] at hπ₁ hπ₂
    have hx₁ : x ∉ π₁ := fun hmem ↦ hx ((hπ₁.mem_toFinset).mp hmem)
    have hx₂ : x ∉ π₂ := fun hmem ↦ hx ((hπ₂.mem_toFinset).mp hmem)
    have h1 := congr_arg (fun l : List (EuclideanSpace ℝ (Fin d)) ↦ l.erase x) heq
    simpa [insExt_erase x hx₁, insExt_erase x hx₂] using h1

private noncomputable def coordZeroEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma extremePoints_convexHull_dim_one {R : Finset (EuclideanSpace ℝ (Fin 1))}
    (hR : R.Nonempty) :
    let S := R.image coordZeroEquiv
    let hS : S.Nonempty := hR.image coordZeroEquiv
    let pmin := coordZeroEquiv.symm (S.min' hS)
    let pmax := coordZeroEquiv.symm (S.max' hS)
    (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 1)))).extremePoints ℝ = {pmin, pmax} ∧
      pmin ∈ R ∧ pmax ∈ R ∧ (2 ≤ R.card → pmin ≠ pmax) := by
  intro S hS pmin pmax
  set a := S.min' hS
  set b := S.max' hS
  have haS : a ∈ S := Finset.min'_mem S hS
  have hbS : b ∈ S := Finset.max'_mem S hS
  have hab : a ≤ b := Finset.le_max' S a haS
  have hconv_S : convexHull ℝ (S : Set ℝ) = Set.Icc a b := by
    refine Subset.antisymm ?_ ?_
    · exact convexHull_min (fun y hy ↦ ⟨Finset.min'_le S y hy, Finset.le_max' S y hy⟩)
        (convex_Icc a b)
    · rw [← segment_eq_Icc hab]
      exact segment_subset_convexHull haS hbS
  have hext_S : (convexHull ℝ (S : Set ℝ)).extremePoints ℝ = {a, b} := by
    rw [hconv_S, Set.extremePoints_Icc hab]
  have himg_R : coordZeroEquiv '' (R : Set (EuclideanSpace ℝ (Fin 1))) = (S : Set ℝ) := by
    ext y
    simp [S]
  have hconv_img : coordZeroEquiv '' convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 1))) =
      convexHull ℝ (coordZeroEquiv '' (R : Set (EuclideanSpace ℝ (Fin 1)))) :=
    coordZeroEquiv.toLinearMap.image_convexHull _
  have hext_R : (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 1)))).extremePoints ℝ =
      {pmin, pmax} := by
    have hpre : coordZeroEquiv ''
        (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 1)))).extremePoints ℝ = {a, b} := by
      rw [image_extremePoints coordZeroEquiv, hconv_img, himg_R, hext_S]
    ext z
    constructor
    · intro hz
      have hz' : coordZeroEquiv z ∈ ({a, b} : Set ℝ) := hpre ▸ ⟨z, hz, rfl⟩
      rcases hz' with hza | hzb
      · left
        exact coordZeroEquiv.injective (by simpa [pmin, a] using hza)
      · right
        exact coordZeroEquiv.injective (by simpa [pmax, b] using hzb)
    · intro hz
      have hz' : coordZeroEquiv z ∈ ({a, b} : Set ℝ) := by
        rcases hz with rfl | rfl
        · exact Or.inl (by simp [pmin, a])
        · exact Or.inr (by simp [pmax, b])
      rw [← hpre] at hz'
      rcases hz' with ⟨w, hw, hzw⟩
      exact coordZeroEquiv.injective hzw ▸ hw
  have hpminR : pmin ∈ R := by
    rcases Finset.mem_image.mp haS with ⟨z, hzR, hza⟩
    have hzp : z = pmin := coordZeroEquiv.injective (by simpa [pmin, a] using hza)
    exact hzp ▸ hzR
  have hpmaxR : pmax ∈ R := by
    rcases Finset.mem_image.mp hbS with ⟨z, hzR, hzb⟩
    have hzp : z = pmax := coordZeroEquiv.injective (by simpa [pmax, b] using hzb)
    exact hzp ▸ hzR
  refine ⟨hext_R, hpminR, hpmaxR, fun hcard hEq ↦ ?_⟩
  have hab_eq : a = b := by
    simpa [pmin, pmax, a, b] using congr_arg coordZeroEquiv hEq
  have hSsub : S ⊆ {a} := by
    intro y hy
    have h1 : a ≤ y := Finset.min'_le S y hy
    have h2 : y ≤ a := hab_eq ▸ Finset.le_max' S y hy
    exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
  have hScard : S.card = R.card :=
    Finset.card_image_of_injective R coordZeroEquiv.injective
  have hle1 : S.card ≤ 1 := (Finset.card_le_card hSsub).trans (by simp)
  omega

/-- Every nonempty finite point set `P` in `ℝ^1` has exactly `2 ^ (P.card - 1)` peeling
sequences. -/
theorem peelingCount_dim_one {P : Finset (EuclideanSpace ℝ (Fin 1))} (hP : 1 ≤ P.card) :
    peelingCount P = 2 ^ (P.card - 1) := by
  suffices h : ∀ n : ℕ, ∀ R : Finset (EuclideanSpace ℝ (Fin 1)), R.card = n + 1 →
      peelingCount R = 2 ^ n by
    have hcard : P.card = (P.card - 1) + 1 := (Nat.sub_add_cancel hP).symm
    exact h (P.card - 1) P hcard
  intro n
  induction n with
  | zero =>
    intro R hR
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hR
    simp
  | succ m ih =>
    intro R hR
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hR2 : 2 ≤ R.card := by omega
    obtain ⟨hext, hpminR, hpmaxR, hne⟩ := extremePoints_convexHull_dim_one hRne
    set S := R.image coordZeroEquiv
    set hS : S.Nonempty := hRne.image coordZeroEquiv
    set pmin := coordZeroEquiv.symm (S.min' hS)
    set pmax := coordZeroEquiv.symm (S.max' hS)
    have hpne : pmin ≠ pmax := hne hR2
    let fmin : List (EuclideanSpace ℝ (Fin 1)) ↪ List (EuclideanSpace ℝ (Fin 1)) :=
      ⟨(pmin :: ·), List.cons_injective⟩
    let fmax : List (EuclideanSpace ℝ (Fin 1)) ↪ List (EuclideanSpace ℝ (Fin 1)) :=
      ⟨(pmax :: ·), List.cons_injective⟩
    have hsplit : peelingSequences R =
        (peelingSequences (R.erase pmin)).map fmin ∪
          (peelingSequences (R.erase pmax)).map fmax := by
      ext π
      rw [mem_peelingSequences_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      constructor
      · intro hπ
        cases π with
        | nil =>
          have hlen := hπ.length_eq
          simp [hR] at hlen
        | cons x xs =>
          have hxtail := hπ.tail
          rcases isPeelingSequence_iff.mp hπ with ⟨hnd, htf, hch⟩
          rw [List.nodup_cons] at hnd
          rw [isPeelingChain_cons_def] at hch
          have hset : insert x (xs.toFinset : Set (EuclideanSpace ℝ (Fin 1))) = (R : Set _) := by
            rw [← htf, List.toFinset_cons, Finset.coe_insert]
          have hxext : x ∈ ({pmin, pmax} : Set (EuclideanSpace ℝ (Fin 1))) := by
            rw [← hext, ← hset]
            exact hch.1
          rcases hxext with rfl | rfl
          · left
            exact ⟨xs, (mem_peelingSequences_iff _ _).mpr hxtail, rfl⟩
          · right
            exact ⟨xs, (mem_peelingSequences_iff _ _).mpr hxtail, rfl⟩
      · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩)
        · rw [mem_peelingSequences_iff] at hxs
          rcases isPeelingSequence_iff.mp hxs with ⟨hnd, htf, hch⟩
          have hpmin_not : pmin ∉ xs := fun hmem ↦
            Finset.notMem_erase pmin R (htf ▸ List.mem_toFinset.mpr hmem)
          dsimp [fmin]
          refine isPeelingSequence_iff.mpr ⟨List.nodup_cons.mpr ⟨hpmin_not, hnd⟩, ?_, ?_⟩
          · rw [List.toFinset_cons, htf, Finset.insert_erase hpminR]
          · rw [isPeelingChain_cons_def]
            refine ⟨?_, hch⟩
            have hset : insert pmin (xs.toFinset : Set (EuclideanSpace ℝ (Fin 1))) =
                (R : Set _) := by
              rw [← Finset.coe_insert, htf, Finset.insert_erase hpminR]
            rw [hset, hext]
            exact Or.inl rfl
        · rw [mem_peelingSequences_iff] at hxs
          rcases isPeelingSequence_iff.mp hxs with ⟨hnd, htf, hch⟩
          have hpmax_not : pmax ∉ xs := fun hmem ↦
            Finset.notMem_erase pmax R (htf ▸ List.mem_toFinset.mpr hmem)
          dsimp [fmax]
          refine isPeelingSequence_iff.mpr ⟨List.nodup_cons.mpr ⟨hpmax_not, hnd⟩, ?_, ?_⟩
          · rw [List.toFinset_cons, htf, Finset.insert_erase hpmaxR]
          · rw [isPeelingChain_cons_def]
            refine ⟨?_, hch⟩
            have hset : insert pmax (xs.toFinset : Set (EuclideanSpace ℝ (Fin 1))) =
                (R : Set _) := by
              rw [← Finset.coe_insert, htf, Finset.insert_erase hpmaxR]
            rw [hset, hext]
            exact Or.inr rfl
    have hdisj : Disjoint ((peelingSequences (R.erase pmin)).map fmin)
        ((peelingSequences (R.erase pmax)).map fmax) := by
      rw [Finset.disjoint_left]
      rintro π h1 h2
      rcases Finset.mem_map.mp h1 with ⟨xs₁, -, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨xs₂, -, hEq⟩
      exact hpne (List.cons.inj hEq).1.symm
    have hmin_card : (R.erase pmin).card = m + 1 := by
      rw [Finset.card_erase_of_mem hpminR, hR]
      rfl
    have hmax_card : (R.erase pmax).card = m + 1 := by
      rw [Finset.card_erase_of_mem hpmaxR, hR]
      rfl
    rw [peelingCount_def, hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, ← peelingCount_def, ← peelingCount_def,
      ih _ hmin_card, ih _ hmax_card, pow_succ']
    ring

end PeelingSequencesAndCount


section MinPeelingCountAndConjecture

/-- The minimum number of peeling sequences over all `n`-point sets in general position in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def minPeelingCount (d n : ℕ) : ℕ :=
  sInf {peelingCount P |
    (P : Finset (EuclideanSpace ℝ (Fin d))) (_ : P.card = n ∧ IsInGeneralPositionSet P)}

/-- Definitional unfolding of `EuclideanSpace.minPeelingCount`. -/
theorem minPeelingCount_def (d n : ℕ) :
    minPeelingCount d n =
      sInf {peelingCount P |
        (P : Finset (EuclideanSpace ℝ (Fin d))) (_ : P.card = n ∧ IsInGeneralPositionSet P)} := by
  unfold minPeelingCount
  rfl

/-- Any general-position finite set `P` in `EuclideanSpace ℝ (Fin d)` has peeling count at least
`minPeelingCount d P.card`. -/
theorem minPeelingCount_le_peelingCount {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hgp : IsInGeneralPositionSet P) :
    minPeelingCount d P.card ≤ peelingCount P := by
  rw [minPeelingCount_def]
  exact Nat.sInf_le ⟨P, ⟨rfl, hgp⟩, rfl⟩

/-- For every `d ≥ 1` and `n : ℕ`, there exists an `n`-point general-position set in
`EuclideanSpace ℝ (Fin d)` attaining `minPeelingCount d n`. -/
theorem exists_eq_minPeelingCount {d n : ℕ} (hd : 1 ≤ d) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ IsInGeneralPositionSet P ∧ peelingCount P = minPeelingCount d n := by
  have hne : ({peelingCount P | (P : Finset (EuclideanSpace ℝ (Fin d)))
      (_ : P.card = n ∧ IsInGeneralPositionSet P)}).Nonempty :=
    ⟨peelingCount (momentCurveFinset d n), momentCurveFinset d n,
      ⟨card_momentCurveFinset hd n, isInGeneralPositionSet_momentCurveFinset d n⟩, rfl⟩
  obtain ⟨P, ⟨hcard, hgp⟩, hpeel⟩ := Nat.sInf_mem hne
  exact ⟨P, hcard, hgp, hpeel⟩

/-- For every `d ≥ 1` and `n : ℕ`, `1 ≤ minPeelingCount d n`. -/
theorem one_le_minPeelingCount {d n : ℕ} (hd : 1 ≤ d) :
    1 ≤ minPeelingCount d n := by
  obtain ⟨P, -, -, hP⟩ := exists_eq_minPeelingCount (d := d) (n := n) hd
  rw [← hP]
  exact peelingCount_pos P

/-- In dimension `1`, `minPeelingCount 1 n = 2 ^ (n - 1)` for every `n ≥ 1`. -/
theorem minPeelingCount_one {n : ℕ} (hn : 1 ≤ n) :
    minPeelingCount 1 n = 2 ^ (n - 1) := by
  obtain ⟨P, hcard, -, hP⟩ := exists_eq_minPeelingCount (d := 1) (n := n) le_rfl
  rw [← hP, peelingCount_dim_one (by omega), hcard]

/-- Open lower-bound conjecture on peeling sequences (Dumitrescu--Tóth 2023; Simon 2025): in
dimension `d`, `minPeelingCount d n` grows at least as `c * (d + 1 + ε) ^ n` for some `c > 0`
and `ε > 0`. -/
def PeelingLowerBoundConjecture (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, 2 ≤ n → c * ((d : ℝ) + 1 + ε) ^ n ≤ (minPeelingCount d n : ℝ)

/-- Definitional unfolding of `EuclideanSpace.PeelingLowerBoundConjecture`. -/
theorem peelingLowerBoundConjecture_def (d : ℕ) :
    PeelingLowerBoundConjecture d =
      (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ n : ℕ, 2 ≤ n → c * ((d : ℝ) + 1 + ε) ^ n ≤ (minPeelingCount d n : ℝ)) := by
  unfold PeelingLowerBoundConjecture
  rfl

/-- Characterization of `EuclideanSpace.PeelingLowerBoundConjecture`. -/
@[simp, grind =]
theorem peelingLowerBoundConjecture_iff (d : ℕ) :
    PeelingLowerBoundConjecture d ↔
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ n : ℕ, 2 ≤ n → c * ((d : ℝ) + 1 + ε) ^ n ≤ (minPeelingCount d n : ℝ) := by
  rw [peelingLowerBoundConjecture_def]

/-- In dimension `d = 1`, `PeelingLowerBoundConjecture 1` is false because
`minPeelingCount 1 n = 2 ^ (n - 1) = (1 / 2) * 2 ^ n` grows slower than `(2 + ε) ^ n` for every
`ε > 0`. -/
theorem not_peelingLowerBoundConjecture_one :
    ¬ PeelingLowerBoundConjecture 1 := by
  rintro ⟨c, hc, ε, hε, hbound⟩
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * c * δ))
  let n : ℕ := max 2 m
  have hn2 : 2 ≤ n := le_max_left 2 m
  have hnm : m ≤ n := le_max_right 2 m
  have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hbase : ((1 : ℝ) + 1 + ε) = 2 * (1 + δ) := by
    dsimp [δ]
    ring
  have hpow : (2 : ℝ) ^ n * (1 + (n : ℝ) * δ) ≤ ((1 : ℝ) + 1 + ε) ^ n := by
    rw [hbase, mul_pow]
    exact mul_le_mul_of_nonneg_left hbern (by positivity)
  have hmin : (minPeelingCount 1 n : ℝ) = (2 : ℝ) ^ (n - 1) := by
    rw [minPeelingCount_one (by omega)]
    norm_cast
  have hbn := hbound n hn2
  rw [hmin] at hbn
  norm_num at hbn
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hsub, pow_succ']
  have hn_gt : 1 / (2 * c * δ) < (n : ℝ) :=
    lt_of_lt_of_le hm (Nat.cast_le.mpr hnm)
  have hprod : 1 < 2 * c * ((n : ℝ) * δ) := by
    have h2cd : 0 < 2 * c * δ := by positivity
    have h1 := (div_lt_iff₀ h2cd).mp hn_gt
    linarith
  have hlt1 : (2 : ℝ) ^ (n - 1) < 2 * c * (1 + (n : ℝ) * δ) * (2 : ℝ) ^ (n - 1) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hcoef : 1 < 2 * c * (1 + (n : ℝ) * δ) := by nlinarith
    calc
      (2 : ℝ) ^ (n - 1) = 1 * (2 : ℝ) ^ (n - 1) := (one_mul _).symm
      _ < 2 * c * (1 + (n : ℝ) * δ) * (2 : ℝ) ^ (n - 1) :=
        mul_lt_mul_of_pos_right hcoef h2pos
  have hle_rhs : 2 * c * (1 + (n : ℝ) * δ) * (2 : ℝ) ^ (n - 1) ≤ c * ((1 : ℝ) + 1 + ε) ^ n := by
    calc
      2 * c * (1 + (n : ℝ) * δ) * (2 : ℝ) ^ (n - 1)
          = c * ((2 * (2 : ℝ) ^ (n - 1)) * (1 + (n : ℝ) * δ)) := by ring
      _ = c * ((2 : ℝ) ^ n * (1 + (n : ℝ) * δ)) := by rw [← h2n]
      _ ≤ c * ((1 : ℝ) + 1 + ε) ^ n := mul_le_mul_of_nonneg_left hpow hc.le
  norm_num at hle_rhs
  linarith

end MinPeelingCountAndConjecture

end EuclideanSpace
