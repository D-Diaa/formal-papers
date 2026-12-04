/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.FiveOccSAT
public import PaperLib.Computability.Complexity.PCP.GapAmplification
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel

import CslibFrontier.Computability.PCP.ParallelRepetition
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Gap Regular Bipartite Projection Label Cover and Parallel Repetition

This module defines canonical finite bipartite projection Label Cover instances, reduces
constant-gap `5`-occurrence exact `3`-SAT (`PaperLib.Complexity.GapExactThreeSATFiveOcc`) in
polynomial time to simple `(3, 5)`-biregular bipartite projection Label Cover, regularizes
instances via a value-preserving `K_{dL, dR}` blowup to simple `(dL * dR)`-regular instances,
and applies mixed-radix `k`-fold parallel repetition with Holenstein's parallel repetition theorem
to prove NP-hardness of simple `15 ^ k`-regular bipartite projection Label Cover with completeness
`1` and arbitrarily small constant soundness `δ ∈ (0, 1)`, with explicit polynomial size blowup.
All results are proved under standard Lean axioms.

## Main definitions

`ProjectionEdge`, `BipartiteLabelCover`, `WellFormed`, `IsSimple`, `leftDegree`, `rightDegree`,
`IsBiregular`, `IsRegular`, `Satisfies`, `IsSatisfiable`, `assignValue`, `optValue`, `unsatVal`,
`encodeBipartiteLabelCover`, `fiveOccToBiregularLC`, `regularizeBipartite`, `parallelRepeat`,
`GapRegularLabelCover`.

## Main results

`IsBiregular.mul_eq_length`, `IsRegular.numLeft_eq_numRight`, `optValue_mem_Icc`,
`optValue_eq_one_iff`, `fiveOccToBiregularLC_{wellFormed,isSimple,isBiregular,satisfiable,
optValue_le}`, `isPolyTime_fiveOccToBiregularLC`, `regularizeBipartite_{wellFormed,isSimple,
isRegular,satisfiable_iff,optValue_eq}`, `isPolyTime_regularizeBipartite`,
`parallelRepeat_{wellFormed,isSimple,isRegular,satisfiable,optValue_le}`,
`isPolyTime_parallelRepeat`, `mem_{yes,no}_gapRegularLabelCover`, `gapRegularLabelCover_npHard_pow`,
`exists_gapRegularLabelCover_npHard`, `exists_poly_size_regularLabelCoverReduction`.

## References

- Ran Raz, *A parallel repetition theorem*, SIAM J. Comput. **27** (1998), no. 3, 763–803,
  DOI `10.1137/S0097539795280895`.
- Thomas Holenstein, *Parallel repetition: simplifications and the no-signaling case*, Theory of
  Computing **5** (2009), Art. 8, 141–172, DOI `10.4086/toc.2009.v005a008`.
- Uriel Feige, *A threshold of ln n for approximating set cover*, J. ACM **45** (1998), no. 4,
  634–652, DOI `10.1145/285055.285059`.
- Irit Dinur, *The PCP theorem by gap amplification*, J. ACM **54** (2007), no. 3, Art. 12,
  DOI `10.1145/1236457.1236459`.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge Univ.
  Press (2009), DOI `10.1017/CBO9780511804090`, ISBN `978-0-521-42426-4`.

## Tags

Label Cover, projection games, parallel repetition, regular bipartite graph, PCP theorem, E3SAT-5
-/

public section

namespace PaperLib.Complexity.PCP

open Cslib.Logic.PL Cslib.Complexity Cslib.PCP Turing.MultiTapeTM Finset

/-! ### Section 1: Canonical `BipartiteLabelCover` Carrier, Regularity, Value, and Encoding -/

/-- A directed projection edge in a bipartite Label Cover instance over `(Fin qL, Fin qR)`. -/
@[ext] structure ProjectionEdge (qL qR : ℕ) where
  /-- Left vertex index. -/ left : ℕ
  /-- Right vertex index. -/ right : ℕ
  /-- Total projection constraint from left labels to right labels. -/ proj : Fin qL → Fin qR
  deriving DecidableEq

/-- A finite bipartite projection Label Cover instance over alphabets `(Fin qL, Fin qR)`. -/
@[ext] structure BipartiteLabelCover (qL qR : ℕ) where
  /-- Number of left vertices (`0, ..., numLeft - 1`). -/ numLeft : ℕ
  /-- Number of right vertices (`0, ..., numRight - 1`). -/ numRight : ℕ
  /-- Finite list of projection edges. -/ edges : List (ProjectionEdge qL qR)
  deriving DecidableEq

namespace BipartiteLabelCover
variable {qL qR : ℕ}

/-- `G` is **well-formed** if every edge satisfies `left < numLeft` and `right < numRight`. -/
@[expose] def WellFormed (G : BipartiteLabelCover qL qR) : Prop :=
  ∀ e ∈ G.edges, e.left < G.numLeft ∧ e.right < G.numRight

/-- `G` is **simple** if `(left, right)` pairs along `G.edges` are pairwise distinct. -/
@[expose] def IsSimple (G : BipartiteLabelCover qL qR) : Prop :=
  (G.edges.map fun e ↦ (e.left, e.right)).Nodup

/-- Number of edges in `G` with left endpoint `u`. -/
@[expose] def leftDegree (G : BipartiteLabelCover qL qR) (u : ℕ) : ℕ :=
  G.edges.countP fun e ↦ decide (e.left = u)

/-- Number of edges in `G` with right endpoint `v`. -/
@[expose] def rightDegree (G : BipartiteLabelCover qL qR) (v : ℕ) : ℕ :=
  G.edges.countP fun e ↦ decide (e.right = v)

/-- `G` is **`(dL, dR)`-biregular** if well-formed, left-`dL`-regular, and right-`dR`-regular. -/
@[expose] def IsBiregular (G : BipartiteLabelCover qL qR) (dL dR : ℕ) : Prop :=
  G.WellFormed ∧ (∀ u < G.numLeft, G.leftDegree u = dL) ∧ (∀ v < G.numRight, G.rightDegree v = dR)

/-- `G` is **`d`-regular** if it is `(d, d)`-biregular. -/
@[expose] def IsRegular (G : BipartiteLabelCover qL qR) (d : ℕ) : Prop := G.IsBiregular d d

/-- A labeling `(ℓ, r)` **satisfies** `G` if `e.proj (ℓ e.left) = r e.right` on every edge. -/
@[expose] def Satisfies (G : BipartiteLabelCover qL qR) (ℓ : ℕ → Fin qL) (r : ℕ → Fin qR) : Prop :=
  ∀ e ∈ G.edges, e.proj (ℓ e.left) = r e.right

/-- `G` is **satisfiable** if some labeling pair `(ℓ, r)` satisfies every edge. -/
@[expose] def IsSatisfiable (G : BipartiteLabelCover qL qR) : Prop :=
  ∃ (ℓ : ℕ → Fin qL) (r : ℕ → Fin qR), G.Satisfies ℓ r

/-- Fraction of edges of `G` satisfied by `(ℓ, r)` (defined as `1` when `G.edges` is empty). -/
@[expose] noncomputable def assignValue (G : BipartiteLabelCover qL qR) (ℓ : ℕ → Fin qL)
    (r : ℕ → Fin qR) : ℝ :=
  if G.edges.length = 0 then 1 else
    ((G.edges.countP fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) : ℝ) / (G.edges.length : ℝ)

/-- Optimum satisfaction value of `G`: supremum of `G.assignValue ℓ r` over all labelings. -/
@[expose] noncomputable def optValue (G : BipartiteLabelCover qL qR) : ℝ :=
  ⨆ (ℓ : ℕ → Fin qL) (r : ℕ → Fin qR), G.assignValue ℓ r

/-- Unsatisfiability value `1 - G.optValue` of `G`. -/
@[expose] noncomputable def unsatVal (G : BipartiteLabelCover qL qR) : ℝ := 1 - G.optValue

private lemma sum_countP_eq_length {α : Type*} (f : α → ℕ) (N : ℕ) (L : List α)
    (hL : ∀ a ∈ L, f a < N) :
    ∑ u ∈ Finset.range N, L.countP (fun a ↦ decide (f a = u)) = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih fun b hb ↦ hL b (by simp [hb])]
    have h1 : ∑ u ∈ Finset.range N, (if decide (f a = u) then 1 else 0) = 1 := by
      simp [Finset.mem_range, hL a (by simp)]
    omega

/-- Double-counting edges in a `(dL, dR)`-biregular instance gives
`numLeft * dL = edges.length` and `numRight * dR = edges.length`. -/
theorem IsBiregular.mul_eq_length {G : BipartiteLabelCover qL qR} {dL dR : ℕ}
    (h : G.IsBiregular dL dR) :
    G.numLeft * dL = G.edges.length ∧ G.numRight * dR = G.edges.length :=
  ⟨(by rw [Finset.sum_congr rfl fun u hu ↦ h.2.1 u (Finset.mem_range.mp hu)]; simp :
      ∑ u ∈ Finset.range G.numLeft, G.leftDegree u = G.numLeft * dL).symm.trans
      (sum_countP_eq_length _ _ _ fun e he ↦ (h.1 e he).1),
   (by rw [Finset.sum_congr rfl fun v hv ↦ h.2.2 v (Finset.mem_range.mp hv)]; simp :
      ∑ v ∈ Finset.range G.numRight, G.rightDegree v = G.numRight * dR).symm.trans
      (sum_countP_eq_length _ _ _ fun e he ↦ (h.1 e he).2)⟩

/-- Double-counting edges in a `d`-regular instance gives
`numLeft * d = edges.length` and `numRight * d = edges.length`. -/
theorem IsRegular.mul_eq_length {G : BipartiteLabelCover qL qR} {d : ℕ}
    (h : G.IsRegular d) :
    G.numLeft * d = G.edges.length ∧ G.numRight * d = G.edges.length :=
  IsBiregular.mul_eq_length h

/-- Every `d`-regular bipartite Label Cover instance with `d > 0` satisfies `numLeft = numRight`. -/
theorem IsRegular.numLeft_eq_numRight {G : BipartiteLabelCover qL qR} {d : ℕ}
    (h : G.IsRegular d) (hd : 0 < d) : G.numLeft = G.numRight := by
  obtain ⟨hL, hR⟩ := h.mul_eq_length; exact Nat.mul_right_cancel hd (hL.trans hR.symm)

private lemma finite_sSup_attained {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hfin : (Set.range f).Finite) : ∃ i : ι, f i = ⨆ j, f j := by
  classical obtain ⟨x, hx⟩ := Set.range_nonempty f
  have hne : hfin.toFinset.Nonempty := ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨i, hi⟩ := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  exact ⟨i, hi.trans (IsGreatest.csSup_eq ⟨hfin.mem_toFinset.mp (Finset.max'_mem _ hne),
    fun y hy ↦ Finset.le_max' _ y (hfin.mem_toFinset.mpr hy)⟩).symm⟩
private lemma assignValue_mem_valSet (G : BipartiteLabelCover qL qR) (ℓ : ℕ → Fin qL)
    (r : ℕ → Fin qR) : G.assignValue ℓ r ∈ insert (1 : ℝ) ((fun k : Fin (G.edges.length + 1) ↦
      (k.val : ℝ) / (G.edges.length : ℝ)) '' Set.univ) := by
  unfold assignValue; split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _
      ⟨⟨_, Nat.lt_succ_of_le List.countP_le_length⟩, Set.mem_univ _, rfl⟩
private lemma finite_range_assignValue (G : BipartiteLabelCover qL qR) (ℓ : ℕ → Fin qL) :
    (Set.range (G.assignValue ℓ)).Finite :=
  ((Set.finite_univ.image (fun k : Fin (G.edges.length + 1) ↦
    (k.val : ℝ) / (G.edges.length : ℝ))).insert 1).subset fun _ ⟨r, hr⟩ ↦
      hr ▸ assignValue_mem_valSet G ℓ r
private lemma finite_range_iSup_assignValue (G : BipartiteLabelCover qL qR) (hqR : 0 < qR) :
    (Set.range fun ℓ : ℕ → Fin qL ↦ ⨆ r : ℕ → Fin qR, G.assignValue ℓ r).Finite :=
  let _ : Nonempty (ℕ → Fin qR) := ⟨fun _ ↦ ⟨0, hqR⟩⟩
  ((Set.finite_univ.image (fun k : Fin (G.edges.length + 1) ↦
    (k.val : ℝ) / (G.edges.length : ℝ))).insert 1).subset fun _ ⟨ℓ, h⟩ ↦ by
      obtain ⟨r, hr⟩ := finite_sSup_attained (finite_range_assignValue G ℓ)
      dsimp only at h; rw [← h, ← hr]; exact assignValue_mem_valSet G ℓ r
private lemma assignValue_le_optValue (G : BipartiteLabelCover qL qR) (hqR : 0 < qR)
    (ℓ : ℕ → Fin qL) (r : ℕ → Fin qR) : G.assignValue ℓ r ≤ G.optValue :=
  (le_ciSup (finite_range_assignValue G ℓ).bddAbove r).trans
    (le_ciSup (finite_range_iSup_assignValue G hqR).bddAbove ℓ)
private lemma optValue_le_iff (G : BipartiteLabelCover qL qR) (hqL : 0 < qL) (hqR : 0 < qR)
    {c : ℝ} : G.optValue ≤ c ↔ ∀ ℓ r, G.assignValue ℓ r ≤ c :=
  let _ : Nonempty (ℕ → Fin qL) := ⟨fun _ ↦ ⟨0, hqL⟩⟩
  let _ : Nonempty (ℕ → Fin qR) := ⟨fun _ ↦ ⟨0, hqR⟩⟩
  ⟨fun h ℓ r ↦ (assignValue_le_optValue G hqR ℓ r).trans h,
   fun h ↦ ciSup_le fun ℓ ↦ ciSup_le fun r ↦ h ℓ r⟩
private lemma exists_assignValue_eq_optValue (G : BipartiteLabelCover qL qR) (hqL : 0 < qL)
    (hqR : 0 < qR) : ∃ (ℓ : ℕ → Fin qL) (r : ℕ → Fin qR), G.assignValue ℓ r = G.optValue :=
  let _ : Nonempty (ℕ → Fin qL) := ⟨fun _ ↦ ⟨0, hqL⟩⟩
  let _ : Nonempty (ℕ → Fin qR) := ⟨fun _ ↦ ⟨0, hqR⟩⟩
  let ⟨ℓ, hℓ⟩ := finite_sSup_attained (finite_range_iSup_assignValue G hqR)
  let ⟨r, hr⟩ := finite_sSup_attained (finite_range_assignValue G ℓ); ⟨ℓ, r, hr.trans hℓ⟩
private lemma assignValue_eq_one_iff (G : BipartiteLabelCover qL qR) (ℓ : ℕ → Fin qL)
    (r : ℕ → Fin qR) : G.assignValue ℓ r = 1 ↔ G.Satisfies ℓ r := by
  unfold assignValue Satisfies; split_ifs with h0
  · simp [List.eq_nil_of_length_eq_zero h0]
  · rw [div_eq_one_iff_eq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)).ne']
    exact ⟨fun h e he ↦ of_decide_eq_true (List.countP_eq_length.mp (by exact_mod_cast h) e he),
      fun h ↦ by exact_mod_cast (List.countP_eq_length.mpr fun e he ↦ decide_eq_true (h e he))⟩

/-- For nonempty alphabets `qL, qR ≥ 1`, `G.optValue ∈ [0, 1]`. -/
theorem optValue_mem_Icc (G : BipartiteLabelCover qL qR) (hqL : 0 < qL) (hqR : 0 < qR) :
    G.optValue ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ℓ, r, h⟩ := exists_assignValue_eq_optValue G hqL hqR; rw [← h]; unfold assignValue
  split_ifs with h0
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : (0 : ℝ) < G.edges.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact ⟨by positivity, (div_le_one hpos).mpr (by exact_mod_cast List.countP_le_length)⟩

/-- For nonempty alphabets `qL, qR ≥ 1`, `G.optValue = 1` if and only if `G` is satisfiable. -/
theorem optValue_eq_one_iff (G : BipartiteLabelCover qL qR) (hqL : 0 < qL) (hqR : 0 < qR) :
    G.optValue = 1 ↔ G.IsSatisfiable :=
  ⟨fun h ↦ let ⟨ℓ, r, hr⟩ := exists_assignValue_eq_optValue G hqL hqR
      ⟨ℓ, r, (assignValue_eq_one_iff G ℓ r).mp (hr.trans h)⟩,
   fun ⟨ℓ, r, hsat⟩ ↦ le_antisymm (optValue_mem_Icc G hqL hqR).2
      ((assignValue_eq_one_iff G ℓ r).mpr hsat ▸ assignValue_le_optValue G hqR ℓ r)⟩
end BipartiteLabelCover

private def encProjectionMap (qL qR : ℕ) : (Fin qL → Fin qR) ↪ List Bool :=
  ⟨fun f ↦ encList (encFinEnum (Fin qR)) (List.ofFn f),
   fun _ _ h ↦ List.ofFn_injective ((encList (encFinEnum (Fin qR))).injective h)⟩
private def encProjectionEdge (qL qR : ℕ) : ProjectionEdge qL qR ↪ List Bool :=
  ⟨fun e ↦ encPair encUnary (encPair encUnary (encProjectionMap qL qR)) (e.left, e.right, e.proj),
   fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    have h' := (encPair encUnary (encPair encUnary (encProjectionMap qL qR))).injective h
    simp only [Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl, rfl⟩; rfl⟩

/-- Canonical bit-string encoding of bipartite projection Label Cover instances: frames unary
`numLeft`, unary `numRight`, and the framed list of projection edges. -/
def encodeBipartiteLabelCover (qL qR : ℕ) : BipartiteLabelCover qL qR ↪ List Bool :=
  ⟨fun G ↦ encPair encUnary (encPair encUnary (encList (encProjectionEdge qL qR)))
    (G.numLeft, G.numRight, G.edges),
   fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    have h' :=
      (encPair encUnary (encPair encUnary (encList (encProjectionEdge qL qR)))).injective h
    simp only [Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl, rfl⟩; rfl⟩

private lemma sizes_le_length_encodeBipartiteLabelCover {qL qR : ℕ}
    (G : BipartiteLabelCover qL qR) : G.numLeft ≤ (encodeBipartiteLabelCover qL qR G).length ∧
    G.numRight ≤ (encodeBipartiteLabelCover qL qR G).length ∧
    G.edges.length ≤ (encodeBipartiteLabelCover qL qR G).length :=
  let P := (encPair encUnary (encList (encProjectionEdge qL qR)))
  have hR := length_le_encPair_right encUnary P (G.numLeft, G.numRight, G.edges)
  ⟨by simpa [P, encodeBipartiteLabelCover, encUnary_apply] using
      length_le_encPair_left encUnary P (G.numLeft, G.numRight, G.edges),
   (by simp [encUnary_apply] : (encUnary G.numRight).length = G.numRight) ▸
     (length_le_encPair_left encUnary _ (G.numRight, G.edges)).trans hR,
   (SizedListEncoding.length_le (encA := encProjectionEdge qL qR)
      (encL := encList (encProjectionEdge qL qR)) G.edges).trans
     ((length_le_encPair_right encUnary _ (G.numRight, G.edges)).trans hR)⟩
private lemma isPolyTime_projEdge_mk {α : Type} {encIn : α ↪ List Bool} {qL qR : ℕ}
    {fL fR : α → ℕ} {fP : α → Fin qL → Fin qR} (hL : ComputableInPolyTime fL encIn encUnary)
    (hR : ComputableInPolyTime fR encIn encUnary)
    (hP : ComputableInPolyTime fP encIn (encProjectionMap qL qR)) :
    ComputableInPolyTime (fun x ↦ ProjectionEdge.mk (fL x) (fR x) (fP x))
      encIn (encProjectionEdge qL qR) :=
  (ComputableInPolyTime.of_eq (f := fun p : ℕ × ℕ × (Fin qL → Fin qR) ↦ ⟨p.1, p.2.1, p.2.2⟩)
    (encIn := encPair encUnary (encPair encUnary (encProjectionMap qL qR)))
    (encOut := encProjectionEdge qL qR) fun _ ↦ rfl).comp (hL.prod (hR.prod hP))
private lemma isPolyTime_projEdge_toTuple {qL qR : ℕ} :
    ComputableInPolyTime (fun e : ProjectionEdge qL qR ↦ (e.left, e.right, e.proj))
      (encProjectionEdge qL qR) (encPair encUnary (encPair encUnary (encProjectionMap qL qR))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl
private lemma isPolyTime_projEdge_left {qL qR : ℕ} :
    ComputableInPolyTime (ProjectionEdge.left (qL := qL) (qR := qR))
      (encProjectionEdge qL qR) encUnary :=
  (ComputableInPolyTime.fst _ _).comp isPolyTime_projEdge_toTuple
private lemma isPolyTime_projEdge_right {qL qR : ℕ} :
    ComputableInPolyTime (ProjectionEdge.right (qL := qL) (qR := qR))
      (encProjectionEdge qL qR) encUnary :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    isPolyTime_projEdge_toTuple
private lemma isPolyTime_projEdge_proj {qL qR : ℕ} :
    ComputableInPolyTime (ProjectionEdge.proj (qL := qL) (qR := qR))
      (encProjectionEdge qL qR) (encProjectionMap qL qR) :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    isPolyTime_projEdge_toTuple
private lemma isPolyTime_bipartiteLC_mk {α : Type} {encIn : α ↪ List Bool} {qL qR : ℕ}
    {fnL fnR : α → ℕ} {fE : α → List (ProjectionEdge qL qR)}
    (hnL : ComputableInPolyTime fnL encIn encUnary) (hnR : ComputableInPolyTime fnR encIn encUnary)
    (hE : ComputableInPolyTime fE encIn (encList (encProjectionEdge qL qR))) :
    ComputableInPolyTime (fun x ↦ BipartiteLabelCover.mk (fnL x) (fnR x) (fE x))
      encIn (encodeBipartiteLabelCover qL qR) :=
  (ComputableInPolyTime.of_eq
    (f := fun p : ℕ × ℕ × List (ProjectionEdge qL qR) ↦ ⟨p.1, p.2.1, p.2.2⟩)
    (encIn := encPair encUnary (encPair encUnary (encList (encProjectionEdge qL qR))))
    (encOut := encodeBipartiteLabelCover qL qR) fun _ ↦ rfl).comp (hnL.prod (hnR.prod hE))
private lemma isPolyTime_bipartiteLC_toTuple {qL qR : ℕ} :
    ComputableInPolyTime (fun G : BipartiteLabelCover qL qR ↦ (G.numLeft, G.numRight, G.edges))
      (encodeBipartiteLabelCover qL qR)
      (encPair encUnary (encPair encUnary (encList (encProjectionEdge qL qR)))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl
private lemma countP_flatMap_eq_sum {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    (L.flatMap f).countP p = (L.map fun a ↦ (f a).countP p).sum := by rw [List.countP_flatMap]; rfl
private lemma sum_map_ite_eq_countP_mul {α : Type*} (L : List α) (p : α → Bool) (c : ℕ) :
    (L.map fun a ↦ if p a then c else 0).sum = L.countP p * c := by
  induction L with | nil => simp | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases p a <;> simp [Nat.add_mul, Nat.add_comm]

/-! ### Section 2: `E3SAT-5` to Simple `(3, 5)`-Biregular Bipartite Projection Label Cover -/

private def boolToFin2 : Bool ≃ Fin 2 :=
  ⟨fun b ↦ if b then 1 else 0, fun x ↦ decide (x.val = 1),
   fun b ↦ by cases b <;> decide, fun x ↦ by fin_cases x <;> decide⟩
private def bits3ToFin8 : (Fin 3 → Bool) ≃ Fin 8 where
  toFun a := ⟨(if a 0 then 1 else 0) + 2 * (if a 1 then 1 else 0) + 4 * (if a 2 then 1 else 0),
    by cases a 0 <;> cases a 1 <;> cases a 2 <;> decide⟩
  invFun x j := x.val.testBit j.val
  left_inv a := funext fun j ↦ (by decide : ∀ (f : Fin 3 → Bool) (i : Fin 3),
    ((if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) +
      4 * (if f 2 then 1 else 0)).testBit i.val = f i) a j
  right_inv x := by fin_cases x <;> decide
private def repairTriple (b₀ b₁ b₂ : Bool) (a : Fin 3 → Bool) : Fin 3 → Bool :=
  if (a 0 == b₀) || (a 1 == b₁) || (a 2 == b₂) then a else fun j ↦ if j = 0 then !a 0 else a j
private lemma repairTriple_satisfies (b₀ b₁ b₂ : Bool) (a : Fin 3 → Bool) :
    ((repairTriple b₀ b₁ b₂ a 0 == b₀) || ((repairTriple b₀ b₁ b₂ a 1 == b₁) ||
      (repairTriple b₀ b₁ b₂ a 2 == b₂))) = true := by revert b₀ b₁ b₂ a; decide
private def clauseProj (b₀ b₁ b₂ : Bool) (j : Fin 3) (x : Fin 8) : Fin 2 :=
  boolToFin2 (repairTriple b₀ b₁ b₂ (bits3ToFin8.symm x) j)
private def denseRelabelCNF (φ : CNF ℕ) : CNF ℕ := φ.relabel (fun v ↦ φ.distinctVars.idxOf v)
private def clauseToProjectionEdges (p : Clause ℕ × ℕ) : List (ProjectionEdge 8 2) :=
  if p.fst.length == 3 then ([0, 1, 2] : List (Fin 3)).map fun j ↦
    ⟨p.snd, (p.fst.getD j.val (0, true)).fst,
      clauseProj (p.fst.getD 0 (0, true)).snd (p.fst.getD 1 (0, true)).snd
        (p.fst.getD 2 (0, true)).snd j⟩
  else []

/-- Deterministic reduction from a CNF formula `φ` over `ℕ` to a bipartite projection Label Cover
instance over `(Fin 8, Fin 2)`: variables are densely relabeled onto
`0 .. φ.distinctVars.length - 1`, and each `3`-clause emits three edges `(i, v_j, repair_j)`. -/
def fiveOccToBiregularLC (φ : CNF ℕ) : BipartiteLabelCover 8 2 where
  numLeft := φ.length
  numRight := φ.distinctVars.length
  edges := (denseRelabelCNF φ).zipIdx.flatMap clauseToProjectionEdges

/-- Left vertex count of `fiveOccToBiregularLC φ` equals `φ.length`. -/
@[simp] theorem fiveOccToBiregularLC_numLeft (φ : CNF ℕ) :
    (fiveOccToBiregularLC φ).numLeft = φ.length := by rfl

/-- Right vertex count of `fiveOccToBiregularLC φ` equals `φ.distinctVars.length`. -/
@[simp] theorem fiveOccToBiregularLC_numRight (φ : CNF ℕ) :
    (fiveOccToBiregularLC φ).numRight = φ.distinctVars.length := by rfl

private lemma idxOf_distinctVars_injOn (φ : CNF ℕ) :
    Set.InjOn (fun v ↦ φ.distinctVars.idxOf v) {v | v ∈ φ.vars} := fun _ hv₁ _ hv₂ h ↦ by
  rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (CNF.mem_distinctVars.mpr hv₁)),
    ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (CNF.mem_distinctVars.mpr hv₂))]; simp [h]
private lemma clauseToProjectionEdges_three (l₀ l₁ l₂ : Literal ℕ) (i : ℕ) :
    clauseToProjectionEdges ([l₀, l₁, l₂], i) =
      [ ⟨i, l₀.fst, clauseProj l₀.snd l₁.snd l₂.snd 0⟩,
        ⟨i, l₁.fst, clauseProj l₀.snd l₁.snd l₂.snd 1⟩,
        ⟨i, l₂.fst, clauseProj l₀.snd l₁.snd l₂.snd 2⟩ ] := rfl
private lemma denseRelabelCNF_len3 {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ denseRelabelCNF φ, c.length = 3 := fun c hc ↦ by
  rw [denseRelabelCNF, CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩; simpa [Clause.relabel] using h3 c₀ hc₀
private lemma map_snd_zipIdx {α : Type*} (L : List α) :
    ∀ k : ℕ, (L.zipIdx k).map Prod.snd = List.range' k L.length := by
  induction L with | nil => intro _; simp | cons _ _ ih =>
    intro _; simp [List.zipIdx_cons, List.range'_succ, ih]

/-- For every CNF formula `φ`, `fiveOccToBiregularLC φ` is well-formed. -/
theorem fiveOccToBiregularLC_wellFormed (φ : CNF ℕ) : (fiveOccToBiregularLC φ).WellFormed := by
  intro e he; simp only [fiveOccToBiregularLC, List.mem_flatMap] at he
  rcases he with ⟨⟨c, i⟩, hci, hec⟩
  have hget : (denseRelabelCNF φ)[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
  have hi' : i < φ.length := by
    have hi : i < (denseRelabelCNF φ).length := by
      by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    simpa [denseRelabelCNF, CNF.relabel] using hi
  unfold clauseToProjectionEdges at hec; split_ifs at hec with h3
  · rcases List.length_eq_three.mp (by simpa using h3) with ⟨l₀, l₁, l₂, rfl⟩
    have hlt : ∀ l ∈ [l₀, l₁, l₂], l.fst < φ.distinctVars.length := fun l hl ↦ by
      have hv' : l.fst ∈ (denseRelabelCNF φ).vars := by
        rw [CNF.vars, List.mem_map]; exact ⟨l, List.mem_flatten.mpr
          ⟨_, List.mem_of_getElem? hget, hl⟩, rfl⟩
      rw [denseRelabelCNF, CNF.vars_relabel, List.mem_map] at hv'; rcases hv' with ⟨v, hv, hEq⟩
      exact hEq ▸ List.idxOf_lt_length_iff.mpr (CNF.mem_distinctVars.mpr hv)
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.mem_cons, List.not_mem_nil, or_false] at hec
    rcases hec with rfl | rfl | rfl <;> exact ⟨hi', hlt _ (by simp)⟩
  · simp at hec

/-- On any exact `5`-occurrence `3`-SAT formula `φ`, `fiveOccToBiregularLC φ` is simple. -/
theorem fiveOccToBiregularLC_isSimple {φ : CNF ℕ}
    (hφ : PaperLib.Complexity.IsExactThreeSATFiveOcc φ) : (fiveOccToBiregularLC φ).IsSimple := by
  obtain ⟨h3orig, _⟩ := PaperLib.Complexity.isExactThreeSATFiveOcc_iff.mp hφ
  have h3d : (denseRelabelCNF φ).IsExactThreeDistinct := fun c hc ↦ by
    rw [denseRelabelCNF, CNF.relabel, List.mem_map] at hc; rcases hc with ⟨c₀, hc₀, rfl⟩
    refine (h3orig c₀ hc₀).relabel_of_injOn fun x hx y hy hxy ↦ ?_
    obtain ⟨lx, hlx, hxe⟩ := List.mem_map.mp hx; obtain ⟨ly, hly, hye⟩ := List.mem_map.mp hy
    refine idxOf_distinctVars_injOn φ ?_ ?_ hxy
    · change x ∈ φ.vars; rw [CNF.vars, List.mem_map]
      exact ⟨lx, List.mem_flatten.mpr ⟨c₀, hc₀, hlx⟩, hxe⟩
    · change y ∈ φ.vars; rw [CNF.vars, List.mem_map]
      exact ⟨ly, List.mem_flatten.mpr ⟨c₀, hc₀, hly⟩, hye⟩
  unfold BipartiteLabelCover.IsSimple fiveOccToBiregularLC
  rw [List.map_flatMap, List.nodup_flatMap]; refine ⟨fun ⟨c, i⟩ hp ↦ ?_, ?_⟩
  · have hc3 := h3d c (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))
    rcases List.length_eq_three.mp hc3.length_eq with ⟨l₀, l₁, l₂, rfl⟩
    have hnd := hc3.nodup_map_fst
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hnd
    rw [clauseToProjectionEdges_three]; simp [hnd]
  · refine (List.pairwise_map.mp (by rw [map_snd_zipIdx]; exact List.nodup_range')).imp_of_mem
      fun {a b} _ _ hne x hxa hxb ↦ ?_
    rcases a with ⟨ca, ia⟩; rcases b with ⟨cb, ib⟩; simp only [List.mem_map] at hxa hxb
    rcases hxa with ⟨ea, hea, rfl⟩; rcases hxb with ⟨eb, heb, hEq⟩
    have hleft : ∀ c i (e : ProjectionEdge 8 2),
        e ∈ clauseToProjectionEdges (c, i) → e.left = i := fun c i e he ↦ by
      unfold clauseToProjectionEdges at he; split_ifs at he
      · simp only [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; rfl
      · simp at he
    exact hne (hleft ca ia ea hea ▸ hleft cb ib eb heb ▸ (Prod.mk.inj hEq).1.symm)

private lemma fiveOccToBiregularLC_edges_map_right {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (fiveOccToBiregularLC φ).edges.map ProjectionEdge.right = (denseRelabelCNF φ).vars := by
  have aux : ∀ (L : CNF ℕ) (k : ℕ), (∀ c ∈ L, c.length = 3) →
      (L.zipIdx k).flatMap (fun p ↦ (clauseToProjectionEdges p).map ProjectionEdge.right) =
        L.vars := by
    intro L; induction L with | nil => intro _ _; simp [CNF.vars] | cons c L ih =>
      intro k hL; rcases List.length_eq_three.mp (hL c (by simp)) with ⟨l₀, l₁, l₂, rfl⟩
      simp only [List.zipIdx_cons, List.flatMap_cons, clauseToProjectionEdges_three,
        List.map_cons, List.map_nil, CNF.vars]
      rw [ih (k + 1) (fun c' hc' ↦ hL c' (by simp [hc']))]; simp [CNF.vars]
  simpa [fiveOccToBiregularLC, List.map_flatMap] using
    aux (denseRelabelCNF φ) 0 (denseRelabelCNF_len3 h3)
private lemma countP_left_flatMap_zipIdx {L : CNF ℕ} (h3 : ∀ c ∈ L, c.length = 3) :
    ∀ (k u : ℕ),
      ((L.zipIdx k).flatMap clauseToProjectionEdges).countP (fun e ↦ decide (e.left = u)) =
        if k ≤ u ∧ u < k + L.length then 3 else 0 := by
  induction L with | nil => intro _ _; simp | cons c L ih =>
    intro k u; rcases List.length_eq_three.mp (h3 c (by simp)) with ⟨l₀, l₁, l₂, rfl⟩
    simp only [List.zipIdx_cons, List.flatMap_cons, List.countP_append,
      clauseToProjectionEdges_three, List.countP_cons, List.countP_nil, List.length_cons]
    rw [ih (fun c' hc' ↦ h3 c' (by simp [hc'])) (k + 1) u]
    by_cases hku : k = u
    · subst hku; simp
    · simp only [decide_eq_true_eq, hku, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      split_ifs <;> omega

/-- On `E3SAT-5` formula `φ`, `fiveOccToBiregularLC φ` is `(3, 5)`-biregular. -/
theorem fiveOccToBiregularLC_isBiregular {φ : CNF ℕ}
    (hφ : PaperLib.Complexity.IsExactThreeSATFiveOcc φ) :
    (fiveOccToBiregularLC φ).IsBiregular 3 5 := by
  obtain ⟨h3orig, h5occ⟩ := PaperLib.Complexity.isExactThreeSATFiveOcc_iff.mp hφ
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc ↦ (h3orig c hc).length_eq
  refine ⟨fiveOccToBiregularLC_wellFormed φ, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hlen : (denseRelabelCNF φ).length = φ.length := by simp [denseRelabelCNF, CNF.relabel]
    have hu' : u < φ.length := hu
    unfold BipartiteLabelCover.leftDegree fiveOccToBiregularLC
    rw [countP_left_flatMap_zipIdx (denseRelabelCNF_len3 h3) 0 u, hlen]; simp [hu']
  · have hcount : (fiveOccToBiregularLC φ).rightDegree v = (denseRelabelCNF φ).vars.count v := by
      unfold BipartiteLabelCover.rightDegree
      rw [← fiveOccToBiregularLC_edges_map_right h3, List.count_eq_countP, List.countP_map]
      exact List.countP_congr fun _ _ ↦ by simp [beq_iff_eq]
    rw [hcount]; let orig := φ.distinctVars[v]'hv
    have horig_mem : orig ∈ φ.vars := CNF.mem_distinctVars.mp (List.getElem_mem hv)
    have hlt := List.idxOf_lt_length_iff.mpr (List.getElem_mem hv)
    have hidx : φ.distinctVars.idxOf orig = v :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (CNF.nodup_distinctVars φ))
        (a₁ := ⟨_, hlt⟩) (a₂ := ⟨v, hv⟩) (List.getElem_idxOf hlt))
    rw [← hidx, denseRelabelCNF,
      CNF.count_vars_relabel_of_injOn φ _ (idxOf_distinctVars_injOn φ) horig_mem]
    exact h5occ orig horig_mem

/-- On any exact-3-CNF formula `φ`, `fiveOccToBiregularLC φ` has `3 * φ.length` edges. -/
theorem fiveOccToBiregularLC_edges_length {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (fiveOccToBiregularLC φ).edges.length = 3 * φ.length := by
  have hlen : (fiveOccToBiregularLC φ).edges.length = (denseRelabelCNF φ).vars.length := by
    simpa [List.length_map] using congrArg List.length (fiveOccToBiregularLC_edges_map_right h3)
  rw [hlen, denseRelabelCNF, CNF.vars_relabel, List.length_map, CNF.vars, List.length_map,
    List.length_flatten, show φ.map List.length = List.replicate φ.length 3 from
      List.eq_replicate_iff.mpr ⟨List.length_map .., fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact h3 c hc⟩,
    List.sum_replicate, smul_eq_mul, mul_comm]

/-- Completeness of `fiveOccToBiregularLC`: if an `E3SAT-5` formula `φ` is satisfiable, then
`fiveOccToBiregularLC φ` is satisfiable. -/
theorem fiveOccToBiregularLC_satisfiable {φ : CNF ℕ}
    (hφ : PaperLib.Complexity.IsExactThreeSATFiveOcc φ) (hsat : φ.Satisfiable) :
    (fiveOccToBiregularLC φ).IsSatisfiable := by
  obtain ⟨h3orig, _⟩ := PaperLib.Complexity.isExactThreeSATFiveOcc_iff.mp hφ
  rcases hsat with ⟨τ, hτ⟩; let τ' : ℕ → Bool := fun w ↦ φ.distinctVars[w]?.elim false τ
  have hτ'_eval : (denseRelabelCNF φ).eval τ' = true := by
    rw [denseRelabelCNF, CNF.eval_relabel_idxOf φ (fun _ hv ↦ CNF.mem_distinctVars.mpr hv) τ, hτ]
  let ℓ : ℕ → Fin 8 := fun i ↦
    bits3ToFin8 fun j ↦ τ' (((denseRelabelCNF φ).getD i []).getD j.val (0, true)).fst
  refine ⟨ℓ, fun v ↦ boolToFin2 (τ' v), fun e he ↦ ?_⟩
  simp only [fiveOccToBiregularLC, List.mem_flatMap] at he; rcases he with ⟨⟨c, i⟩, hci, hec⟩
  have hget : (denseRelabelCNF φ)[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
  have hc_mem : c ∈ denseRelabelCNF φ := List.mem_of_getElem? hget
  rcases List.length_eq_three.mp
      (denseRelabelCNF_len3 (fun c' hc' ↦ (h3orig c' hc').length_eq) c hc_mem) with
    ⟨l₀, l₁, l₂, rfl⟩
  have hsat3 : (((τ' l₀.fst == l₀.snd) || (τ' l₁.fst == l₁.snd) ||
      (τ' l₂.fst == l₂.snd)) = true) := by
    simpa [Clause.eval, Literal.eval, Bool.or_assoc] using List.all_eq_true.mp hτ'_eval _ hc_mem
  have hrep : repairTriple l₀.snd l₁.snd l₂.snd (bits3ToFin8.symm (ℓ i)) =
      fun j : Fin 3 ↦ τ' (([l₀, l₁, l₂] : Clause ℕ).getD j.val (0, true)).fst := by
    simp only [ℓ, show (denseRelabelCNF φ).getD i [] = [l₀, l₁, l₂] by
      rw [List.getD_eq_getElem?_getD, hget]; rfl, Equiv.symm_apply_apply, repairTriple,
      Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ, hsat3,
      ↓reduceIte]
  rw [clauseToProjectionEdges_three] at hec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
  rcases hec with rfl | rfl | rfl <;> simp [clauseProj, hrep]

private lemma clause_sat_count_bound (l₀ l₁ l₂ : Literal ℕ) (i : ℕ) (ℓ : ℕ → Fin 8)
    (r : ℕ → Fin 2) : ((clauseToProjectionEdges ([l₀, l₁, l₂], i)).countP
      fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) +
      (if Clause.eval (fun v ↦ boolToFin2.symm (r v)) [l₀, l₁, l₂] then 0 else 1) ≤ 3 := by
  let a := repairTriple l₀.snd l₁.snd l₂.snd (bits3ToFin8.symm (ℓ i))
  have ha_sat := repairTriple_satisfies l₀.snd l₁.snd l₂.snd (bits3ToFin8.symm (ℓ i))
  rw [clauseToProjectionEdges_three]; simp only [List.countP_cons, List.countP_nil, clauseProj]
  by_cases h0 : boolToFin2 (a 0) = r l₀.fst <;> by_cases h1 : boolToFin2 (a 1) = r l₁.fst <;>
    by_cases h2 : boolToFin2 (a 2) = r l₂.fst
  · have heval : Clause.eval (fun v ↦ boolToFin2.symm (r v)) [l₀, l₁, l₂] = true := by
      simpa [Clause.eval, Literal.eval, ← h0, ← h1, ← h2] using ha_sat
    simp [a, h0, h1, h2, heval]
  all_goals
    simp only [a, h0, h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> omega
private lemma countP_sat_add_countUnsat_le (L : CNF ℕ) (h3 : ∀ c ∈ L, c.length = 3)
    (ℓ : ℕ → Fin 8) (r : ℕ → Fin 2) :
    ∀ k : ℕ, (((L.zipIdx k).flatMap clauseToProjectionEdges).countP
        fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) +
        L.countUnsat (fun v ↦ boolToFin2.symm (r v)) ≤ 3 * L.length := by
  induction L with | nil => intro _; simp [CNF.countUnsat] | cons c L ih =>
    intro k; rcases List.length_eq_three.mp (h3 c (by simp)) with ⟨l₀, l₁, l₂, rfl⟩
    simp only [List.zipIdx_cons, List.flatMap_cons, List.countP_append, CNF.countUnsat,
      List.countP_cons, List.length_cons]
    have hhead := clause_sat_count_bound l₀ l₁ l₂ k ℓ r
    have htail := ih (fun c' hc' ↦ h3 c' (by simp [hc'])) (k + 1)
    simp only [CNF.countUnsat] at htail
    have hnot : (if !Clause.eval (fun v ↦ boolToFin2.symm (r v)) [l₀, l₁, l₂] then 1 else 0) =
        (if Clause.eval (fun v ↦ boolToFin2.symm (r v)) [l₀, l₁, l₂] then 0 else 1) := by
      cases Clause.eval (fun v ↦ boolToFin2.symm (r v)) [l₀, l₁, l₂] <;> rfl
    omega

/-- Soundness of `fiveOccToBiregularLC`: on any nonempty `E3SAT-5` formula `φ`,
`(fiveOccToBiregularLC φ).optValue ≤ 1 - φ.unsatVal / 3`. -/
theorem fiveOccToBiregularLC_optValue_le {φ : CNF ℕ}
    (hφ : PaperLib.Complexity.IsExactThreeSATFiveOcc φ) (hpos : 0 < φ.length) :
    (fiveOccToBiregularLC φ).optValue ≤ 1 - φ.unsatVal / 3 := by
  obtain ⟨h3orig, _⟩ := PaperLib.Complexity.isExactThreeSATFiveOcc_iff.mp hφ
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc ↦ (h3orig c hc).length_eq
  rw [BipartiteLabelCover.optValue_le_iff _ (by decide) (by decide)]; intro ℓ r
  have hlen := fiveOccToBiregularLC_edges_length h3
  have hbound := countP_sat_add_countUnsat_le (denseRelabelCNF φ) (denseRelabelCNF_len3 h3) ℓ r 0
  rw [show (denseRelabelCNF φ).length = φ.length by simp [denseRelabelCNF, CNF.relabel]] at hbound
  let τ : ℕ → Bool := (fun v ↦ boolToFin2.symm (r v)) ∘ (fun v ↦ φ.distinctVars.idxOf v)
  have hunsat_eq := CNF.countUnsat_relabel φ (fun v ↦ φ.distinctVars.idxOf v)
    (fun v ↦ boolToFin2.symm (r v))
  have hunsat_le : φ.unsatVal ≤ (φ.countUnsat τ : ℝ) / (φ.length : ℝ) := φ.unsatVal_le τ
  unfold BipartiteLabelCover.assignValue
  rw [ite_eq_right (fun h ↦ absurd h (by omega)), hlen]
  have hφpos : (0 : ℝ) < φ.length := Nat.cast_pos.mpr hpos
  have hboundR : (((fiveOccToBiregularLC φ).edges.countP fun e ↦
      decide (e.proj (ℓ e.left) = r e.right)) : ℝ) + (φ.countUnsat τ : ℝ) ≤
      3 * (φ.length : ℝ) := by rw [← hunsat_eq]; exact_mod_cast hbound
  have h1 : (((fiveOccToBiregularLC φ).edges.countP fun e ↦
      decide (e.proj (ℓ e.left) = r e.right)) : ℝ) / ((3 * φ.length : ℕ) : ℝ) ≤
      1 - ((φ.countUnsat τ : ℝ) / (φ.length : ℝ)) / 3 := by
    push_cast; rw [div_le_iff₀ (by positivity)]
    have hmul : (1 - (φ.countUnsat τ : ℝ) / (φ.length : ℝ) / 3) * (3 * (φ.length : ℝ)) =
        3 * (φ.length : ℝ) - (φ.countUnsat τ : ℝ) := by field_simp
    linarith
  linarith

private lemma isPolyTime_clauseToProjectionEdges :
    ComputableInPolyTime clauseToProjectionEdges
      (encPair (encClause encUnary) encUnary) (encList (encProjectionEdge 8 2)) := by
  have hc : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ p.fst)
      (encPair (encClause encUnary) encUnary) (encList (encPair encUnary encBool)) :=
    ComputableInPolyTime.fst _ _
  have hl : ∀ k : ℕ, ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ p.fst.getD k (0, true))
      (encPair (encClause encUnary) encUnary) (encPair encUnary encBool) := fun k ↦
    ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const k) (0, true)
  have hb : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦
      (((p.fst.getD 0 (0, true)).snd, (p.fst.getD 1 (0, true)).snd),
        (p.fst.getD 2 (0, true)).snd))
      (encPair (encClause encUnary) encUnary) (encPair (encPair encBool encBool) encBool) :=
    (((ComputableInPolyTime.snd _ _).comp (hl 0)).prod
      ((ComputableInPolyTime.snd _ _).comp (hl 1))).prod
      ((ComputableInPolyTime.snd _ _).comp (hl 2))
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list _).comp hc)
      (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.mapConst ([0, 1, 2] : List (Fin 3)) fun j _ ↦
      isPolyTime_projEdge_mk (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.fst _ _).comp (hl j.val))
        ((ComputableInPolyTime.of_finite (fun q : (Bool × Bool) × Bool ↦
          clauseProj q.fst.fst q.fst.snd q.snd j)).comp hb))
    (ComputableInPolyTime.const [])

/-- `fiveOccToBiregularLC` is computable in deterministic polynomial time. -/
theorem isPolyTime_fiveOccToBiregularLC :
    ComputableInPolyTime fiveOccToBiregularLC encCNF (encodeBipartiteLabelCover 8 2) := by
  have hrel : ComputableInPolyTime denseRelabelCNF encCNF (encCNFOver encUnary) := by
    unfold denseRelabelCNF CNF.relabel Clause.relabel Prod.map; fun_prop
  exact isPolyTime_bipartiteLC_mk (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.flatMapWithInput (f := fun _ p ↦ clauseToProjectionEdges p)
      ((ComputableInPolyTime.zipIdx (encClause encUnary)).comp hrel)
      (isPolyTime_clauseToProjectionEdges.comp (ComputableInPolyTime.snd encCNF _)))

/-! ### Section 3: Value-Preserving `K_{dL, dR}` Regularization Blowup -/

/-- Value-preserving `K_{dL, dR}` regularization blowup of `G`: expands left vertices by `dL`, right
vertices by `dR`, and replaces each edge `(u, v, π)` by `(u * dL + a, v * dR + b, π)`. -/
def regularizeBipartite {qL qR : ℕ} (dL dR : ℕ) (G : BipartiteLabelCover qL qR) :
    BipartiteLabelCover qL qR where
  numLeft := G.numLeft * dL
  numRight := G.numRight * dR
  edges := G.edges.flatMap fun e ↦ (List.range dL).flatMap fun a ↦
    (List.range dR).map fun b ↦ ⟨e.left * dL + a, e.right * dR + b, e.proj⟩

/-- Left vertex count of `regularizeBipartite dL dR G` equals `G.numLeft * dL`. -/
@[simp] theorem regularizeBipartite_numLeft {qL qR : ℕ} (dL dR : ℕ)
    (G : BipartiteLabelCover qL qR) :
    (regularizeBipartite dL dR G).numLeft = G.numLeft * dL := by rfl

/-- Right vertex count of `regularizeBipartite dL dR G` equals `G.numRight * dR`. -/
@[simp] theorem regularizeBipartite_numRight {qL qR : ℕ} (dL dR : ℕ)
    (G : BipartiteLabelCover qL qR) :
    (regularizeBipartite dL dR G).numRight = G.numRight * dR := by rfl

/-- Edge count of `regularizeBipartite dL dR G` equals `G.edges.length * (dL * dR)`. -/
@[simp] theorem regularizeBipartite_edges_length {qL qR : ℕ} (dL dR : ℕ)
    (G : BipartiteLabelCover qL qR) :
    (regularizeBipartite dL dR G).edges.length = G.edges.length * (dL * dR) := by
  simp only [regularizeBipartite, List.length_flatMap, List.length_map, List.length_range]
  rw [List.map_congr_left (fun _ _ ↦ by
    rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]),
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- `regularizeBipartite` preserves well-formedness. -/
theorem regularizeBipartite_wellFormed {qL qR : ℕ} (dL dR : ℕ) {G : BipartiteLabelCover qL qR}
    (hwf : G.WellFormed) : (regularizeBipartite dL dR G).WellFormed := by
  intro e' he'
  simp only [regularizeBipartite, List.mem_flatMap, List.mem_map, List.mem_range] at he'
  rcases he' with ⟨e, he, a, ha, b, hb, rfl⟩; rcases hwf e he with ⟨hL, hR⟩
  have h1 : e.left * dL + a < e.left.succ * dL := by
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]; omega
  have h2 : e.right * dR + b < e.right.succ * dR := by
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]; omega
  exact ⟨lt_of_lt_of_le h1 (Nat.mul_le_mul_right dL hL),
    lt_of_lt_of_le h2 (Nat.mul_le_mul_right dR hR)⟩

private lemma mul_add_inj {d u₁ u₂ a₁ a₂ : ℕ} (ha₁ : a₁ < d) (ha₂ : a₂ < d)
    (h : u₁ * d + a₁ = u₂ * d + a₂) : u₁ = u₂ ∧ a₁ = a₂ := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have hdiv := congrArg (· / d) h; have hmod := congrArg (· % d) h
  rw [Nat.mul_comm u₁ d, Nat.mul_add_div hd, Nat.div_eq_of_lt ha₁,
      Nat.mul_comm u₂ d, Nat.mul_add_div hd, Nat.div_eq_of_lt ha₂] at hdiv
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha₁,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha₂] at hmod; exact ⟨by omega, hmod⟩
private lemma mul_add_div_eq {d u a : ℕ} (ha : a < d) : (u * d + a) / d = u := by
  rw [Nat.mul_comm u d, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le a) ha),
    Nat.div_eq_of_lt ha, Nat.add_zero]
private lemma mul_add_eq_iff {d u a n : ℕ} (hd : 0 < d) (ha : a < d) :
    u * d + a = n ↔ u = n / d ∧ a = n % d :=
  ⟨fun h ↦ mul_add_inj ha (Nat.mod_lt n hd) (h.trans (by rw [Nat.mul_comm, Nat.div_add_mod])),
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Nat.mul_comm, Nat.div_add_mod]⟩

/-- `regularizeBipartite` preserves simplicity. -/
theorem regularizeBipartite_isSimple {qL qR : ℕ} (dL dR : ℕ) {G : BipartiteLabelCover qL qR}
    (hsimp : G.IsSimple) : (regularizeBipartite dL dR G).IsSimple := by
  unfold BipartiteLabelCover.IsSimple regularizeBipartite
  rw [show ((G.edges.flatMap fun e ↦ (List.range dL).flatMap fun a ↦ (List.range dR).map fun b ↦
        (⟨e.left * dL + a, e.right * dR + b, e.proj⟩ : ProjectionEdge qL qR)).map
      fun e ↦ (e.left, e.right)) = (G.edges.map fun e ↦ (e.left, e.right)).flatMap fun p ↦
      (List.range dL).flatMap fun a ↦ (List.range dR).map fun b ↦
        (p.fst * dL + a, p.snd * dR + b) by
      simp [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def],
    List.nodup_flatMap]
  refine ⟨fun _ _ ↦ ?_, hsimp.imp_of_mem fun _ _ hne _ hx₁ hx₂ ↦ ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun _ _ ↦ List.nodup_range.map fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega,
      List.nodup_range.imp_of_mem fun _ _ hne _ hx₁ hx₂ ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, hEq⟩
    exact hne (by have := (Prod.mk.inj hEq).1; omega)
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx₁ hx₂
    rcases hx₁ with ⟨_, ha₁, _, hb₁, rfl⟩; rcases hx₂ with ⟨_, ha₂, _, hb₂, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hL, hR⟩
    exact hne (Prod.ext (mul_add_inj ha₂ ha₁ hL).1.symm (mul_add_inj hb₂ hb₁ hR).1.symm)

private lemma countP_range_mul_add (u d n : ℕ) (hd : 0 < d) :
    ((List.range d).map fun a ↦ u * d + a).countP (fun x ↦ decide (x = n)) =
      if decide (u = n / d) then 1 else 0 := by
  rw [List.countP_map]; by_cases h : u = n / d
  · rw [decide_eq_true h]; simp only [↓reduceIte]
    rw [List.countP_congr (q := fun a ↦ decide (a = n % d)) fun a ha ↦ by
      have hiff := mul_add_eq_iff (u := n / d) (n := n) hd (List.mem_range.mp ha)
      simp only [Function.comp_apply, decide_eq_true_eq, h, hiff, true_and],
      ← List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (Nat.mod_lt n hd)),
      List.count_eq_countP]
    exact List.countP_congr fun _ _ ↦ by simp [beq_iff_eq]
  · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact List.countP_eq_zero.mpr fun a ha ↦ by
      have hiff := mul_add_eq_iff (u := u) (n := n) hd (List.mem_range.mp ha)
      simp only [Function.comp_apply, decide_eq_true_eq, hiff, h, false_and, not_false_eq_true]

/-- For `dL, dR ≥ 1`, `regularizeBipartite dL dR` turns any `(dL, dR)`-biregular instance into a
strictly `(dL * dR)`-regular instance. -/
theorem regularizeBipartite_isRegular {qL qR : ℕ} {dL dR : ℕ} (hdL : 1 ≤ dL) (hdR : 1 ≤ dR)
    {G : BipartiteLabelCover qL qR} (hbi : G.IsBiregular dL dR) :
    (regularizeBipartite dL dR G).IsRegular (dL * dR) := by
  refine ⟨regularizeBipartite_wellFormed dL dR hbi.1, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
  · have hcount_e : ∀ e : ProjectionEdge qL qR,
        ((List.range dL).flatMap fun a ↦ (List.range dR).map fun _ ↦ e.left * dL + a).countP
          (fun x ↦ decide (x = u')) = if decide (e.left = u' / dL) then dR else 0 := fun e ↦ by
      have hconst : ∀ a ∈ List.range dL, ((List.range dR).map fun _ ↦ e.left * dL + a).countP
          (fun x ↦ decide (x = u')) = if decide (e.left * dL + a = u') then dR else 0 :=
        fun _ _ ↦ by simp [List.map_const', List.countP_replicate]
      rw [countP_flatMap_eq_sum, List.map_congr_left hconst, sum_map_ite_eq_countP_mul]
      have h1 := countP_range_mul_add e.left dL u' (by omega)
      rw [List.countP_map] at h1; dsimp only [Function.comp_def] at h1
      exact (congrArg (· * dR) h1).trans (by cases decide (e.left = u' / dL) <;> simp)
    unfold BipartiteLabelCover.leftDegree
    rw [show (fun e : ProjectionEdge qL qR ↦ decide (e.left = u')) =
        (fun x ↦ decide (x = u')) ∘ ProjectionEdge.left from rfl, ← List.countP_map,
      show (regularizeBipartite dL dR G).edges.map ProjectionEdge.left = G.edges.flatMap fun e ↦
        (List.range dL).flatMap fun a ↦ (List.range dR).map fun _ ↦ e.left * dL + a by
        simp [regularizeBipartite, List.map_flatMap, List.map_map, Function.comp_def],
      countP_flatMap_eq_sum, List.map_congr_left fun e _ ↦ hcount_e e, sum_map_ite_eq_countP_mul]
    exact congrArg (· * dR) (hbi.2.1 (u' / dL) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hu'))
  · have hcount_e : ∀ e : ProjectionEdge qL qR,
        ((List.range dL).flatMap fun _ ↦ (List.range dR).map fun b ↦ e.right * dR + b).countP
          (fun x ↦ decide (x = v')) = if decide (e.right = v' / dR) then dL else 0 := fun e ↦ by
      rw [countP_flatMap_eq_sum, List.map_congr_left (fun _ _ ↦ countP_range_mul_add e.right dR v'
        (by omega)), List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
      cases decide (e.right = v' / dR) <;> simp
    unfold BipartiteLabelCover.rightDegree
    rw [show (fun e : ProjectionEdge qL qR ↦ decide (e.right = v')) =
        (fun x ↦ decide (x = v')) ∘ ProjectionEdge.right from rfl, ← List.countP_map,
      show (regularizeBipartite dL dR G).edges.map ProjectionEdge.right = G.edges.flatMap fun e ↦
        (List.range dL).flatMap fun _ ↦ (List.range dR).map fun b ↦ e.right * dR + b by
        simp [regularizeBipartite, List.map_flatMap, List.map_map, Function.comp_def],
      countP_flatMap_eq_sum, List.map_congr_left fun e _ ↦ hcount_e e, sum_map_ite_eq_countP_mul]
    exact (congrArg (· * dL)
      (hbi.2.2 (v' / dR) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hv'))).trans (Nat.mul_comm _ _)

/-- For `dL, dR ≥ 1`, `regularizeBipartite dL dR` preserves satisfiability. -/
theorem regularizeBipartite_satisfiable_iff {qL qR : ℕ} {dL dR : ℕ} (hdL : 1 ≤ dL) (hdR : 1 ≤ dR)
    (G : BipartiteLabelCover qL qR) :
    (regularizeBipartite dL dR G).IsSatisfiable ↔ G.IsSatisfiable :=
  ⟨fun ⟨ℓ', r', hsat⟩ ↦ ⟨fun u ↦ ℓ' (u * dL), fun v ↦ r' (v * dR), fun e he ↦ by
    simpa using hsat ⟨e.left * dL + 0, e.right * dR + 0, e.proj⟩ (by
      simp only [regularizeBipartite, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨e, he, 0, by omega, 0, by omega, rfl⟩)⟩,
   fun ⟨ℓ, r, hsat⟩ ↦ ⟨fun u' ↦ ℓ (u' / dL), fun v' ↦ r (v' / dR), fun e' he' ↦ by
    simp only [regularizeBipartite, List.mem_flatMap, List.mem_map, List.mem_range] at he'
    rcases he' with ⟨e, he, a, ha, b, hb, rfl⟩
    simpa [mul_add_div_eq ha, mul_add_div_eq hb] using hsat e he⟩⟩

private lemma countP_range_eq_sum {n : ℕ} (p : ℕ → Bool) :
    (List.range n).countP p = ∑ k ∈ Finset.range n, if p k then 1 else 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [List.range_succ, List.countP_append, Finset.sum_range_succ, ih]; simp
private lemma countP_sat_regularizeBipartite_eq_sum {qL qR : ℕ} (dL dR : ℕ)
    (G : BipartiteLabelCover qL qR) (ℓ' : ℕ → Fin qL) (r' : ℕ → Fin qR) :
    ((regularizeBipartite dL dR G).edges.countP
      fun e' ↦ decide (e'.proj (ℓ' e'.left) = r' e'.right)) =
    ∑ a ∈ Finset.range dL, ∑ b ∈ Finset.range dR,
      G.edges.countP fun e ↦ decide (e.proj (ℓ' (e.left * dL + a)) = r' (e.right * dR + b)) := by
  have aux : ∀ L : List (ProjectionEdge qL qR),
      ((L.flatMap fun e ↦ (List.range dL).flatMap fun a ↦ (List.range dR).map fun b ↦
        (⟨e.left * dL + a, e.right * dR + b, e.proj⟩ : ProjectionEdge qL qR)).countP
          fun e' ↦ decide (e'.proj (ℓ' e'.left) = r' e'.right)) = ∑ a ∈ Finset.range dL,
        ∑ b ∈ Finset.range dR, L.countP fun e ↦
          decide (e.proj (ℓ' (e.left * dL + a)) = r' (e.right * dR + b)) := by
    intro L; induction L with | nil => simp | cons e L ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
      have hhead : (((List.range dL).flatMap fun a ↦ (List.range dR).map fun b ↦
            (⟨e.left * dL + a, e.right * dR + b, e.proj⟩ : ProjectionEdge qL qR)).countP
              fun e' ↦ decide (e'.proj (ℓ' e'.left) = r' e'.right)) =
          ∑ a ∈ Finset.range dL, ∑ b ∈ Finset.range dR,
            if decide (e.proj (ℓ' (e.left * dL + a)) = r' (e.right * dR + b)) then 1 else 0 := by
        rw [countP_flatMap_eq_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [List.countP_map]; exact countP_range_eq_sum _
      rw [hhead, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by omega
  exact aux G.edges

/-- For `dL, dR ≥ 1` and `qL, qR ≥ 1`, `regularizeBipartite dL dR` preserves `optValue`. -/
theorem regularizeBipartite_optValue_eq {qL qR : ℕ} {dL dR : ℕ}
    (hdL : 1 ≤ dL) (hdR : 1 ≤ dR) (hqL : 0 < qL) (hqR : 0 < qR)
    (G : BipartiteLabelCover qL qR) : (regularizeBipartite dL dR G).optValue = G.optValue := by
  by_cases h0 : G.edges.length = 0
  · have hsat : G.IsSatisfiable := ⟨fun _ ↦ ⟨0, hqL⟩, fun _ ↦ ⟨0, hqR⟩,
      fun e he ↦ by simp [List.eq_nil_of_length_eq_zero h0] at he⟩
    rw [(G.optValue_eq_one_iff hqL hqR).mpr hsat,
      ((regularizeBipartite dL dR G).optValue_eq_one_iff hqL hqR).mpr
        ((regularizeBipartite_satisfiable_iff hdL hdR G).mpr hsat)]
  have hm_pos : (0 : ℝ) < G.edges.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hlen' := regularizeBipartite_edges_length dL dR G
  have h0' : (regularizeBipartite dL dR G).edges.length ≠ 0 := by
    rw [hlen']; exact Nat.mul_ne_zero h0 (Nat.mul_ne_zero (by omega) (by omega))
  apply le_antisymm
  · rw [BipartiteLabelCover.optValue_le_iff _ hqL hqR]; intro ℓ' r'
    unfold BipartiteLabelCover.assignValue
    rw [ite_eq_right (fun h ↦ absurd h h0'), countP_sat_regularizeBipartite_eq_sum, hlen']
    refine (div_le_iff₀ (by push_cast; positivity)).mpr ?_
    rw [Nat.cast_sum]; simp_rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      show ((G.edges.countP fun e ↦
          decide (e.proj (ℓ' (e.left * dL + a)) = r' (e.right * dR + b))) : ℝ) ≤
        G.optValue * (G.edges.length : ℝ) from by
      have hle := BipartiteLabelCover.assignValue_le_optValue G hqR
        (fun u ↦ ℓ' (u * dL + a)) (fun v ↦ r' (v * dR + b))
      unfold BipartiteLabelCover.assignValue at hle; rw [ite_eq_right (fun h ↦ absurd h h0)] at hle
      exact (div_le_iff₀ hm_pos).mp hle).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
  · rw [BipartiteLabelCover.optValue_le_iff _ hqL hqR]; intro ℓ r
    let ℓ' : ℕ → Fin qL := fun u' ↦ ℓ (u' / dL); let r' : ℕ → Fin qR := fun v' ↦ r (v' / dR)
    have heq : (regularizeBipartite dL dR G).assignValue ℓ' r' = G.assignValue ℓ r := by
      unfold BipartiteLabelCover.assignValue
      rw [ite_eq_right (fun h ↦ absurd h h0'), ite_eq_right (fun h ↦ absurd h h0),
        countP_sat_regularizeBipartite_eq_sum, hlen']
      have hterm : ∀ a ∈ Finset.range dL, ∀ b ∈ Finset.range dR, (G.edges.countP fun e ↦
            decide (e.proj (ℓ' (e.left * dL + a)) = r' (e.right * dR + b))) =
          (G.edges.countP fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) := fun a ha b hb ↦
        List.countP_congr fun e _ ↦ by
          simp [ℓ', r', mul_add_div_eq (Finset.mem_range.mp ha),
            mul_add_div_eq (Finset.mem_range.mp hb)]
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hterm a ha b hb]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; push_cast; field_simp
    exact heq ▸ BipartiteLabelCover.assignValue_le_optValue _ hqR ℓ' r'

/-- For fixed `dL, dR, qL, qR`, `regularizeBipartite dL dR` is polynomial-time computable. -/
theorem isPolyTime_regularizeBipartite (dL dR qL qR : ℕ) :
    ComputableInPolyTime (regularizeBipartite (qL := qL) (qR := qR) dL dR)
      (encodeBipartiteLabelCover qL qR) (encodeBipartiteLabelCover qL qR) := by
  have hGT := isPolyTime_bipartiteLC_toTuple (qL := qL) (qR := qR)
  have hEdge : ComputableInPolyTime (fun e : ProjectionEdge qL qR ↦ (List.range dL).flatMap fun a ↦
        (List.range dR).map fun b ↦
          (⟨e.left * dL + a, e.right * dR + b, e.proj⟩ : ProjectionEdge qL qR))
      (encProjectionEdge qL qR) (encList (encProjectionEdge qL qR)) :=
    ComputableInPolyTime.flatMapConst (List.range dL) fun a _ ↦
      ComputableInPolyTime.mapConst (List.range dR) fun b _ ↦ isPolyTime_projEdge_mk
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
          isPolyTime_projEdge_left (ComputableInPolyTime.const dL)) (ComputableInPolyTime.const a))
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
          isPolyTime_projEdge_right (ComputableInPolyTime.const dR)) (ComputableInPolyTime.const b))
        isPolyTime_projEdge_proj
  exact isPolyTime_bipartiteLC_mk
    (ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.fst _ _).comp hGT)
      (ComputableInPolyTime.const dL))
    (ComputableInPolyTime.unary_mul'
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hGT)
      (ComputableInPolyTime.const dR))
    (ComputableInPolyTime.flatMapWithInput
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp hGT)
      (hEdge.comp (ComputableInPolyTime.snd _ _)))

/-! ### Section 4: Mixed-Radix `k`-Fold Parallel Repetition and Arbitrarily Small Soundness -/

private def radixEncode (N : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0 | k + 1, t => t 0 + N * radixEncode N k (Fin.tail t)
private def radixDecode (N : ℕ) : (k : ℕ) → ℕ → Fin k → ℕ
  | 0, _ => Fin.elim0 | k + 1, x => Fin.cons (x % N) (radixDecode N k (x / N))
private lemma radixEncode_lt (N : ℕ) : ∀ (k : ℕ) {t : Fin k → ℕ},
    (∀ i, t i < N) → radixEncode N k t < N ^ k
  | 0, _, _ => by simp [radixEncode]
  | k + 1, t, ht => by
    have h0 := ht 0
    have h2 : N * (radixEncode N k (Fin.tail t) + 1) ≤ N * N ^ k :=
      Nat.mul_le_mul_left N (radixEncode_lt N k fun i ↦ ht i.succ)
    simp only [radixEncode, pow_succ']; nlinarith
private lemma radixDecode_radixEncode (N : ℕ) : ∀ (k : ℕ) {t : Fin k → ℕ},
    (∀ i, t i < N) → radixDecode N k (radixEncode N k t) = t
  | 0, _, _ => funext fun i ↦ i.elim0
  | k + 1, t, ht => by
    have h0 := ht 0
    have hmod : (t 0 + N * radixEncode N k (Fin.tail t)) % N = t 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (t 0 + N * radixEncode N k (Fin.tail t)) / N = radixEncode N k (Fin.tail t) := by
      rw [Nat.add_comm, Nat.mul_comm N _, mul_add_div_eq h0]
    simp only [radixEncode, radixDecode, hmod, hdiv,
      radixDecode_radixEncode N k (t := Fin.tail t) fun i ↦ ht i.succ]
    exact Fin.cons_self_tail t
private lemma radixDecode_lt_and_encode (N : ℕ) : ∀ (k : ℕ) {x : ℕ},
    x < N ^ k → (∀ i, radixDecode N k x i < N) ∧ radixEncode N k (radixDecode N k x) = x
  | 0, x, hx => ⟨fun i ↦ i.elim0, by simp only [pow_zero] at hx; simp [radixEncode]; omega⟩
  | k + 1, x, hx => by
    rw [pow_succ'] at hx; have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hx
    obtain ⟨hlt, henc⟩ := radixDecode_lt_and_encode N k
      ((Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.mul_comm]; exact hx))
    refine ⟨fun i ↦ Fin.cases (Nat.mod_lt x hN) hlt i, ?_⟩
    simp only [radixEncode, radixDecode, Fin.cons_zero, Fin.tail_cons, henc]
    rw [Nat.add_comm]; exact Nat.div_add_mod x N
private def radixFinEquiv (N k : ℕ) : (Fin k → Fin N) ≃ Fin (N ^ k) :=
  ⟨fun t ↦ ⟨radixEncode N k fun i ↦ (t i).val, radixEncode_lt N k fun i ↦ (t i).isLt⟩,
   fun x i ↦ ⟨radixDecode N k x.val i, (radixDecode_lt_and_encode N k x.isLt).1 i⟩,
   fun t ↦ funext fun i ↦ Fin.ext (congrFun (radixDecode_radixEncode N k fun j ↦ (t j).isLt) i),
   fun x ↦ Fin.ext (radixDecode_lt_and_encode N k x.isLt).2⟩
private def prodProj (qL qR : ℕ) {k : ℕ} (ps : Fin k → Fin qL → Fin qR) :
    Fin (qL ^ k) → Fin (qR ^ k) :=
  fun x ↦ radixFinEquiv qR k fun i ↦ ps i ((radixFinEquiv qL k).symm x i)
private def consProj (qL qR k : ℕ) (p : Fin qL → Fin qR) (ps : Fin (qL ^ k) → Fin (qR ^ k)) :
    Fin (qL ^ (k + 1)) → Fin (qR ^ (k + 1)) := fun x ↦
  let a := (radixFinEquiv qL (k + 1)).symm x
  radixFinEquiv qR (k + 1)
    (Fin.cons (p (a 0)) ((radixFinEquiv qR k).symm (ps (radixFinEquiv qL k (Fin.tail a)))))
private lemma consProj_prodProj (qL qR k : ℕ) (p : Fin qL → Fin qR) (ps : Fin k → Fin qL → Fin qR) :
    consProj qL qR k p (prodProj qL qR ps) = prodProj qL qR (Fin.cons p ps) := by
  funext x; simp only [consProj, prodProj, Equiv.symm_apply_apply]
  congr 1; funext i; exact Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i
private def parallelRepeatEdges {qL qR : ℕ} (nL nR : ℕ) :
    (k : ℕ) → List (ProjectionEdge qL qR) → List (ProjectionEdge (qL ^ k) (qR ^ k))
  | 0, _ => [⟨0, 0, fun _ ↦ ⟨0, Nat.zero_lt_one⟩⟩]
  | k + 1, es => es.flatMap fun d ↦ (parallelRepeatEdges nL nR k es).map fun e ↦
      ⟨d.left + nL * e.left, d.right + nR * e.right, consProj qL qR k d.proj e.proj⟩

/-- Mixed-radix `k`-fold parallel repetition of `G`: uses base-`numLeft`/base-`numRight` vertex
encoding (`numLeft ^ k`, `numRight ^ k`) and alphabets `(Fin (qL ^ k), Fin (qR ^ k))`. -/
def parallelRepeat {qL qR : ℕ} (k : ℕ) (G : BipartiteLabelCover qL qR) :
    BipartiteLabelCover (qL ^ k) (qR ^ k) where
  numLeft := G.numLeft ^ k
  numRight := G.numRight ^ k
  edges := parallelRepeatEdges G.numLeft G.numRight k G.edges

private def repProjEdge {qL qR : ℕ} (nL nR : ℕ) {k : ℕ} (es : Fin k → ProjectionEdge qL qR) :
    ProjectionEdge (qL ^ k) (qR ^ k) :=
  ⟨radixEncode nL k fun i ↦ (es i).left, radixEncode nR k fun i ↦ (es i).right,
   prodProj qL qR fun i ↦ (es i).proj⟩
private lemma parallelRepeatEdges_eq_map_tuples {qL qR : ℕ} (nL nR : ℕ)
    (es : List (ProjectionEdge qL qR)) : ∀ k : ℕ,
      parallelRepeatEdges nL nR k es =
        (Cslib.PCP.Encoded.LabelCoverRepetition.tuples k es).map (repProjEdge nL nR)
  | 0 => by
    simp only [parallelRepeatEdges, Cslib.PCP.Encoded.LabelCoverRepetition.tuples,
      List.map_cons, List.map_nil, repProjEdge, radixEncode]
    exact congrArg (· :: []) (ProjectionEdge.ext rfl rfl
      (funext fun _ ↦ Fin.ext (by simp [prodProj, radixFinEquiv, radixEncode])))
  | k + 1 => by
    simp only [parallelRepeatEdges, Cslib.PCP.Encoded.LabelCoverRepetition.tuples,
      List.map_flatMap, List.map_map, Function.comp_def,
      parallelRepeatEdges_eq_map_tuples nL nR es k]
    congr 1; funext d; congr 1; funext t
    have hL : (fun i ↦ ((Fin.cons d t : Fin (k + 1) → ProjectionEdge qL qR) i).left) =
        Fin.cons d.left (fun i ↦ (t i).left) := funext (Fin.cases rfl fun _ ↦ rfl)
    have hR : (fun i ↦ ((Fin.cons d t : Fin (k + 1) → ProjectionEdge qL qR) i).right) =
        Fin.cons d.right (fun i ↦ (t i).right) := funext (Fin.cases rfl fun _ ↦ rfl)
    have hP : (fun i ↦ ((Fin.cons d t : Fin (k + 1) → ProjectionEdge qL qR) i).proj) =
        Fin.cons d.proj (fun i ↦ (t i).proj) := funext (Fin.cases rfl fun _ ↦ rfl)
    exact ProjectionEdge.ext (by simp [repProjEdge, radixEncode, hL])
      (by simp [repProjEdge, radixEncode, hR]) (by simp [repProjEdge, consProj_prodProj, hP])
/-- Left vertex count of `parallelRepeat k G` equals `G.numLeft ^ k`. -/
@[simp] theorem parallelRepeat_numLeft {qL qR : ℕ} (k : ℕ) (G : BipartiteLabelCover qL qR) :
    (parallelRepeat k G).numLeft = G.numLeft ^ k := by rfl

/-- Right vertex count of `parallelRepeat k G` equals `G.numRight ^ k`. -/
@[simp] theorem parallelRepeat_numRight {qL qR : ℕ} (k : ℕ) (G : BipartiteLabelCover qL qR) :
    (parallelRepeat k G).numRight = G.numRight ^ k := by rfl

/-- Edge count of `parallelRepeat k G` equals `G.edges.length ^ k`. -/
@[simp] theorem parallelRepeat_edges_length {qL qR : ℕ} (k : ℕ) (G : BipartiteLabelCover qL qR) :
    (parallelRepeat k G).edges.length = G.edges.length ^ k := by
  simp [parallelRepeat, parallelRepeatEdges_eq_map_tuples]

/-- `parallelRepeat` preserves well-formedness. -/
theorem parallelRepeat_wellFormed {qL qR : ℕ} (k : ℕ) {G : BipartiteLabelCover qL qR}
    (hwf : G.WellFormed) : (parallelRepeat k G).WellFormed := by
  intro e he; simp only [parallelRepeat, parallelRepeatEdges_eq_map_tuples, List.mem_map,
    Cslib.PCP.Encoded.LabelCoverRepetition.mem_tuples] at he
  rcases he with ⟨t, ht, rfl⟩
  exact ⟨radixEncode_lt G.numLeft k fun i ↦ (hwf (t i) (ht i)).1,
    radixEncode_lt G.numRight k fun i ↦ (hwf (t i) (ht i)).2⟩

/-- `parallelRepeat` preserves simplicity on well-formed instances. -/
theorem parallelRepeat_isSimple {qL qR : ℕ} (k : ℕ) {G : BipartiteLabelCover qL qR}
    (hwf : G.WellFormed) (hsimp : G.IsSimple) : (parallelRepeat k G).IsSimple := by
  unfold BipartiteLabelCover.IsSimple parallelRepeat; induction k with
  | zero => simp [parallelRepeatEdges]
  | succ k ih =>
    simp only [parallelRepeatEdges, List.map_flatMap]; rw [List.nodup_flatMap]
    refine ⟨fun d hd ↦ ?_,
      (List.pairwise_map.mp hsimp).imp_of_mem fun {d₁ d₂} hd₁ hd₂ hne x h₁ h₂ ↦ ?_⟩
    · have h0L := lt_of_le_of_lt (Nat.zero_le _) (hwf d hd).1
      have h0R := lt_of_le_of_lt (Nat.zero_le _) (hwf d hd).2
      rw [show (((parallelRepeatEdges G.numLeft G.numRight k G.edges).map fun e ↦
            (⟨d.left + G.numLeft * e.left, d.right + G.numRight * e.right,
              consProj qL qR k d.proj e.proj⟩ :
              ProjectionEdge (qL ^ (k + 1)) (qR ^ (k + 1)))).map fun e ↦ (e.left, e.right)) =
          ((parallelRepeatEdges G.numLeft G.numRight k G.edges).map fun e ↦ (e.left, e.right)).map
            fun p ↦ (d.left + G.numLeft * p.fst, d.right + G.numRight * p.snd) by
          simp [List.map_map, Function.comp_def]]
      refine ih.map fun p₁ p₂ hEq ↦ ?_; rcases Prod.mk.inj hEq with ⟨hL, hR⟩
      exact Prod.ext (Nat.mul_left_cancel h0L (by omega)) (Nat.mul_left_cancel h0R (by omega))
    · simp only [List.mem_map] at h₁ h₂
      rcases h₁ with ⟨_, ⟨e₁, _, rfl⟩, rfl⟩; rcases h₂ with ⟨_, ⟨e₂, _, rfl⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hL, hR⟩; dsimp only at hL hR
      have hdL := (mul_add_inj (hwf d₂ hd₂).1 (hwf d₁ hd₁).1
        (by linarith : e₂.left * G.numLeft + d₂.left = e₁.left * G.numLeft + d₁.left)).2.symm
      have hdR := (mul_add_inj (hwf d₂ hd₂).2 (hwf d₁ hd₁).2
        (by linarith : e₂.right * G.numRight + d₂.right = e₁.right * G.numRight + d₁.right)).2.symm
      exact hne (Prod.ext hdL hdR)

private lemma add_mul_eq_iff {N a b u : ℕ} (hN : 0 < N) (ha : a < N) :
    a + N * b = u ↔ a = u % N ∧ b = u / N := by
  have h := mul_add_eq_iff (d := N) (u := b) (a := a) (n := u) hN ha
  rw [Nat.add_comm a (N * b), Nat.mul_comm N b]; exact h.trans and_comm
private lemma countP_prod_step {α β : Type*} (L : List α) (M : List β) (f : α → ℕ) (g : β → ℕ)
    (N u d_step : ℕ) (hN : 0 < N) (hf : ∀ a ∈ L, f a < N)
    (hM : M.countP (fun b ↦ decide (g b = u / N)) = d_step) :
    (L.flatMap fun a ↦ M.map fun b ↦ f a + N * g b).countP (fun x ↦ decide (x = u)) =
      (L.countP fun a ↦ decide (f a = u % N)) * d_step := by
  rw [countP_flatMap_eq_sum]; have hterm : ∀ a ∈ L,
      (M.map fun b ↦ f a + N * g b).countP (fun x ↦ decide (x = u)) =
        if decide (f a = u % N) then d_step else 0 := fun a ha ↦ by
    rw [List.countP_map]; by_cases hfa : f a = u % N
    · rw [decide_eq_true hfa]; simp only [↓reduceIte]
      rw [List.countP_congr (q := fun b ↦ decide (g b = u / N)) fun b _ ↦ by
        have hiff := add_mul_eq_iff (a := u % N) (b := g b) (u := u) hN (Nat.mod_lt u hN)
        simp only [Function.comp_apply, decide_eq_true_eq, hfa, hiff, true_and]]
      exact hM
    · rw [decide_eq_false hfa]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.countP_eq_zero.mpr fun b _ ↦ by
        have hiff := add_mul_eq_iff (b := g b) (u := u) hN (hf a ha)
        simp only [Function.comp_apply, decide_eq_true_eq, hiff, hfa, false_and, not_false_eq_true]
  rw [List.map_congr_left hterm, sum_map_ite_eq_countP_mul]
private lemma parallelRepeat_side_deg {qL qR : ℕ} (nL nR d : ℕ) (es : List (ProjectionEdge qL qR))
    (side : ∀ {a b}, ProjectionEdge a b → ℕ) (N : ℕ)
    (hstep : ∀ k (x : ProjectionEdge qL qR) (y : ProjectionEdge (qL ^ k) (qR ^ k)),
      side (⟨x.left + nL * y.left, x.right + nR * y.right, consProj qL qR k x.proj y.proj⟩ :
        ProjectionEdge (qL ^ (k + 1)) (qR ^ (k + 1))) = side x + N * side y)
    (h0 : side (⟨0, 0, fun _ ↦ 0⟩ : ProjectionEdge 1 1) = 0)
    (hb : ∀ x ∈ es, side x < N) (hd : ∀ u < N, es.countP (fun x ↦ decide (side x = u)) = d) :
    ∀ k u, u < N ^ k →
      (parallelRepeatEdges nL nR k es).countP (fun x ↦ decide (side x = u)) = d ^ k := by
  intro k; induction k with
  | zero =>
    intro u hu; have : u = 0 := by simp at hu; omega
    subst this; simp [parallelRepeatEdges, h0]
  | succ k ih =>
    intro u hu; rw [pow_succ'] at hu
    have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hu
    have hflat : (parallelRepeatEdges nL nR (k + 1) es).map side =
        es.flatMap fun x ↦ (parallelRepeatEdges nL nR k es).map fun y ↦ side x + N * side y := by
      simp [parallelRepeatEdges, List.map_flatMap, List.map_map, Function.comp_def, hstep]
    rw [show (fun x : ProjectionEdge (qL ^ (k + 1)) (qR ^ (k + 1)) ↦ decide (side x = u)) =
        (fun z ↦ decide (z = u)) ∘ side from rfl, ← List.countP_map, hflat,
      countP_prod_step es (parallelRepeatEdges nL nR k es) side side N u (d ^ k) hN hb
        (ih (u / N) ((Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.mul_comm]; exact hu))),
      hd (u % N) (Nat.mod_lt u hN), pow_succ']
private lemma parallelRepeat_isBiregular {qL qR : ℕ} (k : ℕ) {dL dR : ℕ}
    {G : BipartiteLabelCover qL qR} (hbi : G.IsBiregular dL dR) :
    (parallelRepeat k G).IsBiregular (dL ^ k) (dR ^ k) :=
  ⟨parallelRepeat_wellFormed k hbi.1,
   parallelRepeat_side_deg G.numLeft G.numRight dL G.edges ProjectionEdge.left G.numLeft
     (fun _ _ _ ↦ rfl) rfl (fun d hd ↦ (hbi.1 d hd).1) hbi.2.1 k,
   parallelRepeat_side_deg G.numLeft G.numRight dR G.edges ProjectionEdge.right G.numRight
     (fun _ _ _ ↦ rfl) rfl (fun d hd ↦ (hbi.1 d hd).2) hbi.2.2 k⟩

/-- For every `k ≥ 1`, `parallelRepeat k` sends any `d`-regular instance to a strictly
`d ^ k`-regular instance (with zero isolated vertices). -/
theorem parallelRepeat_isRegular {qL qR : ℕ} {k d : ℕ} (_hk : 1 ≤ k)
    {G : BipartiteLabelCover qL qR} (hreg : G.IsRegular d) :
    (parallelRepeat k G).IsRegular (d ^ k) := parallelRepeat_isBiregular k hreg

/-- `parallelRepeat` preserves satisfiability on well-formed instances. -/
theorem parallelRepeat_satisfiable {qL qR : ℕ} (k : ℕ) {G : BipartiteLabelCover qL qR}
    (hwf : G.WellFormed) (hsat : G.IsSatisfiable) : (parallelRepeat k G).IsSatisfiable := by
  rcases hsat with ⟨ℓ, r, hℓr⟩
  refine ⟨fun u ↦ radixFinEquiv qL k fun i ↦ ℓ (radixDecode G.numLeft k u i),
    fun v ↦ radixFinEquiv qR k fun i ↦ r (radixDecode G.numRight k v i), fun e he ↦ ?_⟩
  simp only [parallelRepeat, parallelRepeatEdges_eq_map_tuples, List.mem_map,
    Cslib.PCP.Encoded.LabelCoverRepetition.mem_tuples] at he
  rcases he with ⟨t, ht, rfl⟩
  simp only [repProjEdge, prodProj, Equiv.symm_apply_apply,
    radixDecode_radixEncode G.numLeft k fun i ↦ (hwf (t i) (ht i)).1,
    radixDecode_radixEncode G.numRight k fun i ↦ (hwf (t i) (ht i)).2]
  congr 1; funext i; exact hℓr (t i) (ht i)

private noncomputable def toTwoProverGame {qL qR : ℕ} (G : BipartiteLabelCover qL qR)
    (hwf : G.WellFormed) (hne : G.edges ≠ []) :
    TwoProverGame (Fin G.numLeft) (Fin G.numRight) (Fin qL) (Fin qR) :=
  have : Nonempty (Fin G.edges.length) := ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩
  { questions := (Cslib.Probability.PMF.uniformOfFintype (Fin G.edges.length)).map fun i ↦
      (⟨(G.edges.get i).left, (hwf _ (List.get_mem _ _)).1⟩,
       ⟨(G.edges.get i).right, (hwf _ (List.get_mem _ _)).2⟩)
    accepts := fun x y a b ↦ ∀ e ∈ G.edges, e.left = x.val → e.right = y.val → e.proj a = b }
private lemma value_toTwoProverGame_le {qL qR : ℕ} (hqL : 0 < qL) (hqR : 0 < qR)
    (G : BipartiteLabelCover qL qR) (hwf : G.WellFormed) (hne : G.edges ≠ []) :
    (toTwoProverGame G hwf hne).value ≤ G.optValue := by
  classical
  have : Nonempty (Fin qL) := ⟨⟨0, hqL⟩⟩; have : Nonempty (Fin qR) := ⟨⟨0, hqR⟩⟩
  have : Nonempty (Fin G.edges.length) := ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩
  refine ciSup_le fun ha ↦ ciSup_le fun hb ↦ ?_
  let ℓ : ℕ → Fin qL := fun u ↦ if h : u < G.numLeft then ha ⟨u, h⟩ else ⟨0, hqL⟩
  let r : ℕ → Fin qR := fun v ↦ if h : v < G.numRight then hb ⟨v, h⟩ else ⟨0, hqR⟩
  refine le_trans ?_ (BipartiteLabelCover.assignValue_le_optValue G hqR ℓ r)
  unfold BipartiteLabelCover.assignValue
  rw [ite_eq_right (fun h ↦ absurd h (List.length_pos_iff.mpr hne).ne'), TwoProverGame.winProb,
    toTwoProverGame, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin,
    show G.edges.countP (fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) =
      #{i : Fin G.edges.length | (G.edges.get i).proj (ℓ (G.edges.get i).left) =
        r (G.edges.get i).right} by
      rw [List.countP_eq_length_filter]
      conv_lhs => rw [show G.edges = (List.finRange G.edges.length).map G.edges.get by simp]
      rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
        ((List.nodup_finRange G.edges.length).filter
          ((fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) ∘ G.edges.get))]
      congr 1; ext i; simp]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
    at hi ⊢
  obtain ⟨hL, hR⟩ := hwf _ (List.get_mem G.edges i)
  simpa only [ℓ, r, dite_eq_left hL, dite_eq_left hR] using hi _ (List.get_mem _ _) rfl rfl
private lemma optValue_parallelRepeat_le_value_pow {qL qR : ℕ} (hqL : 0 < qL) (hqR : 0 < qR)
    {G : BipartiteLabelCover qL qR} (hwf : G.WellFormed) (hsimp : G.IsSimple)
    (hne : G.edges ≠ []) (k : ℕ) :
    (parallelRepeat k G).optValue ≤ ((toTwoProverGame G hwf hne).pow k).value := by
  classical
  have : Nonempty (Fin G.edges.length) := ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩
  have hpow0 : (parallelRepeat k G).edges.length ≠ 0 := by
    rw [parallelRepeat_edges_length]; exact pow_ne_zero k (List.length_pos_iff.mpr hne).ne'
  rw [BipartiteLabelCover.optValue_le_iff _ (Nat.pow_pos hqL) (Nat.pow_pos hqR)]; intro ℓ r
  let ha : (Fin k → Fin G.numLeft) → Fin k → Fin qL :=
    fun x ↦ (radixFinEquiv qL k).symm (ℓ (radixFinEquiv G.numLeft k x).val)
  let hb : (Fin k → Fin G.numRight) → Fin k → Fin qR :=
    fun y ↦ (radixFinEquiv qR k).symm (r (radixFinEquiv G.numRight k y).val)
  refine le_trans ?_ (((toTwoProverGame G hwf hne).pow k).winProb_le_value ha hb)
  have hq : ((toTwoProverGame G hwf hne).pow k).questions =
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin G.edges.length)).map fun t ↦
        (fun i ↦ (⟨(G.edges.get (t i)).left, (hwf _ (List.get_mem _ _)).1⟩ : Fin G.numLeft),
         fun i ↦ (⟨(G.edges.get (t i)).right, (hwf _ (List.get_mem _ _)).2⟩ : Fin G.numRight)) := by
    simp only [TwoProverGame.pow, toTwoProverGame]
    rw [Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype, PMF.map_comp]; rfl
  unfold BipartiteLabelCover.assignValue
  rw [ite_eq_right (fun h ↦ absurd h hpow0), parallelRepeat_edges_length]
  simp only [parallelRepeat, parallelRepeatEdges_eq_map_tuples, List.countP_map,
    Cslib.PCP.Encoded.LabelCoverRepetition.countP_tuples]
  rw [TwoProverGame.winProb, hq, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]; push_cast
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun t ht ↦ ?_))
    (by positivity)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq,
    TwoProverGame.pow, toTwoProverGame, Function.comp_apply, decide_eq_true_eq] at ht ⊢
  intro i d hd hL hR
  have hdeq : d = G.edges.get (t i) := by
    obtain ⟨j, rfl⟩ := List.get_of_mem hd
    have hpair : ((G.edges.get j).left, (G.edges.get j).right) =
        ((G.edges.get (t i)).left, (G.edges.get (t i)).right) := Prod.ext hL hR
    have hidx := (List.nodup_iff_injective_get.mp hsimp) (by
      simpa using hpair :
        (G.edges.map fun e ↦ (e.left, e.right)).get (j.cast (List.length_map _).symm) =
          (G.edges.map fun e ↦ (e.left, e.right)).get ((t i).cast (List.length_map _).symm))
    rw [Fin.ext (by simpa using congrArg Fin.val hidx : j.val = (t i).val)]
  rw [hdeq]; have hsymm := congrArg (fun z ↦ (radixFinEquiv qR k).symm z i) ht
  simp only [repProjEdge, prodProj, Equiv.symm_apply_apply] at hsymm; exact hsymm

/-- **Parallel repetition soundness bound** (Raz 1998, Holenstein 2009): for any well-formed,
simple instance `G` with `2 ≤ qL * qR` and `G.optValue ≤ 1 - ε`,
`(parallelRepeat k G).optValue ≤ (1 - ε ^ 3 / 6000) ^ (k / log₂ (qL * qR))`. -/
theorem parallelRepeat_optValue_le {qL qR : ℕ} (hq : 2 ≤ qL * qR)
    {G : BipartiteLabelCover qL qR} (hwf : G.WellFormed) (hsimp : G.IsSimple)
    {ε : ℝ} (hval : G.optValue ≤ 1 - ε) (k : ℕ) :
    (parallelRepeat k G).optValue ≤
      (1 - ε ^ 3 / 6000) ^ ((k : ℝ) / Real.logb 2 ((qL * qR : ℕ) : ℝ)) := by
  have hqL : 0 < qL := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq
  have hqR : 0 < qR := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq
  have hcard : 2 ≤ Fintype.card (Fin qL) * Fintype.card (Fin qR) := by simpa using hq
  have ht : 0 ≤ (k : ℝ) / Real.logb 2 ((qL * qR : ℕ) : ℝ) := div_nonneg k.cast_nonneg
    (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ qL * qR)))
  rcases eq_or_ne G.edges [] with hnil | hne
  · have hsat : G.IsSatisfiable :=
      ⟨fun _ ↦ ⟨0, hqL⟩, fun _ ↦ ⟨0, hqR⟩, by simp [BipartiteLabelCover.Satisfies, hnil]⟩
    have hopt1 : G.optValue = 1 := (G.optValue_eq_one_iff hqL hqR).mpr hsat
    have hε3 : ε ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
    exact ((parallelRepeat k G).optValue_mem_Icc (Nat.pow_pos hqL) (Nat.pow_pos hqR)).2.trans
      (Real.one_le_rpow (by linarith) ht)
  · have hv := (value_toTwoProverGame_le hqL hqR G hwf hne).trans hval
    have hpr := (toTwoProverGame G hwf hne).value_pow_le_of_value_le hcard hv k
    rw [show ((Fintype.card (Fin qL) : ℝ) * (Fintype.card (Fin qR) : ℝ)) =
      ((qL * qR : ℕ) : ℝ) by simp] at hpr
    exact (optValue_parallelRepeat_le_value_pow hqL hqR hwf hsimp hne k).trans hpr

private lemma isPolyTime_parallelRepeatEdges (qL qR : ℕ) : ∀ k : ℕ,
    ComputableInPolyTime
      (fun G : BipartiteLabelCover qL qR ↦ parallelRepeatEdges G.numLeft G.numRight k G.edges)
      (encodeBipartiteLabelCover qL qR) (encList (encProjectionEdge (qL ^ k) (qR ^ k)))
  | 0 => ComputableInPolyTime.const
      [(⟨0, 0, fun _ ↦ ⟨0, Nat.zero_lt_one⟩⟩ : ProjectionEdge (qL ^ 0) (qR ^ 0))]
  | k + 1 => by
    have ih := isPolyTime_parallelRepeatEdges qL qR k
    let encGD := encPair (encodeBipartiteLabelCover qL qR) (encProjectionEdge qL qR)
    let encGDE := encPair encGD (encProjectionEdge (qL ^ k) (qR ^ k))
    have hG : ComputableInPolyTime (fun q : (BipartiteLabelCover qL qR × ProjectionEdge qL qR) ×
        ProjectionEdge (qL ^ k) (qR ^ k) ↦ q.fst.fst) encGDE (encodeBipartiteLabelCover qL qR) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hd : ComputableInPolyTime (fun q : (BipartiteLabelCover qL qR × ProjectionEdge qL qR) ×
        ProjectionEdge (qL ^ k) (qR ^ k) ↦ q.fst.snd) encGDE (encProjectionEdge qL qR) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have he : ComputableInPolyTime (fun q : (BipartiteLabelCover qL qR × ProjectionEdge qL qR) ×
        ProjectionEdge (qL ^ k) (qR ^ k) ↦ q.snd) encGDE (encProjectionEdge (qL ^ k) (qR ^ k)) :=
      ComputableInPolyTime.snd _ _
    have hGT := isPolyTime_bipartiteLC_toTuple (qL := qL) (qR := qR)
    have hnL := (ComputableInPolyTime.fst _ _).comp hGT
    have hnR := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hGT
    have hE := ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp hGT
    exact ComputableInPolyTime.flatMapWithInput hE (ComputableInPolyTime.mapWithInput
      (ih.comp (ComputableInPolyTime.fst _ _)) (isPolyTime_projEdge_mk
        (ComputableInPolyTime.unary_add' (isPolyTime_projEdge_left.comp hd)
          (ComputableInPolyTime.unary_mul' (hnL.comp hG) (isPolyTime_projEdge_left.comp he)))
        (ComputableInPolyTime.unary_add' (isPolyTime_projEdge_right.comp hd)
          (ComputableInPolyTime.unary_mul' (hnR.comp hG) (isPolyTime_projEdge_right.comp he)))
        ((ComputableInPolyTime.of_finite
          (fun p : (Fin qL → Fin qR) × (Fin (qL ^ k) → Fin (qR ^ k)) ↦
            consProj qL qR k p.fst p.snd)).comp
            ((isPolyTime_projEdge_proj.comp hd).prod (isPolyTime_projEdge_proj.comp he)))))

/-- For fixed `k, qL, qR`, mixed-radix `k`-fold parallel repetition is polynomial-time. -/
theorem isPolyTime_parallelRepeat (k qL qR : ℕ) :
    ComputableInPolyTime (parallelRepeat (qL := qL) (qR := qR) k)
      (encodeBipartiteLabelCover qL qR) (encodeBipartiteLabelCover (qL ^ k) (qR ^ k)) :=
  isPolyTime_bipartiteLC_mk
    ((ComputableInPolyTime.unary_pow k).comp
      ((ComputableInPolyTime.fst _ _).comp isPolyTime_bipartiteLC_toTuple))
    ((ComputableInPolyTime.unary_pow k).comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
        isPolyTime_bipartiteLC_toTuple))
    (isPolyTime_parallelRepeatEdges qL qR k)

/-- The gap promise problem of **simple `d`-regular bipartite projection Label Cover** over
alphabets `(Fin qL, Fin qR)` with completeness `1` and soundness `s` on nonempty well-formed,
simple, `d`-regular instances. -/
noncomputable def GapRegularLabelCover (qL qR d : ℕ) (s : ℝ) :
    PromiseProblem (BipartiteLabelCover qL qR) :=
  (PromiseProblem.gapMax (fun G : BipartiteLabelCover qL qR ↦ G.optValue) (fun _ ↦ 1)
    (fun _ ↦ s)).restrict {G | G.WellFormed ∧ G.IsSimple ∧ G.IsRegular d ∧ 0 < G.edges.length}

/-- Yes-instances of `GapRegularLabelCover` (for `qL, qR ≥ 1`) are satisfiable, well-formed,
simple, `d`-regular instances with at least one edge. -/
theorem mem_yes_gapRegularLabelCover {qL qR d : ℕ} (hqL : 0 < qL) (hqR : 0 < qR) {s : ℝ}
    {G : BipartiteLabelCover qL qR} : G ∈ (GapRegularLabelCover qL qR d s).yes ↔
      G.IsSatisfiable ∧ G.WellFormed ∧ G.IsSimple ∧ G.IsRegular d ∧ 0 < G.edges.length := by
  simp only [GapRegularLabelCover, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, hrest⟩ ↦ ⟨(G.optValue_eq_one_iff hqL hqR).mp
      (le_antisymm (G.optValue_mem_Icc hqL hqR).2 h1), hrest⟩,
    fun ⟨hsat, hrest⟩ ↦ ⟨((G.optValue_eq_one_iff hqL hqR).mpr hsat).ge, hrest⟩⟩

/-- For `s < 1`, no-instances of `GapRegularLabelCover` are well-formed, simple, `d`-regular
nonempty instances with optimum value at most `s`. -/
theorem mem_no_gapRegularLabelCover {qL qR d : ℕ} {s : ℝ} (hs : s < 1)
    {G : BipartiteLabelCover qL qR} : G ∈ (GapRegularLabelCover qL qR d s).no ↔
      G.optValue ≤ s ∧ G.WellFormed ∧ G.IsSimple ∧ G.IsRegular d ∧ 0 < G.edges.length := by
  simp only [GapRegularLabelCover, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax, Set.mem_ofPred_eq, hs, and_true]

private lemma feigeBase_bounds :
    0 < 1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000 ∧
      1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000 < 1 := by
  have h0 := PaperLib.Complexity.feigeFiveOccGap_pos
  have h1 := PaperLib.Complexity.feigeFiveOccGap_lt_one
  have h3_pos : 0 < (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 := by positivity
  have h3_lt : (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 < 1 :=
    pow_lt_one₀ (by positivity) (by linarith) (by decide)
  exact ⟨by linarith, by linarith⟩

/-- **Constant-gap simple regular bipartite Label Cover after `k`-fold parallel repetition is
NP-hard** in both multi-tape (`Cslib.Complexity.PromiseProblem.NPHard`) and multi-stack
(`Computability.IsPromiseNPHard`) models. -/
theorem gapRegularLabelCover_npHard_pow (k : ℕ) (hk : 1 ≤ k) :
    PromiseProblem.NPHard (encodeBipartiteLabelCover (8 ^ k) (2 ^ k))
      (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k)
        ((1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000) ^ ((k : ℝ) / 4))) ∧
    _root_.Computability.IsPromiseNPHard (encodeBipartiteLabelCover (8 ^ k) (2 ^ k))
      (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k)
        ((1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000) ^ ((k : ℝ) / 4))).yes
      (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k)
        ((1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000) ^ ((k : ℝ) / 4))).no := by
  let s : ℝ := (1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000) ^ ((k : ℝ) / 4)
  have hs_lt : s < 1 := Real.rpow_lt_one feigeBase_bounds.1.le feigeBase_bounds.2
    (by have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); positivity)
  let f : CNF ℕ → BipartiteLabelCover (8 ^ k) (2 ^ k) :=
    fun φ ↦ parallelRepeat k (regularizeBipartite 3 5 (fiveOccToBiregularLC φ))
  have hstruct : ∀ φ : CNF ℕ, PaperLib.Complexity.IsExactThreeSATFiveOcc φ → 0 < φ.length →
      (f φ).WellFormed ∧ (f φ).IsSimple ∧ (f φ).IsRegular (15 ^ k) ∧ 0 < (f φ).edges.length := by
    intro φ h5 hpos; obtain ⟨h3orig, _⟩ := PaperLib.Complexity.isExactThreeSATFiveOcc_iff.mp h5
    have hwf2 := regularizeBipartite_wellFormed 3 5 (fiveOccToBiregularLC_wellFormed φ)
    have hlen1 := fiveOccToBiregularLC_edges_length (fun c hc ↦ (h3orig c hc).length_eq)
    exact ⟨parallelRepeat_wellFormed k hwf2, parallelRepeat_isSimple k hwf2
        (regularizeBipartite_isSimple 3 5 (fiveOccToBiregularLC_isSimple h5)),
      parallelRepeat_isRegular hk (regularizeBipartite_isRegular (by decide) (by decide)
        (fiveOccToBiregularLC_isBiregular h5)),
      by simp only [f, parallelRepeat_edges_length, regularizeBipartite_edges_length, hlen1]
         positivity⟩
  have hred : PromiseProblem.PolyTimeReducible encCNF (encodeBipartiteLabelCover (8 ^ k) (2 ^ k))
      (PaperLib.Complexity.GapExactThreeSATFiveOcc (1 - PaperLib.Complexity.feigeFiveOccGap))
      (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k) s) := by
    refine ⟨f, (isPolyTime_parallelRepeat k 8 2).comp
      ((isPolyTime_regularizeBipartite 3 5 8 2).comp isPolyTime_fiveOccToBiregularLC),
      fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
    · rcases (PaperLib.Complexity.mem_yes_GapExactThreeSATFiveOcc.mp hφ) with ⟨hsat, h5, hpos⟩
      rw [mem_yes_gapRegularLabelCover (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))]
      exact ⟨parallelRepeat_satisfiable k
          (regularizeBipartite_wellFormed 3 5 (fiveOccToBiregularLC_wellFormed φ))
          ((regularizeBipartite_satisfiable_iff (dL := 3) (dR := 5) (by decide) (by decide) _).mpr
            (fiveOccToBiregularLC_satisfiable h5 hsat)), hstruct φ h5 hpos⟩
    · have hgap_pos := PaperLib.Complexity.feigeFiveOccGap_pos
      rw [PaperLib.Complexity.mem_no_GapExactThreeSATFiveOcc (by linarith), sub_sub_cancel] at hφ
      rcases hφ with ⟨_, h5, hpos⟩; rw [mem_no_gapRegularLabelCover hs_lt]
      refine ⟨?_, hstruct φ h5 hpos⟩
      have hopt2 : (regularizeBipartite 3 5 (fiveOccToBiregularLC φ)).optValue ≤
          1 - PaperLib.Complexity.feigeFiveOccGap / 3 := by
        rw [regularizeBipartite_optValue_eq (by decide) (by decide) (by decide) (by decide)]
        exact (fiveOccToBiregularLC_optValue_le h5 hpos).trans (by linarith)
      have hpr := parallelRepeat_optValue_le (by decide : 2 ≤ 8 * 2)
        (regularizeBipartite_wellFormed 3 5 (fiveOccToBiregularLC_wellFormed φ))
        (regularizeBipartite_isSimple 3 5 (fiveOccToBiregularLC_isSimple h5)) hopt2 k
      rwa [show Real.logb 2 ((8 * 2 : ℕ) : ℝ) = 4 by
        rw [show ((8 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one]; norm_num] at hpr
  have hcslib := PaperLib.Complexity.gapExactThreeSATFiveOcc_npHard.trans hred
  exact ⟨hcslib, isPromiseNPHard_of_cslib_npHard hcslib⟩

/-- **Simple regular bipartite projection Label Cover with arbitrarily small constant soundness is
NP-hard**: for every `δ ∈ (0, 1)`, some `k ≥ 1` makes `GapRegularLabelCover (8 ^ k) (2 ^ k)
(15 ^ k) δ` NP-hard in both multi-tape and multi-stack models. -/
theorem exists_gapRegularLabelCover_npHard {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      PromiseProblem.NPHard (encodeBipartiteLabelCover (8 ^ k) (2 ^ k))
        (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k) δ) ∧
      _root_.Computability.IsPromiseNPHard (encodeBipartiteLabelCover (8 ^ k) (2 ^ k))
        (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k) δ).yes
        (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k) δ).no := by
  set c : ℝ := 1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000 with hc
  have hc0 : 0 ≤ c := feigeBase_bounds.1.le; have hc1 : c < 1 := feigeBase_bounds.2
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 hc1
  let k := 4 * (n + 1); have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨hnp, _⟩ := gapRegularLabelCover_npHard_pow k hk
  have hpow : c ^ ((k : ℝ) / 4) = c ^ (n + 1) := by
    rw [← Real.rpow_natCast]; congr 1; dsimp [k]; push_cast; ring
  have hmono : PromiseProblem.NPHard (encodeBipartiteLabelCover (8 ^ k) (2 ^ k))
      (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k) δ) := by
    refine hnp.mono (fun _ h ↦ h) fun G hG ↦ ?_
    rw [mem_no_gapRegularLabelCover (hpow ▸ pow_lt_one₀ hc0 hc1 (Nat.succ_ne_zero n))] at hG
    rw [mem_no_gapRegularLabelCover hδ1]
    exact ⟨hG.1.trans (hpow ▸ (pow_le_pow_of_le_one hc0 hc1.le (Nat.le_succ n)).trans hn.le), hG.2⟩
  exact ⟨k, hk, hmono, isPromiseNPHard_of_cslib_npHard hmono⟩

/-- **Explicit polynomial-time, polynomial-size reduction from `3`-SAT to simple regular bipartite
projection Label Cover** with explicit polynomial bounds on `numLeft`, `numRight`, `edges.length`,
and encoded bit-length. -/
theorem exists_poly_size_regularLabelCoverReduction (k : ℕ) (hk : 1 ≤ k) :
    ∃ (f : _root_.Computability.ThreeSATInstance → BipartiteLabelCover (8 ^ k) (2 ^ k))
      (C c : ℕ),
      _root_.Computability.ComputableInPolyTime _root_.Computability.encodeThreeSAT
        (encodeBipartiteLabelCover (8 ^ k) (2 ^ k)) f ∧
      (∀ Φ, Φ.IsSatisfiable →
        f Φ ∈ (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k)
          ((1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000) ^
            ((k : ℝ) / 4))).yes) ∧
      (∀ Φ, ¬ Φ.IsSatisfiable →
        f Φ ∈ (GapRegularLabelCover (8 ^ k) (2 ^ k) (15 ^ k)
          ((1 - (PaperLib.Complexity.feigeFiveOccGap / 3) ^ 3 / 6000) ^
            ((k : ℝ) / 4))).no) ∧
      (∀ Φ,
        (f Φ).numLeft ≤ C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c ∧
        (f Φ).numRight ≤ C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c ∧
        (f Φ).edges.length ≤ C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c ∧
        (encodeBipartiteLabelCover (8 ^ k) (2 ^ k) (f Φ)).length ≤
          C * ((_root_.Computability.encodeThreeSAT Φ).length + 1) ^ c) := by
  obtain ⟨f, hf, hyes, hno⟩ := _root_.Computability.isPromiseNPHard_iff_threeSAT_reducible.mp
    (gapRegularLabelCover_npHard_pow k hk).2
  obtain ⟨B, hB⟩ := hf.exists_output_length_poly
  refine ⟨f, B.sum fun _ a ↦ a, B.natDegree, hf, hyes, hno, fun Φ ↦ ?_⟩
  let m := (_root_.Computability.encodeThreeSAT Φ).length
  have hpoly : B.eval m ≤ (B.sum fun _ a ↦ a) * (m + 1) ^ B.natDegree := by
    rw [Polynomial.eval_eq_sum]
    refine (Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.le_succ _) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _)
          (Polynomial.le_natDegree_of_mem_supp i hi)))).trans_eq
      (by simp [Polynomial.sum, Finset.sum_mul])
  have henc := (hB Φ).trans hpoly
  obtain ⟨hL, hR, hE⟩ := sizes_le_length_encodeBipartiteLabelCover (f Φ)
  exact ⟨hL.trans henc, hR.trans henc, hE.trans henc, henc⟩

/-! #### Concrete Non-Vacuity Witnesses -/

-- Concrete yes-instance of `GapRegularLabelCover`: single identity edge on `K_{1,1}`.
example : (⟨1, 1, [⟨0, 0, id⟩]⟩ : BipartiteLabelCover 2 2) ∈
    (GapRegularLabelCover 2 2 1 (1 / 2)).yes := by
  rw [mem_yes_gapRegularLabelCover (by decide) (by decide)]
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, by simp [BipartiteLabelCover.Satisfies]⟩,
    fun e he ↦ by simp only [List.mem_singleton] at he; subst he; decide,
    by simp [BipartiteLabelCover.IsSimple],
    ⟨fun e he ↦ by simp only [List.mem_singleton] at he; subst he; decide,
      fun u hu ↦ by interval_cases u; decide, fun v hv ↦ by interval_cases v; decide⟩, by decide⟩

-- Concrete no-instance of `GapRegularLabelCover`: frustrated `K_{2,2}` with optimum value `3 / 4`.
example : (⟨2, 2, [⟨0, 0, id⟩, ⟨0, 1, id⟩, ⟨1, 0, id⟩,
    ⟨1, 1, fun x ↦ if x = 0 then 1 else 0⟩]⟩ : BipartiteLabelCover 2 2) ∈
    (GapRegularLabelCover 2 2 2 (3 / 4)).no := by
  let G : BipartiteLabelCover 2 2 :=
    ⟨2, 2, [⟨0, 0, id⟩, ⟨0, 1, id⟩, ⟨1, 0, id⟩, ⟨1, 1, fun x ↦ if x = 0 then 1 else 0⟩]⟩
  change G ∈ (GapRegularLabelCover 2 2 2 (3 / 4)).no; rw [mem_no_gapRegularLabelCover (by norm_num)]
  have hwf : G.WellFormed := fun e he ↦ by
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, hwf, by simp [G, BipartiteLabelCover.IsSimple],
    ⟨hwf, fun u hu ↦ by interval_cases u <;> decide, fun v hv ↦ by interval_cases v <;> decide⟩,
    by decide⟩
  rw [BipartiteLabelCover.optValue_le_iff G (by decide) (by decide)]; intro ℓ r
  unfold BipartiteLabelCover.assignValue
  have hcount : (G.edges.countP fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) ≤ 3 := by
    simp only [G, List.countP_cons, List.countP_nil, id_eq]
    generalize ℓ 0 = a0; generalize ℓ 1 = a1; generalize r 0 = b0; generalize r 1 = b1
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> decide
  rw [show G.edges.length = 4 from rfl, ite_eq_right (by decide)]
  linarith [show ((G.edges.countP fun e ↦ decide (e.proj (ℓ e.left) = r e.right)) : ℝ) ≤ 3 by
    exact_mod_cast hcount]

end PaperLib.Complexity.PCP
