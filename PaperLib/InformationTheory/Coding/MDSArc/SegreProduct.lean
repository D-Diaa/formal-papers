module

public import PaperLib.InformationTheory.Coding.MDSArc.BasisSet
public import PaperLib.InformationTheory.Coding.MDSArc.TangentFunction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.MDSArc.SegreLemma

/-!
# The Segre Product, Transposition Skew-Symmetry, Base-Switch Identity, and Partition Signs

This module develops Ball's Segre product `P_D(A, B)` (`PaperLib.InformationTheory.segreProdOf`,
`PaperLib.InformationTheory.segreProd`) on ordered subsequences of an MDS basis set `S ⊆ V` over a
finite field `F`, together with the inversion sign calculus
(`PaperLib.InformationTheory.subsetShiftInv`, `PaperLib.InformationTheory.subsetShiftExp`)
governing subset partitions of ordered lists:

1. **Segre product (`PaperLib.InformationTheory.segreProdOf`,
   `PaperLib.InformationTheory.segreProd`)**:
   Defined on equal-length lists `A, B : List V` with base `D : Finset V`, proved completely
   invariant under rescaling tangent functional systems
   (`PaperLib.InformationTheory.segreProdOf_eq_of_systems`), non-vanishing on disjoint
   duplicate-free subsequences (`PaperLib.InformationTheory.segreProdOf_ne_zero`), and satisfying
   front-peeling (`PaperLib.InformationTheory.segreProdOf_cons`) and back-peeling
   (`PaperLib.InformationTheory.segreProdOf_concat`) recurrences.
2. **Numerator and denominator skew-symmetry and base-argument switch**:
   Interchanging any two elements of `A` or any two elements of `B` multiplies `P_D(A, B)` by
   `(-1)^(t + 1)` (`PaperLib.InformationTheory.segreProdOf_swap_adj_left`,
   `PaperLib.InformationTheory.segreProdOf_swap_left`,
   `PaperLib.InformationTheory.segreProdOf_swap_adj_right`,
   `PaperLib.InformationTheory.segreProdOf_swap_right`), and switching an element between the base
   `D` and the front of the first argument satisfies
   `(T_{D ∪ B}(y) / T_{D ∪ B}(x)) P_{D ∪ {y}}(x :: A, B) = (-1)^(t + 1) P_{D ∪ {x}}(y :: A, B)`
   (`PaperLib.InformationTheory.segreProdOf_switch`).
3. **Subset-partition inversion counts (`PaperLib.InformationTheory.subsetShiftInv`,
   `PaperLib.InformationTheory.subsetShiftExp`)**:
   Counts adjacent transpositions moving a subset `B` of an ordered list `L` to its suffix
   `(L.filter (· ∉ B)) ++ (L.filter (· ∈ B))`, establishing exact sign rules for `vecListDet` and
   `segreProdOf` alongside the inductive sign-parity congruence.

## Main definitions

* `PaperLib.InformationTheory.segreProdOf`, `PaperLib.InformationTheory.segreProd`,
  `PaperLib.InformationTheory.IsSegreInput`: Ball's Segre product and valid-input predicate.
* `PaperLib.InformationTheory.subsetShiftInv`, `PaperLib.InformationTheory.subsetShiftExp`:
  subset-partition inversion count and scaled parity exponent.

## Main results

* `PaperLib.InformationTheory.segreProdOf_nil`, `PaperLib.InformationTheory.segreProdOf_cons`,
  `PaperLib.InformationTheory.segreProdOf_concat`,
  `PaperLib.InformationTheory.segreProdOf_eq_of_systems`,
  `PaperLib.InformationTheory.segreProdOf_ne_zero`.
* `PaperLib.InformationTheory.segreProdOf_swap_adj_left`,
  `PaperLib.InformationTheory.segreProdOf_move_left`,
  `PaperLib.InformationTheory.segreProdOf_swap_left`,
  `PaperLib.InformationTheory.segreProdOf_swap_adj_right`,
  `PaperLib.InformationTheory.segreProdOf_move_right`,
  `PaperLib.InformationTheory.segreProdOf_swap_right`,
  `PaperLib.InformationTheory.segreProdOf_switch`.
* `PaperLib.InformationTheory.vecListDet_filter_partition`,
  `PaperLib.InformationTheory.segreProdOf_filter_partition_right`,
  `PaperLib.InformationTheory.neg_one_pow_subsetShiftExp_step`.

## References

* S. Ball, *On sets of vectors of a finite vector space in which every subset of basis size is a
  basis*, Journal of the European Mathematical Society **14** (2012), no. 3, 733–748,
  `doi:10.4171/jems/316`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`, ISBN 978-0-19-850295-1.
-/

public section

noncomputable section

open Finset Function

namespace PaperLib.InformationTheory

/-! ### 1. Definition, scalar-normalization invariance, and front/back peelings -/

section SegreProductBasic

/-- **Segre product** `P_D(A, B)` of equal-length lists `A, B : List V` with base `D : Finset V`
relative to a tangent functional assignment `Φ : Finset V → Finset (Module.Dual F V)`. -/
def segreProdOf {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (Φ : Finset V → Finset (Module.Dual F V)) (D : Finset V) (A B : List V) : F :=
  if h : A.length = B.length then
    ∏ i : Fin A.length,
      let base := D ∪ (A.take i.1).toFinset ∪ (B.drop (i.1 + 1)).toFinset
      tangentFunOf (Φ base) (A[i.1]) / tangentFunOf (Φ base) (B[i.1]'(h ▸ i.2))
  else 0

/-- Explicit definition of `segreProdOf`. -/
theorem segreProdOf_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (Φ : Finset V → Finset (Module.Dual F V)) (D : Finset V) (A B : List V) :
    segreProdOf Φ D A B =
      if h : A.length = B.length then
        ∏ i : Fin A.length,
          let base := D ∪ (A.take i.1).toFinset ∪ (B.drop (i.1 + 1)).toFinset
          tangentFunOf (Φ base) (A[i.1]) / tangentFunOf (Φ base) (B[i.1]'(h ▸ i.2))
      else 0 := (rfl)

/-- Canonical **Segre product** `P_D(A, B)` using `canonicalTangentSystem F S`. -/
def segreProd (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq V] (S D : Finset V) (A B : List V) : F :=
  segreProdOf (canonicalTangentSystem F S) D A B

/-- Explicit definition of `segreProd`. -/
theorem segreProd_def (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq V] (S D : Finset V) (A B : List V) :
    segreProd F S D A B = segreProdOf (canonicalTangentSystem F S) D A B := (rfl)

/-- The Segre product `segreProdOf Φ D [] []` over empty argument lists equals `1`. -/
@[simp]
theorem segreProdOf_nil {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (Φ : Finset V → Finset (Module.Dual F V)) (D : Finset V) :
    segreProdOf Φ D [] [] = 1 := by
  simp [segreProdOf]

/-- The canonical Segre product `segreProd F S D [] []` over empty argument lists equals `1`. -/
@[simp]
theorem segreProd_nil (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq V] (S D : Finset V) :
    segreProd F S D [] [] = 1 := by
  simp [segreProd]

/-- Front-peeling recurrence for `segreProdOf`:
`P_D(a :: A, b :: B) = (T_{D ∪ B}(a) / T_{D ∪ B}(b)) * P_{D ∪ {a}}(A, B)`. -/
private lemma perm_toFinset_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : l₁.toFinset = l₂.toFinset := by
  ext x; simp [h.mem_iff]

private lemma not_mem_of_disjoint {α : Type*} {s t : Finset α} (h : Disjoint s t)
    (x : α) (hxs : x ∈ s) (hxt : x ∈ t) : False :=
  Finset.disjoint_left.mp h hxs hxt

/-- Recursive step unfolding `segreProdOf Φ D (a :: A) (b :: B)` when `A.length = B.length`. -/
theorem segreProdOf_cons {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (Φ : Finset V → Finset (Module.Dual F V)) (D : Finset V)
    (a b : V) {A B : List V} (h : A.length = B.length) :
    segreProdOf Φ D (a :: A) (b :: B) =
      (tangentFunOf (Φ (D ∪ B.toFinset)) a / tangentFunOf (Φ (D ∪ B.toFinset)) b) *
        segreProdOf Φ (insert a D) A B := by
  have hcons : (a :: A).length = (b :: B).length := by simp [h]
  let e : Fin (A.length + 1) ≃ Fin (a :: A).length := finCongr rfl
  simp only [segreProdOf_def, hcons, h, ↓reduceDIte]
  rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
  congr 1
  · simp [e]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hbase : D ∪ (a :: A.take i.1).toFinset ∪ (B.drop (i.1 + 1)).toFinset =
        insert a D ∪ (A.take i.1).toFinset ∪ (B.drop (i.1 + 1)).toFinset := by
      ext x; simp
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_succ, List.take_succ_cons,
      List.drop_succ_cons, List.getElem_cons_succ, hbase]

/-- Back-peeling recurrence for `segreProdOf`:
`P_D(A ++ [a], B ++ [b]) = P_{D ∪ {b}}(A, B) * (T_{D ∪ A}(a) / T_{D ∪ A}(b))`. -/
theorem segreProdOf_concat {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (Φ : Finset V → Finset (Module.Dual F V)) (D : Finset V)
    {A B : List V} (a b : V) (h : A.length = B.length) :
    segreProdOf Φ D (A ++ [a]) (B ++ [b]) =
      segreProdOf Φ (insert b D) A B *
        (tangentFunOf (Φ (D ∪ A.toFinset)) a / tangentFunOf (Φ (D ∪ A.toFinset)) b) := by
  have hcat : (A ++ [a]).length = (B ++ [b]).length := by simp [h]
  let e : Fin (A.length + 1) ≃ Fin (A ++ [a]).length := finCongr (by simp)
  simp only [segreProdOf_def, hcat, h, ↓reduceDIte]
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hiB : i.1 < B.length := h ▸ i.2
    have htake : (A ++ [a]).take i.1 = A.take i.1 :=
      List.take_append_of_le_length (Nat.le_of_lt i.2)
    have hdrop : (B ++ [b]).drop (i.1 + 1) = B.drop (i.1 + 1) ++ [b] :=
      List.drop_append_of_le_length (Nat.succ_le_of_lt hiB)
    have hbase : D ∪ ((A ++ [a]).take i.1).toFinset ∪ ((B ++ [b]).drop (i.1 + 1)).toFinset =
        insert b D ∪ (A.take i.1).toFinset ∪ (B.drop (i.1 + 1)).toFinset := by
      rw [htake, hdrop]
      ext x; simp
    have hgetA : (A ++ [a])[i.1]'(by simp) = A[i.1] :=
      List.getElem_append_left i.2
    have hgetB : (B ++ [b])[i.1]'(by rw [List.length_append]; omega) = B[i.1] :=
      List.getElem_append_left hiB
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, hbase, hgetA, hgetB]
  · have htake : (A ++ [a]).take A.length = A := by simp
    have hdrop : (B ++ [b]).drop (A.length + 1) = [] := by simp [h]
    have hbase : D ∪ ((A ++ [a]).take A.length).toFinset ∪
        ((B ++ [b]).drop (A.length + 1)).toFinset = D ∪ A.toFinset := by
      rw [htake, hdrop]; simp
    have hgetA : (A ++ [a])[A.length]'(by simp) = a := by simp
    have hgetB : (B ++ [b])[A.length]'(by simp [h]) = b := by simp [h]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, hbase, hgetA, hgetB]

/-- Admissible disjointness/cardinality conditions ensuring every factor in `P_D(A, B)` evaluates a
valid `(k - 2)`-element tangent base on points of `S` outside that base. -/
def IsSegreInput {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (S D : Finset V) (A B : List V) : Prop :=
  D ⊆ S ∧ A.toFinset ⊆ S ∧ B.toFinset ⊆ S ∧
    A.Nodup ∧ B.Nodup ∧ A.length = B.length ∧
    Disjoint D A.toFinset ∧ Disjoint D B.toFinset ∧ Disjoint A.toFinset B.toFinset ∧
    #D + A.length + 1 = Module.finrank F V

/-- Explicit conjunction characterization of `IsSegreInput S D A B`. -/
theorem isSegreInput_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (S D : Finset V) (A B : List V) :
    IsSegreInput (F := F) S D A B ↔
      D ⊆ S ∧ A.toFinset ⊆ S ∧ B.toFinset ⊆ S ∧
        A.Nodup ∧ B.Nodup ∧ A.length = B.length ∧
        Disjoint D A.toFinset ∧ Disjoint D B.toFinset ∧ Disjoint A.toFinset B.toFinset ∧
        #D + A.length + 1 = Module.finrank F V := (Iff.rfl)

/-- Peeling the leading pair `(a, b)` from `IsSegreInput S D (a :: A) (b :: B)` yields
`IsSegreInput S (insert a D) A B`. -/
theorem IsSegreInput.cons_tail {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq V] {S D : Finset V} {a b : V} {A B : List V}
    (hv : IsSegreInput (F := F) S D (a :: A) (b :: B)) :
    IsSegreInput (F := F) S (insert a D) A B := by
  obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv
  have haS : a ∈ S := hAS (by simp)
  have ha_not_A : a ∉ A := (List.nodup_cons.mp hAnd).1
  have ha_not_D : a ∉ D := fun hd ↦ Finset.disjoint_left.mp hDA hd (by simp)
  have ha_not_B : a ∉ B.toFinset := fun hb ↦
    Finset.disjoint_left.mp hAB (by simp : a ∈ (a :: A).toFinset)
      (by simp [List.mem_toFinset.mp hb])
  refine ⟨Finset.insert_subset haS hDS,
    fun x hx ↦ hAS (by simp [List.mem_toFinset.mp hx]),
    fun x hx ↦ hBS (by simp [List.mem_toFinset.mp hx]),
    (List.nodup_cons.mp hAnd).2, (List.nodup_cons.mp hBnd).2, by simpa using hlen, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_insert_left]
    exact ⟨List.mem_toFinset.not.mpr ha_not_A,
      hDA.mono_right fun x hx ↦ by simp [List.mem_toFinset.mp hx]⟩
  · rw [Finset.disjoint_insert_left]
    exact ⟨ha_not_B, hDB.mono_right fun x hx ↦ by simp [List.mem_toFinset.mp hx]⟩
  · exact hAB.mono (fun x hx ↦ by simp [List.mem_toFinset.mp hx])
      (fun x hx ↦ by simp [List.mem_toFinset.mp hx])
  · rw [Finset.card_insert_of_notMem ha_not_D]
    simp at hdim
    omega

/-- **Complete invariance of `segreProdOf` under rescaling tangent functional systems**: any two
tangent functional assignments `Φ₁, Φ₂` yield the exact same Segre product `P_D(A, B)`. -/
theorem segreProdOf_eq_of_systems {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq V] {S D : Finset V} {A B : List V}
    (hv : IsSegreInput (F := F) S D A B)
    {Φ₁ Φ₂ : Finset V → Finset (Module.Dual F V)}
    (hΦ₁ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ₁ Y))
    (hΦ₂ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ₂ Y)) :
    segreProdOf Φ₁ D A B = segreProdOf Φ₂ D A B := by
  induction A generalizing D B with
  | nil =>
    have hB : B = [] := List.length_eq_zero_iff.mp hv.2.2.2.2.2.1.symm
    subst B
    simp
  | cons a A ih =>
    rcases B with _ | ⟨b, B⟩
    · have := hv.2.2.2.2.2.1; simp at this
    · have hlen : A.length = B.length := by simpa using hv.2.2.2.2.2.1
      rw [segreProdOf_cons Φ₁ D a b hlen, segreProdOf_cons Φ₂ D a b hlen,
        ih hv.cons_tail]
      congr 1
      have hB_sub : B.toFinset ⊆ S := fun x hx ↦
        hv.2.2.1 (by simp [List.mem_toFinset.mp hx])
      have hDB_sub : D ∪ B.toFinset ⊆ S := Finset.union_subset hv.1 hB_sub
      have hB_nd : B.Nodup := (List.nodup_cons.mp hv.2.2.2.2.1).2
      have hDB_disj : Disjoint D B.toFinset :=
        hv.2.2.2.2.2.2.2.1.mono_right fun x hx ↦ by simp [List.mem_toFinset.mp hx]
      have hDB_card : #(D ∪ B.toFinset) + 2 = Module.finrank F V := by
        rw [Finset.card_union_of_disjoint hDB_disj, List.toFinset_card_of_nodup hB_nd]
        have hd := hv.2.2.2.2.2.2.2.2.2
        simp [hlen] at hd
        omega
      obtain ⟨u, hu⟩ := tangentFunOf_eq_unit_mul (hΦ₁ _ hDB_sub hDB_card) (hΦ₂ _ hDB_sub hDB_card)
      rw [hu a, hu b, mul_div_mul_left _ _ u.ne_zero]

/-- Non-vanishing of `segreProdOf` on valid disjoint subsequences of `S`. -/
theorem segreProdOf_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq V] {S D : Finset V} {A B : List V}
    (hv : IsSegreInput (F := F) S D A B)
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    segreProdOf Φ D A B ≠ 0 := by
  induction A generalizing D B with
  | nil =>
    have hB : B = [] := List.length_eq_zero_iff.mp hv.2.2.2.2.2.1.symm
    subst B
    simp
  | cons a A ih =>
    rcases B with _ | ⟨b, B⟩
    · have := hv.2.2.2.2.2.1; simp at this
    · have hlen : A.length = B.length := by simpa using hv.2.2.2.2.2.1
      rw [segreProdOf_cons Φ D a b hlen]
      refine mul_ne_zero ?_ (ih hv.cons_tail)
      have hB_sub : B.toFinset ⊆ S := fun x hx ↦ hv.2.2.1 (by simp [List.mem_toFinset.mp hx])
      have hB_nd : B.Nodup := (List.nodup_cons.mp hv.2.2.2.2.1).2
      have hDB_disj : Disjoint D B.toFinset :=
        hv.2.2.2.2.2.2.2.1.mono_right fun x hx ↦ by simp [List.mem_toFinset.mp hx]
      have hsys := hΦ (D ∪ B.toFinset) (Finset.union_subset hv.1 hB_sub) (by
        rw [Finset.card_union_of_disjoint hDB_disj, List.toFinset_card_of_nodup hB_nd]
        have hd := hv.2.2.2.2.2.2.2.2.2; simp [hlen] at hd; omega)
      have ha_not : a ∉ D ∪ B.toFinset := by
        rw [Finset.mem_union, not_or]
        exact ⟨fun hd ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.1 hd (by simp),
          fun hb ↦ not_mem_of_disjoint hv.2.2.2.2.2.2.2.2.1 a (by simp)
            (by simp [List.mem_toFinset.mp hb])⟩
      have hb_not : b ∉ D ∪ B.toFinset := by
        rw [Finset.mem_union, not_or]
        exact ⟨fun hd ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.1 hd (by simp),
          List.mem_toFinset.not.mpr (List.nodup_cons.mp hv.2.2.2.2.1).1⟩
      exact div_ne_zero
        (tangentFunOf_ne_zero_of_mem_sdiff hsys (hv.2.1 (by simp)) ha_not)
        (tangentFunOf_ne_zero_of_mem_sdiff hsys (hv.2.2.1 (by simp)) hb_not)

end SegreProductBasic

/-! ### 2. Numerator/denominator skew-symmetry and base-argument switch -/

section SegreSymmetries

/-- **Adjacent numerator transposition skew-symmetry**: interchanging two adjacent elements in the
first list `A` multiplies `P_D(A, B)` by `(-1)^(t + 1)`. -/
theorem segreProdOf_swap_adj_left {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {L₁ L₂ B : List V} {u v : V}
    (hv : IsSegreInput (F := F) S D (L₁ ++ u :: v :: L₂) B)
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D (L₁ ++ v :: u :: L₂) B =
      (-1 : F) ^ (t + 1) * segreProdOf Φ D (L₁ ++ u :: v :: L₂) B := by
  intro t
  induction L₁ generalizing D B with
  | nil =>
    rcases B with _ | ⟨b₀, _ | ⟨b₁, B₂⟩⟩
    · have := hv.2.2.2.2.2.1; simp at this
    · have := hv.2.2.2.2.2.1; simp at this
    · simp only [List.nil_append] at hv ⊢
      have hlen2 : L₂.length = B₂.length := by simpa using hv.2.2.2.2.2.1
      rw [segreProdOf_cons Φ D v b₀ (by simp [hlen2]),
        segreProdOf_cons Φ (insert v D) u b₁ hlen2,
        segreProdOf_cons Φ D u b₀ (by simp [hlen2]),
        segreProdOf_cons Φ (insert u D) v b₁ hlen2]
      have hins_eq : insert u (insert v D) = insert v (insert u D) := Finset.insert_comm u v D
      rw [hins_eq]
      set Δ := D ∪ B₂.toFinset
      have hb₁_ins : D ∪ (b₁ :: B₂).toFinset = insert b₁ Δ := by
        ext x; simp [Δ]
      have hv_ins : insert v D ∪ B₂.toFinset = insert v Δ := by
        ext x; simp [Δ]
      have hu_ins : insert u D ∪ B₂.toFinset = insert u Δ := by
        ext x; simp [Δ]
      rw [hb₁_ins, hv_ins, hu_ins]
      have hB₂_sub : B₂.toFinset ⊆ S := fun x hx ↦
        hv.2.2.1 (by simp [List.mem_toFinset.mp hx])
      have hΔ_sub : Δ ⊆ S := Finset.union_subset hv.1 hB₂_sub
      have hB₂_nd : B₂.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hv.2.2.2.2.1).2).2
      have hDB₂_disj : Disjoint D B₂.toFinset :=
        hv.2.2.2.2.2.2.2.1.mono_right fun x hx ↦ by simp [List.mem_toFinset.mp hx]
      have hΔ_card : #Δ + 3 = Module.finrank F V := by
        dsimp [Δ]
        rw [Finset.card_union_of_disjoint hDB₂_disj, List.toFinset_card_of_nodup hB₂_nd]
        have hd := hv.2.2.2.2.2.2.2.2.2; simp [hlen2] at hd; omega
      have hu_Δ : u ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv.2.1 (by simp), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hd | hb₂
        · exact Finset.disjoint_left.mp hv.2.2.2.2.2.2.1 hd (by simp)
        · exact not_mem_of_disjoint hv.2.2.2.2.2.2.2.2.1 u (by simp)
            (by simp [List.mem_toFinset.mp hb₂])⟩
      have hv_Δ : v ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv.2.1 (by simp), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hd | hb₂
        · exact Finset.disjoint_left.mp hv.2.2.2.2.2.2.1 hd (by simp)
        · exact not_mem_of_disjoint hv.2.2.2.2.2.2.2.2.1 v (by simp)
            (by simp [List.mem_toFinset.mp hb₂])⟩
      have hb₁_Δ : b₁ ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv.2.2.1 (by simp), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hd | hb₂
        · exact Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.1 hd (by simp)
        · exact (List.nodup_cons.mp (List.nodup_cons.mp hv.2.2.2.2.1).2).1
            (List.mem_toFinset.mp hb₂)⟩
      have hb₀_not : b₀ ∉ insert b₁ Δ := by
        simp only [Δ, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨fun h01 ↦ (List.nodup_cons.mp hv.2.2.2.2.1).1 (h01 ▸ List.mem_cons_self),
          fun hd ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.1 hd (by simp),
          fun hb₂ ↦ (List.nodup_cons.mp hv.2.2.2.2.1).1 (List.mem_cons_of_mem b₁ hb₂)⟩
      have hseg := segre_lemma_of_tangents hS hk_le ht_pos hΔ_sub hΔ_card hΦ hb₁_Δ hu_Δ hv_Δ
      have hsys_b₁ := hΦ (insert b₁ Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hb₁_Δ).1 hΔ_sub)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hb₁_Δ).2]; omega)
      have hsys_u := hΦ (insert u Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hu_Δ).1 hΔ_sub)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu_Δ).2]; omega)
      have hsys_v := hΦ (insert v Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hv_Δ).1 hΔ_sub)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv_Δ).2]; omega)
      have hd_b₀ := tangentFunOf_ne_zero_of_mem_sdiff hsys_b₁ (hv.2.2.1 (by simp)) hb₀_not
      have hd_ub₁ := tangentFunOf_ne_zero_of_mem_sdiff hsys_u (Finset.mem_sdiff.mp hb₁_Δ).1
        (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.2.1
            (by simp : u ∈ (u :: v :: L₂).toFinset) (h ▸ by simp),
            (Finset.mem_sdiff.mp hb₁_Δ).2⟩)
      have hd_vb₁ := tangentFunOf_ne_zero_of_mem_sdiff hsys_v (Finset.mem_sdiff.mp hb₁_Δ).1
        (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.2.1
            (by simp : v ∈ (u :: v :: L₂).toFinset) (h ▸ by simp),
            (Finset.mem_sdiff.mp hb₁_Δ).2⟩)
      have hpow_sq : (-1 : F) ^ (t + 1) * (-1 : F) ^ (t + 1) = 1 := by
        rw [← mul_pow]; simp
      dsimp only [t] at hseg hpow_sq ⊢
      generalize (-1 : F) ^ (Fintype.card F + Module.finrank F V - 1 - #S + 1) = sgn
        at hseg hpow_sq ⊢
      field_simp [hd_b₀, hd_ub₁, hd_vb₁]
      linear_combination
        -sgn * segreProdOf Φ (insert v (insert u D)) L₂ B₂ * hseg -
          tangentFunOf (Φ (insert b₁ Δ)) v * tangentFunOf (Φ (insert v Δ)) u *
            tangentFunOf (Φ (insert u Δ)) b₁ *
            segreProdOf Φ (insert v (insert u D)) L₂ B₂ * hpow_sq
  | cons a₀ L₁ ih =>
    rcases B with _ | ⟨b₀, B'⟩
    · have := hv.2.2.2.2.2.1; simp at this
    · simp only [List.cons_append] at hv ⊢
      have hlen1 : (L₁ ++ v :: u :: L₂).length = B'.length := by
        have := hv.2.2.2.2.2.1
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      have hlen2 : (L₁ ++ u :: v :: L₂).length = B'.length := by
        have := hv.2.2.2.2.2.1
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      rw [segreProdOf_cons Φ D a₀ b₀ hlen1, segreProdOf_cons Φ D a₀ b₀ hlen2,
        ih hv.cons_tail]
      ring

/-- Moving an element `x` rightwards past `M` in `A` multiplies `P_D(A, B)` by
`(-1)^((t + 1) * M.length)`. -/
theorem segreProdOf_move_left {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {L₁ M L₂ B : List V} {x : V}
    (hv : IsSegreInput (F := F) S D (L₁ ++ M ++ x :: L₂) B)
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D (L₁ ++ x :: (M ++ L₂)) B =
      (-1 : F) ^ ((t + 1) * M.length) * segreProdOf Φ D (L₁ ++ M ++ x :: L₂) B := by
  intro t
  induction M generalizing L₁ with
  | nil => simp
  | cons m M ih =>
    have hv_step : IsSegreInput (F := F) S D ((L₁ ++ [m]) ++ M ++ x :: L₂) B := by
      simpa [List.append_assoc] using hv
    have hv_adj : IsSegreInput (F := F) S D (L₁ ++ m :: x :: (M ++ L₂)) B := by
      obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv
      have hperm : (L₁ ++ m :: x :: (M ++ L₂)).Perm (L₁ ++ (m :: M) ++ x :: L₂) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Perm.append_left L₁
          (List.Perm.cons m (List.perm_middle.symm))
      have htoF : (L₁ ++ m :: x :: (M ++ L₂)).toFinset =
          (L₁ ++ (m :: M) ++ x :: L₂).toFinset := perm_toFinset_eq hperm
      exact ⟨hDS, htoF ▸ hAS, hBS, hperm.nodup_iff.mpr hAnd, hBnd,
        hperm.length_eq.trans hlen, htoF ▸ hDA, hDB, htoF ▸ hAB, hperm.length_eq.symm ▸ hdim⟩
    have h1 := segreProdOf_swap_adj_left hS hk_le ht_pos hv_adj hΦ
    dsimp only at h1
    have h2 := ih hv_step
    simp only [List.append_assoc, List.singleton_append] at h2
    have hc : L₁ ++ x :: (m :: M ++ L₂) = L₁ ++ x :: m :: (M ++ L₂) := by simp
    rw [hc, h1, h2]
    simp only [List.length_cons, Nat.mul_succ, pow_add, List.cons_append, List.append_assoc]
    ring

/-- **General numerator transposition skew-symmetry**: interchanging any two elements `u` and `v`
separated by `M` in `A` multiplies `P_D(A, B)` by `(-1)^(t + 1)`. -/
theorem segreProdOf_swap_left {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {L₁ M L₂ B : List V} {u v : V}
    (hv : IsSegreInput (F := F) S D (L₁ ++ u :: (M ++ v :: L₂)) B)
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D (L₁ ++ v :: (M ++ u :: L₂)) B =
      (-1 : F) ^ (t + 1) * segreProdOf Φ D (L₁ ++ u :: (M ++ v :: L₂)) B := by
  intro t
  have hperm_mid : (L₁ ++ M ++ u :: v :: L₂).Perm (L₁ ++ u :: (M ++ v :: L₂)) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left L₁ List.perm_middle
  have hv_mid : IsSegreInput (F := F) S D (L₁ ++ M ++ u :: v :: L₂) B := by
    obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv
    have htoF := perm_toFinset_eq hperm_mid
    exact ⟨hDS, htoF ▸ hAS, hBS, hperm_mid.nodup_iff.mpr hAnd, hBnd,
      hperm_mid.length_eq.trans hlen, htoF ▸ hDA, hDB, htoF ▸ hAB,
      hperm_mid.length_eq.symm ▸ hdim⟩
  have hperm_vu : (L₁ ++ M ++ v :: u :: L₂).Perm (L₁ ++ M ++ u :: v :: L₂) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left L₁ (List.Perm.append_left M (List.Perm.swap u v L₂))
  have hv_vu : IsSegreInput (F := F) S D (L₁ ++ M ++ v :: u :: L₂) B := by
    obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv_mid
    have htoF := perm_toFinset_eq hperm_vu
    exact ⟨hDS, htoF ▸ hAS, hBS, hperm_vu.nodup_iff.mpr hAnd, hBnd,
      hperm_vu.length_eq.trans hlen, htoF ▸ hDA, hDB, htoF ▸ hAB,
      hperm_vu.length_eq.symm ▸ hdim⟩
  have h1 := segreProdOf_move_left hS hk_le ht_pos hv_vu hΦ
  have h2 := segreProdOf_swap_adj_left hS hk_le ht_pos hv_mid hΦ
  have h3 := segreProdOf_move_left hS hk_le ht_pos hv_mid hΦ
  dsimp at h1 h2 h3
  rw [h1, h2, ← mul_assoc, mul_comm ((-1 : F) ^ ((t + 1) * M.length)), mul_assoc, ← h3]

/-- **Adjacent denominator transposition skew-symmetry**: interchanging two adjacent elements in
`B` multiplies `P_D(A, B)` by `(-1)^(t + 1)`. -/
theorem segreProdOf_swap_adj_right {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {A L₁ L₂ : List V} {u v : V}
    (hv : IsSegreInput (F := F) S D A (L₁ ++ u :: v :: L₂))
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D A (L₁ ++ v :: u :: L₂) =
      (-1 : F) ^ (t + 1) * segreProdOf Φ D A (L₁ ++ u :: v :: L₂) := by
  intro t
  induction L₁ generalizing D A with
  | nil =>
    rcases A with _ | ⟨a₁, _ | ⟨a₂, A₂⟩⟩
    · have := hv.2.2.2.2.2.1; simp at this
    · have := hv.2.2.2.2.2.1; simp at this
    · simp only [List.nil_append] at hv ⊢
      have hlen2 : A₂.length = L₂.length := by simpa using hv.2.2.2.2.2.1
      rw [segreProdOf_cons Φ D a₁ v (by simp [hlen2]),
        segreProdOf_cons Φ (insert a₁ D) a₂ u hlen2,
        segreProdOf_cons Φ D a₁ u (by simp [hlen2]),
        segreProdOf_cons Φ (insert a₁ D) a₂ v hlen2]
      set Δ := D ∪ L₂.toFinset
      have hu_ins : D ∪ (u :: L₂).toFinset = insert u Δ := by
        ext x; simp [Δ]
      have hv_ins : D ∪ (v :: L₂).toFinset = insert v Δ := by
        ext x; simp [Δ]
      have ha₁_ins : insert a₁ D ∪ L₂.toFinset = insert a₁ Δ := by
        ext x; simp [Δ]
      rw [hu_ins, hv_ins, ha₁_ins]
      have hL₂_sub : L₂.toFinset ⊆ S := fun x hx ↦
        hv.2.2.1 (by simp [List.mem_toFinset.mp hx])
      have hΔ_sub : Δ ⊆ S := Finset.union_subset hv.1 hL₂_sub
      have hL₂_nd : L₂.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hv.2.2.2.2.1).2).2
      have hDL₂_disj : Disjoint D L₂.toFinset :=
        hv.2.2.2.2.2.2.2.1.mono_right fun x hx ↦ by simp [List.mem_toFinset.mp hx]
      have hΔ_card : #Δ + 3 = Module.finrank F V := by
        dsimp [Δ]
        rw [Finset.card_union_of_disjoint hDL₂_disj, List.toFinset_card_of_nodup hL₂_nd]
        have hd := hv.2.2.2.2.2.2.2.2.2; simp [hlen2] at hd; omega
      have hu_Δ : u ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv.2.2.1 (by simp), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hd | hl₂
        · exact Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.1 hd (by simp)
        · exact (List.nodup_cons.mp hv.2.2.2.2.1).1
            (List.mem_cons_of_mem v (List.mem_toFinset.mp hl₂))⟩
      have hv_Δ : v ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv.2.2.1 (by simp), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hd | hl₂
        · exact Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.1 hd (by simp)
        · exact (List.nodup_cons.mp (List.nodup_cons.mp hv.2.2.2.2.1).2).1
            (List.mem_toFinset.mp hl₂)⟩
      have ha₁_Δ : a₁ ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv.2.1 (by simp), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hd | hl₂
        · exact Finset.disjoint_left.mp hv.2.2.2.2.2.2.1 hd (by simp)
        · exact not_mem_of_disjoint hv.2.2.2.2.2.2.2.2.1 a₁ (by simp)
            (by simp [List.mem_toFinset.mp hl₂])⟩
      have hseg := segre_lemma_of_tangents hS hk_le ht_pos hΔ_sub hΔ_card hΦ hu_Δ hv_Δ ha₁_Δ
      have hsys_u := hΦ (insert u Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hu_Δ).1 hΔ_sub)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu_Δ).2]; omega)
      have hsys_v := hΦ (insert v Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hv_Δ).1 hΔ_sub)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv_Δ).2]; omega)
      have hsys_a₁ := hΦ (insert a₁ Δ)
        (Finset.insert_subset (Finset.mem_sdiff.mp ha₁_Δ).1 hΔ_sub)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha₁_Δ).2]; omega)
      have huv_ne : u ≠ v := fun h ↦
        (List.nodup_cons.mp hv.2.2.2.2.1).1 (h ▸ List.mem_cons_self)
      have hd_uv := tangentFunOf_ne_zero_of_mem_sdiff hsys_u (Finset.mem_sdiff.mp hv_Δ).1
        (by simp [huv_ne.symm, (Finset.mem_sdiff.mp hv_Δ).2])
      have hd_vu := tangentFunOf_ne_zero_of_mem_sdiff hsys_v (Finset.mem_sdiff.mp hu_Δ).1
        (by simp [huv_ne, (Finset.mem_sdiff.mp hu_Δ).2])
      have hd_a₁u := tangentFunOf_ne_zero_of_mem_sdiff hsys_a₁ (Finset.mem_sdiff.mp hu_Δ).1
        (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.2.1
            (h ▸ by simp : u ∈ (a₁ :: a₂ :: A₂).toFinset) (by simp),
            (Finset.mem_sdiff.mp hu_Δ).2⟩)
      have hd_a₁v := tangentFunOf_ne_zero_of_mem_sdiff hsys_a₁ (Finset.mem_sdiff.mp hv_Δ).1
        (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ Finset.disjoint_left.mp hv.2.2.2.2.2.2.2.2.1
            (h ▸ by simp : v ∈ (a₁ :: a₂ :: A₂).toFinset) (by simp),
            (Finset.mem_sdiff.mp hv_Δ).2⟩)
      have hpow_sq : (-1 : F) ^ (t + 1) * (-1 : F) ^ (t + 1) = 1 := by
        rw [← mul_pow]; simp
      dsimp only [t] at hseg hpow_sq ⊢
      generalize (-1 : F) ^ (Fintype.card F + Module.finrank F V - 1 - #S + 1) = sgn
        at hseg hpow_sq ⊢
      field_simp [hd_uv, hd_vu, hd_a₁u, hd_a₁v]
      linear_combination
        -sgn * tangentFunOf (Φ (insert a₁ Δ)) a₂ *
            segreProdOf Φ (insert a₂ (insert a₁ D)) A₂ L₂ * hseg -
          tangentFunOf (Φ (insert u Δ)) a₁ * tangentFunOf (Φ (insert v Δ)) u *
            tangentFunOf (Φ (insert a₁ Δ)) v * tangentFunOf (Φ (insert a₁ Δ)) a₂ *
            segreProdOf Φ (insert a₂ (insert a₁ D)) A₂ L₂ * hpow_sq
  | cons b₀ L₁ ih =>
    rcases A with _ | ⟨a₀, A'⟩
    · have := hv.2.2.2.2.2.1; simp at this
    · simp only [List.cons_append] at hv ⊢
      have hlen1 : A'.length = (L₁ ++ v :: u :: L₂).length := by
        have := hv.2.2.2.2.2.1
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      have hlen2 : A'.length = (L₁ ++ u :: v :: L₂).length := by
        have := hv.2.2.2.2.2.1
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      have htoF_eq : (L₁ ++ v :: u :: L₂).toFinset = (L₁ ++ u :: v :: L₂).toFinset := by
        ext x; simp; tauto
      rw [segreProdOf_cons Φ D a₀ b₀ hlen1, segreProdOf_cons Φ D a₀ b₀ hlen2, htoF_eq,
        ih hv.cons_tail]
      ring

/-- Moving an element `x` rightwards past `M` in `B` multiplies `P_D(A, B)` by
`(-1)^((t + 1) * M.length)`. -/
theorem segreProdOf_move_right {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {A L₁ M L₂ : List V} {x : V}
    (hv : IsSegreInput (F := F) S D A (L₁ ++ M ++ x :: L₂))
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D A (L₁ ++ x :: (M ++ L₂)) =
      (-1 : F) ^ ((t + 1) * M.length) * segreProdOf Φ D A (L₁ ++ M ++ x :: L₂) := by
  intro t
  induction M generalizing L₁ with
  | nil => simp
  | cons m M ih =>
    have hv_step : IsSegreInput (F := F) S D A ((L₁ ++ [m]) ++ M ++ x :: L₂) := by
      simpa [List.append_assoc] using hv
    have hv_adj : IsSegreInput (F := F) S D A (L₁ ++ m :: x :: (M ++ L₂)) := by
      obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv
      have hperm : (L₁ ++ m :: x :: (M ++ L₂)).Perm (L₁ ++ (m :: M) ++ x :: L₂) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Perm.append_left L₁ (List.Perm.cons m List.perm_middle.symm)
      have htoF := perm_toFinset_eq hperm
      exact ⟨hDS, hAS, htoF ▸ hBS, hAnd, hperm.nodup_iff.mpr hBnd,
        hlen.trans hperm.length_eq.symm, hDA, htoF ▸ hDB, htoF ▸ hAB, hdim⟩
    have h1 := segreProdOf_swap_adj_right hS hk_le ht_pos hv_adj hΦ
    dsimp only at h1
    have h2 := ih hv_step
    simp only [List.append_assoc, List.singleton_append] at h2
    have hc : L₁ ++ x :: (m :: M ++ L₂) = L₁ ++ x :: m :: (M ++ L₂) := by simp
    rw [hc, h1, h2]
    simp only [List.length_cons, Nat.mul_succ, pow_add, List.cons_append, List.append_assoc]
    ring

/-- **General denominator transposition skew-symmetry**: interchanging any two elements `u` and `v`
separated by `M` in `B` multiplies `P_D(A, B)` by `(-1)^(t + 1)`. -/
theorem segreProdOf_swap_right {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {A L₁ M L₂ : List V} {u v : V}
    (hv : IsSegreInput (F := F) S D A (L₁ ++ u :: (M ++ v :: L₂)))
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D A (L₁ ++ v :: (M ++ u :: L₂)) =
      (-1 : F) ^ (t + 1) * segreProdOf Φ D A (L₁ ++ u :: (M ++ v :: L₂)) := by
  intro t
  have hperm_mid : (L₁ ++ M ++ u :: v :: L₂).Perm (L₁ ++ u :: (M ++ v :: L₂)) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left L₁ List.perm_middle
  have hv_mid : IsSegreInput (F := F) S D A (L₁ ++ M ++ u :: v :: L₂) := by
    obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv
    have htoF := perm_toFinset_eq hperm_mid
    exact ⟨hDS, hAS, htoF ▸ hBS, hAnd, hperm_mid.nodup_iff.mpr hBnd,
      hlen.trans hperm_mid.length_eq.symm, hDA, htoF ▸ hDB, htoF ▸ hAB, hdim⟩
  have hperm_vu : (L₁ ++ M ++ v :: u :: L₂).Perm (L₁ ++ M ++ u :: v :: L₂) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left L₁ (List.Perm.append_left M (List.Perm.swap u v L₂))
  have hv_vu : IsSegreInput (F := F) S D A (L₁ ++ M ++ v :: u :: L₂) := by
    obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv_mid
    have htoF := perm_toFinset_eq hperm_vu
    exact ⟨hDS, hAS, htoF ▸ hBS, hAnd, hperm_vu.nodup_iff.mpr hBnd,
      hlen.trans hperm_vu.length_eq.symm, hDA, htoF ▸ hDB, htoF ▸ hAB, hdim⟩
  have h1 := segreProdOf_move_right hS hk_le ht_pos hv_vu hΦ
  have h2 := segreProdOf_swap_adj_right hS hk_le ht_pos hv_mid hΦ
  have h3 := segreProdOf_move_right hS hk_le ht_pos hv_mid hΦ
  dsimp at h1 h2 h3
  rw [h1, h2, ← mul_assoc, mul_comm ((-1 : F) ^ ((t + 1) * M.length)), mul_assoc, ← h3]

/-- **Base-argument switch lemma**: for `A.length + 1 = B.length` and distinct `x, y ∈ S` outside
`D ∪ A ∪ B`,
`(T_{D ∪ B}(y) / T_{D ∪ B}(x)) * P_{D ∪ {y}}(x :: A, B) = (-1)^(t + 1) * P_{D ∪ {x}}(y :: A, B)`. -/
theorem segreProdOf_switch {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {A B : List V} {x y : V}
    (hv_x : IsSegreInput (F := F) S (insert y D) (x :: A) B)
    (hv_y : IsSegreInput (F := F) S (insert x D) (y :: A) B)
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    (tangentFunOf (Φ (D ∪ B.toFinset)) y / tangentFunOf (Φ (D ∪ B.toFinset)) x) *
        segreProdOf Φ (insert y D) (x :: A) B =
      (-1 : F) ^ (t + 1) * segreProdOf Φ (insert x D) (y :: A) B := by
  intro t
  rcases B with _ | ⟨b₀, B'⟩
  · have := hv_x.2.2.2.2.2.1; simp at this
  · have hlen : A.length = B'.length := by simpa using hv_x.2.2.2.2.2.1
    rw [segreProdOf_cons Φ (insert y D) x b₀ hlen, segreProdOf_cons Φ (insert x D) y b₀ hlen]
    have hins_comm : insert x (insert y D) = insert y (insert x D) := Finset.insert_comm x y D
    rw [hins_comm]
    set Δ := D ∪ B'.toFinset
    have hb₀_ins : D ∪ (b₀ :: B').toFinset = insert b₀ Δ := by
      ext w; simp [Δ]
    have hy_ins : insert y D ∪ B'.toFinset = insert y Δ := by
      ext w; simp [Δ]
    have hx_ins : insert x D ∪ B'.toFinset = insert x Δ := by
      ext w; simp [Δ]
    rw [hb₀_ins, hy_ins, hx_ins]
    have hDS : D ⊆ S := (Finset.insert_subset_iff.mp hv_x.1).2
    have hyS : y ∈ S := (Finset.insert_subset_iff.mp hv_x.1).1
    have hxS : x ∈ S := (Finset.insert_subset_iff.mp hv_y.1).1
    have hB'_sub : B'.toFinset ⊆ S := fun w hw ↦
      hv_x.2.2.1 (by simp [List.mem_toFinset.mp hw])
    have hΔ_sub : Δ ⊆ S := Finset.union_subset hDS hB'_sub
    have hB'_nd : B'.Nodup := (List.nodup_cons.mp hv_x.2.2.2.2.1).2
    have hDB'_disj : Disjoint D B'.toFinset :=
      (hv_x.2.2.2.2.2.2.2.1.mono_left (Finset.subset_insert y D)).mono_right
        fun w hw ↦ by simp [List.mem_toFinset.mp hw]
    have hy_not_D : y ∉ D := fun hd ↦
      Finset.disjoint_left.mp hv_y.2.2.2.2.2.2.1 (Finset.mem_insert_of_mem hd) (by simp)
    have hΔ_card : #Δ + 3 = Module.finrank F V := by
      dsimp [Δ]
      rw [Finset.card_union_of_disjoint hDB'_disj, List.toFinset_card_of_nodup hB'_nd]
      have hd := hv_x.2.2.2.2.2.2.2.2.2
      rw [Finset.card_insert_of_notMem hy_not_D] at hd
      simp [hlen] at hd
      omega
    have hb₀_Δ : b₀ ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hv_x.2.2.1 (by simp), fun hm ↦ by
      rcases Finset.mem_union.mp hm with hd | hb'
      · exact Finset.disjoint_left.mp hv_x.2.2.2.2.2.2.2.1 (Finset.mem_insert_of_mem hd) (by simp)
      · exact (List.nodup_cons.mp hv_x.2.2.2.2.1).1 (List.mem_toFinset.mp hb')⟩
    have hy_Δ : y ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hyS, fun hm ↦ by
      rcases Finset.mem_union.mp hm with hd | hb'
      · exact hy_not_D hd
      · exact Finset.disjoint_left.mp hv_x.2.2.2.2.2.2.2.1 (Finset.mem_insert_self y D)
          (by simp [List.mem_toFinset.mp hb'])⟩
    have hx_Δ : x ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hxS, fun hm ↦ by
      rcases Finset.mem_union.mp hm with hd | hb'
      · exact Finset.disjoint_left.mp hv_x.2.2.2.2.2.2.1 (Finset.mem_insert_of_mem hd) (by simp)
      · exact not_mem_of_disjoint hv_x.2.2.2.2.2.2.2.2.1 x (by simp)
          (by simp [List.mem_toFinset.mp hb'])⟩
    have hseg := segre_lemma_of_tangents hS hk_le ht_pos hΔ_sub hΔ_card hΦ hb₀_Δ hy_Δ hx_Δ
    have hsys_b₀ := hΦ (insert b₀ Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hb₀_Δ).1 hΔ_sub)
      (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hb₀_Δ).2]; omega)
    have hsys_y := hΦ (insert y Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hy_Δ).1 hΔ_sub)
      (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy_Δ).2]; omega)
    have hsys_x := hΦ (insert x Δ) (Finset.insert_subset (Finset.mem_sdiff.mp hx_Δ).1 hΔ_sub)
      (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx_Δ).2]; omega)
    have hd_b₀x := tangentFunOf_ne_zero_of_mem_sdiff hsys_b₀ hxS (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ not_mem_of_disjoint hv_x.2.2.2.2.2.2.2.2.1 x (by simp) (by simp [h]),
        (Finset.mem_sdiff.mp hx_Δ).2⟩)
    have hd_yb₀ := tangentFunOf_ne_zero_of_mem_sdiff hsys_y (Finset.mem_sdiff.mp hb₀_Δ).1 (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ not_mem_of_disjoint hv_x.2.2.2.2.2.2.2.1 b₀
        (by simp [h]) (by simp), (Finset.mem_sdiff.mp hb₀_Δ).2⟩)
    have hd_xb₀ := tangentFunOf_ne_zero_of_mem_sdiff hsys_x (Finset.mem_sdiff.mp hb₀_Δ).1 (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ not_mem_of_disjoint hv_x.2.2.2.2.2.2.2.2.1 b₀ (by simp [h]) (by simp),
        (Finset.mem_sdiff.mp hb₀_Δ).2⟩)
    dsimp only [t] at hseg ⊢
    generalize (-1 : F) ^ (Fintype.card F + Module.finrank F V - 1 - #S + 1) = sgn at hseg ⊢
    field_simp [hd_b₀x, hd_yb₀, hd_xb₀]
    linear_combination segreProdOf Φ (insert y (insert x D)) A B' * hseg

end SegreSymmetries

/-! ### 3. Subset-partition inversion counts and `σ(B, L)` sign calculus -/

section SubsetShiftSigns

/-- Number of adjacent transpositions needed to stably partition an ordered list `L` into
`(L.filter (· ∉ B)) ++ (L.filter (· ∈ B))`. -/
def subsetShiftInv {α : Type*} [DecidableEq α] (B : Finset α) : List α → ℕ
  | [] => 0
  | x :: xs =>
    if x ∈ B then (xs.filter (· ∉ B)).length + subsetShiftInv B xs
    else subsetShiftInv B xs

/-- Scaled subset-shift exponent `(t + 1) * subsetShiftInv B L` governing Segre-product signs
under moving elements of `B` to the end of `L`. -/
def subsetShiftExp {α : Type*} [DecidableEq α] (t : ℕ) (B : Finset α) (L : List α) : ℕ :=
  (t + 1) * subsetShiftInv B L

/-- Explicit unfolding of `subsetShiftExp t B L` as `(t + 1) * subsetShiftInv B L`. -/
theorem subsetShiftExp_def {α : Type*} [DecidableEq α] (t : ℕ) (B : Finset α) (L : List α) :
    subsetShiftExp t B L = (t + 1) * subsetShiftInv B L := (rfl)

/-- Cons recurrence for `subsetShiftInv B (x :: xs)`. -/
theorem subsetShiftInv_cons {α : Type*} [DecidableEq α] (B : Finset α) (x : α) (xs : List α) :
    subsetShiftInv B (x :: xs) =
      if x ∈ B then (xs.filter (· ∉ B)).length + subsetShiftInv B xs
      else subsetShiftInv B xs := (rfl)

/-- Shifting `B` to the end of the empty list requires `0` transpositions. -/
@[simp]
theorem subsetShiftInv_nil {α : Type*} [DecidableEq α] (B : Finset α) :
    subsetShiftInv B [] = 0 := (rfl)

/-- Shifting the empty subset `∅` to the end of `L` requires `0` transpositions. -/
@[simp]
theorem subsetShiftInv_empty {α : Type*} [DecidableEq α] (L : List α) :
    subsetShiftInv ∅ L = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [subsetShiftInv, ih]

/-- Prepending `x ∉ B` leaves `subsetShiftInv B` unchanged. -/
@[simp]
theorem subsetShiftInv_cons_of_notMem {α : Type*} [DecidableEq α] {B : Finset α} {x : α}
    (hx : x ∉ B) (L : List α) :
    subsetShiftInv B (x :: L) = subsetShiftInv B L := by
  simp [subsetShiftInv, hx]

/-- Prepending `x ∈ B` adds `(L.filter (· ∉ B)).length` inversions to `subsetShiftInv B L`. -/
@[simp]
theorem subsetShiftInv_cons_of_mem {α : Type*} [DecidableEq α] {B : Finset α} {x : α}
    (hx : x ∈ B) (L : List α) :
    subsetShiftInv B (x :: L) = (L.filter (· ∉ B)).length + subsetShiftInv B L := by
  simp [subsetShiftInv, hx]

/-- Appending `x ∉ B` at the end of `L` adds `(L.filter (· ∈ B)).length` inversions. -/
theorem subsetShiftInv_concat_of_notMem {α : Type*} [DecidableEq α] {B : Finset α} {x : α}
    (hx : x ∉ B) (L : List α) :
    subsetShiftInv B (L ++ [x]) = (L.filter (· ∈ B)).length + subsetShiftInv B L := by
  induction L with
  | nil => simp [subsetShiftInv, hx]
  | cons u us ih =>
    by_cases hu : u ∈ B
    · simp only [List.cons_append, subsetShiftInv_cons_of_mem hu, List.filter_append,
        List.filter_cons, List.filter_nil, decide_eq_true_eq, hu, ↓reduceIte, hx,
        not_false_eq_true, List.length_append, List.length_cons, List.length_nil, ih]
      omega
    · simp [List.cons_append, subsetShiftInv_cons_of_notMem hu, hu, ih]

/-- Appending `x ∈ B` at the end of `L` leaves `subsetShiftInv B` unchanged. -/
theorem subsetShiftInv_concat_of_mem {α : Type*} [DecidableEq α] {B : Finset α} {x : α}
    (hx : x ∈ B) (L : List α) :
    subsetShiftInv B (L ++ [x]) = subsetShiftInv B L := by
  induction L with
  | nil => simp [subsetShiftInv, hx]
  | cons u us ih =>
    by_cases hu : u ∈ B
    · simp [List.cons_append, subsetShiftInv_cons_of_mem hu, List.filter_append, hx, ih]
    · simp [List.cons_append, subsetShiftInv_cons_of_notMem hu, ih]

/-- Partitioning `L` into `(L.filter (· ∉ B)) ++ (L.filter (· ∈ B))` inside `vecListDet` multiplies
by `(-1) ^ subsetShiftInv B L`. -/
theorem vecListDet_filter_partition {k : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (L₁ L L₂ : List (Fin k → R)) (B : Finset (Fin k → R)) :
    vecListDet (L₁ ++ (L.filter (· ∉ B) ++ L.filter (· ∈ B)) ++ L₂) =
      (-1 : R) ^ subsetShiftInv B L * vecListDet (L₁ ++ L ++ L₂) := by
  induction L generalizing L₁ with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ∈ B
    · simp only [List.filter_cons, hx, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, decide_true]
      rw [subsetShiftInv_cons_of_mem hx]
      have hm := vecListDet_move_right L₁ (xs.filter (· ∉ B)) (xs.filter (· ∈ B) ++ L₂) x
      have hcat1 : L₁ ++ (xs.filter (· ∉ B) ++ x :: xs.filter (· ∈ B)) ++ L₂ =
          L₁ ++ xs.filter (· ∉ B) ++ x :: (xs.filter (· ∈ B) ++ L₂) := by simp [List.append_assoc]
      have hcat2 : L₁ ++ x :: (xs.filter (· ∉ B) ++ (xs.filter (· ∈ B) ++ L₂)) =
          (L₁ ++ [x]) ++ (xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂ := by
        simp [List.append_assoc]
      have hm' : vecListDet (L₁ ++ xs.filter (· ∉ B) ++ x :: (xs.filter (· ∈ B) ++ L₂)) =
          (-1 : R) ^ (xs.filter (· ∉ B)).length *
            vecListDet (L₁ ++ x :: (xs.filter (· ∉ B) ++ (xs.filter (· ∈ B) ++ L₂))) := by
        rw [hm, ← mul_assoc, ← mul_pow]
        simp
      rw [hcat1, hm', hcat2, ih (L₁ ++ [x])]
      simp [pow_add, List.append_assoc, mul_assoc]
    · simp only [List.filter_cons, hx, not_false_eq_true, decide_true, ↓reduceIte,
        decide_false, Bool.false_eq_true]
      rw [subsetShiftInv_cons_of_notMem hx]
      have hcat : L₁ ++ (x :: xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂ =
          (L₁ ++ [x]) ++ (xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂ := by
        simp [List.append_assoc]
      rw [hcat, ih (L₁ ++ [x])]
      simp [List.append_assoc]

/-- Partitioning `L` into `(L.filter (· ∉ B)) ++ (L.filter (· ∈ B))` in the second argument of
`segreProdOf` multiplies by `(-1) ^ subsetShiftExp t B L`. -/
theorem segreProdOf_filter_partition_right {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    {A L₁ L L₂ : List V} {B : Finset V}
    (hv : IsSegreInput (F := F) S D A (L₁ ++ L ++ L₂))
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y)) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    segreProdOf Φ D A (L₁ ++ (L.filter (· ∉ B) ++ L.filter (· ∈ B)) ++ L₂) =
      (-1 : F) ^ subsetShiftExp t B L * segreProdOf Φ D A (L₁ ++ L ++ L₂) := by
  intro t
  induction L generalizing L₁ with
  | nil => simp [subsetShiftExp]
  | cons x xs ih =>
    have hv_step : IsSegreInput (F := F) S D A ((L₁ ++ [x]) ++ xs ++ L₂) := by
      simpa [List.append_assoc] using hv
    have hperm_part : (xs.filter (· ∉ B) ++ xs.filter (· ∈ B)).Perm xs := by
      simpa using List.filter_append_perm (fun y ↦ decide (y ∉ B)) xs
    by_cases hx : x ∈ B
    · simp only [List.filter_cons, hx, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, decide_true]
      rw [subsetShiftExp, subsetShiftInv_cons_of_mem hx]
      have hperm_mid : (L₁ ++ xs.filter (· ∉ B) ++ x :: (xs.filter (· ∈ B) ++ L₂)).Perm
          (L₁ ++ (x :: xs) ++ L₂) := by
        have hp1 : (xs.filter (· ∉ B) ++ x :: xs.filter (· ∈ B)).Perm (x :: xs) :=
          List.perm_middle.trans (List.Perm.cons x hperm_part)
        simpa [List.append_assoc] using List.Perm.append_left L₁ (List.Perm.append_right L₂ hp1)
      have hv_mid : IsSegreInput (F := F) S D A
          (L₁ ++ xs.filter (· ∉ B) ++ x :: (xs.filter (· ∈ B) ++ L₂)) := by
        obtain ⟨hDS, hAS, hBS, hAnd, hBnd, hlen, hDA, hDB, hAB, hdim⟩ := hv
        have htoF := perm_toFinset_eq hperm_mid
        exact ⟨hDS, hAS, htoF ▸ hBS, hAnd, hperm_mid.nodup_iff.mpr hBnd,
          hlen.trans hperm_mid.length_eq.symm, hDA, htoF ▸ hDB, htoF ▸ hAB, hdim⟩
      have hm := segreProdOf_move_right hS hk_le ht_pos hv_mid hΦ
      dsimp at hm
      have hsq : (-1 : F) ^ ((t + 1) * (xs.filter (· ∉ B)).length) *
          (-1 : F) ^ ((t + 1) * (xs.filter (· ∉ B)).length) = 1 := by
        rw [← mul_pow]; simp
      have hm' : segreProdOf Φ D A (L₁ ++ (xs.filter (· ∉ B) ++ x :: xs.filter (· ∈ B)) ++ L₂) =
          (-1 : F) ^ ((t + 1) * (xs.filter (· ∉ B)).length) *
            segreProdOf Φ D A ((L₁ ++ [x]) ++ (xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂) := by
        have hc1 : L₁ ++ (xs.filter (· ∉ B) ++ x :: xs.filter (· ∈ B)) ++ L₂ =
            L₁ ++ xs.filter (· ∉ B) ++ x :: (xs.filter (· ∈ B) ++ L₂) := by
          simp [List.append_assoc]
        have hc2 : (L₁ ++ [x]) ++ (xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂ =
            L₁ ++ x :: (xs.filter (· ∉ B) ++ (xs.filter (· ∈ B) ++ L₂)) := by
          simp [List.append_assoc]
        rw [hc1, hc2, hm, ← mul_assoc, hsq, one_mul]
      rw [hm', ih hv_step]
      simp only [subsetShiftExp, Nat.mul_add, pow_add, List.append_assoc, List.nil_append,
        List.cons_append]
      ring
    · simp only [List.filter_cons, hx, not_false_eq_true, decide_true, ↓reduceIte,
        decide_false, Bool.false_eq_true]
      rw [subsetShiftExp, subsetShiftInv_cons_of_notMem hx]
      have hcat : L₁ ++ (x :: xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂ =
          (L₁ ++ [x]) ++ (xs.filter (· ∉ B) ++ xs.filter (· ∈ B)) ++ L₂ := by
        simp [List.append_assoc]
      rw [hcat, ih hv_step]
      simp [subsetShiftExp, List.append_assoc]

private lemma subsetShiftInv_eq_zero_of_disjoint {α : Type*} [DecidableEq α]
    {B : Finset α} {L : List α} (h : ∀ y ∈ L, y ∉ B) :
    subsetShiftInv B L = 0 := by
  induction L with
  | nil => rfl
  | cons w ws ih =>
    rw [subsetShiftInv_cons_of_notMem (h w List.mem_cons_self)]
    exact ih (fun y hy ↦ h y (List.mem_cons_of_mem w hy))

private lemma length_filter_notMem_erase {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {B : Finset α} {x : α} (hxL : x ∈ L) (hxB : x ∉ B) :
    (L.filter (· ∉ B)).length = ((L.erase x).filter (· ∉ B)).length + 1 := by
  induction L with
  | nil => cases hxL
  | cons w ws ih =>
    obtain ⟨hw_not_ws, hws_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hxL with rfl | hx_ws
    · simp [hxB]
    · have hwx : w ≠ x := fun h ↦ hw_not_ws (h ▸ hx_ws)
      rw [List.erase_cons_tail (by simp [hwx])]
      by_cases hwB : w ∈ B
      · simp only [List.filter_cons, hwB, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ih hws_nd hx_ws
      · simp only [List.filter_cons, hwB, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons, ih hws_nd hx_ws]

private lemma even_subsetShiftInv_step {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {B : Finset α} (hBL : B ⊆ L.toFinset)
    {x : α} (hxL : x ∈ L) (hxB : x ∉ B) :
    Even (subsetShiftInv B L +
      (subsetShiftInv {x} L + subsetShiftInv B (L.erase x) +
        subsetShiftInv {x} (L.filter (· ∉ B)) + #B)) := by
  induction L generalizing B with
  | nil => cases hxL
  | cons u us ih =>
    obtain ⟨hu_not_us, hus_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hxL with rfl | hx_us
    · have herase : (x :: us).erase x = us := by simp
      have hB_us : B ⊆ us.toFinset := by
        intro b hb
        rcases List.mem_cons.mp (List.mem_toFinset.mp (hBL hb)) with rfl | hbus
        · exact absurd hb hxB
        · exact List.mem_toFinset.mpr hbus
      have hlen1 : (us.filter (· ∉ ({x} : Finset α))).length = us.length := by
        rw [List.filter_eq_self.mpr]
        intro y hy
        simp only [Finset.mem_singleton, decide_eq_true_eq]
        exact fun h ↦ hu_not_us (h ▸ hy)
      have hfilt_x : (x :: us).filter (· ∉ B) = x :: us.filter (· ∉ B) := by
        simp [hxB]
      have hlen2 : ((us.filter (· ∉ B)).filter (· ∉ ({x} : Finset α))).length =
          (us.filter (· ∉ B)).length := by
        rw [List.filter_eq_self.mpr]
        intro y hy
        simp only [Finset.mem_singleton, decide_eq_true_eq]
        exact fun h ↦ hu_not_us (h ▸ (List.mem_filter.mp hy).1)
      have hpart_len : (us.filter (· ∉ B)).length + #B = us.length := by
        have h1 : (us.filter (· ∈ B)).length = #B := by
          rw [← List.toFinset_card_of_nodup (hus_nd.filter _)]
          congr 1
          ext y
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h ↦ h.2, fun hyB ↦ ⟨List.mem_toFinset.mp (hB_us hyB), hyB⟩⟩
        have h2 := List.length_eq_length_filter_add (fun y ↦ decide (y ∈ B)) (l := us)
        simp only [decide_not] at *
        omega
      have h0_us : subsetShiftInv ({x} : Finset α) us = 0 :=
        subsetShiftInv_eq_zero_of_disjoint
          (fun y hy hyx ↦ hu_not_us (Finset.mem_singleton.mp hyx ▸ hy))
      have h0_filt : subsetShiftInv ({x} : Finset α) (us.filter (· ∉ B)) = 0 :=
        subsetShiftInv_eq_zero_of_disjoint
          (fun y hy hyx ↦ hu_not_us (Finset.mem_singleton.mp hyx ▸ (List.mem_filter.mp hy).1))
      rw [subsetShiftInv_cons_of_notMem hxB,
        subsetShiftInv_cons_of_mem (Finset.mem_singleton_self x),
        herase, hfilt_x, subsetShiftInv_cons_of_mem (Finset.mem_singleton_self x),
        h0_us, h0_filt, hlen1, hlen2]
      exact ⟨subsetShiftInv B us + (us.filter (· ∉ B)).length + #B, by omega⟩
    · have hux : u ≠ x := fun h ↦ hu_not_us (h ▸ hx_us)
      have hux_not : u ∉ ({x} : Finset α) := fun h ↦ hux (Finset.mem_singleton.mp h)
      have herase : (u :: us).erase x = u :: us.erase x := List.erase_cons_tail (by simp [hux])
      by_cases huB : u ∈ B
      · let B' := B.erase u
        have hB'_us : B' ⊆ us.toFinset := by
          intro b hb
          obtain ⟨hbu, hbB⟩ := Finset.mem_erase.mp hb
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hBL hbB)) with rfl | hbus
          · exact absurd rfl hbu
          · exact List.mem_toFinset.mpr hbus
        have hxB' : x ∉ B' := fun hm ↦ hxB (Finset.mem_of_mem_erase hm)
        have hfilt_eq : ∀ L' : List α, (∀ y ∈ L', y ≠ u) →
            L'.filter (· ∉ B) = L'.filter (· ∉ B') ∧
              subsetShiftInv B L' = subsetShiftInv B' L' := by
          intro L' hL'
          induction L' with
          | nil => simp
          | cons w ws ihL =>
            have hwu : w ≠ u := hL' w List.mem_cons_self
            have hw_iff : (w ∈ B') ↔ (w ∈ B) := by simp [B', hwu]
            obtain ⟨hf, hs⟩ := ihL (fun y hy ↦ hL' y (List.mem_cons_of_mem w hy))
            refine ⟨by simp only [List.filter_cons, hw_iff, hf], ?_⟩
            by_cases hwB : w ∈ B
            · rw [subsetShiftInv_cons_of_mem hwB, subsetShiftInv_cons_of_mem (hw_iff.mpr hwB),
                hf, hs]
            · rw [subsetShiftInv_cons_of_notMem hwB,
                subsetShiftInv_cons_of_notMem (mt hw_iff.mp hwB), hs]
        have hf_us := hfilt_eq us (fun y hy h ↦ hu_not_us (h ▸ hy))
        have hf_er := hfilt_eq (us.erase x)
          (fun y hy h ↦ hu_not_us (h ▸ List.mem_of_mem_erase hy))
        have hx_in_notB : (us.filter (· ∉ B)).length =
            ((us.erase x).filter (· ∉ B)).length + 1 :=
          length_filter_notMem_erase hus_nd hx_us hxB
        have hcard_B : #B = #B' + 1 := (Finset.card_erase_add_one huB).symm
        obtain ⟨m, hm⟩ := ih hus_nd hB'_us hx_us hxB'
        rw [subsetShiftInv_cons_of_mem huB,
          subsetShiftInv_cons_of_notMem hux_not,
          herase, subsetShiftInv_cons_of_mem huB,
          show (u :: us).filter (· ∉ B) = us.filter (· ∉ B) by simp [huB],
          hx_in_notB, hf_us.2, hf_er.2, hf_us.1, hcard_B]
        exact ⟨m + ((us.erase x).filter (· ∉ B')).length + 1, by
          rw [← hf_er.1] at *
          omega⟩
      · have hB_us : B ⊆ us.toFinset := by
          intro b hb
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hBL hb)) with rfl | hbus
          · exact absurd hb huB
          · exact List.mem_toFinset.mpr hbus
        obtain ⟨m, hm⟩ := ih hus_nd hB_us hx_us hxB
        rw [subsetShiftInv_cons_of_notMem huB,
          subsetShiftInv_cons_of_notMem hux_not,
          herase, subsetShiftInv_cons_of_notMem huB,
          show (u :: us).filter (· ∉ B) = u :: us.filter (· ∉ B) by simp [huB],
          subsetShiftInv_cons_of_notMem hux_not]
        exact ⟨m, hm⟩

/-- Parity relation for `subsetShiftInv`: for `L.Nodup`, `B ⊆ L.toFinset` of cardinality `n`, and
`x ∈ L.toFinset \ B`, `(-1)^((t + 1) * subsetShiftInv B L)` equals
`(-1)^(σ({x}, L) + σ(B, L.erase x) + σ({x}, L.filter (· ∉ B)) + n * (t + 1))`. -/
theorem neg_one_pow_subsetShiftExp_step {R α : Type*} [CommRing R] [DecidableEq α]
    (t : ℕ) {L : List α} (hnd : L.Nodup) {B : Finset α} (hBL : B ⊆ L.toFinset)
    {x : α} (hxL : x ∈ L) (hxB : x ∉ B) :
    (-1 : R) ^ subsetShiftExp t B L =
      (-1 : R) ^ (subsetShiftExp t {x} L + subsetShiftExp t B (L.erase x) +
        subsetShiftExp t {x} (L.filter (· ∉ B)) + #B * (t + 1)) := by
  obtain ⟨m, hm⟩ := even_subsetShiftInv_step hnd hBL hxL hxB
  set E₂ := subsetShiftExp t {x} L + subsetShiftExp t B (L.erase x) +
    subsetShiftExp t {x} (L.filter (· ∉ B)) + #B * (t + 1)
  have hexp : subsetShiftExp t B L + E₂ = 2 * ((t + 1) * m) := by
    have hm' := congrArg ((t + 1) * ·) hm
    dsimp only [E₂, subsetShiftExp]
    linarith
  have hprod : (-1 : R) ^ subsetShiftExp t B L * (-1 : R) ^ E₂ = 1 := by
    rw [← pow_add, hexp, pow_mul]
    simp
  have hsq : (-1 : R) ^ E₂ * (-1 : R) ^ E₂ = 1 := by
    rw [← mul_pow]; simp
  calc (-1 : R) ^ subsetShiftExp t B L
      = (-1 : R) ^ subsetShiftExp t B L * 1 := (mul_one _).symm
    _ = (-1 : R) ^ subsetShiftExp t B L * ((-1 : R) ^ E₂ * (-1 : R) ^ E₂) := by rw [hsq]
    _ = ((-1 : R) ^ subsetShiftExp t B L * (-1 : R) ^ E₂) * (-1 : R) ^ E₂ := by ring
    _ = 1 * (-1 : R) ^ E₂ := by rw [hprod]
    _ = (-1 : R) ^ E₂ := one_mul _

end SubsetShiftSigns

end PaperLib.InformationTheory
