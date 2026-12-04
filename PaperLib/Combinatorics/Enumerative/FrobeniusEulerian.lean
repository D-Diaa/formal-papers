module

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.OrderedSetPartition
public import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
public import PaperLib.Combinatorics.SignedPermutation.Basic
public import TauCeti.GroupTheory.GroupAction.Orbit.Finset
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.GroupTheory.Perm.ComputedCycleType

/-!
# Ordered Set Partitions, Frobenius--Eulerian Identities, and Signed Cycle Polynomials

This module extends `Combinatorics.OrderedSetPartition` (`OrderedSetPartition.lean`) and develops
Frobenius's Stirling expansion of the Hirzebruch--Eulerian polynomials together with its
ordered-Bell evaluations and the odd-cycle generating polynomials of the hyperoctahedral group
(OEIS A039757):

1. **Ordered set partitions (`Combinatorics.OrderedSetPartition`)**: bijection with surjections
   $s \twoheadrightarrow \mathrm{Fin}\,k$, $k$-block count $k!\,\genfrac{\{}{\}}{0pt}{}{|s|}{k}$,
   total count $\mathrm{orderedBell}(|s|)$, multinomial sums over
   `PaperLib.OrderedTuplePartition`, and singleton vs.\ non-singleton first-block decompositions.
2. **Frobenius's Eulerian--Stirling identity and ordered Bell--Eulerian reductions**: Frobenius's
   identity $p_n(X) = \sum_{m=1}^{n} m!\,\genfrac{\{}{\}}{0pt}{}{n}{m}\,(X - 1)^{n - m}$ ($n \ge 1$)
   over any commutative ring, evaluation $\mathrm{orderedBell}(n) = \sum_{k=0}^{n-1} 2^k E(n, k)$
   at $X = 2$ (with sharpness at $n = 0$), and the threshold reduction
   $2(\mathrm{orderedBell}(n) - n\,\mathrm{orderedBell}(n - 1)) =
   \sum_{k=1}^{n-1} 2^k (n - k) E(n - 1, k - 1)$ for $n \ge 2$.
3. **Signed permutations with $j$ odd cycles and double-odd falling Pochhammer polynomials**:
   `SignedPerm.oddCycleCount`, the generating polynomial
   $\sum_{\sigma \in B_k} X^{\mathrm{oddCycleCount}(\sigma)} = \prod_{i=1}^{k} (X + 2i - 1)$, and
   `Polynomial.oddFallingPochhammer` / `Polynomial.shiftedOddFallingPochhammer` with signed
   cardinality coefficients, shift composition, and alternating partial-sum coefficient extraction.

## Main declarations

- `Combinatorics.OrderedSetPartition.length`, `Combinatorics.OrderedSetPartition.ofSurjective`,
  `Combinatorics.OrderedSetPartition.equivSurjective`,
  `Combinatorics.OrderedSetPartition.card_orderedSetPartition_length_eq`,
  `Combinatorics.OrderedSetPartition.card_orderedSetPartition`,
  `Combinatorics.OrderedSetPartition.card_filter_head_card_eq_one`,
  `Combinatorics.OrderedSetPartition.card_filter_one_lt_head_card`,
  `Combinatorics.OrderedSetPartition.card_filter_length_eq_and_one_lt_head_card`.
- `Nat.mul_stirlingSecond_pred_le`, `Nat.mul_factorial_mul_stirlingSecond_pred_le`,
  `Nat.mul_orderedBell_pred_le`, `Nat.mul_orderedBell_pred_lt`,
  `OrderedTuplePartition.sum_card_orderedTuplePartition_eq_factorial_mul_stirlingSecond`,
  `OrderedTuplePartition.sum_card_orderedTuplePartition_first_ne_one`.
- `Polynomial.hirzebruchEulerianPoly_eq_sum_stirlingSecond`,
  `Nat.orderedBell_eq_sum_two_pow_mul_eulerianNumber`,
  `Nat.orderedBell_zero_ne_sum_two_pow_mul_eulerianNumber`,
  `Nat.two_mul_orderedBell_sub_eq_sum_eulerianNumber`.
- `SignedPerm.oddCycleCount`, `SignedPerm.sum_X_pow_oddCycleCount`,
  `Polynomial.oddFallingPochhammer`, `Polynomial.shiftedOddFallingPochhammer`,
  `Polynomial.coeff_oddFallingPochhammer_eq_signed_card`,
  `Polynomial.natAbs_coeff_oddFallingPochhammer`,
  `Polynomial.shiftedOddFallingPochhammer_eq_comp`,
  `Polynomial.X_sub_one_mul_shiftedOddFallingPochhammer`,
  `Polynomial.coeff_shiftedOddFallingPochhammer`,
  `Polynomial.coeff_shiftedOddFallingPochhammer_eq_sum_signed_card`,
  `SignedPerm.card_oddCycleCount_fin_two`, `SignedPerm.card_oddCycleCount_fin_three`.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Ordered set partitions, surjections, and first-block decompositions -/

namespace Combinatorics.OrderedSetPartition

section Extensions

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The number of blocks in an ordered set partition `P`. -/
def length (P : OrderedSetPartition s) : ℕ := P.blocks.length

/-- Definitional expansion of `Combinatorics.OrderedSetPartition.length`. -/
theorem length_def (P : OrderedSetPartition s) : P.length = P.blocks.length := rfl

/-- Derive `L.foldr (· ∪ ·) ∅ = s` from elementwise cover equivalence. -/
theorem foldr_union_eq_of_mem_iff {L : List (Finset α)} {s : Finset α}
    (h : ∀ x, x ∈ s ↔ ∃ B ∈ L, x ∈ B) : L.foldr (· ∪ ·) ∅ = s := by
  have hm : ∀ (L' : List (Finset α)) (x : α),
      x ∈ L'.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L', x ∈ B := fun L' x ↦ by
    induction L' with
    | nil => simp
    | cons B rest ih => simp [ih]
  ext x; rw [hm, h]

/-- Every ordered set partition of a nonempty finite set has at least one block. -/
theorem blocks_ne_nil_of_nonempty (P : OrderedSetPartition s) (hs : s.Nonempty) :
    P.blocks ≠ [] :=
  mt P.blocks_eq_nil_iff.1 hs.ne_empty

/-- The number of blocks of an ordered set partition of `s` is at most `#s`. -/
theorem length_le_card (P : OrderedSetPartition s) : P.length ≤ #s :=
  P.length_blocks_le_card

/-- Construct an ordered set partition of `s` with `k` blocks from a surjective map
`f : s → Fin k`, taking the $i$-th block to be the fiber of `f` over `i`. -/
def ofSurjective {k : ℕ} (f : s → Fin k) (hf : Function.Surjective f) : OrderedSetPartition s where
  blocks := List.ofFn fun i : Fin k ↦
    (s.attach.filter fun x ↦ f x = i).map (Function.Embedding.subtype _)
  nonempty_mem B hB := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB; obtain ⟨x, rfl⟩ := hf i
    exact ⟨x.1, Finset.mem_map.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_attach s x, rfl⟩, rfl⟩⟩
  pairwise_disjoint := List.pairwise_ofFn.2 fun _ _ hij ↦ Finset.disjoint_left.2 fun _ ha₁ ha₂ ↦ by
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.1 ha₁
    obtain ⟨x₂, hx₂, hval⟩ := Finset.mem_map.1 ha₂
    obtain rfl : x₁ = x₂ := Subtype.ext hval.symm
    exact hij.ne (((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2)
  foldr_union_eq := foldr_union_eq_of_mem_iff fun a ↦
    ⟨fun ha ↦ ⟨_, List.mem_ofFn.2 ⟨f ⟨a, ha⟩, rfl⟩,
      Finset.mem_map.2 ⟨⟨a, ha⟩, Finset.mem_filter.2 ⟨Finset.mem_attach s _, rfl⟩, rfl⟩⟩,
    fun ⟨_, hB, haB⟩ ↦ by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hB; obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 haB; exact x.2⟩

/-- Definitional expansion of `(Combinatorics.OrderedSetPartition.ofSurjective f hf).blocks`. -/
theorem ofSurjective_def {k : ℕ} (f : s → Fin k) (hf : Function.Surjective f) :
    (ofSurjective f hf).blocks =
      List.ofFn fun i : Fin k ↦
        (s.attach.filter fun x ↦ f x = i).map (Function.Embedding.subtype _) := rfl

@[simp, grind =]
theorem length_ofSurjective {k : ℕ} (f : s → Fin k) (hf : Function.Surjective f) :
    (ofSurjective f hf).length = k := by simp [length_def, ofSurjective_def]

omit [DecidableEq α] in
private lemma disjoint_getElem_of_lt : ∀ {L : List (Finset α)}, L.Pairwise Disjoint →
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j → Disjoint L[i] L[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: rest, hpw, 0, j + 1, _, hj, _ =>
    (List.pairwise_cons.1 hpw).1 (rest[j]'(Nat.lt_of_succ_lt_succ hj))
      (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: _, hpw, _ + 1, _ + 1, hi, hj, hij =>
    disjoint_getElem_of_lt (List.pairwise_cons.1 hpw).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private lemma existsUnique_fin_mem (P : OrderedSetPartition s) (x : s) :
    ∃! i : Fin P.length, (x : α) ∈ P.blocks[i.1] := by
  obtain ⟨B, hB, hxB⟩ := P.mem_iff_exists_mem_blocks.1 x.2
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hB
  refine ⟨⟨n, hn⟩, hxB, fun ⟨m, hm⟩ hxm ↦ Fin.ext ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hd := disjoint_getElem_of_lt P.pairwise_disjoint hm hn hlt
    exact absurd hxB (Finset.disjoint_left.1 hd hxm)
  · rfl
  · have hd := disjoint_getElem_of_lt P.pairwise_disjoint hn hm hgt
    exact absurd hxm (Finset.disjoint_left.1 hd hxB)

private lemma not_exists_head_card_eq_one_iff (hs : 1 ≤ #s) (P : OrderedSetPartition s) :
    ¬ (∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1) ↔
      ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h) := by
  have hne : P.blocks ≠ [] := P.blocks_ne_nil_of_nonempty (Finset.card_pos.1 hs)
  have hpos : 0 < #(P.blocks.head hne) :=
    Finset.card_pos.2 (P.nonempty_mem _ (List.head_mem hne))
  refine ⟨fun hnot h ↦ ?_, fun hall ⟨h, h1⟩ ↦ (hall h).ne' h1⟩
  have hne1 : #(P.blocks.head h) ≠ 1 := fun h1 ↦ hnot ⟨h, h1⟩
  omega

/-- The unique block index `i : Fin P.length` whose block `P.blocks[i]` contains `x : s`. -/
def blockIndex (P : OrderedSetPartition s) (x : s) : Fin P.length :=
  ((Finset.univ : Finset (Fin P.length)).filter fun i ↦ (x : α) ∈ P.blocks[i.1]).min' <| by
    obtain ⟨i, hi, _⟩ := P.existsUnique_fin_mem x
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

/-- Definitional expansion of `Combinatorics.OrderedSetPartition.blockIndex`. -/
theorem blockIndex_def (P : OrderedSetPartition s) (x : s) :
    P.blockIndex x =
      ((Finset.univ : Finset (Fin P.length)).filter fun i ↦ (x : α) ∈ P.blocks[i.1]).min' (by
        obtain ⟨i, hi, _⟩ := P.existsUnique_fin_mem x
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩) := rfl

@[simp]
theorem mem_blocks_blockIndex (P : OrderedSetPartition s) (x : s) :
    (x : α) ∈ P.blocks[(P.blockIndex x).1] := by
  have h := Finset.min'_mem
    ((Finset.univ : Finset (Fin P.length)).filter fun i ↦ (x : α) ∈ P.blocks[i.1]) (by
      obtain ⟨i, hi, _⟩ := P.existsUnique_fin_mem x
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
  exact (Finset.mem_filter.1 h).2

@[simp]
theorem blockIndex_eq_iff (P : OrderedSetPartition s) (x : s) (i : Fin P.length) :
    P.blockIndex x = i ↔ (x : α) ∈ P.blocks[i.1] := by
  refine ⟨fun h ↦ h ▸ P.mem_blocks_blockIndex x, fun hxi ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := P.existsUnique_fin_mem x
  exact (huniq _ (P.mem_blocks_blockIndex x)).trans (huniq i hxi).symm

/-- Equivalence between `k`-block ordered set partitions of `s` and surjective maps `s → Fin k`. -/
def equivSurjective (s : Finset α) (k : ℕ) :
    {P : OrderedSetPartition s // P.length = k} ≃ {f : s → Fin k // Function.Surjective f} where
  toFun P :=
    ⟨fun x ↦ (P.1.blockIndex x).cast P.2, fun i ↦ by
      let i' : Fin P.1.length := i.cast P.2.symm
      have hmem : P.1.blocks[i'.1] ∈ P.1.blocks := List.getElem_mem _
      obtain ⟨a, ha⟩ := P.1.nonempty_mem _ hmem
      have has : a ∈ s := P.1.blocks_subset hmem ha
      have hidx : P.1.blockIndex ⟨a, has⟩ = i' := (P.1.blockIndex_eq_iff ⟨a, has⟩ i').2 ha
      exact ⟨⟨a, has⟩, by simp [hidx, i']⟩⟩
  invFun f := ⟨ofSurjective f.1 f.2, length_ofSurjective f.1 f.2⟩
  left_inv := fun ⟨P, hP⟩ ↦ Subtype.ext <| OrderedSetPartition.ext <|
    List.ext_getElem (by simp [ofSurjective_def, ← length_def, hP]) fun i hi₁ hi₂ ↦ by
      ext a
      simp only [ofSurjective_def, List.getElem_ofFn, Finset.mem_map, Finset.mem_filter,
        Finset.mem_attach, true_and, Function.Embedding.coe_subtype]
      refine ⟨?_, fun ha ↦ ?_⟩
      · rintro ⟨⟨x, hx⟩, hEq, rfl⟩
        have hidx : P.blockIndex ⟨x, hx⟩ = ⟨i, hi₂⟩ :=
          Fin.ext (by simpa using congrArg Fin.val hEq)
        exact (P.blockIndex_eq_iff ⟨x, hx⟩ ⟨i, hi₂⟩).1 hidx
      · have has : a ∈ s := P.blocks_subset (List.getElem_mem hi₂) ha
        have hidx : P.blockIndex ⟨a, has⟩ = ⟨i, hi₂⟩ :=
          (P.blockIndex_eq_iff ⟨a, has⟩ ⟨i, hi₂⟩).2 ha
        exact ⟨⟨a, has⟩, Fin.ext (by simpa using congrArg Fin.val hidx), rfl⟩
  right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun x ↦ by
    have hlt : (f x).1 < (ofSurjective f hf).blocks.length := by simp [ofSurjective_def]
    have hmem : (x : α) ∈ (ofSurjective f hf).blocks[(f x).1]'hlt := by
      simp only [ofSurjective_def, List.getElem_ofFn, Finset.mem_map, Finset.mem_filter,
        Finset.mem_attach, true_and, Function.Embedding.coe_subtype]
      exact ⟨x, rfl, rfl⟩
    have hidx : (ofSurjective f hf).blockIndex x =
        (f x).cast (length_ofSurjective f hf).symm :=
      ((ofSurjective f hf).blockIndex_eq_iff x _).2 hmem
    exact Fin.ext (by simpa using congrArg Fin.val hidx)

/-- Definitional expansion of `Combinatorics.OrderedSetPartition.equivSurjective`. -/
theorem equivSurjective_def (s : Finset α) (k : ℕ)
    (P : {P : OrderedSetPartition s // P.length = k}) :
    (equivSurjective s k P).1 = fun x ↦ (P.1.blockIndex x).cast P.2 := rfl

@[simp, grind =]
theorem equivSurjective_apply (s : Finset α) (k : ℕ)
    (P : {P : OrderedSetPartition s // P.length = k}) (x : s) :
    (equivSurjective s k P).1 x = (P.1.blockIndex x).cast P.2 := rfl

@[simp, grind =]
theorem equivSurjective_symm_apply (s : Finset α) (k : ℕ)
    (f : {f : s → Fin k // Function.Surjective f}) :
    ((equivSurjective s k).symm f).1 = ofSurjective f.1 f.2 := rfl

/-- Length-stratified equivalence between `OrderedSetPartition s` and surjective maps into
`Fin k` for `k ≤ #s`. -/
def equivSigmaSurjective (s : Finset α) :
    OrderedSetPartition s ≃ Σ k : Fin (#s + 1), {f : s → Fin k.1 // Function.Surjective f} where
  toFun P := ⟨⟨P.length, Nat.lt_succ_of_le P.length_le_card⟩, equivSurjective s P.length ⟨P, rfl⟩⟩
  invFun p := ((equivSurjective s p.1.1).symm p.2).1
  left_inv P := congrArg Subtype.val ((equivSurjective s P.length).symm_apply_apply ⟨P, rfl⟩)
  right_inv := fun ⟨k, f⟩ ↦ by
    have hcast : ∀ {n : ℕ} (Q : OrderedSetPartition s) (h : Q.length = n),
        HEq (equivSurjective s Q.length ⟨Q, rfl⟩) (equivSurjective s n ⟨Q, h⟩) := by
      rintro _ _ rfl; rfl
    have hlen : (((equivSurjective s k.1).symm f).1).length = k.1 :=
      ((equivSurjective s k.1).symm f).2
    exact Sigma.ext (Fin.ext hlen)
      ((hcast _ hlen).trans (heq_of_eq ((equivSurjective s k.1).apply_symm_apply f)))

/-- The number of ordered set partitions of `s` into `k` nonempty blocks equals
`k.factorial * (#s).stirlingSecond k`. -/
theorem card_orderedSetPartition_length_eq (s : Finset α) (k : ℕ) :
    #{P : OrderedSetPartition s | P.length = k} = k.factorial * (#s).stirlingSecond k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (equivSurjective s k), Fintype.card_surjective,
    Fintype.card_fin, Fintype.card_coe]

/-- The total number of ordered set partitions of `s` equals `Nat.orderedBell #s`. -/
theorem card_orderedSetPartition (s : Finset α) :
    Fintype.card (OrderedSetPartition s) = Nat.orderedBell #s := by
  rw [← Finset.card_univ]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (OrderedSetPartition s)),
      P.length ∈ Finset.range (#s + 1) :=
    fun P _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le P.length_le_card)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  exact Finset.sum_congr rfl fun k _ ↦ card_orderedSetPartition_length_eq s k

private def consSingleton {s : Finset α} {a : α} (ha : a ∈ s)
    (Q : OrderedSetPartition (s.erase a)) : OrderedSetPartition s where
  blocks := {a} :: Q.blocks
  nonempty_mem B hB :=
    (List.mem_cons.1 hB).elim (· ▸ Finset.singleton_nonempty a) (Q.nonempty_mem B)
  pairwise_disjoint := List.pairwise_cons.2
    ⟨fun B hB ↦ Finset.disjoint_singleton_left.2 fun haB ↦
      (Finset.mem_erase.1 (Q.blocks_subset hB haB)).1 rfl, Q.pairwise_disjoint⟩
  foldr_union_eq := by
    simp only [List.foldr_cons, Q.foldr_union_eq, Finset.singleton_union, Finset.insert_erase ha]

private def tailOfHeadSingleton {s : Finset α} (P : OrderedSetPartition s) (h : P.blocks ≠ [])
    (a : α) (hhead : P.blocks.head h = {a}) : OrderedSetPartition (s.erase a) where
  blocks := P.blocks.tail
  nonempty_mem C hC := P.nonempty_mem C (List.mem_of_mem_tail hC)
  pairwise_disjoint := P.pairwise_disjoint.tail
  foldr_union_eq := by
    have hcons : {a} :: P.blocks.tail = P.blocks := hhead ▸ List.cons_head_tail h
    have hpw := (List.pairwise_cons.1 (hcons ▸ P.pairwise_disjoint)).1
    have hfold : {a} ∪ P.blocks.tail.foldr (· ∪ ·) ∅ = s := by
      simpa [← List.foldr_cons, hcons] using P.foldr_union_eq
    have hnot_mem : ∀ (L : List (Finset α)), (∀ C ∈ L, Disjoint {a} C) →
        a ∉ L.foldr (· ∪ ·) ∅ := fun L hL ↦ by
      induction L <;> simp_all [Finset.disjoint_singleton_left]
    have hdisj : a ∉ P.blocks.tail.foldr (· ∪ ·) ∅ := hnot_mem P.blocks.tail hpw
    ext x
    have hx := congrArg (x ∈ ·) hfold
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    simp only [Finset.mem_erase, ← hx]
    exact ⟨fun hx' ↦ ⟨fun hxa ↦ hdisj (hxa ▸ hx'), Or.inr hx'⟩,
      fun ⟨hne, hx'⟩ ↦ hx'.resolve_left hne⟩

private lemma card_filter_headSingleton_pred (s : Finset α) (p : ℕ → Prop) [DecidablePred p] :
    #{P : OrderedSetPartition s | p P.length ∧ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} =
      ∑ a ∈ s, #{Q : OrderedSetPartition (s.erase a) | p (Q.length + 1)} := by
  rw [← Finset.card_sigma]; symm
  refine Finset.card_bij (fun q hq ↦ consSingleton (Finset.mem_sigma.1 hq).1 q.2) ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2,
      List.cons_ne_nil _ _, Finset.card_singleton q.1⟩
  · rintro ⟨a₁, Q₁⟩ _ ⟨a₂, Q₂⟩ _ hEq
    have hp := List.cons.inj (congrArg blocks hEq)
    obtain rfl : a₁ = a₂ := Finset.singleton_injective hp.1
    exact Sigma.ext rfl (heq_of_eq (OrderedSetPartition.ext hp.2))
  · intro P hP
    obtain ⟨hpP, hne, hcard⟩ := (Finset.mem_filter.1 hP).2
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    have has : a ∈ s := P.blocks_subset (List.head_mem hne) (ha ▸ Finset.mem_singleton_self a)
    let Q := tailOfHeadSingleton P hne a ha
    have hcons : consSingleton has Q = P := by
      ext1; change {a} :: P.blocks.tail = P.blocks; rw [← ha, List.cons_head_tail]
    have hlen : Q.length + 1 = P.length := congrArg length hcons
    exact ⟨⟨a, Q⟩, Finset.mem_sigma.2 ⟨has, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlen ▸ hpP⟩⟩,
      hcons⟩

/-- For any nonempty finite set `s` (`1 ≤ #s`), the number of ordered set partitions of `s` whose
first block is a singleton equals `#s * Nat.orderedBell (#s - 1)`. -/
theorem card_filter_head_card_eq_one {s : Finset α} (hs : 1 ≤ #s) :
    #{P : OrderedSetPartition s | ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} =
      #s * Nat.orderedBell (#s - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hs
  have heq :
      Finset.univ.filter (fun P : OrderedSetPartition s ↦
          ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1) =
        Finset.univ.filter (fun P : OrderedSetPartition s ↦
          True ∧ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1) := by
    ext P; simp
  rw [heq, card_filter_headSingleton_pred s (fun _ ↦ True), hm, Nat.add_sub_cancel]
  have hterm : ∀ a ∈ s,
      #{Q : OrderedSetPartition (s.erase a) | True} = Nat.orderedBell m := fun a ha ↦ by
    have her : #(s.erase a) = m := by have := Finset.card_erase_add_one ha; omega
    rw [Finset.filter_true_of_mem fun _ _ ↦ trivial, Finset.card_univ, card_orderedSetPartition,
      her]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hm, smul_eq_mul]

private theorem card_filter_length_eq_and_head_card_eq_one (s : Finset α) {k : ℕ} (hk : 1 ≤ k) :
    #{P : OrderedSetPartition s | P.length = k ∧ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} =
      #s * ((k - 1).factorial * (#s - 1).stirlingSecond (k - 1)) := by
  rw [card_filter_headSingleton_pred s (· = k)]
  have hterm : ∀ a ∈ s,
      #{Q : OrderedSetPartition (s.erase a) | Q.length + 1 = k} =
        (k - 1).factorial * (#s - 1).stirlingSecond (k - 1) := fun a ha ↦ by
    have hf : Finset.univ.filter (fun Q : OrderedSetPartition (s.erase a) ↦ Q.length + 1 = k) =
        Finset.univ.filter (fun Q : OrderedSetPartition (s.erase a) ↦ Q.length = k - 1) := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hf, card_orderedSetPartition_length_eq, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- For any nonempty finite set `s` (`1 ≤ #s`), the number of ordered set partitions of `s` whose
first block has size strictly greater than `1` equals
`Nat.orderedBell #s - #s * Nat.orderedBell (#s - 1)`. -/
theorem card_filter_one_lt_head_card {s : Finset α} (hs : 1 ≤ #s) :
    #{P : OrderedSetPartition s | ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)} =
      Nat.orderedBell #s - #s * Nat.orderedBell (#s - 1) := by
  have htot := card_orderedSetPartition s
  rw [← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not
      (p := fun P : OrderedSetPartition s ↦ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1)] at htot
  have hcompl :
      Finset.univ.filter (fun P : OrderedSetPartition s ↦
          ¬ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1) =
        Finset.univ.filter (fun P : OrderedSetPartition s ↦
          ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)) := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists_head_card_eq_one_iff hs P]
  rw [card_filter_head_card_eq_one hs, hcompl] at htot
  omega

/-- For any nonempty finite set `s` (`1 ≤ #s`) and `1 ≤ k`, the number of `k`-block ordered set
partitions of `s` whose first block has size strictly greater than `1` equals
`k.factorial * (#s).stirlingSecond k - #s * (k - 1).factorial * (#s - 1).stirlingSecond (k - 1)`. -/
theorem card_filter_length_eq_and_one_lt_head_card {s : Finset α} {k : ℕ}
    (hs : 1 ≤ #s) (hk : 1 ≤ k) :
    #{P : OrderedSetPartition s | P.length = k ∧ ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)} =
      k.factorial * (#s).stirlingSecond k -
        #s * (k - 1).factorial * (#s - 1).stirlingSecond (k - 1) := by
  set F : Finset (OrderedSetPartition s) := {P | P.length = k}
  have hsplit := Finset.card_filter_add_card_filter_not (s := F)
    (p := fun P : OrderedSetPartition s ↦ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1)
  have hf1 : F.filter (fun P ↦ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1) =
      ({P : OrderedSetPartition s | P.length = k ∧ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} :
        Finset _) := by ext P; simp [F]
  have hf2 : F.filter (fun P ↦ ¬ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1) =
      ({P : OrderedSetPartition s | P.length = k ∧ ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)} :
        Finset _) := by
    ext P; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists_head_card_eq_one_iff hs P]
  rw [hf1, hf2, card_filter_length_eq_and_head_card_eq_one s hk,
    card_orderedSetPartition_length_eq s k, ← mul_assoc] at hsplit
  omega

end Extensions

end Combinatorics.OrderedSetPartition

section OrderedSetPartitionBridges

open Combinatorics

namespace Nat

/-- For all `1 ≤ n` and `1 ≤ k`,
`n * (k - 1).factorial * (n - 1).stirlingSecond (k - 1) ≤ k.factorial * n.stirlingSecond k`. -/
theorem mul_factorial_mul_stirlingSecond_pred_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n * (k - 1).factorial * (n - 1).stirlingSecond (k - 1) ≤
      k.factorial * n.stirlingSecond k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let u : Finset (Fin (m + 1)) := Finset.univ
  have hu : #u = m + 1 := by simp [u]
  have hle :
      #{P : OrderedSetPartition u | P.length = k ∧ ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} ≤
        #{P : OrderedSetPartition u | P.length = k} :=
    Finset.card_le_card fun _ hP ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.1
  rw [OrderedSetPartition.card_filter_length_eq_and_head_card_eq_one u hk,
    OrderedSetPartition.card_orderedSetPartition_length_eq, hu, ← mul_assoc] at hle
  exact hle

/-- For all `1 ≤ n` and `1 ≤ k`,
`n * (n - 1).stirlingSecond (k - 1) ≤ k * n.stirlingSecond k`. -/
theorem mul_stirlingSecond_pred_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n * (n - 1).stirlingSecond (k - 1) ≤ k * n.stirlingSecond k := by
  have h := mul_factorial_mul_stirlingSecond_pred_le hn hk
  have hfac : k.factorial = k * (k - 1).factorial := by
    cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (k - 1))
  calc
    (k - 1).factorial * (n * (n - 1).stirlingSecond (k - 1))
        = n * (k - 1).factorial * (n - 1).stirlingSecond (k - 1) := by ring
    _ ≤ k.factorial * n.stirlingSecond k := h
    _ = (k - 1).factorial * (k * n.stirlingSecond k) := by rw [hfac]; ring

/-- For all `1 ≤ n`, `n * Nat.orderedBell (n - 1) ≤ Nat.orderedBell n`. -/
theorem mul_orderedBell_pred_le {n : ℕ} (hn : 1 ≤ n) :
    n * Nat.orderedBell (n - 1) ≤ Nat.orderedBell n := by
  let u : Finset (Fin n) := Finset.univ
  have hu : #u = n := by simp [u]
  have hle :
      #{P : OrderedSetPartition u | ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} ≤
        Fintype.card (OrderedSetPartition u) := Finset.card_le_univ _
  rw [OrderedSetPartition.card_filter_head_card_eq_one (hu.symm ▸ hn),
    OrderedSetPartition.card_orderedSetPartition, hu] at hle
  exact hle

/-- Strict inequality `n * Nat.orderedBell (n - 1) < Nat.orderedBell n` for all `2 ≤ n`. -/
theorem mul_orderedBell_pred_lt {n : ℕ} (hn : 2 ≤ n) :
    n * Nat.orderedBell (n - 1) < Nat.orderedBell n := by
  let u : Finset (Fin n) := Finset.univ
  have hu : #u = n := by simp [u]
  have hne : u.Nonempty := Finset.card_pos.1 (by omega)
  let P0 : OrderedSetPartition u :=
    { blocks := [u]
      nonempty_mem := fun _ h ↦ (List.mem_singleton.1 h).symm ▸ hne
      pairwise_disjoint := List.pairwise_singleton _ _
      foldr_union_eq := by simp }
  have hmem : P0 ∈
      ({P : OrderedSetPartition u | ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)} : Finset _) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P0, List.head_cons, hu]
    exact fun _ ↦ hn
  have hpos : 0 < #{P : OrderedSetPartition u | ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)} :=
    Finset.card_pos.2 ⟨P0, hmem⟩
  rw [OrderedSetPartition.card_filter_one_lt_head_card (by omega), hu] at hpos
  omega

end Nat

namespace OrderedTuplePartition

private lemma sum_card_filter_fibVec (n k : ℕ) (p : (Fin k → ℕ) → Prop) [DecidablePred p] :
    ∑ w ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun w ↦ ∑ i, w i = n ∧ p w),
        Fintype.card (PaperLib.OrderedTuplePartition n k w) =
      #{f : Fin n → Fin k | Function.Surjective f ∧ p (fun i ↦ #{j : Fin n | f j = i})} := by
  let fib : (Fin n → Fin k) → Fin k → ℕ := fun f i ↦ #{j : Fin n | f j = i}
  let S : Finset (Fin n → Fin k) := {f | Function.Surjective f ∧ p (fib f)}
  let W : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun w ↦ ∑ i, w i = n ∧ p w
  have hmaps : ∀ f ∈ S, fib f ∈ W := fun f hf ↦ by
    obtain ⟨hf_surj, hp⟩ := (Finset.mem_filter.1 hf).2
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_, hp⟩
    · obtain ⟨j, rfl⟩ := hf_surj i; exact Finset.card_pos.2 ⟨j, by simp⟩
    · exact (Finset.card_le_univ _).trans_eq (by simp)
    · simpa [fib] using (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin k)))
        (f := f) (fun _ _ ↦ Finset.mem_univ _)).symm
  symm; rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨hw_bd, _, hpw⟩ := Finset.mem_filter.1 hw
  have hw_pos : ∀ i : Fin k, 1 ≤ w i :=
    fun i ↦ (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hw_bd i)).1
  have hfeq : (S.filter fun f ↦ fib f = w) =
      Finset.univ.filter (fun f : Fin n → Fin k ↦ ∀ i, #{j : Fin n | f j = i} = w i) := by
    ext f; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, fib]
    refine ⟨fun ⟨_, hfw⟩ ↦ hfw, fun hfw ↦ ⟨⟨fun i ↦ ?_, ?_⟩, hfw⟩⟩
    · obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one (hfw i ▸ hw_pos i))
      exact ⟨j, (Finset.mem_filter.1 hj).2⟩
    · rwa [show (fun i ↦ #{j : Fin n | f j = i}) = w from funext hfw]
  rw [hfeq, ← Fintype.card_subtype,
    ← Fintype.card_congr (PaperLib.OrderedTuplePartition.equivColorWord n k w)]

/-- Summing `Fintype.card (PaperLib.OrderedTuplePartition n k w)` over all positive part-size
vectors `w : Fin k → ℕ` summing to `n` recovers `k.factorial * n.stirlingSecond k`. -/
theorem sum_card_orderedTuplePartition_eq_factorial_mul_stirlingSecond (n k : ℕ) :
    ∑ w ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun w ↦ ∑ i, w i = n),
        Fintype.card (PaperLib.OrderedTuplePartition n k w) =
      k.factorial * n.stirlingSecond k := by
  have h := sum_card_filter_fibVec n k (fun _ ↦ True)
  simp only [and_true] at h
  rw [h]; simpa using (Finset.card_filter_surjective (α := Fin n) (β := Fin k))

/-- For `1 ≤ n`, summing `Fintype.card (PaperLib.OrderedTuplePartition n (k + 1) w)` over positive
part-size vectors `w : Fin (k + 1) → ℕ` summing to `n` with `w 0 ≠ 1` equals
`(k + 1).factorial * n.stirlingSecond (k + 1) - n * k.factorial * (n - 1).stirlingSecond k`. -/
theorem sum_card_orderedTuplePartition_first_ne_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ w ∈ (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 n).filter
        (fun w ↦ ∑ i, w i = n ∧ w 0 ≠ 1),
        Fintype.card (PaperLib.OrderedTuplePartition n (k + 1) w) =
      (k + 1).factorial * n.stirlingSecond (k + 1) -
        n * k.factorial * (n - 1).stirlingSecond k := by
  rw [sum_card_filter_fibVec n (k + 1) (fun w ↦ w 0 ≠ 1)]
  let u : Finset (Fin n) := Finset.univ
  have hu : #u = n := by simp [u]
  have htarget := OrderedSetPartition.card_filter_length_eq_and_one_lt_head_card
    (s := u) (k := k + 1) (hu.symm ▸ hn) (Nat.succ_pos k)
  rw [hu, Nat.add_sub_cancel] at htarget
  rw [← htarget]
  have hsub_surj : ∀ {f : Fin n → Fin (k + 1)}, Function.Surjective f →
      Function.Surjective (fun x : u ↦ f x.1) :=
    fun hf i ↦ let ⟨j, hj⟩ := hf i; ⟨⟨j, Finset.mem_univ j⟩, hj⟩
  have hhead_ofSurj : ∀ (g : u → Fin (k + 1)) (hg : Function.Surjective g)
      (hne : (OrderedSetPartition.ofSurjective g hg).blocks ≠ []),
      (OrderedSetPartition.ofSurjective g hg).blocks.head hne =
        Finset.univ.filter (fun j : Fin n ↦ g ⟨j, Finset.mem_univ j⟩ = 0) := fun g hg _ ↦ by
    ext j
    simp only [OrderedSetPartition.ofSurjective_def, List.head_ofFn, Finset.mem_map,
      Finset.mem_filter, Finset.mem_attach, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨⟨x, _⟩, hx, hval⟩ ↦ hval ▸ hx, fun hj ↦ ⟨⟨j, Finset.mem_univ j⟩, hj, rfl⟩⟩
  refine Finset.card_bij
    (fun f hf ↦ OrderedSetPartition.ofSurjective (fun x : u ↦ f x.1)
      (hsub_surj (Finset.mem_filter.1 hf).2.1)) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf_surj, hf0⟩ := (Finset.mem_filter.1 hf).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
      OrderedSetPartition.length_ofSurjective _ _, fun hne ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := hf_surj 0
    have hpos : 0 < #{j : Fin n | f j = 0} := Finset.card_pos.2 ⟨j₀, by simp [hj₀]⟩
    rw [hhead_ofSurj _ _ hne]; dsimp only at hf0 ⊢; omega
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hsub : (⟨fun x : u ↦ f₁ x.1, hsub_surj (Finset.mem_filter.1 hf₁).2.1⟩ :
        {g : u → Fin (k + 1) // Function.Surjective g}) =
      ⟨fun x : u ↦ f₂ x.1, hsub_surj (Finset.mem_filter.1 hf₂).2.1⟩ :=
      (OrderedSetPartition.equivSurjective u (k + 1)).symm.injective (Subtype.ext hEq)
    funext j
    exact congrFun (congrArg Subtype.val hsub) ⟨j, Finset.mem_univ j⟩
  · intro P hP
    obtain ⟨hlen, hhead⟩ := (Finset.mem_filter.1 hP).2
    let g := OrderedSetPartition.equivSurjective u (k + 1) ⟨P, hlen⟩
    let f : Fin n → Fin (k + 1) := fun j ↦ g.1 ⟨j, Finset.mem_univ j⟩
    have hf_surj : Function.Surjective f := fun i ↦ let ⟨x, hx⟩ := g.2 i; ⟨x.1, hx⟩
    refine ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf_surj, ?_⟩, ?_⟩
    · have hP_blocks : (OrderedSetPartition.ofSurjective g.1 g.2).blocks = P.blocks :=
        congrArg OrderedSetPartition.blocks (congrArg Subtype.val
          ((OrderedSetPartition.equivSurjective u (k + 1)).symm_apply_apply ⟨P, hlen⟩))
      have hne : P.blocks ≠ [] := P.blocks_ne_nil_of_nonempty (Finset.card_pos.1 (hu.symm ▸ hn))
      have hgt : 1 < #(P.blocks.head hne) := hhead hne
      have hhead_eq : ∀ {L₁ L₂ : List (Finset (Fin n))} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
          (h₂ : L₂ ≠ []), L₁.head h₁ = L₂.head h₂ := by rintro _ _ rfl _ _; rfl
      have hcard0 : #{j : Fin n | f j = 0} = #(P.blocks.head hne) := by
        rw [← hhead_ofSurj g.1 g.2 (hP_blocks.symm ▸ hne),
          hhead_eq hP_blocks (hP_blocks.symm ▸ hne) hne]
      exact (hcard0 ▸ hgt).ne'
    · exact congrArg Subtype.val
        ((OrderedSetPartition.equivSurjective u (k + 1)).symm_apply_apply ⟨P, hlen⟩)

end OrderedTuplePartition

end OrderedSetPartitionBridges

/-! ### 2. Frobenius's Eulerian–Stirling identity and ordered Bell–Eulerian reductions -/

namespace Polynomial

open scoped Polynomial

section Frobenius

variable (R : Type*) [CommRing R]

private lemma frobenius_diff_step {n k : ℕ} (hk : k ≤ n) :
    (1 + C (n : R) * X) * (X - 1) ^ k + X * (1 - X) * derivative ((X - 1 : R[X]) ^ k) =
      C ((n - k : ℕ) : R) * (X - 1) ^ (k + 1) + C ((n - k + 1 : ℕ) : R) * (X - 1) ^ k := by
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, derivative_one, mul_zero, add_zero, Nat.sub_zero,
      Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  | succ d =>
    have hderiv : derivative ((X - 1 : R[X]) ^ (d + 1)) = C ((d + 1 : ℕ) : R) * (X - 1) ^ d := by
      rw [derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
        Nat.add_sub_cancel, C_eq_natCast]
    have hsub1 : ((n - (d + 1) : ℕ) : R) = (n : R) - ((d : R) + 1) := by
      rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hsub2 : ((n - (d + 1) + 1 : ℕ) : R) = (n : R) - (d : R) := by
      rw [show n - (d + 1) + 1 = n - d by omega, Nat.cast_sub (by omega : d ≤ n)]
    rw [hderiv, hsub1, hsub2]
    simp only [Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one, map_natCast]; ring

/-- **Frobenius's Eulerian–Stirling polynomial identity**: over any commutative ring `R`, for every
`1 ≤ n`,
$$
  p_n(X) = \sum_{m=1}^{n} m!\, \genfrac{\{}{\}}{0pt}{}{n}{m}\, (X - 1)^{n - m}.
$$ -/
theorem hirzebruchEulerianPoly_eq_sum_stirlingSecond {n : ℕ} (hn : 1 ≤ n) :
    hirzebruchEulerianPoly R n =
      ∑ m ∈ Finset.Icc 1 n,
        C ((m.factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction d with
  | zero =>
    rw [Nat.zero_add, hirzebruchEulerianPoly_one, show Finset.Icc 1 1 = ({1} : Finset ℕ) from rfl,
      Finset.sum_singleton]
    simp [Nat.stirlingSecond_self]
  | succ d ih =>
    set n := d + 1
    rw [hirzebruchEulerianPoly_succ R (Nat.succ_pos d), ih, derivative_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ m ∈ Finset.Icc 1 n,
        (1 + C (n : R) * X) *
            (C ((m.factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m)) +
          X * (1 - X) *
            derivative (C ((m.factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m)) =
        C ((m * (m.factorial * n.stirlingSecond m) : ℕ) : R) * (X - 1) ^ (n + 1 - m) +
          C (((m + 1).factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m) := by
      intro m hm; obtain ⟨_, hmn⟩ := Finset.mem_Icc.1 hm
      have hstep := frobenius_diff_step R (Nat.sub_le n m)
      rw [show n - (n - m) = m by omega, show n - m + 1 = n + 1 - m by omega] at hstep
      rw [derivative_C_mul, show
        (1 + C (n : R) * X) *
            (C ((m.factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m)) +
          X * (1 - X) *
            (C ((m.factorial * n.stirlingSecond m : ℕ) : R) * derivative ((X - 1) ^ (n - m))) =
        C ((m.factorial * n.stirlingSecond m : ℕ) : R) *
          ((1 + C (n : R) * X) * (X - 1) ^ (n - m) + X * (1 - X) * derivative ((X - 1) ^ (n - m)))
        by ring, hstep, Nat.factorial_succ]
      simp only [Nat.cast_mul, map_mul]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 :
        ∑ m ∈ Finset.Icc 1 n,
            C ((m * (m.factorial * n.stirlingSecond m) : ℕ) : R) * (X - 1) ^ (n + 1 - m) =
          ∑ m ∈ Finset.Icc 1 (n + 1),
            C ((m * (m.factorial * n.stirlingSecond m) : ℕ) : R) * (X - 1) ^ (n + 1 - m) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ n)) fun m hm hnot ↦ ?_
      have hmn1 : m = n + 1 := by simp only [Finset.mem_Icc, not_and] at hm hnot; omega
      subst hmn1; rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    have hsum2 :
        ∑ m ∈ Finset.Icc 1 n,
            C (((m + 1).factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m) =
          ∑ m ∈ Finset.Icc 1 (n + 1),
            C ((m.factorial * n.stirlingSecond (m - 1) : ℕ) : R) * (X - 1) ^ (n + 1 - m) := by
      rw [show ∑ m ∈ Finset.Icc 1 n,
            C (((m + 1).factorial * n.stirlingSecond m : ℕ) : R) * (X - 1) ^ (n - m) =
          ∑ m ∈ Finset.Icc 2 (n + 1),
            C ((m.factorial * n.stirlingSecond (m - 1) : ℕ) : R) * (X - 1) ^ (n + 1 - m) from
        Finset.sum_nbij' (· + 1) (· - 1)
          (fun m hm ↦ by
            obtain ⟨_, _⟩ := Finset.mem_Icc.1 hm; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          (fun m hm ↦ by
            obtain ⟨_, _⟩ := Finset.mem_Icc.1 hm; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          (fun _ _ ↦ by omega)
          (fun m hm ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.1 hm; omega)
          (fun _ _ ↦ by simp [Nat.succ_sub_succ_eq_sub])]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun m hm hnot ↦ ?_
      have hm1 : m = 1 := by simp only [Finset.mem_Icc, not_and] at hm hnot; omega
      subst hm1; simp [n, Nat.stirlingSecond_succ_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hm).1
    have hnat :
        (k + 1) * ((k + 1).factorial * (d + 1).stirlingSecond (k + 1)) +
          (k + 1).factorial * (d + 1).stirlingSecond k =
        (k + 1).factorial * (d + 2).stirlingSecond (k + 1) := by
      rw [Nat.stirlingSecond_succ_succ (d + 1) k]; ring
    simp only [n, Nat.add_sub_cancel, ← add_mul, ← map_add, ← Nat.cast_add, hnat]

end Frobenius

end Polynomial

namespace Nat

/-- **Ordered Bell–Eulerian identity**: for every `1 ≤ n`,
$$
  \mathrm{orderedBell}(n) = \sum_{k=0}^{n-1} 2^k\, E(n, k).
$$ -/
theorem orderedBell_eq_sum_two_pow_mul_eulerianNumber {n : ℕ} (hn : 1 ≤ n) :
    Nat.orderedBell n = ∑ k ∈ Finset.range n, 2 ^ k * n.eulerianNumber k := by
  have heval := congrArg (Polynomial.eval (2 : ℤ))
    (Polynomial.hirzebruchEulerianPoly_eq_sum_stirlingSecond ℤ hn)
  have hlhs : (Polynomial.hirzebruchEulerianPoly ℤ n).eval 2 =
      ((∑ k ∈ Finset.range n, 2 ^ k * n.eulerianNumber k : ℕ) : ℤ) := by
    rw [Polynomial.hirzebruchEulerianPoly_def, Polynomial.eval_finsetSum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hrhs :
      (∑ m ∈ Finset.Icc 1 n,
        Polynomial.C ((m.factorial * n.stirlingSecond m : ℕ) : ℤ) *
          (Polynomial.X - 1) ^ (n - m)).eval 2 =
        (Nat.orderedBell n : ℤ) := by
    rw [Polynomial.eval_finsetSum, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
    have hsimp :
        ∑ m ∈ Finset.Icc 1 n,
            (Polynomial.C ((m.factorial * n.stirlingSecond m : ℕ) : ℤ) *
              (Polynomial.X - 1) ^ (n - m)).eval 2 =
          ∑ m ∈ Finset.Icc 1 n, ((m.factorial * n.stirlingSecond m : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun m _ ↦ by simp [show (2 : ℤ) - 1 = 1 by norm_num]
    rw [hsimp, Nat.cast_sum]
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega))
      fun m hm hnot ↦ ?_
    have hm0 : m = 0 := by simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hm hnot; omega
    subst hm0; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Nat.stirlingSecond_succ_zero]
  rw [hlhs, hrhs] at heval
  exact Int.ofNat.inj heval.symm

/-- Sharpness witness for `Nat.orderedBell_eq_sum_two_pow_mul_eulerianNumber` at `n = 0`:
`Nat.orderedBell 0 = 1`, whereas the empty Eulerian sum is `0`. -/
theorem orderedBell_zero_ne_sum_two_pow_mul_eulerianNumber :
    Nat.orderedBell 0 ≠ ∑ k ∈ Finset.range 0, 2 ^ k * (0 : ℕ).eulerianNumber k := by simp

private lemma eval_two_hirzebruchEulerianPoly_int {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.hirzebruchEulerianPoly ℤ m).eval 2 = (Nat.orderedBell m : ℤ) := by
  rw [Polynomial.hirzebruchEulerianPoly_def, Polynomial.eval_finsetSum,
    orderedBell_eq_sum_two_pow_mul_eulerianNumber hm, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- **Threshold Eulerian reduction for ordered Bell numbers**: for every `2 ≤ n`,
$$
  2 \bigl(\mathrm{orderedBell}(n) - n\, \mathrm{orderedBell}(n - 1)\bigr)
  = \sum_{k=1}^{n-1} 2^k (n - k)\, E(n - 1, k - 1).
$$ -/
theorem two_mul_orderedBell_sub_eq_sum_eulerianNumber {n : ℕ} (hn : 2 ≤ n) :
    2 * (Nat.orderedBell n - n * Nat.orderedBell (n - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ k * (n - k) * (n - 1).eulerianNumber (k - 1) := by
  set m := n - 1
  have hm : 1 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  have hrec := congrArg (Polynomial.eval (2 : ℤ)) (Polynomial.hirzebruchEulerianPoly_succ ℤ hm)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub, eval_two_hirzebruchEulerianPoly_int hm,
    eval_two_hirzebruchEulerianPoly_int (Nat.succ_pos m)] at hrec
  have hderiv :
      2 * (Polynomial.derivative (Polynomial.hirzebruchEulerianPoly ℤ m)).eval 2 =
        ∑ j ∈ Finset.range m, (j : ℤ) * 2 ^ j * (m.eulerianNumber j : ℤ) := by
    rw [Polynomial.hirzebruchEulerianPoly_def, Polynomial.derivative_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ d =>
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        pow_succ]; ring
  have hsum_m : (Nat.orderedBell m : ℤ) =
      ∑ j ∈ Finset.range m, 2 ^ j * (m.eulerianNumber j : ℤ) := by
    rw [orderedBell_eq_sum_two_pow_mul_eulerianNumber hm]; push_cast; rfl
  have hrhs_diff :
      2 * ((m : ℤ) * (Nat.orderedBell m : ℤ) -
          2 * (Polynomial.derivative (Polynomial.hirzebruchEulerianPoly ℤ m)).eval 2) =
        ∑ k ∈ Finset.Icc 1 m,
          2 ^ k * ((m + 1 - k : ℕ) : ℤ) * (m.eulerianNumber (k - 1) : ℤ) := by
    rw [hderiv, hsum_m, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nbij' (· + 1) (· - 1)
      (fun j hj ↦ by have := Finset.mem_range.1 hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (fun k hk ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk; exact Finset.mem_range.2 (by omega))
      (fun _ _ ↦ by omega) (fun k hk ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk; omega) ?_
    intro j hj
    have hjm : j < m := Finset.mem_range.1 hj
    rw [Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_sub hjm.le, pow_succ]; ring
  have hdiff :
      2 * ((Nat.orderedBell (m + 1) : ℤ) - (m + 1 : ℤ) * (Nat.orderedBell m : ℤ)) =
        ∑ k ∈ Finset.Icc 1 m,
          2 ^ k * ((m + 1 - k : ℕ) : ℤ) * (m.eulerianNumber (k - 1) : ℤ) := by linarith
  have hle : (m + 1) * Nat.orderedBell m ≤ Nat.orderedBell (m + 1) :=
    mul_orderedBell_pred_le (Nat.succ_pos m)
  have hlhs_cast :
      ((2 * (Nat.orderedBell n - n * Nat.orderedBell (n - 1)) : ℕ) : ℤ) =
        2 * ((Nat.orderedBell (m + 1) : ℤ) - (m + 1 : ℤ) * (Nat.orderedBell m : ℤ)) := by
    rw [hnm, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub hle]; push_cast; rfl
  have hrhs_cast :
      ((∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ k * (n - k) * (n - 1).eulerianNumber (k - 1) : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc 1 m,
          2 ^ k * ((m + 1 - k : ℕ) : ℤ) * (m.eulerianNumber (k - 1) : ℤ) := by
    rw [hnm, Nat.add_sub_cancel]; push_cast; rfl
  exact Int.ofNat.inj (hlhs_cast.trans (hdiff.trans hrhs_cast.symm))

end Nat

/-! ### 3. Odd-signed cycles of signed permutations and double-odd falling Pochhammer polynomials -/

namespace SignedPerm

/-- The number of orbits of `σ.perm` on `Fin k` on which the number of negative coordinates
`#{j ∈ O | σ.sign j = true}` is odd. -/
def oddCycleCount {k : ℕ} (σ : SignedPerm k) : ℕ :=
  #((Finset.univ.image fun i : Fin k ↦ Finset.orbitFinset {σ.perm} i).filter
    fun O ↦ Odd #{j ∈ O | σ.sign j = true})

/-- Definitional expansion of `SignedPerm.oddCycleCount`. -/
theorem oddCycleCount_def {k : ℕ} (σ : SignedPerm k) :
    σ.oddCycleCount =
      #((Finset.univ.image fun i : Fin k ↦ Finset.orbitFinset {σ.perm} i).filter
        fun O ↦ Odd #{j ∈ O | σ.sign j = true}) := rfl

/-- The identity signed permutation `1` has zero odd-signed cycles. -/
@[simp, grind =]
theorem oddCycleCount_one (k : ℕ) : (1 : SignedPerm k).oddCycleCount = 0 := by
  rw [oddCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro O _; simp

private def orbitFinsets {k : ℕ} (π : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image fun i : Fin k ↦ Finset.orbitFinset {π} i

private lemma orbitFinset_eq_iff {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    Finset.orbitFinset {π} i = Finset.orbitFinset {π} j ↔ π.SameCycle i j := by
  refine ⟨fun h ↦ Equiv.Perm.mem_orbitFinset_singleton_iff_sameCycle.1
      (h ▸ Finset.mem_orbitFinset_self {π} j), fun hij ↦ ?_⟩
  ext x; simp only [Equiv.Perm.mem_orbitFinset_singleton_iff_sameCycle]
  exact ⟨hij.symm.trans, hij.trans⟩

private lemma orbitFinset_eq_of_mem {k : ℕ} {π : Equiv.Perm (Fin k)} {O : Finset (Fin k)}
    (hO : O ∈ orbitFinsets π) {x : Fin k} (hx : x ∈ O) :
    Finset.orbitFinset {π} x = O := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hO
  exact ((orbitFinset_eq_iff π i x).2
    (Equiv.Perm.mem_orbitFinset_singleton_iff_sameCycle.1 hx)).symm

private lemma card_orbitFinsets {k : ℕ} (π : Equiv.Perm (Fin k)) :
    #(orbitFinsets π) = TauCeti.orbitCount π := by
  classical
  let f : Quotient (Equiv.Perm.SameCycle.setoid π) → ↥(orbitFinsets π) :=
    Quotient.lift
      (fun i ↦ ⟨Finset.orbitFinset {π} i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      fun i j hij ↦ Subtype.ext ((orbitFinset_eq_iff π i j).2 hij)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ hEq ↦ Quotient.inductionOn₂ q₁ q₂
      (fun i j hij ↦ Quotient.sound
        ((orbitFinset_eq_iff π i j).1 (congrArg Subtype.val hij))) hEq, ?_⟩
    rintro ⟨_, hO⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hO
    exact ⟨Quotient.mk _ i, rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.ofBijective f hf_bij), Fintype.card_coe]

private lemma pairwiseDisjoint_orbitFinsets {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Set.PairwiseDisjoint (orbitFinsets π : Set (Finset (Fin k))) id :=
  fun _ hO₁ _ hO₂ hne ↦ Finset.disjoint_left.2 fun _ hx₁ hx₂ ↦ hne <| by
    rw [← orbitFinset_eq_of_mem (Finset.mem_coe.1 hO₁) hx₁,
      ← orbitFinset_eq_of_mem (Finset.mem_coe.1 hO₂) hx₂]

private lemma sum_card_orbitFinsets {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ∑ O ∈ orbitFinsets π, #O = k := by
  have hunion : (orbitFinsets π).biUnion id = Finset.univ := by
    ext x
    simp only [orbitFinsets, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      id_eq, iff_true]
    exact ⟨Finset.orbitFinset {π} x, ⟨x, rfl⟩, Finset.mem_orbitFinset_self {π} x⟩
  have hcard := congrArg Finset.card hunion
  rwa [Finset.card_biUnion (pairwiseDisjoint_orbitFinsets π), Finset.card_univ,
    Fintype.card_fin] at hcard

private lemma pos_card_of_mem_orbitFinsets {k : ℕ} {π : Equiv.Perm (Fin k)} {O : Finset (Fin k)}
    (hO : O ∈ orbitFinsets π) : 0 < #O := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hO
  exact Finset.card_pos.2 ⟨i, Finset.mem_orbitFinset_self {π} i⟩

/-- For every signed permutation `σ : SignedPerm k`,
`σ.oddCycleCount ≤ TauCeti.orbitCount σ.perm`. -/
theorem oddCycleCount_le_orbitCount {k : ℕ} (σ : SignedPerm k) :
    σ.oddCycleCount ≤ TauCeti.orbitCount σ.perm := by
  rw [oddCycleCount_def, ← card_orbitFinsets]; exact Finset.card_filter_le _ _

/-- For every signed permutation `σ : SignedPerm k`, `σ.oddCycleCount ≤ k`. -/
theorem oddCycleCount_le {k : ℕ} (σ : SignedPerm k) : σ.oddCycleCount ≤ k :=
  (σ.oddCycleCount_le_orbitCount).trans ((σ.perm.orbitCount_le_card).trans_eq (Nat.card_fin k))

private def signOrbitEquiv {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (Fin k → Bool) ≃ ∀ O : ↥(orbitFinsets π), (O.1 → Bool) where
  toFun s O x := s x.1
  invFun g x :=
    g ⟨Finset.orbitFinset {π} x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      ⟨x, Finset.mem_orbitFinset_self {π} x⟩
  left_inv _ := funext fun _ ↦ rfl
  right_inv g := funext fun ⟨O, hO⟩ ↦ funext fun ⟨x, hx⟩ ↦ by
    cases orbitFinset_eq_of_mem hO hx; rfl

private lemma card_bool_fun_odd_eq {β : Type*} [Fintype β] [DecidableEq β] (hβ : Nonempty β) :
    #{t : β → Bool | Odd #{x : β | t x = true}} = 2 ^ (Fintype.card β - 1) := by
  let _ : Nonempty β := hβ; obtain ⟨x₀⟩ := hβ
  let flip : (β → Bool) → (β → Bool) := fun t ↦ Function.update t x₀ (!t x₀)
  have hflip_inv : ∀ t, flip (flip t) = t := fun t ↦ funext fun x ↦ by
    by_cases hx : x = x₀ <;> simp [flip, hx]
  have hodd_iff : ∀ t : β → Bool,
      Odd #{x : β | flip t x = true} ↔ ¬ Odd #{x : β | t x = true} := fun t ↦ by
    have herase : ({x : β | flip t x = true} : Finset β).erase x₀ =
        ({x : β | t x = true} : Finset β).erase x₀ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, by simpa [flip, hne] using h⟩,
        fun ⟨hne, h⟩ ↦ ⟨hne, by simpa [flip, hne] using h⟩⟩
    cases ht0 : t x₀
    · have h1 := Finset.card_erase_add_one
        (show x₀ ∈ ({x : β | flip t x = true} : Finset β) by simp [flip, ht0])
      rw [herase, Finset.erase_eq_of_notMem (by simp [ht0])] at h1
      rw [show #{x : β | flip t x = true} = #{x : β | t x = true} + 1 by omega, Nat.odd_add_one]
    · have h1 := Finset.card_erase_add_one
        (show x₀ ∈ ({x : β | t x = true} : Finset β) by simp [ht0])
      rw [← herase, Finset.erase_eq_of_notMem (by simp [flip, ht0])] at h1
      rw [show #{x : β | t x = true} = #{x : β | flip t x = true} + 1 by omega, Nat.odd_add_one,
        Classical.not_not]
  have hbij : #{t : β → Bool | Odd #{x : β | t x = true}} =
      #{t : β → Bool | ¬ Odd #{x : β | t x = true}} :=
    Finset.card_bij (fun t _ ↦ flip t)
      (fun t ht ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun h ↦ ((hodd_iff t).1 h) (Finset.mem_filter.1 ht).2⟩)
      (fun t₁ _ t₂ _ hEq ↦ by rw [← hflip_inv t₁, hEq, hflip_inv])
      (fun t ht ↦ ⟨flip t, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hodd_iff t).2 (Finset.mem_filter.1 ht).2⟩, hflip_inv t⟩)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (β → Bool))) (p := fun t : β → Bool ↦ Odd #{x : β | t x = true})
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at htot
  have hpos : 1 ≤ Fintype.card β := Fintype.card_pos
  have hpow : 2 ^ Fintype.card β = 2 * 2 ^ (Fintype.card β - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  omega

private lemma sum_sign_orbit_ite {β : Type*} [Fintype β] [DecidableEq β] (hβ : Nonempty β) :
    ∑ t : β → Bool,
        (if Odd #{x : β | t x = true} then (Polynomial.X : Polynomial ℤ) else 1) =
      Polynomial.C ((2 : ℤ) ^ (Fintype.card β - 1)) * (Polynomial.X + 1) := by
  let _ : Nonempty β := hβ
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (β → Bool))) (p := fun t : β → Bool ↦ Odd #{x : β | t x = true})
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at htot
  have hodd := card_bool_fun_odd_eq hβ
  have hpos : 1 ≤ Fintype.card β := Fintype.card_pos
  have hpow : 2 ^ Fintype.card β = 2 * 2 ^ (Fintype.card β - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have heven : #{t : β → Bool | ¬ Odd #{x : β | t x = true}} = 2 ^ (Fintype.card β - 1) := by omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hodd, heven]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, map_pow, map_ofNat]; ring

private lemma sum_sign_fiber_oddCycleCount {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ∑ s : Fin k → Bool, (Polynomial.X : Polynomial ℤ) ^ (⟨π, s⟩ : SignedPerm k).oddCycleCount =
      Polynomial.C ((2 : ℤ) ^ (k - TauCeti.orbitCount π)) *
        (Polynomial.X + 1) ^ TauCeti.orbitCount π := by
  have hrew : ∀ s : Fin k → Bool,
      (Polynomial.X : Polynomial ℤ) ^ (⟨π, s⟩ : SignedPerm k).oddCycleCount =
        ∏ O : ↥(orbitFinsets π),
          (if Odd #{x : O.1 | signOrbitEquiv π s O x = true}
            then (Polynomial.X : Polynomial ℤ) else 1) := fun s ↦ by
    have hcard_sub : ∀ O : ↥(orbitFinsets π),
        #{x : O.1 | signOrbitEquiv π s O x = true} = #{j ∈ O.1 | s j = true} := fun O ↦
      Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_filter.2 ⟨x.2, (Finset.mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩, rfl⟩)
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; rw [oddCycleCount_def]
    change #((orbitFinsets π).filter fun O ↦ Odd #{j ∈ O | s j = true}) = _
    exact Finset.card_bij (fun O hO ↦ ⟨O, (Finset.mem_filter.1 hO).1⟩)
      (fun O hO ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [hcard_sub]; exact (Finset.mem_filter.1 hO).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun O hO ↦ ⟨O.1, Finset.mem_filter.2 ⟨O.2, by
        rw [← hcard_sub]; exact (Finset.mem_filter.1 hO).2⟩, rfl⟩)
  simp_rw [hrew]; rw [← (signOrbitEquiv π).symm.sum_comp]
  simp_rw [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (f := fun (O : ↥(orbitFinsets π)) (t : O.1 → Bool) ↦
    if Odd #{x : O.1 | t x = true} then (Polynomial.X : Polynomial ℤ) else 1)]
  have hterm : ∀ O : ↥(orbitFinsets π),
      (∑ t : O.1 → Bool,
          if Odd #{x : O.1 | t x = true} then (Polynomial.X : Polynomial ℤ) else 1) =
        Polynomial.C ((2 : ℤ) ^ (#O.1 - 1)) * (Polynomial.X + 1) := fun O ↦ by
    have hne : Nonempty O.1 := (Finset.card_pos.1 (pos_card_of_mem_orbitFinsets O.2)).coe_sort
    simpa [Fintype.card_coe] using sum_sign_orbit_ite hne
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    card_orbitFinsets]
  congr 1
  rw [Finset.prod_coe_sort (orbitFinsets π) (fun O ↦ Polynomial.C ((2 : ℤ) ^ (#O - 1))),
    ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]; congr 2
  have hadd : (∑ O ∈ orbitFinsets π, (#O - 1)) + #(orbitFinsets π) = ∑ O ∈ orbitFinsets π, #O := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun O hO ↦ Nat.sub_add_cancel (pos_card_of_mem_orbitFinsets hO)
  rw [sum_card_orbitFinsets, card_orbitFinsets] at hadd; omega

private lemma two_pow_mul_ascPochhammer_comp_rat (k : ℕ) :
    (2 : Polynomial ℚ) ^ k *
        (ascPochhammer ℚ k).comp (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1)) =
      ∏ i ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (2 * (i : ℚ) - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [pow_succ, ascPochhammer_succ_right, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.natCast_comp, hIcc, Finset.prod_insert (by simp)]
    calc
      (2 : Polynomial ℚ) ^ k * 2 *
          ((ascPochhammer ℚ k).comp (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1)) *
            (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1) + (k : Polynomial ℚ)))
        = ((2 : Polynomial ℚ) ^ k *
            (ascPochhammer ℚ k).comp (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1))) *
          (2 * (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1) + Polynomial.C (k : ℚ))) := by
            rw [Polynomial.C_eq_natCast]; ring
      _ = (∏ i ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (2 * (i : ℚ) - 1))) *
            (Polynomial.X + Polynomial.C (2 * ((k + 1 : ℕ) : ℚ) - 1)) := by
            rw [ih]; congr 1
            ext n; rcases n with _ | _ | n <;> simp [Polynomial.coeff_X] <;> ring
      _ = (Polynomial.X + Polynomial.C (2 * ((k + 1 : ℕ) : ℚ) - 1)) *
            ∏ i ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (2 * (i : ℚ) - 1)) := mul_comm _ _

/-- **Odd-cycle generating polynomial of the hyperoctahedral group $B_k$**:
$$
  \sum_{\sigma \in B_k} X^{\mathrm{oddCycleCount}(\sigma)} = \prod_{i=1}^{k} (X + 2i - 1)
  \in \mathbb{Z}[X].
$$ -/
theorem sum_X_pow_oddCycleCount (k : ℕ) :
    ∑ σ : SignedPerm k, (Polynomial.X : Polynomial ℤ) ^ σ.oddCycleCount =
      ∏ i ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (2 * (i : ℤ) - 1)) := by
  have hprod :
      ∑ σ : SignedPerm k, (Polynomial.X : Polynomial ℤ) ^ σ.oddCycleCount =
        ∑ π : Equiv.Perm (Fin k),
          Polynomial.C ((2 : ℤ) ^ (k - TauCeti.orbitCount π)) *
            (Polynomial.X + 1) ^ TauCeti.orbitCount π := by
    rw [← (equivProd k).symm.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun π _ ↦ sum_sign_fiber_oddCycleCount π
  rw [hprod]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Polynomial.map_prod,
    Int.coe_castRingHom, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_one]
  have horb := congrArg
    (fun p : Polynomial ℚ ↦
      (2 : Polynomial ℚ) ^ k * p.comp (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1)))
    (Equiv.Perm.sum_X_pow_orbitCount (α := Fin k) ℚ)
  rw [Fintype.card_fin, two_pow_mul_ascPochhammer_comp_rat, Polynomial.sum_comp,
    Finset.mul_sum] at horb
  rw [← horb]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← mul_assoc]; congr 1
  have hle : TauCeti.orbitCount π ≤ k := (π.orbitCount_le_card).trans_eq (Nat.card_fin k)
  have hsplit : (2 : Polynomial ℚ) ^ k =
      (2 : Polynomial ℚ) ^ (k - TauCeti.orbitCount π) *
        (2 : Polynomial ℚ) ^ TauCeti.orbitCount π := by rw [← pow_add, Nat.sub_add_cancel hle]
  have hcancel : (2 : Polynomial ℚ) * Polynomial.C (2⁻¹ : ℚ) = 1 := by
    ext n; rcases n with _ | n <;> simp [Polynomial.coeff_one]
  rw [hsplit, mul_assoc, ← mul_pow, hcancel, one_pow, mul_one, Polynomial.C_pow, Polynomial.C_ofNat]

end SignedPerm

namespace Polynomial

/-- The double-odd falling Pochhammer polynomial
$\prod_{i=1}^{k} (X - (2i - 1)) \in \mathbb{Z}[X]$ (signed OEIS A039757). -/
noncomputable def oddFallingPochhammer (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 1 k, (X - C (2 * (i : ℤ) - 1))

/-- Definitional expansion of `Polynomial.oddFallingPochhammer`. -/
theorem oddFallingPochhammer_def (k : ℕ) :
    oddFallingPochhammer k = ∏ i ∈ Finset.Icc 1 k, (X - C (2 * (i : ℤ) - 1)) := rfl

@[simp, grind =]
theorem oddFallingPochhammer_zero : oddFallingPochhammer 0 = 1 := by simp [oddFallingPochhammer_def]

/-- Step recurrence for `Polynomial.oddFallingPochhammer`. -/
theorem oddFallingPochhammer_succ (k : ℕ) :
    oddFallingPochhammer (k + 1) =
      oddFallingPochhammer k * (X - C (2 * ((k + 1 : ℕ) : ℤ) - 1)) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [oddFallingPochhammer_def, oddFallingPochhammer_def, hIcc,
    Finset.prod_insert (by simp), mul_comm]

/-- `oddFallingPochhammer k` is monic of degree `k`. -/
theorem monic_oddFallingPochhammer (k : ℕ) : (oddFallingPochhammer k).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The `natDegree` of `oddFallingPochhammer k` equals `k`. -/
@[simp, grind =]
theorem natDegree_oddFallingPochhammer (k : ℕ) : (oddFallingPochhammer k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oddFallingPochhammer_succ,
      (monic_oddFallingPochhammer k).natDegree_mul (monic_X_sub_C _), ih, natDegree_X_sub_C]

/-- The shifted double-odd falling Pochhammer polynomial
$\prod_{i=1}^{k} (X - (2i + 1)) \in \mathbb{Z}[X]$. -/
noncomputable def shiftedOddFallingPochhammer (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 1 k, (X - C (2 * (i : ℤ) + 1))

/-- Definitional expansion of `Polynomial.shiftedOddFallingPochhammer`. -/
theorem shiftedOddFallingPochhammer_def (k : ℕ) :
    shiftedOddFallingPochhammer k = ∏ i ∈ Finset.Icc 1 k, (X - C (2 * (i : ℤ) + 1)) := rfl

@[simp, grind =]
theorem shiftedOddFallingPochhammer_zero : shiftedOddFallingPochhammer 0 = 1 := by
  simp [shiftedOddFallingPochhammer_def]

/-- Step recurrence for `Polynomial.shiftedOddFallingPochhammer`. -/
theorem shiftedOddFallingPochhammer_succ (k : ℕ) :
    shiftedOddFallingPochhammer (k + 1) =
      shiftedOddFallingPochhammer k * (X - C (2 * ((k + 1 : ℕ) : ℤ) + 1)) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [shiftedOddFallingPochhammer_def, shiftedOddFallingPochhammer_def, hIcc,
    Finset.prod_insert (by simp), mul_comm]

/-- `shiftedOddFallingPochhammer k` is monic of degree `k`. -/
theorem monic_shiftedOddFallingPochhammer (k : ℕ) : (shiftedOddFallingPochhammer k).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The `natDegree` of `shiftedOddFallingPochhammer k` equals `k`. -/
@[simp, grind =]
theorem natDegree_shiftedOddFallingPochhammer (k : ℕ) :
    (shiftedOddFallingPochhammer k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [shiftedOddFallingPochhammer_succ,
      (monic_shiftedOddFallingPochhammer k).natDegree_mul (monic_X_sub_C _), ih, natDegree_X_sub_C]

/-- **Signed cardinality formula for the coefficients of `oddFallingPochhammer`** (OEIS A039757):
for all `k, j : ℕ`,
$$
  [X^j] \prod_{i=1}^{k} (X - (2i - 1))
  = (-1)^{k - j}\, \bigl|\{\sigma \in B_k : \mathrm{oddCycleCount}(\sigma) = j\}\bigr|.
$$ -/
theorem coeff_oddFallingPochhammer_eq_signed_card (k j : ℕ) :
    (oddFallingPochhammer k).coeff j =
      (-1 : ℤ) ^ (k - j) * (#{σ : SignedPerm k | σ.oddCycleCount = j} : ℤ) := by
  by_cases hjk : j ≤ k
  · have hcomp := congrArg (fun p : Polynomial ℤ ↦ (-1 : Polynomial ℤ) ^ k * p.comp (-X))
      (SignedPerm.sum_X_pow_oddCycleCount k)
    have hrhs : (-1 : Polynomial ℤ) ^ k *
        (∏ i ∈ Finset.Icc 1 k, (X + C (2 * (i : ℤ) - 1))).comp (-X) = oddFallingPochhammer k := by
      have hneg : (-1 : Polynomial ℤ) ^ k = ∏ _i ∈ Finset.Icc 1 k, (-1 : Polynomial ℤ) := by simp
      rw [hneg, prod_comp, ← Finset.prod_mul_distrib, oddFallingPochhammer_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [add_comp, X_comp, C_comp]; ring
    rw [← hrhs, ← hcomp, sum_comp, Finset.mul_sum, finsetSum_coeff]
    have hterm : ∀ σ : SignedPerm k,
        ((-1 : Polynomial ℤ) ^ k * ((X : Polynomial ℤ) ^ σ.oddCycleCount).comp (-X)).coeff j =
          if σ.oddCycleCount = j then (-1 : ℤ) ^ (k - j) else 0 := fun σ ↦ by
      rw [pow_comp, X_comp, show (-X : Polynomial ℤ) ^ σ.oddCycleCount =
          C ((-1 : ℤ) ^ σ.oddCycleCount) * X ^ σ.oddCycleCount by
          rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow],
        show (-1 : Polynomial ℤ) ^ k = C ((-1 : ℤ) ^ k) by simp,
        ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      by_cases hEq : σ.oddCycleCount = j
      · subst hEq
        simp only [↓reduceIte]
        rw [← pow_add, show k + σ.oddCycleCount = (k - σ.oddCycleCount) + 2 * σ.oddCycleCount by
          omega, pow_add, pow_mul]
        norm_num
      · have hne : j ≠ σ.oddCycleCount := Ne.symm hEq
        simp [hEq, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have hlt : (oddFallingPochhammer k).natDegree < j := by
      rw [natDegree_oddFallingPochhammer]; omega
    have hempty : ({σ : SignedPerm k | σ.oddCycleCount = j} : Finset _) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := σ.oddCycleCount_le; omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- The absolute value of the `j`-th coefficient of `oddFallingPochhammer k` equals the number of
signed permutations in `SignedPerm k` with exactly `j` odd-signed cycles (OEIS A039757). -/
theorem natAbs_coeff_oddFallingPochhammer (k j : ℕ) :
    ((oddFallingPochhammer k).coeff j).natAbs = #{σ : SignedPerm k | σ.oddCycleCount = j} := by
  rw [coeff_oddFallingPochhammer_eq_signed_card, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]

/-- Shifting `oddFallingPochhammer k` by `X ↦ X - 2` produces `shiftedOddFallingPochhammer k`. -/
theorem shiftedOddFallingPochhammer_eq_comp (k : ℕ) :
    shiftedOddFallingPochhammer k = (oddFallingPochhammer k).comp (X - 2) := by
  rw [shiftedOddFallingPochhammer_def, oddFallingPochhammer_def, prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_comp, X_comp, C_comp, show (2 : Polynomial ℤ) = C 2 by simp, sub_sub, ← C_add]
  congr 2; ring

/-- Multiplying `shiftedOddFallingPochhammer k` by `X - 1` yields
`oddFallingPochhammer (k + 1)`. -/
theorem X_sub_one_mul_shiftedOddFallingPochhammer (k : ℕ) :
    (X - 1) * shiftedOddFallingPochhammer k = oddFallingPochhammer (k + 1) := by
  rw [oddFallingPochhammer_def, shiftedOddFallingPochhammer_def,
    show Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), show (X - C (2 * ((1 : ℕ) : ℤ) - 1) : Polynomial ℤ) = X - 1 by
      simp]
  congr 1
  exact Finset.prod_nbij' (· + 1) (· - 1)
    (fun _ hi ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.1 hi; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (fun _ hi ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.1 hi; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (fun _ _ ↦ by omega) (fun _ hi ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.1 hi; omega)
    (fun _ _ ↦ by congr 2; push_cast; ring)

/-- Partial-sum coefficient extraction for `shiftedOddFallingPochhammer k` from
`(X - 1) * shiftedOddFallingPochhammer k = oddFallingPochhammer (k + 1)`. -/
theorem coeff_shiftedOddFallingPochhammer (k j : ℕ) :
    (shiftedOddFallingPochhammer k).coeff j =
      - ∑ i ∈ Finset.range (j + 1), (oddFallingPochhammer (k + 1)).coeff i := by
  have hprod := X_sub_one_mul_shiftedOddFallingPochhammer k
  suffices hsum :
      ∑ i ∈ Finset.range (j + 1), (oddFallingPochhammer (k + 1)).coeff i =
        - (shiftedOddFallingPochhammer k).coeff j by linarith
  induction j with
  | zero =>
    rw [Finset.sum_range_one, ← hprod, sub_mul, one_mul, coeff_sub, coeff_X_mul_zero, zero_sub]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, ← hprod, sub_mul, one_mul, coeff_sub, coeff_X_mul]; ring

/-- For all `k, j : ℕ`, the `j`-th coefficient of `shiftedOddFallingPochhammer k` equals the
alternating partial sum of odd-cycle counts on `SignedPerm (k + 1)`:
$$
  [X^j] \prod_{i=1}^{k} (X - (2i + 1))
  = \sum_{i=0}^{j} (-1)^{k + i}\,
    \bigl|\{\sigma \in B_{k + 1} : \mathrm{oddCycleCount}(\sigma) = i\}\bigr|.
$$ -/
theorem coeff_shiftedOddFallingPochhammer_eq_sum_signed_card (k j : ℕ) :
    (shiftedOddFallingPochhammer k).coeff j =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ (k + i) * (#{σ : SignedPerm (k + 1) | σ.oddCycleCount = i} : ℤ) := by
  rw [coeff_shiftedOddFallingPochhammer, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i ≤ k + 1
  · rw [coeff_oddFallingPochhammer_eq_signed_card]
    have hpow : -(-1 : ℤ) ^ (k + 1 - i) = (-1 : ℤ) ^ (k + i) := by
      have hmul : (-1 : ℤ) ^ (k + 1 - i) * (-1 : ℤ) ^ (k + i) = -1 := by
        rw [← pow_add, show k + 1 - i + (k + i) = 2 * k + 1 by omega, pow_add, pow_mul]
        norm_num
      have hsq : (-1 : ℤ) ^ (k + i) * (-1 : ℤ) ^ (k + i) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        -(-1 : ℤ) ^ (k + 1 - i)
            = -((-1 : ℤ) ^ (k + 1 - i) * ((-1 : ℤ) ^ (k + i) * (-1 : ℤ) ^ (k + i))) := by
              rw [hsq, mul_one]
        _ = -(((-1 : ℤ) ^ (k + 1 - i) * (-1 : ℤ) ^ (k + i)) * (-1 : ℤ) ^ (k + i)) := by ring
        _ = (-1 : ℤ) ^ (k + i) := by rw [hmul]; ring
    rw [← neg_mul, hpow]
  · have hempty : ({σ : SignedPerm (k + 1) | σ.oddCycleCount = i} : Finset _) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := σ.oddCycleCount_le; omega
    rw [coeff_oddFallingPochhammer_eq_signed_card, hempty, Finset.card_empty, Nat.cast_zero,
      mul_zero, mul_zero, neg_zero]

private lemma oddFallingPochhammer_two : oddFallingPochhammer 2 = X ^ 2 - 4 * X + 3 := by
  rw [oddFallingPochhammer_succ, oddFallingPochhammer_succ, oddFallingPochhammer_zero]
  simp only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, map_sub, map_mul, map_ofNat, map_one]
  ring

private lemma oddFallingPochhammer_three :
    oddFallingPochhammer 3 = X ^ 3 - 9 * X ^ 2 + 23 * X - 15 := by
  rw [oddFallingPochhammer_succ, oddFallingPochhammer_two]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, map_sub, map_mul, map_ofNat, map_one]; ring

private lemma coeff_oddFallingPochhammer_two :
    (oddFallingPochhammer 2).coeff 0 = 3 ∧ (oddFallingPochhammer 2).coeff 1 = -4 ∧
      (oddFallingPochhammer 2).coeff 2 = 1 := by
  rw [oddFallingPochhammer_two]
  exact ⟨by simp, by simp [coeff_X_pow, coeff_X], by simp [coeff_X_pow, coeff_X]⟩

end Polynomial

/-! ### 4. Concrete small-order witnesses -/

namespace SignedPerm

/-- Exact distribution `(3, 4, 1)` of `oddCycleCount` on `SignedPerm 2` ($|B_2| = 8$), together
with explicit positive and zero witnesses. -/
theorem card_oddCycleCount_fin_two :
    #{σ : SignedPerm 2 | σ.oddCycleCount = 0} = 3 ∧
      #{σ : SignedPerm 2 | σ.oddCycleCount = 1} = 4 ∧
      #{σ : SignedPerm 2 | σ.oddCycleCount = 2} = 1 ∧
      (∃ σ : SignedPerm 2, σ.oddCycleCount = 1) ∧
      (∃ σ : SignedPerm 2, σ.oddCycleCount = 0) := by
  obtain ⟨h0, h1, h2⟩ := Polynomial.coeff_oddFallingPochhammer_two
  simp_rw [← Polynomial.natAbs_coeff_oddFallingPochhammer]
  rw [h0, h1, h2]
  have hcard1 : #{σ : SignedPerm 2 | σ.oddCycleCount = 1} = 4 := by
    rw [← Polynomial.natAbs_coeff_oddFallingPochhammer, h1]; rfl
  obtain ⟨σ, hσ⟩ := Finset.card_pos.1 (by omega : 0 < #{σ : SignedPerm 2 | σ.oddCycleCount = 1})
  exact ⟨rfl, rfl, rfl, ⟨σ, (Finset.mem_filter.1 hσ).2⟩, ⟨1, oddCycleCount_one 2⟩⟩

/-- Exact distribution `(15, 23, 9, 1)` of `oddCycleCount` on `SignedPerm 3` ($|B_3| = 48$,
OEIS A039757 row $3$). -/
theorem card_oddCycleCount_fin_three :
    #{σ : SignedPerm 3 | σ.oddCycleCount = 0} = 15 ∧
      #{σ : SignedPerm 3 | σ.oddCycleCount = 1} = 23 ∧
      #{σ : SignedPerm 3 | σ.oddCycleCount = 2} = 9 ∧
      #{σ : SignedPerm 3 | σ.oddCycleCount = 3} = 1 := by
  simp_rw [← Polynomial.natAbs_coeff_oddFallingPochhammer, Polynomial.oddFallingPochhammer_three]
  set p : Polynomial ℤ := Polynomial.X ^ 3 - 9 * Polynomial.X ^ 2 + 23 * Polynomial.X - 15
  have h0 : p.coeff 0 = -15 := by simp [p]
  have h1 : p.coeff 1 = 23 := by simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have h2 : p.coeff 2 = -9 := by simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have h3 : p.coeff 3 = 1 := by simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [h0, h1, h2, h3]; exact ⟨rfl, rfl, rfl, rfl⟩

end SignedPerm

namespace Combinatorics.OrderedSetPartition

/-- Concrete witness on `Fin 3` (`#univ = 3`): verifies total ordered-Bell count `13`, singleton
first-block count `9`, and non-singleton first-block count `4`. -/
theorem fin_three_orderedSetPartition_witness :
    Nontrivial (Fin 3) ∧
      Fintype.card (OrderedSetPartition (Finset.univ : Finset (Fin 3))) = 13 ∧
      #{P : OrderedSetPartition (Finset.univ : Finset (Fin 3)) |
        ∃ h : P.blocks ≠ [], #(P.blocks.head h) = 1} = 9 ∧
      #{P : OrderedSetPartition (Finset.univ : Finset (Fin 3)) |
        ∀ h : P.blocks ≠ [], 1 < #(P.blocks.head h)} = 4 := by
  have hcard : #(Finset.univ : Finset (Fin 3)) = 3 := by simp
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [card_orderedSetPartition, hcard, Nat.orderedBell_three]
  · rw [card_filter_head_card_eq_one (by rw [hcard]; omega), hcard]; decide
  · rw [card_filter_one_lt_head_card (by rw [hcard]; omega), hcard]; decide

end Combinatorics.OrderedSetPartition
