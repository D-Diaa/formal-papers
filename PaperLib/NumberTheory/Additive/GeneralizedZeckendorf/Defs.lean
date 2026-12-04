module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generalized Zeckendorf Expansions, Fundamental Sequences, and Order Isomorphism

Foundational combinatorial and order-theoretic infrastructure for periodic generalized Zeckendorf
expansions associated with a principal maximal block $L = (a_1, \dots, a_N) \in \mathbb{N}^N$
($N \ge 2$, $a_1 \ge 1$):

- Reversed convolution `PaperLib.GeneralizedZeckendorf.convList` and dot product
  `PaperLib.GeneralizedZeckendorf.dotList` on finite tuples `List ℕ` with $1$-indexed sequences.
- Principal maximal blocks (`PaperLib.GeneralizedZeckendorf.IsPrincipalBlock`), periodic extension
  `PaperLib.GeneralizedZeckendorf.periodicSeq`, recursively defined admissible tuples
  `PaperLib.GeneralizedZeckendorf.IsGenZeckendorfCirc` ($\mathcal{H}^\circ$) and
  `PaperLib.GeneralizedZeckendorf.IsGenZeckendorf` ($\mathcal{H}$), together with the finite-state
  automaton characterization `PaperLib.GeneralizedZeckendorf.runGenZeck` and prefix/zero-padding
  closure.
- Fundamental sequence `PaperLib.GeneralizedZeckendorf.fundamentalSeq` ($H_n$), strict
  monotonicity on `Set.Ici 1`, and exact specialization to shifted Fibonacci numbers ($L = [1, 0]$)
  and base-$b$ powers ($L = [b - 1, b - 1]$).
- Lexicographic order isomorphism between length-$m$ admissible tuples and $[0, H_{m+1})$ (and
  $[H_m, H_{m+1})$ for $m \ge 1$), generalized Zeckendorf existence and uniqueness
  (`PaperLib.GeneralizedZeckendorf.genZeckRep`), and the weak converse
  `PaperLib.GeneralizedZeckendorf.eq_fundamentalSeq_of_unique`.

## Main definitions

- `PaperLib.GeneralizedZeckendorf.IsCoeffFn`, `PaperLib.GeneralizedZeckendorf.convList`,
  `PaperLib.GeneralizedZeckendorf.dotList`, `PaperLib.GeneralizedZeckendorf.truncList`
- `PaperLib.GeneralizedZeckendorf.IsPrincipalBlock`, `PaperLib.GeneralizedZeckendorf.periodicSeq`,
  `PaperLib.GeneralizedZeckendorf.IsGenZeckendorfCirc`,
  `PaperLib.GeneralizedZeckendorf.IsGenZeckendorf`, `PaperLib.GeneralizedZeckendorf.genZeckStep`,
  `PaperLib.GeneralizedZeckendorf.runGenZeck`, `PaperLib.GeneralizedZeckendorf.fundamentalSeq`,
  `PaperLib.GeneralizedZeckendorf.convListCircOrderIso`,
  `PaperLib.GeneralizedZeckendorf.convListOrderIso`, `PaperLib.GeneralizedZeckendorf.genZeckRep`

## Main results

- `PaperLib.GeneralizedZeckendorf.isGenZeckendorfCirc_iff_runGenZeck`
- `PaperLib.GeneralizedZeckendorf.fundamentalSeq_rec`,
  `PaperLib.GeneralizedZeckendorf.fundamentalSeq_fib`,
  `PaperLib.GeneralizedZeckendorf.fundamentalSeq_base`
- `PaperLib.GeneralizedZeckendorf.convList_lt_iff_lex`,
  `PaperLib.GeneralizedZeckendorf.existsUnique_genZeckRep`,
  `PaperLib.GeneralizedZeckendorf.eq_fundamentalSeq_of_unique`

## References

* Verner E. Hoggatt, *Generalized Zeckendorf Theorem*, The Fibonacci Quarterly **10** (1972),
  no. 1, 89–93, `doi:10.1080/00150517.1972.12430972`.
* Peter J. Grabner, Robert F. Tichy, István Nemes, and Attila Pethő, *Generalized Zeckendorf
  expansions*, Applied Mathematics Letters **7** (1994), no. 2, 25–28,
  `doi:10.1016/0893-9659(94)90025-6`.
* Steven J. Miller and Yinghui Wang, *From Fibonacci numbers to central limit type theorems*,
  Journal of Combinatorial Theory, Series A **119** (2012), no. 7, 1398–1413,
  `doi:10.1016/j.jcta.2012.03.014`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications **90**, Cambridge University Press, Cambridge, 2002,
  `doi:10.1017/cbo9781107326019`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, Oxford, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

namespace PaperLib.GeneralizedZeckendorf

/-! ### 1. Coefficient functions, convolution, dot product, and sequence truncation -/

/-- A finite list `ε : List ℕ` is a *coefficient function* if it is nonempty with positive first
entry (`ε[0] > 0`). -/
def IsCoeffFn (ε : List ℕ) : Prop := ε ≠ [] ∧ 0 < ε.headD 0

theorem isCoeffFn_def (ε : List ℕ) : IsCoeffFn ε = (ε ≠ [] ∧ 0 < ε.headD 0) := by rfl

@[grind =]
theorem isCoeffFn_iff (ε : List ℕ) : IsCoeffFn ε ↔ ε ≠ [] ∧ 0 < ε.headD 0 := Iff.rfl

@[simp] theorem isCoeffFn_nil : ¬ IsCoeffFn [] := by simp [IsCoeffFn]

@[simp, grind =]
theorem isCoeffFn_cons (a : ℕ) (t : List ℕ) : IsCoeffFn (a :: t) ↔ 0 < a := by simp [IsCoeffFn]

/-- Decidability of `IsCoeffFn`. -/
instance instDecidablePredIsCoeffFn : DecidablePred IsCoeffFn := fun ε ↦
  inferInstanceAs (Decidable (ε ≠ [] ∧ 0 < ε.headD 0))

/-- Prefix of length `s` of a $1$-indexed sequence `Q : ℕ → ℕ`: `[Q 1, Q 2, ..., Q s]`. -/
def truncList (Q : ℕ → ℕ) (s : ℕ) : List ℕ := (List.range s).map fun k ↦ Q (k + 1)

theorem truncList_def (Q : ℕ → ℕ) (s : ℕ) :
    truncList Q s = (List.range s).map fun k ↦ Q (k + 1) := by rfl

@[simp, grind =]
theorem truncList_zero (Q : ℕ → ℕ) : truncList Q 0 = [] := by simp [truncList]

@[simp, grind =]
theorem truncList_succ (Q : ℕ → ℕ) (s : ℕ) :
    truncList Q (s + 1) = truncList Q s ++ [Q (s + 1)] := by simp [truncList, List.range_succ]

@[simp, grind =]
theorem length_truncList (Q : ℕ → ℕ) (s : ℕ) : (truncList Q s).length = s := by simp [truncList]

@[simp, grind =]
theorem getElem_truncList (Q : ℕ → ℕ) (s : ℕ) (i : ℕ) (hi : i < (truncList Q s).length) :
    (truncList Q s)[i] = Q (i + 1) := by simp [truncList]

/-- Taking `k` elements of `truncList Q s` gives `truncList Q (min k s)`. -/
theorem take_truncList (Q : ℕ → ℕ) (k s : ℕ) :
    (truncList Q s).take k = truncList Q (min k s) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp at hi₁ hi₂ ⊢

/-- Reversed convolution `ε * Q = ∑_{k=1}^t ε(k) Q_{t-k+1}` of a finite coefficient list `ε` with
a $1$-indexed sequence `Q : ℕ → α`. -/
def convList {α : Type*} [CommSemiring α] (ε : List ℕ) (Q : ℕ → α) : α :=
  ∑ k : Fin ε.length, (ε[k] : α) * Q (ε.length - k)

theorem convList_def {α : Type*} [CommSemiring α] (ε : List ℕ) (Q : ℕ → α) :
    convList ε Q = ∑ k : Fin ε.length, (ε[k] : α) * Q (ε.length - k) := by rfl

@[simp, grind =]
theorem convList_nil {α : Type*} [CommSemiring α] (Q : ℕ → α) : convList [] Q = 0 := by
  simp [convList]

/-- Convolution of a singleton list `[d]` evaluates to `d * Q 1`. -/
@[grind =]
theorem convList_singleton {α : Type*} [CommSemiring α] (d : ℕ) (Q : ℕ → α) :
    convList [d] Q = (d : α) * Q 1 := by simp [convList]

@[simp, grind =]
theorem convList_cons {α : Type*} [CommSemiring α] (a : ℕ) (ε : List ℕ) (Q : ℕ → α) :
    convList (a :: ε) Q = (a : α) * Q (ε.length + 1) + convList ε Q := by
  simp only [convList, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, tsub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.succ_sub_succ]

/-- Appending a digit `d` to `convList ε Q` shifts weights by one. -/
theorem convList_concat {α : Type*} [CommSemiring α] (ε : List ℕ) (d : ℕ) (Q : ℕ → α) :
    convList (ε ++ [d]) Q = convList ε (fun k ↦ Q (k + 1)) + (d : α) * Q 1 := by
  induction ε with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, convList_cons, List.length_append, List.length_singleton, ih]
    ring

/-- Appending `m` trailing zeros shifts `convList` weights by `m`. -/
theorem convList_append_replicate_zero {α : Type*} [CommSemiring α] (ε : List ℕ) (m : ℕ)
    (Q : ℕ → α) :
    convList (ε ++ List.replicate m 0) Q = convList ε (fun k ↦ Q (k + m)) := by
  induction m generalizing Q with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, convList_concat, ih]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rfl

@[simp, grind =]
theorem convList_replicate_zero_append {α : Type*} [CommSemiring α] (m : ℕ) (ε : List ℕ)
    (Q : ℕ → α) :
    convList (List.replicate m 0 ++ ε) Q = convList ε Q := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Additive splitting of `convList (ε₁ ++ ε₂) Q`. -/
theorem convList_append {α : Type*} [CommSemiring α] (ε₁ ε₂ : List ℕ) (Q : ℕ → α) :
    convList (ε₁ ++ ε₂) Q = convList ε₁ (fun k ↦ Q (k + ε₂.length)) + convList ε₂ Q := by
  induction ε₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, convList_cons, List.length_append, ih]
    rw [show t.length + ε₂.length + 1 = (t.length + 1) + ε₂.length by omega]
    ring

/-- Forward dot product `ε · Q = ∑_{k=1}^t ε(k) Q_k` of a finite coefficient list `ε` with a
$1$-indexed sequence `Q : ℕ → α`. -/
def dotList {α : Type*} [CommSemiring α] (ε : List ℕ) (Q : ℕ → α) : α :=
  ∑ k : Fin ε.length, (ε[k] : α) * Q (k + 1)

theorem dotList_def {α : Type*} [CommSemiring α] (ε : List ℕ) (Q : ℕ → α) :
    dotList ε Q = ∑ k : Fin ε.length, (ε[k] : α) * Q (k + 1) := by rfl

@[simp, grind =]
theorem dotList_nil {α : Type*} [CommSemiring α] (Q : ℕ → α) : dotList [] Q = 0 := by simp [dotList]

/-- Dot product of a singleton list `[d]` evaluates to `d * Q 1`. -/
@[grind =]
theorem dotList_singleton {α : Type*} [CommSemiring α] (d : ℕ) (Q : ℕ → α) :
    dotList [d] Q = (d : α) * Q 1 := by simp [dotList]

@[simp, grind =]
theorem dotList_cons {α : Type*} [CommSemiring α] (a : ℕ) (ε : List ℕ) (Q : ℕ → α) :
    dotList (a :: ε) Q = (a : α) * Q 1 + dotList ε (fun k ↦ Q (k + 1)) := by
  simp only [dotList, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, zero_add, Fin.val_succ]
  congr 1

/-- Appending a digit `d` to `dotList ε Q` adds `d * Q (ε.length + 1)`. -/
theorem dotList_concat {α : Type*} [CommSemiring α] (ε : List ℕ) (d : ℕ) (Q : ℕ → α) :
    dotList (ε ++ [d]) Q = dotList ε Q + (d : α) * Q (ε.length + 1) := by
  induction ε generalizing Q with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, dotList_cons, List.length_cons, ih]
    ring

@[simp, grind =]
theorem dotList_append_replicate_zero {α : Type*} [CommSemiring α] (ε : List ℕ) (m : ℕ)
    (Q : ℕ → α) :
    dotList (ε ++ List.replicate m 0) Q = dotList ε Q := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, dotList_concat, ih]; simp

/-- Additive splitting of `dotList (ε₁ ++ ε₂) Q`. -/
theorem dotList_append {α : Type*} [CommSemiring α] (ε₁ ε₂ : List ℕ) (Q : ℕ → α) :
    dotList (ε₁ ++ ε₂) Q = dotList ε₁ Q + dotList ε₂ (fun k ↦ Q (k + ε₁.length)) := by
  induction ε₁ generalizing Q with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, dotList_cons, List.length_cons, ih]
    rw [show (fun k ↦ Q (k + t.length + 1)) = (fun k ↦ Q (k + (t.length + 1))) by rfl, add_assoc]

/-- Geometric weight identity relating `convList` and `dotList` for powers `r ^ k`. -/
theorem convList_pow_eq_pow_mul_dotList {α : Type*} [Field α] {r : α} (hr : r ≠ 0) (ε : List ℕ) :
    convList ε (fun k ↦ r ^ (k - 1)) =
      r ^ (ε.length - 1) * dotList ε (fun k ↦ r⁻¹ ^ (k - 1)) := by
  induction ε with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [convList_cons, dotList_cons, ih]
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hdot : dotList (b :: t') (fun k ↦ r⁻¹ ^ k) =
          r⁻¹ * dotList (b :: t') (fun k ↦ r⁻¹ ^ (k - 1)) := by
        simp only [dotList, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Nat.add_sub_cancel, pow_succ']
        ring
      rw [hdot, mul_add, ← mul_assoc, pow_succ']
      have hcancel : r * r ^ t'.length * r⁻¹ = r ^ t'.length := by
        rw [mul_right_comm, mul_inv_cancel₀ hr, one_mul]
      rw [hcancel]
      ring

/-! ### 2. Principal maximal blocks, recursive $\mathcal{H}^\circ$ / $\mathcal{H}$, and automaton -/

/-- A finite list `L : List ℕ` is a *principal maximal block* if `L.length ≥ 2` and `L[0] > 0`. -/
def IsPrincipalBlock (L : List ℕ) : Prop := 2 ≤ L.length ∧ 0 < L.headD 0

theorem isPrincipalBlock_def (L : List ℕ) :
    IsPrincipalBlock L = (2 ≤ L.length ∧ 0 < L.headD 0) := by rfl

@[grind =]
theorem isPrincipalBlock_iff (L : List ℕ) :
    IsPrincipalBlock L ↔ 2 ≤ L.length ∧ 0 < L.headD 0 := Iff.rfl

@[simp, grind =]
theorem isPrincipalBlock_cons_cons_iff (a b : ℕ) (t : List ℕ) :
    IsPrincipalBlock (a :: b :: t) ↔ 0 < a := by simp [IsPrincipalBlock]

/-- Decidability of `IsPrincipalBlock`. -/
instance instDecidablePredIsPrincipalBlock : DecidablePred IsPrincipalBlock := fun L ↦
  inferInstanceAs (Decidable (2 ≤ L.length ∧ 0 < L.headD 0))

/-- A principal maximal block has length at least `2`. -/
theorem IsPrincipalBlock.two_le_length {L : List ℕ} (hL : IsPrincipalBlock L) : 2 ≤ L.length := hL.1

/-- A principal maximal block has positive length. -/
theorem IsPrincipalBlock.pos_length {L : List ℕ} (hL : IsPrincipalBlock L) : 0 < L.length :=
  by have := hL.1; omega

/-- The leading entry of a principal maximal block is positive. -/
theorem IsPrincipalBlock.head_pos {L : List ℕ} (hL : IsPrincipalBlock L) :
    0 < L[0]'(hL.pos_length) := by
  rcases L with _ | ⟨a, t⟩
  · have := hL.1; simp at this
  · simpa using hL.2

/-- The $1$-indexed infinite periodic extension $\Theta = (a_1, \dots, a_N, a_1, \dots)$ of `L`.
Returns `0` at `k = 0`. -/
def periodicSeq (L : List ℕ) (k : ℕ) : ℕ := if k = 0 then 0 else L.getD ((k - 1) % L.length) 0

theorem periodicSeq_def (L : List ℕ) (k : ℕ) :
    periodicSeq L k = if k = 0 then 0 else L.getD ((k - 1) % L.length) 0 := by rfl

@[simp, grind =]
theorem periodicSeq_zero (L : List ℕ) : periodicSeq L 0 = 0 := by simp [periodicSeq]

/-- Indexing formula for `periodicSeq L k` when `1 ≤ k`. -/
theorem periodicSeq_of_pos {L : List ℕ} (hL : L ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    periodicSeq L k = L[(k - 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hL)) := by
  have hk0 : k ≠ 0 := by omega
  simp [periodicSeq, hk0, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hL))]

/-- Periodicity `periodicSeq L (k + L.length) = periodicSeq L k` for `1 ≤ k`. -/
theorem periodicSeq_add_length {L : List ℕ} (hL : L ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    periodicSeq L (k + L.length) = periodicSeq L k := by
  have hk0 : 0 < L.length := List.length_pos_iff.mpr hL
  rw [periodicSeq_of_pos hL (by omega), periodicSeq_of_pos hL hk]
  congr 1
  rw [show k + L.length - 1 = (k - 1) + L.length by omega, Nat.add_mod_right]

/-- Modular indexing formula for `periodicSeq L (k + 1)`. -/
theorem periodicSeq_succ_mod {L : List ℕ} (hL : L ≠ []) (k : ℕ) :
    periodicSeq L (k + 1) = L[k % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hL)) := by
  simpa using periodicSeq_of_pos hL (Nat.le_add_left 1 k)

private lemma le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Every entry of `periodicSeq L` is bounded by `L.foldr max 0`. -/
theorem periodicSeq_le_max {L : List ℕ} (hL : L ≠ []) (k : ℕ) :
    periodicSeq L k ≤ L.foldr max 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [periodicSeq_of_pos hL (Nat.pos_of_ne_zero hk)]
    exact le_foldr_max (List.getElem_mem _)

/-- The recursively defined set $\mathcal{H}^\circ$ of admissible finite coefficient tuples
for `L`. -/
def IsGenZeckendorfCirc (L : List ℕ) (ε : List ℕ) : Prop :=
  IsPrincipalBlock L ∧
    (ε = truncList (periodicSeq L) ε.length ∨
      ∃ s : ℕ, ∃ hs : s < ε.length,
        ε.take s = truncList (periodicSeq L) s ∧
        ε[s] < periodicSeq L (s + 1) ∧
        IsGenZeckendorfCirc L (ε.drop (s + 1)))
termination_by ε.length
decreasing_by simp [List.length_drop]; omega

theorem isGenZeckendorfCirc_def (L : List ℕ) (ε : List ℕ) :
    IsGenZeckendorfCirc L ε =
      (IsPrincipalBlock L ∧
        (ε = truncList (periodicSeq L) ε.length ∨
          ∃ s : ℕ, ∃ hs : s < ε.length,
            ε.take s = truncList (periodicSeq L) s ∧
            ε[s] < periodicSeq L (s + 1) ∧
            IsGenZeckendorfCirc L (ε.drop (s + 1)))) := by rw [IsGenZeckendorfCirc]

/-- Every circularly admissible list has a principal maximal block `L`. -/
theorem IsGenZeckendorfCirc.isPrincipalBlock {L ε : List ℕ} (h : IsGenZeckendorfCirc L ε) :
    IsPrincipalBlock L := by
  rw [isGenZeckendorfCirc_def] at h
  exact h.1

@[simp] theorem isGenZeckendorfCirc_nil_iff (L : List ℕ) :
    IsGenZeckendorfCirc L [] ↔ IsPrincipalBlock L := by
  rw [isGenZeckendorfCirc_def]
  simp

/-- Circular admissibility is invariant under repeating `L`. -/
theorem isGenZeckendorfCirc_periodic {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ) :
    IsGenZeckendorfCirc L (truncList (periodicSeq L) m) := by
  rw [isGenZeckendorfCirc_def]
  exact ⟨hL, Or.inl (by simp)⟩

/-- The periodic Zeckendorf collection $\mathcal{H} := \{\varepsilon \in \mathcal{H}^\circ :
\varepsilon_1 > 0\}$. -/
def IsGenZeckendorf (L : List ℕ) (ε : List ℕ) : Prop := IsGenZeckendorfCirc L ε ∧ IsCoeffFn ε

theorem isGenZeckendorf_def (L : List ℕ) (ε : List ℕ) :
    IsGenZeckendorf L ε = (IsGenZeckendorfCirc L ε ∧ IsCoeffFn ε) := by rfl

@[grind =]
theorem isGenZeckendorf_iff (L : List ℕ) (ε : List ℕ) :
    IsGenZeckendorf L ε ↔ IsGenZeckendorfCirc L ε ∧ IsCoeffFn ε := Iff.rfl

@[simp]
theorem isGenZeckendorf_nil (L : List ℕ) : ¬ IsGenZeckendorf L [] := by simp [IsGenZeckendorf]

/-- Single-digit transition of the prefix-matching automaton for `L` on state `u : Fin L.length`. -/
def genZeckStep (L : List ℕ) (u : Fin L.length) (d : ℕ) : Option (Fin L.length) :=
  if d < L[u] then some ⟨0, Fin.pos u⟩
  else if d = L[u] then some ⟨(u + 1) % L.length, Nat.mod_lt _ (Fin.pos u)⟩
  else none

/-- Definitional unfolding of `genZeckStep`. -/
theorem genZeckStep_def (L : List ℕ) (u : Fin L.length) (d : ℕ) :
    genZeckStep L u d =
      if d < L[u] then some ⟨0, Fin.pos u⟩
      else if d = L[u] then some ⟨(u + 1) % L.length, Nat.mod_lt _ (Fin.pos u)⟩
      else none := by rfl

/-- Iterated automaton execution over a coefficient list `ε : List ℕ`. -/
def runGenZeck (L : List ℕ) (u : Fin L.length) : List ℕ → Option (Fin L.length)
  | [] => some u
  | d :: t => (genZeckStep L u d).bind fun u' ↦ runGenZeck L u' t

@[simp, grind =]
theorem runGenZeck_nil (L : List ℕ) (u : Fin L.length) : runGenZeck L u [] = some u := by rfl

@[simp, grind =]
theorem runGenZeck_cons (L : List ℕ) (u : Fin L.length) (d : ℕ) (t : List ℕ) :
    runGenZeck L u (d :: t) = (genZeckStep L u d).bind fun u' ↦ runGenZeck L u' t := by rfl

/-- Automaton transition `runGenZeck L` distributes over list append. -/
theorem runGenZeck_append (L : List ℕ) (u : Fin L.length) (ε₁ ε₂ : List ℕ) :
    runGenZeck L u (ε₁ ++ ε₂) = (runGenZeck L u ε₁).bind fun u' ↦ runGenZeck L u' ε₂ := by
  induction ε₁ generalizing u with
  | nil => simp
  | cons d t ih =>
    simp only [List.cons_append, runGenZeck_cons]
    cases genZeckStep L u d with
    | none => simp
    | some u' => simp [ih u']

/-- Automaton state along prefixes of `periodicSeq L`. -/
theorem runGenZeck_truncList_periodic (L : List ℕ) (hL : 0 < L.length) (m : ℕ) :
    runGenZeck L ⟨0, hL⟩ (truncList (periodicSeq L) m) =
      some ⟨m % L.length, Nat.mod_lt m hL⟩ := by
  have hLne : L ≠ [] := List.length_pos_iff.mp hL
  induction m with
  | zero => simp
  | succ m ih =>
    rw [truncList_succ, runGenZeck_append, ih]
    simp only [Option.bind_some, runGenZeck_cons, Option.bind_eq_some_iff, runGenZeck_nil]
    refine ⟨⟨(m + 1) % L.length, Nat.mod_lt _ hL⟩, ?_, rfl⟩
    rw [periodicSeq_succ_mod hLne m]
    simp only [genZeckStep, lt_self_iff_false, ↓reduceIte, Fin.getElem_fin]
    congr 1
    exact Fin.ext (by simp [Nat.add_mod])

private lemma runGenZeck_isSome_take {L : List ℕ} {u : Fin L.length} {ε : List ℕ}
    (h : (runGenZeck L u ε).isSome) (s : ℕ) :
    (runGenZeck L u (ε.take s)).isSome := by
  induction ε generalizing u s with
  | nil => simp
  | cons d t ih =>
    cases s with
    | zero => simp
    | succ s =>
      simp only [List.take_succ_cons, runGenZeck_cons] at h ⊢
      cases hs : genZeckStep L u d with
      | none => simp [hs] at h
      | some u' =>
        simp only [hs, Option.bind_some] at h ⊢
        exact ih h s

private lemma runGenZeck_zero_append_iff {L : List ℕ} (u : Fin L.length) :
    (runGenZeck L u [0]).isSome := by
  simp only [runGenZeck_cons, genZeckStep, Fin.getElem_fin]
  rcases Nat.eq_zero_or_pos L[u.1] with h | h <;> simp [h]

private lemma exists_first_diff_truncList_periodic (L : List ℕ)
    (ε : List ℕ) (hne : ε ≠ truncList (periodicSeq L) ε.length) :
    ∃ s : ℕ, ∃ hs : s < ε.length,
      ε.take s = truncList (periodicSeq L) s ∧ ε[s] ≠ periodicSeq L (s + 1) := by
  induction ε using List.reverseRecOn with
  | nil => simp at hne
  | append_singleton ε d ih =>
    by_cases hp : ε = truncList (periodicSeq L) ε.length
    · refine ⟨ε.length, by simp, ?_, ?_⟩
      · rw [List.take_left]
        exact hp
      · intro hd
        apply hne
        simp only [List.getElem_concat_length] at hd
        rw [List.length_append, List.length_singleton, truncList_succ, ← hp, ← hd]
    · obtain ⟨s, hs, htake, hdiff⟩ := ih hp
      refine ⟨s, by simp; omega, ?_, ?_⟩
      · rwa [List.take_append_of_le_length hs.le]
      · simpa [List.getElem_append_left hs] using hdiff

private lemma list_split_at_getElem {α : Type*} {l : List α} {s : ℕ} (hs : s < l.length) :
    l = l.take s ++ [l[s]] ++ l.drop (s + 1) := by
  conv_lhs => rw [← List.take_append_drop s l, List.drop_eq_getElem_cons hs]
  rw [List.append_assoc, List.singleton_append]

private lemma list_take_add_one_of_lt {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

/-- Automaton characterization of circular generalized Zeckendorf admissibility. -/
theorem isGenZeckendorfCirc_iff_runGenZeck {L : List ℕ} (hL : IsPrincipalBlock L) (ε : List ℕ) :
    IsGenZeckendorfCirc L ε ↔ (runGenZeck L ⟨0, hL.pos_length⟩ ε).isSome := by
  have hLne : L ≠ [] := List.length_pos_iff.mp hL.pos_length
  suffices h : ∀ n : ℕ, ∀ ε : List ℕ, ε.length = n →
      (IsGenZeckendorfCirc L ε ↔ (runGenZeck L ⟨0, hL.pos_length⟩ ε).isSome) from
    h ε.length ε rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ε hlen
    rw [isGenZeckendorfCirc_def]
    constructor
    · rintro ⟨_, hper | ⟨s, hs, htake, hlt, hdrop⟩⟩
      · rw [hper, runGenZeck_truncList_periodic L hL.pos_length]
        simp
      · conv_lhs => rw [list_split_at_getElem hs]
        rw [runGenZeck_append, runGenZeck_append, htake,
          runGenZeck_truncList_periodic L hL.pos_length]
        simp only [Option.bind_some, runGenZeck_cons, genZeckStep]
        have hlt' : ε[s] < L[s % L.length]'(Nat.mod_lt _ hL.pos_length) := by
          simpa [periodicSeq_succ_mod hLne s] using hlt
        simp only [Fin.getElem_fin, hlt', ↓reduceIte, Option.bind_some]
        exact (ih (ε.drop (s + 1)).length (by simp [List.length_drop]; omega)
          (ε.drop (s + 1)) rfl).mp hdrop
    · intro hrun
      refine ⟨hL, ?_⟩
      by_cases hp : ε = truncList (periodicSeq L) ε.length
      · exact Or.inl hp
      · obtain ⟨s, hs, htake, hdiff⟩ := exists_first_diff_truncList_periodic L ε hp
        have hsplit := list_split_at_getElem hs
        conv at hrun => rw [hsplit, runGenZeck_append, runGenZeck_append, htake,
          runGenZeck_truncList_periodic L hL.pos_length]
        simp only [Option.bind_some, runGenZeck_cons, genZeckStep, Fin.getElem_fin] at hrun
        have hmod : ε[s] ≠ L[s % L.length]'(Nat.mod_lt _ hL.pos_length) := by
          simpa [periodicSeq_succ_mod hLne s] using hdiff
        by_cases hlt : ε[s] < L[s % L.length]'(Nat.mod_lt _ hL.pos_length)
        · simp only [hlt, ↓reduceIte, Option.bind_some] at hrun
          refine Or.inr ⟨s, hs, htake, ?_, ?_⟩
          · simpa [periodicSeq_succ_mod hLne s] using hlt
          · exact (ih (ε.drop (s + 1)).length (by simp [List.length_drop]; omega)
              (ε.drop (s + 1)) rfl).mpr hrun
        · simp only [hlt, ↓reduceIte, hmod] at hrun
          simp at hrun

/-- Decidability of `IsGenZeckendorfCirc L`. -/
instance instDecidablePredIsGenZeckendorfCirc (L : List ℕ) :
    DecidablePred (IsGenZeckendorfCirc L) := fun ε ↦
  if hL : IsPrincipalBlock L then
    decidable_of_iff ((runGenZeck L ⟨0, hL.pos_length⟩ ε).isSome)
      (isGenZeckendorfCirc_iff_runGenZeck hL ε).symm
  else isFalse fun h ↦ hL h.isPrincipalBlock

/-- Decidability of `IsGenZeckendorf L`. -/
instance instDecidablePredIsGenZeckendorf (L : List ℕ) :
    DecidablePred (IsGenZeckendorf L) := fun ε ↦
  inferInstanceAs (Decidable (IsGenZeckendorfCirc L ε ∧ IsCoeffFn ε))

/-- Circular admissibility is closed under taking prefixes. -/
theorem IsGenZeckendorfCirc.take {L ε : List ℕ} (h : IsGenZeckendorfCirc L ε) (s : ℕ) :
    IsGenZeckendorfCirc L (ε.take s) := by
  have hL := h.isPrincipalBlock
  rw [isGenZeckendorfCirc_iff_runGenZeck hL] at h ⊢
  exact runGenZeck_isSome_take h s

/-- Circular admissibility is preserved when appending a zero. -/
theorem IsGenZeckendorfCirc.append_zero {L ε : List ℕ} (h : IsGenZeckendorfCirc L ε) :
    IsGenZeckendorfCirc L (ε ++ [0]) := by
  have hL := h.isPrincipalBlock
  rw [isGenZeckendorfCirc_iff_runGenZeck hL] at h ⊢
  rw [runGenZeck_append]
  cases hrun : runGenZeck L ⟨0, hL.pos_length⟩ ε with
  | none => simp [hrun] at h
  | some u =>
    simp only [Option.bind_some]
    exact runGenZeck_zero_append_iff u

/-- Circular admissibility is preserved when appending trailing zeros. -/
theorem IsGenZeckendorfCirc.append_replicate_zero {L ε : List ℕ}
    (h : IsGenZeckendorfCirc L ε) (m : ℕ) :
    IsGenZeckendorfCirc L (ε ++ List.replicate m 0) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    exact ih.append_zero

/-- Leading zeros do not affect circular admissibility. -/
theorem IsGenZeckendorfCirc.replicate_zero_append_iff {L : List ℕ} (hL : IsPrincipalBlock L)
    (m : ℕ) (ε : List ℕ) :
    IsGenZeckendorfCirc L (List.replicate m 0 ++ ε) ↔ IsGenZeckendorfCirc L ε := by
  rw [isGenZeckendorfCirc_iff_runGenZeck hL, isGenZeckendorfCirc_iff_runGenZeck hL,
    runGenZeck_append]
  have hrep : runGenZeck L ⟨0, hL.pos_length⟩ (List.replicate m 0) =
      some ⟨0, hL.pos_length⟩ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, runGenZeck_cons]
      have h0 : genZeckStep L ⟨0, hL.pos_length⟩ 0 = some ⟨0, hL.pos_length⟩ := by
        simp [genZeckStep, hL.head_pos]
      rw [h0, Option.bind_some, ih]
  rw [hrep, Option.bind_some]

/-- Standard admissibility is closed under taking prefixes. -/
theorem IsGenZeckendorf.take {L ε : List ℕ} (h : IsGenZeckendorf L ε) {s : ℕ} (hs : 1 ≤ s) :
    IsGenZeckendorf L (ε.take s) := by
  refine ⟨h.1.take s, ?_⟩
  rcases ε with _ | ⟨a, t⟩
  · simp at h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp only [List.take_succ_cons, isCoeffFn_cons]
    simpa using h.2

/-- Standard admissibility is preserved when appending trailing zeros. -/
theorem IsGenZeckendorf.append_replicate_zero {L ε : List ℕ} (h : IsGenZeckendorf L ε) (m : ℕ) :
    IsGenZeckendorf L (ε ++ List.replicate m 0) := by
  refine ⟨h.1.append_replicate_zero m, ?_⟩
  rcases ε with _ | ⟨a, t⟩
  · simp at h
  · simpa using h.2

/-- Prepending `L` preserves circular admissibility. -/
theorem isGenZeckendorfCirc_periodic_append_iff {L : List ℕ} (hL : IsPrincipalBlock L)
    (w : List ℕ) :
    IsGenZeckendorfCirc L (truncList (periodicSeq L) L.length ++ w) ↔
      IsGenZeckendorfCirc L w := by
  rw [isGenZeckendorfCirc_iff_runGenZeck hL, isGenZeckendorfCirc_iff_runGenZeck hL,
    runGenZeck_append, runGenZeck_truncList_periodic L hL.pos_length]
  simp only [Nat.mod_self, Option.bind_some]

/-- Every digit of a circularly admissible list is bounded by `L.foldr max 0`. -/
theorem IsGenZeckendorfCirc.getElem_le {L ε : List ℕ} (h : IsGenZeckendorfCirc L ε)
    {i : ℕ} (hi : i < ε.length) :
    ε[i] ≤ L.foldr max 0 := by
  have hL := h.isPrincipalBlock
  rw [isGenZeckendorfCirc_iff_runGenZeck hL] at h
  have htake := runGenZeck_isSome_take h (i + 1)
  rw [list_take_add_one_of_lt hi, runGenZeck_append] at htake
  cases hpre : runGenZeck L ⟨0, hL.pos_length⟩ (ε.take i) with
  | none => simp [hpre] at htake
  | some u =>
    rw [hpre, Option.bind_some, runGenZeck_cons, genZeckStep] at htake
    have hmax : L[u] ≤ L.foldr max 0 := le_foldr_max (List.getElem_mem u.isLt)
    split_ifs at htake with h1 h2
    · exact h1.le.trans hmax
    · exact h2 ▸ hmax
    · simp at htake

/-! ### 3. Fundamental sequence $H_n$ and specializations -/

/-- The $1$-indexed fundamental sequence $H_n$ associated with a principal maximal block `L`:
`H 0 = 0`, `H n = 1 + ∑_{k=1}^{n-1} a_k H_{n-k}` for `1 ≤ n ≤ L.length + 1`, and
`H (n + N) = ∑_{k=1}^{N-1} a_k H_{n+N-k} + (1 + a_N) H_n` for `n ≥ 1`. -/
def fundamentalSeq (L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if _ : n + 1 ≤ L.length + 1 then
      1 + ∑ k : Fin n, L.getD k 0 * fundamentalSeq L (n - k)
    else
      ∑ k : Fin L.length,
        (if (k : ℕ) + 1 = L.length then 1 + L.getD k 0 else L.getD k 0) *
          fundamentalSeq L (n - k)
termination_by n => n

@[simp, grind =]
theorem fundamentalSeq_zero (L : List ℕ) : fundamentalSeq L 0 = 0 := by rw [fundamentalSeq]

@[simp, grind =]
theorem fundamentalSeq_one (L : List ℕ) : fundamentalSeq L 1 = 1 := by
  rw [fundamentalSeq]
  simp

/-- Initial values of `fundamentalSeq L` for `1 ≤ n ≤ L.length + 1`. -/
theorem fundamentalSeq_init (L : List ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ L.length + 1) :
    fundamentalSeq L n =
      1 + ∑ k : Fin (n - 1), L.getD k 0 * fundamentalSeq L (n - 1 - k) := by
  rcases n with _ | m
  · omega
  · rw [fundamentalSeq]
    simp [hn2]

/-- Linear recurrence for `fundamentalSeq L (n + L.length)`. -/
theorem fundamentalSeq_rec {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    fundamentalSeq L (n + L.length) =
      ∑ k : Fin L.length,
        (if (k : ℕ) + 1 = L.length then 1 + L[k] else L[k]) *
          fundamentalSeq L (n + L.length - 1 - k) := by
  have hN := hL.pos_length
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [Nat.add_comm 1 L.length, fundamentalSeq]
    simp only [le_rfl, ↓reduceDIte]
    let last : Fin L.length := ⟨L.length - 1, Nat.sub_lt hN zero_lt_one⟩
    have hlast : last ∈ (Finset.univ : Finset (Fin L.length)) := Finset.mem_univ _
    symm
    simp only [Nat.add_sub_cancel]
    rw [← Finset.add_sum_erase _ _ hlast]
    conv_rhs =>
      rhs
      rw [← Finset.add_sum_erase Finset.univ
        (fun k : Fin L.length ↦ L.getD k 0 * fundamentalSeq L (L.length - k)) hlast]
    have hlast_lhs :
        (if (last : ℕ) + 1 = L.length then 1 + L[last] else L[last]) *
            fundamentalSeq L (L.length - last) =
          L.getD last 0 * fundamentalSeq L (L.length - last) + 1 := by
      have hcond : (last : ℕ) + 1 = L.length := by simp [last]; omega
      have hsub2 : L.length - (last : ℕ) = 1 := by simp [last]; omega
      simp only [hcond, ↓reduceIte, hsub2, fundamentalSeq_one, mul_one,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem last.isLt, Option.getD_some,
        Fin.getElem_fin]
      ring
    have hrest :
        ∑ x ∈ Finset.univ.erase last,
            (if (x : ℕ) + 1 = L.length then 1 + L[x] else L[x]) *
              fundamentalSeq L (L.length - x) =
          ∑ x ∈ Finset.univ.erase last,
            L.getD x 0 * fundamentalSeq L (L.length - x) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : (k : ℕ) + 1 ≠ L.length := by
        intro heq
        exact (Finset.mem_erase.mp hk).1 (Fin.ext (by simp [last]; omega))
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem k.isLt, Option.getD_some, Fin.getElem_fin]
    rw [hlast_lhs, hrest]
    ring
  · rw [show n + L.length = (n + L.length - 1) + 1 by omega, fundamentalSeq]
    have hnot : ¬ (n + L.length - 1 + 1 ≤ L.length + 1) := by omega
    simp only [hnot, ↓reduceDIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [List.getD_eq_getElem?_getD, k.isLt]

/-- Second term `fundamentalSeq L 2 = L[0] + 1`. -/
theorem fundamentalSeq_two {L : List ℕ} (hL : IsPrincipalBlock L) :
    fundamentalSeq L 2 = 1 + L[0]'(hL.pos_length) := by
  rw [fundamentalSeq_init L (by omega) (hL.two_le_length.trans (Nat.le_succ _))]
  simp [List.getD_eq_getElem?_getD, hL.pos_length]

/-- Every term `fundamentalSeq L n` for `1 ≤ n` is at least `1`. -/
theorem one_le_fundamentalSeq {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ fundamentalSeq L n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · omega
    · rw [fundamentalSeq]
      split_ifs with h1
      · omega
      · have hN := hL.pos_length
        let last : Fin L.length := ⟨L.length - 1, Nat.sub_lt hN zero_lt_one⟩
        have hterm := Finset.single_le_sum (f := fun k : Fin L.length ↦
            (if (k : ℕ) + 1 = L.length then 1 + L.getD k 0 else L.getD k 0) *
              fundamentalSeq L (m - k)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ last)
        have hih := ih (m - last) (by omega) (by simp [last]; omega)
        have hcond : (last : ℕ) + 1 = L.length := by simp [last]; omega
        simp only [hcond, ↓reduceIte] at hterm
        have hmul : 1 ≤ (1 + L.getD last 0) * fundamentalSeq L (m - last) :=
          Nat.mul_pos (Nat.add_pos_left zero_lt_one _) hih
        exact hmul.trans hterm

private lemma convList_truncList_eq_sum {α : Type*} [CommSemiring α] (Q : ℕ → ℕ) (m : ℕ)
    (f : ℕ → α) :
    convList (truncList Q m) f = ∑ k : Fin m, (Q (k + 1) : α) * f (m - k) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [truncList_succ, convList_concat, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : m + 1 - (k : ℕ) = m - k + 1 := by omega
    rw [hk]

/-- Maximal periodic prefix convolution plus one equals `fundamentalSeq L (m + 1)`. -/
theorem convList_periodicPrefix_add_one {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ) :
    convList (truncList (periodicSeq L) m) (fundamentalSeq L) + 1 = fundamentalSeq L (m + 1) := by
  have hN := hL.pos_length
  have hLne : L ≠ [] := List.length_pos_iff.mp hN
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m ≤ L.length
    · rw [fundamentalSeq_init L (by omega) (by omega), Nat.add_sub_cancel,
        convList_truncList_eq_sum]
      simp only [Nat.cast_id]
      have hsum : ∑ k : Fin m, periodicSeq L (k + 1) * fundamentalSeq L (m - k) =
          ∑ k : Fin m, L.getD k 0 * fundamentalSeq L (m - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [periodicSeq_succ_mod hLne k]
        simp only [Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hm), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (lt_of_lt_of_le k.isLt hm), Option.getD_some]
      rw [hsum, add_comm]
    · have hm_gt : L.length < m := Nat.lt_of_not_ge hm
      obtain ⟨r, hr_pos, rfl⟩ : ∃ r, 0 < r ∧ m = L.length + r :=
        ⟨m - L.length, by omega, by omega⟩
      have hsplit : truncList (periodicSeq L) (L.length + r) =
          truncList (periodicSeq L) L.length ++ truncList (periodicSeq L) r := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [length_truncList] at hi₁
        rw [getElem_truncList]
        rcases lt_or_ge i L.length with hil | hil
        · rw [List.getElem_append_left (by simpa), getElem_truncList]
        · rw [List.getElem_append_right (by simpa), getElem_truncList]
          simp only [length_truncList]
          rw [show i + 1 = (i - L.length + 1) + L.length by omega,
            periodicSeq_add_length hLne (by omega)]
      rw [hsplit, convList_append, length_truncList]
      have hrec := fundamentalSeq_rec hL (n := r + 1) (by omega)
      rw [show r + 1 + L.length = L.length + r + 1 by omega] at hrec
      rw [hrec]
      have htail : convList (truncList (periodicSeq L) r) (fundamentalSeq L) + 1 =
          fundamentalSeq L (r + 1) := ih r (by omega)
      have hfirst :
          convList (truncList (periodicSeq L) L.length) (fun k ↦ fundamentalSeq L (k + r)) =
            ∑ k : Fin L.length, L[k] * fundamentalSeq L (L.length + r - k) := by
        rw [convList_truncList_eq_sum]
        simp only [Nat.cast_id]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [periodicSeq_succ_mod hLne k]
        simp only [Nat.mod_eq_of_lt k.isLt]
        congr 2
        omega
      rw [add_assoc, htail, hfirst]
      let last : Fin L.length := ⟨L.length - 1, Nat.sub_lt hN zero_lt_one⟩
      have hlast : last ∈ (Finset.univ : Finset (Fin L.length)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hlast]
      have hcond : (last : ℕ) + 1 = L.length := by simp [last]; omega
      have hsub1 : L.length + r - (last : ℕ) = r + 1 := by simp [last]; omega
      have hsub2 : L.length + r + 1 - 1 - (last : ℕ) = r + 1 := by simp [last]; omega
      have hother : ∑ x ∈ Finset.univ.erase last,
            (if (x : ℕ) + 1 = L.length then 1 + L[x] else L[x]) *
              fundamentalSeq L (L.length + r + 1 - 1 - x) =
          ∑ x ∈ Finset.univ.erase last,
            L[x] * fundamentalSeq L (L.length + r - x) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : (k : ℕ) + 1 ≠ L.length := by
          intro heq
          exact (Finset.mem_erase.mp hk).1 (Fin.ext (by simp [last]; omega))
        simp [hne]
      rw [hother]
      simp only [hcond, ↓reduceIte, hsub2, hsub1]
      ring

/-- Strict step inequality `fundamentalSeq L n < fundamentalSeq L (n + 1)` for `1 ≤ n`. -/
theorem fundamentalSeq_lt_succ {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    fundamentalSeq L n < fundamentalSeq L (n + 1) := by
  rcases n with _ | m
  · omega
  · have h1 := convList_periodicPrefix_add_one hL (m + 1)
    have hhead : 0 < L[0]'(hL.pos_length) := hL.head_pos
    have hLne : L ≠ [] := List.length_pos_iff.mp hL.pos_length
    have htake : truncList (periodicSeq L) (m + 1) =
        L[0]'(hL.pos_length) :: (truncList (periodicSeq L) (m + 1)).drop 1 := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rcases i with _ | i
      · rw [getElem_truncList, zero_add, periodicSeq_succ_mod hLne 0]
        simp
      · simp
    rw [htake, convList_cons, List.length_drop, length_truncList, Nat.add_sub_cancel] at h1
    simp only [Nat.cast_id] at h1
    have _hpos : 1 ≤ fundamentalSeq L (m + 1) := one_le_fundamentalSeq hL hn
    have hmul : fundamentalSeq L (m + 1) ≤ L[0]'(hL.pos_length) * fundamentalSeq L (m + 1) :=
      Nat.le_mul_of_pos_left _ hhead
    omega

/-- `fundamentalSeq L` is strictly increasing on `[1, ∞)`. -/
theorem fundamentalSeq_strictMonoOn {L : List ℕ} (hL : IsPrincipalBlock L) :
    StrictMonoOn (fundamentalSeq L) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha' : 1 ≤ a := ha
  clear hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact fundamentalSeq_lt_succ hL ha'
    · exact (ih hlt).trans (fundamentalSeq_lt_succ hL (by omega))

/-- `fundamentalSeq L` is monotone on `[1, ∞)`. -/
theorem fundamentalSeq_monoOn {L : List ℕ} (hL : IsPrincipalBlock L) :
    MonotoneOn (fundamentalSeq L) (Set.Ici 1) := (fundamentalSeq_strictMonoOn hL).monotoneOn

private lemma lt_fundamentalSeq_succ {L : List ℕ} (hL : IsPrincipalBlock L) (n : ℕ) :
    n < fundamentalSeq L (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => exact lt_of_le_of_lt ih (fundamentalSeq_lt_succ hL (by omega))

/-! ### 4. Lexicographic order isomorphism, Zeckendorf theorem, and weak converse -/

private lemma truncList_add (Q : ℕ → ℕ) (a b : ℕ) :
    truncList Q (a + b) = truncList Q a ++ (List.range b).map fun k ↦ Q (a + k + 1) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [length_truncList] at hi₁
  rw [getElem_truncList]
  rcases lt_or_ge i a with hia | hia
  · rw [List.getElem_append_left (by simpa), getElem_truncList]
  · rw [List.getElem_append_right (by simpa)]
    simp only [length_truncList, List.getElem_map, List.getElem_range]
    congr 1
    omega

/-- Strict upper bound `ε * H < H_{ε.length + 1}` for every tuple `ε ∈ ℋ°`. -/
theorem convList_lt_fundamentalSeq_succ {L ε : List ℕ} (h : IsGenZeckendorfCirc L ε) :
    convList ε (fundamentalSeq L) < fundamentalSeq L (ε.length + 1) := by
  have hL := h.isPrincipalBlock
  suffices hlen : ∀ n : ℕ, ∀ ε : List ℕ, ε.length = n → IsGenZeckendorfCirc L ε →
      convList ε (fundamentalSeq L) < fundamentalSeq L (n + 1) from
    hlen ε.length ε rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ε hlen hε
    rw [isGenZeckendorfCirc_def] at hε
    rcases hε with ⟨_, hper | ⟨s, hs, htake, hlt, hdrop⟩⟩
    · have hper' := convList_periodicPrefix_add_one hL n
      rw [hlen] at hper
      rw [hper]
      omega
    · have _hs' : s < n := hlen ▸ hs
      have hsplit : ε = ε.take s ++ (ε[s] :: ε.drop (s + 1)) := by
        have hsp := list_split_at_getElem hs
        simpa only [List.append_assoc, List.singleton_append] using hsp
      have hlen_tail : (ε[s] :: ε.drop (s + 1)).length = n - s := by
        simp [List.length_drop, hlen]
      have hdrop_len : (ε.drop (s + 1)).length = n - s - 1 := by
        simp [List.length_drop, hlen]; omega
      have hih := ih (n - s - 1) (by omega) (ε.drop (s + 1)) hdrop_len hdrop
      have hsub_s : n - s - 1 + 1 = n - s := by omega
      rw [hsub_s] at hih
      have hstep : ε[s] * fundamentalSeq L (n - s) +
            convList (ε.drop (s + 1)) (fundamentalSeq L) <
          periodicSeq L (s + 1) * fundamentalSeq L (n - s) := by
        have hsucc_lt : ε[s] * fundamentalSeq L (n - s) +
              convList (ε.drop (s + 1)) (fundamentalSeq L) <
            (ε[s] + 1) * fundamentalSeq L (n - s) := by
          rw [Nat.succ_mul]
          omega
        exact lt_of_lt_of_le hsucc_lt (Nat.mul_le_mul_right _ hlt)
      have hconv_ε : convList ε (fundamentalSeq L) =
          convList (truncList (periodicSeq L) s) (fun k ↦ fundamentalSeq L (k + (n - s))) +
            (ε[s] * fundamentalSeq L (n - s) +
              convList (ε.drop (s + 1)) (fundamentalSeq L)) := by
        conv_lhs => rw [hsplit]
        rw [convList_append, htake, hlen_tail, convList_cons, List.length_drop, hlen]
        simp only [Nat.cast_id]
        have hlen_eq : n - (s + 1) + 1 = n - s := by omega
        rw [hlen_eq]
      have htrunc : truncList (periodicSeq L) n =
          truncList (periodicSeq L) (s + 1) ++
            (List.range (n - s - 1)).map fun k ↦ periodicSeq L ((s + 1) + k + 1) := by
        rw [← truncList_add]
        congr 1
        omega
      have hprefix_le :
          convList (truncList (periodicSeq L) s) (fun k ↦ fundamentalSeq L (k + (n - s))) +
              periodicSeq L (s + 1) * fundamentalSeq L (n - s) ≤
            convList (truncList (periodicSeq L) n) (fundamentalSeq L) := by
        conv_rhs => rw [htrunc, convList_append]
        rw [List.length_map, List.length_range, truncList_succ, convList_concat]
        simp only [Nat.cast_id]
        have hfun : (fun k ↦ fundamentalSeq L (k + 1 + (n - s - 1))) =
            (fun k ↦ fundamentalSeq L (k + (n - s))) := by
          ext k
          congr 1
          omega
        rw [hfun, show 1 + (n - s - 1) = n - s by omega]
        exact Nat.le_add_right _ _
      have hfull := convList_periodicPrefix_add_one hL n
      omega

private lemma exists_first_lt_of_lex_same_length {ε₁ ε₂ : List ℕ}
    (hlen : ε₁.length = ε₂.length) (hlex : List.Lex (· < ·) ε₁ ε₂) :
    ∃ j : ℕ, ∃ _ : j < ε₁.length, ∃ _ : j < ε₂.length,
      ε₁.take j = ε₂.take j ∧ ε₁[j] < ε₂[j] := by
  induction ε₁ generalizing ε₂ with
  | nil =>
    cases hlex
    simp at hlen
  | cons a t₁ ih =>
    cases ε₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      cases hlex with
      | rel hab => exact ⟨0, by simp, by simp, rfl, hab⟩
      | cons htail =>
        obtain ⟨j, hj₁, hj₂, htake, hlt⟩ := ih (by simpa using hlen) htail
        refine ⟨j + 1, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [htake]
        · simpa using hlt

private lemma convList_lt_of_lex {L ε₁ ε₂ : List ℕ}
    (h₁ : IsGenZeckendorfCirc L ε₁) (h₂ : IsGenZeckendorfCirc L ε₂)
    (hlen : ε₁.length = ε₂.length) (hlex : List.Lex (· < ·) ε₁ ε₂) :
    convList ε₁ (fundamentalSeq L) < convList ε₂ (fundamentalSeq L) := by
  have hL := h₁.isPrincipalBlock
  obtain ⟨j, hj₁, hj₂, htake, hlt⟩ := exists_first_lt_of_lex_same_length hlen hlex
  have hrun₁ := (isGenZeckendorfCirc_iff_runGenZeck hL ε₁).mp h₁
  have hrun₂ := (isGenZeckendorfCirc_iff_runGenZeck hL ε₂).mp h₂
  rw [list_split_at_getElem hj₁, runGenZeck_append, runGenZeck_append] at hrun₁
  rw [list_split_at_getElem hj₂, runGenZeck_append, runGenZeck_append, ← htake] at hrun₂
  cases hpre : runGenZeck L ⟨0, hL.pos_length⟩ (ε₁.take j) with
  | none => simp [hpre] at hrun₁
  | some u =>
    rw [hpre, Option.bind_some, runGenZeck_cons, genZeckStep] at hrun₁ hrun₂
    simp only [Fin.getElem_fin] at hrun₁ hrun₂
    have hle_u : ε₂[j] ≤ L[u.1] := by
      by_contra hgt
      have hnot_lt : ¬ ε₂[j] < L[u.1] := by omega
      have hnot_eq : ε₂[j] ≠ L[u.1] := by omega
      simp [hnot_lt, hnot_eq] at hrun₂
    have hlt_u : ε₁[j] < L[u.1] := lt_of_lt_of_le hlt hle_u
    simp only [hlt_u, ↓reduceIte, Option.bind_some] at hrun₁
    have hdrop₁ : IsGenZeckendorfCirc L (ε₁.drop (j + 1)) :=
      (isGenZeckendorfCirc_iff_runGenZeck hL _).mpr hrun₁
    have hdrop_lt := convList_lt_fundamentalSeq_succ hdrop₁
    rw [List.length_drop] at hdrop_lt
    have hsplit₁ : ε₁ = ε₁.take j ++ (ε₁[j] :: ε₁.drop (j + 1)) := by
      have hsp := list_split_at_getElem hj₁
      simpa only [List.append_assoc, List.singleton_append] using hsp
    have hsplit₂ : ε₂ = ε₂.take j ++ (ε₂[j] :: ε₂.drop (j + 1)) := by
      have hsp := list_split_at_getElem hj₂
      simpa only [List.append_assoc, List.singleton_append] using hsp
    have htail_len₁ : (ε₁[j] :: ε₁.drop (j + 1)).length = ε₁.length - j := by
      simp [List.length_drop]
    have htail_len₂ : (ε₂[j] :: ε₂.drop (j + 1)).length = ε₁.length - j := by
      simp [List.length_drop, ← hlen]
    have hsub_len : ε₁.length - (j + 1) + 1 = ε₁.length - j := by omega
    rw [hsub_len] at hdrop_lt
    conv_lhs => rw [hsplit₁]
    conv_rhs => rw [hsplit₂]
    rw [convList_append, convList_append, htail_len₁, htail_len₂, htake,
      convList_cons, convList_cons, List.length_drop, List.length_drop, ← hlen, hsub_len]
    simp only [Nat.cast_id]
    have h1 : ε₁[j] * fundamentalSeq L (ε₁.length - j) +
          convList (ε₁.drop (j + 1)) (fundamentalSeq L) <
        (ε₁[j] + 1) * fundamentalSeq L (ε₁.length - j) := by
      rw [Nat.succ_mul]
      omega
    have h2 : (ε₁[j] + 1) * fundamentalSeq L (ε₁.length - j) ≤
        ε₂[j] * fundamentalSeq L (ε₁.length - j) :=
      Nat.mul_le_mul_right _ hlt
    omega

/-- Reversed convolution with `fundamentalSeq L` preserves and reflects the lexicographical order
on equal-length tuples in `ℋ°`. -/
theorem convList_lt_iff_lex {L ε₁ ε₂ : List ℕ}
    (h₁ : IsGenZeckendorfCirc L ε₁) (h₂ : IsGenZeckendorfCirc L ε₂)
    (hlen : ε₁.length = ε₂.length) :
    convList ε₁ (fundamentalSeq L) < convList ε₂ (fundamentalSeq L) ↔
      List.Lex (· < ·) ε₁ ε₂ := by
  constructor
  · intro hlt
    rcases lt_trichotomy ε₁ ε₂ with h | rfl | h
    · exact h
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (lt_asymm hlt (convList_lt_of_lex h₂ h₁ hlen.symm h))
  · exact convList_lt_of_lex h₁ h₂ hlen

/-- Reversed convolution with `fundamentalSeq L` is strictly monotone wrt `<` on equal-length
tuples in `ℋ°`. -/
theorem convList_lt_iff {L ε₁ ε₂ : List ℕ}
    (h₁ : IsGenZeckendorfCirc L ε₁) (h₂ : IsGenZeckendorfCirc L ε₂)
    (hlen : ε₁.length = ε₂.length) :
    convList ε₁ (fundamentalSeq L) < convList ε₂ (fundamentalSeq L) ↔ ε₁ < ε₂ :=
  convList_lt_iff_lex h₁ h₂ hlen

/-- Reversed convolution with `fundamentalSeq L` is injective on equal-length tuples in `ℋ°`. -/
theorem convList_eq_iff {L ε₁ ε₂ : List ℕ}
    (h₁ : IsGenZeckendorfCirc L ε₁) (h₂ : IsGenZeckendorfCirc L ε₂)
    (hlen : ε₁.length = ε₂.length) :
    convList ε₁ (fundamentalSeq L) = convList ε₂ (fundamentalSeq L) ↔ ε₁ = ε₂ := by
  constructor
  · intro heq
    rcases lt_trichotomy ε₁ ε₂ with h | rfl | h
    · exact False.elim (ne_of_lt ((convList_lt_iff h₁ h₂ hlen).mpr h) heq)
    · rfl
    · exact False.elim (ne_of_gt ((convList_lt_iff h₂ h₁ hlen.symm).mpr h) heq)
  · rintro rfl; rfl

/-- Surjectivity of `convList · (fundamentalSeq L)` from `ℋ°_m` onto `[0, H_{m+1})`. -/
theorem exists_genZeckCirc_convList_eq {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∀ m n : ℕ, n < fundamentalSeq L (m + 1) →
      ∃ ε : List ℕ, IsGenZeckendorfCirc L ε ∧ ε.length = m ∧
        convList ε (fundamentalSeq L) = n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hn
    by_cases htop : n + 1 = fundamentalSeq L (m + 1)
    · refine ⟨truncList (periodicSeq L) m, isGenZeckendorfCirc_periodic hL m,
        length_truncList _ _, ?_⟩
      have hper := convList_periodicPrefix_add_one hL m
      omega
    · have hfull := convList_periodicPrefix_add_one hL m
      have _hm_pos : 0 < m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [zero_add, fundamentalSeq_one] at hn htop
          omega
        · exact Nat.pos_of_ne_zero hm0
      let S : ℕ → ℕ := fun k ↦
        convList (truncList (periodicSeq L) k) (fun t ↦ fundamentalSeq L (t + (m - k)))
      have hS0 : S 0 = 0 := by simp [S]
      have hSm : S m = convList (truncList (periodicSeq L) m) (fundamentalSeq L) := by
        simp [S]
      have hn_lt_Sm : n < S m := by omega
      let k := Nat.find (⟨m, hn_lt_Sm⟩ : ∃ k, n < S k)
      have hk_spec : n < S k := Nat.find_spec (⟨m, hn_lt_Sm⟩ : ∃ k, n < S k)
      have hk_le : k ≤ m := Nat.find_le hn_lt_Sm
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', hS0] at hk_spec
        omega
      let s := k - 1
      have hs_lt : s < m := by omega
      have hSs_le : S s ≤ n := not_lt.mp (Nat.find_min (⟨m, hn_lt_Sm⟩ : ∃ k, n < S k) (by omega))
      have hS_step : S (s + 1) =
          S s + periodicSeq L (s + 1) * fundamentalSeq L (m - s) := by
        simp only [S, truncList_succ, convList_concat, Nat.cast_id]
        have hsub : 1 + (m - (s + 1)) = m - s := by omega
        have hfun : (fun t ↦ fundamentalSeq L (t + 1 + (m - (s + 1)))) =
            (fun t ↦ fundamentalSeq L (t + (m - s))) := by
          ext t; congr 1; omega
        rw [hsub, hfun]
      have hk_eq : s + 1 = k := by omega
      have hn_lt_next : n < S s + periodicSeq L (s + 1) * fundamentalSeq L (m - s) := by
        rw [← hS_step, hk_eq]; exact hk_spec
      have hH_pos : 0 < fundamentalSeq L (m - s) := one_le_fundamentalSeq hL (by omega)
      let d := (n - S s) / fundamentalSeq L (m - s)
      let r := (n - S s) % fundamentalSeq L (m - s)
      have hd_lt : d < periodicSeq L (s + 1) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hr_lt : r < fundamentalSeq L ((m - s - 1) + 1) := by
        rw [show m - s - 1 + 1 = m - s by omega]
        exact Nat.mod_lt _ hH_pos
      obtain ⟨ε', hε', hε'_len, hε'_conv⟩ := ih (m - s - 1) (by omega) r hr_lt
      refine ⟨truncList (periodicSeq L) s ++ (d :: ε'), ?_, ?_, ?_⟩
      · rw [isGenZeckendorfCirc_iff_runGenZeck hL, runGenZeck_append,
          runGenZeck_truncList_periodic L hL.pos_length]
        simp only [Option.bind_some, runGenZeck_cons, genZeckStep, Fin.getElem_fin]
        have hLne : L ≠ [] := List.length_pos_iff.mp hL.pos_length
        have hd_lt' : d < L[s % L.length]'(Nat.mod_lt _ hL.pos_length) := by
          simpa [periodicSeq_succ_mod hLne s] using hd_lt
        simp only [hd_lt', ↓reduceIte, Option.bind_some]
        exact (isGenZeckendorfCirc_iff_runGenZeck hL _).mp hε'
      · simp [length_truncList, hε'_len]; omega
      · rw [convList_append, List.length_cons, hε'_len, convList_cons, hε'_len, hε'_conv]
        simp only [Nat.cast_id]
        have hlen_sub' : m - s - 1 + 1 = m - s := by omega
        rw [hlen_sub']
        have hSs_add := Nat.div_add_mod (n - S s) (fundamentalSeq L (m - s))
        change S s + (d * fundamentalSeq L (m - s) + r) = n
        rw [mul_comm d (fundamentalSeq L (m - s)), hSs_add]
        omega

/-- Order isomorphism between length-`m` tuples in `ℋ°` (with `<ₗₑₓ`) and `Fin (H_{m+1})`. -/
noncomputable def convListCircOrderIso {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ) :
    {ε : List ℕ // IsGenZeckendorfCirc L ε ∧ ε.length = m} ≃o Fin (fundamentalSeq L (m + 1)) where
  toFun x := ⟨convList x.1 (fundamentalSeq L),
    lt_of_lt_of_eq (convList_lt_fundamentalSeq_succ x.2.1)
      (congrArg (fundamentalSeq L) (by rw [x.2.2]))⟩
  invFun y :=
    let h := exists_genZeckCirc_convList_eq hL m y.1 y.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  left_inv x := by
    apply Subtype.ext
    have hlt : convList x.1 (fundamentalSeq L) < fundamentalSeq L (m + 1) :=
      lt_of_lt_of_eq (convList_lt_fundamentalSeq_succ x.2.1)
        (congrArg (fundamentalSeq L) (by rw [x.2.2]))
    have h :=
      (exists_genZeckCirc_convList_eq hL m (convList x.1 (fundamentalSeq L)) hlt).choose_spec
    exact (convList_eq_iff h.1 x.2.1 (h.2.1.trans x.2.2.symm)).mp h.2.2
  right_inv y := by
    apply Fin.ext
    exact (exists_genZeckCirc_convList_eq hL m y.1 y.2).choose_spec.2.2
  map_rel_iff' {a b} := by
    rw [Fin.le_def, ← not_lt, ← not_lt]
    exact not_congr (convList_lt_iff b.2.1 a.2.1 (b.2.2.trans a.2.2.symm))

@[simp] theorem convListCircOrderIso_apply {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ)
    (x : {ε : List ℕ // IsGenZeckendorfCirc L ε ∧ ε.length = m}) :
    (convListCircOrderIso hL m x : ℕ) = convList x.1 (fundamentalSeq L) := by rfl

/-- Characterization of `ℋ_m ⊆ ℋ°_m` (`ε[0] > 0`) by `H_m ≤ ε * H` for `m ≥ 1`. -/
theorem isGenZeckendorf_iff_fundamentalSeq_le {L : List ℕ} (hL : IsPrincipalBlock L) {m : ℕ}
    (hm : 1 ≤ m) {ε : List ℕ} (hε : IsGenZeckendorfCirc L ε) (hlen : ε.length = m) :
    IsGenZeckendorf L ε ↔ fundamentalSeq L m ≤ convList ε (fundamentalSeq L) := by
  constructor
  · rintro ⟨_, hcoeff⟩
    rcases ε with _ | ⟨a, t⟩
    · simp at hlen; omega
    · simp only [isCoeffFn_cons] at hcoeff
      simp only [List.length_cons] at hlen
      rw [convList_cons, show t.length + 1 = m by omega]
      have ha : 1 ≤ a := hcoeff
      have hmul : fundamentalSeq L m ≤ a * fundamentalSeq L m := Nat.le_mul_of_pos_left _ ha
      exact hmul.trans (Nat.le_add_right _ _)
  · intro hle
    refine ⟨hε, ?_⟩
    rcases ε with _ | ⟨a, t⟩
    · simp at hlen; omega
    · simp only [isCoeffFn_cons]
      by_contra ha0
      have ha_zero : a = 0 := by omega
      subst ha_zero
      have ht : IsGenZeckendorfCirc L t :=
        (IsGenZeckendorfCirc.replicate_zero_append_iff hL 1 t).mp (by simpa using hε)
      have hlt := convList_lt_fundamentalSeq_succ ht
      simp only [List.length_cons] at hlen
      rw [convList_cons, Nat.cast_zero, zero_mul, zero_add] at hle
      rw [show t.length + 1 = m by omega] at hlt
      omega

/-- Order isomorphism between length-`m` tuples in `ℋ` (`m ≥ 1`) and `Set.Ico (H_m) (H_{m+1})`. -/
noncomputable def convListOrderIso {L : List ℕ} (hL : IsPrincipalBlock L) {m : ℕ} (hm : 1 ≤ m) :
    {ε : List ℕ // IsGenZeckendorf L ε ∧ ε.length = m} ≃o
      Set.Ico (fundamentalSeq L m) (fundamentalSeq L (m + 1)) where
  toFun x :=
    ⟨convList x.1 (fundamentalSeq L),
      (isGenZeckendorf_iff_fundamentalSeq_le hL hm x.2.1.1 x.2.2).mp x.2.1,
      lt_of_lt_of_eq (convList_lt_fundamentalSeq_succ x.2.1.1)
        (congrArg (fundamentalSeq L) (by rw [x.2.2]))⟩
  invFun y :=
    let h := exists_genZeckCirc_convList_eq hL m y.1 y.2.2
    have hge : fundamentalSeq L m ≤ convList h.choose (fundamentalSeq L) := by
      rw [h.choose_spec.2.2]; exact y.2.1
    have hcoeff : IsGenZeckendorf L h.choose :=
      (isGenZeckendorf_iff_fundamentalSeq_le hL hm h.choose_spec.1 h.choose_spec.2.1).mpr hge
    ⟨h.choose, hcoeff, h.choose_spec.2.1⟩
  left_inv x := by
    apply Subtype.ext
    have hlt : convList x.1 (fundamentalSeq L) < fundamentalSeq L (m + 1) :=
      lt_of_lt_of_eq (convList_lt_fundamentalSeq_succ x.2.1.1)
        (congrArg (fundamentalSeq L) (by rw [x.2.2]))
    have h :=
      (exists_genZeckCirc_convList_eq hL m (convList x.1 (fundamentalSeq L)) hlt).choose_spec
    exact (convList_eq_iff h.1 x.2.1.1 (h.2.1.trans x.2.2.symm)).mp h.2.2
  right_inv y := by
    apply Subtype.ext
    exact (exists_genZeckCirc_convList_eq hL m y.1 y.2.2).choose_spec.2.2
  map_rel_iff' {a b} := by
    change convList a.1 (fundamentalSeq L) ≤ convList b.1 (fundamentalSeq L) ↔ a.1 ≤ b.1
    rw [← not_lt, ← not_lt]
    exact not_congr (convList_lt_iff b.2.1.1 a.2.1.1 (b.2.2.trans a.2.2.symm))

@[simp] theorem convListOrderIso_apply {L : List ℕ} (hL : IsPrincipalBlock L) {m : ℕ} (hm : 1 ≤ m)
    (x : {ε : List ℕ // IsGenZeckendorf L ε ∧ ε.length = m}) :
    (convListOrderIso hL hm x : ℕ) = convList x.1 (fundamentalSeq L) := by rfl

private def icoEquivFin (a b : ℕ) : Set.Ico a b ≃ Fin (b - a) where
  toFun x := ⟨x.1 - a, by have ⟨_, hxb⟩ := Set.mem_Ico.mp x.2; omega⟩
  invFun y := ⟨a + y.1, Set.mem_Ico.mpr ⟨by omega, by have := y.isLt; omega⟩⟩
  left_inv x := by apply Subtype.ext; dsimp; have ⟨hax, _⟩ := Set.mem_Ico.mp x.2; omega
  right_inv y := by apply Fin.ext; simp

/-- Cardinality of the finite type `{ε : List ℕ // IsGenZeckendorfCirc L ε ∧ ε.length = m}`. -/
theorem card_genZeckCirc {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ) :
    Nat.card {ε : List ℕ // IsGenZeckendorfCirc L ε ∧ ε.length = m} =
      fundamentalSeq L (m + 1) := by
  rw [Nat.card_congr (convListCircOrderIso hL m).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Cardinality of the finite type `{ε : List ℕ // IsGenZeckendorf L ε ∧ ε.length = m}` for
`m ≥ 1`. -/
theorem card_genZeck {L : List ℕ} (hL : IsPrincipalBlock L) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {ε : List ℕ // IsGenZeckendorf L ε ∧ ε.length = m} =
      fundamentalSeq L (m + 1) - fundamentalSeq L m := by
  rw [Nat.card_congr ((convListOrderIso hL hm).toEquiv.trans (icoEquivFin _ _)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Generalized Zeckendorf Theorem**: for a principal maximal block `L`, every integer `n ≥ 1`
admits a unique coefficient tuple `ε ∈ ℋ` such that `ε * H = n`. -/
theorem existsUnique_genZeckRep {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    ∃! ε : List ℕ, IsGenZeckendorf L ε ∧ convList ε (fundamentalSeq L) = n := by
  have hex_m : ∃ m : ℕ, n < fundamentalSeq L (m + 1) := ⟨n, lt_fundamentalSeq_succ hL n⟩
  let m := Nat.find hex_m
  have hm_lt : n < fundamentalSeq L (m + 1) := Nat.find_spec hex_m
  have hm_ge : fundamentalSeq L m ≤ n := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; simp
    · have hmin := Nat.find_min hex_m (by omega : m - 1 < m)
      rw [show m - 1 + 1 = m by omega] at hmin
      exact not_lt.mp hmin
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', zero_add, fundamentalSeq_one] at hm_lt
    omega
  let y : Set.Ico (fundamentalSeq L m) (fundamentalSeq L (m + 1)) := ⟨n, hm_ge, hm_lt⟩
  let x := (convListOrderIso hL hm_pos).symm y
  have hx_val : (convListOrderIso hL hm_pos x : ℕ) = y.1 :=
    congrArg Subtype.val ((convListOrderIso hL hm_pos).apply_symm_apply y)
  have hx_conv : convList x.1 (fundamentalSeq L) = n := by
    simpa [y] using hx_val
  refine ⟨x.1, ⟨x.2.1, hx_conv⟩, ?_⟩
  rintro ε ⟨hε, hconv⟩
  have hε_pos : 1 ≤ ε.length := by
    rcases ε with _ | _
    · simp at hε
    · simp
  have hε_ge : fundamentalSeq L ε.length ≤ n :=
    hconv ▸ (isGenZeckendorf_iff_fundamentalSeq_le hL hε_pos hε.1 rfl).mp hε
  have hε_lt : n < fundamentalSeq L (ε.length + 1) :=
    hconv ▸ convList_lt_fundamentalSeq_succ hε.1
  have hlen_eq : ε.length = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := (fundamentalSeq_monoOn hL) (by omega : 1 ≤ ε.length + 1) hm_pos
        (by omega : ε.length + 1 ≤ m)
      omega
    · have hle := (fundamentalSeq_monoOn hL) (by omega : 1 ≤ m + 1) hε_pos
        (by omega : m + 1 ≤ ε.length)
      omega
  exact (convList_eq_iff hε.1 x.2.1.1 (hlen_eq.trans x.2.2.symm)).mp (hconv.trans hx_conv.symm)

/-- The canonical `ℋ`-representation `genZeckRep L n` of a positive integer `n ≥ 1` under the
principal maximal block `L` (returning `[]` if `¬ IsPrincipalBlock L` or `n = 0`). -/
noncomputable def genZeckRep (L : List ℕ) (n : ℕ) : List ℕ :=
  if h : IsPrincipalBlock L ∧ 1 ≤ n then
    Classical.choose (existsUnique_genZeckRep h.1 h.2).exists
  else []

theorem genZeckRep_def (L : List ℕ) (n : ℕ) :
    genZeckRep L n =
      if h : IsPrincipalBlock L ∧ 1 ≤ n then
        Classical.choose (existsUnique_genZeckRep h.1 h.2).exists
      else [] := by rfl

/-- `genZeckRep L n` belongs to `ℋ` whenever `IsPrincipalBlock L` and `1 ≤ n`. -/
theorem isGenZeckendorf_genZeckRep {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    IsGenZeckendorf L (genZeckRep L n) := by
  simp only [genZeckRep_def, show IsPrincipalBlock L ∧ 1 ≤ n from ⟨hL, hn⟩]
  exact (Classical.choose_spec (existsUnique_genZeckRep hL hn).exists).1

/-- `convList (genZeckRep L n) (fundamentalSeq L) = n` whenever `IsPrincipalBlock L` and `1 ≤ n`.
-/
@[simp] theorem convList_genZeckRep {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    convList (genZeckRep L n) (fundamentalSeq L) = n := by
  simp only [genZeckRep_def, show IsPrincipalBlock L ∧ 1 ≤ n from ⟨hL, hn⟩]
  exact (Classical.choose_spec (existsUnique_genZeckRep hL hn).exists).2

/-- Uniqueness characterization of `genZeckRep L n`. -/
theorem genZeckRep_eq_iff {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n)
    {ε : List ℕ} :
    genZeckRep L n = ε ↔ IsGenZeckendorf L ε ∧ convList ε (fundamentalSeq L) = n := by
  constructor
  · rintro rfl
    exact ⟨isGenZeckendorf_genZeckRep hL hn, convList_genZeckRep hL hn⟩
  · intro hε
    exact (existsUnique_genZeckRep hL hn).unique
      ⟨isGenZeckendorf_genZeckRep hL hn, convList_genZeckRep hL hn⟩ hε

/-- Length of `genZeckRep L n` for `n ∈ [H_m, H_{m+1})` (`m ≥ 1`). -/
theorem length_genZeckRep_of_mem_Ico {L : List ℕ} (hL : IsPrincipalBlock L) {m n : ℕ}
    (hm : 1 ≤ m) (hn : n ∈ Set.Ico (fundamentalSeq L m) (fundamentalSeq L (m + 1))) :
    (genZeckRep L n).length = m := by
  let x := (convListOrderIso hL hm).symm ⟨n, hn⟩
  have hx_val : (convListOrderIso hL hm x : ℕ) = (⟨n, hn⟩ : Set.Ico _ _).1 :=
    congrArg Subtype.val ((convListOrderIso hL hm).apply_symm_apply ⟨n, hn⟩)
  have hconv : convList x.1 (fundamentalSeq L) = n := hx_val
  have h1n : 1 ≤ n := (one_le_fundamentalSeq hL hm).trans hn.1
  have heq : genZeckRep L n = x.1 := (genZeckRep_eq_iff hL h1n).mpr ⟨x.2.1, hconv⟩
  rw [heq, x.2.2]

/-- **Weak Converse of the Generalized Zeckendorf Theorem**: if a strictly increasing sequence
`G : ℕ → ℕ` of positive integers gives unique `ℋ`-expansions for every `n ≥ 1`, then
`G n = fundamentalSeq L n` for all `n ≥ 1`. -/
theorem eq_fundamentalSeq_of_unique {L : List ℕ} (hL : IsPrincipalBlock L) {G : ℕ → ℕ}
    (hG_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ G n) (hG_mono : StrictMonoOn G (Set.Ici 1))
    (hG_uniq : ∀ n : ℕ, 1 ≤ n → ∃! ε : List ℕ, IsGenZeckendorf L ε ∧ convList ε G = n) :
    ∀ n : ℕ, 1 ≤ n → G n = fundamentalSeq L n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hlt_eq : ∀ ε : List ℕ, IsGenZeckendorf L ε → ε.length < m →
        convList ε G = convList ε (fundamentalSeq L) := by
      intro ε _ hlen
      simp only [convList, Nat.cast_id]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx1 : 1 ≤ ε.length - (k : ℕ) := by omega
      have hidx2 : ε.length - (k : ℕ) < m := by omega
      rw [ih (ε.length - k) hidx2 hidx1]
    let ε₁ : List ℕ := [1] ++ List.replicate (m - 1) 0
    have hε₁_unit : IsGenZeckendorf L [1] := by
      refine ⟨(isGenZeckendorfCirc_iff_runGenZeck hL [1]).mpr ?_, by simp⟩
      simp only [runGenZeck_cons, genZeckStep, Fin.getElem_fin, runGenZeck_nil]
      have h0 : 0 < L[0]'(hL.pos_length) := hL.head_pos
      by_cases h1 : 1 < L[0]'(hL.pos_length)
      · simp [h1]
      · have h1' : L[0]'(hL.pos_length) = 1 := by omega
        simp [h1']
    have hε₁ : IsGenZeckendorf L ε₁ := hε₁_unit.append_replicate_zero (m - 1)
    have hε₁_len : ε₁.length = m := by simp [ε₁]; omega
    have hrep_zero : convList (List.replicate (m - 1) 0) G = 0 := by
      simpa using convList_replicate_zero_append (m - 1) [] G
    have hε₁_conv : convList ε₁ G = G m := by
      simp only [ε₁, convList_append, List.length_replicate, convList_singleton, hrep_zero,
        Nat.cast_one, one_mul, add_zero]
      congr 1; omega
    have hHm_le_Gm : fundamentalSeq L m ≤ G m := by
      by_contra hlt
      have _hlt' : G m < fundamentalSeq L m := by omega
      have hGm_pos : 1 ≤ G m := hG_pos m hm
      set ε₂ := genZeckRep L (G m)
      have hε₂ : IsGenZeckendorf L ε₂ := isGenZeckendorf_genZeckRep hL hGm_pos
      have hε₂_conv : convList ε₂ (fundamentalSeq L) = G m := convList_genZeckRep hL hGm_pos
      have hε₂_ne : ε₂ ≠ [] := fun h ↦ by rw [h] at hε₂; simp at hε₂
      have hε₂_pos : 1 ≤ ε₂.length := List.length_pos_iff.mpr hε₂_ne
      have hε₂_ge : fundamentalSeq L ε₂.length ≤ G m :=
        hε₂_conv ▸ (isGenZeckendorf_iff_fundamentalSeq_le hL hε₂_pos hε₂.1 rfl).mp hε₂
      have hε₂_lt_m : ε₂.length < m := by
        by_contra hm_le
        have hmono := fundamentalSeq_monoOn hL hm hε₂_pos (by omega : m ≤ ε₂.length)
        omega
      have hε₂_G : convList ε₂ G = G m := (hlt_eq ε₂ hε₂ hε₂_lt_m).trans hε₂_conv
      have heq := (hG_uniq (G m) hGm_pos).unique ⟨hε₂, hε₂_G⟩ ⟨hε₁, hε₁_conv⟩
      dsimp only [ε₂] at heq hε₂_lt_m
      rw [heq, hε₁_len] at hε₂_lt_m
      omega
    have hGm_le_Hm : G m ≤ fundamentalSeq L m := by
      obtain ⟨ε₃, ⟨hε₃, hε₃_conv⟩, _⟩ := hG_uniq (fundamentalSeq L m) (one_le_fundamentalSeq hL hm)
      have hm_le_ε₃ : m ≤ ε₃.length := by
        by_contra hlt
        have hlt' : ε₃.length < m := Nat.lt_of_not_ge hlt
        have heq_conv := hlt_eq ε₃ hε₃ hlt'
        have hlt_Hm : convList ε₃ (fundamentalSeq L) < fundamentalSeq L m :=
          (convList_lt_fundamentalSeq_succ hε₃.1).trans_le
            (fundamentalSeq_monoOn hL (Set.mem_Ici.mpr (by omega)) hm hlt')
        rw [← heq_conv, hε₃_conv] at hlt_Hm
        exact lt_irrefl _ hlt_Hm
      rcases ε₃ with _ | ⟨c, t⟩
      · simp at hε₃
      · have hc : 1 ≤ c := Nat.succ_le_of_lt (by simpa using hε₃.2)
        simp only [List.length_cons] at hm_le_ε₃
        have hconv_ge : G (t.length + 1) ≤ convList (c :: t) G := by
          rw [convList_cons]
          simp only [Nat.cast_id]
          exact (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)
        have hG_mono_le : G m ≤ G (t.length + 1) :=
          hG_mono.monotoneOn hm (Set.mem_Ici.mpr (Nat.le_add_left 1 _)) hm_le_ε₃
        rw [hε₃_conv] at hconv_ge
        exact hG_mono_le.trans hconv_ge
    exact le_antisymm hGm_le_Hm hHm_le_Gm

/-- The Fibonacci principal maximal block `[1, 0]` satisfies `IsPrincipalBlock`. -/
theorem isPrincipalBlock_fib : IsPrincipalBlock [1, 0] := by simp [IsPrincipalBlock]

/-- For `L = [1, 0]`, `fundamentalSeq [1, 0] n` equals the shifted Fibonacci number
`Nat.fib (n + 1)` for all `n ≥ 1`. -/
theorem fundamentalSeq_fib {n : ℕ} (hn : 1 ≤ n) :
    fundamentalSeq [1, 0] n = Nat.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · simp [Nat.fib_two]
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp [fundamentalSeq_two isPrincipalBlock_fib, Nat.fib_add_two]
      · have hrec := fundamentalSeq_rec isPrincipalBlock_fib (n := k) (by omega)
        simp only [List.length_cons, List.length_nil, Fin.sum_univ_two, Fin.val_zero,
          Fin.val_one, Nat.reduceAdd, OfNat.one_ne_ofNat, ↓reduceIte, Fin.getElem_fin] at hrec
        have hsub1 : k + 2 - 1 - 0 = k + 1 := by omega
        have hsub2 : k + 2 - 1 - 1 = k := by omega
        rw [hsub1, hsub2, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)] at hrec
        simp only [List.getElem_cons_zero, one_mul, List.getElem_cons_succ, add_zero] at hrec
        rw [hrec, add_comm (Nat.fib (k + 2)), ← Nat.fib_add_two]

/-- For any base `b ≥ 2`, the block `[b - 1, b - 1]` satisfies `IsPrincipalBlock`. -/
theorem isPrincipalBlock_base {b : ℕ} (hb : 2 ≤ b) : IsPrincipalBlock [b - 1, b - 1] := by
  simp [IsPrincipalBlock]; omega

/-- For `L = [b - 1, b - 1]` (`b ≥ 2`), `fundamentalSeq L n = b ^ (n - 1)` for all `n ≥ 1`. -/
theorem fundamentalSeq_base {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    fundamentalSeq [b - 1, b - 1] n = b ^ (n - 1) := by
  have hL := isPrincipalBlock_base hb
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · simp
    · rcases eq_or_ne k 0 with rfl | hk0
      · rw [fundamentalSeq_two hL]
        simp only [List.getElem_cons_zero, Nat.add_sub_cancel_left, pow_one]
        omega
      · have hrec := fundamentalSeq_rec hL (n := k) (by omega)
        simp only [List.length_cons, List.length_nil, Fin.sum_univ_two, Fin.val_zero,
          Fin.val_one, Nat.reduceAdd, OfNat.one_ne_ofNat, ↓reduceIte, Fin.getElem_fin] at hrec
        have hsub1 : k + 2 - 1 - 0 = k + 1 := by omega
        have hsub2 : k + 2 - 1 - 1 = k := by omega
        rw [hsub1, hsub2, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)] at hrec
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_sub_cancel] at hrec
        rw [hrec]
        have hb1 : 1 + (b - 1) = b := by omega
        have hmul : (b - 1) * b ^ k + b * b ^ (k - 1) = b ^ (k + 1) := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
          simp only [Nat.add_sub_cancel]
          have : b ^ (k' + 1) = b * b ^ k' := by rw [pow_succ']
          zify [show 1 ≤ b by omega]
          ring
        rw [hb1, hmul, Nat.add_sub_cancel]

end PaperLib.GeneralizedZeckendorf
