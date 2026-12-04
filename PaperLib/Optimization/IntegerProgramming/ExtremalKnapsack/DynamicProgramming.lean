module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.Structure

import PaperLib.Computability.Complexity.BinaryArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Canonical Binary Encoding and Exact Weight-Indexed Knapsack Dynamic Programming

Canonical binary encodings for extremal knapsack instances and exact pseudo-polynomial
weight-indexed dynamic programming algorithms for minimum-cost maximal packing and maximum-profit
minimal cover.

## Main declarations

- **Binary encoding**: `Optimization.ExtremalKnapsackInstance`,
  `Optimization.encodeExtremalKnapsack`, `Optimization.encodeExtremalKnapsack_def`,
  `Optimization.encodeExtremalKnapsackTuple`, `Optimization.encodeExtremalKnapsackTuple_def`,
  `Optimization.encodeExtremalKnapsackBase`, `Optimization.encodeExtremalKnapsackBase_def`,
  `Optimization.encodeExtremalKnapsack_injective`,
  `Optimization.length_le_length_encodeExtremalKnapsack`,
  `Optimization.log_bound_le_length_encodeExtremalKnapsack`,
  `Optimization.log_weight_le_length_encodeExtremalKnapsack`,
  `Optimization.log_value_le_length_encodeExtremalKnapsack`.
- **Stable rank & DP primitives**: `Optimization.stableRank`, `Optimization.stableRank_def`,
  `Optimization.itemAtRank`, `Optimization.itemAtRank_def`, `Optimization.card_fin_lt`,
  `Optimization.stableRank_eq_sort_symm`, `Optimization.itemAtRank_eq_sort`,
  `Optimization.betterOpt`, `Optimization.betterOpt_def`, `Optimization.dpLayer`,
  `Optimization.dpLayer_def`, `Optimization.dpLayer_zero`, `Optimization.dpLayer_succ`,
  `Optimization.pickBestOpt`, `Optimization.pickBestOpt_def`, `Optimization.pickBestOpt_nil`,
  `Optimization.pickBestOpt_cons`, `Optimization.dpLayer_spec`,
  `Optimization.pickBestOpt_some_mem`, `Optimization.mem_pickBestOpt_opt`,
  `Optimization.mem_pickBestOpt_range`, `Optimization.suff_sort_eq`,
  `Optimization.disj_pref_of_sub_suff`, `Optimization.notMem_of_sub_suff`.
- **Exact DP solvers & optimality**: `Optimization.exactPackCell`,
  `Optimization.exactPackCell_def`, `Optimization.exactCoverCell`,
  `Optimization.exactCoverCell_def`, `Optimization.exactPackDP`, `Optimization.exactPackDP_def`,
  `Optimization.exactPackDP_of_totalWeight_le`, `Optimization.exactPackDPSol`,
  `Optimization.exactPackDPSol_def`, `Optimization.exactPackDPSol_of_totalWeight_le`,
  `Optimization.exactCoverDP`, `Optimization.exactCoverDP_def`, `Optimization.exactCoverDP_zero`,
  `Optimization.exactCoverDPSol`, `Optimization.exactCoverDPSol_def`,
  `Optimization.exactCoverDPSol_zero`, `Optimization.pack_cell_sound`,
  `Optimization.cover_cell_sound`, `Optimization.isMaximalPacking_exactPackDPSol`,
  `Optimization.totalValue_exactPackDPSol_eq`, `Optimization.natCast_exactPackDP_eq`,
  `Optimization.isMinimalCover_exactCoverDPSol`, `Optimization.totalValue_exactCoverDPSol_eq`,
  `Optimization.natCast_exactCoverDP_eq`.
-/

public section

namespace Optimization

open Computability

/-! ### Section 1: Canonical Binary Encoding for Extremal Knapsack Instances -/

section BinaryEncoding

/-- Dependent tuple of an integer extremal knapsack instance `(n, w, v, bound)`. -/
abbrev ExtremalKnapsackInstance := Σ n : ℕ, (Fin n → ℕ) × (Fin n → ℕ) × ℕ

/-- Canonical binary encoding of `(n, w, v, bound)` via `Computability.encodeBinaryNatList`. -/
def encodeExtremalKnapsack (n : ℕ) (w v : Fin n → ℕ) (bound : ℕ) : List Bool :=
  encodeBinaryNatList ([n, bound] ++ List.ofFn w ++ List.ofFn v)

/-- Definitional unfolding lemma for `Optimization.encodeExtremalKnapsack`. -/
lemma encodeExtremalKnapsack_def (n : ℕ) (w v : Fin n → ℕ) (bound : ℕ) :
    encodeExtremalKnapsack n w v bound =
      encodeBinaryNatList ([n, bound] ++ List.ofFn w ++ List.ofFn v) := by
  unfold encodeExtremalKnapsack; rfl

/-- Bundled binary encoding map on `Optimization.ExtremalKnapsackInstance`. -/
def encodeExtremalKnapsackTuple (x : ExtremalKnapsackInstance) : List Bool :=
  encodeExtremalKnapsack x.1 x.2.1 x.2.2.1 x.2.2.2

/-- Definitional unfolding lemma for `Optimization.encodeExtremalKnapsackTuple`. -/
lemma encodeExtremalKnapsackTuple_def (x : ExtremalKnapsackInstance) :
    encodeExtremalKnapsackTuple x = encodeExtremalKnapsack x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold encodeExtremalKnapsackTuple; rfl

/-- Canonical binary encoding of `(n, w, v)` without capacity or threshold bound. -/
def encodeExtremalKnapsackBase (n : ℕ) (w v : Fin n → ℕ) : List Bool :=
  encodeBinaryNatList ([n] ++ List.ofFn w ++ List.ofFn v)

/-- Definitional unfolding lemma for `Optimization.encodeExtremalKnapsackBase`. -/
lemma encodeExtremalKnapsackBase_def (n : ℕ) (w v : Fin n → ℕ) :
    encodeExtremalKnapsackBase n w v =
      encodeBinaryNatList ([n] ++ List.ofFn w ++ List.ofFn v) := by
  unfold encodeExtremalKnapsackBase; rfl

private lemma list_ofFn_eq_iff {n : ℕ} {f g : Fin n → ℕ} : List.ofFn f = List.ofFn g ↔ f = g :=
  ⟨fun h ↦ funext fun i ↦ by simpa [List.getElem?_ofFn, i.2] using congrArg (·[i.1]?) h,
   fun h ↦ h ▸ rfl⟩

/-- Injectivity of `Optimization.encodeExtremalKnapsack` on `ExtremalKnapsackInstance`. -/
theorem encodeExtremalKnapsack_injective : Function.Injective encodeExtremalKnapsackTuple := by
  rintro ⟨n₁, w₁, v₁, b₁⟩ ⟨n₂, w₂, v₂, b₂⟩ h
  rw [encodeExtremalKnapsackTuple_def, encodeExtremalKnapsackTuple_def,
    encodeExtremalKnapsack_def, encodeExtremalKnapsack_def] at h
  have hl := encodeBinaryNatList_injective h
  have h0 : n₁ = n₂ := by simpa using congrArg (·.getD 0 0) hl
  subst h0
  have h1 : b₁ = b₂ := by simpa using congrArg (·.getD 1 0) hl
  subst h1
  have hr : List.ofFn w₁ ++ List.ofFn v₁ = List.ofFn w₂ ++ List.ofFn v₂ := by
    simpa [List.append_assoc] using congrArg (List.drop 2) hl
  have hw := list_ofFn_eq_iff.mp (List.append_inj_left hr (by simp))
  have hv := list_ofFn_eq_iff.mp (List.append_inj_right hr (by simp))
  subst hw hv; rfl

private lemma log_two_le_length_encodeBinaryNat (x : ℕ) :
    Nat.log 2 x ≤ (encodeBinaryNat x).length := by
  have hlt : x < 2 ^ (encodeBinaryNat x).length := by
    simpa [binVal_encodeBinaryNat] using binVal_lt_two_pow (encodeBinaryNat x)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hx).mpr
      (hlt.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

private lemma length_encodeBinaryNat_le_of_mem {x : ℕ} {ds : List ℕ} (hx : x ∈ ds) :
    (encodeBinaryNat x).length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp at hx
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hm
    · have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
        intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp [ihb]; omega
      rw [hfm]; omega
    · have := ih hm; omega

/-- The encoding length bounds the number of items `n`. -/
theorem length_le_length_encodeExtremalKnapsack (n : ℕ) (w v : Fin n → ℕ) (bound : ℕ) :
    n ≤ (encodeExtremalKnapsack n w v bound).length := by
  have h := length_le_length_encodeBinaryNatList ([n, bound] ++ List.ofFn w ++ List.ofFn v)
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at h
  rw [encodeExtremalKnapsack_def]; omega

/-- Binary logarithm of `bound` is bounded by `(encodeExtremalKnapsack n w v bound).length`. -/
theorem log_bound_le_length_encodeExtremalKnapsack (n : ℕ) (w v : Fin n → ℕ) (bound : ℕ) :
    Nat.log 2 bound ≤ (encodeExtremalKnapsack n w v bound).length := by
  rw [encodeExtremalKnapsack_def]
  exact (log_two_le_length_encodeBinaryNat bound).trans
    (length_encodeBinaryNat_le_of_mem (by simp))

/-- Binary logarithm of each item weight `w i` is bounded by encoding length. -/
theorem log_weight_le_length_encodeExtremalKnapsack (n : ℕ) (w v : Fin n → ℕ) (bound : ℕ)
    (i : Fin n) : Nat.log 2 (w i) ≤ (encodeExtremalKnapsack n w v bound).length := by
  rw [encodeExtremalKnapsack_def]
  exact (log_two_le_length_encodeBinaryNat (w i)).trans (length_encodeBinaryNat_le_of_mem (by
    simp only [List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inr ⟨i, rfl⟩)))

/-- Binary logarithm of each item value `v i` is bounded by encoding length. -/
theorem log_value_le_length_encodeExtremalKnapsack (n : ℕ) (w v : Fin n → ℕ) (bound : ℕ)
    (i : Fin n) : Nat.log 2 (v i) ≤ (encodeExtremalKnapsack n w v bound).length := by
  rw [encodeExtremalKnapsack_def]
  exact (log_two_le_length_encodeBinaryNat (v i)).trans (length_encodeBinaryNat_le_of_mem (by
    simp only [List.mem_append, List.mem_ofFn]; exact Or.inr ⟨i, rfl⟩))

end BinaryEncoding

/-! ### Section 2: Exact Weight-Indexed Dynamic Programming -/

section ExactDP

/-- Stable rank of item `i : Fin n` under key `f : Fin n → ℕ` with lexicographic tie-breaking. -/
def stableRank {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  ((List.finRange n).filter fun j ↦ decide (f j < f i ∨ (f j = f i ∧ j < i))).length

/-- Definitional unfolding lemma for `Optimization.stableRank`. -/
lemma stableRank_def {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    stableRank f i =
      ((List.finRange n).filter fun j ↦
        decide (f j < f i ∨ (f j = f i ∧ j < i))).length := by
  unfold stableRank; rfl

/-- Stable rank-order item lookup: unique item of `Fin n` with stable rank `k` under `f`. -/
def itemAtRank {n : ℕ} (f : Fin n → ℕ) (k : Fin n) : Fin n :=
  match (List.finRange n).find? (fun i ↦ decide (stableRank f i = k.1)) with
  | some i => i | none => k

/-- Definitional unfolding lemma for `Optimization.itemAtRank`. -/
lemma itemAtRank_def {n : ℕ} (f : Fin n → ℕ) (k : Fin n) :
    itemAtRank f k =
      match (List.finRange n).find? (fun i ↦ decide (stableRank f i = k.1)) with
      | some i => i | none => k := by
  unfold itemAtRank; rfl

/-- Cardinality of the prefix `{r : Fin n | r.1 < k}` equals `k` when `k ≤ n`. -/
lemma card_fin_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ r.1 < k).card = k := by
  have hmap : Finset.univ.filter (fun r : Fin n ↦ r.1 < k) =
      (Finset.range k).attach.image fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hk⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    exact ⟨fun hr ↦ ⟨r.1, Finset.mem_range.mpr hr, rfl⟩,
      fun ⟨a, ha, har⟩ ↦ har ▸ Finset.mem_range.mp ha⟩
  rw [hmap, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h),
    Finset.card_attach, Finset.card_range]

/-- `stableRank f i` equals the inverse rank `((Tuple.sort f).symm i).1`. -/
theorem stableRank_eq_sort_symm {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    stableRank f i = ((Tuple.sort f).symm i).1 := by
  have hcard : stableRank f i =
      (Finset.univ.filter fun j : Fin n ↦ f j < f i ∨ (f j = f i ∧ j < i)).card := by
    rw [stableRank_def, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext j; simp
  rw [hcard]; let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f; have hst := Tuple.isStable_sort f
  have hiff : ∀ j : Fin n, (f j < f i ∨ (f j = f i ∧ j < i)) ↔ σ.symm j < σ.symm i := fun j ↦ by
    refine ⟨?_, fun hlt ↦ ?_⟩
    · rintro (hlt | ⟨heq, hj⟩) <;> by_contra hle <;> rw [not_lt] at hle
      · have h1 : f (σ (σ.symm i)) ≤ f (σ (σ.symm j)) := hmono hle
        simp only [Equiv.apply_symm_apply, σ] at h1; omega
      · have h := hst hle (by simp [σ, heq])
        simp only [Equiv.apply_symm_apply, σ] at h; exact absurd hj (not_lt_of_ge h)
    · rcases lt_or_eq_of_le (by simpa [σ] using hmono (le_of_lt hlt) : f j ≤ f i) with hltf | heq
      · exact Or.inl hltf
      · have hle_j : j ≤ i := by simpa [σ] using hst (le_of_lt hlt) (by simp [σ, heq])
        exact Or.inr ⟨heq, lt_of_le_of_ne hle_j fun hij ↦ by subst hij; exact lt_irrefl _ hlt⟩
  have hset : (Finset.univ.filter fun j : Fin n ↦ f j < f i ∨ (f j = f i ∧ j < i)) =
      (Finset.univ.filter fun r : Fin n ↦ r < σ.symm i).image σ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hiff j]
    exact ⟨fun h ↦ ⟨σ.symm j, h, σ.apply_symm_apply j⟩, fun ⟨r, hr, hrj⟩ ↦ by subst hrj; simpa⟩
  rw [hset, Finset.card_image_of_injective _ σ.injective]
  exact card_fin_lt (σ.symm i).1 (le_of_lt (σ.symm i).2)

/-- `itemAtRank f` equals the stable sorting permutation `Tuple.sort f`. -/
theorem itemAtRank_eq_sort {n : ℕ} (f : Fin n → ℕ) : itemAtRank f = Tuple.sort f := by
  funext k; dsimp only [itemAtRank]
  cases h : (List.finRange n).find? (fun i ↦ decide (stableRank f i = k.1)) with
  | none =>
    have hn := List.find?_eq_none.mp h (Tuple.sort f k) (List.mem_finRange _)
    simp [stableRank_eq_sort_symm] at hn
  | some i =>
    have hp := List.find?_some h
    simp only [decide_eq_true_eq, stableRank_eq_sort_symm] at hp
    exact (Equiv.symm_apply_eq _).mp (Fin.ext hp)

/-- Selects the better of two optional `(value, subset)` DP cells. -/
def betterOpt {n : ℕ} (isMin : Bool)
    (a b : Option (ℕ × Finset (Fin n))) : Option (ℕ × Finset (Fin n)) :=
  match a, b with
  | none, y => y | x, none => x
  | some (vx, sx), some (vy, sy) =>
    if (if isMin then vx ≤ vy else vy ≤ vx) then some (vx, sx) else some (vy, sy)

/-- Definitional unfolding lemma for `Optimization.betterOpt`. -/
lemma betterOpt_def {n : ℕ} (isMin : Bool) (a b : Option (ℕ × Finset (Fin n))) :
    betterOpt isMin a b =
      match a, b with
      | none, y => y | x, none => x
      | some (vx, sx), some (vy, sy) =>
        if (if isMin then vx ≤ vy else vy ≤ vx) then some (vx, sx) else some (vy, sy) := by
  unfold betterOpt; rfl

/-- Weight-indexed DP table over suffix items `ord (n - m), ..., ord (n - 1)` for `s ≤ hi`. -/
def dpLayer {n : ℕ} (isMin : Bool) (w v : Fin n → ℕ) (ord : Fin n → Fin n)
    (hi : ℕ) : ℕ → List (Option (ℕ × Finset (Fin n)))
  | 0 => some (0, ∅) :: List.replicate hi none
  | m + 1 =>
    let prev := dpLayer isMin w v ord hi m
    if hm : m < n then
      let idx := ord ⟨n - 1 - m, by omega⟩
      (List.range (hi + 1)).map fun s ↦
        let skip := prev.getD s none
        let take := if w idx ≤ s then
          match prev.getD (s - w idx) none with
          | none => none | some (val, S) => some (val + v idx, insert idx S)
        else none
        betterOpt isMin skip take
    else prev

/-- Definitional unfolding lemma for `Optimization.dpLayer`. -/
lemma dpLayer_def {n : ℕ} (isMin : Bool) (w v : Fin n → ℕ) (ord : Fin n → Fin n) (hi m : ℕ) :
    dpLayer isMin w v ord hi m =
      match m with
      | 0 => some (0, ∅) :: List.replicate hi none
      | m' + 1 =>
        let prev := dpLayer isMin w v ord hi m'
        if hm : m' < n then
          let idx := ord ⟨n - 1 - m', by omega⟩
          (List.range (hi + 1)).map fun s ↦
            let skip := prev.getD s none
            let take := if w idx ≤ s then
              match prev.getD (s - w idx) none with
              | none => none | some (val, S) => some (val + v idx, insert idx S)
            else none
            betterOpt isMin skip take
        else prev := by
  cases m <;> rfl

/-- Base-layer evaluation of `Optimization.dpLayer` at `m = 0`. -/
lemma dpLayer_zero {n : ℕ} (isMin : Bool) (w v : Fin n → ℕ) (ord : Fin n → Fin n) (hi : ℕ) :
    dpLayer isMin w v ord hi 0 = some (0, ∅) :: List.replicate hi none := by
  rw [dpLayer_def]

/-- Inductive step evaluation of `Optimization.dpLayer` at `m + 1`. -/
lemma dpLayer_succ {n : ℕ} (isMin : Bool) (w v : Fin n → ℕ) (ord : Fin n → Fin n)
    (hi m : ℕ) :
    dpLayer isMin w v ord hi (m + 1) =
      let prev := dpLayer isMin w v ord hi m
      if hm : m < n then
        let idx := ord ⟨n - 1 - m, by omega⟩
        (List.range (hi + 1)).map fun s ↦
          let skip := prev.getD s none
          let take := if w idx ≤ s then
            match prev.getD (s - w idx) none with
            | none => none | some (val, S) => some (val + v idx, insert idx S)
          else none
          betterOpt isMin skip take
      else prev := by
  rw [dpLayer_def]

/-- Folds `betterOpt isMin` over a list of optional `(value, subset)` DP cells. -/
def pickBestOpt {n : ℕ} (isMin : Bool) :
    List (Option (ℕ × Finset (Fin n))) → Option (ℕ × Finset (Fin n))
  | [] => none | c :: cs => betterOpt isMin c (pickBestOpt isMin cs)

/-- Definitional unfolding lemma for `Optimization.pickBestOpt`. -/
lemma pickBestOpt_def {n : ℕ} (isMin : Bool) (cs : List (Option (ℕ × Finset (Fin n)))) :
    pickBestOpt isMin cs =
      match cs with
      | [] => none | c :: cs' => betterOpt isMin c (pickBestOpt isMin cs') := by
  cases cs <;> rfl

/-- Empty-list evaluation of `Optimization.pickBestOpt`. -/
lemma pickBestOpt_nil {n : ℕ} (isMin : Bool) :
    pickBestOpt isMin ([] : List (Option (ℕ × Finset (Fin n)))) = none := by
  rw [pickBestOpt_def]

/-- Cons-cell evaluation of `Optimization.pickBestOpt`. -/
lemma pickBestOpt_cons {n : ℕ} (isMin : Bool) (c : Option (ℕ × Finset (Fin n)))
    (cs : List (Option (ℕ × Finset (Fin n)))) :
    pickBestOpt isMin (c :: cs) = betterOpt isMin c (pickBestOpt isMin cs) := by
  rw [pickBestOpt_def]

/-- Specification of `dpLayer`: for `m ≤ n` and `s ≤ hi`, `dpLayer ... m` at weight `s` returns
`none` iff no suffix subset has weight `s`, and otherwise returns an optimal `(value, subset)`. -/
theorem dpLayer_spec {n : ℕ} (isMin : Bool) (w v : Fin n → ℕ) (ord : Fin n → Fin n)
    (hord : Function.Injective ord) (hi : ℕ) :
    ∀ m ≤ n, ∀ s ≤ hi,
      let suff : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).image ord
      match (dpLayer isMin w v ord hi m).getD s none with
      | none => ¬ ∃ S ⊆ suff, totalWeight w S = s
      | some (val, S) =>
        S ⊆ suff ∧ totalWeight w S = s ∧ totalValue v S = val ∧
        ∀ T ⊆ suff, totalWeight w T = s →
          if isMin then val ≤ totalValue v T else totalValue v T ≤ val := by
  intro m hm; induction m with
  | zero =>
    intro s _ suff
    have hsuff : suff = ∅ := by simp [suff, show ∀ r : Fin n, ¬ n ≤ r.1 by intro r; omega]
    cases s with
    | zero =>
      simp only [dpLayer, List.getD_cons_zero, hsuff, Finset.subset_empty, totalWeight_empty,
        totalValue_empty, true_and]; intro T rfl _; cases isMin <;> simp
    | succ s' =>
      have hnone : (some (0, (∅ : Finset (Fin n))) :: List.replicate hi none).getD
          (s' + 1) none = none := by
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> rfl
      simp only [dpLayer, hnone, hsuff, Finset.subset_empty, exists_eq_left, totalWeight_empty]
      omega
  | succ m ih =>
    intro s hs suff; have hmn : m < n := by omega
    let kf : Fin n := ⟨n - 1 - m, by omega⟩; let idx := ord kf
    let suff0 : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).image ord
    have hsuff_eq : suff = insert idx suff0 := by
      ext x; simp only [suff, suff0, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, idx, kf]; constructor
      · rintro ⟨r, hr, rfl⟩
        exact if hre : r.1 = n - 1 - m then Or.inl (congrArg ord (Fin.ext hre))
          else Or.inr ⟨r, by omega, rfl⟩
      · rintro (rfl | ⟨r, hr, rfl⟩)
        · exact ⟨⟨n - 1 - m, by omega⟩, by dsimp only; omega, rfl⟩
        · exact ⟨r, by omega, rfl⟩
    have hnot_idx : idx ∉ suff0 := fun h ↦ by
      obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val (hord hre); rw [Finset.mem_filter] at hr; dsimp only [kf] at this
      omega
    have hnot_sub : ∀ {T : Finset (Fin n)}, T ⊆ suff → idx ∉ T → T ⊆ suff0 := fun hT hnot j hj ↦
      (Finset.mem_insert.mp (by rw [← hsuff_eq]; exact hT hj)).resolve_left fun heq ↦
        hnot (by subst heq; exact hj)
    have hget : (dpLayer isMin w v ord hi (m + 1)).getD s none =
        betterOpt isMin ((dpLayer isMin w v ord hi m).getD s none)
          (if w idx ≤ s then
            match (dpLayer isMin w v ord hi m).getD (s - w idx) none with
            | none => none | some (val, S) => some (val + v idx, insert idx S)
          else none) := by
      rw [dpLayer, dite_eq_left hmn, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_range, Option.map_some, Option.getD_some]; rfl
    rw [hget]; have hsc := ih (le_of_lt hmn) s hs; dsimp only at hsc
    have htc : match (if w idx ≤ s then
          match (dpLayer isMin w v ord hi m).getD (s - w idx) none with
          | none => none | some (val, S) => some (val + v idx, insert idx S)
        else none) with
        | none => ∀ T ⊆ suff, idx ∈ T → totalWeight w T ≠ s
        | some (val, S) => S ⊆ suff ∧ totalWeight w S = s ∧ totalValue v S = val ∧
          ∀ T ⊆ suff, idx ∈ T → totalWeight w T = s →
            if isMin then val ≤ totalValue v T else totalValue v T ≤ val := by
      by_cases hws : w idx ≤ s
      · rw [ite_eq_left hws]; have hprev := ih (le_of_lt hmn) (s - w idx) (by omega)
        dsimp only at hprev
        cases hcell : (dpLayer isMin w v ord hi m).getD (s - w idx) none with
        | none =>
          rw [hcell] at hprev; intro T hT hmem hwT
          exact hprev ⟨T.erase idx, hnot_sub ((Finset.erase_subset idx T).trans hT)
            (Finset.notMem_erase _ _), by rw [totalWeight_erase w hmem, hwT]⟩
        | some p =>
          rcases p with ⟨val, S⟩; rw [hcell] at hprev; obtain ⟨hSsub, hSw, hSv, hSopt⟩ := hprev
          have hnot : idx ∉ S := fun h ↦ hnot_idx (hSsub h)
          refine ⟨Finset.insert_subset_iff.mpr ⟨hsuff_eq ▸ Finset.mem_insert_self _ _,
            hSsub.trans (hsuff_eq ▸ Finset.subset_insert _ _)⟩,
            by rw [totalWeight_insert w hnot, hSw]; omega,
            by rw [totalValue_insert v hnot, hSv]; omega, fun T hT hmem hwT ↦ ?_⟩
          have hopt := hSopt (T.erase idx) (hnot_sub ((Finset.erase_subset idx T).trans hT)
            (Finset.notMem_erase _ _)) (by rw [totalWeight_erase w hmem, hwT])
          have hTv := totalValue_erase_add v hmem
          cases isMin <;> simp at hopt ⊢ <;> omega
      · rw [ite_eq_right hws]; intro T _ hmem hwT
        have hle : w idx ≤ totalWeight w T := by
          simpa [totalWeight_singleton] using
            totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hmem)
        omega
    cases h1 : (dpLayer isMin w v ord hi m).getD s none with
    | none =>
      rw [h1] at hsc; simp only at hsc
      cases h2 : (if w idx ≤ s then
          match (dpLayer isMin w v ord hi m).getD (s - w idx) none with
          | none => none | some (val, S) => some (val + v idx, insert idx S)
        else none) with
      | none =>
        rw [h2] at htc; simp only [betterOpt]
        exact fun ⟨S, hS, hwS⟩ ↦ by
          by_cases hm : idx ∈ S <;> [exact htc S hS hm hwS; exact hsc ⟨S, hnot_sub hS hm, hwS⟩]
      | some pb =>
        rcases pb with ⟨vb, Sb⟩; rw [h2] at htc; simp only [betterOpt]
        refine ⟨htc.1, htc.2.1, htc.2.2.1, fun T hT hwT ↦ ?_⟩
        by_cases hm : idx ∈ T
        · exact htc.2.2.2 T hT hm hwT
        · exact absurd ⟨T, hnot_sub hT hm, hwT⟩ hsc
    | some pa =>
      rcases pa with ⟨va, Sa⟩; rw [h1] at hsc; simp only at hsc
      cases h2 : (if w idx ≤ s then
          match (dpLayer isMin w v ord hi m).getD (s - w idx) none with
          | none => none | some (val, S) => some (val + v idx, insert idx S)
        else none) with
      | none =>
        rw [h2] at htc; simp only [betterOpt]
        refine ⟨hsc.1.trans (hsuff_eq ▸ Finset.subset_insert _ _), hsc.2.1, hsc.2.2.1,
          fun T hT hwT ↦ ?_⟩
        by_cases hm : idx ∈ T
        · exact absurd hwT (htc T hT hm)
        · exact hsc.2.2.2 T (hnot_sub hT hm) hwT
      | some pb =>
        rcases pb with ⟨vb, Sb⟩; rw [h2] at htc; simp only [betterOpt]
        cases isMin
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hcmp : vb ≤ va
          · rw [ite_eq_left hcmp]
            refine ⟨hsc.1.trans (hsuff_eq ▸ Finset.subset_insert _ _), hsc.2.1, hsc.2.2.1,
              fun T hT hwT ↦ ?_⟩
            by_cases hm : idx ∈ T
            · have hb := htc.2.2.2 T hT hm hwT; simp at hb; omega
            · exact hsc.2.2.2 T (hnot_sub hT hm) hwT
          · rw [ite_eq_right hcmp]
            refine ⟨htc.1, htc.2.1, htc.2.2.1, fun T hT hwT ↦ ?_⟩
            by_cases hm : idx ∈ T
            · exact htc.2.2.2 T hT hm hwT
            · have ha := hsc.2.2.2 T (hnot_sub hT hm) hwT; simp at ha; omega
        · simp only [↓reduceIte]
          by_cases hcmp : va ≤ vb
          · rw [ite_eq_left hcmp]
            refine ⟨hsc.1.trans (hsuff_eq ▸ Finset.subset_insert _ _), hsc.2.1, hsc.2.2.1,
              fun T hT hwT ↦ ?_⟩
            by_cases hm : idx ∈ T
            · have hb := htc.2.2.2 T hT hm hwT; simp at hb; omega
            · exact hsc.2.2.2 T (hnot_sub hT hm) hwT
          · rw [ite_eq_right hcmp]
            refine ⟨htc.1, htc.2.1, htc.2.2.1, fun T hT hwT ↦ ?_⟩
            by_cases hm : idx ∈ T
            · exact htc.2.2.2 T hT hm hwT
            · have ha := hsc.2.2.2 T (hnot_sub hT hm) hwT; simp at ha; omega

/-- If `pickBestOpt isMin xs = some (val, S)`, then `some (val, S)` occurs in `xs`. -/
theorem pickBestOpt_some_mem {n : ℕ} (isMin : Bool)
    (xs : List (Option (ℕ × Finset (Fin n)))) {val : ℕ} {S : Finset (Fin n)}
    (h : pickBestOpt isMin xs = some (val, S)) : some (val, S) ∈ xs := by
  induction xs with
  | nil => simp [pickBestOpt] at h
  | cons x xs ih =>
    dsimp only [pickBestOpt, betterOpt] at h; cases x with
    | none => exact List.mem_cons_of_mem _ (ih h)
    | some px =>
      cases hxs : pickBestOpt isMin xs with
      | none => rw [hxs] at h; cases h; exact List.mem_cons_self
      | some py =>
        rw [hxs] at h; cases isMin <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;>
          split_ifs at h <;> cases h <;>
          first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ (ih hxs)

/-- Any candidate `some (v', S') ∈ xs` yields a `pickBestOpt` result at least as optimal. -/
theorem mem_pickBestOpt_opt {n : ℕ} (isMin : Bool)
    (xs : List (Option (ℕ × Finset (Fin n)))) {v' : ℕ} {S' : Finset (Fin n)}
    (hmem : some (v', S') ∈ xs) :
    ∃ val S, pickBestOpt isMin xs = some (val, S) ∧
      if isMin then val ≤ v' else v' ≤ val := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    dsimp only [pickBestOpt, betterOpt]
    rcases List.mem_cons.mp hmem with rfl | htl
    · cases hxs : pickBestOpt isMin xs with
      | none => cases isMin <;> exact ⟨v', S', rfl, le_rfl⟩
      | some py =>
        cases isMin <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs with hle <;>
          first | exact ⟨v', S', rfl, le_rfl⟩ | exact ⟨py.1, py.2, rfl, by omega⟩
    · obtain ⟨val, S, hpick, hopt⟩ := ih htl; rw [hpick]; cases x with
      | none => exact ⟨val, S, rfl, hopt⟩
      | some px =>
        cases isMin <;> simp only [↓reduceIte, Bool.false_eq_true] at hopt ⊢ <;>
          split_ifs with hle <;>
          first | exact ⟨px.1, px.2, rfl, by omega⟩ | exact ⟨val, S, rfl, hopt⟩

/-- Range specialization of `Optimization.mem_pickBestOpt_opt` over `[lo, hi]`. -/
theorem mem_pickBestOpt_range {n : ℕ} (isMin : Bool)
    (f : ℕ → Option (ℕ × Finset (Fin n))) (lo hi s : ℕ) (hlo : lo ≤ s) (hhi : s ≤ hi)
    {v' : ℕ} {S' : Finset (Fin n)} (hs : f s = some (v', S')) :
    ∃ val S, pickBestOpt isMin ((List.range (hi + 1 - lo)).map fun t ↦ f (lo + t)) =
      some (val, S) ∧ if isMin then val ≤ v' else v' ≤ val :=
  mem_pickBestOpt_opt isMin _ (List.mem_map.mpr ⟨s - lo, List.mem_range.mpr (by omega),
    by rwa [show lo + (s - lo) = s by omega]⟩)

/-- Combined exact DP cell `(value, subset)` for minimum-cost maximal packing. -/
def exactPackCell (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) : Option (ℕ × Finset (Fin n)) :=
  if totalWeight w Finset.univ ≤ c then some (totalValue v Finset.univ, Finset.univ)
  else
    let ord := itemAtRank w
    pickBestOpt true ((List.finRange n).map fun k ↦
      let pW := ∑ r ∈ prefixFin k, w (ord r); let pV := ∑ r ∈ prefixFin k, v (ord r)
      if pW ≤ c then
        let lo := if c + 1 ≤ pW + w (ord k) then 0 else c + 1 - pW - w (ord k)
        let hi := c - pW
        let tbl := dpLayer true w v ord hi (n - 1 - k.1)
        match pickBestOpt true
            ((List.range (hi + 1 - lo)).map fun t ↦ tbl.getD (lo + t) none) with
        | none => none | some (sV, S) => some (pV + sV, (prefixFin k).image ord ∪ S)
      else none)

/-- Definitional unfolding lemma for `Optimization.exactPackCell`. -/
lemma exactPackCell_def (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) :
    exactPackCell n w v c =
      if totalWeight w Finset.univ ≤ c then some (totalValue v Finset.univ, Finset.univ)
      else
        let ord := itemAtRank w
        pickBestOpt true ((List.finRange n).map fun k ↦
          let pW := ∑ r ∈ prefixFin k, w (ord r); let pV := ∑ r ∈ prefixFin k, v (ord r)
          if pW ≤ c then
            let lo := if c + 1 ≤ pW + w (ord k) then 0 else c + 1 - pW - w (ord k)
            let hi := c - pW
            let tbl := dpLayer true w v ord hi (n - 1 - k.1)
            match pickBestOpt true
                ((List.range (hi + 1 - lo)).map fun t ↦ tbl.getD (lo + t) none) with
            | none => none | some (sV, S) => some (pV + sV, (prefixFin k).image ord ∪ S)
          else none) := by
  unfold exactPackCell; rfl

/-- Combined exact DP cell `(value, subset)` for maximum-profit minimal cover. -/
def exactCoverCell (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) : Option (ℕ × Finset (Fin n)) :=
  if d = 0 then some (0, ∅)
  else
    let ord := itemAtRank w
    pickBestOpt false ((List.finRange n).map fun k ↦
      let wi := w (ord k); let vi := v (ord k)
      if d ≤ wi then some (vi, {ord k})
      else
        let lo := d - wi; let hi := d - 1
        let tbl := dpLayer false w v ord hi (n - 1 - k.1)
        match pickBestOpt false
            ((List.range (hi + 1 - lo)).map fun t ↦ tbl.getD (lo + t) none) with
        | none => none | some (sV, S) => some (vi + sV, insert (ord k) S))

/-- Definitional unfolding lemma for `Optimization.exactCoverCell`. -/
lemma exactCoverCell_def (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) :
    exactCoverCell n w v d =
      if d = 0 then some (0, ∅)
      else
        let ord := itemAtRank w
        pickBestOpt false ((List.finRange n).map fun k ↦
          let wi := w (ord k); let vi := v (ord k)
          if d ≤ wi then some (vi, {ord k})
          else
            let lo := d - wi; let hi := d - 1
            let tbl := dpLayer false w v ord hi (n - 1 - k.1)
            match pickBestOpt false
                ((List.range (hi + 1 - lo)).map fun t ↦ tbl.getD (lo + t) none) with
            | none => none | some (sV, S) => some (vi + sV, insert (ord k) S)) := by
  unfold exactCoverCell; rfl

/-- Exact weight-indexed dynamic programming objective value for minimum-cost maximal packing. -/
def exactPackDP (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) : ℕ :=
  match exactPackCell n w v c with | none => 0 | some (val, _) => val

/-- Definitional unfolding lemma for `Optimization.exactPackDP`. -/
lemma exactPackDP_def (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) :
    exactPackDP n w v c =
      match exactPackCell n w v c with | none => 0 | some (val, _) => val := by
  unfold exactPackDP; rfl

/-- Exact weight-indexed dynamic programming witness subset for minimum-cost maximal packing. -/
def exactPackDPSol (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) : Finset (Fin n) :=
  match exactPackCell n w v c with | none => ∅ | some (_, P) => P

/-- Definitional unfolding lemma for `Optimization.exactPackDPSol`. -/
lemma exactPackDPSol_def (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) :
    exactPackDPSol n w v c =
      match exactPackCell n w v c with | none => ∅ | some (_, P) => P := by
  unfold exactPackDPSol; rfl

/-- Exact weight-indexed dynamic programming objective value for maximum-profit minimal cover. -/
def exactCoverDP (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) : ℕ :=
  match exactCoverCell n w v d with | none => 0 | some (val, _) => val

/-- Definitional unfolding lemma for `Optimization.exactCoverDP`. -/
lemma exactCoverDP_def (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) :
    exactCoverDP n w v d =
      match exactCoverCell n w v d with | none => 0 | some (val, _) => val := by
  unfold exactCoverDP; rfl

/-- Exact weight-indexed dynamic programming witness subset for maximum-profit minimal cover. -/
def exactCoverDPSol (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) : Finset (Fin n) :=
  match exactCoverCell n w v d with | none => ∅ | some (_, C) => C

/-- Definitional unfolding lemma for `Optimization.exactCoverDPSol`. -/
lemma exactCoverDPSol_def (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) :
    exactCoverDPSol n w v d =
      match exactCoverCell n w v d with | none => ∅ | some (_, C) => C := by
  unfold exactCoverDPSol; rfl

/-- When all items fit in capacity `c`, `exactPackDP` equals the total value of `Finset.univ`. -/
@[simp] lemma exactPackDP_of_totalWeight_le (n : ℕ) (w v : Fin n → ℕ) (c : ℕ)
    (h : totalWeight w Finset.univ ≤ c) : exactPackDP n w v c = totalValue v Finset.univ := by
  simp [exactPackDP_def, exactPackCell_def, h]

/-- When all items fit in capacity `c`, `exactPackDPSol` returns `Finset.univ`. -/
@[simp] lemma exactPackDPSol_of_totalWeight_le (n : ℕ) (w v : Fin n → ℕ) (c : ℕ)
    (h : totalWeight w Finset.univ ≤ c) : exactPackDPSol n w v c = Finset.univ := by
  simp [exactPackDPSol_def, exactPackCell_def, h]

/-- At threshold `d = 0`, `exactCoverDP` equals `0`. -/
@[simp] lemma exactCoverDP_zero (n : ℕ) (w v : Fin n → ℕ) : exactCoverDP n w v 0 = 0 := by
  simp [exactCoverDP_def, exactCoverCell_def]

/-- At threshold `d = 0`, `exactCoverDPSol` returns `∅`. -/
@[simp] lemma exactCoverDPSol_zero (n : ℕ) (w v : Fin n → ℕ) :
    exactCoverDPSol n w v 0 = ∅ := by simp [exactCoverDPSol_def, exactCoverCell_def]

/-- Equivalence between the DP index-suffix image and `(suffixFin k).image σ`. -/
lemma suff_sort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (Finset.univ.filter fun r : Fin n ↦ n - (n - 1 - k.1) ≤ r.1).image σ =
      (suffixFin k).image σ := by
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixFin,
    Fin.lt_def]; omega

/-- Any subset `S` of the sorted suffix `(suffixFin k).image σ` is disjoint from the sorted prefix
`(prefixFin k).image σ`. -/
lemma disj_pref_of_sub_suff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    {S : Finset (Fin n)} (hS : S ⊆ (suffixFin k).image σ) :
    Disjoint ((prefixFin k).image σ) S := by
  rw [Finset.disjoint_left]; rintro x hx1 hxS
  obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨r₂, hr₂, h2⟩ := Finset.mem_image.mp (hS hxS)
  have h12 := σ.injective h2; rw [← h12, mem_prefixFin] at hr₁
  exact absurd (lt_trans hr₁ (mem_suffixFin.mp hr₂)) (lt_irrefl _)

/-- The pivot item `σ k` does not belong to any subset `S` of `(suffixFin k).image σ`. -/
lemma notMem_of_sub_suff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    {S : Finset (Fin n)} (hS : S ⊆ (suffixFin k).image σ) : σ k ∉ S := fun h ↦ by
  obtain ⟨r, hr, hrk⟩ := Finset.mem_image.mp (hS h)
  exact lt_irrefl _ (σ.injective hrk ▸ mem_suffixFin.mp hr)

/-- Soundness of `exactPackCell`: any `some (val, P)` output is a maximal packing of
value `val`. -/
theorem pack_cell_sound {n : ℕ} (w v : Fin n → ℕ) (c : ℕ) {val : ℕ}
    {P : Finset (Fin n)} (hbest : exactPackCell n w v c = some (val, P)) :
    IsMaximalPacking w c P ∧ totalValue v P = val := by
  dsimp only [exactPackCell] at hbest; by_cases huniv : totalWeight w Finset.univ ≤ c
  · rw [ite_eq_left huniv] at hbest; cases hbest
    exact ⟨⟨huniv, fun j hj ↦ absurd (Finset.mem_univ j) hj⟩, rfl⟩
  · rw [ite_eq_right huniv] at hbest
    obtain ⟨k, _, hkc⟩ := List.mem_map.mp (pickBestOpt_some_mem true _ hbest)
    set σ := Tuple.sort w; rw [itemAtRank_eq_sort w] at hkc
    set pW := ∑ r ∈ prefixFin k, w (σ r); set pV := ∑ r ∈ prefixFin k, v (σ r)
    by_cases hle : pW ≤ c
    · rw [ite_eq_left hle] at hkc
      cases hpick : pickBestOpt true _ with
      | none => rw [hpick] at hkc; cases hkc
      | some p =>
        rcases p with ⟨sV, S⟩; rw [hpick] at hkc; cases hkc
        obtain ⟨t, ht, htc⟩ := List.mem_map.mp (pickBestOpt_some_mem true _ hpick)
        rw [List.mem_range] at ht
        set lo := if c + 1 ≤ pW + w (σ k) then 0 else c + 1 - pW - w (σ k); set hi := c - pW
        have hlt_hi : lo + t ≤ hi := by dsimp only [lo, hi] at ht ⊢; split_ifs at ht ⊢ <;> omega
        have hspec := dpLayer_spec true w v σ σ.injective hi (n - 1 - k.1) (by omega)
          (lo + t) hlt_hi
        rw [show (dpLayer true w v σ hi (n - 1 - k.1)).getD (lo + t) none = some (sV, S) from htc,
          suff_sort_eq] at hspec
        obtain ⟨hSsub, hSw, hSv, _⟩ := hspec
        have hdisj := disj_pref_of_sub_suff σ k hSsub
        have hWtot : totalWeight w ((prefixFin k).image σ ∪ S) = pW + (lo + t) := by
          rw [totalWeight_union_disjoint w hdisj, totalWeight_def,
            Finset.sum_image fun _ _ _ _ h ↦ σ.injective h, hSw]
        have hVtot : totalValue v ((prefixFin k).image σ ∪ S) = pV + sV := by
          rw [totalValue_union_disjoint v hdisj, totalValue_def,
            Finset.sum_image fun _ _ _ _ h ↦ σ.injective h, hSv]
        have hlo_ge : c + 1 ≤ pW + w (σ k) + lo := by dsimp only [lo]; split_ifs <;> omega
        refine ⟨⟨by rw [hWtot]; omega, fun j hj ↦ ?_⟩, hVtot⟩
        have hnot_lt : ¬ σ.symm j < k := fun hlt ↦ hj (Finset.mem_union_left S
          (Finset.mem_image.mpr ⟨σ.symm j, mem_prefixFin.mpr hlt, σ.apply_symm_apply j⟩))
        have hwj : w (σ k) ≤ w j := by
          simpa [σ] using Tuple.monotone_sort w (le_of_not_gt hnot_lt)
        rw [hWtot]; omega
    · rw [ite_eq_right hle] at hkc; cases hkc

private lemma pack_exists_optimal {n : ℕ} (w v : Fin n → ℕ) (c : ℕ)
    {P₀ : Finset (Fin n)} (hP₀ : IsMaximalPacking w c P₀) :
    ∃ val P, exactPackCell n w v c = some (val, P) ∧ val ≤ totalValue v P₀ := by
  by_cases huniv : totalWeight w Finset.univ ≤ c
  · have hP₀_u : P₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
      by_contra hj; have hlt := hP₀.2 j hj
      have hle : totalWeight w P₀ + w j ≤ totalWeight w Finset.univ := by
        rw [add_comm, ← totalWeight_insert w hj]
        exact totalWeight_subset_le w (Finset.subset_univ _)
      omega
    subst hP₀_u
    exact ⟨totalValue v Finset.univ, Finset.univ, by simp [exactPackCell, huniv], le_rfl⟩
  · have hP₀_ne : P₀ ≠ Finset.univ := fun heq ↦ huniv (heq ▸ hP₀.1)
    set σ := Tuple.sort w; let Q₀ := P₀.image σ.symm
    have hQ₀_ne : Q₀ ≠ Finset.univ := fun heq ↦ hP₀_ne (Finset.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (σ.symm x))
      exact σ.symm.injective hyx ▸ hy)
    obtain ⟨k, ⟨hkQ, hkpre⟩, _⟩ := existsUnique_firstExcluded hQ₀_ne
    have hpreP : ∀ r < k, σ r ∈ P₀ := fun r hr ↦ by
      obtain ⟨y, hy, hyr⟩ := Finset.mem_image.mp (hkpre (mem_prefixFin.mpr hr))
      exact ((Equiv.symm_apply_eq σ).mp hyr) ▸ hy
    have hkP : σ k ∉ P₀ := fun h ↦ hkQ (Finset.mem_image.mpr ⟨σ k, h, σ.symm_apply_apply _⟩)
    let S₀ := P₀ ∩ (suffixFin k).image σ
    have hP₀_eq : P₀ = (prefixFin k).image σ ∪ S₀ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, mem_prefixFin,
        mem_suffixFin, S₀]; constructor
      · intro hx; rcases lt_trichotomy (σ.symm x) k with hlt | heq | hgt
        · exact Or.inl ⟨σ.symm x, hlt, σ.apply_symm_apply x⟩
        · exact absurd (by rwa [← σ.apply_symm_apply x, heq] at hx) hkP
        · exact Or.inr ⟨hx, σ.symm x, hgt, σ.apply_symm_apply x⟩
      · rintro (⟨r, hr, hrx⟩ | ⟨hx, _⟩); exacts [hrx ▸ hpreP r hr, hx]
    have hdisj :=
      disj_pref_of_sub_suff σ k (Finset.inter_subset_right : S₀ ⊆ (suffixFin k).image σ)
    set pW := ∑ r ∈ prefixFin k, w (σ r); set pV := ∑ r ∈ prefixFin k, v (σ r)
    have hP₀_w : totalWeight w P₀ = pW + totalWeight w S₀ := by
      conv_lhs => rw [hP₀_eq, totalWeight_union_disjoint w hdisj]
      rw [totalWeight_def, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]
    have hP₀_v : totalValue v P₀ = pV + totalValue v S₀ := by
      conv_lhs => rw [hP₀_eq, totalValue_union_disjoint v hdisj]
      rw [totalValue_def, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]
    have hle_pW : pW ≤ c := by have := hP₀.1; omega
    have hlt_w : c < pW + w (σ k) + totalWeight w S₀ := by have := hP₀.2 (σ k) hkP; omega
    set hi := c - pW
    have hS₀_le : totalWeight w S₀ ≤ hi := by have := hP₀.1; omega
    have hS₀_ge : (if c + 1 ≤ pW + w (σ k) then 0 else c + 1 - pW - w (σ k)) ≤
        totalWeight w S₀ := by split_ifs <;> omega
    have hdp := dpLayer_spec true w v σ σ.injective hi (n - 1 - k.1) (by omega)
      (totalWeight w S₀) hS₀_le
    cases hcell : (dpLayer true w v σ hi (n - 1 - k.1)).getD (totalWeight w S₀) none with
    | none =>
      rw [hcell, suff_sort_eq] at hdp; exact absurd ⟨S₀, Finset.inter_subset_right, rfl⟩ hdp
    | some pS =>
      rcases pS with ⟨sV, S⟩; rw [hcell, suff_sort_eq] at hdp
      have hsV_le₀ : sV ≤ totalValue v S₀ := hdp.2.2.2 S₀ Finset.inter_subset_right rfl
      obtain ⟨bV, bS, hpick_s, hbV_le⟩ := mem_pickBestOpt_range true
        (fun s ↦ (dpLayer true w v σ hi (n - 1 - k.1)).getD s none)
        (if c + 1 ≤ pW + w (σ k) then 0 else c + 1 - pW - w (σ k)) hi _ hS₀_ge hS₀_le hcell
      simp only [↓reduceIte] at hbV_le
      have hmem_c : some (pV + bV, (prefixFin k).image σ ∪ bS) ∈
          (List.finRange n).map (fun k' ↦
            let pW' := ∑ r ∈ prefixFin k', w (itemAtRank w r)
            let pV' := ∑ r ∈ prefixFin k', v (itemAtRank w r)
            if pW' ≤ c then
              let lo' := if c + 1 ≤ pW' + w (itemAtRank w k') then 0
                else c + 1 - pW' - w (itemAtRank w k')
              let hi' := c - pW'
              let tbl' := dpLayer true w v (itemAtRank w) hi' (n - 1 - k'.1)
              match pickBestOpt true
                  ((List.range (hi' + 1 - lo')).map fun t ↦ tbl'.getD (lo' + t) none) with
              | none => none
              | some (sV', S') => some (pV' + sV', (prefixFin k').image (itemAtRank w) ∪ S')
            else none) :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, by
          dsimp only; rw [itemAtRank_eq_sort w, ite_eq_left hle_pW]
          dsimp only [σ, pW, pV, hi] at hpick_s ⊢; rw [hpick_s]⟩
      obtain ⟨val, P, hpick, hval⟩ := mem_pickBestOpt_opt true _ hmem_c
      simp only [↓reduceIte] at hval; refine ⟨val, P, ?_, by omega⟩
      dsimp only [exactPackCell]; rw [ite_eq_right huniv]; exact hpick

/-- Whenever all item weights are positive, `exactPackDPSol n w v c` returns a maximal packing. -/
theorem isMaximalPacking_exactPackDPSol (n : ℕ) (w v : Fin n → ℕ) (hw : ∀ i, 0 < w i) (c : ℕ) :
    IsMaximalPacking w c (exactPackDPSol n w v c) := by
  obtain ⟨P₀, hP₀⟩ := exists_isMaximalPacking w hw c
  obtain ⟨_, _, hbest, _⟩ := pack_exists_optimal w v c hP₀
  rw [exactPackDPSol_def, hbest]; exact (pack_cell_sound w v c hbest).1

/-- Whenever all item weights are positive, `exactPackDPSol n w v c` attains
`optMinMaxPackNat w v c` and equals `exactPackDP n w v c`. -/
theorem totalValue_exactPackDPSol_eq (n : ℕ) (w v : Fin n → ℕ) (hw : ∀ i, 0 < w i) (c : ℕ) :
    totalValue v (exactPackDPSol n w v c) = optMinMaxPackNat w v c ∧
      exactPackDP n w v c = optMinMaxPackNat w v c := by
  obtain ⟨Popt, hPopt, hvopt⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw c
  obtain ⟨val, P, hbest, hle⟩ := pack_exists_optimal w v c hPopt
  obtain ⟨hPmax, hPv⟩ := pack_cell_sound w v c hbest
  have hopt_le := optMinMaxPackNat_le_of_isMaximalPacking w v c hPmax
  rw [exactPackDPSol_def, exactPackDP_def, hbest, hPv, show val = optMinMaxPackNat w v c by omega]
  exact ⟨rfl, rfl⟩

/-- Real-cast optimality of `exactPackDP n w v c` when all weights are positive. -/
theorem natCast_exactPackDP_eq (n : ℕ) (w v : Fin n → ℕ) (hw : ∀ i, 0 < w i) (c : ℕ) :
    (exactPackDP n w v c : ℝ) = optMinMaxPack w (fun i ↦ (v i : ℝ)) c := by
  rw [(totalValue_exactPackDPSol_eq n w v hw c).2, natCast_optMinMaxPackNat w v hw c]

/-- Soundness of `exactCoverCell`: any `some (val, C)` output is a minimal cover of
value `val`. -/
theorem cover_cell_sound {n : ℕ} (w v : Fin n → ℕ) (d : ℕ) {val : ℕ}
    {C : Finset (Fin n)} (hbest : exactCoverCell n w v d = some (val, C)) :
    IsMinimalCover w d C ∧ totalValue v C = val := by
  dsimp only [exactCoverCell] at hbest; by_cases hd0 : d = 0
  · rw [ite_eq_left hd0] at hbest; cases hbest; exact ⟨⟨by omega, fun j hj ↦ by simp at hj⟩, rfl⟩
  · rw [ite_eq_right hd0] at hbest
    obtain ⟨k, _, hkc⟩ := List.mem_map.mp (pickBestOpt_some_mem false _ hbest)
    set σ := Tuple.sort w; rw [itemAtRank_eq_sort w] at hkc
    by_cases hdw : d ≤ w (σ k)
    · rw [ite_eq_left hdw] at hkc; cases hkc
      refine ⟨⟨by simpa using hdw, fun j hj ↦ ?_⟩, by simp⟩
      rw [Finset.mem_singleton.mp hj, Finset.erase_singleton, totalWeight_empty]; omega
    · rw [ite_eq_right hdw] at hkc
      cases hpick : pickBestOpt false _ with
      | none => rw [hpick] at hkc; cases hkc
      | some p =>
        rcases p with ⟨sV, S⟩; rw [hpick] at hkc; cases hkc
        obtain ⟨t, ht, htc⟩ := List.mem_map.mp (pickBestOpt_some_mem false _ hpick)
        rw [List.mem_range] at ht; set lo := d - w (σ k); set hi := d - 1
        have hlt_hi : lo + t ≤ hi := by dsimp only [lo, hi] at ht ⊢; omega
        have hspec := dpLayer_spec false w v σ σ.injective hi (n - 1 - k.1) (by omega)
          (lo + t) hlt_hi
        rw [show (dpLayer false w v σ hi (n - 1 - k.1)).getD (lo + t) none = some (sV, S)
          from htc, suff_sort_eq] at hspec
        obtain ⟨hSsub, hSw, hSv, _⟩ := hspec
        have hnot := notMem_of_sub_suff σ k hSsub
        have hW : totalWeight w (insert (σ k) S) = w (σ k) + (lo + t) := by
          rw [totalWeight_insert w hnot, hSw]
        refine ⟨⟨by rw [hW]; omega, fun j hj ↦ ?_⟩, by rw [totalValue_insert v hnot, hSv]⟩
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · rw [Finset.erase_insert hnot, hSw]; omega
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hSsub hjS)
          have hwj : w (σ k) ≤ w (σ r) := Tuple.monotone_sort w (le_of_lt (mem_suffixFin.mp hr))
          have hj_le : w (σ r) ≤ totalWeight w S := by
            simpa [totalWeight_singleton] using
              totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjS)
          rw [totalWeight_erase w hj, hW]; omega

private lemma cover_exists_optimal {n : ℕ} (w v : Fin n → ℕ) (d : ℕ) {C₀ : Finset (Fin n)}
    (hC₀ : IsMinimalCover w d C₀) :
    ∃ val C, exactCoverCell n w v d = some (val, C) ∧ totalValue v C₀ ≤ val := by
  by_cases hd0 : d = 0
  · subst hd0
    have hC₀_e : C₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have := hC₀.2 j hj; omega
    subst hC₀_e; exact ⟨0, ∅, by simp [exactCoverCell], by simp⟩
  · have hC₀_ne : C₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have := hC₀.1; rw [hemp, totalWeight_empty] at this; omega
    set σ := Tuple.sort w; let Q₀ := C₀.image σ.symm; let k := Q₀.min' (hC₀_ne.image _)
    have hk_mem : σ k ∈ C₀ := by
      obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp (Finset.min'_mem Q₀ (hC₀_ne.image _))
      exact ((Equiv.symm_apply_eq σ).mp hyk) ▸ hy
    let S₀ := C₀ ∩ (suffixFin k).image σ
    have hnot_S₀ :=
      notMem_of_sub_suff σ k (Finset.inter_subset_right : S₀ ⊆ (suffixFin k).image σ)
    have hC₀_eq : C₀ = insert (σ k) S₀ := by
      ext x; simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_image, mem_suffixFin, S₀]
      constructor
      · intro hx
        rcases eq_or_lt_of_le (Finset.min'_le Q₀ (σ.symm x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
          with heq | hlt
        · exact Or.inl (by dsimp only [k]; rw [heq, σ.apply_symm_apply])
        · exact Or.inr ⟨hx, σ.symm x, hlt, σ.apply_symm_apply x⟩
      · rintro (rfl | ⟨hx, _⟩); exacts [hk_mem, hx]
    have hC₀_w : totalWeight w C₀ = w (σ k) + totalWeight w S₀ := by
      conv_lhs => rw [hC₀_eq, totalWeight_insert w hnot_S₀]
    have hC₀_v : totalValue v C₀ = v (σ k) + totalValue v S₀ := by
      conv_lhs => rw [hC₀_eq, totalValue_insert v hnot_S₀]
    have hS₀_lt : totalWeight w S₀ < d := by
      have hmin := hC₀.2 (σ k) hk_mem; rwa [hC₀_eq, Finset.erase_insert hnot_S₀] at hmin
    have hcand : ∃ vc Cc, some (vc, Cc) ∈ (List.finRange n).map (fun k' ↦
          let wi := w (itemAtRank w k'); let vi := v (itemAtRank w k')
          if d ≤ wi then some (vi, {itemAtRank w k'})
          else
            let lo := d - wi; let hi := d - 1
            let tbl := dpLayer false w v (itemAtRank w) hi (n - 1 - k'.1)
            match pickBestOpt false
                ((List.range (hi + 1 - lo)).map fun t ↦ tbl.getD (lo + t) none) with
            | none => none | some (sV, S) => some (vi + sV, insert (itemAtRank w k') S)) ∧
        totalValue v C₀ ≤ vc := by
      by_cases hdw : d ≤ w (σ k)
      · have hS₀_e : S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hjS ↦ by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hjS).2
          have hwj : w (σ k) ≤ w (σ r) := Tuple.monotone_sort w (le_of_lt (mem_suffixFin.mp hr))
          have hle : w (σ r) ≤ totalWeight w S₀ := by
            simpa [totalWeight_singleton] using
              totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjS)
          omega
        rw [hS₀_e, totalValue_empty, add_zero] at hC₀_v
        refine ⟨v (σ k), {σ k}, List.mem_map.mpr ⟨k, List.mem_finRange k, ?_⟩, by omega⟩
        dsimp only; rw [itemAtRank_eq_sort w, ite_eq_left hdw]
      · set lo := d - w (σ k); set hi := d - 1
        have hS₀_le : totalWeight w S₀ ≤ hi := by omega
        have hS₀_ge : lo ≤ totalWeight w S₀ := by have := hC₀.1; omega
        have hdp := dpLayer_spec false w v σ σ.injective hi (n - 1 - k.1) (by omega)
          (totalWeight w S₀) hS₀_le
        cases hcell : (dpLayer false w v σ hi (n - 1 - k.1)).getD (totalWeight w S₀) none with
        | none =>
          rw [hcell, suff_sort_eq] at hdp; exact absurd ⟨S₀, Finset.inter_subset_right, rfl⟩ hdp
        | some pS =>
          rcases pS with ⟨sV, S⟩; rw [hcell, suff_sort_eq] at hdp
          have hsV_ge₀ : totalValue v S₀ ≤ sV := hdp.2.2.2 S₀ Finset.inter_subset_right rfl
          obtain ⟨bV, bS, hpick_s, hbV_ge⟩ := mem_pickBestOpt_range false
            (fun s ↦ (dpLayer false w v σ hi (n - 1 - k.1)).getD s none)
            lo hi _ hS₀_ge hS₀_le hcell
          simp only [Bool.false_eq_true, ↓reduceIte] at hbV_ge
          refine ⟨v (σ k) + bV, insert (σ k) bS, List.mem_map.mpr ⟨k, List.mem_finRange k, ?_⟩,
            by omega⟩
          dsimp only; rw [itemAtRank_eq_sort w, ite_eq_right hdw]
          dsimp only [σ, lo, hi] at hpick_s ⊢; rw [hpick_s]
    obtain ⟨vc, Cc, hmem_c, hvc⟩ := hcand
    obtain ⟨val, C, hpick_cand, hval⟩ := mem_pickBestOpt_opt false _ hmem_c
    simp only [Bool.false_eq_true, ↓reduceIte] at hval; refine ⟨val, C, ?_, le_trans hvc hval⟩
    dsimp only [exactCoverCell]; rw [ite_eq_right hd0]; exact hpick_cand

/-- Whenever weights are positive and `d ≤ totalWeight w Finset.univ`, `exactCoverDPSol n w v d`
returns a minimal cover for threshold `d`. -/
theorem isMinimalCover_exactCoverDPSol (n : ℕ) (w v : Fin n → ℕ)
    (_hw : ∀ i, 0 < w i) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    IsMinimalCover w d (exactCoverDPSol n w v d) := by
  obtain ⟨C₀, hC₀⟩ := exists_isMinimalCover w d hd
  obtain ⟨_, _, hbest, _⟩ := cover_exists_optimal w v d hC₀
  rw [exactCoverDPSol_def, hbest]; exact (cover_cell_sound w v d hbest).1

/-- Whenever weights are positive and `d ≤ totalWeight w Finset.univ`, `exactCoverDPSol n w v d`
attains `optMaxMinCoverNat w v d` and equals `exactCoverDP n w v d`. -/
theorem totalValue_exactCoverDPSol_eq (n : ℕ) (w v : Fin n → ℕ)
    (_hw : ∀ i, 0 < w i) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    totalValue v (exactCoverDPSol n w v d) = optMaxMinCoverNat w v d ∧
      exactCoverDP n w v d = optMaxMinCoverNat w v d := by
  obtain ⟨Copt, hCopt, hvopt⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v d hd
  obtain ⟨val, C, hbest, hge⟩ := cover_exists_optimal w v d hCopt
  obtain ⟨hCmin, hCv⟩ := cover_cell_sound w v d hbest
  have hle_opt := le_optMaxMinCoverNat_of_isMinimalCover w v d hCmin
  rw [exactCoverDPSol_def, exactCoverDP_def, hbest, hCv]
  rw [show val = optMaxMinCoverNat w v d by omega]
  exact ⟨rfl, rfl⟩

/-- Real-cast optimality of `exactCoverDP n w v d` when all weights are positive and
`d ≤ totalWeight w Finset.univ`. -/
theorem natCast_exactCoverDP_eq (n : ℕ) (w v : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    (exactCoverDP n w v d : ℝ) = optMaxMinCover w (fun i ↦ (v i : ℝ)) d := by
  rw [(totalValue_exactCoverDPSol_eq n w v hw d hd).2, natCast_optMaxMinCoverNat w v d hd]

end ExactDP

end Optimization
