module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Ring.AddAut
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Cyclic CI-Groups `C_8`, `C_9`, and `C_{18}` via Walk-Count Invariants

This module establishes positive CI classifications for the cyclic groups of orders `8`, `9`, and
`18` via directed closed-walk counting invariants:

1. **Directed walk-count invariants (internal proof helpers)**: for finite digraphs, the private
   helper `walkCount` counts directed walks of length `k`, is preserved by digraph isomorphisms,
   satisfies the Chapman–Kolmogorov composition law, and is uniform on the diagonal of every Cayley
   digraph.
2. **Cyclic CI-groups `C_8`, `C_9`, `C_{18}`**: fast computable walk-vector signatures separate
   all automorphism orbits of loopless inverse-closed connection sets on `Multiplicative (ZMod 8)`,
   `Multiplicative (ZMod 9)`, and `Multiplicative (ZMod 18)` (reducing `9 ∈ S` to `9 ∉ S` by
   complementation via parity of valency).

## Main declarations

- `Group.isCIGroup_multiplicative_zmod_eight`,
  `Group.isCIGroup_multiplicative_zmod_nine`,
  `Group.isCIGroup_multiplicative_zmod_eighteen`
-/

public section

open scoped Pointwise

namespace Group

/-! ### 1. Directed Walk-Count Invariants and Fast ZMod Walk Vectors -/

section WalkCounts

private lemma mem_ofAdd_image_inv_mul_iff {A : Type*} [AddCommGroup A] (S : Set A)
    (x y : Multiplicative A) :
    x⁻¹ * y ∈ Multiplicative.ofAdd '' S ↔ y.toAdd - x.toAdd ∈ S := by
  have hxy : x⁻¹ * y = Multiplicative.ofAdd (y.toAdd - x.toAdd) :=
    Multiplicative.toAdd.injective (by simp [sub_eq_add_neg, add_comm])
  rw [hxy, Multiplicative.ofAdd.injective.mem_set_image]

private def walkCount {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : ℕ → V → V → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w : V, walkCount D k u w * if D.Adj w v then 1 else 0

private lemma walkCount_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D₁ : Digraph V} {D₂ : Digraph W} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (φ : D₁.Iso D₂) (k : ℕ) (u v : V) :
    walkCount D₁ k u v = walkCount D₂ k (φ u) (φ v) := by
  induction k generalizing v with
  | zero => simp [walkCount, φ.injective.eq_iff]
  | succ k ih =>
    simp only [walkCount]
    refine Fintype.sum_equiv φ.toEquiv _ _ fun w ↦ ?_
    simp only [ih w, RelIso.coe_fn_toEquiv, φ.map_rel_iff]

private lemma walkCount_cayley_self {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidableRel (Digraph.cayley G S).Adj] (k : ℕ) (x : G) :
    walkCount (Digraph.cayley G S) k x x = walkCount (Digraph.cayley G S) k 1 1 := by
  simpa using walkCount_eq_of_iso (Digraph.cayleyLeftMulIso G S x⁻¹) k x x

private lemma walkCount_add {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (a b : ℕ) (u v : V) :
    walkCount D (a + b) u v = ∑ w : V, walkCount D a u w * walkCount D b w v := by
  induction b generalizing v with
  | zero =>
    simp only [Nat.add_zero, walkCount, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | succ b ih =>
    rw [← Nat.add_assoc, walkCount]
    simp_rw [ih, walkCount, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

private lemma walkCount_cayley_add_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidableRel (Digraph.cayley G S).Adj] (a b : ℕ) :
    walkCount (Digraph.cayley G S) (a + b) 1 1 =
      ∑ w : G, walkCount (Digraph.cayley G S) a 1 w * walkCount (Digraph.cayley G S) b 1 w⁻¹ := by
  rw [walkCount_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1; simpa using walkCount_eq_of_iso (Digraph.cayleyLeftMulIso G S w⁻¹) b w 1

private lemma walkCount_cayley_two_of_inv_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidablePred (· ∈ S)] [DecidableRel (Digraph.cayley G S).Adj] (hinv : S⁻¹ = S) :
    walkCount (Digraph.cayley G S) 2 1 1 = ∑ w : G, if w ∈ S then 1 else 0 := by
  have h1 : ∀ w : G, walkCount (Digraph.cayley G S) 1 1 w = if w ∈ S then 1 else 0 := fun w ↦ by
    simp only [walkCount, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Digraph.cayley_adj, inv_one, one_mul]
  change ∑ w : G, walkCount (Digraph.cayley G S) 1 1 w *
      (if (Digraph.cayley G S).Adj w 1 then 1 else 0) = _
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [h1 w]
  have hw_inv : w⁻¹ ∈ S ↔ w ∈ S := by rw [← Set.mem_inv, hinv]
  by_cases hw : w ∈ S <;> simp [Digraph.cayley_adj, hw, hw_inv.mpr]

private lemma list_foldl_add_eq_sum {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x ↦ acc + f x) init = init + ∑ x ∈ L.toFinset, f x := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∉ t.toFinset := by simpa using hL.1
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sum_insert ha]
    rw [ih hL.2, add_assoc]

private def natWalkStep (N : ℕ) (S : List ℕ) (prev : List ℕ) : List ℕ :=
  (List.range N).map fun v ↦ S.foldl (fun acc s ↦ acc + prev.getD ((v + (N - s % N)) % N) 0) 0

private def natWalkVec (N : ℕ) (S : List ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map fun v ↦ if v = 0 then 1 else 0
  | k + 1 => natWalkStep N S (natWalkVec N S k)

private lemma getD_map_range {α : Type*} (N : ℕ) (f : ℕ → α) (d : α) {v : ℕ} (hv : v < N) :
    ((List.range N).map f).getD v d = f v := by
  have hlt : v < ((List.range N).map f).length := by simp [hv]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp

private lemma zmod_sub_val {N : ℕ} [NeZero N] (v s : ZMod N) :
    (v - s).val = (v.val + (N - s.val % N)) % N := by
  have hs : s.val < N := s.val_lt
  have hmod : s.val % N = s.val := Nat.mod_eq_of_lt hs
  rw [hmod, ← ZMod.val_natCast N (v.val + (N - s.val))]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub hs.le, ZMod.natCast_zmod_val, ZMod.natCast_self,
    ZMod.natCast_zmod_val, zero_sub, sub_eq_add_neg]

private lemma natWalkVec_getD (N : ℕ) [NeZero N] (L : List (ZMod N)) (hL : L.Nodup)
    [DecidableRel (Digraph.cayley (Multiplicative (ZMod N))
      (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))).Adj]
    (k : ℕ) (v : ZMod N) :
    (natWalkVec N (L.map ZMod.val) k).getD v.val 0 =
      walkCount (Digraph.cayley (Multiplicative (ZMod N))
        (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))) k 1 (Multiplicative.ofAdd v) := by
  induction k generalizing v with
  | zero =>
    change ((List.range N).map fun i ↦ if i = 0 then 1 else 0).getD v.val 0 =
      if (1 : Multiplicative (ZMod N)) = Multiplicative.ofAdd v then 1 else 0
    rw [getD_map_range N _ 0 v.val_lt]
    have hv0 : v.val = 0 ↔ (1 : Multiplicative (ZMod N)) = Multiplicative.ofAdd v := by
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.val_eq_zero, eq_comm]
    simp [hv0]
  | succ k ih =>
    change (natWalkStep N (L.map ZMod.val) (natWalkVec N (L.map ZMod.val) k)).getD v.val 0 = _
    dsimp [natWalkStep]
    rw [getD_map_range N _ 0 v.val_lt, List.foldl_map]
    have hstep_fold : L.foldl (fun acc s ↦
          acc + (natWalkVec N (L.map ZMod.val) k).getD ((v.val + (N - s.val % N)) % N) 0) 0 =
        ∑ s ∈ L.toFinset, (natWalkVec N (L.map ZMod.val) k).getD (v - s).val 0 := by
      rw [list_foldl_add_eq_sum L hL, zero_add]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [zmod_sub_val]
    rw [hstep_fold, walkCount]
    have hsum1 : ∑ w : Multiplicative (ZMod N),
        walkCount (Digraph.cayley (Multiplicative (ZMod N))
          (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))) k 1 w *
          (if (Digraph.cayley (Multiplicative (ZMod N))
            (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))).Adj w
              (Multiplicative.ofAdd v) then 1 else 0) =
        ∑ u : ZMod N, (natWalkVec N (L.map ZMod.val) k).getD u.val 0 *
          (if v - u ∈ L.toFinset then 1 else 0) := by
      refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun w ↦ ?_
      have ihw := ih w.toAdd
      rw [ofAdd_toAdd w] at ihw
      rw [← ihw]
      congr 1
      have hadj : (Digraph.cayley (Multiplicative (ZMod N))
          (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))).Adj w (Multiplicative.ofAdd v) ↔
          v - w.toAdd ∈ L.toFinset := by
        rw [Digraph.cayley_adj, mem_ofAdd_image_inv_mul_iff]; rfl
      exact ite_congr (propext hadj) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hsum1]
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun u ↦ v - u) (fun s ↦ v - s) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simpa using hu
    · intro s hs; simpa using hs
    · intro u _; simp
    · intro s _; simp
    · intro u _; simp

private def natDotNeg (N : ℕ) (v₁ v₂ : List ℕ) : ℕ :=
  (List.range N).foldl (fun acc i ↦ acc + v₁.getD i 0 * v₂.getD ((N - i) % N) 0) 0

private lemma natDotNeg_eq_walkCount (N : ℕ) [NeZero N] (L : List (ZMod N)) (hL : L.Nodup)
    [DecidableRel (Digraph.cayley (Multiplicative (ZMod N))
      (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))).Adj]
    (a b : ℕ) :
    natDotNeg N (natWalkVec N (L.map ZMod.val) a) (natWalkVec N (L.map ZMod.val) b) =
      walkCount (Digraph.cayley (Multiplicative (ZMod N))
        (Multiplicative.ofAdd '' (L.toFinset : Set (ZMod N)))) (a + b) 1 1 := by
  dsimp [natDotNeg]
  rw [list_foldl_add_eq_sum (List.range N) List.nodup_range, zero_add, walkCount_cayley_add_one]
  symm
  refine Finset.sum_nbij' (fun w : Multiplicative (ZMod N) ↦ w.toAdd.val)
    (fun i : ℕ ↦ Multiplicative.ofAdd (i : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro w _; simp [w.toAdd.val_lt]
  · intro i _; exact Finset.mem_univ _
  · intro w _; exact Multiplicative.toAdd.injective (by simp)
  · intro i hi
    have hi' : i < N := by simpa using hi
    simpa using ZMod.val_natCast_of_lt hi'
  · intro w _
    have h1 := natWalkVec_getD N L hL a w.toAdd
    have h2 := natWalkVec_getD N L hL b (-w.toAdd)
    rw [ofAdd_toAdd w] at h1
    rw [show Multiplicative.ofAdd (-w.toAdd) = w⁻¹ from Multiplicative.toAdd.injective (by simp)]
      at h2
    have hneg : (-w.toAdd).val = (N - w.toAdd.val) % N := by
      have := zmod_sub_val (0 : ZMod N) w.toAdd
      simpa [Nat.mod_eq_of_lt w.toAdd.val_lt] using this
    rw [← h1, ← h2, hneg]

private def bitsToNatAux : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNatAux k (fun i ↦ f (i + 1))

private lemma bitsToNatAux_lt (k : ℕ) (f : ℕ → Bool) : bitsToNatAux k f < 2 ^ k := by
  induction k generalizing f with
  | zero => simp [bitsToNatAux]
  | succ k ih =>
    have := ih (fun i ↦ f (i + 1))
    dsimp [bitsToNatAux]; cases f 0 <;> simp [pow_succ'] <;> omega

private lemma bitsToNatAux_testBit (k : ℕ) (f : ℕ → Bool) {i : ℕ} (hi : i < k) :
    (bitsToNatAux k f).testBit i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    dsimp [bitsToNatAux]
    rcases i with _ | i
    · cases f 0 <;> simp
    · have hi' : i < k := Nat.lt_of_succ_lt_succ hi
      have hdiv_false : (0 + 2 * bitsToNatAux k (fun j ↦ f (j + 1))) / 2 =
          bitsToNatAux k (fun j ↦ f (j + 1)) := by omega
      have hdiv_true : (1 + 2 * bitsToNatAux k (fun j ↦ f (j + 1))) / 2 =
          bitsToNatAux k (fun j ↦ f (j + 1)) := by omega
      cases h0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_succ, hdiv_false]
        exact ih (fun j ↦ f (j + 1)) hi'
      · simp only [↓reduceIte, Nat.testBit_succ, hdiv_true]
        exact ih (fun j ↦ f (j + 1)) hi'

private def maskList {N d : ℕ} (pairs : Fin d → List (ZMod N)) (m : ℕ) : List (ZMod N) :=
  (List.finRange d).flatMap fun i ↦ if m.testBit i.val then pairs i else []

private lemma maskList_sublist {N d : ℕ} (pairs : Fin d → List (ZMod N)) (m : ℕ) :
    List.Sublist (maskList pairs m) ((List.finRange d).flatMap pairs) := by
  dsimp [maskList]
  induction List.finRange d with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    split_ifs
    · exact List.Sublist.append (List.Sublist.refl _) ih
    · exact List.Sublist.trans ih (List.sublist_append_right _ _)

private def scaleNat (d : ℕ) (σinv : Fin d → Fin d) (m : ℕ) : ℕ :=
  bitsToNatAux d fun i ↦ if h : i < d then m.testBit (σinv ⟨i, h⟩).val else false

private lemma scaleNat_testBit (d : ℕ) (σinv : Fin d → Fin d) (m : ℕ) (i : Fin d) :
    (scaleNat d σinv m).testBit i.val = m.testBit (σinv i).val := by
  dsimp [scaleNat]; rw [bitsToNatAux_testBit d _ i.isLt]; simp [i.isLt]

private def isStrictMonoList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictMonoList (b :: rest)

private lemma pairwise_lt_of_isStrictMonoList : ∀ l : List ℕ,
    isStrictMonoList l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictMonoList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictMonoList (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hcr)

private lemma eq_of_sig_eq_on_strictMono {reps : List ℕ} {sig : ℕ → ℕ}
    (hmono : isStrictMonoList (reps.map sig) = true)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ reps) (hr₂ : r₂ ∈ reps) (hsig : sig r₁ = sig r₂) : r₁ = r₂ := by
  have hpw := pairwise_lt_of_isStrictMonoList (reps.map sig) hmono
  have hnodup : (reps.map sig).Nodup := hpw.imp ne_of_lt
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr₂
  have hi' : i < (reps.map sig).length := by simp [hi]
  have hj' : j < (reps.map sig).length := by simp [hj]
  have hij : (⟨i, hi'⟩ : Fin (reps.map sig).length) = ⟨j, hj'⟩ :=
    (List.nodup_iff_injective_getElem.mp hnodup) (by simpa using hsig)
  have heq : i = j := congrArg Fin.val hij
  subst heq; rfl

private lemma mulAut_zmod_orbit_of_perm {N d : ℕ} (pairs : Fin d → List (ZMod N))
    (u : (ZMod N)ˣ) (σ σinv : Fin d → Fin d)
    (hinv : ∀ i : Fin d, σ (σinv i) = i)
    (hspec : ∀ (i : Fin d) (x : ZMod N), (u : ZMod N) * x ∈ pairs i ↔ x ∈ pairs (σinv i))
    (m : ℕ) :
    (AddEquiv.toMultiplicative (AddAut.mulLeft u)) ''
        (Multiplicative.ofAdd '' ((maskList pairs m).toFinset : Set (ZMod N))) =
      Multiplicative.ofAdd ''
        ((maskList pairs (scaleNat d σinv m)).toFinset : Set (ZMod N)) := by
  have hss (i : Fin d) : σinv (σ i) = i :=
    (Finite.injective_iff_surjective.mpr (fun j ↦ ⟨σinv j, hinv j⟩)) (hinv (σ i))
  ext y
  rw [← ofAdd_toAdd y]
  have heq : (AddEquiv.toMultiplicative (AddAut.mulLeft u)) ''
      (Multiplicative.ofAdd '' ((maskList pairs m).toFinset : Set (ZMod N))) =
      Multiplicative.ofAdd ''
        ((fun x : ZMod N ↦ (u : ZMod N) * x) '' ((maskList pairs m).toFinset : Set (ZMod N))) := by
    rw [← Set.image_comp, ← Set.image_comp]; rfl
  rw [heq, Multiplicative.ofAdd.injective.mem_set_image,
    Multiplicative.ofAdd.injective.mem_set_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    simp only [Finset.mem_coe, List.mem_toFinset, maskList, List.mem_flatMap, List.mem_finRange,
      true_and] at hx ⊢
    rcases hx with ⟨i, hi⟩
    split_ifs at hi with hb
    · refine ⟨σ i, ?_⟩
      rw [scaleNat_testBit, hss, ite_eq_left hb, ← hxy, hspec, hss]; exact hi
    · simp at hi
  · intro hy
    simp only [Finset.mem_coe, List.mem_toFinset, maskList, List.mem_flatMap, List.mem_finRange,
      true_and] at hy
    rcases hy with ⟨i, hi⟩
    split_ifs at hi with hb
    · refine ⟨(u⁻¹ : (ZMod N)ˣ) * y.toAdd, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_coe, List.mem_toFinset, maskList, List.mem_flatMap, List.mem_finRange,
        true_and]
      refine ⟨σinv i, ?_⟩
      rw [scaleNat_testBit] at hb
      rw [ite_eq_left hb, ← hspec i]
      simpa [← mul_assoc] using hi
    · simp at hi

private lemma isCIGroup_of_canon {N d : ℕ} (pairs : Fin d → List (ZMod N))
    (uFun : Fin 3 → (ZMod N)ˣ) (σFun σinvFun : Fin 3 → Fin d → Fin d)
    (hinv_perm : ∀ k : Fin 3, ∀ i : Fin d, σFun k (σinvFun k i) = i)
    (hspec : ∀ (k : Fin 3) (i : Fin d) (x : ZMod N),
      (uFun k : ZMod N) * x ∈ pairs i ↔ x ∈ pairs (σinvFun k i))
    (reps : List ℕ) (sig : ℕ → ℕ)
    (hmono : isStrictMonoList (reps.map sig) = true)
    (hsig_inv : ∀ m₁ m₂ : ℕ,
      Nonempty ((Digraph.cayley (Multiplicative (ZMod N))
          (Multiplicative.ofAdd '' ((maskList pairs m₁).toFinset : Set (ZMod N)))).Iso
        (Digraph.cayley (Multiplicative (ZMod N))
          (Multiplicative.ofAdd '' ((maskList pairs m₂).toFinset : Set (ZMod N))))) →
      sig m₁ = sig m₂)
    (hcover : ∀ m : ℕ, m < 2 ^ d → ∃ k : Fin 3, scaleNat d (σinvFun k) m ∈ reps)
    {S₁ S₂ : Set (Multiplicative (ZMod N))}
    (hm₁ : ∃ m₁ < 2 ^ d, S₁ = Multiplicative.ofAdd '' ((maskList pairs m₁).toFinset : Set (ZMod N)))
    (hm₂ : ∃ m₂ < 2 ^ d, S₂ = Multiplicative.ofAdd '' ((maskList pairs m₂).toFinset : Set (ZMod N)))
    (φ : (Digraph.cayley (Multiplicative (ZMod N)) S₁).Iso
      (Digraph.cayley (Multiplicative (ZMod N)) S₂)) :
    ∃ α : MulAut (Multiplicative (ZMod N)), α '' S₁ = S₂ := by
  rcases hm₁ with ⟨m₁, hm1_lt, rfl⟩
  rcases hm₂ with ⟨m₂, hm2_lt, rfl⟩
  obtain ⟨k₁, hk₁⟩ := hcover m₁ hm1_lt
  obtain ⟨k₂, hk₂⟩ := hcover m₂ hm2_lt
  let α₁ : MulAut (Multiplicative (ZMod N)) := AddEquiv.toMultiplicative (AddAut.mulLeft (uFun k₁))
  let α₂ : MulAut (Multiplicative (ZMod N)) := AddEquiv.toMultiplicative (AddAut.mulLeft (uFun k₂))
  have hα₁ : α₁ '' (Multiplicative.ofAdd '' ((maskList pairs m₁).toFinset : Set (ZMod N))) =
      Multiplicative.ofAdd ''
        ((maskList pairs (scaleNat d (σinvFun k₁) m₁)).toFinset : Set (ZMod N)) :=
    mulAut_zmod_orbit_of_perm pairs (uFun k₁) (σFun k₁) (σinvFun k₁)
      (hinv_perm k₁) (hspec k₁) m₁
  have hα₂ : α₂ '' (Multiplicative.ofAdd '' ((maskList pairs m₂).toFinset : Set (ZMod N))) =
      Multiplicative.ofAdd ''
        ((maskList pairs (scaleNat d (σinvFun k₂) m₂)).toFinset : Set (ZMod N)) :=
    mulAut_zmod_orbit_of_perm pairs (uFun k₂) (σFun k₂) (σinvFun k₂)
      (hinv_perm k₂) (hspec k₂) m₂
  have hφ₁ : (Digraph.cayley (Multiplicative (ZMod N))
      (Multiplicative.ofAdd '' ((maskList pairs (scaleNat d (σinvFun k₁) m₁)).toFinset :
        Set (ZMod N)))).Iso
      (Digraph.cayley (Multiplicative (ZMod N))
        (Multiplicative.ofAdd '' ((maskList pairs m₁).toFinset : Set (ZMod N)))) :=
    (hα₁ ▸ Digraph.cayleyMulAutIso α₁ _).symm
  have hφ₂ : (Digraph.cayley (Multiplicative (ZMod N))
      (Multiplicative.ofAdd '' ((maskList pairs m₂).toFinset : Set (ZMod N)))).Iso
      (Digraph.cayley (Multiplicative (ZMod N))
        (Multiplicative.ofAdd '' ((maskList pairs (scaleNat d (σinvFun k₂) m₂)).toFinset :
          Set (ZMod N)))) :=
    hα₂ ▸ Digraph.cayleyMulAutIso α₂ _
  have hr_eq : scaleNat d (σinvFun k₁) m₁ = scaleNat d (σinvFun k₂) m₂ :=
    eq_of_sig_eq_on_strictMono hmono hk₁ hk₂ (hsig_inv _ _ ⟨hφ₁.trans (φ.trans hφ₂)⟩)
  refine ⟨α₂.symm * α₁, ?_⟩
  calc (α₂.symm * α₁ : MulAut (Multiplicative (ZMod N))) ''
        (Multiplicative.ofAdd '' ((maskList pairs m₁).toFinset : Set (ZMod N)))
      = α₂.symm '' (α₁ '' (Multiplicative.ofAdd ''
          ((maskList pairs m₁).toFinset : Set (ZMod N)))) := Set.image_comp α₂.symm α₁ _
    _ = α₂.symm '' (α₂ '' (Multiplicative.ofAdd ''
          ((maskList pairs m₂).toFinset : Set (ZMod N)))) := by rw [hα₁, hr_eq, ← hα₂]
    _ = Multiplicative.ofAdd '' ((maskList pairs m₂).toFinset : Set (ZMod N)) := by
        rw [← Set.image_comp]; ext x; simp

private lemma loopless_symm_zmod_mask {N d : ℕ} [NeZero N] (pairs : Fin d → List (ZMod N))
    (pairIdx : ZMod N → Option (Fin d))
    (hnone : ∀ x : ZMod N, pairIdx x = none →
      (x = 0 ∨ (N = 18 ∧ x = 9)) ∧ ∀ i : Fin d, x ∉ pairs i)
    (hsome : ∀ (x : ZMod N) (i : Fin d), pairIdx x = some i →
      (x = (i.val + 1 : ℕ) ∨ x = -((i.val + 1 : ℕ) : ZMod N)) ∧
        ∀ j : Fin d, x ∈ pairs j ↔ j = i)
    {S : Set (Multiplicative (ZMod N))} (h1 : (1 : Multiplicative (ZMod N)) ∉ S)
    (hinv : S⁻¹ = S) (h9 : N = 18 → Multiplicative.ofAdd (9 : ZMod N) ∉ S) :
    ∃ m < 2 ^ d, S = Multiplicative.ofAdd '' ((maskList pairs m).toFinset : Set (ZMod N)) := by
  classical
  let f : ℕ → Bool := fun i ↦ decide (Multiplicative.ofAdd ((i + 1 : ℕ) : ZMod N) ∈ S)
  let m := bitsToNatAux d f
  refine ⟨m, bitsToNatAux_lt d f, ?_⟩
  ext y
  rw [← ofAdd_toAdd y, Multiplicative.ofAdd.injective.mem_set_image]
  simp only [Finset.mem_coe, List.mem_toFinset, maskList, List.mem_flatMap, List.mem_finRange,
    true_and]
  rcases hpi : pairIdx y.toAdd with _ | i
  · obtain ⟨hx, hnot⟩ := hnone y.toAdd hpi
    have hy_not : Multiplicative.ofAdd y.toAdd ∉ S := by
      rcases hx with h0 | ⟨rfl, h9'⟩
      · simpa [h0] using h1
      · simpa [h9'] using h9 rfl
    refine iff_of_false hy_not fun ⟨j, hj⟩ ↦ ?_
    split_ifs at hj
    · exact hnot j hj
    · simp at hj
  · obtain ⟨hx, hiff⟩ := hsome y.toAdd i hpi
    have hbit : m.testBit i.val = true ↔ Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod N) ∈ S := by
      dsimp [m]; rw [bitsToNatAux_testBit d f i.isLt]; simp [f]
    have hmem_S : Multiplicative.ofAdd y.toAdd ∈ S ↔
        Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod N) ∈ S := by
      rcases hx with h | h
      · rw [h]
      · rw [h, show Multiplicative.ofAdd (-((i.val + 1 : ℕ) : ZMod N)) =
          (Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod N))⁻¹ from
          Multiplicative.toAdd.injective (by simp), ← Set.mem_inv, hinv]
    constructor
    · intro hy; refine ⟨i, ?_⟩; rw [ite_eq_left (hbit.mpr (hmem_S.mp hy))]; exact (hiff i).mpr rfl
    · rintro ⟨j, hj⟩
      split_ifs at hj with hb
      · obtain rfl := (hiff j).mp hj; exact hmem_S.mpr (hbit.mp hb)
      · simp at hj

private lemma walkCount_eq_of_natWalkVec {N d : ℕ} [NeZero N] (pairs : Fin d → List (ZMod N))
    (hfull : ((List.finRange d).flatMap pairs).Nodup) {m₁ m₂ : ℕ}
    (ψ : (Digraph.cayley (Multiplicative (ZMod N))
        (Multiplicative.ofAdd '' ((maskList pairs m₁).toFinset : Set (ZMod N)))).Iso
      (Digraph.cayley (Multiplicative (ZMod N))
        (Multiplicative.ofAdd '' ((maskList pairs m₂).toFinset : Set (ZMod N))))) (k : ℕ) :
    (natWalkVec N ((maskList pairs m₁).map ZMod.val) k).getD 0 0 =
      (natWalkVec N ((maskList pairs m₂).map ZMod.val) k).getD 0 0 := by
  classical
  have hn₁ := (maskList_sublist pairs m₁).nodup hfull
  have hn₂ := (maskList_sublist pairs m₂).nodup hfull
  have h1 := natWalkVec_getD N (maskList pairs m₁) hn₁ k (0 : ZMod N)
  have h2 := natWalkVec_getD N (maskList pairs m₂) hn₂ k (0 : ZMod N)
  rw [ZMod.val_zero, ofAdd_zero] at h1 h2
  rw [h1, h2, walkCount_eq_of_iso ψ k 1 1, walkCount_cayley_self]

end WalkCounts

/-! ### 2. Cyclic CI-Groups `C_8`, `C_9`, and `C_{18}` -/

section CyclicCI

private def pairs8 : Fin 4 → List (ZMod 8)
  | 0 => [1, 7] | 1 => [2, 6] | 2 => [3, 5] | 3 => [4]

private def pairIdx8 (x : ZMod 8) : Option (Fin 4) :=
  if x = 1 ∨ x = 7 then some 0 else if x = 2 ∨ x = 6 then some 1
  else if x = 3 ∨ x = 5 then some 2 else if x = 4 then some 3 else none

private def units8 : Fin 3 → (ZMod 8)ˣ
  | 0 => 1 | 1 => ZMod.unitOfCoprime 3 (by decide) | 2 => 1

private def perm8 : Fin 3 → Fin 4 → Fin 4
  | 1, 0 => 2 | 1, 2 => 0 | _, i => i

private def reps8 : List ℕ := [0, 8, 1, 2, 9, 10, 5, 3, 11, 13, 7, 15]

private def natPairs8 (m : ℕ) : List ℕ :=
  (if m.testBit 0 then [1, 7] else []) ++ (if m.testBit 1 then [2, 6] else []) ++
  (if m.testBit 2 then [3, 5] else []) ++ (if m.testBit 3 then [4] else [])

private lemma natPairs8_eq (m : ℕ) : natPairs8 m = (maskList pairs8 m).map ZMod.val := by
  simp [natPairs8, maskList, List.finRange, pairs8]
  split_ifs <;> rfl

private def sig8 (m : ℕ) : ℕ :=
  let L := natPairs8 m
  let v2 := natWalkVec 8 L 2
  let v3 := natWalkVec 8 L 3
  let v4 := natWalkVec 8 L 4
  (v2.getD 0 0 * 100 + v3.getD 0 0) * 1000 + v4.getD 0 0

private lemma pairs8_nodup : ((List.finRange 4).flatMap pairs8).Nodup := by decide

private lemma perm8_inv (k : Fin 3) (i : Fin 4) : perm8 k (perm8 k i) = i := by revert k i; decide

private lemma perm8_spec (k : Fin 3) (i : Fin 4) (x : ZMod 8) :
    (units8 k : ZMod 8) * x ∈ pairs8 i ↔ x ∈ pairs8 (perm8 k i) := by revert k i x; decide

private lemma pairIdx8_none (x : ZMod 8) :
    pairIdx8 x = none → (x = 0 ∨ (8 = 18 ∧ x = 9)) ∧ ∀ i : Fin 4, x ∉ pairs8 i := by
  revert x; decide

private lemma pairIdx8_some (x : ZMod 8) (i : Fin 4) :
    pairIdx8 x = some i →
      (x = (i.val + 1 : ℕ) ∨ x = -((i.val + 1 : ℕ) : ZMod 8)) ∧
        ∀ j : Fin 4, x ∈ pairs8 j ↔ j = i := by revert x i; decide

private lemma sig8_mono : isStrictMonoList (reps8.map sig8) = true := by decide

private lemma cover8_check :
    (List.range 16).all (fun m ↦
      reps8.contains (min (scaleNat 4 (perm8 0) m) (scaleNat 4 (perm8 1) m))) = true := by decide

/-- The cyclic group `Multiplicative (ZMod 8)` is a CI-group. -/
theorem isCIGroup_multiplicative_zmod_eight : IsCIGroup (Multiplicative (ZMod 8)) := by
  rw [isCIGroup_iff_loopless]
  intro S₁ S₂ h1S₁ h1S₂ hinv₁ hinv₂ ⟨φ⟩
  have hcov : ∀ m : ℕ, m < 2 ^ 4 → ∃ k : Fin 3, scaleNat 4 (perm8 k) m ∈ reps8 := fun m hm ↦ by
    have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp cover8_check m (by simpa using hm))
    rcases le_total (scaleNat 4 (perm8 0) m) (scaleNat 4 (perm8 1) m) with hle | hle
    · exact ⟨0, by rwa [min_eq_left hle] at hmem⟩
    · exact ⟨1, by rwa [min_eq_right hle] at hmem⟩
  exact isCIGroup_of_canon pairs8 units8 perm8 perm8 perm8_inv perm8_spec reps8 sig8 sig8_mono
    (fun m₁ m₂ ⟨ψ⟩ ↦ by
      simp only [sig8, natPairs8_eq, walkCount_eq_of_natWalkVec pairs8 pairs8_nodup ψ])
    hcov
    (loopless_symm_zmod_mask pairs8 pairIdx8 pairIdx8_none pairIdx8_some h1S₁ hinv₁ (by omega))
    (loopless_symm_zmod_mask pairs8 pairIdx8 pairIdx8_none pairIdx8_some h1S₂ hinv₂ (by omega)) φ

private def pairs9 : Fin 4 → List (ZMod 9)
  | 0 => [1, 8] | 1 => [2, 7] | 2 => [3, 6] | 3 => [4, 5]

private def pairIdx9 (x : ZMod 9) : Option (Fin 4) :=
  if x = 1 ∨ x = 8 then some 0 else if x = 2 ∨ x = 7 then some 1
  else if x = 3 ∨ x = 6 then some 2 else if x = 4 ∨ x = 5 then some 3 else none

private def units9 : Fin 3 → (ZMod 9)ˣ
  | 0 => 1 | 1 => ZMod.unitOfCoprime 2 (by decide) | 2 => ZMod.unitOfCoprime 4 (by decide)

private def perm9 : Fin 3 → Fin 4 → Fin 4
  | 1, 0 => 1 | 1, 1 => 3 | 1, 3 => 0
  | 2, 0 => 3 | 2, 1 => 0 | 2, 3 => 1
  | _, i => i

private def perm9Inv : Fin 3 → Fin 4 → Fin 4
  | 1, i => perm9 2 i | 2, i => perm9 1 i | _, i => i

private def reps9 : List ℕ := [0, 1, 4, 5, 3, 11, 7, 15]

private def natPairs9 (m : ℕ) : List ℕ :=
  (if m.testBit 0 then [1, 8] else []) ++ (if m.testBit 1 then [2, 7] else []) ++
  (if m.testBit 2 then [3, 6] else []) ++ (if m.testBit 3 then [4, 5] else [])

private lemma natPairs9_eq (m : ℕ) : natPairs9 m = (maskList pairs9 m).map ZMod.val := by
  simp [natPairs9, maskList, List.finRange, pairs9]
  split_ifs <;> rfl

private def sig9 (m : ℕ) : ℕ :=
  let L := natPairs9 m
  (natWalkVec 9 L 2).getD 0 0 * 100 + (natWalkVec 9 L 3).getD 0 0

private lemma pairs9_nodup : ((List.finRange 4).flatMap pairs9).Nodup := by decide

private lemma perm9_inv (k : Fin 3) (i : Fin 4) : perm9 k (perm9Inv k i) = i := by
  revert k i; decide

private lemma perm9_spec (k : Fin 3) (i : Fin 4) (x : ZMod 9) :
    (units9 k : ZMod 9) * x ∈ pairs9 i ↔ x ∈ pairs9 (perm9Inv k i) := by revert k i x; decide

private lemma pairIdx9_none (x : ZMod 9) :
    pairIdx9 x = none → (x = 0 ∨ (9 = 18 ∧ x = 9)) ∧ ∀ i : Fin 4, x ∉ pairs9 i := by
  revert x; decide

private lemma pairIdx9_some (x : ZMod 9) (i : Fin 4) :
    pairIdx9 x = some i →
      (x = (i.val + 1 : ℕ) ∨ x = -((i.val + 1 : ℕ) : ZMod 9)) ∧
        ∀ j : Fin 4, x ∈ pairs9 j ↔ j = i := by revert x i; decide

private lemma sig9_mono : isStrictMonoList (reps9.map sig9) = true := by decide

private lemma cover9_check :
    (List.range 16).all (fun m ↦ reps9.contains (min (scaleNat 4 (perm9Inv 0) m)
      (min (scaleNat 4 (perm9Inv 1) m) (scaleNat 4 (perm9Inv 2) m)))) = true := by decide

/-- The cyclic group `Multiplicative (ZMod 9)` is a CI-group. -/
theorem isCIGroup_multiplicative_zmod_nine : IsCIGroup (Multiplicative (ZMod 9)) := by
  rw [isCIGroup_iff_loopless]
  intro S₁ S₂ h1S₁ h1S₂ hinv₁ hinv₂ ⟨φ⟩
  have hcov : ∀ m : ℕ, m < 2 ^ 4 → ∃ k : Fin 3, scaleNat 4 (perm9Inv k) m ∈ reps9 := fun m hm ↦ by
    have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp cover9_check m (by simpa using hm))
    rcases le_total (scaleNat 4 (perm9Inv 1) m) (scaleNat 4 (perm9Inv 2) m) with h12 | h12
    · rw [min_eq_left h12] at hmem
      rcases le_total (scaleNat 4 (perm9Inv 0) m) (scaleNat 4 (perm9Inv 1) m) with h01 | h01
      · exact ⟨0, by rwa [min_eq_left h01] at hmem⟩
      · exact ⟨1, by rwa [min_eq_right h01] at hmem⟩
    · rw [min_eq_right h12] at hmem
      rcases le_total (scaleNat 4 (perm9Inv 0) m) (scaleNat 4 (perm9Inv 2) m) with h02 | h02
      · exact ⟨0, by rwa [min_eq_left h02] at hmem⟩
      · exact ⟨2, by rwa [min_eq_right h02] at hmem⟩
  exact isCIGroup_of_canon pairs9 units9 perm9 perm9Inv perm9_inv perm9_spec reps9 sig9 sig9_mono
    (fun m₁ m₂ ⟨ψ⟩ ↦ by
      simp only [sig9, natPairs9_eq, walkCount_eq_of_natWalkVec pairs9 pairs9_nodup ψ])
    hcov
    (loopless_symm_zmod_mask pairs9 pairIdx9 pairIdx9_none pairIdx9_some h1S₁ hinv₁ (by omega))
    (loopless_symm_zmod_mask pairs9 pairIdx9 pairIdx9_none pairIdx9_some h1S₂ hinv₂ (by omega)) φ

private def pairs18 : Fin 8 → List (ZMod 18)
  | 0 => [1, 17] | 1 => [2, 16] | 2 => [3, 15] | 3 => [4, 14]
  | 4 => [5, 13] | 5 => [6, 12] | 6 => [7, 11] | 7 => [8, 10]

private def pairIdx18 (x : ZMod 18) : Option (Fin 8) :=
  if x = 1 ∨ x = 17 then some 0 else if x = 2 ∨ x = 16 then some 1
  else if x = 3 ∨ x = 15 then some 2 else if x = 4 ∨ x = 14 then some 3
  else if x = 5 ∨ x = 13 then some 4 else if x = 6 ∨ x = 12 then some 5
  else if x = 7 ∨ x = 11 then some 6 else if x = 8 ∨ x = 10 then some 7 else none

private def units18 : Fin 3 → (ZMod 18)ˣ
  | 0 => 1 | 1 => ZMod.unitOfCoprime 5 (by decide) | 2 => ZMod.unitOfCoprime 7 (by decide)

private def perm18 : Fin 3 → Fin 8 → Fin 8
  | 1, 0 => 4 | 1, 1 => 7 | 1, 3 => 1 | 1, 4 => 6 | 1, 6 => 0 | 1, 7 => 3
  | 2, 0 => 6 | 2, 1 => 3 | 2, 3 => 7 | 2, 4 => 0 | 2, 6 => 4 | 2, 7 => 1
  | _, i => i

private def perm18Inv : Fin 3 → Fin 8 → Fin 8
  | 1, i => perm18 2 i | 2, i => perm18 1 i | _, i => i

private def reps18A : List ℕ :=
  [0, 1, 2, 4, 32, 17, 9, 6, 5, 24, 33, 34, 3, 10, 36, 28, 21, 81, 41, 56, 67, 26, 14, 19,
   35, 37, 38, 13, 25, 74, 11, 49]

private def reps18B : List ℕ :=
  [7, 138, 42, 85, 60, 83, 75, 30, 71, 142, 53, 45, 99, 58, 51, 78, 29, 27, 139, 90, 57, 39,
   46, 106, 43, 23, 15, 113, 170, 103, 62, 91]

private def reps18C : List ℕ :=
  [155, 87, 61, 110, 107, 117, 94, 143, 59, 55, 122, 79, 47, 115, 31, 171, 174, 219, 126,
   119, 111, 159, 95, 123, 187, 63, 175, 223, 127, 191, 251, 255]

private def reps18 : List ℕ := reps18A ++ reps18B ++ reps18C

private def natPairs18 (m : ℕ) : List ℕ :=
  (if m.testBit 0 then [1, 17] else []) ++ (if m.testBit 1 then [2, 16] else []) ++
  (if m.testBit 2 then [3, 15] else []) ++ (if m.testBit 3 then [4, 14] else []) ++
  (if m.testBit 4 then [5, 13] else []) ++ (if m.testBit 5 then [6, 12] else []) ++
  (if m.testBit 6 then [7, 11] else []) ++ (if m.testBit 7 then [8, 10] else [])

private lemma natPairs18_eq (m : ℕ) : natPairs18 m = (maskList pairs18 m).map ZMod.val := by
  have h : (List.finRange 8).flatMap (fun i ↦ if m.testBit i.val then pairs18 i else []) =
      (if m.testBit 0 then [1, 17] else []) ++ (if m.testBit 1 then [2, 16] else []) ++
      (if m.testBit 2 then [3, 15] else []) ++ (if m.testBit 3 then [4, 14] else []) ++
      (if m.testBit 4 then [5, 13] else []) ++ (if m.testBit 5 then [6, 12] else []) ++
      (if m.testBit 6 then [7, 11] else []) ++ (if m.testBit 7 then [8, 10] else []) := by
    simp [List.finRange, pairs18, List.append_assoc]
  rw [maskList, h]
  simp only [List.map_append, natPairs18]
  congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1; skip];
    skip]; skip]; skip]; skip]; skip] <;> (split_ifs <;> rfl)

private def sig18 (m : ℕ) : ℕ :=
  let L := natPairs18 m
  let v2 := natWalkVec 18 L 2
  let v3 := natWalkVec 18 L 3
  let v4 := natWalkVec 18 L 4
  let v5 := natWalkVec 18 L 5
  let c2 := v2.getD 0 0
  let c3 := v3.getD 0 0
  let c4 := v4.getD 0 0
  let c5 := v5.getD 0 0
  let c6 := natDotNeg 18 v3 v3
  let c9 := natDotNeg 18 v4 v5
  (((((c2 * 1000 + c3) * 10000 + c4) * 100000 + c5) * 1000000 + c6) * 10000000000 + c9)

private lemma pairs18_nodup : ((List.finRange 8).flatMap pairs18).Nodup := by decide

private lemma perm18_inv (k : Fin 3) (i : Fin 8) : perm18 k (perm18Inv k i) = i := by
  revert k i; decide

private lemma perm18_spec (k : Fin 3) (i : Fin 8) (x : ZMod 18) :
    (units18 k : ZMod 18) * x ∈ pairs18 i ↔ x ∈ pairs18 (perm18Inv k i) := by
  revert k i x; decide

private lemma pairIdx18_none (x : ZMod 18) :
    pairIdx18 x = none → (x = 0 ∨ (18 = 18 ∧ x = 9)) ∧ ∀ i : Fin 8, x ∉ pairs18 i := by
  revert x; decide

private lemma pairIdx18_some (x : ZMod 18) (i : Fin 8) :
    pairIdx18 x = some i →
      (x = (i.val + 1 : ℕ) ∨ x = -((i.val + 1 : ℕ) : ZMod 18)) ∧
        ∀ j : Fin 8, x ∈ pairs18 j ↔ j = i := by revert x i; decide

private def canonMin18 (m : ℕ) : ℕ :=
  min (scaleNat 8 (perm18Inv 0) m)
    (min (scaleNat 8 (perm18Inv 1) m) (scaleNat 8 (perm18Inv 2) m))

private lemma cover18_0 : (List.range 64).all (fun i ↦ reps18.contains (canonMin18 i)) = true := by
  decide

private lemma cover18_1 :
    (List.range 64).all (fun i ↦ reps18.contains (canonMin18 (i + 64))) = true := by decide

private lemma cover18_2 :
    (List.range 64).all (fun i ↦ reps18.contains (canonMin18 (i + 128))) = true := by decide

private lemma cover18_3 :
    (List.range 64).all (fun i ↦ reps18.contains (canonMin18 (i + 192))) = true := by decide

private lemma sig18_mono_A : isStrictMonoList ((reps18A ++ [7]).map sig18) = true := by decide

private lemma sig18_mono_B : isStrictMonoList ((reps18B ++ [155]).map sig18) = true := by decide

private lemma sig18_mono_C : isStrictMonoList (reps18C.map sig18) = true := by decide

private lemma isStrictMonoList_append_overlap {l₁ l₂ : List ℕ} {x : ℕ}
    (h₁ : isStrictMonoList (l₁ ++ [x]) = true) (h₂ : isStrictMonoList (x :: l₂) = true) :
    isStrictMonoList (l₁ ++ x :: l₂) = true := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.nil_append, List.cons_append, isStrictMonoList, Bool.and_eq_true,
        decide_eq_true_eq] at h₁ ⊢
      exact ⟨h₁.1, h₂⟩
    | cons b t' =>
      simp only [List.cons_append, isStrictMonoList, Bool.and_eq_true] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

private lemma sig18_mono : isStrictMonoList (reps18.map sig18) = true := by
  have h1 : isStrictMonoList (reps18A.map sig18 ++ [sig18 7]) = true := by
    have h := sig18_mono_A; rw [List.map_append] at h; exact h
  have h2 : isStrictMonoList (reps18B.map sig18 ++ [sig18 155]) = true := by
    have h := sig18_mono_B; rw [List.map_append] at h; exact h
  have hC : reps18C = 155 :: reps18C.tail := rfl
  have h3 : isStrictMonoList (sig18 155 :: reps18C.tail.map sig18) = true := by
    have h := sig18_mono_C; rw [hC, List.map_cons] at h; exact h
  have hBC : isStrictMonoList (reps18B.map sig18 ++ reps18C.map sig18) = true := by
    rw [hC, List.map_cons]
    exact isStrictMonoList_append_overlap h2 h3
  have hB : reps18B = 7 :: reps18B.tail := rfl
  have hBC' : isStrictMonoList (sig18 7 :: (reps18B.tail.map sig18 ++ reps18C.map sig18)) =
      true := by
    rw [hB, List.map_cons, List.cons_append] at hBC; exact hBC
  have hABC := isStrictMonoList_append_overlap h1 hBC'
  rw [reps18, List.append_assoc, List.map_append, List.map_append, hB, List.map_cons,
    List.cons_append]
  exact hABC

private lemma even_card_iff_nine_notMem_zmod18 (S : Set (Multiplicative (ZMod 18)))
    [DecidablePred (· ∈ S)] (h1 : (1 : Multiplicative (ZMod 18)) ∉ S) (hinv : S⁻¹ = S) :
    Even (∑ w : Multiplicative (ZMod 18), if w ∈ S then 1 else 0) ↔
      Multiplicative.ofAdd (9 : ZMod 18) ∉ S := by
  let enum18 : List (ZMod 18) := [0, 9, 1, 17, 2, 16, 3, 15, 4, 14, 5, 13, 6, 12, 7, 11, 8, 10]
  have hnd : enum18.Nodup := by decide
  have huniv : enum18.toFinset = Finset.univ := by decide
  let f : ZMod 18 → ℕ := fun x ↦ if Multiplicative.ofAdd x ∈ S then 1 else 0
  have hsum : (∑ w : Multiplicative (ZMod 18), if w ∈ S then 1 else 0) = (enum18.map f).sum := by
    rw [Fintype.sum_equiv Multiplicative.toAdd _ f (fun w ↦ by simp [f]), ← huniv,
      List.sum_toFinset _ hnd]
  have hneg (x : ZMod 18) : f (-x) = f x := by
    dsimp [f]
    have hiff : (Multiplicative.ofAdd x)⁻¹ ∈ S ↔ Multiplicative.ofAdd x ∈ S := by
      rw [← Set.mem_inv, hinv]
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hf0 : f 0 = 0 := by simp [f, h1]
  have h17 : f 17 = f 1 := by rw [show (17 : ZMod 18) = -1 by decide]; exact hneg 1
  have h16 : f 16 = f 2 := by rw [show (16 : ZMod 18) = -2 by decide]; exact hneg 2
  have h15 : f 15 = f 3 := by rw [show (15 : ZMod 18) = -3 by decide]; exact hneg 3
  have h14 : f 14 = f 4 := by rw [show (14 : ZMod 18) = -4 by decide]; exact hneg 4
  have h13 : f 13 = f 5 := by rw [show (13 : ZMod 18) = -5 by decide]; exact hneg 5
  have h12 : f 12 = f 6 := by rw [show (12 : ZMod 18) = -6 by decide]; exact hneg 6
  have h11 : f 11 = f 7 := by rw [show (11 : ZMod 18) = -7 by decide]; exact hneg 7
  have h10 : f 10 = f 8 := by rw [show (10 : ZMod 18) = -8 by decide]; exact hneg 8
  have hval : (enum18.map f).sum =
      f 9 + 2 * (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) := by
    change f 0 + (f 9 + (f 1 + (f 17 + (f 2 + (f 16 + (f 3 + (f 15 + (f 4 + (f 14 +
      (f 5 + (f 13 + (f 6 + (f 12 + (f 7 + (f 11 + (f 8 + (f 10 + 0))))))))))))))))) = _
    rw [hf0, h17, h16, h15, h14, h13, h12, h11, h10]
    ring
  rw [hsum, hval, Nat.even_add, iff_true_intro (even_two_mul _), iff_true]
  dsimp [f]; split_ifs with h <;> simp [h]

/-- The cyclic group `Multiplicative (ZMod 18)` is a CI-group. -/
theorem isCIGroup_multiplicative_zmod_eighteen : IsCIGroup (Multiplicative (ZMod 18)) := by
  rw [isCIGroup_iff_loopless]
  intro S₁ S₂ h1S₁ h1S₂ hinv₁ hinv₂ ⟨φ⟩
  have hsig_inv : ∀ m₁ m₂ : ℕ,
      Nonempty ((Digraph.cayley (Multiplicative (ZMod 18))
          (Multiplicative.ofAdd '' ((maskList pairs18 m₁).toFinset : Set (ZMod 18)))).Iso
        (Digraph.cayley (Multiplicative (ZMod 18))
          (Multiplicative.ofAdd '' ((maskList pairs18 m₂).toFinset : Set (ZMod 18))))) →
      sig18 m₁ = sig18 m₂ := by
    rintro m₁ m₂ ⟨ψ⟩
    classical
    have hn₁ := (maskList_sublist pairs18 m₁).nodup pairs18_nodup
    have hn₂ := (maskList_sublist pairs18 m₂).nodup pairs18_nodup
    have hcw := walkCount_eq_of_natWalkVec pairs18 pairs18_nodup ψ
    have hdot (a b : ℕ) :
        natDotNeg 18 (natWalkVec 18 ((maskList pairs18 m₁).map ZMod.val) a)
            (natWalkVec 18 ((maskList pairs18 m₁).map ZMod.val) b) =
          natDotNeg 18 (natWalkVec 18 ((maskList pairs18 m₂).map ZMod.val) a)
            (natWalkVec 18 ((maskList pairs18 m₂).map ZMod.val) b) := by
      rw [natDotNeg_eq_walkCount 18 _ hn₁, natDotNeg_eq_walkCount 18 _ hn₂,
        walkCount_eq_of_iso ψ (a + b) 1 1, walkCount_cayley_self]
    simp only [sig18, natPairs18_eq, hcw 2, hcw 3, hcw 4, hcw 5, hdot 3 3, hdot 4 5]
  have hcov : ∀ m : ℕ, m < 2 ^ 8 → ∃ k : Fin 3, scaleNat 8 (perm18Inv k) m ∈ reps18 := fun m hm ↦ by
    have hmem : canonMin18 m ∈ reps18 := List.contains_iff_mem.mp (by
      by_cases h1 : m < 64
      · exact List.all_eq_true.mp cover18_0 m (by simpa using h1)
      · by_cases h2 : m < 128
        · simpa [show m - 64 + 64 = m by omega] using
            List.all_eq_true.mp cover18_1 (m - 64) (by simp; omega)
        · by_cases h3 : m < 192
          · simpa [show m - 128 + 128 = m by omega] using
              List.all_eq_true.mp cover18_2 (m - 128) (by simp; omega)
          · simpa [show m - 192 + 192 = m by omega] using
              List.all_eq_true.mp cover18_3 (m - 192) (by simp; omega))
    dsimp [canonMin18] at hmem
    rcases le_total (scaleNat 8 (perm18Inv 1) m) (scaleNat 8 (perm18Inv 2) m) with h12 | h12
    · rw [min_eq_left h12] at hmem
      rcases le_total (scaleNat 8 (perm18Inv 0) m) (scaleNat 8 (perm18Inv 1) m) with h01 | h01
      · exact ⟨0, by rwa [min_eq_left h01] at hmem⟩
      · exact ⟨1, by rwa [min_eq_right h01] at hmem⟩
    · rw [min_eq_right h12] at hmem
      rcases le_total (scaleNat 8 (perm18Inv 0) m) (scaleNat 8 (perm18Inv 2) m) with h02 | h02
      · exact ⟨0, by rwa [min_eq_left h02] at hmem⟩
      · exact ⟨2, by rwa [min_eq_right h02] at hmem⟩
  have hnine_iff : Multiplicative.ofAdd (9 : ZMod 18) ∈ S₁ ↔
      Multiplicative.ofAdd (9 : ZMod 18) ∈ S₂ := by
    classical
    have hcw2 : walkCount (Digraph.cayley (Multiplicative (ZMod 18)) S₁) 2 1 1 =
        walkCount (Digraph.cayley (Multiplicative (ZMod 18)) S₂) 2 1 1 := by
      rw [walkCount_eq_of_iso φ 2 1 1, walkCount_cayley_self]
    rw [walkCount_cayley_two_of_inv_eq S₁ hinv₁, walkCount_cayley_two_of_inv_eq S₂ hinv₂] at hcw2
    have hpar : Even (∑ w : Multiplicative (ZMod 18), if w ∈ S₁ then 1 else 0) ↔
        Even (∑ w : Multiplicative (ZMod 18), if w ∈ S₂ then 1 else 0) := by rw [hcw2]
    rw [even_card_iff_nine_notMem_zmod18 S₁ h1S₁ hinv₁,
      even_card_iff_nine_notMem_zmod18 S₂ h1S₂ hinv₂] at hpar
    exact not_iff_not.mp hpar
  by_cases h9₁ : Multiplicative.ofAdd (9 : ZMod 18) ∈ S₁
  · have h9₂ : Multiplicative.ofAdd (9 : ZMod 18) ∈ S₂ := hnine_iff.mp h9₁
    let S₁' := S₁ᶜ \ {1}; let S₂' := S₂ᶜ \ {1}
    have hinv₁' : S₁'⁻¹ = S₁' := by
      ext x; simp only [S₁', Set.mem_inv, Set.mem_sdiff, Set.mem_compl_iff,
        Set.mem_singleton_iff, inv_eq_one]; rw [← Set.mem_inv, hinv₁]
    have hinv₂' : S₂'⁻¹ = S₂' := by
      ext x; simp only [S₂', Set.mem_inv, Set.mem_sdiff, Set.mem_compl_iff,
        Set.mem_singleton_iff, inv_eq_one]; rw [← Set.mem_inv, hinv₂]
    obtain ⟨α, hα⟩ := isCIGroup_of_canon pairs18 units18 perm18 perm18Inv perm18_inv perm18_spec
      reps18 sig18 sig18_mono hsig_inv hcov
      (loopless_symm_zmod_mask pairs18 pairIdx18 pairIdx18_none pairIdx18_some (by simp [S₁'])
        hinv₁' fun _ h ↦ h.1 h9₁)
      (loopless_symm_zmod_mask pairs18 pairIdx18 pairIdx18_none pairIdx18_some (by simp [S₂'])
        hinv₂' fun _ h ↦ h.1 h9₂)
      (Digraph.cayleySdiffSingletonOneIso (Digraph.cayleyComplIso φ))
    refine ⟨α, ?_⟩
    have hcompl : α '' S₁ᶜ = S₂ᶜ := by
      ext x
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨fun _ ↦ h1S₂, fun _ ↦ ⟨1, h1S₁, map_one α⟩⟩
      · have hx := congrArg (x ∈ ·) hα
        simp only [S₁', S₂', Set.mem_image, Set.mem_sdiff, Set.mem_compl_iff,
          Set.mem_singleton_iff] at hx
        exact ⟨fun ⟨a, ha, hax⟩ ↦ (hx.mp ⟨a, ⟨ha, fun ha1 ↦ hx1 (by simp [← hax, ha1])⟩, hax⟩).1,
          fun h ↦ let ⟨a, ⟨ha, _⟩, hax⟩ := hx.mpr ⟨h, hx1⟩; ⟨a, ha, hax⟩⟩
    rwa [Set.image_compl_eq α.bijective, compl_inj_iff] at hcompl
  · exact isCIGroup_of_canon pairs18 units18 perm18 perm18Inv perm18_inv perm18_spec
      reps18 sig18 sig18_mono hsig_inv hcov
      (loopless_symm_zmod_mask pairs18 pairIdx18 pairIdx18_none pairIdx18_some h1S₁ hinv₁
        fun _ ↦ h9₁)
      (loopless_symm_zmod_mask pairs18 pairIdx18 pairIdx18_none pairIdx18_some h1S₂ hinv₂
        fun _ h ↦ h9₁ (hnine_iff.mpr h)) φ

end CyclicCI

end Group
