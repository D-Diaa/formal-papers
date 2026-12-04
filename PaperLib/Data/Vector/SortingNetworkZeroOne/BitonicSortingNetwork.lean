module

public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Rotate

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sorting Networks, Knuth's 0-1 Principle, and Batcher's Mergesort Networks

Comparator networks over `List.Vector`, Knuth's 0-1 principle, and Batcher's bitonic and
odd-even mergesort networks on `2 ^ k` wires under standard Lean axioms (`Comparator`,
`ComparatorLayer`, `ComparatorNetwork`, `IsBitonic`, `bitonicMerge`, `bitonicSort`,
`oddEvenMerge`, `oddEvenSort`, plus 1-to-1 `.tex` sections `sec:bsn_{comparators,layers,zero_one,
bitonic,oddeven,witnesses}`).
-/

public section

namespace PaperLib.Data.BitonicLyndonMahonian

universe u

variable {n m : ℕ}

/-! ### Single Comparators -/

/-- A compare-exchange gate between two strictly ordered wire indices `lo < hi`. -/
@[ext]
structure Comparator (n : ℕ) where
  /-- Lower wire index receiving the minimum. -/
  lo : Fin n
  /-- Upper wire index receiving the maximum. -/
  hi : Fin n
  /-- Strict wire ordering invariant `lo < hi`. -/
  lo_lt_hi : lo < hi
  deriving DecidableEq

/-- Two comparators are disjoint when their wire pairs share no index. -/
@[expose]
def Comparator.Disjoint (c₁ c₂ : Comparator n) : Prop :=
  c₁.lo ≠ c₂.lo ∧ c₁.lo ≠ c₂.hi ∧ c₁.hi ≠ c₂.lo ∧ c₁.hi ≠ c₂.hi
instance instDecidableRelComparatorDisjoint (n : ℕ) :
    DecidableRel (@Comparator.Disjoint n) := fun c₁ c₂ =>
  inferInstanceAs (Decidable (c₁.lo ≠ c₂.lo ∧ c₁.lo ≠ c₂.hi ∧ c₁.hi ≠ c₂.lo ∧ c₁.hi ≠ c₂.hi))
theorem Comparator.Disjoint.symm {c₁ c₂ : Comparator n} (h : c₁.Disjoint c₂) :
    c₂.Disjoint c₁ := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
theorem Comparator.disjoint_comm {c₁ c₂ : Comparator n} :
    c₁.Disjoint c₂ ↔ c₂.Disjoint c₁ := ⟨Comparator.Disjoint.symm, Comparator.Disjoint.symm⟩
theorem Comparator.lo_ne_hi (c : Comparator n) : c.lo ≠ c.hi := ne_of_lt c.lo_lt_hi
theorem Comparator.hi_ne_lo (c : Comparator n) : c.hi ≠ c.lo := (ne_of_lt c.lo_lt_hi).symm

/-- Evaluate a single comparator on a vector by placing `min` at `lo` and `max` at `hi`. -/
@[expose]
def Comparator.eval {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) : List.Vector α n :=
  (v.set c.lo (min (v.get c.lo) (v.get c.hi))).set c.hi (max (v.get c.lo) (v.get c.hi))
theorem Comparator.eval_def {α : Type*} [LinearOrder α] (c : Comparator n) :
    c.eval = fun (v : List.Vector α n) =>
      (v.set c.lo (min (v.get c.lo) (v.get c.hi))).set c.hi (max (v.get c.lo) (v.get c.hi)) := rfl
@[simp, grind =] theorem Comparator.get_eval_lo {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) : (c.eval v).get c.lo = min (v.get c.lo) (v.get c.hi) := by
  simp [Comparator.eval, List.Vector.get_set_of_ne c.hi_ne_lo, List.Vector.get_set_same]
@[simp, grind =] theorem Comparator.get_eval_hi {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) : (c.eval v).get c.hi = max (v.get c.lo) (v.get c.hi) := by
  simp [Comparator.eval, List.Vector.get_set_same]
@[simp, grind =] theorem Comparator.get_eval_of_ne {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) {i : Fin n} (hlo : i ≠ c.lo) (hhi : i ≠ c.hi) :
    (c.eval v).get i = v.get i := by
  simp [Comparator.eval, List.Vector.get_set_of_ne hhi.symm, List.Vector.get_set_of_ne hlo.symm]

/-- Pointwise formula for `Comparator.eval` at an arbitrary wire index. -/
theorem Comparator.get_eval_eq_ite {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) (i : Fin n) :
    (c.eval v).get i = if i = c.lo then min (v.get c.lo) (v.get c.hi)
      else if i = c.hi then max (v.get c.lo) (v.get c.hi) else v.get i := by
  by_cases hlo : i = c.lo <;> by_cases hhi : i = c.hi <;> simp_all [c.lo_ne_hi]

/-- Evaluating a comparator is the identity when its wires are already ordered. -/
theorem Comparator.eval_eq_self_of_le {α : Type*} [LinearOrder α] (c : Comparator n)
    {v : List.Vector α n} (h : v.get c.lo ≤ v.get c.hi) : c.eval v = v := by
  apply List.Vector.ext; intro i; rw [Comparator.get_eval_eq_ite]; split_ifs with h₁ h₂
  · rw [h₁]; exact min_eq_left h
  · rw [h₂]; exact max_eq_right h
  · rfl
theorem Comparator.eval_get_lo_le_hi {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) : (c.eval v).get c.lo ≤ (c.eval v).get c.hi := by simp
@[simp] theorem Comparator.eval_idempotent {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) : c.eval (c.eval v) = c.eval v :=
  c.eval_eq_self_of_le (c.eval_get_lo_le_hi v)
/-- Comparators commute with pointwise monotone maps. -/
theorem Comparator.eval_map_monotone {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (c : Comparator n) (v : List.Vector α n) :
    c.eval (v.map f) = (c.eval v).map f := List.Vector.ext fun i => by
  rw [List.Vector.get_map, Comparator.get_eval_eq_ite, Comparator.get_eval_eq_ite]
  split_ifs <;> simp [List.Vector.get_map, hf.map_min, hf.map_max]
/-- Disjoint comparators commute under evaluation. -/
theorem Comparator.eval_comm_of_disjoint {α : Type*} [LinearOrder α]
    {c₁ c₂ : Comparator n} (h : c₁.Disjoint c₂) (v : List.Vector α n) :
    c₁.eval (c₂.eval v) = c₂.eval (c₁.eval v) := List.Vector.ext fun i => by
  rcases h with ⟨h1, h2, h3, h4⟩; simp only [Comparator.get_eval_eq_ite]
  split_ifs <;> simp_all [c₁.lo_ne_hi]
private lemma list_count_set {α : Type*} [DecidableEq α] : ∀ (l : List α) {i : ℕ}
    (hi : i < l.length) (a x : α), ((l.set i a).count x : ℤ) =
      (l.count x : ℤ) + (if x = a then 1 else 0) - (if x = l[i] then 1 else 0)
  | [], _, hi, _, _ => by simp at hi
  | hd :: _, 0, _, a, x => by
    simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, beq_iff_eq]
    by_cases hxa : a = x <;> by_cases hxhd : hd = x <;> simp_all [eq_comm]
  | hd :: tl, k + 1, hi, a, x => by
    have hih := list_count_set tl (by simpa using hi : k < tl.length) a x
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons, beq_iff_eq,
      Nat.cast_add]; linarith
/-- Evaluating a comparator preserves the multiset of elements of a vector. -/
theorem Comparator.eval_perm {α : Type*} [LinearOrder α] (c : Comparator n)
    (v : List.Vector α n) : (c.eval v).toList.Perm v.toList := by
  by_cases h : v.get c.lo ≤ v.get c.hi
  · rw [c.eval_eq_self_of_le h]
  · have hlt : v.get c.hi ≤ v.get c.lo := le_of_lt (lt_of_not_ge h)
    rw [show c.eval v = (v.set c.lo (v.get c.hi)).set c.hi (v.get c.lo) by
      simp [Comparator.eval, min_eq_right hlt, max_eq_left hlt]]
    classical
    rw [List.perm_iff_count]; intro x
    have hc1 := list_count_set v.toList (i := c.lo.1) (by simp) (v.get c.hi) x
    have hc2 := list_count_set (v.toList.set c.lo.1 (v.get c.hi)) (i := c.hi.1) (by simp)
      (v.get c.lo) x
    rw [show (v.toList.set c.lo.1 (v.get c.hi))[c.hi.1] = v.get c.hi by
      rw [List.getElem_set_ne (Fin.val_ne_of_ne c.lo_ne_hi)]; simp [List.Vector.get_eq_get_toList]]
      at hc2
    rw [show v.toList[c.lo.1] = v.get c.lo by simp [List.Vector.get_eq_get_toList]] at hc1
    rw [List.Vector.toList_set, List.Vector.toList_set]; omega
/-- Embed a comparator along a strictly monotone map of wire indices. -/
@[expose] def Comparator.mapFin (f : Fin n → Fin m) (hf : StrictMono f) (c : Comparator n) :
    Comparator m := ⟨f c.lo, f c.hi, hf c.lo_lt_hi⟩
@[simp] theorem Comparator.mapFin_lo (f : Fin n → Fin m) (hf : StrictMono f) (c : Comparator n) :
    (c.mapFin f hf).lo = f c.lo := rfl
@[simp] theorem Comparator.mapFin_hi (f : Fin n → Fin m) (hf : StrictMono f) (c : Comparator n) :
    (c.mapFin f hf).hi = f c.hi := rfl
theorem Comparator.Disjoint.mapFin (f : Fin n → Fin m) (hf : StrictMono f)
    {c₁ c₂ : Comparator n} (h : c₁.Disjoint c₂) : (c₁.mapFin f hf).Disjoint (c₂.mapFin f hf) :=
  ⟨fun e => h.1 (hf.injective e), fun e => h.2.1 (hf.injective e),
   fun e => h.2.2.1 (hf.injective e), fun e => h.2.2.2 (hf.injective e)⟩
theorem Comparator.disjoint_mapFin_of_disjoint_range {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (c₁ : Comparator n₁) (c₂ : Comparator n₂) :
    (c₁.mapFin f hf).Disjoint (c₂.mapFin g hg) :=
  ⟨hdisj c₁.lo c₂.lo, hdisj c₁.lo c₂.hi, hdisj c₁.hi c₂.lo, hdisj c₁.hi c₂.hi⟩

/-! ### Comparator Layers -/

/-- A parallel layer of pairwise-disjoint comparators on `n` wires. -/
@[ext]
structure ComparatorLayer (n : ℕ) where
  /-- List of pairwise-disjoint comparators executed in parallel. -/
  comparators : List (Comparator n)
  /-- Parallel disjointness invariant. -/
  pairwise_disjoint : comparators.Pairwise Comparator.Disjoint
/-- Empty comparator layer on `n` wires. -/
@[expose] def ComparatorLayer.empty (n : ℕ) : ComparatorLayer n := ⟨[], List.Pairwise.nil⟩
/-- Single-comparator layer on `n` wires. -/
@[expose] def ComparatorLayer.singleton (c : Comparator n) : ComparatorLayer n :=
  ⟨[c], List.pairwise_singleton _ _⟩
/-- Number of comparators in a layer. -/
@[expose] def ComparatorLayer.size (L : ComparatorLayer n) : ℕ := L.comparators.length
/-- Evaluate a comparator layer by applying its comparators sequentially. -/
@[expose] def ComparatorLayer.eval {α : Type*} [LinearOrder α] (L : ComparatorLayer n)
    (v : List.Vector α n) : List.Vector α n := L.comparators.foldl (fun acc c => c.eval acc) v
/-- Definitional expansion of `ComparatorLayer.eval`. -/
theorem ComparatorLayer.eval_def {α : Type*} [LinearOrder α] (L : ComparatorLayer n) :
    L.eval = fun (v : List.Vector α n) => L.comparators.foldl (fun acc c => c.eval acc) v := rfl
@[simp] theorem ComparatorLayer.eval_empty {α : Type*} [LinearOrder α] (v : List.Vector α n) :
    (ComparatorLayer.empty n).eval v = v := by simp [ComparatorLayer.eval, ComparatorLayer.empty]
@[simp] theorem ComparatorLayer.eval_singleton {α : Type*} [LinearOrder α]
    (c : Comparator n) (v : List.Vector α n) : (ComparatorLayer.singleton c).eval v = c.eval v := by
  simp [ComparatorLayer.eval, ComparatorLayer.singleton]
private theorem foldl_eval_of_forall_ne {α : Type*} [LinearOrder α] :
    ∀ (cs : List (Comparator n)) (v : List.Vector α n) {x : Fin n},
      (∀ c ∈ cs, x ≠ c.lo ∧ x ≠ c.hi) → (cs.foldl (fun acc c => c.eval acc) v).get x = v.get x
  | [], _, _, _ => rfl
  | c :: cs, v, x, hx => by
    have hc := hx c (by simp)
    rw [List.foldl_cons, foldl_eval_of_forall_ne cs _ (fun d hd => hx d (by simp [hd])),
      c.get_eval_of_ne v hc.1 hc.2]
private theorem foldl_eval_mem {α : Type*} [LinearOrder α] : ∀ (cs : List (Comparator n)),
    cs.Pairwise Comparator.Disjoint → ∀ {c : Comparator n}, c ∈ cs → ∀ (v : List.Vector α n),
    (cs.foldl (fun acc d => d.eval acc) v).get c.lo = min (v.get c.lo) (v.get c.hi) ∧
    (cs.foldl (fun acc d => d.eval acc) v).get c.hi = max (v.get c.lo) (v.get c.hi)
  | [], _, _, hc, _ => by simp at hc
  | d :: ds, hpw, c, hc, v => by
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hc with rfl | hmem
    · have hd : ∀ d' ∈ ds, c.Disjoint d' := fun d' hd' => List.rel_of_pairwise_cons hpw hd'
      rw [foldl_eval_of_forall_ne ds _ (fun d' h => ⟨(hd d' h).1, (hd d' h).2.1⟩),
        foldl_eval_of_forall_ne ds _ (fun d' h => ⟨(hd d' h).2.2.1, (hd d' h).2.2.2⟩)]; simp
    · have hd := List.rel_of_pairwise_cons hpw hmem
      have hsub := foldl_eval_mem ds hpw.tail hmem (d.eval v)
      rwa [d.get_eval_of_ne v hd.1.symm hd.2.2.1.symm,
        d.get_eval_of_ne v hd.2.1.symm hd.2.2.2.symm] at hsub
theorem ComparatorLayer.get_eval_of_forall_ne {α : Type*} [LinearOrder α]
    (L : ComparatorLayer n) (v : List.Vector α n) {x : Fin n}
    (hx : ∀ c ∈ L.comparators, x ≠ c.lo ∧ x ≠ c.hi) : (L.eval v).get x = v.get x :=
  foldl_eval_of_forall_ne L.comparators v hx
theorem ComparatorLayer.get_eval_lo_of_mem {α : Type*} [LinearOrder α] (L : ComparatorLayer n)
    {c : Comparator n} (hc : c ∈ L.comparators) (v : List.Vector α n) :
    (L.eval v).get c.lo = min (v.get c.lo) (v.get c.hi) :=
  (foldl_eval_mem L.comparators L.pairwise_disjoint hc v).1
theorem ComparatorLayer.get_eval_hi_of_mem {α : Type*} [LinearOrder α] (L : ComparatorLayer n)
    {c : Comparator n} (hc : c ∈ L.comparators) (v : List.Vector α n) :
    (L.eval v).get c.hi = max (v.get c.lo) (v.get c.hi) :=
  (foldl_eval_mem L.comparators L.pairwise_disjoint hc v).2
private def layerOfFin {m N : ℕ} (f : Fin m → Comparator N)
    (hf : ∀ i j : Fin m, i ≠ j → (f i).Disjoint (f j)) : ComparatorLayer N where
  comparators := List.ofFn f
  pairwise_disjoint := by
    rw [List.pairwise_iff_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]
    exact fun {i j} hi hj hij => hf ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hij)
private theorem foldl_perm {α : Type*} {γ : Type*} (step : γ → List.Vector α n → List.Vector α n)
    (hstep : ∀ g w, (step g w).toList.Perm w.toList) : ∀ (gs : List γ) (w : List.Vector α n),
    (gs.foldl (fun acc g => step g acc) w).toList.Perm w.toList
  | [], _ => .refl _
  | g :: gs, w => (foldl_perm step hstep gs (step g w)).trans (hstep g w)
private theorem foldl_map_monotone {α β γ : Type*} {f : α → β}
    (step₁ : γ → List.Vector α n → List.Vector α n) (step₂ : γ → List.Vector β n → List.Vector β n)
    (hstep : ∀ g w, step₂ g (w.map f) = (step₁ g w).map f) : ∀ (gs : List γ) (w : List.Vector α n),
    gs.foldl (fun acc g => step₂ g acc) (w.map f) = (gs.foldl (fun acc g => step₁ g acc) w).map f
  | [], _ => rfl
  | g :: gs, w => by simp only [List.foldl_cons, hstep, foldl_map_monotone step₁ step₂ hstep gs]
/-- Evaluating a comparator layer preserves the multiset of vector elements. -/
theorem ComparatorLayer.eval_perm {α : Type*} [LinearOrder α]
    (L : ComparatorLayer n) (v : List.Vector α n) : (L.eval v).toList.Perm v.toList :=
  foldl_perm Comparator.eval Comparator.eval_perm L.comparators v
/-- Comparator layers commute with pointwise monotone maps. -/
theorem ComparatorLayer.eval_map_monotone {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (L : ComparatorLayer n) (v : List.Vector α n) :
    L.eval (v.map f) = (L.eval v).map f :=
  foldl_map_monotone Comparator.eval Comparator.eval
    (fun c w => c.eval_map_monotone hf w) L.comparators v
/-- Embed a comparator layer along a strictly monotone map, preserving pairwise disjointness. -/
@[expose] def ComparatorLayer.mapFin (f : Fin n → Fin m) (hf : StrictMono f)
    (L : ComparatorLayer n) : ComparatorLayer m :=
  ⟨L.comparators.map (Comparator.mapFin f hf),
    L.pairwise_disjoint.map (Comparator.mapFin f hf) (fun _ _ h => h.mapFin f hf)⟩
@[simp] theorem ComparatorLayer.size_mapFin (f : Fin n → Fin m) (hf : StrictMono f)
    (L : ComparatorLayer n) : (L.mapFin f hf).size = L.size := by simp [size, mapFin]
/-- Merge two mutually disjoint layers into a single layer, preserving pairwise disjointness. -/
@[expose] def ComparatorLayer.disjointMerge (L₁ L₂ : ComparatorLayer n)
    (h : ∀ c₁ ∈ L₁.comparators, ∀ c₂ ∈ L₂.comparators, c₁.Disjoint c₂) : ComparatorLayer n :=
  ⟨L₁.comparators ++ L₂.comparators,
    List.pairwise_append.mpr ⟨L₁.pairwise_disjoint, L₂.pairwise_disjoint, h⟩⟩
@[simp] theorem ComparatorLayer.size_disjointMerge (L₁ L₂ : ComparatorLayer n)
    (h : ∀ c₁ ∈ L₁.comparators, ∀ c₂ ∈ L₂.comparators, c₁.Disjoint c₂) :
    (L₁.disjointMerge L₂ h).size = L₁.size + L₂.size := by simp [size, disjointMerge]
/-- Parallel composition of two comparator layers on disjoint wire embeddings. -/
@[expose] def ComparatorLayer.parallelZip {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (L₁ : ComparatorLayer n₁) (L₂ : ComparatorLayer n₂) :
    ComparatorLayer m :=
  (L₁.mapFin f hf).disjointMerge (L₂.mapFin g hg) (by
    intro c₁ hc₁ c₂ hc₂; simp only [ComparatorLayer.mapFin, List.mem_map] at hc₁ hc₂
    rcases hc₁ with ⟨d₁, _, rfl⟩; rcases hc₂ with ⟨d₂, _, rfl⟩
    exact Comparator.disjoint_mapFin_of_disjoint_range f hf g hg hdisj d₁ d₂)
@[simp] theorem ComparatorLayer.size_parallelZip {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (L₁ : ComparatorLayer n₁) (L₂ : ComparatorLayer n₂) :
    (L₁.parallelZip f hf g hg hdisj L₂).size = L₁.size + L₂.size := by simp [parallelZip]
theorem ComparatorLayer.eval_disjointMerge {α : Type*} [LinearOrder α]
    (L₁ L₂ : ComparatorLayer n) (h : ∀ c₁ ∈ L₁.comparators, ∀ c₂ ∈ L₂.comparators, c₁.Disjoint c₂)
    (v : List.Vector α n) : (L₁.disjointMerge L₂ h).eval v = L₂.eval (L₁.eval v) := by
  simp [ComparatorLayer.eval, ComparatorLayer.disjointMerge, List.foldl_append]
private theorem foldl_eval_mapFin_eq {α : Type*} [LinearOrder α] (f : Fin n → Fin m)
    (hf : StrictMono f) : ∀ (cs : List (Comparator n)) (v : List.Vector α m),
    (∀ i, ((cs.map (Comparator.mapFin f hf)).foldl (fun acc c => c.eval acc) v).get (f i) =
      (cs.foldl (fun acc c => c.eval acc) (List.Vector.ofFn fun k => v.get (f k))).get i) ∧
    (∀ x, (∀ i, f i ≠ x) →
      ((cs.map (Comparator.mapFin f hf)).foldl (fun acc c => c.eval acc) v).get x = v.get x)
  | [], _ => by simp
  | c :: cs, v => by
    simp only [List.map_cons, List.foldl_cons]
    have hsub := foldl_eval_mapFin_eq f hf cs ((c.mapFin f hf).eval v)
    have hv : List.Vector.ofFn (fun k => ((c.mapFin f hf).eval v).get (f k)) =
        c.eval (List.Vector.ofFn fun k => v.get (f k)) := List.Vector.ext fun k => by
      simp only [List.Vector.get_ofFn, Comparator.get_eval_eq_ite, Comparator.mapFin_lo,
        Comparator.mapFin_hi, hf.injective.eq_iff]
    exact ⟨fun i => by rw [hsub.1 i, hv], fun x hx => by
      rw [hsub.2 x hx, (c.mapFin f hf).get_eval_of_ne v (hx c.lo).symm (hx c.hi).symm]⟩
theorem ComparatorLayer.get_eval_mapFin_of_range {α : Type*} [LinearOrder α]
    (f : Fin n → Fin m) (hf : StrictMono f) (L : ComparatorLayer n) (v : List.Vector α m)
    (i : Fin n) : ((L.mapFin f hf).eval v).get (f i) =
      (L.eval (List.Vector.ofFn (fun k => v.get (f k)))).get i :=
  (foldl_eval_mapFin_eq f hf L.comparators v).1 i
theorem ComparatorLayer.get_eval_mapFin_of_notMem {α : Type*} [LinearOrder α]
    (f : Fin n → Fin m) (hf : StrictMono f) (L : ComparatorLayer n) (v : List.Vector α m)
    {x : Fin m} (hx : ∀ i, f i ≠ x) : ((L.mapFin f hf).eval v).get x = v.get x :=
  (foldl_eval_mapFin_eq f hf L.comparators v).2 x hx
theorem ComparatorLayer.get_eval_parallelZip_left {α : Type*} [LinearOrder α]
    {n₁ n₂ m : ℕ} (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m)
    (hg : StrictMono g) (hdisj : ∀ i j, f i ≠ g j) (L₁ : ComparatorLayer n₁)
    (L₂ : ComparatorLayer n₂) (v : List.Vector α m) (i : Fin n₁) :
    ((L₁.parallelZip f hf g hg hdisj L₂).eval v).get (f i) =
      (L₁.eval (List.Vector.ofFn (fun k => v.get (f k)))).get i := by
  rw [parallelZip, eval_disjointMerge,
    L₂.get_eval_mapFin_of_notMem g hg _ (fun j h => hdisj i j h.symm),
    L₁.get_eval_mapFin_of_range f hf v i]
theorem ComparatorLayer.get_eval_parallelZip_right {α : Type*} [LinearOrder α]
    {n₁ n₂ m : ℕ} (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m)
    (hg : StrictMono g) (hdisj : ∀ i j, f i ≠ g j) (L₁ : ComparatorLayer n₁)
    (L₂ : ComparatorLayer n₂) (v : List.Vector α m) (j : Fin n₂) :
    ((L₁.parallelZip f hf g hg hdisj L₂).eval v).get (g j) =
      (L₂.eval (List.Vector.ofFn (fun k => v.get (g k)))).get j := by
  rw [parallelZip, eval_disjointMerge, L₂.get_eval_mapFin_of_range g hg]
  congr 2; exact List.Vector.ext fun k => by
    simpa using L₁.get_eval_mapFin_of_notMem f hf v (fun i h => hdisj i k h)
theorem ComparatorLayer.get_eval_parallelZip_of_notMem {α : Type*} [LinearOrder α]
    {n₁ n₂ m : ℕ} (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m)
    (hg : StrictMono g) (hdisj : ∀ i j, f i ≠ g j) (L₁ : ComparatorLayer n₁)
    (L₂ : ComparatorLayer n₂) (v : List.Vector α m) {x : Fin m}
    (hfx : ∀ i, f i ≠ x) (hgx : ∀ j, g j ≠ x) :
    ((L₁.parallelZip f hf g hg hdisj L₂).eval v).get x = v.get x := by
  rw [parallelZip, eval_disjointMerge, L₂.get_eval_mapFin_of_notMem g hg _ hgx,
    L₁.get_eval_mapFin_of_notMem f hf v hfx]

/-! ### Comparator Networks and Knuth's 0-1 Principle -/

/-- A sorting/comparator network on `n` wires given by a list of parallel layers. -/
@[ext]
structure ComparatorNetwork (n : ℕ) where
  /-- Sequential layers of pairwise-disjoint comparators. -/
  layers : List (ComparatorLayer n)

/-- Empty comparator network on `n` wires. -/
@[expose] def ComparatorNetwork.empty (n : ℕ) : ComparatorNetwork n := ⟨[]⟩
/-- Single-layer comparator network on `n` wires. -/
@[expose] def ComparatorNetwork.ofLayer (L : ComparatorLayer n) : ComparatorNetwork n := ⟨[L]⟩
/-- Number of sequential parallel layers in a comparator network. -/
@[expose] def ComparatorNetwork.depth (net : ComparatorNetwork n) : ℕ := net.layers.length
/-- Total number of comparators across all layers of a network. -/
@[expose] def ComparatorNetwork.size (net : ComparatorNetwork n) : ℕ :=
  (net.layers.map ComparatorLayer.size).sum
/-- Evaluate a comparator network sequentially across its layers. -/
@[expose] def ComparatorNetwork.eval {α : Type*} [LinearOrder α] (net : ComparatorNetwork n)
    (v : List.Vector α n) : List.Vector α n := net.layers.foldl (fun acc L => L.eval acc) v
/-- Definitional expansion of `ComparatorNetwork.eval`. -/
theorem ComparatorNetwork.eval_def {α : Type*} [LinearOrder α] (net : ComparatorNetwork n) :
    net.eval = fun (v : List.Vector α n) => net.layers.foldl (fun acc L => L.eval acc) v := rfl
@[simp] theorem ComparatorNetwork.depth_empty (n : ℕ) : (ComparatorNetwork.empty n).depth = 0 := rfl
@[simp] theorem ComparatorNetwork.depth_ofLayer (L : ComparatorLayer n) :
    (ComparatorNetwork.ofLayer L).depth = 1 := rfl
@[simp] theorem ComparatorNetwork.size_empty (n : ℕ) : (ComparatorNetwork.empty n).size = 0 := rfl
@[simp] theorem ComparatorNetwork.size_ofLayer (L : ComparatorLayer n) :
    (ComparatorNetwork.ofLayer L).size = L.size := by simp [ComparatorNetwork.size, ofLayer]
@[simp] theorem ComparatorNetwork.eval_empty {α : Type*} [LinearOrder α] (v : List.Vector α n) :
    (ComparatorNetwork.empty n).eval v = v := by simp [ComparatorNetwork.eval, empty]
@[simp] theorem ComparatorNetwork.eval_ofLayer {α : Type*} [LinearOrder α]
    (L : ComparatorLayer n) (v : List.Vector α n) :
    (ComparatorNetwork.ofLayer L).eval v = L.eval v := by simp [ComparatorNetwork.eval, ofLayer]
/-- Sequential composition of two comparator networks on `n` wires. -/
@[expose] def ComparatorNetwork.append (net₁ net₂ : ComparatorNetwork n) : ComparatorNetwork n :=
  ⟨net₁.layers ++ net₂.layers⟩
@[simp] theorem ComparatorNetwork.depth_append (net₁ net₂ : ComparatorNetwork n) :
    (net₁.append net₂).depth = net₁.depth + net₂.depth := by simp [depth, append]
@[simp] theorem ComparatorNetwork.size_append (net₁ net₂ : ComparatorNetwork n) :
    (net₁.append net₂).size = net₁.size + net₂.size := by
  simp [ComparatorNetwork.size, append, List.map_append, List.sum_append]
@[simp] theorem ComparatorNetwork.eval_append {α : Type*} [LinearOrder α]
    (net₁ net₂ : ComparatorNetwork n) (v : List.Vector α n) :
    (net₁.append net₂).eval v = net₂.eval (net₁.eval v) := by
  simp [ComparatorNetwork.eval, append, List.foldl_append]
/-- Embed a comparator network along a strictly monotone map of wire indices. -/
@[expose] def ComparatorNetwork.mapFin (f : Fin n → Fin m) (hf : StrictMono f)
    (net : ComparatorNetwork n) : ComparatorNetwork m :=
  ⟨net.layers.map (ComparatorLayer.mapFin f hf)⟩
@[simp] theorem ComparatorNetwork.depth_mapFin (f : Fin n → Fin m) (hf : StrictMono f)
    (net : ComparatorNetwork n) : (net.mapFin f hf).depth = net.depth := by simp [depth, mapFin]
@[simp] theorem ComparatorNetwork.size_mapFin (f : Fin n → Fin m) (hf : StrictMono f)
    (net : ComparatorNetwork n) : (net.mapFin f hf).size = net.size := by
  simp [ComparatorNetwork.size, mapFin, Function.comp_def]
private def parallelZipLayers {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) :
    List (ComparatorLayer n₁) → List (ComparatorLayer n₂) → List (ComparatorLayer m)
  | [], [] => []
  | l₁ :: ls₁, [] => l₁.mapFin f hf :: parallelZipLayers f hf g hg hdisj ls₁ []
  | [], l₂ :: ls₂ => l₂.mapFin g hg :: parallelZipLayers f hf g hg hdisj [] ls₂
  | l₁ :: ls₁, l₂ :: ls₂ =>
    l₁.parallelZip f hf g hg hdisj l₂ :: parallelZipLayers f hf g hg hdisj ls₁ ls₂
/-- Combine two subnetworks layer-by-layer on disjoint wire embeddings, padding shorter depth. -/
def ComparatorNetwork.parallelZip {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂) :
    ComparatorNetwork m := ⟨parallelZipLayers f hf g hg hdisj net₁.layers net₂.layers⟩
@[simp] theorem ComparatorNetwork.depth_parallelZip {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂) :
    (net₁.parallelZip f hf g hg hdisj net₂).depth = max net₁.depth net₂.depth := by
  suffices ∀ ls₁ ls₂, (parallelZipLayers f hf g hg hdisj ls₁ ls₂).length =
      max ls₁.length ls₂.length from this net₁.layers net₂.layers
  intro ls₁; induction ls₁ with
  | nil => intro ls₂; induction ls₂ with
    | nil => simp [parallelZipLayers] | cons _ _ ih => simp [parallelZipLayers, ih]
  | cons _ _ ih₁ => intro ls₂; cases ls₂ with
    | nil => simp [parallelZipLayers, ih₁ []]
    | cons _ _ => simp only [parallelZipLayers, List.length_cons, ih₁]; omega
private lemma ofFn_eval_mapFin {α : Type*} [LinearOrder α] {a b : ℕ}
    (f : Fin a → Fin b) (hf : StrictMono f) (L : ComparatorLayer a) (v : List.Vector α b) :
    List.Vector.ofFn (fun k => ((L.mapFin f hf).eval v).get (f k)) =
      L.eval (List.Vector.ofFn (fun k => v.get (f k))) :=
  List.Vector.ext fun k => by rw [List.Vector.get_ofFn, L.get_eval_mapFin_of_range f hf v k]
private theorem parallelZipLayers_eval {α : Type*} [LinearOrder α] {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) : ∀ (ls₁ : List (ComparatorLayer n₁))
    (ls₂ : List (ComparatorLayer n₂)) (v : List.Vector α m),
    (∀ i, ((parallelZipLayers f hf g hg hdisj ls₁ ls₂).foldl (fun acc L => L.eval acc) v).get
        (f i) =
      (ls₁.foldl (fun acc L => L.eval acc) (List.Vector.ofFn fun k => v.get (f k))).get i) ∧
    (∀ j, ((parallelZipLayers f hf g hg hdisj ls₁ ls₂).foldl (fun acc L => L.eval acc) v).get
        (g j) =
      (ls₂.foldl (fun acc L => L.eval acc) (List.Vector.ofFn fun k => v.get (g k))).get j) ∧
    (∀ x, (∀ i, f i ≠ x) → (∀ j, g j ≠ x) →
      ((parallelZipLayers f hf g hg hdisj ls₁ ls₂).foldl (fun acc L => L.eval acc) v).get x =
        v.get x)
  | [], [], _ => by simp [parallelZipLayers]
  | [], l₂ :: ls₂, v =>
    have hs := parallelZipLayers_eval f hf g hg hdisj [] ls₂ ((l₂.mapFin g hg).eval v)
    ⟨fun i => by rw [parallelZipLayers, List.foldl_cons, hs.1 i]
                 simpa using l₂.get_eval_mapFin_of_notMem g hg v (fun k h => hdisj i k h.symm),
     fun j => by
       rw [parallelZipLayers, List.foldl_cons, hs.2.1 j, List.foldl_cons, ofFn_eval_mapFin],
     fun x hfx hgx => by rw [parallelZipLayers, List.foldl_cons, hs.2.2 x hfx hgx,
                           l₂.get_eval_mapFin_of_notMem g hg v hgx]⟩
  | l₁ :: ls₁, [], v =>
    have hs := parallelZipLayers_eval f hf g hg hdisj ls₁ [] ((l₁.mapFin f hf).eval v)
    ⟨fun i => by
       rw [parallelZipLayers, List.foldl_cons, hs.1 i, List.foldl_cons, ofFn_eval_mapFin],
     fun j => by rw [parallelZipLayers, List.foldl_cons, hs.2.1 j]
                 simpa using l₁.get_eval_mapFin_of_notMem f hf v (fun k h => hdisj k j h),
     fun x hfx hgx => by rw [parallelZipLayers, List.foldl_cons, hs.2.2 x hfx hgx,
                           l₁.get_eval_mapFin_of_notMem f hf v hfx]⟩
  | l₁ :: ls₁, l₂ :: ls₂, v =>
    have hs := parallelZipLayers_eval f hf g hg hdisj ls₁ ls₂
      ((l₁.parallelZip f hf g hg hdisj l₂).eval v)
    have hv₁ : List.Vector.ofFn (fun k => ((l₁.parallelZip f hf g hg hdisj l₂).eval v).get
        (f k)) = l₁.eval (List.Vector.ofFn fun k => v.get (f k)) := List.Vector.ext fun k => by
      rw [List.Vector.get_ofFn, l₁.get_eval_parallelZip_left f hf g hg hdisj l₂ v k]
    have hv₂ : List.Vector.ofFn (fun k => ((l₁.parallelZip f hf g hg hdisj l₂).eval v).get
        (g k)) = l₂.eval (List.Vector.ofFn fun k => v.get (g k)) := List.Vector.ext fun k => by
      rw [List.Vector.get_ofFn, l₁.get_eval_parallelZip_right f hf g hg hdisj l₂ v k]
    ⟨fun i => by rw [parallelZipLayers, List.foldl_cons, hs.1 i, List.foldl_cons, hv₁],
     fun j => by rw [parallelZipLayers, List.foldl_cons, hs.2.1 j, List.foldl_cons, hv₂],
     fun x hfx hgx => by rw [parallelZipLayers, List.foldl_cons, hs.2.2 x hfx hgx,
                           l₁.get_eval_parallelZip_of_notMem f hf g hg hdisj l₂ v hfx hgx]⟩

theorem ComparatorNetwork.get_eval_parallelZip_left {α : Type*} [LinearOrder α] {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂)
    (v : List.Vector α m) (i : Fin n₁) :
    ((net₁.parallelZip f hf g hg hdisj net₂).eval v).get (f i) =
      (net₁.eval (List.Vector.ofFn (fun k => v.get (f k)))).get i :=
  (parallelZipLayers_eval f hf g hg hdisj net₁.layers net₂.layers v).1 i
theorem ComparatorNetwork.get_eval_parallelZip_right {α : Type*} [LinearOrder α] {n₁ n₂ m : ℕ}
    (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m) (hg : StrictMono g)
    (hdisj : ∀ i j, f i ≠ g j) (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂)
    (v : List.Vector α m) (j : Fin n₂) :
    ((net₁.parallelZip f hf g hg hdisj net₂).eval v).get (g j) =
      (net₂.eval (List.Vector.ofFn (fun k => v.get (g k)))).get j :=
  (parallelZipLayers_eval f hf g hg hdisj net₁.layers net₂.layers v).2.1 j
theorem ComparatorNetwork.get_eval_parallelZip_of_notMem {α : Type*} [LinearOrder α]
    {n₁ n₂ m : ℕ} (f : Fin n₁ → Fin m) (hf : StrictMono f) (g : Fin n₂ → Fin m)
    (hg : StrictMono g) (hdisj : ∀ i j, f i ≠ g j) (net₁ : ComparatorNetwork n₁)
    (net₂ : ComparatorNetwork n₂) (v : List.Vector α m) {x : Fin m}
    (hfx : ∀ i, f i ≠ x) (hgx : ∀ j, g j ≠ x) :
    ((net₁.parallelZip f hf g hg hdisj net₂).eval v).get x = v.get x :=
  (parallelZipLayers_eval f hf g hg hdisj net₁.layers net₂.layers v).2.2 x hfx hgx

/-- Every wire of `Fin (n₁ + n₂)` lies in either the left block or the right block. -/
theorem parallelBlocks_wire_cases {n₁ n₂ : ℕ} (a : Fin (n₁ + n₂)) :
    (∃ i : Fin n₁, a = Fin.castAdd n₂ i) ∨ (∃ j : Fin n₂, a = Fin.natAdd n₁ j) := by
  rcases finSumFinEquiv.surjective a with ⟨i | j, rfl⟩
  exacts [Or.inl ⟨i, finSumFinEquiv_apply_left i⟩, Or.inr ⟨j, finSumFinEquiv_apply_right j⟩]
/-- Parallel composition of two networks on adjacent blocks `[0, n₁)` and `[n₁, n₁ + n₂)`. -/
def ComparatorNetwork.parallelBlocks {n₁ n₂ : ℕ}
    (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂) : ComparatorNetwork (n₁ + n₂) :=
  net₁.parallelZip (Fin.castAdd n₂) (fun _ _ h => h) (Fin.natAdd n₁)
    (fun _ _ h => Nat.add_lt_add_left h n₁) (fun i j h => by
      have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega) net₂
@[simp] theorem ComparatorNetwork.depth_parallelBlocks {n₁ n₂ : ℕ}
    (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂) :
    (net₁.parallelBlocks net₂).depth = max net₁.depth net₂.depth :=
  net₁.depth_parallelZip _ _ _ _ _ net₂
/-- Left-block coordinate evaluation of `ComparatorNetwork.parallelBlocks`. -/
theorem ComparatorNetwork.get_eval_parallelBlocks_left {α : Type*} [LinearOrder α] {n₁ n₂ : ℕ}
    (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂) (v : List.Vector α (n₁ + n₂))
    (i : Fin n₁) : ((net₁.parallelBlocks net₂).eval v).get (Fin.castAdd n₂ i) =
      (net₁.eval (List.Vector.ofFn (fun k => v.get (Fin.castAdd n₂ k)))).get i :=
  net₁.get_eval_parallelZip_left _ _ _ _ _ net₂ v i
/-- Right-block coordinate evaluation of `ComparatorNetwork.parallelBlocks`. -/
theorem ComparatorNetwork.get_eval_parallelBlocks_right {α : Type*} [LinearOrder α] {n₁ n₂ : ℕ}
    (net₁ : ComparatorNetwork n₁) (net₂ : ComparatorNetwork n₂) (v : List.Vector α (n₁ + n₂))
    (j : Fin n₂) : ((net₁.parallelBlocks net₂).eval v).get (Fin.natAdd n₁ j) =
      (net₂.eval (List.Vector.ofFn (fun k => v.get (Fin.natAdd n₁ k)))).get j :=
  net₁.get_eval_parallelZip_right _ _ _ _ _ net₂ v j

private def evenIndex (m : ℕ) (i : Fin m) : Fin (2 * m) := ⟨2 * i.1, by omega⟩
private def oddIndex (m : ℕ) (i : Fin m) : Fin (2 * m) := ⟨2 * i.1 + 1, by omega⟩
/-- Parallel composition of two `m`-wire networks on the even and odd wires of `2 * m`. -/
def ComparatorNetwork.parallelEvenOdd {m : ℕ}
    (netEven netOdd : ComparatorNetwork m) : ComparatorNetwork (2 * m) :=
  netEven.parallelZip (evenIndex m) (fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide))
    (oddIndex m) (fun a b h => by
      change 2 * a.1 + 1 < 2 * b.1 + 1; have : a.1 < b.1 := h; omega)
    (fun i j h => by have := congrArg Fin.val h; change 2 * i.1 = 2 * j.1 + 1 at this; omega) netOdd
@[simp] theorem ComparatorNetwork.depth_parallelEvenOdd {m : ℕ}
    (netEven netOdd : ComparatorNetwork m) :
    (netEven.parallelEvenOdd netOdd).depth = max netEven.depth netOdd.depth :=
  netEven.depth_parallelZip _ _ _ _ _ netOdd
/-- Even-wire coordinate evaluation of `ComparatorNetwork.parallelEvenOdd`. -/
theorem ComparatorNetwork.get_eval_parallelEvenOdd_even {α : Type*} [LinearOrder α] {m : ℕ}
    (netEven netOdd : ComparatorNetwork m) (v : List.Vector α (2 * m)) (i : Fin m) :
    ((netEven.parallelEvenOdd netOdd).eval v).get ⟨2 * i.1, by omega⟩ =
      (netEven.eval (List.Vector.ofFn (fun k => v.get ⟨2 * k.1, by omega⟩))).get i :=
  netEven.get_eval_parallelZip_left _ _ _ _ _ netOdd v i
/-- Odd-wire coordinate evaluation of `ComparatorNetwork.parallelEvenOdd`. -/
theorem ComparatorNetwork.get_eval_parallelEvenOdd_odd {α : Type*} [LinearOrder α] {m : ℕ}
    (netEven netOdd : ComparatorNetwork m) (v : List.Vector α (2 * m)) (j : Fin m) :
    ((netEven.parallelEvenOdd netOdd).eval v).get ⟨2 * j.1 + 1, by omega⟩ =
      (netOdd.eval (List.Vector.ofFn (fun k => v.get ⟨2 * k.1 + 1, by omega⟩))).get j :=
  netEven.get_eval_parallelZip_right _ _ _ _ _ netOdd v j

/-- Evaluating a comparator network preserves the multiset of elements. -/
theorem ComparatorNetwork.eval_perm {α : Type*} [LinearOrder α]
    (net : ComparatorNetwork n) (v : List.Vector α n) : (net.eval v).toList.Perm v.toList :=
  foldl_perm ComparatorLayer.eval ComparatorLayer.eval_perm net.layers v
/-- Comparator networks commute with pointwise monotone maps. -/
theorem ComparatorNetwork.eval_map_monotone {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (net : ComparatorNetwork n) (v : List.Vector α n) :
    net.eval (v.map f) = (net.eval v).map f :=
  foldl_map_monotone ComparatorLayer.eval ComparatorLayer.eval
    (fun L w => L.eval_map_monotone hf w) net.layers v
/-- Predicate asserting that a vector's elements are nondecreasing. -/
@[expose] def IsVectorSorted {α : Type*} [Preorder α] (v : List.Vector α n) : Prop :=
  v.toList.SortedLE
/-- Predicate asserting that a comparator network sorts every vector over every linear order. -/
@[expose] def SortsAll (net : ComparatorNetwork n) : Prop :=
  ∀ {α : Type u} [LinearOrder α] (v : List.Vector α n), IsVectorSorted (net.eval v)
theorem isVectorSorted_iff_monotone_get {α : Type*} [Preorder α] (v : List.Vector α n) :
    IsVectorSorted v ↔ Monotone v.get := by
  rw [IsVectorSorted, List.sortedLE_iff_monotone_get]; constructor <;> intro h i j hij
  · exact h (a := ⟨i.1, by simp⟩) (b := ⟨j.1, by simp⟩) hij
  · exact h (a := ⟨i.1, by simpa using i.2⟩) (b := ⟨j.1, by simpa using j.2⟩) hij
theorem isVectorSorted_iff_forall_le {α : Type*} [Preorder α] (v : List.Vector α n) :
    IsVectorSorted v ↔ ∀ i j : Fin n, i ≤ j → v.get i ≤ v.get j := isVectorSorted_iff_monotone_get v
theorem isVectorSorted_of_le_one {α : Type*} [Preorder α] {n : ℕ} (hn : n ≤ 1)
    (v : List.Vector α n) : IsVectorSorted v := by
  rw [isVectorSorted_iff_forall_le]; intro i j _; cases Fin.ext (by omega : i.1 = j.1); exact le_rfl
/-- Every wire length admits a Boolean test input in the finite Boolean vector space. -/
theorem exists_bool_vector (n : ℕ) : Nonempty (List.Vector Bool n) := ⟨.replicate n false⟩

private theorem not_sortedLE_exists_monotone_bool {α : Type*} [LinearOrder α]
    {w : List.Vector α n} (hnot : ¬ w.toList.SortedLE) :
    ∃ f : α → Bool, Monotone f ∧ ¬ (w.map f).toList.SortedLE := by
  rw [← IsVectorSorted, isVectorSorted_iff_forall_le] at hnot; push Not at hnot
  rcases hnot with ⟨i, j, hij, hlt⟩; refine ⟨fun x => decide (w.get i ≤ x), fun x y hxy => by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]; exact fun h => le_trans h hxy, fun hs => ?_⟩
  have hle := (isVectorSorted_iff_forall_le _).mp hs i j hij
  simp only [List.Vector.get_map, le_rfl, decide_true, not_le.mpr hlt, decide_false] at hle
  exact absurd hle (by decide)

private structure LiftedBool : Type u where val : Bool deriving DecidableEq
private instance : LinearOrder LiftedBool.{u} :=
  LinearOrder.lift' LiftedBool.val (fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl)
private lemma liftedBool_le_iff (a b : Bool) :
    LiftedBool.mk.{u} a ≤ LiftedBool.mk.{u} b ↔ a ≤ b := Iff.rfl
private theorem sortedLE_map_lifted_iff (l : List Bool) :
    (l.map LiftedBool.mk.{u}).SortedLE ↔ l.SortedLE := by
  rw [List.sortedLE_iff_getElem_le_getElem_of_le, List.sortedLE_iff_getElem_le_getElem_of_le]
  constructor <;> intro h i j hi hj hij
  · have h' := @h i j (by simpa using hi) (by simpa using hj) hij
    simpa only [List.getElem_map, liftedBool_le_iff] using h'
  · have h' := @h i j (by simpa using hi) (by simpa using hj) hij
    simpa only [List.getElem_map, liftedBool_le_iff] using h'

/-- Knuth's 0-1 Principle: a comparator network sorts all linear orders iff it sorts Booleans. -/
theorem knuth_zeroOnePrinciple_sortsAll_iff_sortsBool {n : ℕ} (net : ComparatorNetwork n) :
    (∀ {α : Type u} [LinearOrder α] (v : List.Vector α n), (net.eval v).toList.SortedLE) ↔
      (∀ v : List.Vector Bool n, (net.eval v).toList.SortedLE) := by
  constructor
  · intro hAll v; have hup : Monotone LiftedBool.mk.{u} := fun _ _ h => h
    have hs := hAll (v.map LiftedBool.mk.{u})
    rwa [net.eval_map_monotone hup, List.Vector.toList_map, sortedLE_map_lifted_iff] at hs
  · intro hBool α _ v; by_contra hnot
    rcases not_sortedLE_exists_monotone_bool hnot with ⟨f, hf, hbad⟩
    exact hbad (by rw [← net.eval_map_monotone hf]; exact hBool (v.map f))
theorem sortsAll_iff_sortsBool {n : ℕ} (net : ComparatorNetwork n) :
    SortsAll.{u} net ↔ ∀ v : List.Vector Bool n, (net.eval v).toList.SortedLE :=
  knuth_zeroOnePrinciple_sortsAll_iff_sortsBool net

/-! ### Bitonic Sequences and Batcher's Bitonic Mergesort -/

/-- A vector is bitonic if some cyclic rotation of its underlying list is the concatenation of a
nondecreasing list and a nonincreasing list. -/
@[expose] def IsBitonic {α : Type*} [Preorder α] (v : List.Vector α n) : Prop :=
  ∃ l₁ l₂ : List α, v.toList.IsRotated (l₁ ++ l₂) ∧ l₁.SortedLE ∧ l₂.SortedGE
/-- Definitional expansion of `IsBitonic`. -/
theorem isBitonic_def {α : Type*} [Preorder α] (v : List.Vector α n) :
    IsBitonic v = ∃ l₁ l₂ : List α, v.toList.IsRotated (l₁ ++ l₂) ∧ l₁.SortedLE ∧ l₂.SortedGE :=
  rfl
theorem IsBitonic.of_sortedLE {α : Type*} [Preorder α] {v : List.Vector α n}
    (hv : v.toList.SortedLE) : IsBitonic v :=
  ⟨v.toList, [], by simpa using List.IsRotated.refl v.toList, hv, List.sortedGE_nil⟩
theorem IsBitonic.of_sortedGE {α : Type*} [Preorder α] {v : List.Vector α n}
    (hv : v.toList.SortedGE) : IsBitonic v :=
  ⟨[], v.toList, by simpa using List.IsRotated.refl v.toList, List.sortedLE_nil, hv⟩
theorem IsBitonic.of_append_sortedLE_sortedGE {α : Type*} [Preorder α]
    {v : List.Vector α n} {l₁ l₂ : List α} (heq : v.toList = l₁ ++ l₂) (h₁ : l₁.SortedLE)
    (h₂ : l₂.SortedGE) : IsBitonic v := ⟨l₁, l₂, heq ▸ List.IsRotated.refl (l₁ ++ l₂), h₁, h₂⟩
/-- Bitonicity is preserved by pointwise monotone maps. -/
theorem IsBitonic.map_monotone {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : Monotone f) {v : List.Vector α n} (hv : IsBitonic v) :
    IsBitonic (v.map f) := by
  rcases hv with ⟨l₁, l₂, hrot, h₁, h₂⟩
  refine ⟨l₁.map f, l₂.map f, by simpa [List.Vector.toList_map, List.map_append] using hrot.map f,
    ?_, ?_⟩
  · rw [List.sortedLE_iff_getElem_le_getElem_of_le] at h₁ ⊢
    exact fun {i j} _ _ hij => by simpa using hf (h₁ hij)
  · rw [List.sortedGE_iff_getElem_ge_getElem_of_le] at h₂ ⊢
    exact fun {i j} _ _ hij => by simpa using hf (h₂ hij)
private theorem bool_sortedLE_eq_replicate : ∀ (l : List Bool), l.SortedLE →
    ∃ a b : ℕ, l = List.replicate a false ++ List.replicate b true
  | [], _ => ⟨0, 0, rfl⟩
  | false :: tl, hl =>
    let ⟨a, b, h⟩ := bool_sortedLE_eq_replicate tl (List.sortedLE_cons.mp hl).2
    ⟨a + 1, b, by rw [h]; rfl⟩
  | true :: tl, hl => ⟨0, tl.length + 1, by
    simpa [List.replicate_succ] using List.eq_replicate_iff.mpr
      ⟨rfl, fun x hx => Bool.eq_true_of_true_le ((List.sortedLE_cons.mp hl).1 x hx)⟩⟩
private theorem bool_sortedGE_eq_replicate : ∀ (l : List Bool), l.SortedGE →
    ∃ c d : ℕ, l = List.replicate c true ++ List.replicate d false
  | [], _ => ⟨0, 0, rfl⟩
  | true :: tl, hl =>
    let ⟨c, d, h⟩ := bool_sortedGE_eq_replicate tl (List.sortedGE_cons.mp hl).2
    ⟨c + 1, d, by rw [h]; rfl⟩
  | false :: tl, hl => ⟨0, tl.length + 1, by
    simpa [List.replicate_succ] using List.eq_replicate_iff.mpr
      ⟨rfl, fun x hx => Bool.eq_false_of_le_false ((List.sortedGE_cons.mp hl).1 x hx)⟩⟩
private theorem getElem_replicate_append_bool {p q j : ℕ} (hj : j < p + q) :
    (List.replicate p false ++ List.replicate q true)[j]'(by simp [hj]) = decide (p ≤ j) := by
  by_cases hjp : j < p
  · rw [List.getElem_append_left (by simp [hjp]), List.getElem_replicate]
    simp [Nat.not_le_of_lt hjp]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    simp [Nat.le_of_not_lt hjp]
private theorem toList_getElem_eq {α : Type*} {n : ℕ} (v : List.Vector α n) (i : ℕ)
    (hi : i < v.toList.length) : v.toList[i]'hi = v.get ⟨i, by simpa using hi⟩ := by
  rw [List.Vector.get_eq_get_toList]; simp [List.get_eq_getElem]
private theorem bool_sortedLE_get_decide {n : ℕ} (u : List.Vector Bool n)
    (hu : IsVectorSorted u) : ∃ a : ℕ, a ≤ n ∧ ∀ i : Fin n, u.get i = decide (a ≤ i.1) := by
  rcases bool_sortedLE_eq_replicate u.toList hu with ⟨a, b, hlist⟩
  have hlen : a + b = n := by have := congrArg List.length hlist; simpa using this.symm
  refine ⟨a, by omega, fun i => ?_⟩; rw [List.Vector.get_eq_get_toList]
  have hget : u.toList[i.1]'(by simp) =
      (List.replicate a false ++ List.replicate b true)[i.1]'(by simp; omega) := by congr 1
  simp only [List.get_eq_getElem, Fin.val_cast]; rw [hget, getElem_replicate_append_bool (by omega)]
private theorem bool_sortedLE_count_false {n a : ℕ} (ha : a ≤ n) (u : List.Vector Bool n)
    (hu : ∀ i : Fin n, u.get i = decide (a ≤ i.1)) : u.toList.count false = a := by
  have hlist : u.toList = List.replicate a false ++ List.replicate (n - a) true :=
    List.ext_getElem (by simp [ha]) fun j hj _ => by
      have hj' : j < n := by simpa using hj
      rw [toList_getElem_eq, hu, getElem_replicate_append_bool (by omega)]
  rw [hlist, List.count_append, List.count_replicate, List.count_replicate]; simp
private theorem bool_sortedLE_of_decide {n : ℕ} (a : ℕ) (u : List.Vector Bool n)
    (hu : ∀ i : Fin n, u.get i = decide (a ≤ i.1)) : u.toList.SortedLE := by
  rw [← IsVectorSorted, isVectorSorted_iff_forall_le]; intro i j _
  rw [hu i, hu j]; by_cases h1 : a ≤ i.1 <;> by_cases h2 : a ≤ j.1 <;> simp [h1, h2]; omega
private theorem isBitonic_bool_exists_cut {n : ℕ} (hn : 0 < n) (v : List.Vector Bool n)
    (hv : IsBitonic v) : ∃ s p : ℕ, p ≤ n ∧ ∀ i : Fin n, v.get i = decide (p ≤ (i.1 + s) % n) := by
  rcases hv with ⟨l₁, l₂, hrot, h₁, h₂⟩; rcases bool_sortedLE_eq_replicate l₁ h₁ with ⟨a, b, rfl⟩
  rcases bool_sortedGE_eq_replicate l₂ h₂ with ⟨c, d, rfl⟩
  set L := List.replicate (d + a) false ++ List.replicate (b + c) true
  have hrot₁ : (List.replicate a false ++ List.replicate b true ++
      (List.replicate c true ++ List.replicate d false)).IsRotated L := by
    rw [show List.replicate a false ++ List.replicate b true ++ (List.replicate c true ++
        List.replicate d false) = List.replicate a false ++ (List.replicate (b + c) true ++
        List.replicate d false) by simp only [List.replicate_add, List.append_assoc]]
    exact List.isRotated_append.trans
      (by simp only [List.append_assoc, ← List.replicate_add]; exact List.isRotated_append)
  have hrot₂ := hrot.trans hrot₁; rcases List.isRotated_iff_mod.mp hrot₂ with ⟨r, hr, hreq⟩
  have hlen : (d + a) + (b + c) = n := by have := hrot₂.perm.length_eq; simpa [L] using this.symm
  have hrn : r ≤ n := by simpa using hr
  refine ⟨n - r, d + a, by omega, fun i => ?_⟩
  let j := (i.1 + (n - r)) % n; have hj : j < n := Nat.mod_lt _ hn
  have hjr : (j + r) % n = i.1 := by dsimp [j]; rw [Nat.mod_add_mod,
    show i.1 + (n - r) + r = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hget2 : (v.toList.rotate r)[j]'(by simp [hj]) = L[j]'(by simp [L, hlen, hj]) := by congr 1
  rw [← toList_getElem_eq v i.1 (by simp), ← show (v.toList.rotate r)[j]'(by simp [hj]) =
    v.toList[i.1]'(by simp) by simp [hjr], hget2, getElem_replicate_append_bool (by omega)]
private theorem isBitonic_bool_of_cut {n : ℕ} (hn : 0 < n) (v : List.Vector Bool n)
    (s p : ℕ) (hp : p ≤ n) (hcut : ∀ i : Fin n, v.get i = decide (p ≤ (i.1 + s) % n)) :
    IsBitonic v := by
  let r := (n - s % n) % n
  have hcancel : (r + s) % n = 0 := by
    dsimp [r]; rw [Nat.mod_add_mod, show n - s % n + s = n * (1 + s / n) by
      conv_lhs => rhs; rw [← Nat.div_add_mod s n]
      have := Nat.mod_lt s hn; rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
  have hrot : v.toList.rotate r = List.replicate p false ++ List.replicate (n - p) true :=
    List.ext_getElem (by simp; omega) fun j hj₁ _ => by
      have hj : j < n := by simpa using hj₁
      have hidx : ((j + r) % n + s) % n = j := by
        rw [Nat.add_mod ((j + r) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          Nat.add_mod j (r + s) n, hcancel, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hj]
      have hget := hcut ⟨(j + r) % n, Nat.mod_lt _ hn⟩
      rw [← toList_getElem_eq v _ (by simp [Nat.mod_lt _ hn])] at hget
      rw [List.getElem_rotate]; simp only [List.Vector.toList_length]
      rw [hget, hidx, getElem_replicate_append_bool (by omega)]
  exact ⟨List.replicate p false, List.replicate (n - p) true,
    hrot ▸ (List.IsRotated.forall v.toList r).symm,
    by rw [List.sortedLE_iff_getElem_le_getElem_of_le]; exact fun _ _ _ _ _ => by simp,
    by rw [List.sortedGE_iff_getElem_ge_getElem_of_le]; exact fun _ _ _ _ _ => by simp⟩
private theorem isBitonic_const_bool (n : ℕ) (b : Bool) (v : List.Vector Bool n)
    (hv : ∀ i : Fin n, v.get i = b) : IsBitonic v :=
  IsBitonic.of_sortedLE <| (isVectorSorted_iff_forall_le v).mpr fun i j _ => by rw [hv i, hv j]
private theorem mem_vector_toList_iff_exists_get {α : Type*} {n : ℕ} (v : List.Vector α n)
    (x : α) (hx : x ∈ v.toList) : ∃ i : Fin n, v.get i = x := by
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, heq⟩
  exact ⟨⟨k, by simpa using hk⟩, by rw [← toList_getElem_eq v k hk]; exact heq⟩
private theorem mod_sub_of_le_lt {x m : ℕ} (h1 : m ≤ x) (h2 : x < 2 * m) : x % m = x - m := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
/-- Left half embedding `i ↦ i` into `2 ^ (k + 1)` wires. -/
@[expose] def leftPowFun (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.1, by rw [Nat.pow_succ]; omega⟩
/-- Right half embedding `i ↦ 2 ^ k + i` into `2 ^ (k + 1)` wires. -/
@[expose] def rightPowFun (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.1, by rw [Nat.pow_succ]; omega⟩
/-- Value of `leftPowFun k i` as a natural number. -/
@[simp, grind =] theorem leftPowFun_val (k : ℕ) (i : Fin (2 ^ k)) : (leftPowFun k i).1 = i.1 := rfl
/-- Value of `rightPowFun k i` as a natural number. -/
@[simp, grind =] theorem rightPowFun_val (k : ℕ) (i : Fin (2 ^ k)) :
    (rightPowFun k i).1 = 2 ^ k + i.1 := rfl
private theorem leftPowFun_strictMono (k : ℕ) : StrictMono (leftPowFun k) := fun _ _ h => h
private theorem rightPowFun_strictMono (k : ℕ) : StrictMono (rightPowFun k) :=
  fun _ _ h => Nat.add_lt_add_left h (2 ^ k)
private theorem leftPowFun_ne_rightPowFun (k : ℕ) (i j : Fin (2 ^ k)) :
    leftPowFun k i ≠ rightPowFun k j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
/-- Bit `k` of every left-half wire index in `2 ^ (k + 1)` is `false`. -/
theorem leftPowFun_testBit_false (k : ℕ) (r : Fin (2 ^ k)) :
    (leftPowFun k r).1.testBit k = false := Nat.testBit_eq_false_of_lt r.isLt
private def halfZip (k : ℕ) (net₁ net₂ : ComparatorNetwork (2 ^ k)) :
    ComparatorNetwork (2 ^ (k + 1)) :=
  net₁.parallelZip (leftPowFun k) (leftPowFun_strictMono k)
    (rightPowFun k) (rightPowFun_strictMono k) (leftPowFun_ne_rightPowFun k) net₂
private theorem depth_halfZip (k : ℕ) (net₁ net₂ : ComparatorNetwork (2 ^ k)) :
    (halfZip k net₁ net₂).depth = max net₁.depth net₂.depth := net₁.depth_parallelZip _ _ _ _ _ net₂
private def halfCleanerComp (k : ℕ) (r : Fin (2 ^ k)) : Comparator (2 ^ (k + 1)) :=
  ⟨leftPowFun k r, rightPowFun k r, Fin.lt_def.mpr (by simp)⟩
private theorem halfCleanerComp_disjoint (k : ℕ) {i j : Fin (2 ^ k)} (hij : i ≠ j) :
    (halfCleanerComp k i).Disjoint (halfCleanerComp k j) := by
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    simp only [halfCleanerComp, leftPowFun_val, rightPowFun_val] at hv <;> omega
/-- Half-cleaner butterfly layer pairing wire `r` with `r + 2 ^ k` on `2 ^ (k + 1)` wires. -/
def halfCleanerLayer (k : ℕ) : ComparatorLayer (2 ^ (k + 1)) :=
  layerOfFin (halfCleanerComp k) (fun _ _ h => halfCleanerComp_disjoint k h)
/-- Left-half coordinate evaluation of `halfCleanerLayer k`. -/
theorem halfCleanerLayer_get_eval_lo {α : Type*} [LinearOrder α] (k : ℕ) (r : Fin (2 ^ k))
    (v : List.Vector α (2 ^ (k + 1))) : ((halfCleanerLayer k).eval v).get (leftPowFun k r) =
      min (v.get (leftPowFun k r)) (v.get (rightPowFun k r)) :=
  (halfCleanerLayer k).get_eval_lo_of_mem (c := halfCleanerComp k r)
    (by simp [halfCleanerLayer, layerOfFin]) v
/-- Right-half coordinate evaluation of `halfCleanerLayer k`. -/
theorem halfCleanerLayer_get_eval_hi {α : Type*} [LinearOrder α] (k : ℕ) (r : Fin (2 ^ k))
    (v : List.Vector α (2 ^ (k + 1))) : ((halfCleanerLayer k).eval v).get (rightPowFun k r) =
      max (v.get (leftPowFun k r)) (v.get (rightPowFun k r)) :=
  (halfCleanerLayer k).get_eval_hi_of_mem (c := halfCleanerComp k r)
    (by simp [halfCleanerLayer, layerOfFin]) v
private def mirrorComp (k : ℕ) (r : Fin (2 ^ k)) : Comparator (2 ^ (k + 1)) :=
  ⟨leftPowFun k r, ⟨2 ^ (k + 1) - 1 - r.1, by rw [Nat.pow_succ]; omega⟩,
    Fin.lt_def.mpr (by change r.1 < 2 ^ (k + 1) - 1 - r.1; rw [Nat.pow_succ]; omega)⟩
private theorem mirrorComp_disjoint (k : ℕ) {i j : Fin (2 ^ k)} (hij : i ≠ j) :
    (mirrorComp k i).Disjoint (mirrorComp k j) := by
  have hi := i.isLt; have hj := j.isLt; have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    simp only [mirrorComp, leftPowFun_val, Nat.pow_succ] at hv <;> omega
/-- Mirror comparison layer pairing wire `r` with `2 ^ (k + 1) - 1 - r`. -/
def mirrorLayer (k : ℕ) : ComparatorLayer (2 ^ (k + 1)) :=
  layerOfFin (mirrorComp k) (fun _ _ h => mirrorComp_disjoint k h)
/-- Left-half coordinate evaluation of `mirrorLayer k`. -/
theorem mirrorLayer_get_eval_lo {α : Type*} [LinearOrder α] (k : ℕ) (r : Fin (2 ^ k))
    (v : List.Vector α (2 ^ (k + 1))) : ((mirrorLayer k).eval v).get (leftPowFun k r) =
      min (v.get (leftPowFun k r)) (v.get (rightPowFun k ⟨2 ^ k - 1 - r.1, by omega⟩)) := by
  have h := (mirrorLayer k).get_eval_lo_of_mem (c := mirrorComp k r)
    (by simp [mirrorLayer, layerOfFin]) v
  have hhi : (mirrorComp k r).hi = rightPowFun k ⟨2 ^ k - 1 - r.1, by omega⟩ :=
    Fin.ext (by change 2 ^ (k + 1) - 1 - r.1 = 2 ^ k + (2 ^ k - 1 - r.1); rw [Nat.pow_succ]; omega)
  rwa [hhi] at h
/-- Right-half coordinate evaluation of `mirrorLayer k`. -/
theorem mirrorLayer_get_eval_hi {α : Type*} [LinearOrder α] (k : ℕ) (j : Fin (2 ^ k))
    (v : List.Vector α (2 ^ (k + 1))) : ((mirrorLayer k).eval v).get (rightPowFun k j) =
      max (v.get (leftPowFun k ⟨2 ^ k - 1 - j.1, by omega⟩)) (v.get (rightPowFun k j)) := by
  let r : Fin (2 ^ k) := ⟨2 ^ k - 1 - j.1, by omega⟩
  have h := (mirrorLayer k).get_eval_hi_of_mem (c := mirrorComp k r)
    (by simp [mirrorLayer, layerOfFin]) v
  have hhi : (mirrorComp k r).hi = rightPowFun k j :=
    Fin.ext (by change 2 ^ (k + 1) - 1 - (2 ^ k - 1 - j.1) = 2 ^ k + j.1; rw [Nat.pow_succ]; omega)
  rwa [hhi] at h
/-- Batcher's bitonic merge network on `2 ^ k` wires. -/
def bitonicMerge : (k : ℕ) → ComparatorNetwork (2 ^ k)
  | 0 => ComparatorNetwork.empty (2 ^ 0)
  | k + 1 => (ComparatorNetwork.ofLayer (halfCleanerLayer k)).append
      (halfZip k (bitonicMerge k) (bitonicMerge k))
/-- Base case `bitonicMerge 0`. -/
@[simp] theorem bitonicMerge_zero :
    bitonicMerge 0 = ComparatorNetwork.empty (2 ^ 0) := by simp [bitonicMerge]
/-- Recursive evaluation equation for `bitonicMerge (k + 1)` on left and right halves. -/
theorem bitonicMerge_eval_succ {α : Type*} [LinearOrder α] (k : ℕ)
    (v : List.Vector α (2 ^ (k + 1))) :
    (∀ i : Fin (2 ^ k), ((bitonicMerge (k + 1)).eval v).get (leftPowFun k i) =
      ((bitonicMerge k).eval (List.Vector.ofFn fun r =>
        ((halfCleanerLayer k).eval v).get (leftPowFun k r))).get i) ∧
    (∀ j : Fin (2 ^ k), ((bitonicMerge (k + 1)).eval v).get (rightPowFun k j) =
      ((bitonicMerge k).eval (List.Vector.ofFn fun r =>
        ((halfCleanerLayer k).eval v).get (rightPowFun k r))).get j) :=
  ⟨fun i => by simp [bitonicMerge, halfZip, ComparatorNetwork.get_eval_parallelZip_left],
   fun j => by simp [bitonicMerge, halfZip, ComparatorNetwork.get_eval_parallelZip_right]⟩
/-- Mirror-merge stage merging two ascending-sorted halves of length `2 ^ k`. -/
def bitonicTwoWayMerge (k : ℕ) : ComparatorNetwork (2 ^ (k + 1)) :=
  (ComparatorNetwork.ofLayer (mirrorLayer k)).append (halfZip k (bitonicMerge k) (bitonicMerge k))
/-- Batcher's bitonic mergesort network on `2 ^ k` wires. -/
def bitonicSort : (k : ℕ) → ComparatorNetwork (2 ^ k)
  | 0 => ComparatorNetwork.empty (2 ^ 0)
  | k + 1 => (halfZip k (bitonicSort k) (bitonicSort k)).append (bitonicTwoWayMerge k)
/-- Base case `bitonicSort 0`. -/
@[simp] theorem bitonicSort_zero :
    bitonicSort 0 = ComparatorNetwork.empty (2 ^ 0) := by simp [bitonicSort]
/-- Evaluation of `bitonicTwoWayMerge k` follows `mirrorLayer k` by two parallel `bitonicMerge k`s.
-/
theorem bitonicTwoWayMerge_eval {α : Type*} [LinearOrder α] (k : ℕ)
    (v : List.Vector α (2 ^ (k + 1))) :
    (∀ i : Fin (2 ^ k), ((bitonicTwoWayMerge k).eval v).get (leftPowFun k i) =
      ((bitonicMerge k).eval (List.Vector.ofFn fun r =>
        ((mirrorLayer k).eval v).get (leftPowFun k r))).get i) ∧
    (∀ j : Fin (2 ^ k), ((bitonicTwoWayMerge k).eval v).get (rightPowFun k j) =
      ((bitonicMerge k).eval (List.Vector.ofFn fun r =>
        ((mirrorLayer k).eval v).get (rightPowFun k r))).get j) :=
  ⟨fun i => by simp [bitonicTwoWayMerge, halfZip, ComparatorNetwork.get_eval_parallelZip_left],
   fun j => by simp [bitonicTwoWayMerge, halfZip, ComparatorNetwork.get_eval_parallelZip_right]⟩
/-- Evaluation recurrence for `bitonicSort (k + 1)`. -/
theorem bitonicSort_eval_succ {α : Type*} [LinearOrder α] (k : ℕ)
    (v : List.Vector α (2 ^ (k + 1))) :
    (bitonicSort (k + 1)).eval v =
      (bitonicTwoWayMerge k).eval (List.Vector.ofFn fun r =>
        if h : r.1 < 2 ^ k then ((bitonicSort k).eval (List.Vector.ofFn fun i =>
          v.get (leftPowFun k i))).get ⟨r.1, h⟩
        else ((bitonicSort k).eval (List.Vector.ofFn fun j =>
          v.get (rightPowFun k j))).get ⟨r.1 - 2 ^ k, by
            have := Nat.pow_succ 2 k; have := r.isLt; omega⟩) := by
  simp only [bitonicSort, ComparatorNetwork.eval_append]
  refine congrArg (bitonicTwoWayMerge k).eval (List.Vector.ext fun r => ?_)
  rw [List.Vector.get_ofFn]; split_ifs with hr
  · conv_lhs => rw [show r = leftPowFun k ⟨r.1, hr⟩ from Fin.ext rfl]
    rw [halfZip, ComparatorNetwork.get_eval_parallelZip_left]
  · have hr' : r.1 - 2 ^ k < 2 ^ k := by have := Nat.pow_succ 2 k; have := r.isLt; omega
    conv_lhs => rw [show r = rightPowFun k ⟨r.1 - 2 ^ k, hr'⟩ from Fin.ext (by simp; omega)]
    rw [halfZip, ComparatorNetwork.get_eval_parallelZip_right]
@[simp] theorem depth_bitonicMerge (k : ℕ) : (bitonicMerge k).depth = k := by
  induction k with | zero => rfl | succ k ih => simp [bitonicMerge, depth_halfZip, ih]; omega
@[simp] theorem depth_bitonicTwoWayMerge (k : ℕ) : (bitonicTwoWayMerge k).depth = k + 1 := by
  simp [bitonicTwoWayMerge, depth_halfZip]; omega
@[simp] theorem depth_bitonicSort (k : ℕ) : (bitonicSort k).depth = k * (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitonicSort, ComparatorNetwork.depth_append, depth_halfZip,
      depth_bitonicTwoWayMerge, ih, max_self]
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega)]
private theorem isVectorSorted_of_pow_halves {α : Type*} [Preorder α] (k : ℕ)
    (v : List.Vector α (2 ^ (k + 1)))
    (h₁ : IsVectorSorted (List.Vector.ofFn fun i : Fin (2 ^ k) => v.get (leftPowFun k i)))
    (h₂ : IsVectorSorted (List.Vector.ofFn fun j : Fin (2 ^ k) => v.get (rightPowFun k j)))
    (hcross : ∀ i j : Fin (2 ^ k), v.get (leftPowFun k i) ≤ v.get (rightPowFun k j)) :
    IsVectorSorted v := by
  rw [isVectorSorted_iff_forall_le] at h₁ h₂ ⊢; intro a b hab
  have _ha_lt : a.1 < 2 ^ k * 2 := by simpa [Nat.pow_succ] using a.isLt
  have _hb_lt : b.1 < 2 ^ k * 2 := by simpa [Nat.pow_succ] using b.isLt
  have := Fin.le_def.mp hab; by_cases ha : a.1 < 2 ^ k <;> by_cases hb : b.1 < 2 ^ k
  · simpa [leftPowFun] using h₁ ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
  · simpa [show leftPowFun k ⟨a.1, ha⟩ = a from Fin.ext rfl, show rightPowFun k
      ⟨b.1 - 2 ^ k, by omega⟩ = b from Fin.ext (by simp; omega)] using
      hcross ⟨a.1, ha⟩ ⟨b.1 - 2 ^ k, by omega⟩
  · omega
  · simpa [show rightPowFun k ⟨a.1 - 2 ^ k, by omega⟩ = a from Fin.ext (by simp; omega), show
      rightPowFun k ⟨b.1 - 2 ^ k, by omega⟩ = b from Fin.ext (by simp; omega)] using
      h₂ ⟨a.1 - 2 ^ k, by omega⟩ ⟨b.1 - 2 ^ k, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
private theorem mod_pow_pair_cases (k r s : ℕ) : let t := (r + s) % 2 ^ k
    ((r + s) % 2 ^ (k + 1) = t ∧ (2 ^ k + r + s) % 2 ^ (k + 1) = t + 2 ^ k) ∨
    ((r + s) % 2 ^ (k + 1) = t + 2 ^ k ∧ (2 ^ k + r + s) % 2 ^ (k + 1) = t) := by
  have hm : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  set x := (r + s) % 2 ^ (k + 1)
  have hxlt : x < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hxm : x % 2 ^ k = (r + s) % 2 ^ k :=
    Nat.mod_mod_of_dvd _ (by rw [hpow]; exact dvd_mul_left _ _)
  have hym : (2 ^ k + r + s) % 2 ^ (k + 1) = (x + 2 ^ k) % 2 ^ (k + 1) := by
    dsimp [x]; rw [Nat.mod_add_mod]; congr 1; omega
  by_cases hxr : x < 2 ^ k
  · have hx : x = (r + s) % 2 ^ k := by rw [← hxm, Nat.mod_eq_of_lt hxr]
    exact Or.inl ⟨hx, by rw [hym, hx, Nat.mod_eq_of_lt (by omega)]⟩
  · have hx : x = (r + s) % 2 ^ k + 2 ^ k := by
      rw [← hxm, mod_sub_of_le_lt (by omega) (by omega)]; omega
    exact Or.inr ⟨hx, by rw [hym, hx, show (r + s) % 2 ^ k + 2 ^ k + 2 ^ k = (r + s) % 2 ^ k +
      2 ^ (k + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := Nat.mod_lt (r + s) hm; omega)]⟩
private lemma min_decide_eq_decide {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : P ∧ Q ↔ R) : min (decide P) (decide Q) = decide R := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all
private lemma max_decide_eq_decide {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : P ∨ Q ↔ R) : max (decide P) (decide Q) = decide R := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all
private lemma decide_iff_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by by_cases hP : P <;> simp_all
private theorem halfCleaner_bool_preserves (k : ℕ) (v : List.Vector Bool (2 ^ (k + 1)))
    (hv : IsBitonic v) :
    IsBitonic (List.Vector.ofFn fun i : Fin (2 ^ k) =>
      ((halfCleanerLayer k).eval v).get (leftPowFun k i)) ∧
    IsBitonic (List.Vector.ofFn fun j : Fin (2 ^ k) =>
      ((halfCleanerLayer k).eval v).get (rightPowFun k j)) ∧
    ∀ i j : Fin (2 ^ k), ((halfCleanerLayer k).eval v).get (leftPowFun k i) ≤
      ((halfCleanerLayer k).eval v).get (rightPowFun k j) := by
  have hm : 0 < 2 ^ k := Nat.pow_pos (by omega)
  rcases isBitonic_bool_exists_cut (Nat.pow_pos (by omega)) v hv with ⟨s, p, hp, hcut⟩
  have hLR : ∀ r : Fin (2 ^ k), ((halfCleanerLayer k).eval v).get (leftPowFun k r) =
      decide (p ≤ (r.1 + s) % 2 ^ k) ∧ ((halfCleanerLayer k).eval v).get (rightPowFun k r) =
      decide (p ≤ (r.1 + s) % 2 ^ k + 2 ^ k) := fun r => by
    rw [halfCleanerLayer_get_eval_lo, halfCleanerLayer_get_eval_hi, hcut (leftPowFun k r),
      hcut (rightPowFun k r), leftPowFun_val, rightPowFun_val]
    rcases mod_pow_pair_cases k r.1 s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨min_decide_eq_decide (by rw [h1, h2]; constructor <;> omega),
        max_decide_eq_decide (by rw [h1, h2]; constructor <;> omega)⟩
  by_cases hpm : p ≤ 2 ^ k
  · have hrt : ∀ j, ((halfCleanerLayer k).eval v).get (rightPowFun k j) = true := fun j => by
      simp only [(hLR j).2, decide_eq_true_eq]; omega
    exact ⟨isBitonic_bool_of_cut hm _ s p hpm (fun i => by simp [(hLR i).1]),
      isBitonic_const_bool _ true _ (by simpa using hrt),
      fun _ j => by rw [hrt j]; exact Bool.le_true _⟩
  · have hlf : ∀ i, ((halfCleanerLayer k).eval v).get (leftPowFun k i) = false := fun i => by
      simp only [(hLR i).1, decide_eq_false_iff_not, not_le]
      exact (Nat.mod_lt _ hm).trans (Nat.lt_of_not_le hpm)
    exact ⟨isBitonic_const_bool _ false _ (by simpa using hlf),
      isBitonic_bool_of_cut hm _ s (p - 2 ^ k) (by rw [Nat.pow_succ] at hp; omega) (fun j => by
        simp only [List.Vector.get_ofFn, (hLR j).2]; exact decide_iff_decide (by omega)),
      fun i _ => by rw [hlf i]; exact Bool.false_le _⟩
private theorem pow_parallelBitonic_sorted (k : ℕ)
    (ih : ∀ u : List.Vector Bool (2 ^ k), IsBitonic u → ((bitonicMerge k).eval u).toList.SortedLE)
    (w : List.Vector Bool (2 ^ (k + 1)))
    (h1 : IsBitonic (List.Vector.ofFn fun i : Fin (2 ^ k) => w.get (leftPowFun k i)))
    (h2 : IsBitonic (List.Vector.ofFn fun j : Fin (2 ^ k) => w.get (rightPowFun k j)))
    (h3 : ∀ i j : Fin (2 ^ k), w.get (leftPowFun k i) ≤ w.get (rightPowFun k j)) :
    ((halfZip k (bitonicMerge k) (bitonicMerge k)).eval w).toList.SortedLE := by
  set vL := List.Vector.ofFn fun i : Fin (2 ^ k) => w.get (leftPowFun k i)
  set vR := List.Vector.ofFn fun j : Fin (2 ^ k) => w.get (rightPowFun k j)
  apply isVectorSorted_of_pow_halves k
  · simpa [isVectorSorted_iff_forall_le, halfZip, ComparatorNetwork.get_eval_parallelZip_left]
      using (isVectorSorted_iff_forall_le _).mp (ih vL h1)
  · simpa [isVectorSorted_iff_forall_le, halfZip, ComparatorNetwork.get_eval_parallelZip_right]
      using (isVectorSorted_iff_forall_le _).mp (ih vR h2)
  · intro i j; rw [halfZip, ComparatorNetwork.get_eval_parallelZip_left,
      ComparatorNetwork.get_eval_parallelZip_right]
    have hmem : ∀ (u : List.Vector Bool (2 ^ k)) (t : Fin (2 ^ k)),
        ∃ s, u.get s = ((bitonicMerge k).eval u).get t := fun u t =>
      mem_vector_toList_iff_exists_get u _ ((ComparatorNetwork.eval_perm _ u).mem_iff.mp
        (by rw [List.Vector.get_eq_get_toList]; exact List.get_mem _ _))
    rcases hmem vL i with ⟨i₀, hi₀⟩; rcases hmem vR j with ⟨j₀, hj₀⟩
    rw [← hi₀, ← hj₀]; simpa [vL, vR] using h3 i₀ j₀
private theorem bitonicMerge_sorts_bool (k : ℕ) :
    ∀ v : List.Vector Bool (2 ^ k), IsBitonic v → ((bitonicMerge k).eval v).toList.SortedLE := by
  induction k with
  | zero => exact fun v _ => isVectorSorted_of_le_one (by norm_num) v
  | succ k ih =>
    intro v hv
    simp only [bitonicMerge, ComparatorNetwork.eval_append, ComparatorNetwork.eval_ofLayer]
    have hp := halfCleaner_bool_preserves k v hv
    exact pow_parallelBitonic_sorted k ih _ hp.1 hp.2.1 hp.2.2
/-- Batcher's bitonic merge sorts every bitonic vector over any linear order. -/
theorem bitonicMerge_sorts_of_isBitonic {α : Type u} [LinearOrder α] (k : ℕ)
    (v : List.Vector α (2 ^ k)) (hv : IsBitonic v) : ((bitonicMerge k).eval v).toList.SortedLE := by
  by_contra hnot; rcases not_sortedLE_exists_monotone_bool hnot with ⟨f, hf, hbad⟩
  rw [← (bitonicMerge k).eval_map_monotone hf] at hbad
  exact hbad (bitonicMerge_sorts_bool k (v.map f) (hv.map_monotone hf))
private theorem mirrorLayer_bool_preserves (k : ℕ) (v : List.Vector Bool (2 ^ (k + 1)))
    (hsL : IsVectorSorted (List.Vector.ofFn fun i : Fin (2 ^ k) => v.get (leftPowFun k i)))
    (hsR : IsVectorSorted (List.Vector.ofFn fun j : Fin (2 ^ k) => v.get (rightPowFun k j))) :
    IsBitonic (List.Vector.ofFn fun i : Fin (2 ^ k) =>
      ((mirrorLayer k).eval v).get (leftPowFun k i)) ∧
    IsBitonic (List.Vector.ofFn fun j : Fin (2 ^ k) =>
      ((mirrorLayer k).eval v).get (rightPowFun k j)) ∧
    ∀ i j : Fin (2 ^ k), ((mirrorLayer k).eval v).get (leftPowFun k i) ≤
      ((mirrorLayer k).eval v).get (rightPowFun k j) := by
  have hm : 0 < 2 ^ k := Nat.pow_pos (by omega)
  rcases bool_sortedLE_get_decide _ hsL with ⟨a, _, hLa⟩
  rcases bool_sortedLE_get_decide _ hsR with ⟨b, _, hRb⟩
  simp only [List.Vector.get_ofFn] at hLa hRb
  have hL : ∀ r : Fin (2 ^ k), ((mirrorLayer k).eval v).get (leftPowFun k r) =
      (decide (a ≤ r.1) && decide (b ≤ 2 ^ k - 1 - r.1)) := fun r => by
    rw [mirrorLayer_get_eval_lo, hLa r, hRb ⟨2 ^ k - 1 - r.1, by omega⟩]; rfl
  have hR : ∀ j : Fin (2 ^ k), ((mirrorLayer k).eval v).get (rightPowFun k j) =
      (decide (a ≤ 2 ^ k - 1 - j.1) || decide (b ≤ j.1)) := fun j => by
    rw [mirrorLayer_get_eval_hi, hLa ⟨2 ^ k - 1 - j.1, by omega⟩, hRb j]; rfl
  by_cases hab : 2 ^ k ≤ a + b
  · have hlf : ∀ i, ((mirrorLayer k).eval v).get (leftPowFun k i) = false := fun i => by
      simp only [hL, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]; omega
    refine ⟨isBitonic_const_bool _ false _ (by simpa using hlf),
      isBitonic_bool_of_cut hm _ a (a + b - 2 ^ k) (by omega) (fun j => ?_),
      fun i _ => by rw [hlf i]; exact Bool.false_le _⟩
    simp only [List.Vector.get_ofFn, hR]; by_cases hja : j.1 + a < 2 ^ k
    · rw [Nat.mod_eq_of_lt hja]
      simp [show a + b - 2 ^ k ≤ j.1 + a by omega, show a ≤ 2 ^ k - 1 - j.1 by omega]
    · rw [mod_sub_of_le_lt (by omega) (by have := j.isLt; omega)]
      simp only [show ¬ (a ≤ 2 ^ k - 1 - j.1) by omega, decide_false, Bool.false_or]
      exact decide_iff_decide (by omega)
  · have hrt : ∀ j, ((mirrorLayer k).eval v).get (rightPowFun k j) = true := fun j => by
      simp only [hR, Bool.or_eq_true, decide_eq_true_eq]; omega
    refine ⟨isBitonic_bool_of_cut hm _ b (a + b) (by omega) (fun i => ?_),
      isBitonic_const_bool _ true _ (by simpa using hrt),
      fun _ j => by rw [hrt j]; exact Bool.le_true _⟩
    simp only [List.Vector.get_ofFn, hL]; by_cases hib : i.1 + b < 2 ^ k
    · rw [Nat.mod_eq_of_lt hib]
      simp only [show b ≤ 2 ^ k - 1 - i.1 by omega, decide_true, Bool.and_true]
      exact decide_iff_decide (by omega)
    · rw [mod_sub_of_le_lt (by omega) (by have := i.isLt; omega)]
      simp [show ¬ (a + b ≤ i.1 + b - 2 ^ k) by omega, show ¬ (b ≤ 2 ^ k - 1 - i.1) by omega]
private theorem halfZip_preserves_sorted_halves (k : ℕ) (s : ComparatorNetwork (2 ^ k))
    (hs : ∀ u : List.Vector Bool (2 ^ k), (s.eval u).toList.SortedLE)
    (v : List.Vector Bool (2 ^ (k + 1))) :
    IsVectorSorted (List.Vector.ofFn fun i : Fin (2 ^ k) =>
      ((halfZip k s s).eval v).get (leftPowFun k i)) ∧
    IsVectorSorted (List.Vector.ofFn fun j : Fin (2 ^ k) =>
      ((halfZip k s s).eval v).get (rightPowFun k j)) := by
  constructor <;> rw [isVectorSorted_iff_forall_le] <;> intro i j hij
  · simpa [halfZip, ComparatorNetwork.get_eval_parallelZip_left] using
      (isVectorSorted_iff_forall_le _).mp
        (hs (List.Vector.ofFn fun r => v.get (leftPowFun k r))) i j hij
  · simpa [halfZip, ComparatorNetwork.get_eval_parallelZip_right] using
      (isVectorSorted_iff_forall_le _).mp
        (hs (List.Vector.ofFn fun r => v.get (rightPowFun k r))) i j hij
private theorem bitonicSort_sortsBool (k : ℕ) :
    ∀ v : List.Vector Bool (2 ^ k), ((bitonicSort k).eval v).toList.SortedLE := by
  induction k with
  | zero => exact fun v => isVectorSorted_of_le_one (by norm_num) v
  | succ k ih =>
    intro v; simp only [bitonicSort, ComparatorNetwork.eval_append, bitonicTwoWayMerge,
      ComparatorNetwork.eval_ofLayer]
    have hh := halfZip_preserves_sorted_halves k (bitonicSort k) ih v
    have hp := mirrorLayer_bool_preserves k ((halfZip k (bitonicSort k) (bitonicSort k)).eval v)
      hh.1 hh.2
    exact pow_parallelBitonic_sorted k (bitonicMerge_sorts_bool k) _ hp.1 hp.2.1 hp.2.2
/-- Batcher's bitonic mergesort sorts all vectors of length `2 ^ k` over any linear order. -/
theorem bitonicSort_sortsAll (k : ℕ) : SortsAll.{u} (bitonicSort k) :=
  (sortsAll_iff_sortsBool (bitonicSort k)).mpr (bitonicSort_sortsBool k)
/-- Combined depth and universal correctness theorem for Batcher's bitonic mergesort. -/
theorem batcherBitonicMerge_sortsBitonic_logDepth (k : ℕ) :
    (bitonicMerge k).depth = k ∧ (bitonicSort k).depth = k * (k + 1) / 2 ∧
    (∀ {α : Type u} [LinearOrder α] (v : List.Vector α (2 ^ k)),
      IsBitonic v → ((bitonicMerge k).eval v).toList.SortedLE) ∧
    (∀ {α : Type u} [LinearOrder α] (v : List.Vector α (2 ^ k)),
      ((bitonicSort k).eval v).toList.SortedLE) := ⟨depth_bitonicMerge k, depth_bitonicSort k,
  fun v hv => bitonicMerge_sorts_of_isBitonic k v hv, fun v => bitonicSort_sortsAll.{u} k v⟩

/-! ### Batcher's Odd-Even Mergesort -/

private def evenPowFun (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * i.1, by rw [Nat.pow_succ]; omega⟩
private def oddPowFun (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * i.1 + 1, by rw [Nat.pow_succ]; omega⟩
private theorem evenPowFun_strictMono (k : ℕ) : StrictMono (evenPowFun k) :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem oddPowFun_strictMono (k : ℕ) : StrictMono (oddPowFun k) :=
  fun _ _ _ => by change 2 * _ + 1 < 2 * _ + 1; omega
private theorem evenPowFun_ne_oddPowFun (k : ℕ) (i j : Fin (2 ^ k)) :
    evenPowFun k i ≠ oddPowFun k j := fun h => by
  have := congrArg Fin.val h; change 2 * i.1 = 2 * j.1 + 1 at this; omega
/-- Base 2-wire comparator layer `(0, 1)` for odd-even merge. -/
@[expose] def oddEvenBaseLayer : ComparatorLayer (2 ^ 1) :=
  ComparatorLayer.singleton ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
private def oddEvenJoinComp (k : ℕ) (j : Fin (2 ^ (k + 1) - 1)) : Comparator (2 ^ (k + 2)) :=
  ⟨⟨2 * j.1 + 1, by have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩,
   ⟨2 * j.1 + 2, by have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩,
   Fin.lt_def.mpr (by dsimp; omega)⟩
private theorem oddEvenJoinComp_disjoint (k : ℕ) {i j : Fin (2 ^ (k + 1) - 1)} (hij : i ≠ j) :
    (oddEvenJoinComp k i).Disjoint (oddEvenJoinComp k j) := by
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    dsimp [oddEvenJoinComp] at hv <;> omega
/-- Final cleanup layer pairing `(2j + 1, 2j + 2)` in odd-even merge on `2 ^ (k + 2)` wires. -/
def oddEvenJoinLayer (k : ℕ) : ComparatorLayer (2 ^ (k + 2)) :=
  layerOfFin (oddEvenJoinComp k) (fun _ _ h => oddEvenJoinComp_disjoint k h)
/-- Odd-even join layer evaluation at lower index `2 * j + 1`. -/
theorem oddEvenJoinLayer_get_eval_lo {α : Type*} [LinearOrder α] (k : ℕ)
    (j : Fin (2 ^ (k + 1) - 1)) (v : List.Vector α (2 ^ (k + 2))) :
    ((oddEvenJoinLayer k).eval v).get ⟨2 * j.1 + 1, by
      have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩ =
      min (v.get ⟨2 * j.1 + 1, by have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩)
          (v.get ⟨2 * j.1 + 2, by have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩) :=
  (oddEvenJoinLayer k).get_eval_lo_of_mem (c := oddEvenJoinComp k j) (by
    simp [oddEvenJoinLayer, layerOfFin]) v
/-- Odd-even join layer evaluation at upper index `2 * j + 2`. -/
theorem oddEvenJoinLayer_get_eval_hi {α : Type*} [LinearOrder α] (k : ℕ)
    (j : Fin (2 ^ (k + 1) - 1)) (v : List.Vector α (2 ^ (k + 2))) :
    ((oddEvenJoinLayer k).eval v).get ⟨2 * j.1 + 2, by
      have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩ =
      max (v.get ⟨2 * j.1 + 1, by have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩)
          (v.get ⟨2 * j.1 + 2, by have hj := j.isLt; rw [Nat.pow_succ 2 (k + 1)]; omega⟩) :=
  (oddEvenJoinLayer k).get_eval_hi_of_mem (c := oddEvenJoinComp k j) (by
    simp [oddEvenJoinLayer, layerOfFin]) v
/-- Batcher's odd-even merge network on `2 ^ k` wires. -/
def oddEvenMerge : (k : ℕ) → ComparatorNetwork (2 ^ k)
  | 0 => ComparatorNetwork.empty (2 ^ 0)
  | 1 => ComparatorNetwork.ofLayer oddEvenBaseLayer
  | k + 2 =>
    ((oddEvenMerge (k + 1)).parallelZip (evenPowFun (k + 1)) (evenPowFun_strictMono (k + 1))
      (oddPowFun (k + 1)) (oddPowFun_strictMono (k + 1)) (evenPowFun_ne_oddPowFun (k + 1))
      (oddEvenMerge (k + 1))).append (ComparatorNetwork.ofLayer (oddEvenJoinLayer k))
/-- Base case `oddEvenMerge 0`. -/
@[simp] theorem oddEvenMerge_zero :
    oddEvenMerge 0 = ComparatorNetwork.empty (2 ^ 0) := by simp [oddEvenMerge]
/-- Base case `oddEvenMerge 1`. -/
@[simp] theorem oddEvenMerge_one :
    oddEvenMerge 1 = ComparatorNetwork.ofLayer oddEvenBaseLayer := by simp [oddEvenMerge]
/-- Batcher's odd-even mergesort network on `2 ^ k` wires. -/
def oddEvenSort : (k : ℕ) → ComparatorNetwork (2 ^ k)
  | 0 => ComparatorNetwork.empty (2 ^ 0)
  | k + 1 => (halfZip k (oddEvenSort k) (oddEvenSort k)).append (oddEvenMerge (k + 1))
/-- Base case `oddEvenSort 0`. -/
@[simp] theorem oddEvenSort_zero :
    oddEvenSort 0 = ComparatorNetwork.empty (2 ^ 0) := by simp [oddEvenSort]
/-- Evaluation recurrence for `oddEvenSort (k + 1)`. -/
theorem oddEvenSort_eval_succ {α : Type*} [LinearOrder α] (k : ℕ)
    (v : List.Vector α (2 ^ (k + 1))) :
    (oddEvenSort (k + 1)).eval v =
      (oddEvenMerge (k + 1)).eval (List.Vector.ofFn fun r =>
        if h : r.1 < 2 ^ k then ((oddEvenSort k).eval (List.Vector.ofFn fun i =>
          v.get (leftPowFun k i))).get ⟨r.1, h⟩
        else ((oddEvenSort k).eval (List.Vector.ofFn fun j =>
          v.get (rightPowFun k j))).get ⟨r.1 - 2 ^ k, by
            have := Nat.pow_succ 2 k; have := r.isLt; omega⟩) := by
  simp only [oddEvenSort, ComparatorNetwork.eval_append]
  refine congrArg (oddEvenMerge (k + 1)).eval (List.Vector.ext fun r => ?_)
  rw [List.Vector.get_ofFn]; split_ifs with hr
  · conv_lhs => rw [show r = leftPowFun k ⟨r.1, hr⟩ from Fin.ext rfl]
    rw [halfZip, ComparatorNetwork.get_eval_parallelZip_left]
  · have hr' : r.1 - 2 ^ k < 2 ^ k := by have := Nat.pow_succ 2 k; have := r.isLt; omega
    conv_lhs => rw [show r = rightPowFun k ⟨r.1 - 2 ^ k, hr'⟩ from Fin.ext (by simp; omega)]
    rw [halfZip, ComparatorNetwork.get_eval_parallelZip_right]
@[simp] theorem depth_oddEvenMerge : ∀ k : ℕ, (oddEvenMerge k).depth = k
  | 0 | 1 => rfl
  | k + 2 => by simp [oddEvenMerge, ComparatorNetwork.depth_parallelZip, depth_oddEvenMerge (k + 1)]
@[simp] theorem depth_oddEvenSort (k : ℕ) : (oddEvenSort k).depth = k * (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oddEvenSort, ComparatorNetwork.depth_append, depth_halfZip, depth_oddEvenMerge,
      ih, max_self]
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega)]
private theorem bool_count_false_halves (k c₁ c₂ : ℕ) (hc₁ : c₁ ≤ 2 ^ k) (hc₂ : c₂ ≤ 2 ^ k)
    (u : List.Vector Bool (2 ^ (k + 1)))
    (hu₁ : ∀ i : Fin (2 ^ k), u.get (leftPowFun k i) = decide (c₁ ≤ i.1))
    (hu₂ : ∀ i : Fin (2 ^ k), u.get (rightPowFun k i) = decide (c₂ ≤ i.1)) :
    u.toList.count false = c₁ + c₂ := by
  have hsplit : u.toList =
      (List.Vector.ofFn fun i : Fin (2 ^ k) => u.get (leftPowFun k i)).toList ++
      (List.Vector.ofFn fun i : Fin (2 ^ k) => u.get (rightPowFun k i)).toList :=
    List.ext_getElem
      (by simp only [List.length_append, List.Vector.toList_length]; rw [Nat.pow_succ]; omega)
      fun x _ _ => by
        rw [toList_getElem_eq]; by_cases hxk : x < 2 ^ k
        · rw [List.getElem_append_left (by simp [hxk]), toList_getElem_eq, List.Vector.get_ofFn]
          rfl
        · rw [List.getElem_append_right (by simp only [List.Vector.toList_length]; omega),
            toList_getElem_eq, List.Vector.get_ofFn]
          exact congrArg u.get (Fin.ext (by simp [rightPowFun]; omega))
  rw [hsplit, List.count_append, bool_sortedLE_count_false hc₁ _ (by simpa using hu₁),
    bool_sortedLE_count_false hc₂ _ (by simpa using hu₂)]
private lemma oddEvenJoin_not_mem (k : ℕ) {y : Fin (2 ^ (k + 2))}
    (hy : y.1 = 0 ∨ y.1 = 2 ^ (k + 2) - 1) :
    ∀ c ∈ (oddEvenJoinLayer k).comparators, y ≠ c.lo ∧ y ≠ c.hi := by
  have h2k2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  intro c hc; simp only [oddEvenJoinLayer, layerOfFin, List.mem_ofFn] at hc
  rcases hc with ⟨j, rfl⟩; have hj := j.isLt
  exact ⟨fun h => by have := congrArg Fin.val h; dsimp [oddEvenJoinComp] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp [oddEvenJoinComp] at this; omega⟩
private lemma oddEvenJoinComp_hi (k : ℕ) (j : Fin (2 ^ (k + 1) - 1)) :
    (oddEvenJoinComp k j).hi = evenPowFun (k + 1) ⟨j.1 + 1, by have := j.isLt; omega⟩ :=
  Fin.ext (by change 2 * j.1 + 2 = 2 * (j.1 + 1); ring)
private lemma evenPow_right (k : ℕ) (j : Fin (2 ^ k)) :
    evenPowFun (k + 1) (rightPowFun k j) = rightPowFun (k + 1) (evenPowFun k j) :=
  Fin.ext (by change 2 * (2 ^ k + j.1) = 2 ^ (k + 1) + 2 * j.1; rw [Nat.pow_succ]; omega)
private lemma oddPow_right (k : ℕ) (j : Fin (2 ^ k)) :
    oddPowFun (k + 1) (rightPowFun k j) = rightPowFun (k + 1) (oddPowFun k j) :=
  Fin.ext (by change 2 * (2 ^ k + j.1) + 1 = 2 ^ (k + 1) + (2 * j.1 + 1); rw [Nat.pow_succ]; omega)
private theorem oddEvenMerge_sorts_bool_succ : ∀ (k : ℕ) (v : List.Vector Bool (2 ^ (k + 1))),
    IsVectorSorted (List.Vector.ofFn fun i : Fin (2 ^ k) => v.get (leftPowFun k i)) →
    IsVectorSorted (List.Vector.ofFn fun j : Fin (2 ^ k) => v.get (rightPowFun k j)) →
    ((oddEvenMerge (k + 1)).eval v).toList.SortedLE
  | 0, v, _, _ => by
    simp only [oddEvenMerge, ComparatorNetwork.eval_ofLayer, oddEvenBaseLayer,
      ComparatorLayer.eval_singleton]
    rw [← IsVectorSorted, isVectorSorted_iff_forall_le]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd hij (by decide) |
      exact (⟨0, 1, by decide⟩ : Comparator (2 ^ 1)).eval_get_lo_le_hi v
  | k + 1, v, hsL, hsR => by
    rcases bool_sortedLE_get_decide _ hsL with ⟨a, _, hLa⟩
    rcases bool_sortedLE_get_decide _ hsR with ⟨b, _, hRb⟩
    simp only [List.Vector.get_ofFn] at hLa hRb
    set vE := List.Vector.ofFn fun i : Fin (2 ^ (k + 1)) => v.get (evenPowFun (k + 1) i)
    set vO := List.Vector.ofFn fun i : Fin (2 ^ (k + 1)) => v.get (oddPowFun (k + 1) i)
    have hvEL : ∀ i : Fin (2 ^ k), vE.get (leftPowFun k i) = decide ((a + 1) / 2 ≤ i.1) :=
      fun i => by
        have h : v.get (evenPowFun (k + 1) (leftPowFun k i)) = decide (a ≤ 2 * i.1) :=
          hLa (evenPowFun k i)
        simpa [vE, h] using decide_iff_decide (by omega : a ≤ 2 * i.1 ↔ (a + 1) / 2 ≤ i.1)
    have hvER : ∀ j : Fin (2 ^ k), vE.get (rightPowFun k j) = decide ((b + 1) / 2 ≤ j.1) :=
      fun j => by simpa [vE, evenPow_right, hRb (evenPowFun k j)] using
        decide_iff_decide (by change b ≤ 2 * j.1 ↔ (b + 1) / 2 ≤ j.1; omega)
    have hvOL : ∀ i : Fin (2 ^ k), vO.get (leftPowFun k i) = decide (a / 2 ≤ i.1) := fun i => by
      have h : v.get (oddPowFun (k + 1) (leftPowFun k i)) = decide (a ≤ 2 * i.1 + 1) :=
        hLa (oddPowFun k i)
      simpa [vO, h] using decide_iff_decide (by omega : a ≤ 2 * i.1 + 1 ↔ a / 2 ≤ i.1)
    have hvOR : ∀ j : Fin (2 ^ k), vO.get (rightPowFun k j) = decide (b / 2 ≤ j.1) := fun j => by
      simpa [vO, oddPow_right, hRb (oddPowFun k j)] using
        decide_iff_decide (by change b ≤ 2 * j.1 + 1 ↔ b / 2 ≤ j.1; omega)
    rcases bool_sortedLE_get_decide _ (oddEvenMerge_sorts_bool_succ k vE
      (bool_sortedLE_of_decide _ _ (by simpa using hvEL))
      (bool_sortedLE_of_decide _ _ (by simpa using hvER))) with ⟨E, hEl, hEu⟩
    rcases bool_sortedLE_get_decide _ (oddEvenMerge_sorts_bool_succ k vO
      (bool_sortedLE_of_decide _ _ (by simpa using hvOL))
      (bool_sortedLE_of_decide _ _ (by simpa using hvOR))) with ⟨O, hOl, hOu⟩
    have hEc : E = (a + 1) / 2 + (b + 1) / 2 := by
      simpa [(ComparatorNetwork.eval_perm _ vE).count_eq false, bool_count_false_halves k _ _
        (by omega) (by omega) vE hvEL hvER] using (bool_sortedLE_count_false hEl _ hEu).symm
    have hOc : O = a / 2 + b / 2 := by
      simpa [(ComparatorNetwork.eval_perm _ vO).count_eq false, bool_count_false_halves k _ _
        (by omega) (by omega) vO hvOL hvOR] using (bool_sortedLE_count_false hOl _ hOu).symm
    have h2k1 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by omega)
    have h2k2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [oddEvenMerge, ComparatorNetwork.eval_append, ComparatorNetwork.eval_ofLayer]
    set u := ((oddEvenMerge (k + 1)).parallelZip (evenPowFun (k + 1))
      (evenPowFun_strictMono (k + 1)) (oddPowFun (k + 1)) (oddPowFun_strictMono (k + 1))
      (evenPowFun_ne_oddPowFun (k + 1)) (oddEvenMerge (k + 1))).eval v
    have huE : ∀ i, u.get (evenPowFun (k + 1) i) = decide (E ≤ i.1) := fun i => by
      dsimp [u]; rw [ComparatorNetwork.get_eval_parallelZip_left]; exact hEu i
    have huO : ∀ i, u.get (oddPowFun (k + 1) i) = decide (O ≤ i.1) := fun i => by
      dsimp [u]; rw [ComparatorNetwork.get_eval_parallelZip_right]; exact hOu i
    apply bool_sortedLE_of_decide (E + O); intro x
    by_cases hx0 : x.1 = 0
    · rw [(oddEvenJoinLayer k).get_eval_of_forall_ne u (oddEvenJoin_not_mem k (Or.inl hx0)),
        show x = evenPowFun (k + 1) ⟨0, h2k1⟩ from Fin.ext (by simp [evenPowFun, hx0]), huE]
      exact decide_iff_decide (by dsimp [evenPowFun]; omega)
    · by_cases hxlast : x.1 = 2 ^ (k + 2) - 1
      · rw [(oddEvenJoinLayer k).get_eval_of_forall_ne u (oddEvenJoin_not_mem k (Or.inr hxlast)),
          show x = oddPowFun (k + 1) ⟨2 ^ (k + 1) - 1, by omega⟩ from
            Fin.ext (by simp [oddPowFun]; omega), huO]
        exact decide_iff_decide (by dsimp [oddPowFun]; omega)
      · have hx_lt := x.isLt; by_cases hpar : x.1 % 2 = 1
        · let j : Fin (2 ^ (k + 1) - 1) := ⟨(x.1 - 1) / 2, by omega⟩
          rw [show x = (oddEvenJoinComp k j).lo from Fin.ext (by dsimp [oddEvenJoinComp, j]; omega),
            (oddEvenJoinLayer k).get_eval_lo_of_mem (c := oddEvenJoinComp k j)
              (by simp [oddEvenJoinLayer, layerOfFin]), show (oddEvenJoinComp k j).lo =
                oddPowFun (k + 1) ⟨j.1, by have := j.isLt; omega⟩ from rfl,
            oddEvenJoinComp_hi, huO, huE]
          exact min_decide_eq_decide (by dsimp [j, oddPowFun]; omega)
        · let j : Fin (2 ^ (k + 1) - 1) := ⟨(x.1 - 2) / 2, by omega⟩
          rw [show x = (oddEvenJoinComp k j).hi from Fin.ext (by dsimp [oddEvenJoinComp, j]; omega),
            (oddEvenJoinLayer k).get_eval_hi_of_mem (c := oddEvenJoinComp k j)
              (by simp [oddEvenJoinLayer, layerOfFin]), show (oddEvenJoinComp k j).lo =
                oddPowFun (k + 1) ⟨j.1, by have := j.isLt; omega⟩ from rfl,
            oddEvenJoinComp_hi, huO, huE]
          exact max_decide_eq_decide (by dsimp [j, evenPowFun]; omega)
/-- Batcher's odd-even merge sorts every `2 ^ (k + 1)`-vector whose halves are sorted. -/
theorem oddEvenMerge_sorts_of_sorted_halves {α : Type u} [LinearOrder α] (k : ℕ)
    (v : List.Vector α (2 ^ (k + 1)))
    (hsL : IsVectorSorted (List.Vector.ofFn (fun i : Fin (2 ^ k) => v.get (leftPowFun k i))))
    (hsR : IsVectorSorted (List.Vector.ofFn (fun j : Fin (2 ^ k) => v.get (rightPowFun k j)))) :
    ((oddEvenMerge (k + 1)).eval v).toList.SortedLE := by
  by_contra hnot; rcases not_sortedLE_exists_monotone_bool hnot with ⟨f, hf, hbad⟩
  rw [← (oddEvenMerge (k + 1)).eval_map_monotone hf] at hbad; apply hbad
  apply oddEvenMerge_sorts_bool_succ k (v.map f) <;> rw [isVectorSorted_iff_forall_le] at hsL hsR ⊢
  · exact fun r₁ r₂ hr => by simpa using hf (by simpa using hsL r₁ r₂ hr)
  · exact fun r₁ r₂ hr => by simpa using hf (by simpa using hsR r₁ r₂ hr)
private theorem oddEvenSort_sortsBool (k : ℕ) :
    ∀ v : List.Vector Bool (2 ^ k), ((oddEvenSort k).eval v).toList.SortedLE := by
  induction k with
  | zero => exact fun v => isVectorSorted_of_le_one (by norm_num) v
  | succ k ih =>
    intro v; simp only [oddEvenSort, ComparatorNetwork.eval_append]
    have hh := halfZip_preserves_sorted_halves k (oddEvenSort k) ih v
    exact oddEvenMerge_sorts_bool_succ k _ hh.1 hh.2
/-- Batcher's odd-even mergesort sorts all vectors of length `2 ^ k` over any linear order. -/
theorem oddEvenSort_sortsAll (k : ℕ) : SortsAll.{u} (oddEvenSort k) :=
  (sortsAll_iff_sortsBool (oddEvenSort k)).mpr (oddEvenSort_sortsBool k)
/-- Combined depth and universal correctness theorem for Batcher's odd-even mergesort. -/
theorem batcherOddEvenMerge_sorts_logDepth (k : ℕ) :
    (oddEvenMerge k).depth = k ∧ (oddEvenSort k).depth = k * (k + 1) / 2 ∧
    (∀ {α : Type u} [LinearOrder α] (v : List.Vector α (2 ^ (k + 1))),
      IsVectorSorted (List.Vector.ofFn (fun i : Fin (2 ^ k) => v.get (leftPowFun k i))) →
      IsVectorSorted (List.Vector.ofFn (fun j : Fin (2 ^ k) => v.get (rightPowFun k j))) →
      ((oddEvenMerge (k + 1)).eval v).toList.SortedLE) ∧
    (∀ {α : Type u} [LinearOrder α] (v : List.Vector α (2 ^ k)),
      ((oddEvenSort k).eval v).toList.SortedLE) :=
  ⟨depth_oddEvenMerge k, depth_oddEvenSort k, fun v => oddEvenMerge_sorts_of_sorted_halves k v,
   fun v => oddEvenSort_sortsAll.{u} k v⟩
/-! ### Non-Degenerate Positive and Negative Witnesses -/
/-- Concrete 4-element natural-number test vector `[4, 1, 3, 2]`. -/
private def exampleSortVec4 : List.Vector ℕ 4 := ⟨[4, 1, 3, 2], rfl⟩
/-- Concrete 8-element natural-number test vector `[7, 2, 8, 1, 5, 4, 6, 3]`. -/
private def exampleSortVec8 : List.Vector ℕ 8 := ⟨[7, 2, 8, 1, 5, 4, 6, 3], rfl⟩
/-- Concrete 8-element bitonic test vector `[7, 4, 3, 1, 2, 5, 8, 9]`. -/
private def exampleBitonicVec8 : List.Vector ℕ 8 := ⟨[7, 4, 3, 1, 2, 5, 8, 9], rfl⟩
/-- Partial 3-wire comparator network failing to sort `[true, true, false]`. -/
private def partialThreeWireNet : ComparatorNetwork 3 :=
  (ComparatorNetwork.ofLayer (ComparatorLayer.singleton ⟨0, 1, by decide⟩)).append
    (ComparatorNetwork.ofLayer (ComparatorLayer.singleton ⟨1, 2, by decide⟩))
/-- Non-bitonic 4-element Boolean counterexample `[true, false, true, false]`. -/
private def nonBitonicVec4 : List.Vector Bool 4 := ⟨[true, false, true, false], rfl⟩
private theorem witness_sort_helper {n : ℕ} (net : ComparatorNetwork n) (d : ℕ)
    (v : List.Vector ℕ n) (target : List ℕ) (hd : net.depth = d) (hs : SortsAll.{0} net)
    (ht : target.length = n := by rfl)
    (hp : target.Perm v.toList := by decide) (hts : target.SortedLE := by decide) :
    net.depth = d ∧ net.eval v = ⟨target, ht⟩ ∧ (net.eval v).toList.SortedLE :=
  ⟨hd, Subtype.ext (((net.eval_perm v).trans hp.symm).eq_of_sortedLE (hs v) hts), hs v⟩
private theorem witness_bitonicSort_4 : (bitonicSort 2).depth = 3 ∧
    (bitonicSort 2).eval exampleSortVec4 = ⟨[1, 2, 3, 4], rfl⟩ ∧
    ((bitonicSort 2).eval exampleSortVec4).toList.SortedLE :=
  witness_sort_helper _ 3 _ [1, 2, 3, 4] (depth_bitonicSort 2) (bitonicSort_sortsAll.{0} 2)
private theorem witness_oddEvenSort_4 : (oddEvenSort 2).depth = 3 ∧
    (oddEvenSort 2).eval exampleSortVec4 = ⟨[1, 2, 3, 4], rfl⟩ ∧
    ((oddEvenSort 2).eval exampleSortVec4).toList.SortedLE :=
  witness_sort_helper _ 3 _ [1, 2, 3, 4] (depth_oddEvenSort 2) (oddEvenSort_sortsAll.{0} 2)
private theorem witness_bitonicSort_8 : (bitonicSort 3).depth = 6 ∧
    (bitonicSort 3).eval exampleSortVec8 = ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩ ∧
    ((bitonicSort 3).eval exampleSortVec8).toList.SortedLE :=
  witness_sort_helper _ 6 _ [1, 2, 3, 4, 5, 6, 7, 8]
    (depth_bitonicSort 3) (bitonicSort_sortsAll.{0} 3)
private theorem witness_oddEvenSort_8 : (oddEvenSort 3).depth = 6 ∧
    (oddEvenSort 3).eval exampleSortVec8 = ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩ ∧
    ((oddEvenSort 3).eval exampleSortVec8).toList.SortedLE :=
  witness_sort_helper _ 6 _ [1, 2, 3, 4, 5, 6, 7, 8]
    (depth_oddEvenSort 3) (oddEvenSort_sortsAll.{0} 3)
private theorem witness_bitonicMerge_8 : (bitonicMerge 3).depth = 3 ∧ IsBitonic exampleBitonicVec8 ∧
    ((bitonicMerge 3).eval exampleBitonicVec8).toList.SortedLE :=
  have hb : IsBitonic exampleBitonicVec8 := ⟨[1, 2, 5, 8, 9], [7, 4, 3],
    by change ([7, 4, 3] ++ [1, 2, 5, 8, 9]).IsRotated _; exact List.isRotated_append,
    by decide, by decide⟩
  ⟨depth_bitonicMerge 3, hb, bitonicMerge_sorts_of_isBitonic 3 exampleBitonicVec8 hb⟩
private theorem witness_nonSorting_threeWire_bool :
    ¬ (partialThreeWireNet.eval ⟨[true, true, false], rfl⟩).toList.SortedLE ∧
    ¬ SortsAll.{0} partialThreeWireNet :=
  have h : ¬ (partialThreeWireNet.eval ⟨[true, true, false], rfl⟩).toList.SortedLE := by
    rw [show (partialThreeWireNet.eval ⟨[true, true, false], rfl⟩).toList =
      [true, false, true] from rfl]; decide
  ⟨h, fun hs => h (hs _)⟩
private theorem witness_nonBitonic_4_counterexample :
    ¬ IsBitonic nonBitonicVec4 ∧ ¬ ((bitonicMerge 2).eval nonBitonicVec4).toList.SortedLE := by
  have hnb : ¬ IsBitonic nonBitonicVec4 := fun hb => by
    rcases isBitonic_bool_exists_cut (by decide) nonBitonicVec4 hb with ⟨s, p, _, hc⟩
    have h0 := decide_eq_true_eq.mp (hc 0).symm; have h1 := decide_eq_false_iff_not.mp (hc 1).symm
    have h2 := decide_eq_true_eq.mp (hc 2).symm; have h3 := decide_eq_false_iff_not.mp (hc 3).symm
    omega
  refine ⟨hnb, fun hs => ?_⟩
  have h12 := (isVectorSorted_iff_forall_le _).mp hs 1 2 (by decide)
  have h1 : ((bitonicMerge 2).eval nonBitonicVec4).get 1 = true := by
    rw [show (1 : Fin 4) = leftPowFun 1 1 from rfl, (bitonicMerge_eval_succ 1 _).1 1,
      show (1 : Fin 2) = rightPowFun 0 0 from rfl, (bitonicMerge_eval_succ 0 _).2 0]
    simp only [Nat.pow_zero, bitonicMerge_zero, Nat.reduceAdd, Nat.reducePow,
      ComparatorNetwork.eval_empty, Fin.isValue, List.Vector.get_zero, List.Vector.head_ofFn]
    decide
  have h2 : ((bitonicMerge 2).eval nonBitonicVec4).get 2 = false := by
    rw [show (2 : Fin 4) = rightPowFun 1 0 from rfl, (bitonicMerge_eval_succ 1 _).2 0,
      show (0 : Fin 2) = leftPowFun 0 0 from rfl, (bitonicMerge_eval_succ 0 _).1 0]
    simp only [Nat.pow_zero, bitonicMerge_zero, Nat.reduceAdd, Nat.reducePow,
      ComparatorNetwork.eval_empty, Fin.isValue, List.Vector.get_zero, List.Vector.head_ofFn]
    decide
  rw [h1, h2] at h12; exact absurd h12 (by decide)

end PaperLib.Data.BitonicLyndonMahonian

end
