module

public import PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import Mathlib.Order.Atoms

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases

/-!
# Additive Subhypergroups, Subhyperrings, Hyperideals, Radicals, and Transfers

Subhyperstructure and hyperideal theory for commutative Krasner $(m, n)$-hyperrings ($m, n \ge 2$):
1. Additive binary bridge (`pairSum`, `pairSumSet`, `pairSumList`) and `mul₂`-distributivity.
2. Additive subhypergroups (`NaryAddSubhypergroup`), induced hypergroup, complete lattice, `span`.
3. Unital subhyperrings (`NarySubhyperring`) and induced `CommKrasnerNaryHyperring` structure.
4. Hyperideals (`NaryHyperideal`), principal/maximal/prime/primary hyperideals, radicals, domains.
5. Arity-lift transfers (`NaryKrasner`, `KrasnerNaryBinary`), direct products, and witnesses.

## Main declarations

- `CanonicalNaryHypergroup.pairSum`, `CanonicalNaryHypergroup.pairSumSet`,
  `CanonicalNaryHypergroup.pairSumList`, `CanonicalNaryHypergroup.pairSum_assoc`,
  `CanonicalNaryHypergroup.haddN_eq_pairSumList`.
- `NaryAddSubhypergroup`, `NaryAddSubhypergroup.instCanonicalNaryHypergroup`,
  `NaryAddSubhypergroup.mkCompleteLattice`, `NaryAddSubhypergroup.instCompleteLattice`.
- `NarySubhyperring`, `NarySubhyperring.instCommKrasnerNaryHyperring`.
- `NaryHyperideal`, `NaryHyperideal.instCompleteLattice`, `NaryHyperideal.spanSingleton`,
  `NaryHyperideal.IsInvertible`, `NaryHyperideal.IsMaximal`, `NaryHyperideal.IsPrime`,
  `NaryHyperideal.radical`, `NaryHyperideal.nilradical`, `NaryHyperideal.IsPrimary`,
  `NaryHyperideal.IsHyperintegralDomain`.
- `NaryKrasner.hyperidealOrderIso`, `KrasnerNaryBinary.hyperidealOrderIso`,
  `NaryHyperideal.prod`, `NaryHyperideal.exists_eq_prod`, `NaryHyperideal.nilradical_prod`.

## References

- R. Ameri, M. Norouzi, *Eur. J. Combin.* **34** (2013), 379–390 (`10.1016/j.ejc.2012.08.002`).
- S. Mirvakili, B. Davvaz, *Eur. J. Combin.* **31** (2010), 790–802 (`10.1016/j.ejc.2009.07.006`).
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific (2012) (`10.1142/8593`).
-/

public section

namespace PaperLib.KrasnerNaryHyperring

open NaryHyperop

/-! ### Section 1: Additive Binary Bridge (`CanonicalNaryHypergroup.pairSum`) -/

namespace CanonicalNaryHypergroup
variable {m : ℕ} {H : Type*} [Zero H] [Neg H] [CanonicalNaryHypergroup m H]

private lemma pairTuple_swap {α : Type*} (hm : 2 ≤ m) (a b c : α) :
    pairTuple (k := m) a b c ∘ Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ =
      pairTuple (k := m) b a c := by
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  ext i; simp only [Function.comp_apply, pairTuple_apply]
  by_cases hi0 : i = i₀
  · subst hi0; simp [Equiv.swap_apply_left, i₀]
  · by_cases hi1 : i = i₁
    · subst hi1; simp [Equiv.swap_apply_right, i₁]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      simp [show i.1 ≠ 0 from fun h ↦ hi0 (Fin.ext h), show i.1 ≠ 1 from fun h ↦ hi1 (Fin.ext h)]

/-- Binary hypersum `pairSum a b = haddN (pairTuple a b 0)` induced by `haddN`. -/
@[expose] def pairSum (a b : H) : Set H := HyperAddN.haddN (pairTuple (k := m) a b (0 : H))
lemma pairSum_def (a b : H) :
    pairSum a b = HyperAddN.haddN (pairTuple (k := m) a b (0 : H)) := rfl
@[simp, grind =] lemma mem_pairSum_iff {a b z : H} :
    z ∈ pairSum a b ↔ z ∈ HyperAddN.haddN (pairTuple (k := m) a b (0 : H)) := Iff.rfl
theorem pairSum_nonempty (a b : H) : (pairSum a b).Nonempty := haddN_nonempty _
theorem pairSum_comm (a b : H) : pairSum a b = pairSum b a := by
  rw [pairSum_def, pairSum_def, ← pairTuple_swap (two_le (m := m) (H := H)) a b 0, haddN_comm]
@[simp, grind =] theorem pairSum_zero (a : H) : pairSum a 0 = {a} := by
  rw [pairSum_def, show pairTuple (k := m) a (0 : H) 0 = repPrefix (k := m) 1 a 0 from by
    ext i; simp only [pairTuple_apply, repPrefix_apply]
    split_ifs <;> first | rfl | omega, haddN_zero]
@[simp, grind =] theorem zero_pairSum (a : H) : pairSum 0 a = {a} := by
  rw [pairSum_comm, pairSum_zero]
@[grind =] theorem zero_mem_pairSum_iff {a b : H} : (0 : H) ∈ pairSum a b ↔ b = -a :=
  zero_mem_pairTuple_iff
@[simp, grind =] theorem image_neg_pairSum (a b : H) :
    (- ·) '' pairSum a b = pairSum (-a) (-b) := by
  rw [pairSum_def, image_neg_haddN, pairSum_def]
  congr 1; ext i; simp only [pairTuple_apply]; split_ifs <;> simp [neg_zero]

/-- Reversibility of `pairSum`: `z ∈ pairSum a b → a ∈ pairSum z (-b) ∧ b ∈ pairSum (-a) z`. -/
theorem mem_pairSum_rev {a b z : H} (hz : z ∈ pairSum a b) :
    a ∈ pairSum z (-b) ∧ b ∈ pairSum (-a) z := by
  have hm := two_le (m := m) (H := H); refine ⟨?_, ?_⟩
  · have hrev := mem_haddN_rev hz ⟨0, by omega⟩
    rwa [show pairTuple (k := m) a b (0 : H) ⟨0, by omega⟩ = a from rfl,
      show Function.update (fun j : Fin m ↦ -pairTuple (k := m) a b (0 : H) j) ⟨0, by omega⟩ z =
        pairTuple (k := m) z (-b) 0 from by
          ext j; simp only [Function.update_apply, pairTuple_apply, Fin.ext_iff]
          split_ifs <;> simp [neg_zero]] at hrev
  · have hrev := mem_haddN_rev hz ⟨1, by omega⟩
    rwa [show pairTuple (k := m) a b (0 : H) ⟨1, by omega⟩ = b by simp,
      show Function.update (fun j : Fin m ↦ -pairTuple (k := m) a b (0 : H) j) ⟨1, by omega⟩ z =
        pairTuple (k := m) (-a) z 0 from by
          ext j; simp only [Function.update_apply, pairTuple_apply, Fin.ext_iff]
          split_ifs <;> first | simp [neg_zero] | exfalso; omega] at hrev

/-- Associativity of the induced binary hypersum `pairSum`. -/
theorem pairSum_assoc (a b c : H) :
    Hyperop.hopRight pairSum (pairSum a b) c = Hyperop.hopLeft pairSum a (pairSum b c) := by
  have hm := two_le (m := m) (H := H)
  let y : Fin (m + m - 1) → H := fun k ↦
    if k.1 = 0 then a else if k.1 = 1 then b else if k.1 = m then c else 0
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hin0 : innerSlice hm i₀ y = pairTuple (k := m) a b 0 := by
    ext t; have := t.isLt; simp only [innerSlice_apply, pairTuple_apply, y, i₀]
    split_ifs <;> first | rfl | exfalso; omega
  have hout0 : ∀ z : H, outerSlice hm i₀ y z = pairTuple (k := m) z c 0 := fun z ↦ by
    ext s; have := s.isLt; simp only [outerSlice_apply, pairTuple_apply, y, i₀]
    split_ifs <;> first | rfl | exfalso; omega
  have hin1 : innerSlice hm i₁ y ∘ Equiv.swap i₁ ilast = pairTuple (k := m) b c 0 := by
    ext t; have := t.isLt; have hi1 : i₁.1 = 1 := rfl; have hilast : ilast.1 = m - 1 := rfl
    simp only [Function.comp_apply, innerSlice_apply, pairTuple_apply, Equiv.swap_apply_def, y]
    by_cases ht1 : t = i₁
    · simp [ht1, hi1, hilast, show m ≠ 0 by omega, show m ≠ 1 by omega,
        show 1 + (m - 1) = m by omega]
    · by_cases htl : t = ilast
      · have hne : ilast ≠ i₁ := fun h ↦ ht1 (htl.trans h)
        have hne1 : m - 1 ≠ 1 := fun h ↦ hne (Fin.ext (by simp [hilast, hi1, h]))
        simp [htl, hne, hi1, hilast, show 1 + 1 ≠ m by omega, hne1, show m - 1 ≠ 0 by omega]
      · have hne1 : t.1 ≠ 1 := fun h ↦ ht1 (Fin.ext (by simp [hi1, h]))
        by_cases ht0 : t.1 = 0
        · simp [ht1, htl, hi1, ht0]
        · simp [ht1, htl, hi1, ht0, hne1, show 1 + t.1 ≠ m by omega]
  have hout1 : ∀ z : H, outerSlice hm i₁ y z = pairTuple (k := m) a z 0 := fun z ↦ by
    ext s; have := s.isLt; simp only [outerSlice_apply, pairTuple_apply, y, i₁]
    split_ifs <;> first | rfl | exfalso; omega
  have hin1' : HyperAddN.haddN (innerSlice hm i₁ y) = pairSum b c := by
    rw [pairSum_def, ← hin1, haddN_comm]
  ext w; have hw := eq_iff_iff.mp (congrArg (w ∈ ·) (haddN_assoc (m := m) (H := H) i₀ i₁ y))
  simp only [mem_haddNAt_iff, hin0, hout0, hin1', hout1] at hw
  simpa only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, pairSum_def] using hw

@[simp] lemma hopLeft_zero (B : Set H) : Hyperop.hopLeft pairSum 0 B = B := by ext z; simp
@[simp] lemma hopRight_zero (A : Set H) : Hyperop.hopRight pairSum A 0 = A := by ext z; simp

/-- Setwise binary hypersum `pairSumSet A B = Hyperop.hopSet pairSum A B`. -/
@[expose] def pairSumSet (A B : Set H) : Set H := Hyperop.hopSet pairSum A B
lemma pairSumSet_def (A B : Set H) : pairSumSet A B = Hyperop.hopSet pairSum A B := rfl
@[grind =] lemma mem_pairSumSet_iff {A B : Set H} {z : H} :
    z ∈ pairSumSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ pairSum a b := Hyperop.mem_hopSet_iff
@[simp] lemma pairSumSet_empty_left (B : Set H) : pairSumSet ∅ B = ∅ :=
  Hyperop.hopSet_empty_left pairSum B
@[simp] lemma pairSumSet_empty_right (A : Set H) : pairSumSet A ∅ = ∅ :=
  Hyperop.hopSet_empty_right pairSum A
@[simp] lemma pairSumSet_singleton_left (x : H) (B : Set H) :
    pairSumSet {x} B = Hyperop.hopLeft pairSum x B := Hyperop.hopSet_singleton_left pairSum x B
@[simp] lemma pairSumSet_singleton_right (A : Set H) (y : H) :
    pairSumSet A {y} = Hyperop.hopRight pairSum A y := Hyperop.hopSet_singleton_right pairSum A y
lemma pairSumSet_singleton_singleton (x y : H) : pairSumSet {x} {y} = pairSum x y :=
  Hyperop.hopSet_singleton_singleton pairSum x y
lemma pairSumSet_mono {A₁ A₂ B₁ B₂ : Set H} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    pairSumSet A₁ B₁ ⊆ pairSumSet A₂ B₂ := Hyperop.hopSet_mono hA hB
lemma pairSumSet_zero_left (B : Set H) : pairSumSet {0} B = B := by ext z; simp
lemma pairSumSet_zero_right (A : Set H) : pairSumSet A {0} = A := by ext z; simp
theorem pairSumSet_comm (A B : Set H) : pairSumSet A B = pairSumSet B A :=
  Hyperop.IsComm.hopSet_comm pairSum_comm A B
theorem pairSumSet_assoc (A B C : Set H) :
    pairSumSet (pairSumSet A B) C = pairSumSet A (pairSumSet B C) :=
  Hyperop.IsAssoc.hopSet_assoc pairSum_assoc A B C
theorem pairSumSet_hadd_comm (A B C D : Set H) : pairSumSet (pairSumSet A B) (pairSumSet C D) =
    pairSumSet (pairSumSet A C) (pairSumSet B D) := by
  rw [pairSumSet_assoc, ← pairSumSet_assoc B, pairSumSet_comm B C, pairSumSet_assoc,
    ← pairSumSet_assoc]
theorem image_neg_pairSumSet (A B : Set H) :
    (- ·) '' pairSumSet A B = pairSumSet ((- ·) '' A) ((- ·) '' B) := by
  ext w; simp only [Set.mem_image, mem_pairSumSet_iff]; constructor
  · rintro ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩
    exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, image_neg_pairSum a b ▸ ⟨z, hzab, rfl⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hw⟩
    rw [← image_neg_pairSum a b] at hw; rcases hw with ⟨z, hzab, rfl⟩
    exact ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩

/-- Finite-list binary hypersum `pairSumList l = Hyperop.hopList pairSum 0 l`. -/
@[expose] def pairSumList (l : List H) : Set H := Hyperop.hopList pairSum 0 l
lemma pairSumList_def (l : List H) : pairSumList l = Hyperop.hopList pairSum 0 l := rfl
@[simp, grind =] lemma pairSumList_nil : pairSumList ([] : List H) = {0} := rfl
@[simp, grind =] lemma pairSumList_singleton (x : H) : pairSumList [x] = {x} := rfl
@[simp, grind =] lemma pairSumList_cons_cons (x y : H) (xs : List H) :
    pairSumList (x :: y :: xs) = Hyperop.hopLeft pairSum x (pairSumList (y :: xs)) := rfl
theorem pairSumList_cons (x : H) (xs : List H) :
    pairSumList (x :: xs) = Hyperop.hopLeft pairSum x (pairSumList xs) :=
  Hyperop.hopList_cons_of_right_id pairSum_zero x xs
theorem pairSumList_append (l₁ l₂ : List H) :
    pairSumList (l₁ ++ l₂) = pairSumSet (pairSumList l₁) (pairSumList l₂) :=
  match l₁ with
  | [] => by simp
  | x :: xs => by rw [List.cons_append, pairSumList_cons, pairSumList_cons, pairSumList_append xs,
      ← pairSumSet_singleton_left, ← pairSumSet_singleton_left, pairSumSet_assoc]
theorem image_neg_pairSumList (l : List H) : (- ·) '' pairSumList l = pairSumList (l.map (- ·)) :=
  match l with
  | [] => by simp [neg_zero]
  | [_] => by simp
  | x :: y :: xs => by rw [pairSumList_cons_cons, ← pairSumSet_singleton_left, image_neg_pairSumSet,
      Set.image_singleton, image_neg_pairSumList (y :: xs)]; simp [List.map_cons]

private lemma pairSumList_replicate_zero (r : ℕ) :
    pairSumList (List.replicate r (0 : H)) = {0} := by
  induction r with | zero => rfl | succ r ih => rw [List.replicate_succ, pairSumList_cons, ih]; simp

private lemma pairSumList_ofFn_zero_tail {r : ℕ} (hr : r ≤ m) (f : Fin m → H)
    (hf : ∀ i : Fin m, r ≤ i.1 → f i = 0) :
    pairSumList (List.ofFn f) = pairSumList ((List.ofFn f).take r) := by
  have hof : List.ofFn f = (List.ofFn f).take r ++ List.replicate (m - r) 0 :=
    List.ext_getElem (by simp; omega) fun i h1 _ ↦ by
      rw [List.getElem_ofFn]; by_cases hir : i < r
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact hf ⟨i, by simp only [List.length_ofFn] at h1; exact h1⟩ (Nat.not_lt.mp hir)
  conv_lhs => rw [hof, pairSumList_append, pairSumList_replicate_zero, pairSumSet_zero_right]

/-- Exact decomposition of $m$-ary hyperaddition into finite-list binary hypersums. -/
theorem haddN_eq_pairSumList (x : Fin m → H) : HyperAddN.haddN x = pairSumList (List.ofFn x) := by
  have hm := two_le (m := m) (H := H)
  suffices h : ∀ (k : ℕ) (_hk : k ≤ m) (z : Fin m → H),
      (∀ i : Fin m, k ≤ i.1 → z i = 0) → HyperAddN.haddN z = pairSumList (List.ofFn z) from
    h m (le_refl m) x (fun i hi ↦ absurd i.isLt (Nat.not_lt.mpr hi))
  intro k; induction k with
  | zero =>
    intro _ z hz; obtain rfl : z = fun _ ↦ 0 := funext fun i ↦ hz i (Nat.zero_le _)
    rw [pairSumList_ofFn_zero_tail (r := 0) (Nat.zero_le m) _ fun _ _ ↦ rfl, List.take_zero,
      pairSumList_nil]
    conv_lhs => rw [show (fun _ : Fin m ↦ (0 : H)) = repPrefix (k := m) 1 (0 : H) 0 from by
      ext i; simp [repPrefix_apply], haddN_zero]
  | succ k ih =>
    intro hk z hz; let z' : Fin m → H := fun i ↦ if i.1 < k then z i else 0
    have hz' : ∀ i : Fin m, k ≤ i.1 → z' i = 0 := fun i hi ↦ by simp [z', Nat.not_lt.mpr hi]
    have ihz' := ih (Nat.le_of_lt hk) z' hz'
    by_cases hk0 : k = 0
    · subst hk0
      have htake1 : (List.ofFn z).take 1 = [z ⟨0, by omega⟩] :=
        List.ext_getElem (by simp; omega) fun i h1 _ ↦ by
          obtain rfl : i = 0 := by simp at h1; omega
          simp [List.getElem_take, List.getElem_ofFn]
      rw [pairSumList_ofFn_zero_tail (r := 1) (by omega) z hz, htake1, pairSumList_singleton]
      conv_lhs => rw [show z = repPrefix (k := m) 1 (z ⟨0, by omega⟩) 0 from by
        ext i; by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp [repPrefix_apply]
        · simp [repPrefix_apply, hi0, hz i (by omega)], haddN_zero]
    · let y : Fin (m + m - 1) → H := fun s ↦
        if hsm : s.1 < m then z' ⟨s.1, hsm⟩ else if s.1 = m then z ⟨k, hk⟩ else 0
      let i₀ : Fin m := ⟨0, by omega⟩; let ik : Fin m := ⟨k, hk⟩
      have hin0 : innerSlice hm i₀ y = z' := by ext t; simp [innerSlice_apply, y, i₀, t.isLt]
      have hout0 : ∀ w : H, outerSlice hm i₀ y w = pairTuple (k := m) w (z ik) 0 := fun w ↦ by
        ext s; have := s.isLt; simp only [outerSlice_apply, pairTuple_apply, y, i₀, ik]
        split_ifs <;> first | rfl | exfalso; omega
      have hinK : innerSlice hm ik y =
          Function.update (fun _ : Fin m ↦ (0 : H)) ⟨m - k, by omega⟩ (z ik) := by
        ext t; have := t.isLt
        simp only [innerSlice_apply, Function.update_apply, Fin.ext_iff, y, ik]
        change (if h : k + t.1 < m then z' ⟨k + t.1, h⟩ else if k + t.1 = m then z ik else 0) =
          if t.1 = m - k then z ik else 0
        split_ifs with h1
        · exfalso; omega
        · exact hz' ⟨k + t.1, h1⟩ (by change k ≤ k + t.1; omega)
        · rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      have houtK : outerSlice hm ik y (z ik) = z := by
        ext s; have := s.isLt; by_cases hslt : s.1 < ik.1
        · simp [outerSlice_apply, y, hslt, z', show s.1 < k from hslt]
        · by_cases hseq : s.1 = ik.1
          · obtain rfl := Fin.ext hseq; simp [outerSlice_apply]
          · have hgt : k + 1 ≤ s.1 := by change ¬ s.1 < k at hslt; change s.1 ≠ k at hseq; omega
            simp [outerSlice_apply, y, hslt, hseq, show ¬ (s.1 + m - 1 < m) by omega,
              show s.1 + m - 1 ≠ m by omega, hz s hgt]
      have hset : HyperAddN.haddN z = pairSumSet (HyperAddN.haddN z') {z ik} := by
        ext w; have hw := eq_iff_iff.mp (congrArg (w ∈ ·) (haddN_assoc (m := m) (H := H) i₀ ik y))
        simp only [mem_haddNAt_iff, hin0, hinK, haddN_update_zero, Set.mem_singleton_iff,
          exists_eq_left, houtK] at hw
        simpa only [pairSumSet_singleton_right, Hyperop.mem_hopRight_iff, hout0, pairSum_def] using
          hw.symm
      have htake : (List.ofFn z).take (k + 1) = (List.ofFn z').take k ++ [z ik] :=
        List.ext_getElem (by simp; omega) fun i h1 _ ↦ by
          simp only [List.length_take, List.length_ofFn] at h1; by_cases hik : i < k
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take,
              List.getElem_ofFn, List.getElem_ofFn]; simp [z', hik]
          · rw [List.getElem_take, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            simp [show i = k by omega, show ((List.ofFn z').take k).length = k by simp; omega, ik]
      rw [hset, ihz', pairSumList_ofFn_zero_tail hk z hz,
        pairSumList_ofFn_zero_tail (Nat.le_of_lt hk) z' hz', htake, pairSumList_append]; simp

private lemma zero_mem_haddN_zero : (0 : H) ∈ HyperAddN.haddN (fun _ : Fin m ↦ (0 : H)) := by
  rw [show (fun _ : Fin m ↦ (0 : H)) = repPrefix (k := m) 1 0 0 from
    funext fun i ↦ by simp [repPrefix_apply], haddN_zero]; rfl

end CanonicalNaryHypergroup

namespace CommKrasnerNaryHyperring
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

theorem mul₂_pairSum (r a b : H) : mul₂ r '' CanonicalNaryHypergroup.pairSum a b =
    CanonicalNaryHypergroup.pairSum (mul₂ r a) (mul₂ r b) := by
  rw [CanonicalNaryHypergroup.pairSum_def, mul₂_haddN, CanonicalNaryHypergroup.pairSum_def]
  congr 1; ext k; simp only [pairTuple_apply]; split_ifs <;> simp
theorem pairSum_mul₂ (a b r : H) : (fun u ↦ mul₂ u r) '' CanonicalNaryHypergroup.pairSum a b =
    CanonicalNaryHypergroup.pairSum (mul₂ a r) (mul₂ b r) := by
  simp only [mul₂_comm _ r]; exact mul₂_pairSum r a b
theorem isDistributive_pairSum :
    Hyperop.IsDistributive (CanonicalNaryHypergroup.pairSum (m := m) (H := H)) mul₂ :=
  Hyperop.isDistributive_iff.mpr ⟨mul₂_pairSum, fun a b r ↦ pairSum_mul₂ a b r⟩
theorem mul₂_pairSumSet (r : H) (A B : Set H) :
    mul₂ r '' CanonicalNaryHypergroup.pairSumSet A B =
      CanonicalNaryHypergroup.pairSumSet (mul₂ r '' A) (mul₂ r '' B) :=
  isDistributive_pairSum.image_mul_left_hopSet r A B
theorem pairSumSet_mul₂ (A B : Set H) (r : H) :
    (fun u ↦ mul₂ u r) '' CanonicalNaryHypergroup.pairSumSet A B =
      CanonicalNaryHypergroup.pairSumSet ((fun u ↦ mul₂ u r) '' A) ((fun u ↦ mul₂ u r) '' B) :=
  isDistributive_pairSum.image_mul_right_hopSet A B r
theorem mul₂_pairSumList (r : H) (l : List H) :
    mul₂ r '' CanonicalNaryHypergroup.pairSumList l =
      CanonicalNaryHypergroup.pairSumList (l.map (mul₂ r)) :=
  isDistributive_pairSum.image_mul_left_hopList mul₂_zero r l
theorem pairSumList_mul₂ (l : List H) (r : H) :
    (fun u ↦ mul₂ u r) '' CanonicalNaryHypergroup.pairSumList l =
      CanonicalNaryHypergroup.pairSumList (l.map (fun u ↦ mul₂ u r)) :=
  isDistributive_pairSum.image_mul_right_hopList zero_mul₂ l r
theorem mul₂_pairSum_mem {r w a b : H} (hw : w ∈ CanonicalNaryHypergroup.pairSum a b) :
    mul₂ r w ∈ CanonicalNaryHypergroup.pairSum (mul₂ r a) (mul₂ r b) :=
  mul₂_pairSum r a b ▸ ⟨w, hw, rfl⟩
theorem pairSum_mul₂_mem {w a b r : H} (hw : w ∈ CanonicalNaryHypergroup.pairSum a b) :
    mul₂ w r ∈ CanonicalNaryHypergroup.pairSum (mul₂ a r) (mul₂ b r) :=
  pairSum_mul₂ a b r ▸ ⟨w, hw, rfl⟩

private lemma listProd₂_ofFn_mul₂ : ∀ {k : ℕ} (f g : Fin k → H),
    listProd₂ (List.ofFn fun i ↦ mul₂ (f i) (g i)) =
      mul₂ (listProd₂ (List.ofFn f)) (listProd₂ (List.ofFn g))
  | 0, _, _ => by simp
  | k + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, listProd₂_cons, listProd₂_cons,
      listProd₂_cons, listProd₂_ofFn_mul₂ (fun i ↦ f i.succ) (fun i ↦ g i.succ),
      ← mul₂_assoc, ← mul₂_assoc, mul₂_assoc (f 0) (g 0), mul₂_comm (g 0), ← mul₂_assoc, mul₂_assoc]
theorem mulN_fun_mul₂ (r x : Fin n → H) :
    HyperMulN.mulN (fun i ↦ mul₂ (r i) (x i)) = mul₂ (HyperMulN.mulN r) (HyperMulN.mulN x) := by
  rw [mulN_eq_listProd, mulN_eq_listProd, mulN_eq_listProd]; exact listProd₂_ofFn_mul₂ r x
@[simp] theorem mul₂Pow_one_left (t : ℕ) : mul₂Pow (1 : H) t = 1 := by
  induction t with | zero => rfl | succ _ ih => simp [ih]

end CommKrasnerNaryHyperring

/-! ### Section 2: `NaryAddSubhypergroup` -/

/-- An additive canonical subhypergroup of a `CanonicalNaryHypergroup m H`. -/
@[ext] structure NaryAddSubhypergroup (m : ℕ) (H : Type*) [Zero H] [Neg H]
    [CanonicalNaryHypergroup m H] where
  /-- Underlying subset of elements. -/
  carrier : Set H
  zero_mem' : (0 : H) ∈ carrier
  haddN_subset' : ∀ {x : Fin m → H}, (∀ i, x i ∈ carrier) → HyperAddN.haddN x ⊆ carrier
  neg_mem' : ∀ {a : H}, a ∈ carrier → -a ∈ carrier

namespace NaryAddSubhypergroup
open CanonicalNaryHypergroup
variable {m : ℕ} {H : Type*} [Zero H] [Neg H] [CanonicalNaryHypergroup m H]
variable {N N₁ N₂ : NaryAddSubhypergroup m H} {x a b : H}

instance instSetLike : SetLike (NaryAddSubhypergroup m H) H where
  coe := NaryAddSubhypergroup.carrier; coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr
instance instPartialOrder : PartialOrder (NaryAddSubhypergroup m H) := PartialOrder.ofSetLike _
@[simp, grind =] theorem mem_carrier : x ∈ N.carrier ↔ x ∈ N := Iff.rfl
@[simp] theorem zero_mem (N : NaryAddSubhypergroup m H) : (0 : H) ∈ N := N.zero_mem'
theorem neg_mem (N : NaryAddSubhypergroup m H) (ha : a ∈ N) : -a ∈ N := N.neg_mem' ha
@[simp, grind =] theorem neg_mem_iff : -a ∈ N ↔ a ∈ N :=
  ⟨fun h ↦ neg_neg a ▸ N.neg_mem h, N.neg_mem⟩
@[simp] theorem haddN_subset (N : NaryAddSubhypergroup m H) {x : Fin m → H} (hx : ∀ i, x i ∈ N) :
    HyperAddN.haddN x ⊆ (N : Set H) := N.haddN_subset' hx
@[simp] theorem pairSum_subset (N : NaryAddSubhypergroup m H) (ha : a ∈ N) (hb : b ∈ N) :
    pairSum a b ⊆ (N : Set H) :=
  N.haddN_subset fun i ↦ by simp only [pairTuple_apply]; split_ifs; exacts [ha, hb, N.zero_mem]
@[simp] theorem pairSumSet_subset (N : NaryAddSubhypergroup m H) {A B : Set H}
    (hA : A ⊆ N) (hB : B ⊆ N) : pairSumSet A B ⊆ (N : Set H) := fun _ hz ↦
  let ⟨_, ha, _, hb, hzab⟩ := mem_pairSumSet_iff.mp hz; N.pairSum_subset (hA ha) (hB hb) hzab
@[simp] theorem pairSumList_subset (N : NaryAddSubhypergroup m H) {l : List H}
    (hl : ∀ y ∈ l, y ∈ N) : pairSumList l ⊆ (N : Set H) :=
  match l with
  | [] => Set.singleton_subset_iff.mpr N.zero_mem
  | y :: ys => by
    rw [pairSumList_cons, ← pairSumSet_singleton_left]
    exact N.pairSumSet_subset (Set.singleton_subset_iff.mpr (hl y List.mem_cons_self))
      (N.pairSumList_subset fun z hz ↦ hl z (List.mem_cons_of_mem y hz))

private lemma pairSumList_subset_of_closed {S : Set H} (h0 : (0 : H) ∈ S)
    (hadd : ∀ ⦃a b : H⦄, a ∈ S → b ∈ S → pairSum a b ⊆ S) :
    ∀ {l : List H}, (∀ y ∈ l, y ∈ S) → pairSumList l ⊆ S
  | [], _ => Set.singleton_subset_iff.mpr h0
  | y :: ys, hy => by
    rw [pairSumList_cons, ← pairSumSet_singleton_left]; intro z hz
    rcases mem_pairSumSet_iff.mp hz with ⟨a, ha, u, hu, hzu⟩
    rw [Set.mem_singleton_iff.mp ha] at hzu
    exact hadd (hy y List.mem_cons_self)
      (pairSumList_subset_of_closed h0 hadd (fun w hw ↦ hy w (List.mem_cons_of_mem y hw)) hu) hzu

/-- Subtraction criterion constructor for `NaryAddSubhypergroup m H`. -/
@[expose] def ofSub (S : Set H) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : H⦄, a ∈ S → b ∈ S → pairSum a (-b) ⊆ S) : NaryAddSubhypergroup m H where
  carrier := S
  zero_mem' := let ⟨a, ha⟩ := hne; hsub ha ha (zero_mem_pairSum_iff.mpr rfl)
  neg_mem' {b} hb := let ⟨a, ha⟩ := hne
    hsub (hsub ha ha (zero_mem_pairSum_iff.mpr rfl)) hb (by simp)
  haddN_subset' {x} hx := by
    have h0 : (0 : H) ∈ S := let ⟨a, ha⟩ := hne; hsub ha ha (zero_mem_pairSum_iff.mpr rfl)
    have hneg : ∀ ⦃b : H⦄, b ∈ S → -b ∈ S := fun {b} hb ↦ hsub h0 hb (by simp)
    rw [haddN_eq_pairSumList]
    exact pairSumList_subset_of_closed h0 (fun {a b} ha hb ↦ by
      simpa only [CanonicalNaryHypergroup.neg_neg] using hsub ha (hneg hb))
      fun w hw ↦ by rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact hx i

@[simp, grind =] theorem mem_ofSub {S : Set H} {hne hsub} :
    x ∈ ofSub (m := m) S hne hsub ↔ x ∈ S := Iff.rfl
instance instZeroSubtype (N : NaryAddSubhypergroup m H) : Zero N := ⟨⟨0, N.zero_mem⟩⟩
instance instNegSubtype (N : NaryAddSubhypergroup m H) : Neg N := ⟨fun x ↦ ⟨-x.1, N.neg_mem x.2⟩⟩
instance instHyperAddNSubtype (N : NaryAddSubhypergroup m H) : HyperAddN m N :=
  ⟨fun x ↦ {z : N | (z : H) ∈ HyperAddN.haddN (fun i ↦ (x i : H))}⟩
@[simp] theorem coe_zero (N : NaryAddSubhypergroup m H) : ((0 : N) : H) = 0 := rfl
@[simp] theorem coe_neg (N : NaryAddSubhypergroup m H) (x : N) : ((-x : N) : H) = -x.1 := rfl
@[simp, grind =] theorem mem_haddN_subtype_iff {x : Fin m → N} {z : N} :
    z ∈ HyperAddN.haddN x ↔ (z : H) ∈ HyperAddN.haddN (fun i ↦ (x i : H)) := Iff.rfl

/-- Every `N : NaryAddSubhypergroup m H` inherits a `CanonicalNaryHypergroup m N` structure. -/
@[instance_reducible]
instance instCanonicalNaryHypergroup (N : NaryAddSubhypergroup m H) :
    CanonicalNaryHypergroup m N where
  toHyperAddN := instHyperAddNSubtype N
  two_le := CanonicalNaryHypergroup.two_le (m := m) (H := H)
  haddN_nonempty x := let ⟨w, hw⟩ := CanonicalNaryHypergroup.haddN_nonempty (fun i ↦ (x i : H))
    ⟨⟨w, N.haddN_subset (fun i ↦ (x i).2) hw⟩, hw⟩
  haddN_assoc i j y := by
    have hm := CanonicalNaryHypergroup.two_le (m := m) (H := H)
    ext w; simp only [mem_haddNAt_iff, mem_haddN_subtype_iff]
    have hsplit : ∀ k : Fin m,
        (∃ z : N, (z : H) ∈ HyperAddN.haddN (fun t ↦ (innerSlice hm k y t).1) ∧
          (w : H) ∈ HyperAddN.haddN (fun s ↦ (outerSlice hm k y z s).1)) ↔
        (w : H) ∈ haddNAt hm k (fun s ↦ (y s).1) := fun k ↦ by
      have hout : ∀ z : N, (fun s ↦ (outerSlice hm k y z s).1) =
          outerSlice hm k (fun s ↦ (y s).1) z.1 := fun z ↦ by
        ext s; simp only [outerSlice_apply]; split_ifs <;> rfl
      rw [mem_haddNAt_iff]
      exact ⟨fun ⟨z, hz, hwz⟩ ↦ ⟨z.1, hz, hout z ▸ hwz⟩, fun ⟨z, hz, hwz⟩ ↦
        have hzN : z ∈ N := N.haddN_subset (fun t ↦ (innerSlice hm k y t).2) hz
        ⟨⟨z, hzN⟩, hz, hout ⟨z, hzN⟩ ▸ hwz⟩⟩
    exact (hsplit i).trans ((eq_iff_iff.mp (congrArg ((w : H) ∈ ·)
      (CanonicalNaryHypergroup.haddN_assoc i j (fun s ↦ (y s).1)))).trans (hsplit j).symm)
  haddN_comm σ x := by
    ext z; exact eq_iff_iff.mp (congrArg ((z : H) ∈ ·)
      (CanonicalNaryHypergroup.haddN_comm σ (fun i ↦ (x i).1)))
  haddN_zero a := by
    ext z; have hrep : (fun i : Fin m ↦ (repPrefix (k := m) 1 a (0 : N) i).1) =
        repPrefix (k := m) 1 (a : H) 0 := by ext i; simp only [repPrefix_apply]; split_ifs <;> rfl
    rw [mem_haddN_subtype_iff, hrep, CanonicalNaryHypergroup.haddN_zero (a : H),
      Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  neg_zero' := Subtype.ext CanonicalNaryHypergroup.neg_zero
  zero_mem_haddN_neg a := by
    rw [mem_haddN_subtype_iff]; convert CanonicalNaryHypergroup.zero_mem_haddN_neg (a : H) using 2
    ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
  eq_neg_of_zero_mem_haddN {a b} h := by
    rw [mem_haddN_subtype_iff] at h; apply Subtype.ext
    apply CanonicalNaryHypergroup.eq_neg_of_zero_mem_haddN
    convert h using 2; ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
  mem_haddN_rev {a} {x} hx i := by
    rw [mem_haddN_subtype_iff] at hx ⊢
    convert CanonicalNaryHypergroup.mem_haddN_rev hx i using 2
    ext j; by_cases hj : j = i <;> simp [hj]

/-- Indexed binary intersection of an indexed family of additive subhypergroups. -/
@[expose] def iInter₂ {α : Type*} (𝒮 : Set α) (f : α → NaryAddSubhypergroup m H) :
    NaryAddSubhypergroup m H :=
  ⟨⋂ I ∈ 𝒮, (f I : Set H), Set.mem_iInter₂.mpr fun I _ ↦ (f I).zero_mem,
    fun hx _ hz ↦ Set.mem_iInter₂.mpr fun I hI ↦
      (f I).haddN_subset (fun k ↦ Set.mem_iInter₂.mp (hx k) I hI) hz,
    fun ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ (f I).neg_mem (Set.mem_iInter₂.mp ha I hI)⟩

/-- Union of a nonempty chain of additive subhypergroups as an additive subhypergroup. -/
@[expose] def chainUnion {α : Type*} (c : Set α) (f : α → NaryAddSubhypergroup m H)
    (hchain : ∀ ⦃i⦄, i ∈ c → ∀ ⦃j⦄, j ∈ c → f i ≤ f j ∨ f j ≤ f i) {i₀ : α} (hi₀ : i₀ ∈ c) :
    NaryAddSubhypergroup m H :=
  ofSub (⋃ i ∈ c, (f i : Set H)) ⟨0, Set.mem_iUnion₂.mpr ⟨i₀, hi₀, (f i₀).zero_mem⟩⟩
    fun {a b} ha hb ↦ by
      rcases Set.mem_iUnion₂.mp ha with ⟨i, hi, hai⟩
      rcases Set.mem_iUnion₂.mp hb with ⟨j, hj, hbj⟩
      intro z hz; exact (hchain hi hj).elim
        (fun hij ↦ Set.mem_iUnion₂.mpr
          ⟨j, hj, (f j).pairSum_subset (hij hai) ((f j).neg_mem hbj) hz⟩)
        (fun hji ↦ Set.mem_iUnion₂.mpr
          ⟨i, hi, (f i).pairSum_subset hai ((f i).neg_mem (hji hbj)) hz⟩)

private lemma pairSumList_subset_pairSumSet (N₁ N₂ : NaryAddSubhypergroup m H) :
    ∀ {l : List H}, (∀ y ∈ l, y ∈ pairSumSet (N₁ : Set H) N₂) →
      pairSumList l ⊆ pairSumSet (N₁ : Set H) N₂
  | [], _ => Set.singleton_subset_iff.mpr
      (mem_pairSumSet_iff.mpr ⟨0, N₁.zero_mem, 0, N₂.zero_mem, by simp⟩)
  | a :: as, ha => by
    rw [pairSumList_cons, ← pairSumSet_singleton_left]
    have hsub : pairSumSet (pairSumSet (N₁ : Set H) N₂) (pairSumSet (N₁ : Set H) N₂) ⊆
        pairSumSet (N₁ : Set H) N₂ := by
      rw [pairSumSet_hadd_comm]
      exact pairSumSet_mono (N₁.pairSumSet_subset Set.Subset.rfl Set.Subset.rfl)
        (N₂.pairSumSet_subset Set.Subset.rfl Set.Subset.rfl)
    exact (pairSumSet_mono (Set.singleton_subset_iff.mpr (ha a List.mem_cons_self))
      (pairSumList_subset_pairSumSet N₁ N₂ fun y hy ↦ ha y (List.mem_cons_of_mem a hy))).trans hsub

/-- Complete lattice structure on `NaryAddSubhypergroup m H`. -/
instance instCompleteLattice : CompleteLattice (NaryAddSubhypergroup m H) where
  __ := instPartialOrder
  top := ⟨Set.univ, trivial, fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩; le_top _ _ _ := trivial
  bot := ⟨{0}, rfl, fun {x} hx z hz ↦ by
      have h0 : x = repPrefix (k := m) 1 (0 : H) 0 := funext fun i ↦
        (Set.mem_singleton_iff.mp (hx i)).trans (by simp [repPrefix_apply])
      rw [h0, haddN_zero] at hz; exact hz,
    fun ha ↦ by rw [ha, Set.mem_singleton_iff, CanonicalNaryHypergroup.neg_zero]⟩
  bot_le N _ hx := (Set.mem_singleton_iff.mp hx) ▸ N.zero_mem
  inf N₁ N₂ := ⟨(N₁ : Set H) ∩ N₂, ⟨N₁.zero_mem, N₂.zero_mem⟩,
    fun hx _ hz ↦ ⟨N₁.haddN_subset (fun i ↦ (hx i).1) hz, N₂.haddN_subset (fun i ↦ (hx i).2) hz⟩,
    fun ha ↦ ⟨N₁.neg_mem ha.1, N₂.neg_mem ha.2⟩⟩
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2; le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup N₁ N₂ := ⟨pairSumSet (N₁ : Set H) N₂,
    mem_pairSumSet_iff.mpr ⟨0, N₁.zero_mem, 0, N₂.zero_mem, by simp⟩,
    fun {x} hx ↦ by
      rw [haddN_eq_pairSumList]; exact pairSumList_subset_pairSumSet N₁ N₂ fun y hy ↦ by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩; exact hx i,
    fun {a} ha ↦ by
      have hmem : -a ∈ (- ·) '' pairSumSet (N₁ : Set H) N₂ := ⟨a, ha, rfl⟩
      rw [image_neg_pairSumSet] at hmem
      exact pairSumSet_mono (by rintro _ ⟨x, hx, rfl⟩; exact N₁.neg_mem hx)
        (by rintro _ ⟨y, hy, rfl⟩; exact N₂.neg_mem hy) hmem⟩
  le_sup_left N₁ N₂ x hx := mem_pairSumSet_iff.mpr ⟨x, hx, 0, N₂.zero_mem, by simp⟩
  le_sup_right N₁ N₂ x hx := mem_pairSumSet_iff.mpr ⟨0, N₁.zero_mem, x, hx, by simp⟩
  sup_le _ _ M h₁ h₂ := M.pairSumSet_subset h₁ h₂
  sInf 𝒮 := iInter₂ 𝒮 id
  isGLB_sInf _ := ⟨fun N hN _ hx ↦ Set.mem_iInter₂.mp hx N hN,
    fun _ hM _ hx ↦ Set.mem_iInter₂.mpr fun N hN ↦ hM hN hx⟩
  sSup 𝒮 := iInter₂ {M : NaryAddSubhypergroup m H | ∀ N ∈ 𝒮, N ≤ M} id
  isLUB_sSup _ := ⟨fun _ hN _ hx ↦ Set.mem_iInter₂.mpr fun _ hM ↦ hM _ hN hx,
    fun M hM _ hx ↦ Set.mem_iInter₂.mp hx M hM⟩

/-- Shared complete-lattice constructor lifting `NaryAddSubhypergroup` lattice operations. -/
@[expose, instance_reducible] def mkCompleteLattice {α : Type*} [SetLike α H]
    [po : PartialOrder α] (toSub : α → NaryAddSubhypergroup m H)
    (hcoe : ∀ a : α, (toSub a : Set H) = a) (hle : ∀ {a b : α}, a ≤ b ↔ (a : Set H) ⊆ b)
    (top' : α) (htop : toSub top' = ⊤) (bot' : α) (hbot : toSub bot' = ⊥)
    (inf' : α → α → α) (hinf : ∀ a b, toSub (inf' a b) = toSub a ⊓ toSub b)
    (sup' : α → α → α) (hsup : ∀ a b, toSub (sup' a b) = toSub a ⊔ toSub b)
    (sInf' : Set α → α) (hsInf : ∀ 𝒮, toSub (sInf' 𝒮) = iInter₂ 𝒮 toSub)
    (sSup' : Set α → α)
    (hsSup : ∀ 𝒮, toSub (sSup' 𝒮) = iInter₂ {K : α | ∀ I ∈ 𝒮, I ≤ K} toSub) :
    CompleteLattice α where
  __ := po; top := top'; bot := bot'; inf := inf'; sup := sup'; sInf := sInf'; sSup := sSup'
  le_top _ := hle.mpr fun x _ ↦
    hcoe top' ▸ htop ▸ (Set.mem_univ x : x ∈ ((⊤ : NaryAddSubhypergroup m H) : Set H))
  bot_le a := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub bot' : Set H) := (hcoe bot').symm ▸ hx; rw [hbot] at h1
    exact hcoe a ▸ ((Set.mem_singleton_iff.mp h1) ▸ (toSub a).zero_mem)
  inf_le_left a b := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub _ : Set H) := (hcoe _).symm ▸ hx; rw [hinf] at h1; exact hcoe a ▸ h1.1
  inf_le_right a b := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub _ : Set H) := (hcoe _).symm ▸ hx; rw [hinf] at h1; exact hcoe b ▸ h1.2
  le_inf _ b c h₁ h₂ := hle.mpr fun x hx ↦ by
    rw [← hcoe, hinf]; exact ⟨(hcoe b).symm ▸ hle.mp h₁ hx, (hcoe c).symm ▸ hle.mp h₂ hx⟩
  le_sup_left a b := hle.mpr fun x hx ↦ by
    rw [← hcoe, hsup]; have h1 : x ∈ (toSub a : Set H) := (hcoe a).symm ▸ hx
    exact (le_sup_left : toSub a ≤ toSub a ⊔ toSub b) h1
  le_sup_right a b := hle.mpr fun x hx ↦ by
    rw [← hcoe, hsup]; have h1 : x ∈ (toSub b : Set H) := (hcoe b).symm ▸ hx
    exact (le_sup_right : toSub b ≤ toSub a ⊔ toSub b) h1
  sup_le a b c h₁ h₂ := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (sup' a b) : Set H) := (hcoe _).symm ▸ hx; rw [hsup] at h1
    have h₁' : toSub a ≤ toSub c := fun y hy ↦ by
      have hy' : y ∈ (c : Set H) := hle.mp h₁ (hcoe a ▸ hy)
      exact SetLike.mem_coe.mp ((hcoe c).symm ▸ hy')
    have h₂' : toSub b ≤ toSub c := fun y hy ↦ by
      have hy' : y ∈ (c : Set H) := hle.mp h₂ (hcoe b ▸ hy)
      exact SetLike.mem_coe.mp ((hcoe c).symm ▸ hy')
    exact hcoe c ▸ (sup_le h₁' h₂' h1)
  isGLB_sInf 𝒮 := ⟨fun I hI ↦ hle.mpr fun x hx ↦ by
      have h1 : x ∈ (toSub (sInf' 𝒮) : Set H) := (hcoe _).symm ▸ hx; rw [hsInf] at h1
      exact hcoe I ▸ Set.mem_iInter₂.mp h1 I hI,
    fun K hK ↦ hle.mpr fun x hx ↦ by
      rw [← hcoe, hsInf]; exact Set.mem_iInter₂.mpr fun I hI ↦ (hcoe I).symm ▸ hle.mp (hK hI) hx⟩
  isLUB_sSup 𝒮 := ⟨fun I hI ↦ hle.mpr fun x hx ↦ by
      rw [← hcoe, hsSup]; exact Set.mem_iInter₂.mpr fun K hK ↦ (hcoe K).symm ▸ hle.mp (hK I hI) hx,
    fun K hK ↦ hle.mpr fun x hx ↦ by
      have h1 : x ∈ (toSub (sSup' 𝒮) : Set H) := (hcoe _).symm ▸ hx; rw [hsSup] at h1
      exact hcoe K ▸ Set.mem_iInter₂.mp h1 K hK⟩

private lemma exists_le_isCoatom {α : Type*} [CompleteLattice α]
    (one_mem : α → Prop) (htop : ∀ a : α, a = ⊤ ↔ one_mem a)
    (mkBound : ∀ c : Set α, (∀ a ∈ c, a ≠ ⊤) → IsChain (· ≤ ·) c → ∀ a₀ ∈ c,
      {B : α // ¬ one_mem B ∧ ∀ a ∈ c, a ≤ B})
    {I : α} (hI : I ≠ ⊤) : ∃ M : α, IsCoatom M ∧ I ≤ M := by
  obtain ⟨M, hIM, hmax⟩ := zorn_le_nonempty₀ {J : α | J ≠ ⊤}
    (fun c hc hchain J₀ hJ₀ ↦ let ⟨B, hB, hle⟩ := mkBound c hc hchain J₀ hJ₀
      ⟨B, fun htopB ↦ hB ((htop B).mp htopB), hle⟩) I hI
  exact ⟨M, ⟨hmax.prop, fun J hMJ ↦ by by_contra h; exact hMJ.ne (hmax.eq_of_le h hMJ.le)⟩, hIM⟩

@[simp] theorem coe_bot : ((⊥ : NaryAddSubhypergroup m H) : Set H) = {0} := rfl
@[simp, grind =] theorem mem_bot : x ∈ (⊥ : NaryAddSubhypergroup m H) ↔ x = 0 := Iff.rfl
@[simp] theorem coe_top : ((⊤ : NaryAddSubhypergroup m H) : Set H) = Set.univ := rfl
@[simp] theorem mem_top (x : H) : x ∈ (⊤ : NaryAddSubhypergroup m H) := trivial
@[simp] theorem coe_inf (N₁ N₂ : NaryAddSubhypergroup m H) :
    ((N₁ ⊓ N₂ : NaryAddSubhypergroup m H) : Set H) = (N₁ : Set H) ∩ N₂ := rfl
@[simp, grind =] theorem mem_inf : x ∈ N₁ ⊓ N₂ ↔ x ∈ N₁ ∧ x ∈ N₂ := Iff.rfl
@[simp] theorem coe_sInf (𝒮 : Set (NaryAddSubhypergroup m H)) :
    ((sInf 𝒮 : NaryAddSubhypergroup m H) : Set H) = ⋂ N ∈ 𝒮, (N : Set H) := rfl
@[simp] theorem coe_iInf {ι : Sort*} (N : ι → NaryAddSubhypergroup m H) :
    ((⨅ i, N i : NaryAddSubhypergroup m H) : Set H) = ⋂ i, (N i : Set H) := by ext y; simp [iInf]
@[simp, grind =] theorem mem_iInf {ι : Sort*} {N : ι → NaryAddSubhypergroup m H} :
    x ∈ ⨅ i, N i ↔ ∀ i, x ∈ N i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl
theorem mem_sup_iff : x ∈ N₁ ⊔ N₂ ↔ ∃ a ∈ N₁, ∃ b ∈ N₂, x ∈ pairSum a b := mem_pairSumSet_iff

private lemma pairSumList_subset_iSup {ι : Sort*} (f : ι → NaryAddSubhypergroup m H) :
    ∀ {L : List H}, (∀ a ∈ L, ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ f i) ∧ a ∈ pairSumList l) →
      pairSumList L ⊆ {w : H | ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ f i) ∧ w ∈ pairSumList l}
  | [], _, _, hz => ⟨[], by simp, hz⟩
  | a :: as, ha, z, hz => by
    rw [pairSumList_cons, Hyperop.mem_hopLeft_iff] at hz; rcases hz with ⟨u, hu, hzu⟩
    obtain ⟨l₁, hl₁, ha₁⟩ := ha a List.mem_cons_self
    obtain ⟨l₂, hl₂, hu₂⟩ :=
      pairSumList_subset_iSup f (fun b hb ↦ ha b (List.mem_cons_of_mem a hb)) hu
    refine ⟨l₁ ++ l₂, fun y hy ↦ (List.mem_append.mp hy).elim (hl₁ y) (hl₂ y), ?_⟩
    rw [pairSumList_append]; exact mem_pairSumSet_iff.mpr ⟨a, ha₁, u, hu₂, hzu⟩

/-- Additive subhypergroup underlying `⨆ i, f i`. -/
def iSupSub {ι : Sort*} (f : ι → NaryAddSubhypergroup m H) : NaryAddSubhypergroup m H :=
  ⟨{w : H | ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ f i) ∧ w ∈ pairSumList l}, ⟨[], by simp, by simp⟩,
    fun {x} hx ↦ by
      rw [haddN_eq_pairSumList]
      exact pairSumList_subset_iSup f fun y hy ↦ by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩; exact hx i,
    fun ⟨l, hl, ha⟩ ↦ ⟨l.map (- ·), fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hl y hy; exact ⟨i, (f i).neg_mem hi⟩,
      image_neg_pairSumList l ▸ ⟨_, ha, rfl⟩⟩⟩

private lemma iSup_eq_iSupSub {α : Type*} {ι : Sort*} [CompleteLattice α] [SetLike α H]
    (toSub : α → NaryAddSubhypergroup m H) (hcoe : ∀ a : α, (toSub a : Set H) = a)
    (hle : ∀ {a b : α}, a ≤ b ↔ (a : Set H) ⊆ b)
    (I : ι → α) (S : α) (hS : toSub S = iSupSub (fun i ↦ toSub (I i))) : ⨆ i, I i = S := by
  refine le_antisymm (iSup_le fun i ↦ hle.mpr fun y hy ↦ ?_) (hle.mpr fun y hy ↦ ?_)
  · rw [← hcoe S, hS]; exact ⟨[y], fun z hz ↦ by
      rw [List.mem_singleton] at hz; refine ⟨i, ?_⟩
      change z ∈ (toSub (I i) : Set H); rw [hcoe, hz]; exact hy, by simp⟩
  · have hy' : y ∈ (toSub S : Set H) := (hcoe S).symm ▸ hy; rw [hS] at hy'
    rcases hy' with ⟨l, hl, hyl⟩; rw [← hcoe]
    exact (toSub (⨆ i, I i)).pairSumList_subset (fun z hz ↦ by
      obtain ⟨i, hi⟩ := hl z hz; change z ∈ (toSub (⨆ j, I j) : Set H); rw [hcoe]
      exact (hle.mp (le_iSup I i)) ((hcoe (I i)).symm ▸ hi)) hyl

theorem mem_iSup_iff {ι : Sort*} {N : ι → NaryAddSubhypergroup m H} :
    x ∈ ⨆ i, N i ↔ ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ N i) ∧ x ∈ pairSumList l :=
  SetLike.ext_iff.mp (iSup_eq_iSupSub id (fun _ ↦ rfl) Iff.rfl N (iSupSub N) rfl) x

/-- Additive subhypergroup generated by a subset `X`. -/
@[expose] def span (X : Set H) : NaryAddSubhypergroup m H :=
  sInf {N : NaryAddSubhypergroup m H | X ⊆ N}
lemma span_def (X : Set H) : span (m := m) X = sInf {N : NaryAddSubhypergroup m H | X ⊆ N} := rfl
theorem mem_span_iff {X : Set H} :
    x ∈ span (m := m) X ↔ ∀ N : NaryAddSubhypergroup m H, X ⊆ N → x ∈ N := by
  rw [span_def, ← SetLike.mem_coe, coe_sInf]; simp
theorem subset_span {X : Set H} : X ⊆ (span (m := m) X : Set H) := fun _ hx ↦
  mem_span_iff.mpr fun _ hN ↦ hN hx
theorem span_le {X : Set H} : span (m := m) X ≤ N ↔ X ⊆ N :=
  ⟨subset_span.trans, fun h _ hx ↦ mem_span_iff.mp hx N h⟩
/-- Galois insertion between `NaryAddSubhypergroup.span` and underlying sets. -/
@[expose] def giSpan : GaloisInsertion (span (m := m) (H := H)) (↑) :=
  ⟨fun X _ ↦ span X, fun _ _ ↦ span_le, fun _ ↦ subset_span, fun _ _ ↦ rfl⟩

end NaryAddSubhypergroup

/-! ### Section 3: `NarySubhyperring` -/

/-- A unital subhyperring of a commutative Krasner $(m, n)$-hyperring `H`. -/
@[ext] structure NarySubhyperring (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H]
    [CommKrasnerNaryHyperring m n H] extends NaryAddSubhypergroup m H where
  mulN_mem' : ∀ {x : Fin n → H}, (∀ i, x i ∈ carrier) → HyperMulN.mulN x ∈ carrier
  one_mem' : (1 : H) ∈ carrier

namespace NarySubhyperring
open CanonicalNaryHypergroup CommKrasnerNaryHyperring
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
variable {S : NarySubhyperring m n H} {x a b : H}

instance instSetLike : SetLike (NarySubhyperring m n H) H where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h
instance instPartialOrder : PartialOrder (NarySubhyperring m n H) := PartialOrder.ofSetLike _
@[grind =] theorem mem_carrier : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
@[simp, grind =] theorem mem_toNaryAddSubhypergroup :
    x ∈ S.toNaryAddSubhypergroup ↔ x ∈ S := Iff.rfl
@[simp] theorem zero_mem (S : NarySubhyperring m n H) : (0 : H) ∈ S :=
  S.toNaryAddSubhypergroup.zero_mem
theorem neg_mem (S : NarySubhyperring m n H) (ha : a ∈ S) : -a ∈ S :=
  S.toNaryAddSubhypergroup.neg_mem ha
@[simp, grind =] theorem neg_mem_iff : -a ∈ S ↔ a ∈ S := S.toNaryAddSubhypergroup.neg_mem_iff
@[simp] theorem haddN_subset (S : NarySubhyperring m n H) {x : Fin m → H} (hx : ∀ i, x i ∈ S) :
    HyperAddN.haddN x ⊆ (S : Set H) := S.toNaryAddSubhypergroup.haddN_subset hx
@[simp] theorem pairSum_subset (S : NarySubhyperring m n H) (ha : a ∈ S) (hb : b ∈ S) :
    pairSum a b ⊆ (S : Set H) := S.toNaryAddSubhypergroup.pairSum_subset ha hb
@[simp] theorem one_mem (S : NarySubhyperring m n H) : (1 : H) ∈ S := S.one_mem'
@[simp] theorem mulN_mem (S : NarySubhyperring m n H) {x : Fin n → H} (hx : ∀ i, x i ∈ S) :
    HyperMulN.mulN x ∈ S := S.mulN_mem' hx
@[simp] theorem mul₂_mem (S : NarySubhyperring m n H) (ha : a ∈ S) (hb : b ∈ S) : mul₂ a b ∈ S :=
  S.mulN_mem fun i ↦ by simp only [pairTuple_apply]; split_ifs; exacts [ha, hb, S.one_mem]
/-- Subtraction criterion constructor for `NarySubhyperring m n H`. -/
@[expose] def ofSub (S : Set H) (h1 : (1 : H) ∈ S)
    (hsub : ∀ ⦃a b : H⦄, a ∈ S → b ∈ S → pairSum a (-b) ⊆ S)
    (hmul : ∀ {x : Fin n → H}, (∀ i, x i ∈ S) → HyperMulN.mulN x ∈ S) :
    NarySubhyperring m n H where
  toNaryAddSubhypergroup := NaryAddSubhypergroup.ofSub S ⟨1, h1⟩ hsub
  mulN_mem' := hmul; one_mem' := h1
@[simp, grind =] theorem mem_ofSub {S : Set H} {h1 hsub hmul} :
    x ∈ ofSub (m := m) (n := n) S h1 hsub hmul ↔ x ∈ S := Iff.rfl
instance instZeroSubtype (S : NarySubhyperring m n H) : Zero S :=
  (inferInstance : Zero S.toNaryAddSubhypergroup)
instance instOneSubtype (S : NarySubhyperring m n H) : One S := ⟨⟨1, S.one_mem⟩⟩
instance instNegSubtype (S : NarySubhyperring m n H) : Neg S :=
  (inferInstance : Neg S.toNaryAddSubhypergroup)
instance instHyperAddNSubtype (S : NarySubhyperring m n H) : HyperAddN m S :=
  (inferInstance : HyperAddN m S.toNaryAddSubhypergroup)
instance instHyperMulNSubtype (S : NarySubhyperring m n H) : HyperMulN n S :=
  ⟨fun x ↦ ⟨HyperMulN.mulN (fun i ↦ (x i : H)), S.mulN_mem fun i ↦ (x i).2⟩⟩
@[simp] theorem coe_zero (S : NarySubhyperring m n H) : ((0 : S) : H) = 0 := rfl
@[simp] theorem coe_one (S : NarySubhyperring m n H) : ((1 : S) : H) = 1 := rfl
@[simp] theorem coe_neg (S : NarySubhyperring m n H) (x : S) : ((-x : S) : H) = -x.1 := rfl
@[simp] theorem coe_mulN (S : NarySubhyperring m n H) (x : Fin n → S) :
    ((HyperMulN.mulN x : S) : H) = HyperMulN.mulN (fun i ↦ (x i : H)) := rfl
@[simp, grind =] theorem mem_haddN_subtype_iff {x : Fin m → S} {z : S} :
    z ∈ HyperAddN.haddN x ↔ (z : H) ∈ HyperAddN.haddN (fun i ↦ (x i : H)) := Iff.rfl

/-- Induced `CommKrasnerNaryHyperring m n S` structure on `↥S`. -/
@[instance_reducible]
instance instCommKrasnerNaryHyperring (S : NarySubhyperring m n H) :
    CommKrasnerNaryHyperring m n S where
  toCanonicalNaryHypergroup :=
    NaryAddSubhypergroup.instCanonicalNaryHypergroup S.toNaryAddSubhypergroup
  toHyperMulN := instHyperMulNSubtype S
  two_le_n := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H)
  mulN_assoc i j y := by
    have hn := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H)
    have hOut : ∀ k : Fin n,
        (fun s ↦ (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s).1) =
          outerSlice hn k (fun s ↦ (y s).1)
            (HyperMulN.mulN (innerSlice hn k (fun s ↦ (y s).1))) := fun k ↦ by
      ext s; simp only [outerSlice_apply]; split_ifs <;> rfl
    apply Subtype.ext
    change HyperMulN.mulN (fun s ↦ (outerSlice hn i y (HyperMulN.mulN (innerSlice hn i y)) s).1) =
      HyperMulN.mulN (fun s ↦ (outerSlice hn j y (HyperMulN.mulN (innerSlice hn j y)) s).1)
    rw [hOut i, hOut j]
    exact CommKrasnerNaryHyperring.mulN_assoc (m := m) (n := n) (H := H) i j (fun s ↦ (y s).1)
  mulN_comm σ x := Subtype.ext (CommKrasnerNaryHyperring.mulN_comm σ (fun i ↦ (x i).1))
  mulN_haddN i a x := by
    have hdist := CommKrasnerNaryHyperring.mulN_haddN i (fun k ↦ (a k).1) (fun k ↦ (x k).1)
    have harg : (fun k ↦ HyperMulN.mulN (fun j ↦ (Function.update a i (x k) j).1)) =
        fun k ↦ HyperMulN.mulN (Function.update (fun j ↦ (a j).1) i (x k).1) :=
      funext fun k ↦ congrArg HyperMulN.mulN (funext fun j ↦ by by_cases hj : j = i <;> simp [hj])
    ext w; simp only [Set.mem_image, mem_haddN_subtype_iff, Subtype.ext_iff, coe_mulN]
    rw [harg, ← hdist]; constructor
    · rintro ⟨v, hv, hvw⟩; refine ⟨v.1, hv, (congrArg HyperMulN.mulN ?_).symm.trans hvw⟩
      funext j; by_cases hj : j = i <;> simp [hj]
    · rintro ⟨u, hu, huw⟩
      refine ⟨⟨u, S.haddN_subset (fun k ↦ (x k).2) hu⟩, hu, (congrArg HyperMulN.mulN ?_).trans huw⟩
      funext j; by_cases hj : j = i <;> simp [hj]
  mulN_zero i a ha :=
    Subtype.ext (CommKrasnerNaryHyperring.mulN_zero i (fun j ↦ (a j).1) (congrArg Subtype.val ha))
  mulN_one a := Subtype.ext (by
    rw [coe_mulN]; convert CommKrasnerNaryHyperring.mulN_one (a : H) using 2
    ext i; simp only [repPrefix_apply]; split_ifs <;> rfl)

end NarySubhyperring

/-! ### Section 4: `NaryHyperideal`, Radicals, Primality, and Primary Hyperideals -/

/-- A hyperideal of a commutative Krasner $(m, n)$-hyperring `H`. -/
@[ext] structure NaryHyperideal (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H]
    [CommKrasnerNaryHyperring m n H] extends NaryAddSubhypergroup m H where
  mulN_mem' : ∀ (i : Fin n) {a : Fin n → H}, a i ∈ carrier → HyperMulN.mulN a ∈ carrier

namespace NaryHyperideal
open CanonicalNaryHypergroup CommKrasnerNaryHyperring
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
variable {I J P : NaryHyperideal m n H} {x a b : H}

instance instSetLike : SetLike (NaryHyperideal m n H) H where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h
instance instPartialOrder : PartialOrder (NaryHyperideal m n H) := PartialOrder.ofSetLike _
@[grind =] theorem mem_carrier : x ∈ I.carrier ↔ x ∈ I := Iff.rfl
@[simp, grind =] theorem mem_toNaryAddSubhypergroup :
    x ∈ I.toNaryAddSubhypergroup ↔ x ∈ I := Iff.rfl
@[simp] theorem zero_mem (I : NaryHyperideal m n H) : (0 : H) ∈ I :=
  I.toNaryAddSubhypergroup.zero_mem
theorem neg_mem (I : NaryHyperideal m n H) (ha : a ∈ I) : -a ∈ I :=
  I.toNaryAddSubhypergroup.neg_mem ha
@[simp, grind =] theorem neg_mem_iff : -a ∈ I ↔ a ∈ I := I.toNaryAddSubhypergroup.neg_mem_iff
@[simp] theorem haddN_subset (I : NaryHyperideal m n H) {x : Fin m → H} (hx : ∀ i, x i ∈ I) :
    HyperAddN.haddN x ⊆ (I : Set H) := I.toNaryAddSubhypergroup.haddN_subset hx
@[simp] theorem pairSum_subset (I : NaryHyperideal m n H) (ha : a ∈ I) (hb : b ∈ I) :
    pairSum a b ⊆ (I : Set H) := I.toNaryAddSubhypergroup.pairSum_subset ha hb
@[simp] theorem pairSumSet_subset (I : NaryHyperideal m n H) {A B : Set H}
    (hA : A ⊆ I) (hB : B ⊆ I) : pairSumSet A B ⊆ (I : Set H) :=
  I.toNaryAddSubhypergroup.pairSumSet_subset hA hB
@[simp] theorem pairSumList_subset (I : NaryHyperideal m n H) {l : List H}
    (hl : ∀ y ∈ l, y ∈ I) : pairSumList l ⊆ (I : Set H) :=
  I.toNaryAddSubhypergroup.pairSumList_subset hl
theorem mulN_mem (I : NaryHyperideal m n H) (i : Fin n) {a : Fin n → H} (ha : a i ∈ I) :
    HyperMulN.mulN a ∈ I := I.mulN_mem' i ha
@[simp] theorem mul₂_mem_left (I : NaryHyperideal m n H) (r : H) (ha : a ∈ I) : mul₂ r a ∈ I := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  exact I.mulN_mem ⟨1, by omega⟩
    (by simpa only [pairTuple_apply, Fin.val_one, one_ne_zero, ↓reduceIte] using ha)
@[simp] theorem mul₂_mem_right (I : NaryHyperideal m n H) (r : H) (ha : a ∈ I) : mul₂ a r ∈ I :=
  mul₂_comm a r ▸ I.mul₂_mem_left r ha
/-- Subtraction criterion constructor for `NaryHyperideal m n H`. -/
@[expose] def ofSub (S : Set H) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : H⦄, a ∈ S → b ∈ S → pairSum a (-b) ⊆ S)
    (hmul : ∀ (i : Fin n) {a : Fin n → H}, a i ∈ S → HyperMulN.mulN a ∈ S) :
    NaryHyperideal m n H where
  toNaryAddSubhypergroup := NaryAddSubhypergroup.ofSub S hne hsub; mulN_mem' := hmul
@[simp, grind =] theorem mem_ofSub {S : Set H} {hne hsub hmul} :
    x ∈ ofSub (m := m) (n := n) S hne hsub hmul ↔ x ∈ S := Iff.rfl

/-- Complete lattice structure on `NaryHyperideal m n H`. -/
instance instCompleteLattice : CompleteLattice (NaryHyperideal m n H) :=
  NaryAddSubhypergroup.mkCompleteLattice NaryHyperideal.toNaryAddSubhypergroup
    (fun _ ↦ rfl) Iff.rfl ⟨⊤, fun _ _ _ ↦ trivial⟩ rfl
    ⟨⊥, fun i {y} ha ↦ Set.mem_singleton_iff.mpr (mulN_zero i y (Set.mem_singleton_iff.mp ha))⟩ rfl
    (fun I₁ I₂ ↦ ⟨I₁.toNaryAddSubhypergroup ⊓ I₂.toNaryAddSubhypergroup,
      fun i _ ha ↦ ⟨I₁.mulN_mem i ha.1, I₂.mulN_mem i ha.2⟩⟩) (fun _ _ ↦ rfl)
    (fun I₁ I₂ ↦ ⟨I₁.toNaryAddSubhypergroup ⊔ I₂.toNaryAddSubhypergroup, fun i a ha ↦ by
      rcases mem_pairSumSet_iff.mp ha with ⟨x, hx, y, hy, haxy⟩
      rw [mulN_eq_mul₂_mulN_update i a, mul₂_comm]
      exact mem_pairSumSet_iff.mpr ⟨_, I₁.mul₂_mem_left _ hx, _, I₂.mul₂_mem_left _ hy,
        mul₂_pairSum_mem haxy⟩⟩) (fun _ _ ↦ rfl)
    (fun 𝒮 ↦ ⟨NaryAddSubhypergroup.iInter₂ 𝒮 NaryHyperideal.toNaryAddSubhypergroup,
      fun i _ ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ I.mulN_mem i (Set.mem_iInter₂.mp ha I hI)⟩)
    (fun _ ↦ rfl)
    (fun 𝒮 ↦ ⟨NaryAddSubhypergroup.iInter₂ {K : NaryHyperideal m n H | ∀ I ∈ 𝒮, I ≤ K}
      NaryHyperideal.toNaryAddSubhypergroup,
      fun i _ ha ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.mulN_mem i (Set.mem_iInter₂.mp ha K hK)⟩)
    (fun _ ↦ rfl)

@[simp] theorem coe_bot : ((⊥ : NaryHyperideal m n H) : Set H) = {0} := rfl
@[simp, grind =] theorem mem_bot : x ∈ (⊥ : NaryHyperideal m n H) ↔ x = 0 := Iff.rfl
@[simp] theorem coe_top : ((⊤ : NaryHyperideal m n H) : Set H) = Set.univ := rfl
@[simp] theorem mem_top (x : H) : x ∈ (⊤ : NaryHyperideal m n H) := trivial
@[simp] theorem coe_inf (I J : NaryHyperideal m n H) :
    ((I ⊓ J : NaryHyperideal m n H) : Set H) = (I : Set H) ∩ J := rfl
@[simp, grind =] theorem mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
@[simp] theorem coe_sInf (𝒮 : Set (NaryHyperideal m n H)) :
    ((sInf 𝒮 : NaryHyperideal m n H) : Set H) = ⋂ I ∈ 𝒮, (I : Set H) := rfl
@[simp] theorem coe_iInf {ι : Sort*} (I : ι → NaryHyperideal m n H) :
    ((⨅ i, I i : NaryHyperideal m n H) : Set H) = ⋂ i, (I i : Set H) := by ext y; simp [iInf]
@[simp, grind =] theorem mem_iInf {ι : Sort*} {I : ι → NaryHyperideal m n H} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl
theorem mem_sup_iff : x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ pairSum a b := mem_pairSumSet_iff

theorem mem_iSup_iff {ι : Sort*} {I : ι → NaryHyperideal m n H} :
    x ∈ ⨆ i, I i ↔ ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ pairSumList l := by
  let S : NaryHyperideal m n H :=
    ⟨NaryAddSubhypergroup.iSupSub (fun i ↦ (I i).toNaryAddSubhypergroup), fun i a ⟨l, hl, hal⟩ ↦ by
      let c := HyperMulN.mulN (Function.update a i 1)
      refine ⟨l.map (mul₂ c), fun z hz ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        obtain ⟨k, hk⟩ := hl y hy; exact ⟨k, (I k).mul₂_mem_left c hk⟩
      · rw [mulN_eq_mul₂_mulN_update i a, mul₂_comm, ← mul₂_pairSumList]; exact ⟨a i, hal, rfl⟩⟩
  exact SetLike.ext_iff.mp (NaryAddSubhypergroup.iSup_eq_iSupSub
    NaryHyperideal.toNaryAddSubhypergroup (fun _ ↦ rfl) Iff.rfl I S rfl) x

/-- Hyperideal generated by a subset `X`. -/
@[expose] def span (X : Set H) : NaryHyperideal m n H := sInf {I : NaryHyperideal m n H | X ⊆ I}
lemma span_def (X : Set H) :
    span (m := m) (n := n) X = sInf {I : NaryHyperideal m n H | X ⊆ I} := rfl
theorem mem_span_iff {X : Set H} :
    x ∈ span (m := m) (n := n) X ↔ ∀ I : NaryHyperideal m n H, X ⊆ I → x ∈ I := by
  rw [span_def, ← SetLike.mem_coe, coe_sInf]; simp
theorem subset_span {X : Set H} : X ⊆ (span (m := m) (n := n) X : Set H) := fun _ hx ↦
  mem_span_iff.mpr fun _ hI ↦ hI hx
theorem span_le {X : Set H} : span (m := m) (n := n) X ≤ I ↔ X ⊆ I :=
  ⟨subset_span.trans, fun h _ hx ↦ mem_span_iff.mp hx I h⟩
/-- Galois insertion between `NaryHyperideal.span` and underlying sets. -/
@[expose] def giSpan : GaloisInsertion (span (m := m) (n := n) (H := H)) (↑) :=
  ⟨fun X _ ↦ span X, fun _ _ ↦ span_le, fun _ ↦ subset_span, fun _ _ ↦ rfl⟩

/-- Principal hyperideal generated by a single element `a : H`. -/
@[expose] def spanSingleton (a : H) : NaryHyperideal m n H where
  carrier := {z : H | ∃ r : H, z = mul₂ r a}
  zero_mem' := ⟨0, (zero_mul₂ a).symm⟩
  haddN_subset' {x} hx z hz := by
    classical
    choose r hr using hx
    have hfun : x = fun i ↦ mul₂ a (r i) := funext fun i ↦ (hr i).trans (mul₂_comm _ _)
    rw [hfun, ← mul₂_haddN] at hz; rcases hz with ⟨w, _, rfl⟩; exact ⟨w, mul₂_comm a w⟩
  neg_mem' {x} := fun ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, neg_mul₂]⟩
  mulN_mem' i {b} := fun ⟨r, hr⟩ ↦ ⟨mul₂ (HyperMulN.mulN (Function.update b i 1)) r, by
    rw [mulN_eq_mul₂_mulN_update i b, hr, mul₂_comm (mul₂ r a), ← mul₂_assoc]⟩

theorem mem_spanSingleton_iff {a x : H} :
    x ∈ spanSingleton (m := m) (n := n) a ↔ ∃ r : H, x = mul₂ r a := Iff.rfl
theorem mem_spanSingleton_iff_mulN {a x : H} :
    x ∈ spanSingleton (m := m) (n := n) a ↔
      ∃ r : H, x = HyperMulN.mulN (pairTuple (k := n) r a 1) := Iff.rfl
theorem spanSingleton_eq_span (a : H) : spanSingleton (m := m) (n := n) a = span {a} :=
  le_antisymm (fun _ ⟨r, hr⟩ ↦ hr ▸ (span {a}).mul₂_mem_left r (subset_span rfl))
    (span_le.mpr (Set.singleton_subset_iff.mpr ⟨1, (one_mul₂ a).symm⟩))
theorem spanSingleton_le_iff {a : H} {I : NaryHyperideal m n H} :
    spanSingleton (m := m) (n := n) a ≤ I ↔ a ∈ I := by
  rw [spanSingleton_eq_span, span_le, Set.singleton_subset_iff]; rfl
@[simp] theorem self_mem_spanSingleton (a : H) :
    a ∈ spanSingleton (m := m) (n := n) a := ⟨1, (one_mul₂ a).symm⟩
theorem mulNSet_spanSingleton_subset (x : Fin n → H) :
    mulNSet (fun i ↦ (spanSingleton (m := m) (n := n) (x i) : Set H)) ⊆
      (spanSingleton (m := m) (n := n) (HyperMulN.mulN x) : Set H) := by
  classical
  rintro z hz; rcases mem_mulNSet_iff.mp hz with ⟨y, hy, rfl⟩
  choose r hr using hy; rw [show y = fun i ↦ mul₂ (r i) (x i) from funext hr, mulN_fun_mul₂]
  exact ⟨HyperMulN.mulN r, rfl⟩
theorem eq_top_iff_one_mem {I : NaryHyperideal m n H} : I = ⊤ ↔ (1 : H) ∈ I :=
  ⟨fun h ↦ h ▸ trivial, fun h1 ↦ SetLike.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by simpa only [mul₂_one] using I.mul₂_mem_left x h1⟩⟩

/-- Multiplicative invertibility in a commutative Krasner $(m, n)$-hyperring. -/
@[expose] def IsInvertible (a : H) : Prop := ∃ b : H, mul₂ a b = 1
lemma isInvertible_def (a : H) : IsInvertible (m := m) (n := n) a = ∃ b : H, mul₂ a b = 1 := rfl
@[grind =] lemma isInvertible_iff {a : H} :
    IsInvertible (m := m) (n := n) a ↔ ∃ b : H, mul₂ a b = 1 := Iff.rfl
theorem isInvertible_iff_mulN {a : H} :
    IsInvertible (m := m) (n := n) a ↔
      ∃ b : H, HyperMulN.mulN (pairTuple (k := n) a b 1) = 1 := Iff.rfl
theorem spanSingleton_eq_top_iff_isInvertible {a : H} :
    spanSingleton (m := m) (n := n) a = ⊤ ↔ IsInvertible (m := m) (n := n) a := by
  rw [eq_top_iff_one_mem, mem_spanSingleton_iff, isInvertible_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, (mul₂_comm a r).trans hr.symm⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, hr.symm.trans (mul₂_comm a r)⟩⟩

/-- A hyperideal is maximal if it is a coatom in `NaryHyperideal m n H`. -/
@[expose] def IsMaximal (M : NaryHyperideal m n H) : Prop := IsCoatom M
lemma isMaximal_def (M : NaryHyperideal m n H) : M.IsMaximal = IsCoatom M := rfl
@[grind =] theorem isMaximal_iff {M : NaryHyperideal m n H} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : NaryHyperideal m n H, M < J → J = ⊤ := Iff.rfl

/-- Every proper hyperideal of a commutative Krasner $(m, n)$-hyperring lies in a maximal one. -/
theorem exists_le_isMaximal {I : NaryHyperideal m n H} (hI : I ≠ ⊤) :
    ∃ M : NaryHyperideal m n H, M.IsMaximal ∧ I ≤ M :=
  NaryAddSubhypergroup.exists_le_isCoatom (fun J ↦ (1 : H) ∈ J) (fun _ ↦ eq_top_iff_one_mem)
    (fun c hc hchain _ hJ₀ ↦ ⟨⟨NaryAddSubhypergroup.chainUnion c
        NaryHyperideal.toNaryAddSubhypergroup (fun _ hi _ hj ↦ hchain.total hi hj) hJ₀,
      fun i _ ha ↦ let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
        Set.mem_iUnion₂.mpr ⟨J, hJ, J.mulN_mem i haJ⟩⟩,
      fun h1 ↦ let ⟨J, hJ, h1J⟩ := Set.mem_iUnion₂.mp h1; hc J hJ (eq_top_iff_one_mem.mpr h1J),
      fun J hJ _ hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJ, hx⟩⟩) hI

/-- A hyperideal `P` is prime if `P ≠ ⊤` and `mulNSet (I ·) ⊆ P` implies `I i ≤ P` for some `i`. -/
@[expose] def IsPrime (P : NaryHyperideal m n H) : Prop :=
  P ≠ ⊤ ∧ ∀ I : Fin n → NaryHyperideal m n H,
    mulNSet (fun i ↦ (I i : Set H)) ⊆ (P : Set H) → ∃ i : Fin n, I i ≤ P
lemma isPrime_def (P : NaryHyperideal m n H) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ I : Fin n → NaryHyperideal m n H,
      mulNSet (fun i ↦ (I i : Set H)) ⊆ (P : Set H) → ∃ i : Fin n, I i ≤ P) := rfl
@[grind =] theorem isPrime_iff {P : NaryHyperideal m n H} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ I : Fin n → NaryHyperideal m n H,
      mulNSet (fun i ↦ (I i : Set H)) ⊆ (P : Set H) → ∃ i : Fin n, I i ≤ P := Iff.rfl
theorem IsPrime.ne_top {P : NaryHyperideal m n H} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- Elementwise $n$-ary characterization of prime hyperideals. -/
theorem isPrime_iff_forall_mem {P : NaryHyperideal m n H} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ x : Fin n → H, HyperMulN.mulN x ∈ P → ∃ i : Fin n, x i ∈ P := by
  classical
  constructor
  · rintro ⟨hP, hmul⟩; refine ⟨hP, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := hmul (fun i ↦ spanSingleton (x i))
      ((mulNSet_spanSingleton_subset x).trans (spanSingleton_le_iff.mpr hx))
    exact ⟨i, spanSingleton_le_iff.mp hi⟩
  · rintro ⟨hP, hmem⟩; refine ⟨hP, fun I hsub ↦ ?_⟩; by_contra hnot; push Not at hnot
    choose x hxI hxP using fun i ↦ Set.not_subset.mp (hnot i)
    obtain ⟨i, hi⟩ := hmem x (hsub (mem_mulNSet_iff.mpr ⟨x, hxI, rfl⟩)); exact hxP i hi

/-- Binary characterization of prime hyperideals via `mul₂`. -/
theorem isPrime_iff_mul₂ {P : NaryHyperideal m n H} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : H, mul₂ a b ∈ P → a ∈ P ∨ b ∈ P := by
  rw [isPrime_iff_forall_mem]; constructor
  · rintro ⟨hP, hmem⟩; refine ⟨hP, fun a b hab ↦ ?_⟩
    obtain ⟨i, hi⟩ := hmem (pairTuple (k := n) a b 1) hab; simp only [pairTuple_apply] at hi
    split_ifs at hi
    · exact .inl hi
    · exact .inr hi
    · exact absurd (eq_top_iff_one_mem.mpr hi) hP
  · rintro ⟨hP, hmul₂⟩; refine ⟨hP, fun x hx ↦ ?_⟩; rw [mulN_eq_listProd] at hx
    have hlist : ∀ l : List H, listProd₂ l ∈ P → ∃ y ∈ l, y ∈ P := fun l ↦ by
      induction l with
      | nil => intro h1; exact absurd (eq_top_iff_one_mem.mpr h1) hP
      | cons a as ih =>
        intro ha; rcases hmul₂ a (listProd₂ as) ha with haP | hasP
        · exact ⟨a, List.mem_cons_self, haP⟩
        · obtain ⟨y, hy, hyP⟩ := ih hasP; exact ⟨y, List.mem_cons_of_mem a hy, hyP⟩
    obtain ⟨y, hy, hyP⟩ := hlist (List.ofFn x) hx
    rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩; exact ⟨i, hyP⟩

theorem IsPrime.mul₂_mem {P : NaryHyperideal m n H} (hP : P.IsPrime) {a b : H}
    (h : mul₂ a b ∈ P) : a ∈ P ∨ b ∈ P := (isPrime_iff_mul₂.mp hP).2 a b h

theorem IsPrime.or_of_inf_le {P : NaryHyperideal m n H} (hP : P.IsPrime)
    (h : I ⊓ J ≤ P) : I ≤ P ∨ J ≤ P := by
  by_contra hnot; push Not at hnot
  obtain ⟨a, haI, haP⟩ := Set.not_subset.mp hnot.1
  obtain ⟨b, hbJ, hbP⟩ := Set.not_subset.mp hnot.2
  exact (hP.mul₂_mem (h ⟨I.mul₂_mem_right b haI, J.mul₂_mem_left a hbJ⟩)).elim haP hbP

/-- Every maximal hyperideal is prime. -/
theorem IsMaximal.isPrime {M : NaryHyperideal m n H} (hM : M.IsMaximal) : M.IsPrime := by
  rw [isPrime_iff_mul₂]; refine ⟨hM.1, fun a b hab ↦ ?_⟩
  by_cases ha : a ∈ M
  · exact .inl ha
  · right
    have hlt : M < M ⊔ spanSingleton a := lt_of_le_of_ne le_sup_left
      fun h ↦ ha (h ▸ (le_sup_right : spanSingleton a ≤ M ⊔ spanSingleton a)
        (self_mem_spanSingleton a))
    rcases mem_sup_iff.mp (hM.2 _ hlt ▸ trivial : (1 : H) ∈ M ⊔ spanSingleton a) with
      ⟨u, hu, _, ⟨r, rfl⟩, h1uv⟩
    have h2 : mul₂ (mul₂ r a) b = mul₂ r (mul₂ a b) := mul₂_assoc r a b
    exact M.pairSum_subset (M.mul₂_mem_right b hu) (h2 ▸ M.mul₂_mem_left r hab)
      (by simpa only [one_mul₂] using pairSum_mul₂_mem (r := b) h1uv)

/-- Radical `radical I` of a hyperideal `I`. -/
@[expose] def radical (I : NaryHyperideal m n H) : NaryHyperideal m n H :=
  sInf {P : NaryHyperideal m n H | P.IsPrime ∧ I ≤ P}
lemma radical_def (I : NaryHyperideal m n H) :
    radical I = sInf {P : NaryHyperideal m n H | P.IsPrime ∧ I ≤ P} := rfl
section nilradical
omit [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
/-- Nilradical of `H`: the radical of `⊥`. -/
@[expose] def nilradical (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H]
    [CommKrasnerNaryHyperring m n H] : NaryHyperideal m n H := radical (⊥ : NaryHyperideal m n H)
end nilradical
lemma nilradical_def : nilradical m n H = radical (⊥ : NaryHyperideal m n H) := rfl
theorem le_radical {I : NaryHyperideal m n H} : I ≤ radical I := le_sInf fun _ ⟨_, hIP⟩ ↦ hIP
theorem radical_mono {I J : NaryHyperideal m n H} (h : I ≤ J) : radical I ≤ radical J :=
  sInf_le_sInf fun _ ⟨hP, hJP⟩ ↦ ⟨hP, h.trans hJP⟩
theorem radical_le_iff {I P : NaryHyperideal m n H} (hP : P.IsPrime) : radical I ≤ P ↔ I ≤ P :=
  ⟨le_radical.trans, fun h ↦ sInf_le ⟨hP, h⟩⟩
theorem IsPrime.radical_eq {P : NaryHyperideal m n H} (hP : P.IsPrime) : radical P = P :=
  le_antisymm (sInf_le ⟨hP, le_rfl⟩) le_radical
theorem radical_inf (I J : NaryHyperideal m n H) : radical (I ⊓ J) = radical I ⊓ radical J :=
  le_antisymm (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right))
    (le_sInf fun _ ⟨hP, hIJP⟩ ↦ (hP.or_of_inf_le hIJP).elim
      (fun hIP ↦ inf_le_left.trans ((radical_le_iff hP).mpr hIP))
      (fun hJP ↦ inf_le_right.trans ((radical_le_iff hP).mpr hJP)))
@[simp] theorem radical_radical (I : NaryHyperideal m n H) : radical (radical I) = radical I :=
  le_antisymm (le_sInf fun _ ⟨hP, hIP⟩ ↦ sInf_le ⟨hP, sInf_le ⟨hP, hIP⟩⟩) le_radical
@[simp] theorem radical_top : radical (⊤ : NaryHyperideal m n H) = ⊤ := eq_top_iff.mpr le_radical

/-- Power characterization of membership in `radical I` via `mul₂Pow`. -/
theorem mem_radical_iff_mul₂Pow {I : NaryHyperideal m n H} {x : H} :
    x ∈ radical I ↔ ∃ t : ℕ, mul₂Pow x t ∈ I := by
  constructor
  · intro hx; by_contra hnone; push Not at hnone
    let 𝒮 : Set (NaryHyperideal m n H) := {J | I ≤ J ∧ ∀ t : ℕ, mul₂Pow x t ∉ J}
    obtain ⟨P, _, hmax⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hchain J₀ hJ₀ ↦
      ⟨⟨NaryAddSubhypergroup.chainUnion c NaryHyperideal.toNaryAddSubhypergroup
          (fun _ hi _ hj ↦ hchain.total hi hj) hJ₀,
        fun i _ ha ↦ let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
          Set.mem_iUnion₂.mpr ⟨J, hJ, J.mulN_mem i haJ⟩⟩,
        ⟨(hc hJ₀).1.trans fun y hy ↦ Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, hy⟩,
          fun t ht ↦ let ⟨J, hJ, htJ⟩ := Set.mem_iUnion₂.mp ht; (hc hJ).2 t htJ⟩,
        fun J hJ y hy ↦ Set.mem_iUnion₂.mpr ⟨J, hJ, hy⟩⟩) I ⟨le_rfl, hnone⟩
    have hPprime : P.IsPrime := by
      rw [isPrime_iff_mul₂]; refine ⟨fun htop ↦ hmax.prop.2 0 (htop ▸ trivial), fun a b hab ↦ ?_⟩
      by_contra hnot; push Not at hnot
      have hsp : ∀ u, u ∉ P → ∃ s p r, p ∈ P ∧ mul₂Pow x s ∈ pairSum p (mul₂ r u) := by
        intro u hu
        have hm : P ⊔ spanSingleton u ∉ 𝒮 := fun hmem ↦ hu ((hmax.eq_of_le hmem le_sup_left).symm ▸
          (le_sup_right : spanSingleton u ≤ P ⊔ spanSingleton u) (self_mem_spanSingleton u))
        simp only [𝒮, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hm
        obtain ⟨s, hs⟩ := hm (hmax.prop.1.trans le_sup_left)
        rcases mem_sup_iff.mp hs with ⟨p, hp, _, ⟨r, rfl⟩, hxs⟩; exact ⟨s, p, r, hp, hxs⟩
      obtain ⟨s, p₁, r₁, hp₁, hxs⟩ := hsp a hnot.1; obtain ⟨t, p₂, r₂, hp₂, hxt⟩ := hsp b hnot.2
      have hrab : mul₂ (mul₂ r₁ a) (mul₂ r₂ b) ∈ P := by
        rw [show mul₂ (mul₂ r₁ a) (mul₂ r₂ b) = mul₂ (mul₂ r₁ r₂) (mul₂ a b) by
          rw [mul₂_assoc, ← mul₂_assoc a r₂ b, mul₂_comm a r₂, mul₂_assoc r₂ a b, ← mul₂_assoc]]
        exact P.mul₂_mem_left _ hab
      exact hmax.prop.2 (s + t) (mul₂Pow_add x s t ▸ P.pairSum_subset (P.mul₂_mem_right _ hp₁)
        (P.pairSum_subset (P.mul₂_mem_left _ hp₂) hrab (mul₂_pairSum_mem hxt))
        (pairSum_mul₂_mem hxs))
    have hxP : x ∈ P := by
      rw [radical_def, ← SetLike.mem_coe, coe_sInf] at hx
      exact Set.mem_iInter₂.mp hx P ⟨hPprime, hmax.prop.1⟩
    exact hmax.prop.2 1 (by simpa only [mul₂Pow_one] using hxP)
  · rintro ⟨t, ht⟩; rw [radical_def, ← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]
    intro P ⟨hP, hIP⟩; have htP : mul₂Pow x t ∈ P := hIP ht; clear ht
    induction t with
    | zero => exact absurd (eq_top_iff_one_mem.mpr htP) hP.ne_top
    | succ t ih => exact (hP.mul₂_mem htP).elim id ih

/-- $n$-ary and iterated-product characterization of membership in `radical I`. -/
theorem mem_radical_iff {I : NaryHyperideal m n H} {x : H} :
    x ∈ radical I ↔
      (∃ t, 1 ≤ t ∧ t ≤ n ∧ HyperMulN.mulN (repPrefix (k := n) t x 1) ∈ I) ∨
        (∃ l, mulNIter (n := n) l (fun _ ↦ x) ∈ I) := by
  have hn := two_le_n (m := m) (n := n) (H := H); rw [mem_radical_iff_mul₂Pow]
  refine ⟨fun ⟨k, hk⟩ ↦ .inr ⟨k, ?_⟩, ?_⟩
  · rw [mulNIter_const_eq_mul₂Pow]
    have hle : k ≤ k * (n - 1) := Nat.le_mul_of_pos_right k (by omega)
    rw [show k * (n - 1) + 1 = k + (k * (n - 1) + 1 - k) by omega, mul₂Pow_add]
    exact I.mul₂_mem_right _ hk
  · rintro (⟨t, _, ht, hmem⟩ | ⟨l, hmem⟩)
    · rw [mulN_repPrefix_eq_mul₂Pow ht] at hmem; exact ⟨t, hmem⟩
    · rw [mulNIter_const_eq_mul₂Pow] at hmem; exact ⟨l * (n - 1) + 1, hmem⟩

theorem mem_nilradical_iff_mul₂Pow {x : H} :
    x ∈ nilradical m n H ↔ ∃ t : ℕ, mul₂Pow x t = 0 := by
  simp only [nilradical_def, mem_radical_iff_mul₂Pow, mem_bot]

theorem mem_nilradical_iff {x : H} :
    x ∈ nilradical m n H ↔
      (∃ t, 1 ≤ t ∧ t ≤ n ∧ HyperMulN.mulN (repPrefix (k := n) t x 1) = 0) ∨
        (∃ l, mulNIter (n := n) l (fun _ ↦ x) = 0) := by
  simp only [nilradical_def, mem_radical_iff, mem_bot]

/-- A hyperideal `I` is primary if `I ≠ ⊤` and whenever `mulN x ∈ I`, for every `i` either
`x i ∈ I` or `mulN (update x i 1) ∈ radical I`. -/
@[expose] def IsPrimary (I : NaryHyperideal m n H) : Prop :=
  I ≠ ⊤ ∧ ∀ x : Fin n → H, HyperMulN.mulN x ∈ I →
    ∀ i : Fin n, x i ∈ I ∨ HyperMulN.mulN (Function.update x i 1) ∈ radical I
lemma isPrimary_def (I : NaryHyperideal m n H) :
    I.IsPrimary = (I ≠ ⊤ ∧ ∀ x : Fin n → H, HyperMulN.mulN x ∈ I →
      ∀ i : Fin n, x i ∈ I ∨ HyperMulN.mulN (Function.update x i 1) ∈ radical I) := rfl
@[grind =] theorem isPrimary_iff {I : NaryHyperideal m n H} :
    I.IsPrimary ↔ I ≠ ⊤ ∧ ∀ x : Fin n → H, HyperMulN.mulN x ∈ I →
      ∀ i : Fin n, x i ∈ I ∨ HyperMulN.mulN (Function.update x i 1) ∈ radical I := Iff.rfl

/-- The radical of any primary hyperideal is prime. -/
theorem IsPrimary.isPrime_radical {I : NaryHyperideal m n H} (hI : I.IsPrimary) :
    (radical I).IsPrime := by
  have hn := two_le_n (m := m) (n := n) (H := H); rw [isPrime_iff_mul₂]
  refine ⟨fun htop ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases mem_radical_iff_mul₂Pow.mp (htop ▸ trivial : (1 : H) ∈ radical I) with ⟨t, ht⟩
    rw [mul₂Pow_one_left] at ht; exact hI.1 (eq_top_iff_one_mem.mpr ht)
  · rcases mem_radical_iff_mul₂Pow.mp hab with ⟨t, ht⟩; rw [mul₂_mul₂Pow] at ht
    have hbin : ∀ u v : H, mul₂ u v ∈ I → u ∈ I ∨ v ∈ radical I := fun u v huv ↦ by
      have hprim := hI.2 (pairTuple (k := n) u v 1) huv ⟨0, by omega⟩
      have h1 : Function.update (pairTuple (k := n) u v (1 : H)) ⟨0, by omega⟩ 1 =
          Function.update (fun _ : Fin n ↦ (1 : H)) ⟨1, by omega⟩ v := by
        ext j; simp only [Function.update_apply, pairTuple_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | exfalso; omega
      rwa [show pairTuple (k := n) u v (1 : H) ⟨0, by omega⟩ = u from rfl, h1,
        mulN_update_one] at hprim
    rcases hbin (mul₂Pow a t) (mul₂Pow b t) ht with ha | hb
    · exact .inl (mem_radical_iff_mul₂Pow.mpr ⟨t, ha⟩)
    · rcases mem_radical_iff_mul₂Pow.mp hb with ⟨s, hs⟩
      rw [← mul₂Pow_mul] at hs; exact .inr (mem_radical_iff_mul₂Pow.mpr ⟨t * s, hs⟩)

section domain
omit [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
/-- A commutative Krasner $(m, n)$-hyperring is a hyperintegral domain if `⊥` is prime. -/
@[expose] def IsHyperintegralDomain (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H]
    [CommKrasnerNaryHyperring m n H] : Prop := (⊥ : NaryHyperideal m n H).IsPrime
end domain
lemma isHyperintegralDomain_def :
    IsHyperintegralDomain m n H = (⊥ : NaryHyperideal m n H).IsPrime := rfl
@[grind =] theorem isHyperintegralDomain_iff :
    IsHyperintegralDomain m n H ↔
      (1 : H) ≠ 0 ∧ ∀ x : Fin n → H, HyperMulN.mulN x = 0 → ∃ i : Fin n, x i = 0 := by
  rw [isHyperintegralDomain_def, isPrime_iff_forall_mem, ne_eq, eq_top_iff_one_mem, mem_bot]
  simp only [mem_bot]
theorem isHyperintegralDomain_iff_mul₂ :
    IsHyperintegralDomain m n H ↔ (1 : H) ≠ 0 ∧ ∀ a b : H, mul₂ a b = 0 → a = 0 ∨ b = 0 := by
  rw [isHyperintegralDomain_def, isPrime_iff_mul₂, ne_eq, eq_top_iff_one_mem, mem_bot]
  simp only [mem_bot]
/-- In any hyperintegral domain, the nilradical vanishes (`nilradical = ⊥`). -/
theorem IsHyperintegralDomain.nilradical_eq_bot (hH : IsHyperintegralDomain m n H) :
    nilradical m n H = ⊥ := IsPrime.radical_eq hH

end NaryHyperideal

/-! ### Section 5: Transfers (`NaryKrasner`, `KrasnerNaryBinary`, `Prod`) and Witnesses -/

private lemma hyperideal_isPrime_iff_mul {R : Type*} [CommKrasnerHyperring R]
    {P : Hyperideal R} : P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P := by
  constructor
  · rintro ⟨hP, hmul⟩; refine ⟨hP, fun a b hab ↦ ?_⟩
    let mkP (u : R) : Hyperideal R :=
      ⟨⟨{z : R | ∃ r : R, z = r * u}, ⟨0, (zero_mul u).symm⟩,
        fun {x y} ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ z hz ↦ by
          rw [hr₁, hr₂, ← NonUnitalKrasnerHyperring.hadd_mul] at hz
          rcases hz with ⟨w, _, hw⟩; exact ⟨w, hw.symm⟩,
        fun {x} ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, neg_mul]⟩⟩,
        fun s {x} ⟨r, hr⟩ ↦ ⟨s * r, by rw [hr, mul_assoc]⟩,
        fun {x} s ⟨r, hr⟩ ↦ ⟨r * s, by rw [hr, mul_assoc, mul_comm u s, ← mul_assoc]⟩⟩
    have hIJ : mkP a * mkP b ≤ P := fun z ⟨l, _, hl, hz⟩ ↦ P.haddList_subset (fun w hw ↦ by
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      rcases (hl p hp).1 with ⟨r, hr⟩; rcases (hl p hp).2 with ⟨s, hs⟩
      rw [hr, hs, show r * a * (s * b) = (r * s) * (a * b) by
        rw [mul_assoc, ← mul_assoc a s b, mul_comm a s, mul_assoc s a b, ← mul_assoc]]
      exact P.mul_left_mem _ hab) hz
    exact (hmul hIJ).elim (fun h ↦ .inl (h ⟨1, (one_mul a).symm⟩))
      (fun h ↦ .inr (h ⟨1, (one_mul b).symm⟩))
  · rintro ⟨hP, hmul⟩; refine ⟨hP, fun I J hIJ ↦ ?_⟩; by_contra hnot; push Not at hnot
    obtain ⟨a, haI, haP⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b, hbJ, hbP⟩ := Set.not_subset.mp hnot.2
    exact (hmul a b (hIJ ⟨[(a, b)], List.cons_ne_nil _ _, fun p hp ↦ by
      rw [List.mem_singleton] at hp; subst hp; exact ⟨haI, hbJ⟩, by simp⟩)).elim haP hbP

private lemma orderIso_isCoatom_iff {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (htop : ∀ a : α, e a = ⊤ ↔ a = ⊤) {a : α} : IsCoatom (e a) ↔ IsCoatom a :=
  ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun ha ↦ hne ((htop a).mpr ha),
      fun b hab ↦ (htop b).mp (hmax (e b) (e.lt_iff_lt.mpr hab))⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨fun hea ↦ hne ((htop a).mp hea), fun b hba ↦ by
      have hlt : a < e.symm b := by rw [← e.symm_apply_apply a]; exact e.symm.lt_iff_lt.mpr hba
      rw [← e.apply_symm_apply b, hmax (e.symm b) hlt]; exact (htop ⊤).mpr rfl⟩⟩

namespace NaryKrasner
open CanonicalNaryHypergroup CommKrasnerNaryHyperring

theorem mem_pairSum_iff {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] {a b z : NaryKrasner m n R} :
    z ∈ pairSum a b ↔ z.val ∈ HyperAdd.hadd a.val b.val := by
  have hm : 2 ≤ m := Fact.out; rw [pairSum_def, NaryKrasner.mem_haddN_iff]
  have hof : (List.ofFn fun i : Fin m ↦ (pairTuple (k := m) a b 0 i).val) =
      [a.val, b.val] ++ List.replicate (m - 2) (0 : R) :=
    List.ext_getElem (by simp; omega) fun i _ _ ↦ by
      rw [List.getElem_ofFn, pairTuple_apply]
      cases i with | zero => simp | succ k => cases k with | zero => simp | succ _ =>
        simp [List.getElem_replicate]
  have hrep0 : ∀ r : ℕ, haddList (List.replicate r (0 : R)) = {0} := fun r ↦ by
    induction r with | zero => rfl | succ r ih =>
      rw [List.replicate_succ, Polygroup.haddList_cons, ih, haddLeft_singleton, Polygroup.zero_hadd]
  rw [hof, List.cons_append, List.cons_append, List.nil_append, Polygroup.haddList_cons,
    Polygroup.haddList_cons, hrep0 (m - 2), haddLeft_singleton, Polygroup.hadd_zero,
    haddLeft_singleton]

private lemma list_prod_mem_hyperideal {R : Type*} [CommKrasnerHyperring R] (I : Hyperideal R) :
    ∀ {l : List R}, (∃ y ∈ l, y ∈ I) → l.prod ∈ I
  | [], ⟨_, hy, _⟩ => absurd hy List.not_mem_nil
  | a :: as, ⟨y, hy, hyI⟩ => by
    rw [List.prod_cons]; rcases List.mem_cons.mp hy with rfl | hyas
    · exact I.mul_right_mem as.prod hyI
    · exact I.mul_left_mem a (list_prod_mem_hyperideal I ⟨y, hyas, hyI⟩)

/-- Order isomorphism between `Hyperideal R` and `NaryHyperideal m n (NaryKrasner m n R)`. -/
@[expose] def hyperidealOrderIso {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    Hyperideal R ≃o NaryHyperideal m n (NaryKrasner m n R) where
  toFun I :=
    { carrier := {x : NaryKrasner m n R | x.val ∈ I}, zero_mem' := I.zero_mem
      haddN_subset' := fun {x} hx z hz ↦ I.haddList_subset (fun y hy ↦ by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩; exact hx i) (mem_haddN_iff.mp hz)
      neg_mem' := fun ha ↦ I.neg_mem ha
      mulN_mem' := fun i {a} ha ↦ by
        change (HyperMulN.mulN a).val ∈ I; rw [val_mulN]
        exact list_prod_mem_hyperideal I ⟨(a i).val, List.mem_ofFn.mpr ⟨i, rfl⟩, ha⟩ }
  invFun J :=
    { carrier := {r : R | (⟨r⟩ : NaryKrasner m n R) ∈ J}, zero_mem' := J.zero_mem
      hadd_subset' := fun ha hb _ hz ↦ J.pairSum_subset ha hb
        (mem_pairSum_iff (n := n).mpr hz)
      neg_mem' := fun ha ↦ J.neg_mem ha
      mul_left_mem' := fun r {a} ha ↦ by
        change (⟨r * a⟩ : NaryKrasner m n R) ∈ J; rw [← mul₂_eq ⟨r⟩ ⟨a⟩]
        exact J.mul₂_mem_left ⟨r⟩ ha
      mul_right_mem' := fun {a} r ha ↦ by
        change (⟨a * r⟩ : NaryKrasner m n R) ∈ J; rw [← mul₂_eq ⟨a⟩ ⟨r⟩]
        exact J.mul₂_mem_right ⟨r⟩ ha }
  left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := ⟨fun h a ha ↦ @h ⟨a⟩ ha, fun h _ hx ↦ h hx⟩

@[simp, grind =] theorem mem_hyperidealOrderIso {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (I : Hyperideal R) (x : NaryKrasner m n R) :
    x ∈ hyperidealOrderIso (m := m) (n := n) I ↔ x.val ∈ I := Iff.rfl
private lemma hyperidealOrderIso_eq_top_iff {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (I : Hyperideal R) :
    hyperidealOrderIso (m := m) (n := n) I = ⊤ ↔ I = ⊤ :=
  ⟨fun h ↦ Hyperideal.eq_top_iff_one_mem.mpr
      ((mem_hyperidealOrderIso I 1).mp (h ▸ NaryHyperideal.mem_top 1)),
    fun h ↦ NaryHyperideal.eq_top_iff_one_mem.mpr
      ((mem_hyperidealOrderIso I 1).mpr (h ▸ Hyperideal.mem_top 1))⟩
theorem isPrime_hyperidealOrderIso_iff {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] {I : Hyperideal R} :
    (hyperidealOrderIso (m := m) (n := n) I).IsPrime ↔ I.IsPrime := by
  rw [NaryHyperideal.isPrime_iff_mul₂, hyperideal_isPrime_iff_mul]
  have htop := hyperidealOrderIso_eq_top_iff (m := m) (n := n) I
  refine ⟨fun ⟨hne, hmul⟩ ↦ ⟨htop.not.mp hne, fun a b hab ↦
      hmul ⟨a⟩ ⟨b⟩ (by simpa only [mem_hyperidealOrderIso, mul₂_eq] using hab)⟩,
    fun ⟨hne, hmul⟩ ↦ ⟨htop.not.mpr hne, fun x y hxy ↦ ?_⟩⟩
  rw [mem_hyperidealOrderIso, mul₂_eq] at hxy; exact hmul x.val y.val hxy
theorem isMaximal_hyperidealOrderIso_iff {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] {I : Hyperideal R} :
    (hyperidealOrderIso (m := m) (n := n) I).IsMaximal ↔ I.IsMaximal := by
  rw [NaryHyperideal.isMaximal_def, Hyperideal.isMaximal_def]
  exact orderIso_isCoatom_iff (hyperidealOrderIso (m := m) (n := n) (R := R))
    (hyperidealOrderIso_eq_top_iff (m := m) (n := n))
theorem mem_nilradical_naryKrasner_iff {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] {x : NaryKrasner m n R} :
    x ∈ NaryHyperideal.nilradical m n (NaryKrasner m n R) ↔ ∃ t : ℕ, x.val ^ t = 0 := by
  rw [NaryHyperideal.mem_nilradical_iff_mul₂Pow]
  simp only [mul₂Pow_eq, NaryKrasner.ext_iff, val_zero]
end NaryKrasner

namespace KrasnerNaryBinary
section Transfer
open scoped KrasnerNaryBinary
/-- Order isomorphism between `Hyperideal R` and `NaryHyperideal 2 2 R`. -/
@[expose] def hyperidealOrderIso {R : Type*} [CommKrasnerHyperring R] :
    Hyperideal R ≃o NaryHyperideal 2 2 R where
  toFun I :=
    { carrier := (I : Set R), zero_mem' := I.zero_mem
      haddN_subset' := fun {x} hx _ hz ↦ by
        rw [haddN_eq] at hz; exact I.hadd_subset (hx 0) (hx 1) hz
      neg_mem' := fun ha ↦ I.neg_mem ha
      mulN_mem' := fun i {a} ha ↦ by
        rw [mulN_eq]; fin_cases i; exacts [I.mul_right_mem (a 1) ha, I.mul_left_mem (a 0) ha] }
  invFun J :=
    { carrier := (J : Set R), zero_mem' := J.zero_mem
      hadd_subset' := fun ha hb _ hz ↦ J.pairSum_subset ha hb (by
        rw [CanonicalNaryHypergroup.mem_pairSum_iff, haddN_eq]
        simpa only [pairTuple_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using hz)
      neg_mem' := fun ha ↦ J.neg_mem ha
      mul_left_mem' := fun r {a} ha ↦ by rw [← mul₂_eq r a]; exact J.mul₂_mem_left r ha
      mul_right_mem' := fun {a} r ha ↦ by rw [← mul₂_eq a r]; exact J.mul₂_mem_right r ha }
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl
@[simp, grind =] theorem mem_hyperidealOrderIso {R : Type*} [CommKrasnerHyperring R]
    (I : Hyperideal R) (x : R) : x ∈ hyperidealOrderIso I ↔ x ∈ I := Iff.rfl
private lemma hyperidealOrderIso_eq_top_iff {R : Type*} [CommKrasnerHyperring R]
    (I : Hyperideal R) : hyperidealOrderIso I = ⊤ ↔ I = ⊤ :=
  ⟨fun h ↦ Hyperideal.eq_top_iff_one_mem.mpr
      ((mem_hyperidealOrderIso I 1).mp (h ▸ NaryHyperideal.mem_top 1)),
    fun h ↦ NaryHyperideal.eq_top_iff_one_mem.mpr
      ((mem_hyperidealOrderIso I 1).mpr (h ▸ Hyperideal.mem_top 1))⟩
theorem isPrime_hyperidealOrderIso_iff {R : Type*} [CommKrasnerHyperring R]
    {I : Hyperideal R} : (hyperidealOrderIso I).IsPrime ↔ I.IsPrime := by
  rw [NaryHyperideal.isPrime_iff_mul₂, hyperideal_isPrime_iff_mul]
  simp only [ne_eq, hyperidealOrderIso_eq_top_iff, mem_hyperidealOrderIso, mul₂_eq]
theorem isMaximal_hyperidealOrderIso_iff {R : Type*} [CommKrasnerHyperring R]
    {I : Hyperideal R} : (hyperidealOrderIso I).IsMaximal ↔ I.IsMaximal := by
  rw [NaryHyperideal.isMaximal_def, Hyperideal.isMaximal_def]
  exact orderIso_isCoatom_iff (hyperidealOrderIso (R := R)) hyperidealOrderIso_eq_top_iff
theorem mem_nilradical_iff {R : Type*} [CommKrasnerHyperring R] {x : R} :
    x ∈ NaryHyperideal.nilradical 2 2 R ↔ ∃ t : ℕ, x ^ t = 0 := by
  rw [NaryHyperideal.mem_nilradical_iff_mul₂Pow]; simp only [mul₂Pow_eq]
end Transfer
end KrasnerNaryBinary

namespace NaryHyperideal
open CanonicalNaryHypergroup CommKrasnerNaryHyperring
section Prod
variable {m n : ℕ} {H₁ H₂ : Type*} [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂]
  [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂]

/-- Product hyperideal `I₁.prod I₂` inside `H₁ × H₂`. -/
@[expose] def prod (I₁ : NaryHyperideal m n H₁) (I₂ : NaryHyperideal m n H₂) :
    NaryHyperideal m n (H₁ × H₂) where
  carrier := {p : H₁ × H₂ | p.1 ∈ I₁ ∧ p.2 ∈ I₂}; zero_mem' := ⟨I₁.zero_mem, I₂.zero_mem⟩
  haddN_subset' {x} hx p hp := by
    rw [prod_mem_haddN_iff] at hp
    exact ⟨I₁.haddN_subset (fun i ↦ (hx i).1) hp.1, I₂.haddN_subset (fun i ↦ (hx i).2) hp.2⟩
  neg_mem' {a} ha := ⟨I₁.neg_mem ha.1, I₂.neg_mem ha.2⟩
  mulN_mem' i {a} ha := by rw [prod_mulN_eq]; exact ⟨I₁.mulN_mem i ha.1, I₂.mulN_mem i ha.2⟩

@[simp, grind =] theorem mem_prod {I₁ : NaryHyperideal m n H₁} {I₂ : NaryHyperideal m n H₂}
    {p : H₁ × H₂} : p ∈ prod I₁ I₂ ↔ p.1 ∈ I₁ ∧ p.2 ∈ I₂ := Iff.rfl
theorem prod_eq_top_iff {I₁ : NaryHyperideal m n H₁} {I₂ : NaryHyperideal m n H₂} :
    prod I₁ I₂ = ⊤ ↔ I₁ = ⊤ ∧ I₂ = ⊤ := by
  rw [eq_top_iff_one_mem, eq_top_iff_one_mem, eq_top_iff_one_mem, mem_prod]; rfl
/-- Every hyperideal of a product `H₁ × H₂` is a product `I₁.prod I₂`. -/
theorem exists_eq_prod (I : NaryHyperideal m n (H₁ × H₂)) :
    ∃ (I₁ : NaryHyperideal m n H₁) (I₂ : NaryHyperideal m n H₂), I = prod I₁ I₂ := by
  let I₁ : NaryHyperideal m n H₁ :=
    { carrier := {x : H₁ | (x, (0 : H₂)) ∈ I}, zero_mem' := I.zero_mem
      haddN_subset' := fun {x} hx _ hz ↦
        I.haddN_subset hx (prod_mem_haddN_iff.mpr ⟨hz, zero_mem_haddN_zero⟩)
      neg_mem' := fun {a} ha ↦ by
        change (-a, (0 : H₂)) ∈ I
        rw [← CanonicalNaryHypergroup.neg_zero (m := m) (H := H₂)]; exact I.neg_mem ha
      mulN_mem' := fun i {a} ha ↦ by
        change (HyperMulN.mulN a, (0 : H₂)) ∈ I
        rw [← mulN_zero (m := m) (n := n) i (fun _ : Fin n ↦ (0 : H₂)) rfl]
        exact I.mulN_mem i (a := fun j ↦ (a j, (0 : H₂))) ha }
  let I₂ : NaryHyperideal m n H₂ :=
    { carrier := {y : H₂ | ((0 : H₁), y) ∈ I}, zero_mem' := I.zero_mem
      haddN_subset' := fun {y} hy _ hz ↦
        I.haddN_subset hy (prod_mem_haddN_iff.mpr ⟨zero_mem_haddN_zero, hz⟩)
      neg_mem' := fun {b} hb ↦ by
        change ((0 : H₁), -b) ∈ I
        rw [← CanonicalNaryHypergroup.neg_zero (m := m) (H := H₁)]; exact I.neg_mem hb
      mulN_mem' := fun i {b} hb ↦ by
        change ((0 : H₁), HyperMulN.mulN b) ∈ I
        rw [← mulN_zero (m := m) (n := n) i (fun _ : Fin n ↦ (0 : H₁)) rfl]
        exact I.mulN_mem i (a := fun j ↦ ((0 : H₁), b j)) hb }
  refine ⟨I₁, I₂, SetLike.ext fun ⟨x, y⟩ ↦ ⟨fun hxy ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩⟩
  · change (x, (0 : H₂)) ∈ I
    simpa only [prod_mul₂_eq, one_mul₂, zero_mul₂] using I.mul₂_mem_left ((1 : H₁), (0 : H₂)) hxy
  · change ((0 : H₁), y) ∈ I
    simpa only [prod_mul₂_eq, zero_mul₂, one_mul₂] using I.mul₂_mem_left ((0 : H₁), (1 : H₂)) hxy
  · refine I.pairSum_subset hx hy ?_
    rw [mem_pairSum_iff, prod_mem_haddN_iff,
      show (fun i : Fin m ↦ (pairTuple (k := m) (x, (0 : H₂)) ((0 : H₁), y) 0 i).1) =
        pairTuple (k := m) x 0 0 from by ext i; simp only [pairTuple_apply]; split_ifs <;> rfl,
      show (fun i : Fin m ↦ (pairTuple (k := m) (x, (0 : H₂)) ((0 : H₁), y) 0 i).2) =
        pairTuple (k := m) 0 y 0 from by ext i; simp only [pairTuple_apply]; split_ifs <;> rfl]
    exact ⟨by simp [← pairSum_def], by simp [← pairSum_def]⟩
/-- Nilradical of a direct product equals the product of the nilradicals. -/
theorem nilradical_prod :
    nilradical m n (H₁ × H₂) = prod (nilradical m n H₁) (nilradical m n H₂) := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_
  simp only [mem_nilradical_iff_mul₂Pow, mem_prod, prod_mul₂Pow_eq, Prod.mk_eq_zero]
  exact ⟨fun ⟨t, ht1, ht2⟩ ↦ ⟨⟨t, ht1⟩, ⟨t, ht2⟩⟩, fun ⟨⟨t₁, ht1⟩, ⟨t₂, ht2⟩⟩ ↦
    ⟨t₁ + t₂, by rw [mul₂Pow_add, ht1, zero_mul₂], by rw [mul₂Pow_add, ht2, mul₂_zero]⟩⟩
end Prod

/-- Counterexample showing `nilradical = ⊥` does not imply `IsHyperintegralDomain`. -/
theorem exists_nilradical_eq_bot_not_isHyperintegralDomain :
    ∃ (H : Type) (_ : Zero H) (_ : Neg H) (_ : One H) (hH : CommKrasnerNaryHyperring 3 2 H),
      @nilradical 3 2 H _ _ _ hH = ⊥ ∧ ¬ @IsHyperintegralDomain 3 2 H _ _ _ hH := by
  have : Fact (2 ≤ 3) := ⟨by decide⟩; have : Fact (2 ≤ 2) := ⟨by decide⟩
  let R := NaryKrasner 3 2 (DiscreteHyper ℤ)
  refine ⟨R × R, inferInstance, inferInstance, inferInstance, inferInstance, ?_, fun hdom ↦ ?_⟩
  · have hnilR : nilradical 3 2 R = ⊥ := SetLike.ext fun ⟨⟨q⟩⟩ ↦ by
      rw [NaryKrasner.mem_nilradical_naryKrasner_iff, mem_bot]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h0 ↦ ⟨1, by rw [h0]; rfl⟩⟩
      have hq : q ^ t = 0 := congrArg DiscreteHyper.val ht; clear ht
      exact NaryKrasner.ext (DiscreteHyper.ext (by
        induction t with
        | zero => exact absurd (pow_zero q ▸ hq) one_ne_zero
        | succ t ih => exact (Int.mul_eq_zero.mp (pow_succ q t ▸ hq)).elim ih id))
    rw [nilradical_prod, hnilR]
    exact SetLike.ext fun ⟨x, y⟩ ↦ by simp [mem_prod, mem_bot, Prod.mk_eq_zero]
  · have hmul : mul₂ ((1 : R), (0 : R)) ((0 : R), (1 : R)) = ((0 : R), (0 : R)) := by
      simp [prod_mul₂_eq, mul₂_zero]
    exact ((isHyperintegralDomain_iff_mul₂.mp hdom).2 ((1 : R), (0 : R)) ((0 : R), (1 : R))
      hmul).elim (fun hL ↦ one_ne_zero (congrArg (fun u : R ↦ u.val.val) (congrArg Prod.fst hL)))
      (fun hR ↦ one_ne_zero (congrArg (fun u : R ↦ u.val.val) (congrArg Prod.snd hR)))

/-- Concrete non-vacuity witness: `NaryKrasner 3 2 NatSignHyper` admits a nontrivial proper
maximal (hence prime) `NaryHyperideal`. -/
theorem exists_multivalued_proper_nontrivial_naryHyperideal :
    ∃ (H : Type) (_ : Zero H) (_ : Neg H) (_ : One H) (hH : CommKrasnerNaryHyperring 3 2 H)
      (M : @NaryHyperideal 3 2 H _ _ _ hH),
      (∃ x : Fin 3 → H, (@HyperAddN.haddN 3 H hH.toHyperAddN x).Nontrivial) ∧
        M.IsMaximal ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  have : Fact (2 ≤ 3) := ⟨by decide⟩; have : Fact (2 ≤ 2) := ⟨by decide⟩
  let evenIdeal : Hyperideal NatSignHyper :=
    ⟨⟨{x : NatSignHyper | 2 ∣ x.val}, dvd_zero 2, by
        rintro ⟨a⟩ ⟨b⟩ (ha : 2 ∣ a) (hb : 2 ∣ b) ⟨z⟩ hz
        rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
          NatSignHyper.mk.injEq, NatSignHyper.mk.injEq] at hz
        exact hz.elim (fun h ↦ h ▸ Nat.dvd_add ha hb)
          (fun h ↦ h ▸ by change 2 ∣ Nat.dist a b; rw [Nat.dist]; omega), fun ha ↦ ha⟩,
      fun r _ ha ↦ dvd_mul_of_dvd_right ha r.val, fun r ha ↦ dvd_mul_of_dvd_left ha r.val⟩
  have hevenMax : evenIdeal.IsMaximal :=
    ⟨fun htop ↦ by
        have h1 : (1 : NatSignHyper) ∈ evenIdeal := htop ▸ trivial; change 2 ∣ 1 at h1; omega,
      fun J hJ ↦ by
        obtain ⟨⟨a⟩, haJ, haEven⟩ := Set.not_subset.mp hJ.not_ge; change ¬ (2 ∣ a) at haEven
        exact Hyperideal.eq_top_iff_one_mem.mpr (J.hadd_subset haJ
          (hJ.le (by change 2 ∣ a - 1; omega)) (by
            rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
              NatSignHyper.mk.injEq, NatSignHyper.mk.injEq]
            right; change 1 = Nat.dist a (a - 1); rw [Nat.dist]; omega))⟩
  let M : NaryHyperideal 3 2 (NaryKrasner 3 2 NatSignHyper) :=
    NaryKrasner.hyperidealOrderIso evenIdeal
  refine ⟨NaryKrasner 3 2 NatSignHyper, inferInstance, inferInstance, inferInstance, inferInstance,
    M, ?_, NaryKrasner.isMaximal_hyperidealOrderIso_iff.mpr hevenMax, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · refine ⟨![1, 1, 0], ⟨⟨2⟩⟩, ?_, 0, ?_, fun h ↦ absurd (congrArg (·.val.val) h) (by decide)⟩ <;>
    · rw [NaryKrasner.mem_haddN_iff, show (List.ofFn fun i : Fin 3 ↦
          ((![1, 1, 0] : Fin 3 → NaryKrasner 3 2 NatSignHyper) i).val) = [1, 1, 0] from rfl,
        Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_singleton,
        haddLeft_singleton, Polygroup.hadd_zero, mem_haddLeft_iff]
      exact ⟨1, rfl, NatSignHyper.hadd_mk 1 1 ▸ by simp⟩
  · have hmem : (⟨⟨2⟩⟩ : NaryKrasner 3 2 NatSignHyper) ∈ M := dvd_refl 2; rw [hbot, mem_bot] at hmem
    have h20 : (2 : ℕ) = 0 := congrArg (·.val.val) hmem; omega
  · have h1 : (1 : NaryKrasner 3 2 NatSignHyper) ∈ M := htop ▸ NaryHyperideal.mem_top 1
    change 2 ∣ 1 at h1; omega
end NaryHyperideal
end PaperLib.KrasnerNaryHyperring
end
