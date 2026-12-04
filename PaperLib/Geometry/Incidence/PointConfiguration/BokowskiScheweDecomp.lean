module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweLeaf

/-!
# Line-0 Decomposition and Stage-1 Canonicalization for `(16_4)` and `(17_4)`

This module formalizes the structural decomposition of a combinatorial `(n_4)` configuration
(`n = M + 4`, `M = 9 + E`, for `(M, E) = (12, 3)` and `(13, 4)`) around a globally minimal
line `L_0`:

1. `Decomp M E`, `decompInc`, `DecompGood`, and `exists_decompGood`:
   every realizable `(n_4)` configuration can be relabeled (possibly passing to its dual) into
   a `Decomp M E` whose line `0` attains the global minimum `lineKeySpec` among all lines
   and points.
2. Symmetry group action `Decomp.relabel` (preserving `DecompGood` and fixing line `0`)
   and the exact combinatorial counting laws (`pm_popcount_eq_em_popcount`, `fam_miss_card`,
   `line_hit_exists`, `em_high_inj`).
3. Stage-1 canonical `E`-type verification `checkAllETypes` and completeness `exists_canonEType`,
   reducing every `DecompGood` configuration to one of the canonical `E`-types (`5` for `n = 16`,
   `11` for `n = 17`).
4. Exact closed-form evaluation `lineKey0` of `lineKeySpec` at line `0` as a function of
   `(em, pm)` alone (`lineKey0_eq_spec`).

## References

* J. Bokowski and L. Schewe, *There are no realizable 15_4- and 16_4-configurations* (2005),
  Rev. Roumaine Math. Pures Appl. 50, 483-493.
* J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations (n_4)* (2013),
  Comput. Geom. 46, 532-540.
-/

public section

open Finset

namespace PaperLib.PointConfiguration

/-! ### 1. Bitmask Helpers and `Decomp` -/

section BitHelpers

/-- Pack a Boolean predicate on `Fin k` into a `k`-bit natural number. -/
@[expose] def maskOfPred : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, P =>
    let rest := maskOfPred k (fun i ↦ P i.castSucc)
    if P ⟨k, Nat.lt_succ_self k⟩ then rest ||| (1 <<< k) else rest

lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma maskOfPred_lt (k : ℕ) (P : Fin k → Bool) : maskOfPred k P < 2 ^ k := by
  induction k with
  | zero => simp [maskOfPred]
  | succ k ih =>
    simp only [maskOfPred]
    have hrest := ih (fun i ↦ P i.castSucc)
    have hpow : 1 <<< k < 2 ^ (k + 1) := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
    have hrest2 : maskOfPred k (fun i ↦ P i.castSucc) < 2 ^ (k + 1) :=
      lt_trans hrest (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
    split
    · exact Nat.or_lt_two_pow hrest2 hpow
    · exact hrest2

lemma testBit_maskOfPred (k : ℕ) (P : Fin k → Bool) (i : Fin k) :
    (maskOfPred k P).testBit i.1 = P i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [maskOfPred]
    by_cases hi : i.1 < k
    · have heq : i = (⟨i.1, hi⟩ : Fin k).castSucc := Fin.ext rfl
      rw [heq]
      have hne : i.1 ≠ k := ne_of_lt hi
      split
      · change (maskOfPred k (fun j ↦ P j.castSucc) ||| 1 <<< k).testBit i.1 =
          P (⟨i.1, hi⟩ : Fin k).castSucc
        rw [Nat.testBit_or, ih (fun j ↦ P j.castSucc) ⟨i.1, hi⟩,
          Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp [hne.symm]
      · exact ih (fun j ↦ P j.castSucc) ⟨i.1, hi⟩
    · have hik : i.1 = k := by omega
      have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      rw [heq]
      have hrest_lt := maskOfPred_lt k (fun j ↦ P j.castSucc)
      have hzero : (maskOfPred k (fun j ↦ P j.castSucc)).testBit k = false :=
        Nat.testBit_lt_two_pow hrest_lt
      cases hpk : P ⟨k, Nat.lt_succ_self k⟩
      · simp [hzero]
      · change (maskOfPred k (fun j ↦ P j.castSucc) ||| 1 <<< k).testBit k = true
        simp [Nat.testBit_or, hzero]

/-- Permute the low `k` bits of `m` by `σ : Equiv.Perm (Fin k)`, sending bit `r` to bit `σ r`. -/
@[expose] def permBits (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : ℕ) : ℕ :=
  maskOfPred k (fun i ↦ m.testBit (σ.symm i).1)

lemma permBits_lt (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : ℕ) : permBits k σ m < 2 ^ k :=
  maskOfPred_lt k _

lemma testBit_permBits (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : ℕ) (i : Fin k) :
    (permBits k σ m).testBit i.1 = m.testBit (σ.symm i).1 :=
  testBit_maskOfPred k _ i

lemma testBit_permBits_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : ℕ) (r : Fin k) :
    (permBits k σ m).testBit (σ r).1 = m.testBit r.1 := by
  rw [testBit_permBits, Equiv.symm_apply_apply]

/-- Popcount of the low `4` bits of a natural number. -/
@[expose] def pop4 (m : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.land m 1) (Nat.land (Nat.shiftRight m 1) 1))
    (Nat.add (Nat.land (Nat.shiftRight m 2) 1) (Nat.land (Nat.shiftRight m 3) 1))

/-- Public defining equation for `pop4`. -/
theorem pop4_def (m : ℕ) :
    pop4 m = Nat.add (Nat.add (Nat.land m 1) (Nat.land (Nat.shiftRight m 1) 1))
      (Nat.add (Nat.land (Nat.shiftRight m 2) 1) (Nat.land (Nat.shiftRight m 3) 1)) := rfl

lemma pop4_eq_card {k m : ℕ} (hk : k ≤ 4) (hlt : m < 2 ^ k) :
    pop4 m = (Finset.univ.filter fun i : Fin k ↦ m.testBit i.1 = true).card := by
  have hbit : ∀ j : ℕ, (m >>> j) &&& 1 = if m.testBit j then 1 else 0 := by
    intro j
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (m >>> j) with h | h <;> simp [h]
  have hpop : pop4 m =
      (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
      ((if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0)) := by
    unfold pop4
    change ((m &&& 1) + ((m >>> 1) &&& 1)) + (((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)) = _
    simpa only [Nat.shiftRight_zero] using
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (hbit 0) (hbit 1))
        (congrArg₂ (· + ·) (hbit 2) (hbit 3))
  rw [hpop, Finset.card_filter]
  have hz : ∀ j ≥ k, m.testBit j = false := fun j hj ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
  interval_cases k
  · simp [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
  · simp only [Fin.sum_univ_one, Fin.val_zero, hz 1 (by omega), hz 2 (by omega), hz 3 (by omega),
      Bool.false_eq_true, ↓reduceIte, add_zero]
  · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hz 2 (by omega), hz 3 (by omega),
      Bool.false_eq_true, ↓reduceIte, add_zero]
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hz 3 (by omega),
      Bool.false_eq_true, ↓reduceIte, add_zero]
  · rw [Fin.sum_univ_four]
    change _ = (if m.testBit 0 = true then 1 else 0) + (if m.testBit 1 = true then 1 else 0) +
      (if m.testBit 2 = true then 1 else 0) + (if m.testBit 3 = true then 1 else 0)
    omega

/-- Insertion sort on `List ℕ` (used by Stage-1 and Stage-2 computable checkers). -/
@[expose] def insSort (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insSort x ys

/-- Insertion-sort a list of natural numbers in nondecreasing order. -/
@[expose] def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSort x (sortNatList xs)

lemma insSort_perm (x : ℕ) (xs : List ℕ) : List.Perm (insSort x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insSort
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma sortNatList_perm (xs : List ℕ) : List.Perm (sortNatList xs) xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insSort_perm x _).trans (List.Perm.cons x ih)

lemma insSort_pairwise {x : ℕ} {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    (insSort x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insSort]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    unfold insSort
    split
    · rename_i hle
      have hxy : x ≤ y := Nat.ble_eq.mp hle
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (h.1 z hz')
    · rename_i hgt
      have hyx : y ≤ x := by
        have : ¬(x ≤ y) := fun h' ↦ hgt (Nat.ble_eq.mpr h')
        omega
      refine List.pairwise_cons.mpr ⟨?_, ih h.2⟩
      intro z hz
      have hmem := (insSort_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · exact hyx
      · exact h.1 z hz'

lemma sortNatList_pairwise (xs : List ℕ) : (sortNatList xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insSort_pairwise ih

lemma sortNatList_eq_of_perm {xs ys : List ℕ} (h : List.Perm xs ys) :
    sortNatList xs = sortNatList ys :=
  List.Perm.eq_of_pairwise' (sortNatList_pairwise xs) (sortNatList_pairwise ys)
    ((sortNatList_perm xs).trans (h.trans (sortNatList_perm ys).symm))

end BitHelpers

/-! ### 2. Structural Decomposition `Decomp` Around Line `0` -/

section Decomp

/-- Decomposition of a combinatorial `(n_4)` configuration (`n = M + 4`, `M = 9 + E`) around a
distinguished line `L_0`:
- Points `0, ..., M - 1` lie off `L_0`; points `M, M + 1, M + 2, M + 3` lie on `L_0`.
- `em q` is the `E`-bit mask of lines disjoint from `L_0` passing through point `q`.
- `pm q` is the `4`-bit mask of families `F ∈ Fin 4` (lines meeting `L_0` at `M + F`) that miss
  point `q`.
- `triples F k` (`k ∈ Fin 3`) is the `M`-bit mask of the `3` points off `L_0` on the `k`-th line
  through `M + F` distinct from `L_0`. -/
@[ext]
structure Decomp (M E : ℕ) where
  /-- `E`-bit mask of `E`-lines (disjoint from `L_0`) incident to point `q`. -/
  em : Fin M → ℕ
  /-- `4`-bit mask of families `F ∈ Fin 4` missing point `q`. -/
  pm : Fin M → ℕ
  /-- `M`-bit mask of the `3` points off `L_0` on the `k`-th line of family `F`. -/
  triples : Fin 4 → Fin 3 → ℕ
  em_lt : ∀ q, em q < 2 ^ E
  pm_lt : ∀ q, pm q < 2 ^ 4
  eline_card : ∀ r : Fin E,
    (Finset.univ.filter fun q : Fin M ↦ (em q).testBit r.1 = true).card = 4
  e_unique : ∀ r₁ r₂ : Fin E, r₁ ≠ r₂ →
    (Finset.univ.filter fun q : Fin M ↦
      (em q).testBit r₁.1 = true ∧ (em q).testBit r₂.1 = true).card ≤ 1
  triples_lt : ∀ F k, triples F k < 2 ^ M
  triples_card : ∀ F k,
    (Finset.univ.filter fun q : Fin M ↦ (triples F k).testBit q.1 = true).card = 3
  triples_disj : ∀ F k₁ k₂, k₁ ≠ k₂ → ∀ q : Fin M,
    ¬((triples F k₁).testBit q.1 = true ∧ (triples F k₂).testBit q.1 = true)
  triples_cover : ∀ F : Fin 4, ∀ q : Fin M,
    (pm q).testBit F.1 = false ↔ ∃ k : Fin 3, (triples F k).testBit q.1 = true
  pair_e_f : ∀ r : Fin E, ∀ F : Fin 4, ∀ k : Fin 3,
    (Finset.univ.filter fun q : Fin M ↦
      (em q).testBit r.1 = true ∧ (triples F k).testBit q.1 = true).card ≤ 1
  pair_f_f : ∀ F₁ F₂ : Fin 4, F₁ ≠ F₂ → ∀ k₁ k₂ : Fin 3,
    (Finset.univ.filter fun q : Fin M ↦
      (triples F₁ k₁).testBit q.1 = true ∧ (triples F₂ k₂).testBit q.1 = true).card ≤ 1

/-- Reconstruct the full `(M + 4) × (M + 4)` incidence matrix from a `Decomp M E`. -/
@[expose] def decompInc {M E : ℕ} (_hME : M = 9 + E) (d : Decomp M E) :
    Fin (M + 4) → Fin (M + 4) → Bool := fun p l ↦
  if l.1 = 0 then decide (M ≤ p.1)
  else if hl : l.1 < 13 then
    let F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
    let k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
    if p.1 < M then (d.triples F k).testBit p.1 else decide (p.1 = M + F.1)
  else
    if hp : p.1 < M then (d.em ⟨p.1, hp⟩).testBit (l.1 - 13) else false

/-- Public defining equation for `decompInc`. -/
theorem decompInc_def {M E : ℕ} (hME : M = 9 + E) (d : Decomp M E) (p l : Fin (M + 4)) :
    decompInc hME d p l =
      if l.1 = 0 then decide (M ≤ p.1)
      else if hl : l.1 < 13 then
        let F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
        let k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
        if p.1 < M then (d.triples F k).testBit p.1 else decide (p.1 = M + F.1)
      else
        if hp : p.1 < M then (d.em ⟨p.1, hp⟩).testBit (l.1 - 13) else false := rfl

/-- A `Decomp M E` that defines a realizable combinatorial `((M+4)_4)` configuration whose
line `0` attains the global minimum `lineKeySpec` over all lines and points. -/
@[expose] def DecompGood {M E : ℕ} (hME : M = 9 + E) (d : Decomp M E) : Prop :=
  IsCombConfig (M + 4) (decompInc hME d) ∧
  HasRealGeom (M + 4) (decompInc hME d) ∧
  (∀ l : Fin (M + 4),
    lineKeySpec (decompInc hME d) ⟨0, by omega⟩ ≤ lineKeySpec (decompInc hME d) l) ∧
  (∀ p : Fin (M + 4),
    lineKeySpec (decompInc hME d) ⟨0, by omega⟩ ≤
      lineKeySpec (fun l q ↦ decompInc hME d q l) p)

/-- Helper to glue two disjoint `Finset` bijections onto `Fin a` and `Fin b` into an equivalence
with `Fin (a + b)`. -/
private noncomputable def finSplitEquiv {n a b : ℕ} (h : a + b = n)
    {S T : Finset (Fin n)} (hdisj : Disjoint S T) (huniv : S ∪ T = Finset.univ)
    (eS : S ≃ Fin a) (eT : T ≃ Fin b) : Fin n ≃ Fin n :=
  let toFun (i : Fin n) : Fin n :=
    if hi : i.1 < a then (eS.symm ⟨i.1, hi⟩).1
    else (eT.symm ⟨i.1 - a, by omega⟩).1
  let invFun (x : Fin n) : Fin n :=
    if hx : x ∈ S then ⟨(eS ⟨x, hx⟩).1, by have := (eS ⟨x, hx⟩).2; omega⟩
    else
      have hxT : x ∈ T := by
        have hxU : x ∈ S ∪ T := by rw [huniv]; exact Finset.mem_univ x
        exact (Finset.mem_union.mp hxU).resolve_left hx
      ⟨a + (eT ⟨x, hxT⟩).1, by have := (eT ⟨x, hxT⟩).2; omega⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun i ↦ by
      dsimp only [toFun, invFun]
      by_cases hi : i.1 < a
      · have hmem : (eS.symm ⟨i.1, hi⟩).1 ∈ S := (eS.symm ⟨i.1, hi⟩).2
        simp only [hi, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [hi, ↓reduceDIte]
        have hnotS : (eT.symm ⟨i.1 - a, by omega⟩).1 ∉ S :=
          Finset.disjoint_right.mp hdisj (eT.symm ⟨i.1 - a, by omega⟩).2
        simp only [hnotS, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        apply Fin.ext
        dsimp only
        omega
    right_inv := fun x ↦ by
      dsimp only [toFun, invFun]
      by_cases hx : x ∈ S
      · have hlt : (eS ⟨x, hx⟩).1 < a := (eS ⟨x, hx⟩).2
        simp only [hx, ↓reduceDIte, hlt, Fin.eta, Equiv.symm_apply_apply]
      · have hnotlt : ¬(a + (eT ⟨x, by
            have hxU : x ∈ S ∪ T := by rw [huniv]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hxU).resolve_left hx⟩).1 < a) := by omega
        simp only [hx, ↓reduceDIte, hnotlt, Nat.add_sub_cancel_left, Fin.eta,
          Equiv.symm_apply_apply] }

/-- Every realizable combinatorial `((M + 4)_4)` configuration with `M = 9 + E` admits a
`DecompGood` decomposition around a globally minimal line `L_0`. -/
theorem exists_decompGood {M E : ℕ} (hME : M = 9 + E) {inc : Fin (M + 4) → Fin (M + 4) → Bool}
    (hc : IsCombConfig (M + 4) inc) (hr : HasRealGeom (M + 4) inc) :
    ∃ d : Decomp M E, DecompGood hME d := by
  obtain ⟨inc', hc', hr', hminL', hminP'⟩ := exists_min_lineKey (by omega) hc hr
  set l0 : Fin (M + 4) := ⟨0, by omega⟩
  set P0 := Finset.univ.filter fun p : Fin (M + 4) ↦ inc' p l0 = true
  set Prest := Finset.univ.filter fun p : Fin (M + 4) ↦ inc' p l0 = false
  have hP0_card : P0.card = 4 := hc'.card_pts l0
  have hP_disj : Disjoint Prest P0 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Prest, P0, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hP_univ : Prest ∪ P0 = Finset.univ := by
    ext p; simp only [Prest, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases inc' p l0 <;> simp
  have hPrest_card : Prest.card = M := by
    have hsum := Finset.card_union_of_disjoint hP_disj
    rw [hP_univ, Finset.card_fin, hP0_card] at hsum; omega
  let ePrest : Prest ≃ Fin M := Prest.equivFinOfCardEq hPrest_card
  let eP0 : P0 ≃ Fin 4 := P0.equivFinOfCardEq hP0_card
  let eP : Fin (M + 4) ≃ Fin (M + 4) := finSplitEquiv rfl hP_disj hP_univ ePrest eP0
  have heP_lt : ∀ p : Fin (M + 4), p.1 < M → inc' (eP p) l0 = false := by
    intro p hp
    have hmem : eP p ∈ Prest := by
      simp only [eP, finSplitEquiv, Equiv.coe_fn_mk, hp, ↓reduceDIte]
      exact (ePrest.symm ⟨p.1, hp⟩).2
    exact (Finset.mem_filter.mp hmem).2
  have heP_ge : ∀ p : Fin (M + 4), M ≤ p.1 → inc' (eP p) l0 = true := by
    intro p hp
    have hnot : ¬(p.1 < M) := by omega
    have hmem : eP p ∈ P0 := by
      simp only [eP, finSplitEquiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
      exact (eP0.symm ⟨p.1 - M, by omega⟩).2
    exact (Finset.mem_filter.mp hmem).2
  -- Build line bijection eL sending 0 -> l0, 1+3*F+k -> lines through eP(M+F), 13+r -> disjoint
  set Lf : Fin 4 → Finset (Fin (M + 4)) := fun F ↦
    Finset.univ.filter fun l ↦ l ≠ l0 ∧ inc' (eP ⟨M + F.1, by omega⟩) l = true
  have hLf_card : ∀ F : Fin 4, (Lf F).card = 3 := by
    intro F
    have h4 := hc'.card_lns (eP ⟨M + F.1, by omega⟩)
    have hmem : l0 ∈ Finset.univ.filter fun l ↦ inc' (eP ⟨M + F.1, by omega⟩) l = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP_ge _ (Nat.le_add_right M F.1)⟩
    have herase : Lf F = (Finset.univ.filter fun l ↦
        inc' (eP ⟨M + F.1, by omega⟩) l = true).erase l0 := by
      ext l; simp [Lf]
    rw [herase, Finset.card_erase_of_mem hmem, h4]
  have hLf_disj : ∀ F₁ F₂ : Fin 4, F₁ ≠ F₂ → Disjoint (Lf F₁) (Lf F₂) := by
    intro F₁ F₂ hne
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [Lf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hpne : eP ⟨M + F₁.1, by omega⟩ ≠ eP ⟨M + F₂.1, by omega⟩ := fun heq ↦
      hne (Fin.ext (by have := congrArg Fin.val (eP.injective heq); dsimp at this; omega))
    exact h1.1 ((hc'.unique_pair _ _ l l0 h1.2 h2.2 (heP_ge _ (Nat.le_add_right M F₁.1))
      (heP_ge _ (Nat.le_add_right M F₂.1))).resolve_left hpne)
  set D := Finset.univ.filter fun l : Fin (M + 4) ↦
    l ≠ l0 ∧ ∀ p : Fin (M + 4), ¬(inc' p l0 = true ∧ inc' p l = true)
  have hD_card : D.card = E := by
    have hcd : D.card + 13 = M + 4 := card_disjoint_lines hc' l0
    omega
  let eLf : ∀ F : Fin 4, Lf F ≃ Fin 3 := fun F ↦ (Lf F).equivFinOfCardEq (hLf_card F)
  let eD : D ≃ Fin E := D.equivFinOfCardEq hD_card
  have hL_part : ∀ l : Fin (M + 4),
      l = l0 ∨ (∃ F : Fin 4, l ∈ Lf F) ∨ l ∈ D := by
    intro l
    by_cases hl : l = l0
    · exact Or.inl hl
    · by_cases hex : ∃ p : Fin (M + 4), inc' p l0 = true ∧ inc' p l = true
      · rcases hex with ⟨p, hp0, hpl⟩
        right; left
        set i := eP.symm p
        have hige : M ≤ i.1 := by
          by_contra hlt
          have hf := heP_lt i (by omega)
          rw [Equiv.apply_symm_apply] at hf; rw [hf] at hp0; cases hp0
        refine ⟨⟨i.1 - M, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, ?_⟩⟩
        have heq : (⟨M + (i.1 - M), by omega⟩ : Fin (M + 4)) = i := by
          apply Fin.ext; dsimp only; omega
        rw [heq, Equiv.apply_symm_apply]; exact hpl
      · right; right
        push Not at hex
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, fun p h ↦ hex p h.1 h.2⟩
  let toL (j : Fin (M + 4)) : Fin (M + 4) :=
    if j.1 = 0 then l0
    else if hj : j.1 < 13 then
      ((eLf ⟨(j.1 - 1) / 3, by omega⟩).symm ⟨(j.1 - 1) % 3, by omega⟩).1
    else (eD.symm ⟨j.1 - 13, by omega⟩).1
  have htoL_inj : Function.Injective toL := by
    intro j₁ j₂ heq
    have hmem_Lf : ∀ j : Fin (M + 4), j.1 ≠ 0 → (hj : j.1 < 13) →
        toL j ∈ Lf ⟨(j.1 - 1) / 3, by omega⟩ := fun j hj0 hj ↦ by
      simp only [toL, hj0, ↓reduceIte, hj, ↓reduceDIte]
      exact ((eLf ⟨(j.1 - 1) / 3, by omega⟩).symm ⟨(j.1 - 1) % 3, by omega⟩).2
    have hmem_D : ∀ j : Fin (M + 4), ¬(j.1 < 13) → toL j ∈ D := fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := by omega
      simp only [toL, hj0, ↓reduceIte, hj, ↓reduceDIte]
      exact (eD.symm ⟨j.1 - 13, by omega⟩).2
    have hLf_ne0 : ∀ F l, l ∈ Lf F → l ≠ l0 := fun F l h ↦ (Finset.mem_filter.mp h).2.1
    have hD_ne0 : ∀ l, l ∈ D → l ≠ l0 := fun l h ↦ (Finset.mem_filter.mp h).2.1
    have hLf_notD : ∀ F l, l ∈ Lf F → l ∉ D := fun F l h1 h2 ↦
      (Finset.mem_filter.mp h2).2.2 (eP ⟨M + F.1, by omega⟩)
        ⟨heP_ge _ (Nat.le_add_right M F.1), (Finset.mem_filter.mp h1).2.2⟩
    by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; simp only [toL, h10, ↓reduceIte] at heq
      by_cases h2 : j₂.1 < 13
      · exact hLf_ne0 _ _ (hmem_Lf j₂ h20 h2) heq.symm
      · exact hD_ne0 _ (hmem_D j₂ h2) heq.symm
    · exfalso; simp only [toL, h20, ↓reduceIte] at heq
      by_cases h1 : j₁.1 < 13
      · exact hLf_ne0 _ _ (hmem_Lf j₁ h10 h1) heq
      · exact hD_ne0 _ (hmem_D j₁ h1) heq
    · by_cases h1 : j₁.1 < 13 <;> by_cases h2 : j₂.1 < 13
      · have hm1 := hmem_Lf j₁ h10 h1
        have hm2 := hmem_Lf j₂ h20 h2
        rw [heq] at hm1
        have hF : (⟨(j₁.1 - 1) / 3, by omega⟩ : Fin 4) =
            ⟨(j₂.1 - 1) / 3, by omega⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hLf_disj _ _ hne) hm1 hm2
        have hFval : (j₁.1 - 1) / 3 = (j₂.1 - 1) / 3 := congrArg Fin.val hF
        simp only [toL, h10, h20, ↓reduceIte, h1, h2, ↓reduceDIte] at heq
        have hk : (⟨(j₁.1 - 1) % 3, by omega⟩ : Fin 3) =
            ⟨(j₂.1 - 1) % 3, by omega⟩ := by
          have hsub : ((eLf ⟨(j₁.1 - 1) / 3, by omega⟩).symm
              ⟨(j₁.1 - 1) % 3, by omega⟩ :
              Lf ⟨(j₁.1 - 1) / 3, by omega⟩) =
              (eLf ⟨(j₁.1 - 1) / 3, by omega⟩).symm ⟨(j₂.1 - 1) % 3, by omega⟩ := by
            apply Subtype.ext
            rw [hF] at heq ⊢
            exact heq
          exact (eLf _).symm.injective hsub
        have hkval : (j₁.1 - 1) % 3 = (j₂.1 - 1) % 3 := congrArg Fin.val hk
        exact Fin.ext (by omega)
      · exact absurd (heq ▸ hmem_D j₂ h2) (hLf_notD _ _ (hmem_Lf j₁ h10 h1))
      · exact absurd (heq.symm ▸ hmem_D j₁ h1) (hLf_notD _ _ (hmem_Lf j₂ h20 h2))
      · simp only [toL, h10, h20, ↓reduceIte, h1, h2, ↓reduceDIte] at heq
        have hsub := (eD.symm.injective (Subtype.ext heq))
        have hv : j₁.1 - 13 = j₂.1 - 13 := congrArg Fin.val hsub
        exact Fin.ext (by omega)
  let eL : Fin (M + 4) ≃ Fin (M + 4) := Equiv.ofBijective toL
    (Finite.injective_iff_bijective.mp htoL_inj)
  have heL_zero : eL ⟨0, by omega⟩ = l0 := by simp [eL, toL]
  let inc2 : Fin (M + 4) → Fin (M + 4) → Bool := fun p l ↦ inc' (eP p) (eL l)
  have hc2 : IsCombConfig (M + 4) inc2 := hc'.relabel eP eL
  have hr2 : HasRealGeom (M + 4) inc2 := hr'.relabel eP eL
  -- Define Decomp from inc2
  let d : Decomp M E := {
    em := fun q ↦ maskOfPred E (fun r ↦ inc2 ⟨q.1, by omega⟩ ⟨13 + r.1, by omega⟩)
    pm := fun q ↦ maskOfPred 4 (fun F ↦
      !(inc2 ⟨q.1, by omega⟩ ⟨1 + 3 * F.1, by omega⟩ ||
        inc2 ⟨q.1, by omega⟩ ⟨1 + 3 * F.1 + 1, by omega⟩ ||
        inc2 ⟨q.1, by omega⟩ ⟨1 + 3 * F.1 + 2, by omega⟩))
    triples := fun F k ↦
      maskOfPred M (fun q ↦ inc2 ⟨q.1, by omega⟩ ⟨1 + 3 * F.1 + k.1, by omega⟩)
    em_lt := fun q ↦ maskOfPred_lt E _
    pm_lt := fun q ↦ maskOfPred_lt 4 _
    eline_card := fun r ↦ by
      refine Eq.trans ?_ (hc2.card_pts ⟨13 + r.1, by omega⟩)
      refine Finset.card_bij (fun q _ ↦ ⟨q.1, by omega⟩) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOfPred] at hq ⊢
        exact hq
      · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin (M + 4) → ℕ) h)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt : p.1 < M := by
          by_contra hge
          have hmemD : eL ⟨13 + r.1, by omega⟩ ∈ D := by
            have h0 : 13 + r.1 ≠ 0 := by omega
            have h13 : ¬(13 + r.1 < 13) := by omega
            simp only [eL, Equiv.ofBijective_apply, toL, h0, ↓reduceIte, h13, ↓reduceDIte]
            exact (eD.symm ⟨13 + r.1 - 13, by omega⟩).2
          exact (Finset.mem_filter.mp hmemD).2.2 (eP p) ⟨heP_ge p (by omega), hp⟩
        exact ⟨⟨p.1, hlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [testBit_maskOfPred]; exact hp⟩, Fin.ext rfl⟩
    e_unique := fun r₁ r₂ hne ↦ by
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOfPred] at hq₁ hq₂
      by_contra hqne
      have hne1 : (⟨q₁.1, by omega⟩ : Fin (M + 4)) ≠ ⟨q₂.1, by omega⟩ := fun h ↦
        hqne (Fin.ext (congrArg (Fin.val : Fin (M + 4) → ℕ) h))
      have hle := (hc2.unique_pair _ _ _ _ hq₁.1 hq₂.1 hq₁.2 hq₂.2).resolve_left hne1
      exact hne (Fin.ext (by have := congrArg Fin.val hle; dsimp at this; omega))
    triples_lt := fun F k ↦ maskOfPred_lt M _
    triples_card := fun F k ↦ by
      have h4 := hc2.card_pts ⟨1 + 3 * F.1 + k.1, by omega⟩
      have hon : inc2 ⟨M + F.1, by omega⟩ ⟨1 + 3 * F.1 + k.1, by omega⟩ = true := by
        have h0 : 1 + 3 * F.1 + k.1 ≠ 0 := by omega
        have h13 : 1 + 3 * F.1 + k.1 < 13 := by omega
        have hdiv : (1 + 3 * F.1 + k.1 - 1) / 3 = F.1 := by omega
        have hmem : eL ⟨1 + 3 * F.1 + k.1, by omega⟩ ∈ Lf F := by
          simp only [eL, Equiv.ofBijective_apply, toL, h0, ↓reduceIte, h13, ↓reduceDIte]
          have hfeq : (⟨(1 + 3 * F.1 + k.1 - 1) / 3, by omega⟩ : Fin 4) = F := Fin.ext hdiv
          rw [hfeq]; exact ((eLf F).symm _).2
        exact (Finset.mem_filter.mp hmem).2.2
      have hon_uniq : ∀ p : Fin (M + 4), M ≤ p.1 →
          inc2 p ⟨1 + 3 * F.1 + k.1, by omega⟩ = true → p = ⟨M + F.1, by omega⟩ := by
        intro p hp hinc
        have h0 : 1 + 3 * F.1 + k.1 ≠ 0 := by omega
        have h13 : 1 + 3 * F.1 + k.1 < 13 := by omega
        have hne_l0 : eL ⟨1 + 3 * F.1 + k.1, by omega⟩ ≠ l0 := by
          have hmem : eL ⟨1 + 3 * F.1 + k.1, by omega⟩ ∈
              Lf ⟨(1 + 3 * F.1 + k.1 - 1) / 3, by omega⟩ := by
            simp only [eL, Equiv.ofBijective_apply, toL, h0, ↓reduceIte, h13, ↓reduceDIte]
            exact ((eLf _).symm _).2
          exact (Finset.mem_filter.mp hmem).2.1
        have heq := (hc'.unique_pair (eP p) (eP ⟨M + F.1, by omega⟩)
          (eL ⟨1 + 3 * F.1 + k.1, by omega⟩) l0 hinc hon
          (heP_ge p hp) (heP_ge _ (Nat.le_add_right M F.1))).resolve_right hne_l0
        exact eP.injective heq
      have hcard_er : ((Finset.univ.filter fun p : Fin (M + 4) ↦
          inc2 p ⟨1 + 3 * F.1 + k.1, by omega⟩ = true).erase
            ⟨M + F.1, by omega⟩).card = 3 := by
        have hsub := Finset.card_erase_of_mem (s := Finset.univ.filter fun p : Fin (M + 4) ↦
          inc2 p ⟨1 + 3 * F.1 + k.1, by omega⟩ = true)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon⟩)
        omega
      refine Eq.trans ?_ hcard_er
      refine Finset.card_bij (fun q _ ↦ ⟨q.1, by omega⟩) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOfPred] at hq
        refine Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin (M + 4) → ℕ) h)
      · intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hne, hpf⟩
        have hinc := (Finset.mem_filter.mp hpf).2
        have hlt : p.1 < M := by
          by_contra hge; exact hne (hon_uniq p (by omega) hinc)
        exact ⟨⟨p.1, hlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [testBit_maskOfPred]; exact hinc⟩, Fin.ext rfl⟩
    triples_disj := fun F k₁ k₂ hne q h ↦ by
      rcases h with ⟨h1, h2⟩
      rw [testBit_maskOfPred] at h1 h2
      have hon : ∀ k : Fin 3,
          inc2 ⟨M + F.1, by omega⟩ ⟨1 + 3 * F.1 + k.1, by omega⟩ = true := by
        intro k
        have h0 : 1 + 3 * F.1 + k.1 ≠ 0 := by omega
        have h13 : 1 + 3 * F.1 + k.1 < 13 := by omega
        have hdiv : (1 + 3 * F.1 + k.1 - 1) / 3 = F.1 := by omega
        have hmem : eL ⟨1 + 3 * F.1 + k.1, by omega⟩ ∈ Lf F := by
          simp only [eL, Equiv.ofBijective_apply, toL, h0, ↓reduceIte, h13, ↓reduceDIte]
          have hfeq : (⟨(1 + 3 * F.1 + k.1 - 1) / 3, by omega⟩ : Fin 4) = F := Fin.ext hdiv
          rw [hfeq]; exact ((eLf F).symm _).2
        exact (Finset.mem_filter.mp hmem).2.2
      have hpne : (⟨q.1, by omega⟩ : Fin (M + 4)) ≠ ⟨M + F.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hle := (hc2.unique_pair _ _ _ _ h1 (hon k₁) h2 (hon k₂)).resolve_left hpne
      exact hne (Fin.ext (by have := congrArg Fin.val hle; dsimp at this; omega))
    triples_cover := fun F q ↦ by
      rw [testBit_maskOfPred]
      simp only [Bool.not_eq_false', Bool.or_eq_true, testBit_maskOfPred]
      constructor
      · rintro ((h0 | h1) | h2)
        · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
        · exact ⟨⟨1, by omega⟩, by simpa using h1⟩
        · exact ⟨⟨2, by omega⟩, by simpa using h2⟩
      · rintro ⟨k, hk⟩
        fin_cases k
        · left; left; simpa using hk
        · left; right; simpa using hk
        · right; simpa using hk
    pair_e_f := fun r F k ↦ by
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOfPred] at hq₁ hq₂
      by_contra hqne
      have hpne : (⟨q₁.1, by omega⟩ : Fin (M + 4)) ≠ ⟨q₂.1, by omega⟩ := fun h ↦
        hqne (Fin.ext (congrArg (Fin.val : Fin (M + 4) → ℕ) h))
      have hle := (hc2.unique_pair _ _ _ _ hq₁.1 hq₂.1 hq₁.2 hq₂.2).resolve_left hpne
      have := congrArg Fin.val hle; dsimp at this; omega
    pair_f_f := fun F₁ F₂ hne k₁ k₂ ↦ by
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOfPred] at hq₁ hq₂
      by_contra hqne
      have hpne : (⟨q₁.1, by omega⟩ : Fin (M + 4)) ≠ ⟨q₂.1, by omega⟩ := fun h ↦
        hqne (Fin.ext (congrArg (Fin.val : Fin (M + 4) → ℕ) h))
      have hle := (hc2.unique_pair _ _ _ _ hq₁.1 hq₂.1 hq₁.2 hq₂.2).resolve_left hpne
      exact hne (Fin.ext (by have := congrArg Fin.val hle; dsimp at this; omega))
  }
  have hinc_eq : decompInc hME d = inc2 := by
    funext p l
    unfold decompInc
    by_cases hl0 : l.1 = 0
    · simp only [hl0, ↓reduceIte]
      have hle : l = ⟨0, by omega⟩ := Fin.ext hl0
      rw [hle]; simp only [inc2, heL_zero]
      by_cases hp : M ≤ p.1
      · simp [hp, heP_ge p hp]
      · simp [hp, heP_lt p (by omega)]
    · simp only [hl0, ↓reduceIte]
      by_cases hl13 : l.1 < 13
      · simp only [hl13, ↓reduceDIte]
        set F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
        set k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
        have hleq : (⟨1 + 3 * F.1 + k.1, by omega⟩ : Fin (M + 4)) = l := by
          apply Fin.ext; dsimp only [F, k]; omega
        by_cases hp : p.1 < M
        · simp only [hp, ↓reduceIte, d]
          exact (testBit_maskOfPred M _ ⟨p.1, hp⟩).trans (by rw [hleq])
        · simp only [hp, ↓reduceIte]
          have hmem : eL l ∈ Lf F := by
            simp only [eL, Equiv.ofBijective_apply, toL, hl0, ↓reduceIte, hl13, ↓reduceDIte]
            exact ((eLf F).symm k).2
          have hon : inc2 ⟨M + F.1, by omega⟩ l = true := (Finset.mem_filter.mp hmem).2.2
          by_cases hpf : p.1 = M + F.1
          · have hpeq : p = ⟨M + F.1, by omega⟩ := Fin.ext hpf
            rw [hpeq, hon]; simp [F]
          · have hpf' : p.1 ≠ M + (l.1 - 1) / 3 := hpf
            simp only [hpf', decide_false]
            cases hinc : inc2 p l
            · rfl
            · exfalso
              have hne_l0 : eL l ≠ l0 := (Finset.mem_filter.mp hmem).2.1
              have heq := (hc'.unique_pair (eP p) (eP ⟨M + F.1, by omega⟩) (eL l) l0
                hinc hon (heP_ge p (by omega)) (heP_ge _ (Nat.le_add_right M F.1))).resolve_right
                hne_l0
              exact hpf (congrArg Fin.val (eP.injective heq))
      · simp only [hl13, ↓reduceDIte]
        by_cases hp : p.1 < M
        · simp only [hp, ↓reduceDIte, d]
          have hleq : (⟨13 + (l.1 - 13), by omega⟩ : Fin (M + 4)) = l := by
            apply Fin.ext; dsimp only; omega
          exact (testBit_maskOfPred E _ ⟨l.1 - 13, by omega⟩).trans (by rw [hleq])
        · simp only [hp, ↓reduceDIte]
          have hmemD : eL l ∈ D := by
            simp only [eL, Equiv.ofBijective_apply, toL, hl0, ↓reduceIte, hl13, ↓reduceDIte]
            exact (eD.symm ⟨l.1 - 13, by omega⟩).2
          cases hinc : inc2 p l
          · rfl
          · exact absurd ⟨heP_ge p (by omega), hinc⟩ ((Finset.mem_filter.mp hmemD).2.2 (eP p))
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · rw [hinc_eq]; exact hc2
  · rw [hinc_eq]; exact hr2
  · intro l; rw [hinc_eq]
    have h0 := lineKeySpec_relabel inc' eP eL ⟨0, by omega⟩
    have hl := lineKeySpec_relabel inc' eP eL l
    rw [heL_zero] at h0
    change lineKeySpec (fun p l' ↦ inc' (eP p) (eL l')) ⟨0, by omega⟩ ≤
      lineKeySpec (fun p l' ↦ inc' (eP p) (eL l')) l
    rw [h0, hl]; exact hminL' (eL l)
  · intro p; rw [hinc_eq]
    have h0 := lineKeySpec_relabel inc' eP eL ⟨0, by omega⟩
    have hp := lineKeySpec_relabel (fun l q ↦ inc' q l) eL eP p
    rw [heL_zero] at h0
    change lineKeySpec (fun p l' ↦ inc' (eP p) (eL l')) ⟨0, by omega⟩ ≤
      lineKeySpec (fun l q ↦ inc' (eP q) (eL l)) p
    rw [h0, hp]; exact hminP' (eP p)

end Decomp

/-! ### 3. Symmetries and Combinatorial Counting Laws of `Decomp` -/

section SymAndCounts

/-- Relabel a `Decomp M E` by permutations of the `M` points off `L_0`, the `E` disjoint
lines, the `4` families on `L_0`, and the `3` triples inside each family. -/
@[expose] def Decomp.relabel {M E : ℕ} (d : Decomp M E)
    (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E))
    (σF : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 3)) : Decomp M E where
  em q := permBits E σE (d.em (πM.symm q))
  pm q := permBits 4 σF (d.pm (πM.symm q))
  triples F k := permBits M πM (d.triples (σF.symm F) ((τ (σF.symm F)).symm k))
  em_lt q := permBits_lt E σE _
  pm_lt q := permBits_lt 4 σF _
  eline_card r := by
    rw [← d.eline_card (σE.symm r)]
    refine Finset.card_bij (fun q _ ↦ πM.symm q) ?_ (fun _ _ _ _ h ↦ πM.symm.injective h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits] at hq ⊢
      exact hq
    · intro q hq
      refine ⟨πM q, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq
  e_unique r₁ r₂ hne := by
    have hle := d.e_unique (σE.symm r₁) (σE.symm r₂) (fun h ↦ hne (σE.symm.injective h))
    refine le_trans (le_of_eq ?_) hle
    refine Finset.card_bij (fun q _ ↦ πM.symm q) ?_ (fun _ _ _ _ h ↦ πM.symm.injective h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits] at hq ⊢
      exact hq
    · intro q hq
      refine ⟨πM q, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq
  triples_lt F k := permBits_lt M πM _
  triples_card F k := by
    refine Eq.trans ?_ (d.triples_card (σF.symm F) ((τ (σF.symm F)).symm k))
    refine Finset.card_bij (fun q _ ↦ πM.symm q) ?_ (fun _ _ _ _ h ↦ πM.symm.injective h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits] at hq ⊢
      exact hq
    · intro q hq
      refine ⟨πM q, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq
  triples_disj F k₁ k₂ hne q h := by
    simp only [testBit_permBits] at h
    exact d.triples_disj (σF.symm F) _ _
      (fun heq ↦ hne ((τ _).symm.injective heq)) (πM.symm q) h
  triples_cover F q := by
    simp only [testBit_permBits]
    rw [d.triples_cover (σF.symm F) (πM.symm q)]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨τ (σF.symm F) k, by simpa using hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨(τ (σF.symm F)).symm k, hk⟩⟩
  pair_e_f r F k := by
    have hle := d.pair_e_f (σE.symm r) (σF.symm F) ((τ (σF.symm F)).symm k)
    refine le_trans (le_of_eq ?_) hle
    refine Finset.card_bij (fun q _ ↦ πM.symm q) ?_ (fun _ _ _ _ h ↦ πM.symm.injective h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits] at hq ⊢
      exact hq
    · intro q hq
      refine ⟨πM q, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq
  pair_f_f F₁ F₂ hne k₁ k₂ := by
    have hle := d.pair_f_f (σF.symm F₁) (σF.symm F₂) (fun h ↦ hne (σF.symm.injective h))
      ((τ (σF.symm F₁)).symm k₁) ((τ (σF.symm F₂)).symm k₂)
    refine le_trans (le_of_eq ?_) hle
    refine Finset.card_bij (fun q _ ↦ πM.symm q) ?_ (fun _ _ _ _ h ↦ πM.symm.injective h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits] at hq ⊢
      exact hq
    · intro q hq
      refine ⟨πM q, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_permBits,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq

/-- Field `em` of a relabeled decomposition. -/
@[simp] theorem Decomp.relabel_em {M E : ℕ} (d : Decomp M E)
    (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E))
    (σF : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 3)) (q : Fin M) :
    (d.relabel πM σE σF τ).em q = permBits E σE (d.em (πM.symm q)) := rfl

/-- Field `pm` of a relabeled decomposition. -/
@[simp] theorem Decomp.relabel_pm {M E : ℕ} (d : Decomp M E)
    (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E))
    (σF : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 3)) (q : Fin M) :
    (d.relabel πM σE σF τ).pm q = permBits 4 σF (d.pm (πM.symm q)) := rfl

/-- Field `triples` of a relabeled decomposition. -/
@[simp] theorem Decomp.relabel_triples {M E : ℕ} (d : Decomp M E)
    (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E))
    (σF : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 3)) (F : Fin 4) (k : Fin 3) :
    (d.relabel πM σE σF τ).triples F k =
      permBits M πM (d.triples (σF.symm F) ((τ (σF.symm F)).symm k)) := rfl

/-- Relabeling a `Decomp M E` preserves `DecompGood` (fixing line `0`). -/
theorem DecompGood.relabel {M E : ℕ} {hME : M = 9 + E} {d : Decomp M E}
    (hg : DecompGood hME d) (πM : Equiv.Perm (Fin M)) (σE : Equiv.Perm (Fin E))
    (σF : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 3)) :
    DecompGood hME (d.relabel πM σE σF τ) := by
  let eP : Equiv.Perm (Fin (M + 4)) := {
    toFun := fun p ↦ if hp : p.1 < M then ⟨(πM.symm ⟨p.1, hp⟩).1, by omega⟩
      else ⟨M + (σF.symm ⟨p.1 - M, by omega⟩).1, by omega⟩
    invFun := fun p ↦ if hp : p.1 < M then ⟨(πM ⟨p.1, hp⟩).1, by omega⟩
      else ⟨M + (σF ⟨p.1 - M, by omega⟩).1, by omega⟩
    left_inv := fun p ↦ by
      by_cases hp : p.1 < M
      · simp only [hp, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      · have hnot : ¬(M + (σF.symm ⟨p.1 - M, by omega⟩).1 < M) := by omega
        simp only [hp, ↓reduceDIte, hnot, Nat.add_sub_cancel_left, Fin.eta,
          Equiv.apply_symm_apply]
        apply Fin.ext; dsimp only; omega
    right_inv := fun p ↦ by
      by_cases hp : p.1 < M
      · simp only [hp, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      · have hnot : ¬(M + (σF ⟨p.1 - M, by omega⟩).1 < M) := by omega
        simp only [hp, ↓reduceDIte, hnot, Nat.add_sub_cancel_left, Fin.eta,
          Equiv.symm_apply_apply]
        apply Fin.ext; dsimp only; omega
  }
  let eL : Equiv.Perm (Fin (M + 4)) := {
    toFun := fun l ↦
      if l.1 = 0 then ⟨0, by omega⟩
      else if hl : l.1 < 13 then
        let F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
        let k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
        ⟨1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1, by omega⟩
      else ⟨13 + (σE.symm ⟨l.1 - 13, by omega⟩).1, by omega⟩
    invFun := fun l ↦
      if l.1 = 0 then ⟨0, by omega⟩
      else if hl : l.1 < 13 then
        let F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
        let k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
        ⟨1 + 3 * (σF F).1 + (τ F k).1, by omega⟩
      else ⟨13 + (σE ⟨l.1 - 13, by omega⟩).1, by omega⟩
    left_inv := fun l ↦ by
      by_cases h0 : l.1 = 0
      · simp only [h0, ↓reduceIte]; exact Fin.ext h0.symm
      · by_cases h13 : l.1 < 13
        · set F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
          set k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
          have h1 : 1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 ≠ 0 := by omega
          have h2 : 1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 < 13 := by omega
          have hF : (⟨(1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 - 1) / 3,
              by omega⟩ : Fin 4) = σF.symm F := by
            apply Fin.ext; dsimp only; have := ((τ (σF.symm F)).symm k).2; omega
          have hk : (⟨(1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 - 1) % 3,
              by omega⟩ : Fin 3) = (τ (σF.symm F)).symm k := by
            apply Fin.ext; dsimp only; have := ((τ (σF.symm F)).symm k).2; omega
          simp only [h0, ↓reduceIte, h13, ↓reduceDIte]
          change (if 1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 = 0 then
              ⟨0, by omega⟩
            else if _ : 1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 < 13 then
              let F' : Fin 4 := ⟨(1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 - 1) / 3,
                by omega⟩
              let k' : Fin 3 := ⟨(1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 - 1) % 3,
                by omega⟩
              ⟨1 + 3 * (σF F').1 + (τ F' k').1, by omega⟩
            else _) = l
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hF, hk, Equiv.apply_symm_apply]
          apply Fin.ext; dsimp only [F, k]; omega
        · have h1 : 13 + (σE.symm ⟨l.1 - 13, by omega⟩).1 ≠ 0 := by omega
          have h2 : ¬(13 + (σE.symm ⟨l.1 - 13, by omega⟩).1 < 13) := by omega
          simp only [h0, ↓reduceIte, h13, ↓reduceDIte, h1, h2, Nat.add_sub_cancel_left,
            Fin.eta, Equiv.apply_symm_apply]
          apply Fin.ext; dsimp only; omega
    right_inv := fun l ↦ by
      by_cases h0 : l.1 = 0
      · simp only [h0, ↓reduceIte]; exact Fin.ext h0.symm
      · by_cases h13 : l.1 < 13
        · set F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
          set k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
          have h1 : 1 + 3 * (σF F).1 + (τ F k).1 ≠ 0 := by omega
          have h2 : 1 + 3 * (σF F).1 + (τ F k).1 < 13 := by omega
          have hF : (⟨(1 + 3 * (σF F).1 + (τ F k).1 - 1) / 3, by omega⟩ : Fin 4) = σF F := by
            apply Fin.ext; dsimp only; have := (τ F k).2; omega
          have hk : (⟨(1 + 3 * (σF F).1 + (τ F k).1 - 1) % 3, by omega⟩ : Fin 3) =
              τ F k := by
            apply Fin.ext; dsimp only; have := (τ F k).2; omega
          simp only [h0, ↓reduceIte, h13, ↓reduceDIte]
          change (if 1 + 3 * (σF F).1 + (τ F k).1 = 0 then ⟨0, by omega⟩
            else if _ : 1 + 3 * (σF F).1 + (τ F k).1 < 13 then
              let F' : Fin 4 := ⟨(1 + 3 * (σF F).1 + (τ F k).1 - 1) / 3, by omega⟩
              let k' : Fin 3 := ⟨(1 + 3 * (σF F).1 + (τ F k).1 - 1) % 3, by omega⟩
              ⟨1 + 3 * (σF.symm F').1 + ((τ (σF.symm F')).symm k').1, by omega⟩
            else _) = l
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hF, hk, Equiv.symm_apply_apply]
          apply Fin.ext; dsimp only [F, k]; omega
        · have h1 : 13 + (σE ⟨l.1 - 13, by omega⟩).1 ≠ 0 := by omega
          have h2 : ¬(13 + (σE ⟨l.1 - 13, by omega⟩).1 < 13) := by omega
          simp only [h0, ↓reduceIte, h13, ↓reduceDIte, h1, h2, Nat.add_sub_cancel_left,
            Fin.eta, Equiv.symm_apply_apply]
          apply Fin.ext; dsimp only; omega
  }
  have heL0 : eL ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [eL]
  have hinc : decompInc hME (d.relabel πM σE σF τ) =
      fun p l ↦ decompInc hME d (eP p) (eL l) := by
    funext p l
    unfold decompInc
    by_cases hl0 : l.1 = 0
    · have hl0' : (eL l).1 = 0 := by
        simp only [eL, Equiv.coe_fn_mk, hl0, ↓reduceIte]
      simp only [hl0, hl0', ↓reduceIte]
      by_cases hp : p.1 < M
      · have hpe : (eP p).1 < M := by simp [eP, hp]
        simp [show ¬(M ≤ p.1) by omega, show ¬(M ≤ (eP p).1) by omega]
      · have hpe : M ≤ (eP p).1 := by simp [eP, hp]
        simp [show M ≤ p.1 by omega, hpe]
    · by_cases hl13 : l.1 < 13
      · set F : Fin 4 := ⟨(l.1 - 1) / 3, by omega⟩
        set k : Fin 3 := ⟨(l.1 - 1) % 3, by omega⟩
        have heLv : (eL l).1 = 1 + 3 * (σF.symm F).1 + ((τ (σF.symm F)).symm k).1 := by
          simp only [eL, Equiv.coe_fn_mk, hl0, ↓reduceIte, hl13, ↓reduceDIte, F, k]
        have h1 : (eL l).1 ≠ 0 := by omega
        have h2 : (eL l).1 < 13 := by omega
        have hF' : (⟨((eL l).1 - 1) / 3, by omega⟩ : Fin 4) = σF.symm F := by
          apply Fin.ext; dsimp only; have := ((τ (σF.symm F)).symm k).2; omega
        have hk' : (⟨((eL l).1 - 1) % 3, by omega⟩ : Fin 3) = (τ (σF.symm F)).symm k := by
          apply Fin.ext; dsimp only; have := ((τ (σF.symm F)).symm k).2; omega
        simp only [hl0, h1, ↓reduceIte, hl13, h2, ↓reduceDIte]
        by_cases hp : p.1 < M
        · have hpe : (eP p).1 < M := by simp [eP, hp]
          have hpev : (eP p).1 = (πM.symm ⟨p.1, hp⟩).1 := by simp [eP, hp]
          simp only [hp, hpe, ↓reduceIte, Decomp.relabel, hF', hk']
          exact testBit_permBits M πM _ ⟨p.1, hp⟩ |>.trans (by rw [hpev])
        · have hpev : (eP p).1 = M + (σF.symm ⟨p.1 - M, by omega⟩).1 := by simp [eP, hp]
          have hnotM : ¬(M + (σF.symm ⟨p.1 - M, by omega⟩).1 < M) := by omega
          simp only [hp, ↓reduceIte, hpev, hnotM]
          have hFv : ((eL l).1 - 1) / 3 = (σF.symm F).1 := congrArg Fin.val hF'
          rw [hFv]
          apply decide_eq_decide.mpr
          constructor
          · intro h
            have hfeq : (⟨p.1 - M, by omega⟩ : Fin 4) = F := by
              apply Fin.ext; dsimp only [F]; omega
            rw [hfeq]
          · intro h
            have hfeq : σF.symm ⟨p.1 - M, by omega⟩ = σF.symm F := Fin.ext (by omega)
            have := congrArg Fin.val (σF.symm.injective hfeq)
            dsimp only [F] at this; omega
      · have heLv : (eL l).1 = 13 + (σE.symm ⟨l.1 - 13, by omega⟩).1 := by
          simp only [eL, Equiv.coe_fn_mk, hl0, ↓reduceIte, hl13, ↓reduceDIte]
        have h1 : (eL l).1 ≠ 0 := by omega
        have h2 : ¬((eL l).1 < 13) := by omega
        simp only [hl0, h1, ↓reduceIte, hl13, h2, ↓reduceDIte]
        by_cases hp : p.1 < M
        · have hpe : (eP p).1 < M := by simp [eP, hp]
          have hpeq : (⟨(eP p).1, hpe⟩ : Fin M) = πM.symm ⟨p.1, hp⟩ := by
            apply Fin.ext; simp [eP, hp]
          simp only [hp, hpe, ↓reduceDIte, Decomp.relabel, hpeq, heLv,
            Nat.add_sub_cancel_left]
          exact testBit_permBits E σE _ ⟨l.1 - 13, by omega⟩
        · have hpe : ¬((eP p).1 < M) := by simp [eP, hp]
          simp only [hp, hpe, ↓reduceDIte]
  rcases hg with ⟨hc, hr, hminL, hminP⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinc]; exact hc.relabel eP eL
  · rw [hinc]; exact hr.relabel eP eL
  · intro l; rw [hinc]
    have h0 := lineKeySpec_relabel (decompInc hME d) eP eL ⟨0, by omega⟩
    have hl := lineKeySpec_relabel (decompInc hME d) eP eL l
    rw [heL0] at h0; rw [h0, hl]; exact hminL (eL l)
  · intro p; rw [hinc]
    have h0 := lineKeySpec_relabel (decompInc hME d) eP eL ⟨0, by omega⟩
    have hp := lineKeySpec_relabel (fun l q ↦ decompInc hME d q l) eL eP p
    rw [heL0] at h0; rw [h0, hp]; exact hminP (eP p)

/-- For every point `q < M`, the number of families missing `q` equals the number of disjoint
lines passing through `q`: `pop4 (d.pm q) = pop4 (d.em q)`. -/
theorem Decomp.pm_popcount_eq_em_popcount {M E : ℕ} {hME : M = 9 + E} (hE : E ≤ 4)
    {d : Decomp M E} (hc : IsCombConfig (M + 4) (decompInc hME d)) (q : Fin M) :
    pop4 (d.pm q) = pop4 (d.em q) := by
  rw [pop4_eq_card (k := 4) (le_refl 4) (d.pm_lt q),
    pop4_eq_card (k := E) hE (d.em_lt q)]
  set Lq := Finset.univ.filter fun l : Fin (M + 4) ↦ decompInc hME d ⟨q.1, by omega⟩ l = true
  have hLq4 : Lq.card = 4 := hc.card_lns ⟨q.1, by omega⟩
  set LqF := Lq.filter fun l ↦ l.1 < 13
  set LqE := Lq.filter fun l ↦ 13 ≤ l.1
  have hdisj : Disjoint LqF LqE := by
    rw [Finset.disjoint_left]; intro l h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hunion : LqF ∪ LqE = Lq := by
    ext l; simp only [LqF, LqE, Finset.mem_union, Finset.mem_filter]
    by_cases h : l.1 < 13
    · simp [h, show ¬(13 ≤ l.1) by omega]
    · simp [h, show 13 ≤ l.1 by omega]
  have hsum : LqF.card + LqE.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hLq4]
  have hEcard : LqE.card =
      (Finset.univ.filter fun r : Fin E ↦ (d.em q).testBit r.1 = true).card := by
    refine Finset.card_bij (fun l hl ↦ ⟨l.1 - 13, by
      have := (Finset.mem_filter.mp hl).2; omega⟩) ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlq, h13⟩
      have hinc := (Finset.mem_filter.mp hlq).2
      have h0 : l.1 ≠ 0 := by omega
      have hn13 : ¬(l.1 < 13) := by omega
      simp only [decompInc, h0, ↓reduceIte, hn13, ↓reduceDIte, q.2] at hinc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := (Finset.mem_filter.mp hl₁).2
      have h2 := (Finset.mem_filter.mp hl₂).2
      have hv := congrArg Fin.val heq; dsimp at hv
      exact Fin.ext (by omega)
    · intro r hr
      have hbit := (Finset.mem_filter.mp hr).2
      have hrE := r.2
      refine ⟨⟨13 + r.1, by omega⟩, ?_, Fin.ext (by simp)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Nat.le_add_right 13 r.1⟩
      have h0 : 13 + r.1 ≠ 0 := by omega
      have hn13 : ¬(13 + r.1 < 13) := by omega
      simp only [decompInc, h0, ↓reduceIte, hn13, ↓reduceDIte, q.2, Nat.add_sub_cancel_left]
      exact hbit
  have hFcard : LqF.card =
      (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = false).card := by
    refine Finset.card_bij (fun l hl ↦ ⟨(l.1 - 1) / 3, by
      have := (Finset.mem_filter.mp hl).2; omega⟩) ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlq, h13⟩
      have hinc := (Finset.mem_filter.mp hlq).2
      have h0 : l.1 ≠ 0 := by
        intro h0; simp only [decompInc, h0, ↓reduceIte] at hinc
        have := of_decide_eq_true hinc; omega
      simp only [decompInc, h0, ↓reduceIte, h13, ↓reduceDIte, q.2] at hinc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (d.triples_cover _ q).mpr ⟨_, hinc⟩⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      rcases Finset.mem_filter.mp hl₁ with ⟨hlq₁, h13₁⟩
      rcases Finset.mem_filter.mp hl₂ with ⟨hlq₂, h13₂⟩
      have hinc₁ := (Finset.mem_filter.mp hlq₁).2
      have hinc₂ := (Finset.mem_filter.mp hlq₂).2
      have h0₁ : l₁.1 ≠ 0 := by
        intro h0; simp only [decompInc, h0, ↓reduceIte] at hinc₁
        have := of_decide_eq_true hinc₁; omega
      have h0₂ : l₂.1 ≠ 0 := by
        intro h0; simp only [decompInc, h0, ↓reduceIte] at hinc₂
        have := of_decide_eq_true hinc₂; omega
      simp only [decompInc, h0₁, ↓reduceIte, h13₁, ↓reduceDIte, q.2] at hinc₁
      simp only [decompInc, h0₂, ↓reduceIte, h13₂, ↓reduceDIte, q.2] at hinc₂
      have hFv : (l₁.1 - 1) / 3 = (l₂.1 - 1) / 3 := congrArg Fin.val heq
      have hFeq : (⟨(l₁.1 - 1) / 3, by omega⟩ : Fin 4) = ⟨(l₂.1 - 1) / 3, by omega⟩ :=
        Fin.ext hFv
      rw [hFeq] at hinc₁
      have hkeq : (⟨(l₁.1 - 1) % 3, by omega⟩ : Fin 3) =
          ⟨(l₂.1 - 1) % 3, by omega⟩ := by
        by_contra hkne
        exact d.triples_disj _ _ _ hkne q ⟨hinc₁, hinc₂⟩
      have hkv : (l₁.1 - 1) % 3 = (l₂.1 - 1) % 3 := congrArg Fin.val hkeq
      exact Fin.ext (by omega)
    · intro F hF
      have hf := (Finset.mem_filter.mp hF).2
      obtain ⟨k, hk⟩ := (d.triples_cover F q).mp hf
      have hF4 := F.2; have hk3 := k.2
      refine ⟨⟨1 + 3 * F.1 + k.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by dsimp only; omega⟩
      have h0 : 1 + 3 * F.1 + k.1 ≠ 0 := by omega
      have h13 : 1 + 3 * F.1 + k.1 < 13 := by omega
      simp only [decompInc, h0, ↓reduceIte, h13, ↓reduceDIte, q.2]
      have hFeq : (⟨(1 + 3 * F.1 + k.1 - 1) / 3, by omega⟩ : Fin 4) = F :=
        Fin.ext (by dsimp only; omega)
      have hkeq : (⟨(1 + 3 * F.1 + k.1 - 1) % 3, by omega⟩ : Fin 3) = k :=
        Fin.ext (by dsimp only; omega)
      rw [hFeq, hkeq]; exact hk
  have hcomp : (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = true).card +
      (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = false).card = 4 := by
    have hd : Disjoint (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = true)
        (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = false) := by
      rw [Finset.disjoint_left]; intro F h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rw [a] at b; cases b
    have hu : (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = true) ∪
        (Finset.univ.filter fun F : Fin 4 ↦ (d.pm q).testBit F.1 = false) = Finset.univ := by
      ext F; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases (d.pm q).testBit F.1 <;> simp
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  omega

/-- Each family `F ∈ Fin 4` misses exactly `E = M - 9` points of `Fin M`. -/
theorem Decomp.fam_miss_card {M E : ℕ} (hME : M = 9 + E) (d : Decomp M E) (F : Fin 4) :
    (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true).card = E := by
  set S : Fin 3 → Finset (Fin M) := fun k ↦
    Finset.univ.filter fun q : Fin M ↦ (d.triples F k).testBit q.1 = true
  have hcov : (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false) =
      S 0 ∪ S 1 ∪ S 2 := by
    ext q
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, d.triples_cover]
    constructor
    · rintro ⟨k, hk⟩; fin_cases k
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have hd01 : Disjoint (S 0) (S 1) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    exact d.triples_disj F 0 1 (by decide) q
      ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hd012 : Disjoint (S 0 ∪ S 1) (S 2) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases Finset.mem_union.mp h1 with h0 | h1'
    · exact d.triples_disj F 0 2 (by decide) q
        ⟨(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h2).2⟩
    · exact d.triples_disj F 1 2 (by decide) q
        ⟨(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2).2⟩
  have hcov_card :
      (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false).card = 9 := by
    rw [hcov, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      d.triples_card F 0, d.triples_card F 1, d.triples_card F 2]
  have hcomp : (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true).card +
      (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false).card = M := by
    have hd : Disjoint (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true)
        (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rw [a] at b; cases b
    have hu : (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true) ∪
        (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false) = Finset.univ := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases (d.pm q).testBit F.1 <;> simp
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  omega

/-- Every disjoint line `r` contains at least one point missed by family `F` (pigeonhole: `4`
points on line `r`, only `3` triples in family `F`, each meeting line `r` in at most `1` point). -/
theorem Decomp.line_hit_exists {M E : ℕ} (d : Decomp M E) (r : Fin E) (F : Fin 4) :
    ∃ q : Fin M, (d.em q).testBit r.1 = true ∧ (d.pm q).testBit F.1 = true := by
  by_contra hnone
  push Not at hnone
  set A := Finset.univ.filter fun q : Fin M ↦ (d.em q).testBit r.1 = true
  set B : Fin 3 → Finset (Fin M) := fun k ↦
    Finset.univ.filter fun q : Fin M ↦
      (d.em q).testBit r.1 = true ∧ (d.triples F k).testBit q.1 = true
  have hsub : A ⊆ B 0 ∪ B 1 ∪ B 2 := by
    intro q hq
    have hr := (Finset.mem_filter.mp hq).2
    have hpf : (d.pm q).testBit F.1 = false := by
      cases h : (d.pm q).testBit F.1
      · rfl
      · exact absurd h (hnone q hr)
    obtain ⟨k, hk⟩ := (d.triples_cover F q).mp hpf
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hk⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hk⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hk⟩)
  have hle : A.card ≤ (B 0).card + (B 1).card + (B 2).card :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hA : A.card = 4 := d.eline_card r
  have h0 : (B 0).card ≤ 1 := d.pair_e_f r F 0
  have h1 : (B 1).card ≤ 1 := d.pair_e_f r F 1
  have h2 : (B 2).card ≤ 1 := d.pair_e_f r F 2
  omega

/-- No two distinct points off `L_0` can share the same high-degree (`pop ≥ 2`) `em` mask. -/
theorem Decomp.em_high_inj {M E : ℕ} (hE : E ≤ 4) (d : Decomp M E) {q₁ q₂ : Fin M}
    (hge : 2 ≤ pop4 (d.em q₁)) (heq : d.em q₁ = d.em q₂) : q₁ = q₂ := by
  rw [pop4_eq_card hE (d.em_lt q₁)] at hge
  have h1lt : 1 < (Finset.univ.filter fun i : Fin E ↦ (d.em q₁).testBit i.1 = true).card := by
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp h1lt
  have h1 := (Finset.mem_filter.mp hr₁).2
  have h2 := (Finset.mem_filter.mp hr₂).2
  have hle := d.e_unique r₁ r₂ hne
  have hm1 : q₁ ∈ Finset.univ.filter fun q : Fin M ↦
      (d.em q).testBit r₁.1 = true ∧ (d.em q).testBit r₂.1 = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  have hm2 : q₂ ∈ Finset.univ.filter fun q : Fin M ↦
      (d.em q).testBit r₁.1 = true ∧ (d.em q).testBit r₂.1 = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ h1, heq ▸ h2⟩
  exact Finset.card_le_one.mp hle q₁ hm1 q₂ hm2

end SymAndCounts

end PaperLib.PointConfiguration
