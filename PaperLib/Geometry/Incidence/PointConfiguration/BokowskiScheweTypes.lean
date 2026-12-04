module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp

/-!
# Bokowski–Schewe (2005) Stage-1 `E`-Type Canonicalization and Line-0 Key

This module formalizes Stage 1 of the combinatorial classification around a globally minimal
line `L_0`: reducing any `DecompGood` configuration to one of finitely many canonical `E`-types
via `checkAllETypes`, and computing the exact `lineKeySpec` of line `0` via `lineKey0`.

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

namespace PaperLib.PointConfiguration

public section

/-! ### 4. Stage 1: Canonical `E`-Type Enumeration and Completeness -/

section Stage1

/-- Bit-loop accumulator for `permMask`. -/
@[expose] def permMaskGo (lp : List ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    let acc' := if Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1
      then Nat.lor acc (Nat.shiftLeft 1 (lp.getD r 0))
      else acc
    permMaskGo lp m r acc'

/-- Apply a list-encoded permutation `lp` on `{0, ..., E - 1}` to an `E`-bit mask `m`. -/
@[expose] def permMask (E : ℕ) (lp : List ℕ) (m : ℕ) : ℕ :=
  permMaskGo lp m E 0

/-- Construct the canonical `em` list of length `M` from its sorted list `hlist` of high-degree
(`pop ≥ 2`) masks: `hlist`, followed by `4 - lu[r]` copies of `1 <<< r` for `r = 0, ..., E - 1`,
padded with `0`s to length `M`. -/
@[expose] def emOfHlist (M E : ℕ) (hlist : List ℕ) : List ℕ :=
  let deg1 : List ℕ := (List.range E).flatMap fun r ↦
    let lu := (hlist.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length
    List.replicate (Nat.sub 4 lu) (Nat.shiftLeft 1 r)
  let base := hlist ++ deg1
  base ++ List.replicate (Nat.sub M base.length) 0

/-- Check whether a list `cur` of distinct high-degree (`pop ≥ 2`) masks is combinatorially valid:
no `E`-line gets `> 4` high-degree points, no pair `(r, t)` of `E`-lines meets in `≥ 2` points,
and `cur.length + ∑ (4 - lu[r]) ≤ M`. -/
@[expose] def isValidHighSet (M E : ℕ) (cur : List ℕ) : Bool :=
  let luOk := (List.range E).all fun r ↦
    Nat.ble (cur.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length 4
  let pairOk := (List.range E).all fun r ↦
    (List.range E).all fun t ↦
      if Nat.blt r t then
        Nat.ble (cur.filter fun m ↦
          Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1 &&
          Nat.beq (Nat.land (Nat.shiftRight m t) 1) 1).length 1
      else true
  let deg1 := (List.range E).foldl (fun acc r ↦
    let lu := (cur.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length
    Nat.add acc (Nat.sub 4 lu)) 0
  luOk && pairOk && Nat.ble (Nat.add cur.length deg1) M

/-- Auxiliary bit-shift walk for `subsetOfMask`. -/
@[expose] def subsetOfMaskGo : List ℕ → ℕ → List ℕ
  | [], _ => []
  | m :: ms, k =>
    if Nat.beq (Nat.land k 1) 1 then m :: subsetOfMaskGo ms (Nat.shiftRight k 1)
    else subsetOfMaskGo ms (Nat.shiftRight k 1)

/-- Subset of `highMasks` selected by bitmask `s`. -/
@[expose] def subsetOfMask (highMasks : List ℕ) (s : ℕ) : List ℕ :=
  subsetOfMaskGo highMasks s

/-- All `6` permutations of `[0, 1, 2]`. -/
@[expose] def perms3 : List (List ℕ) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- All `24` permutations of `[0, 1, 2, 3]`. -/
@[expose] def perms4 : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- Check whether `lp` is a valid permutation of `{0, ..., E - 1}`. -/
@[expose] def isPermOf (E : ℕ) (lp : List ℕ) : Bool :=
  Nat.beq lp.length E && (List.range E).all fun i ↦ lp.contains i

/-- Brute-force Stage-1 completeness checker: verifies that every valid subset of `highMasks`
maps via some permutation in `permsE` to an element of `canonHs`. -/
@[expose] def checkAllETypes (M E : ℕ) (highMasks : List ℕ) (permsE : List (List ℕ))
    (canonHs : List (List ℕ)) : Bool :=
  permsE.all (isPermOf E) &&
  (List.range (Nat.shiftLeft 1 highMasks.length)).all fun s ↦
    let cur := subsetOfMask highMasks s
    if isValidHighSet M E cur then
      permsE.any fun lp ↦ canonHs.contains (sortNatList (cur.map (permMask E lp)))
    else true

/-- Public defining equation for `checkAllETypes`. -/
theorem checkAllETypes_def (M E : ℕ) (highMasks : List ℕ) (permsE : List (List ℕ))
    (canonHs : List (List ℕ)) :
    checkAllETypes M E highMasks permsE canonHs =
      (permsE.all (isPermOf E) &&
        (List.range (Nat.shiftLeft 1 highMasks.length)).all fun s ↦
          let cur := subsetOfMask highMasks s
          if isValidHighSet M E cur then
            permsE.any fun lp ↦ canonHs.contains (sortNatList (cur.map (permMask E lp)))
          else true) := rfl

/-- Base case of `subsetOfMaskGo` on an empty list. -/
@[simp] theorem subsetOfMaskGo_nil (s : ℕ) : subsetOfMaskGo [] s = [] := rfl

/-- Convert a verified list permutation `lp` (`isPermOf E lp = true`) into `Equiv.Perm (Fin E)`. -/
noncomputable def permOfList {E : ℕ} (lp : List ℕ) (h : isPermOf E lp = true) :
    Equiv.Perm (Fin E) :=
  have hlen : lp.length = E := by
    simp only [isPermOf, Bool.and_eq_true, Nat.beq_eq] at h; exact h.1
  have hsurj : ∀ y : Fin E, ∃ x : Fin E, lp.getD x.1 0 = y.1 := by
    intro y
    simp only [isPermOf, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.contains_iff_mem] at h
    have hmem : y.1 ∈ lp := h.2 y.1 y.2
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [list_getD_eq_getElem _ _ hi, hget]
  have hlt : ∀ x : Fin E, lp.getD x.1 0 < E := by
    intro x
    by_contra hge
    have hcard :
        (Finset.univ.filter fun y : Fin E ↦ ∃ i : Fin E, lp.getD i.1 0 = y.1).card = E := by
      have : (Finset.univ.filter fun y : Fin E ↦ ∃ i : Fin E, lp.getD i.1 0 = y.1) =
          Finset.univ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hsurj y
      rw [this, Finset.card_fin]
    have hsub : (Finset.univ.filter fun y : Fin E ↦ ∃ i : Fin E, lp.getD i.1 0 = y.1) ⊆
        (Finset.univ.erase x).image fun i : Fin E ↦
          if h' : lp.getD i.1 0 < E then ⟨lp.getD i.1 0, h'⟩
          else ⟨0, by have := x.2; omega⟩ := by
      intro y hy
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hy).2
      have hne : i ≠ x := fun h ↦ by rw [h] at hi; exact hge (hi ▸ y.2)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp only [hi, y.2, ↓reduceDIte, Fin.eta]
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hle
    have := x.2; omega
  let f : Fin E → Fin E := fun x ↦ ⟨lp.getD x.1 0, hlt x⟩
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj y; exact ⟨x, Fin.ext hx⟩
  Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)

lemma permOfList_apply {E : ℕ} (lp : List ℕ) (h : isPermOf E lp = true) (r : Fin E) :
    (permOfList lp h r).1 = lp.getD r.1 0 := by
  simp [permOfList]

lemma permMask_eq_permBits {E : ℕ} (lp : List ℕ) (h : isPermOf E lp = true)
    {m : ℕ} (_hm : m < 2 ^ E) :
    permMask E lp m = permBits E (permOfList lp h) m := by
  let σ := permOfList lp h
  have hgo : ∀ k acc, k ≤ E →
      (∀ i : ℕ, (permMaskGo lp m k acc).testBit i =
        (acc.testBit i ||
          decide (∃ r : Fin E, r.1 < k ∧ m.testBit r.1 = true ∧ (σ r).1 = i))) := by
    intro k
    induction k with
    | zero =>
      intro acc _ i; simp [permMaskGo]
    | succ k ih =>
      intro acc hk i
      unfold permMaskGo
      rw [ih _ (by omega) i]
      have hbit : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1 = m.testBit k := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
        change (((m >>> k) &&& 1) == 1) = _
        rw [Nat.and_one_is_mod]
        have h2 : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases ((m >>> k) % 2) <;> rfl
      have hσk : lp.getD k 0 = (σ ⟨k, hk⟩).1 := (permOfList_apply lp h ⟨k, hk⟩).symm
      apply Bool.eq_iff_iff.mpr
      cases hmk : m.testBit k
      · simp only [hbit, hmk, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (ha | ⟨r, hr, hm', hσ⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨r, by omega, hm', hσ⟩
        · rintro (ha | ⟨r, hr, hm', hσ⟩)
          · exact Or.inl ha
          · by_cases hrk : r.1 = k
            · rw [hrk] at hm'; rw [hmk] at hm'; cases hm'
            · exact Or.inr ⟨r, by omega, hm', hσ⟩
      · simp only [hbit, hmk, ↓reduceIte]
        have hlor : (Nat.lor acc (Nat.shiftLeft 1 (lp.getD k 0))).testBit i =
            (acc.testBit i || decide ((σ ⟨k, hk⟩).1 = i)) := by
          change (acc ||| 1 <<< lp.getD k 0).testBit i = _
          rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hσk]
        rw [hlor]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((ha | hEq) | ⟨r, hr, hm', hσ⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hmk, hEq⟩
          · exact Or.inr ⟨r, by omega, hm', hσ⟩
        · rintro (ha | ⟨r, hr, hm', hσ⟩)
          · exact Or.inl (Or.inl ha)
          · by_cases hrk : r.1 = k
            · have hre : r = ⟨k, hk⟩ := Fin.ext hrk
              rw [hre] at hσ; exact Or.inl (Or.inr hσ)
            · exact Or.inr ⟨r, by omega, hm', hσ⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permMask, hgo E 0 (le_refl E) i]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hi : i < E
  · rw [testBit_permBits E σ m ⟨i, hi⟩]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, hmr, hσ⟩
      have hre : r = σ.symm ⟨i, hi⟩ := by
        apply σ.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hσ
      rw [← hre]; exact hmr
    · intro hm'
      exact ⟨σ.symm ⟨i, hi⟩, (σ.symm ⟨i, hi⟩).2, hm', by rw [Equiv.apply_symm_apply]⟩
  · have hlt := permBits_lt E σ m
    have hf : (permBits E σ m).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hf, decide_eq_false_iff_not]
    rintro ⟨r, _, _, hσ⟩; exact hi (hσ ▸ (σ r).2)

/-- Helper: given two lists of `ℕ` of length `M` that are permutations of each other, there is a
`πM : Equiv.Perm (Fin M)` matching their entries. -/
lemma exists_perm_of_list_perm {M : ℕ} {f : Fin M → ℕ} {L : List ℕ}
    (hperm : List.Perm (List.ofFn f) L) :
    ∃ πM : Equiv.Perm (Fin M), ∀ q : Fin M, f (πM.symm q) = L.getD q.1 0 := by
  have hlen : L.length = M := by
    have := hperm.length_eq; simp [List.length_ofFn] at this; exact this.symm
  revert f L
  induction M with
  | zero =>
    intro f L _ _; exact ⟨Equiv.refl _, fun q ↦ Fin.elim0 q⟩
  | succ M ih =>
    intro f L hperm hlen
    have hmem : L.getD M 0 ∈ List.ofFn f := by
      rw [hperm.mem_iff]
      have hM : M < L.length := by omega
      rw [list_getD_eq_getElem _ _ hM]; exact List.getElem_mem hM
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    let sw : Equiv.Perm (Fin (M + 1)) := Equiv.swap j ⟨M, Nat.lt_succ_self M⟩
    let f' : Fin M → ℕ := fun i ↦ f (sw i.castSucc)
    let L' : List ℕ := L.take M
    have hL'len : L'.length = M := by simp [L', hlen]
    have hLsplit : L = L' ++ [L.getD M 0] := by
      refine List.ext_getElem (by simp [hL'len, hlen]) fun i hi₁ hi₂ ↦ ?_
      by_cases hi : i < M
      · rw [List.getElem_append_left (by omega)]
        simp [L']
      · have hiM : i = M := by omega
        subst hiM
        rw [List.getElem_append_right (by omega)]
        simp only [hL'len, Nat.sub_self, List.getElem_singleton]
        exact (list_getD_eq_getElem L 0 hi₁).symm
    have hofFn_sw : List.Perm (List.ofFn f) (List.ofFn (fun i : Fin (M + 1) ↦ f (sw i))) := by
      have h1 : (List.ofFn f : Multiset ℕ) = (Finset.univ.val.map f) := by
        simp [List.ofFn_eq_map]
      have h2 : (List.ofFn (fun i : Fin (M + 1) ↦ f (sw i)) : Multiset ℕ) =
          (Finset.univ.val.map fun i ↦ f (sw i)) := by simp [List.ofFn_eq_map]
      rw [← Multiset.coe_eq_coe, h1, h2]
      have hmap : Finset.univ.val.map (fun i ↦ f (sw i)) =
          (Finset.univ.val.map sw).map f := by rw [Multiset.map_map]; rfl
      rw [hmap]
      congr 1
      have : Finset.univ.map sw.toEmbedding = Finset.univ := by
        ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true,
          Equiv.coe_toEmbedding]
        exact ⟨sw.symm x, Equiv.apply_symm_apply _ _⟩
      exact congrArg Finset.val this.symm
    have hofFn_split : List.ofFn (fun i : Fin (M + 1) ↦ f (sw i)) =
        List.ofFn f' ++ [L.getD M 0] := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hi_lt : i < M + 1 := by simpa using hi₁
      by_cases hi : i < M
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn, List.getElem_ofFn]
        rfl
      · have hiM : i = M := by omega
        subst hiM
        rw [List.getElem_append_right (by simp), List.getElem_ofFn]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, sw,
          Equiv.swap_apply_right, hj]
    have hperm' : List.Perm (List.ofFn f') L' := by
      have hcat : List.Perm (List.ofFn f' ++ [L.getD M 0]) (L' ++ [L.getD M 0]) := by
        rw [← hofFn_split, ← hLsplit]; exact hofFn_sw.symm.trans hperm
      exact (List.perm_append_right_iff [L.getD M 0]).mp hcat
    obtain ⟨π', hπ'⟩ := ih hperm' hL'len
    let extπ : Equiv.Perm (Fin (M + 1)) := {
      toFun := fun q ↦
        if hq : q.1 < M then (π' ⟨q.1, hq⟩).castSucc else ⟨M, Nat.lt_succ_self M⟩
      invFun := fun q ↦
        if hq : q.1 < M then (π'.symm ⟨q.1, hq⟩).castSucc else ⟨M, Nat.lt_succ_self M⟩
      left_inv := fun q ↦ by
        by_cases hq : q.1 < M
        · simp [hq]
        · have hqM : q = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by have := q.2; dsimp only; omega)
          simp [hqM]
      right_inv := fun q ↦ by
        by_cases hq : q.1 < M
        · simp [hq]
        · have hqM : q = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by have := q.2; dsimp only; omega)
          simp [hqM]
    }
    refine ⟨sw.trans extπ, fun q ↦ ?_⟩
    have hsw : sw.symm = sw := Equiv.symm_swap _ _
    simp only [Equiv.symm_trans_apply, hsw]
    by_cases hq : q.1 < M
    · have h1 : extπ.symm q = (π'.symm ⟨q.1, hq⟩).castSucc := by
        dsimp only [extπ, Equiv.coe_fn_symm_mk]
        simp [hq]
      rw [h1]
      have h2 := hπ' ⟨q.1, hq⟩
      simp only [f'] at h2
      rw [h2, list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
      simp [L']
    · have hqM : q = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by have := q.2; dsimp only; omega)
      rw [hqM]
      have h1 : extπ.symm ⟨M, Nat.lt_succ_self M⟩ = ⟨M, Nat.lt_succ_self M⟩ := by
        dsimp only [extπ, Equiv.coe_fn_symm_mk]
        simp
      rw [h1]; simp [sw, hj]

/-- Stage-1 completeness theorem: if `checkAllETypes` succeeds, then every `DecompGood`
configuration can be relabeled so that `List.ofFn d'.em = emOfHlist M E hlist` for some
canonical `hlist ∈ canonHs`. -/
theorem exists_canonEType {M E : ℕ} {hME : M = 9 + E} (hE : E ≤ 4)
    {highMasks : List ℕ} {permsE : List (List ℕ)} {canonHs : List (List ℕ)}
    (hHM_nd : highMasks.Nodup)
    (hHM_mem : ∀ m : ℕ, m < 2 ^ E → 2 ≤ pop4 m → m ∈ highMasks)
    (hHM_pop : ∀ m ∈ highMasks, 2 ≤ pop4 m)
    (hchk : checkAllETypes M E highMasks permsE canonHs = true)
    {d : Decomp M E} (hg : DecompGood hME d) :
    ∃ hlist ∈ canonHs, ∃ d' : Decomp M E,
      DecompGood hME d' ∧ List.ofFn d'.em = emOfHlist M E hlist := by
  simp only [checkAllETypes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨hperms, hall⟩
  -- Build the bitmask `s` of highMasks realized by `d.em`
  let realized (m : ℕ) : Bool := decide (∃ q : Fin M, d.em q = m)
  let s : ℕ := maskOfPred highMasks.length (fun i ↦ realized (highMasks.get ⟨i.1, i.2⟩))
  have hs_lt : s < Nat.shiftLeft 1 highMasks.length := by
    change s < 1 <<< highMasks.length
    rw [Nat.shiftLeft_eq, one_mul]; exact maskOfPred_lt _ _
  have hcur_eq : subsetOfMask highMasks s = highMasks.filter realized := by
    have hgo : ∀ (L : List ℕ) (k : ℕ),
        subsetOfMaskGo L k =
          (List.finRange L.length).filterMap fun i ↦
            if k.testBit i.1 then some (L.get i) else none := by
      intro L
      induction L with
      | nil => intro k; simp [subsetOfMaskGo]
      | cons a tl ih =>
        intro k
        unfold subsetOfMaskGo
        rw [ih (Nat.shiftRight k 1)]
        have hbit0 : Nat.beq (Nat.land k 1) 1 = k.testBit 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
          change ((k &&& 1) == 1) = _
          rw [Nat.and_one_is_mod]; have : k % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases (k % 2) <;> rfl
        rw [hbit0]
        simp only [List.length_cons, List.finRange_succ, List.filterMap_cons]
        have htail : (List.map Fin.succ (List.finRange tl.length)).filterMap
            (fun i ↦ if k.testBit i.1 then some ((a :: tl).get i) else none) =
            (List.finRange tl.length).filterMap
              (fun i ↦ if (Nat.shiftRight k 1).testBit i.1 then some (tl.get i) else none) := by
          rw [List.filterMap_map]
          congr 1; funext i
          change (if k.testBit (i.1 + 1) then some (tl.get i) else none) =
            (if (k >>> 1).testBit i.1 then some (tl.get i) else none)
          simp [Nat.testBit_shiftRight, Nat.add_comm 1 i.1]
        cases hk0 : k.testBit 0
        · simp only [Fin.val_zero, hk0, Bool.false_eq_true, ↓reduceIte]; exact htail.symm
        · simp only [Fin.val_zero, hk0, ↓reduceIte, List.get_eq_getElem, List.getElem_cons_zero]
          exact congrArg (a :: ·) htail.symm
    rw [subsetOfMask, hgo]
    have hfm : ∀ (L : List ℕ) (f : ℕ → Bool),
        (List.finRange L.length).filterMap
          (fun i ↦ if f (L.get i) then some (L.get i) else none) =
          L.filter f := by
      intro L f
      induction L with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.length_cons, List.finRange_succ, List.filterMap_cons, List.filter_cons,
          List.filterMap_map]
        cases hfa : f a <;> simp [hfa, ← ih]
    rw [← hfm highMasks realized]
    congr 1; funext i
    rw [testBit_maskOfPred]
  set cur := subsetOfMask highMasks s
  have hcur_nd : cur.Nodup := by rw [hcur_eq]; exact hHM_nd.filter _
  -- Bijection between high-degree points of d and elements of cur
  set Qh := Finset.univ.filter fun q : Fin M ↦ 2 ≤ pop4 (d.em q)
  have hmem_cur : ∀ m, m ∈ cur ↔ (2 ≤ pop4 m ∧ ∃ q : Fin M, d.em q = m) := by
    intro m; rw [hcur_eq, List.mem_filter]; simp only [realized, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hex⟩; exact ⟨hHM_pop m hm, hex⟩
    · rintro ⟨hpop, q, rfl⟩; exact ⟨hHM_mem _ (d.em_lt q) hpop, ⟨q, rfl⟩⟩
  have hlu_eq : ∀ r : Fin E,
      (cur.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r.1) 1) 1).length =
      (Qh.filter fun q : Fin M ↦ (d.em q).testBit r.1 = true).card := by
    intro r
    have hbit : ∀ m : ℕ, Nat.beq (Nat.land (Nat.shiftRight m r.1) 1) 1 = m.testBit r.1 := by
      intro m
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
      change (((m >>> r.1) &&& 1) == 1) = _; rw [Nat.and_one_is_mod]
      have : (m >>> r.1) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases ((m >>> r.1) % 2) <;> rfl
    rw [← List.toFinset_card_of_nodup (hcur_nd.filter _)]
    symm
    refine Finset.card_bij (fun q _ ↦ d.em q) ?_ ?_ ?_
    · intro q hq
      simp only [Qh, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [List.mem_toFinset, List.mem_filter, hmem_cur, hbit]
      exact ⟨⟨hq.1, q, rfl⟩, hq.2⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have hpop := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      exact d.em_high_inj hE hpop heq
    · intro m hm
      rw [List.mem_toFinset, List.mem_filter, hmem_cur, hbit] at hm
      rcases hm with ⟨⟨hpop, q, rfl⟩, htb⟩
      exact ⟨q, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop⟩, htb⟩, rfl⟩
  have hvalid : isValidHighSet M E cur = true := by
    unfold isValidHighSet
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq]
    have hbit : ∀ (m r : ℕ), Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1 = m.testBit r := by
      intro m r
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
      change (((m >>> r) &&& 1) == 1) = _; rw [Nat.and_one_is_mod]
      have : (m >>> r) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases ((m >>> r) % 2) <;> rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr
      rw [hlu_eq ⟨r, hr⟩, ← d.eline_card ⟨r, hr⟩]
      exact Finset.card_le_card (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.2)
    · intro r hr t ht
      split
      · rename_i hrt
        have hrt' : r < t := Nat.blt_eq.mp hrt
        have hne : (⟨r, hr⟩ : Fin E) ≠ ⟨t, ht⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Nat.ble_eq, ← List.toFinset_card_of_nodup (hcur_nd.filter _)]
        refine le_trans ?_ (d.e_unique ⟨r, hr⟩ ⟨t, ht⟩ hne)
        refine Finset.card_le_card_of_injOn (fun m ↦
          if h : ∃ q : Fin M, d.em q = m then h.choose else ⟨0, by omega⟩) ?_ ?_
        · intro m hm
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, hmem_cur] at hm
          simp only [Bool.and_eq_true, hbit] at hm
          rcases hm with ⟨⟨_, hex⟩, h1, h2⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hex,
            ↓reduceDIte]
          rw [hex.choose_spec]; exact ⟨h1, h2⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, hmem_cur] at hm₁ hm₂
          simp only [hm₁.1.2, hm₂.1.2, ↓reduceDIte] at heq
          rw [← hm₁.1.2.choose_spec, ← hm₂.1.2.choose_spec, heq]
      · rfl
    · -- cur.length + deg1 ≤ M
      have hcur_card : cur.length = Qh.card := by
        rw [← List.toFinset_card_of_nodup hcur_nd]
        symm
        refine Finset.card_bij (fun q _ ↦ d.em q) ?_ ?_ ?_
        · intro q hq
          rw [List.mem_toFinset, hmem_cur]
          exact ⟨(Finset.mem_filter.mp hq).2, q, rfl⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          exact d.em_high_inj hE (Finset.mem_filter.mp hq₁).2 heq
        · intro m hm
          rw [List.mem_toFinset, hmem_cur] at hm
          rcases hm with ⟨hpop, q, rfl⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop⟩, rfl⟩
      have hfold : ∀ (L : List ℕ) (acc : ℕ) (f : ℕ → ℕ),
          L.foldl (fun a r ↦ Nat.add a (f r)) acc = acc + (L.map f).sum := by
        intro L; induction L with
        | nil => intro acc f; simp
        | cons x xs ih =>
          intro acc f
          simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
          change acc + f x + (xs.map f).sum = acc + (f x + (xs.map f).sum)
          omega
      rw [hfold, zero_add]
      set Q1 := Finset.univ.filter fun q : Fin M ↦ pop4 (d.em q) = 1
      have hQ1_sum : ((List.range E).map fun r ↦
          4 - (cur.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length).sum =
          Q1.card := by
        have hsum_fin : ((List.range E).map fun r ↦
            4 - (cur.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length).sum =
            ∑ r : Fin E,
              (4 - (Qh.filter fun q : Fin M ↦ (d.em q).testBit r.1 = true).card) := by
          have hrng : List.range E = (List.finRange E).map Fin.val :=
            List.ext_getElem (by simp) fun i hi _ ↦ by simp
          rw [hrng, List.map_map, ← Fin.sum_univ_def]
          congr 1; funext r; exact congrArg (4 - ·) (hlu_eq r)
        rw [hsum_fin]
        have hdeg1_r : ∀ r : Fin E,
            4 - (Qh.filter fun q : Fin M ↦ (d.em q).testBit r.1 = true).card =
            (Q1.filter fun q : Fin M ↦ (d.em q).testBit r.1 = true).card := by
          intro r
          have htot := d.eline_card r
          set Er := Finset.univ.filter fun q : Fin M ↦ (d.em q).testBit r.1 = true
          have hdisj : Disjoint (Qh.filter fun q ↦ (d.em q).testBit r.1 = true)
              (Q1.filter fun q ↦ (d.em q).testBit r.1 = true) := by
            rw [Finset.disjoint_left]; intro q h1 h2
            have a := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have b := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            omega
          have hu : (Qh.filter fun q ↦ (d.em q).testBit r.1 = true) ∪
              (Q1.filter fun q ↦ (d.em q).testBit r.1 = true) = Er := by
            ext q
            simp only [Qh, Q1, Er, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro hr
              have hpos : 1 ≤ pop4 (d.em q) := by
                rw [pop4_eq_card hE (d.em_lt q)]
                exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
              by_cases h2 : 2 ≤ pop4 (d.em q)
              · exact Or.inl ⟨h2, hr⟩
              · exact Or.inr ⟨by omega, hr⟩
          have hadd := Finset.card_union_of_disjoint hdisj
          rw [hu, htot] at hadd; omega
        simp only [hdeg1_r]
        have hpart : Q1 = Finset.univ.biUnion fun r : Fin E ↦
            Q1.filter fun q ↦ (d.em q).testBit r.1 = true := by
          ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro hq
            have h1 :
                (Finset.univ.filter fun r : Fin E ↦ (d.em q).testBit r.1 = true).card = 1 := by
              rw [← pop4_eq_card hE (d.em_lt q)]; exact (Finset.mem_filter.mp hq).2
            have hpos :
                0 < (Finset.univ.filter fun r : Fin E ↦ (d.em q).testBit r.1 = true).card := by
              omega
            obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
            exact ⟨r, hq, (Finset.mem_filter.mp hr).2⟩
          · rintro ⟨_, hq, _⟩; exact hq
        have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin E)) : Set (Fin E))
            (fun r : Fin E ↦ Q1.filter fun q ↦ (d.em q).testBit r.1 = true) := by
          intro r₁ _ r₂ _ hne
          refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
          have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hr1 := (Finset.mem_filter.mp h1).2
          have hr2 := (Finset.mem_filter.mp h2).2
          have hge2 :
              2 ≤ (Finset.univ.filter fun r : Fin E ↦ (d.em q).testBit r.1 = true).card :=
            Finset.one_lt_card.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩,
              r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩, hne⟩
          rw [← pop4_eq_card hE (d.em_lt q)] at hge2; omega
        conv_rhs => rw [hpart, Finset.card_biUnion (fun r₁ hr₁ r₂ hr₂ hne ↦ hpd hr₁ hr₂ hne)]
      have hle_sum : cur.length + ((List.range E).map fun r ↦
          4 - (cur.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length).sum ≤
          M := by
        rw [hcur_card, hQ1_sum]
        have hd : Disjoint Qh Q1 := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.card_union_of_disjoint hd]
        exact le_trans (Finset.card_le_univ _) (by simp)
      exact hle_sum
  have hmatch := hall s hs_lt
  change (if isValidHighSet M E cur then _ else true) = true at hmatch
  simp only [hvalid, ↓reduceIte, List.any_eq_true, List.contains_iff_mem] at hmatch
  rcases hmatch with ⟨lp, hlp_mem, hcanon_mem⟩
  have hlp_perm : isPermOf E lp = true := hperms lp hlp_mem
  let σE := permOfList lp hlp_perm
  set hlist := sortNatList (cur.map (permMask E lp))
  let d1 := d.relabel (Equiv.refl _) σE (Equiv.refl _) (fun _ ↦ Equiv.refl _)
  have hg1 : DecompGood hME d1 := hg.relabel _ _ _ _
  -- Show `List.ofFn d1.em` is a permutation of `emOfHlist M E hlist`
  have hperm_em : List.Perm (List.ofFn d1.em) (emOfHlist M E hlist) := by
    have hcount_eq : ∀ v : ℕ, (List.ofFn d1.em).count v = (emOfHlist M E hlist).count v := by
      intro v
      have hcnt_fn : (List.ofFn d1.em).count v =
          (Finset.univ.filter fun q : Fin M ↦ d1.em q = v).card := by
        rw [List.count_ofFn]
      rw [hcnt_fn]
      have hd1_em : ∀ q : Fin M, d1.em q = permBits E σE (d.em q) := fun q ↦ rfl
      have hpop_pres : ∀ q : Fin M, pop4 (d1.em q) = pop4 (d.em q) := fun q ↦ by
        rw [pop4_eq_card hE (d1.em_lt q), pop4_eq_card hE (d.em_lt q)]
        refine Finset.card_bij (fun r _ ↦ σE.symm r) ?_
          (fun _ _ _ _ h ↦ σE.symm.injective h) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd1_em,
            testBit_permBits] at hr ⊢
          exact hr
        · intro r hr
          refine ⟨σE r, ?_, Equiv.symm_apply_apply _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd1_em, testBit_permBits,
            Equiv.symm_apply_apply] at hr ⊢
          exact hr
      have hcur_map_perm : List.Perm hlist (cur.map (permBits E σE)) := by
        refine (sortNatList_perm _).trans ?_
        have heq : cur.map (permMask E lp) = cur.map (permBits E σE) := by
          refine List.map_congr_left fun m hm ↦ ?_
          rw [hmem_cur] at hm; rcases hm with ⟨_, q, rfl⟩
          exact permMask_eq_permBits lp hlp_perm (d.em_lt q)
        rw [heq]
      have hlist_nd : hlist.Nodup := by
        rw [hcur_map_perm.nodup_iff]
        refine hcur_nd.map_on fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
        rw [hmem_cur] at hm₁ hm₂
        rcases hm₁ with ⟨_, q₁, rfl⟩; rcases hm₂ with ⟨_, q₂, rfl⟩
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < E
        · have htb := congrArg (fun x ↦ x.testBit (σE ⟨i, hi⟩).1) heq
          simpa [testBit_permBits_apply] using htb
        · have hlt1 : d.em q₁ < 2 ^ i :=
            lt_of_lt_of_le (d.em_lt q₁) (Nat.pow_le_pow_right (by omega) (by omega))
          have hlt2 : d.em q₂ < 2 ^ i :=
            lt_of_lt_of_le (d.em_lt q₂) (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
      have hhlist_mem : ∀ m, m ∈ hlist ↔ (2 ≤ pop4 m ∧ ∃ q : Fin M, d1.em q = m) := by
        intro m
        rw [hcur_map_perm.mem_iff, List.mem_map]
        constructor
        · rintro ⟨m₀, hm₀, rfl⟩
          rw [hmem_cur] at hm₀; rcases hm₀ with ⟨hpop, q, rfl⟩
          exact ⟨by rw [← hd1_em q, hpop_pres q]; exact hpop, q, rfl⟩
        · rintro ⟨hpop, q, rfl⟩
          refine ⟨d.em q,
            (hmem_cur _).mpr ⟨by rw [← hpop_pres q]; exact hpop, q, rfl⟩, rfl⟩
      have hlu_d1 : ∀ r : Fin E,
          (hlist.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r.1) 1) 1).length =
          (Finset.univ.filter fun q : Fin M ↦
            2 ≤ pop4 (d1.em q) ∧ (d1.em q).testBit r.1 = true).card := by
        intro r
        have hbit : ∀ m : ℕ, Nat.beq (Nat.land (Nat.shiftRight m r.1) 1) 1 = m.testBit r.1 := by
          intro m
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
          change (((m >>> r.1) &&& 1) == 1) = _; rw [Nat.and_one_is_mod]
          have : (m >>> r.1) % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases ((m >>> r.1) % 2) <;> rfl
        rw [← List.toFinset_card_of_nodup (hlist_nd.filter _)]
        symm
        refine Finset.card_bij (fun q _ ↦ d1.em q) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rw [List.mem_toFinset, List.mem_filter, hhlist_mem, hbit]
          exact ⟨⟨hq.1, q, rfl⟩, hq.2⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          exact d1.em_high_inj hE (Finset.mem_filter.mp hq₁).2.1 heq
        · intro m hm
          rw [List.mem_toFinset, List.mem_filter, hhlist_mem, hbit] at hm
          rcases hm with ⟨⟨hpop, q, rfl⟩, htb⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop, htb⟩, rfl⟩
      -- Now evaluate counts of `v` in the 3 parts of `emOfHlist`: hlist, deg1, and zeros!
      set deg1L := (List.range E).flatMap fun r ↦
        let lu := (hlist.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1).length
        List.replicate (Nat.sub 4 lu) (Nat.shiftLeft 1 r)
      have hdeg1_cnt : ∀ r : Fin E,
          (Finset.univ.filter fun q : Fin M ↦ d1.em q = 1 <<< r.1).card =
          4 - (hlist.filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m r.1) 1) 1).length := by
        intro r
        rw [hlu_d1 r]
        have htot := d1.eline_card r
        set S1 := Finset.univ.filter fun q : Fin M ↦ d1.em q = 1 <<< r.1
        set S2 := Finset.univ.filter fun q : Fin M ↦
          2 ≤ pop4 (d1.em q) ∧ (d1.em q).testBit r.1 = true
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have heq := (Finset.mem_filter.mp h1).2
          have hge := (Finset.mem_filter.mp h2).2.1
          have hpow_lt : (1 <<< r.1) < 2 ^ E := by
            rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) r.2
          rw [heq, pop4_eq_card hE hpow_lt] at hge
          have hcard1 :
              (Finset.univ.filter fun i : Fin E ↦ (1 <<< r.1).testBit i.1 = true).card = 1 := by
            have : (Finset.univ.filter fun i : Fin E ↦ (1 <<< r.1).testBit i.1 = true) = {r} := by
              ext i; simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
            rw [this, Finset.card_singleton]
          omega
        have hu : S1 ∪ S2 =
            Finset.univ.filter fun q : Fin M ↦ (d1.em q).testBit r.1 = true := by
          ext q; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (heq | ⟨_, hr⟩)
            · rw [heq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
            · exact hr
          · intro hr
            by_cases h2 : 2 ≤ pop4 (d1.em q)
            · exact Or.inr ⟨h2, hr⟩
            · left
              have hle1 : (Finset.univ.filter fun i : Fin E ↦
                  (d1.em q).testBit i.1 = true).card ≤ 1 := by
                rw [← pop4_eq_card hE (d1.em_lt q)]; omega
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
              by_cases hi : i < E
              · by_cases hir : r.1 = i
                · rw [← hir, hr]; simp
                · simp only [hir, decide_false]
                  cases htb : (d1.em q).testBit i
                  · rfl
                  · exfalso
                    have hne : r ≠ ⟨i, hi⟩ := fun h ↦ hir (congrArg Fin.val h)
                    have hlt2 : 1 < (Finset.univ.filter fun t : Fin E ↦
                        (d1.em q).testBit t.1 = true).card := Finset.one_lt_card.mpr
                      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
                       ⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩, hne⟩
                    omega
              · have hne : r.1 ≠ i := fun h ↦ hi (h ▸ r.2)
                simp only [hne, decide_false]
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (d1.em_lt q)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hu, htot] at hadd; omega
      have hdeg1_count_v : ∀ v : ℕ, deg1L.count v =
          if hv : ∃ r : Fin E, v = 1 <<< r.1 then
            4 - (hlist.filter fun m ↦
              Nat.beq (Nat.land (Nat.shiftRight m hv.choose.1) 1) 1).length
          else 0 := by
        intro v
        have hflat : ∀ (L : List ℕ) (f : ℕ → List ℕ),
            (L.flatMap f).count v = (L.map fun r ↦ (f r).count v).sum := by
          intro L f; induction L with
          | nil => rfl
          | cons a tl ih => simp [List.flatMap_cons, List.count_append, ih]
        rw [hflat]
        by_cases hv : ∃ r : Fin E, v = 1 <<< r.1
        · simp only [hv, ↓reduceDIte]
          set r0 := hv.choose
          have hr0 : v = 1 <<< r0.1 := hv.choose_spec
          have hrng : List.range E = (List.finRange E).map Fin.val :=
            List.ext_getElem (by simp) fun i hi _ ↦ by simp
          rw [hrng, List.map_map, ← Fin.sum_univ_def]
          rw [Finset.sum_eq_single r0]
          · simp [hr0, List.count_replicate]
          · intro r _ hne
            have hne2 : (1 <<< r.1) ≠ v := by
              rw [hr0, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
              intro h
              have := Nat.pow_right_injective (by omega : 2 ≤ 2) h
              exact hne (Fin.ext this)
            simp [List.count_replicate, hne2]
          · intro h; exact absurd (Finset.mem_univ r0) h
        · simp only [hv, ↓reduceDIte]
          apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          have hne : (1 <<< r) ≠ v := fun h ↦ hv ⟨⟨r, List.mem_range.mp hr⟩, h.symm⟩
          simp [List.count_replicate, hne]
      -- Total length of hlist ++ deg1L equals # of nonzero d1.em
      have hbase_len : (hlist ++ deg1L).length =
          (Finset.univ.filter fun q : Fin M ↦ d1.em q ≠ 0).card := by
        rw [List.length_append]
        have hhlen : hlist.length =
            (Finset.univ.filter fun q : Fin M ↦ 2 ≤ pop4 (d1.em q)).card := by
          rw [← List.toFinset_card_of_nodup hlist_nd]
          symm
          refine Finset.card_bij (fun q _ ↦ d1.em q) ?_ ?_ ?_
          · intro q hq
            rw [List.mem_toFinset, hhlist_mem]; exact ⟨(Finset.mem_filter.mp hq).2, q, rfl⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            exact d1.em_high_inj hE (Finset.mem_filter.mp hq₁).2 heq
          · intro m hm; rw [List.mem_toFinset, hhlist_mem] at hm
            rcases hm with ⟨hpop, q, rfl⟩
            exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop⟩, rfl⟩
        have hdlen : deg1L.length =
            (Finset.univ.filter fun q : Fin M ↦ pop4 (d1.em q) = 1).card := by
          have hfl : ∀ (L : List ℕ) (f : ℕ → List ℕ),
              (L.flatMap f).length = (L.map fun r ↦ (f r).length).sum := by
            intro L f; induction L with
            | nil => rfl
            | cons a tl ih => simp [List.flatMap_cons, ih]
          rw [hfl]
          have hrng : List.range E = (List.finRange E).map Fin.val :=
            List.ext_getElem (by simp) fun i hi _ ↦ by simp
          rw [hrng, List.map_map, ← Fin.sum_univ_def]
          simp only [Function.comp_apply, List.length_replicate]
          have hbiu : (Finset.univ.filter fun q : Fin M ↦ pop4 (d1.em q) = 1) =
              Finset.univ.biUnion fun r : Fin E ↦
                Finset.univ.filter fun q : Fin M ↦ d1.em q = 1 <<< r.1 := by
            ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · intro h1
              rw [pop4_eq_card hE (d1.em_lt q)] at h1
              obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
              refine ⟨r, Nat.eq_of_testBit_eq fun i ↦ ?_⟩
              rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
              by_cases hi : i < E
              · have hmem : (⟨i, hi⟩ : Fin E) ∈ ({r} : Finset (Fin E)) ↔
                    (d1.em q).testBit i = true := by
                  rw [← hr]; simp
                simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
                by_cases hir : r.1 = i
                · simp [hir, hmem.mp hir.symm]
                · simp only [hir, decide_false]
                  cases htb : (d1.em q).testBit i
                  · rfl
                  · exact absurd (hmem.mpr htb).symm hir
              · have hne : r.1 ≠ i := fun h ↦ hi (h ▸ r.2)
                simp only [hne, decide_false]
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (d1.em_lt q)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
            · rintro ⟨r, heq⟩
              have hpow_lt : (1 <<< r.1) < 2 ^ E := by
                rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) r.2
              rw [heq, pop4_eq_card hE hpow_lt]
              have :
                  (Finset.univ.filter fun i : Fin E ↦ (1 <<< r.1).testBit i.1 = true) = {r} := by
                ext i; simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
              rw [this, Finset.card_singleton]
          have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin E)) : Set (Fin E))
              (fun r : Fin E ↦ Finset.univ.filter fun q : Fin M ↦ d1.em q = 1 <<< r.1) := by
            intro r₁ _ r₂ _ hne
            refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
            have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
            rw [a, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul] at b
            exact hne (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) b))
          rw [hbiu, Finset.card_biUnion (fun r₁ hr₁ r₂ hr₂ hne ↦ hpd hr₁ hr₂ hne)]
          exact Finset.sum_congr rfl fun r _ ↦ (hdeg1_cnt r).symm
        rw [hhlen, hdlen]
        have hd : Disjoint (Finset.univ.filter fun q : Fin M ↦ 2 ≤ pop4 (d1.em q))
            (Finset.univ.filter fun q : Fin M ↦ pop4 (d1.em q) = 1) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext q
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [pop4_eq_card hE (d1.em_lt q)]
        constructor
        · rintro (h | h) <;> (intro hz; simp [hz] at h)
        · intro hne
          have hpos :
              0 < (Finset.univ.filter fun r : Fin E ↦ (d1.em q).testBit r.1 = true).card := by
            by_contra hz; push Not at hz
            have hemp : (Finset.univ.filter fun r : Fin E ↦ (d1.em q).testBit r.1 = true) = ∅ :=
              Finset.card_eq_zero.mp (by omega)
            apply hne; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.zero_testBit]
            by_cases hi : i < E
            · cases htb : (d1.em q).testBit i
              · rfl
              · have hmem : (⟨i, hi⟩ : Fin E) ∈ (∅ : Finset (Fin E)) :=
                  hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩
                exact absurd hmem (Finset.notMem_empty _)
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (d1.em_lt q)
                (Nat.pow_le_pow_right (by omega) (by omega)))
          omega
      -- Now split `emOfHlist` count by `v`
      change _ = ((hlist ++ deg1L) ++ List.replicate (M - (hlist ++ deg1L).length) 0).count v
      rw [List.count_append, List.count_append, List.count_replicate]
      by_cases hv0 : v = 0
      · subst hv0
        have hnot_h : 0 ∉ hlist := fun h ↦ by
          have := ((hhlist_mem 0).mp h).1; simp [pop4_def] at this
        have hnot_d : ¬∃ r : Fin E, 0 = 1 <<< r.1 := fun ⟨r, h⟩ ↦ by
          rw [Nat.shiftLeft_eq, one_mul] at h; exact absurd h.symm (by positivity)
        rw [List.count_eq_zero_of_not_mem hnot_h, hdeg1_count_v 0, hbase_len]
        simp only [hnot_d, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, zero_add]
        have hcomp : (Finset.univ.filter fun q : Fin M ↦ d1.em q = 0).card +
            (Finset.univ.filter fun q : Fin M ↦ d1.em q ≠ 0).card = M := by
          have hd : Disjoint (Finset.univ.filter fun q : Fin M ↦ d1.em q = 0)
              (Finset.univ.filter fun q : Fin M ↦ d1.em q ≠ 0) := by
            rw [Finset.disjoint_left]; intro q h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : (Finset.univ.filter fun q : Fin M ↦ d1.em q = 0) ∪
              (Finset.univ.filter fun q : Fin M ↦ d1.em q ≠ 0) = Finset.univ := by
            ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
        omega
      · have h0ne : (0 == v) = false := by simp [Ne.symm hv0]
        simp only [h0ne, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hdeg1_count_v v]
        by_cases hv1 : ∃ r : Fin E, v = 1 <<< r.1
        · simp only [hv1, ↓reduceDIte]
          rw [← hdeg1_cnt hv1.choose]
          have hnot_h : v ∉ hlist := fun h ↦ by
            have hge := ((hhlist_mem v).mp h).1
            have hpow_lt : (1 <<< hv1.choose.1) < 2 ^ E := by
              rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hv1.choose.2
            rw [hv1.choose_spec, pop4_eq_card hE hpow_lt] at hge
            have : (Finset.univ.filter fun i : Fin E ↦
                (1 <<< hv1.choose.1).testBit i.1 = true) = {hv1.choose} := by
              ext i; simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
            rw [this, Finset.card_singleton] at hge; omega
          rw [List.count_eq_zero_of_not_mem hnot_h, zero_add, ← hv1.choose_spec]
        · simp only [hv1, ↓reduceDIte, add_zero]
          by_cases hvh : v ∈ hlist
          · rw [List.count_eq_one_of_mem hlist_nd hvh]
            rcases (hhlist_mem v).mp hvh with ⟨hpop, q₀, hq₀⟩
            have hset : (Finset.univ.filter fun q : Fin M ↦ d1.em q = v) = {q₀} := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun hq ↦ d1.em_high_inj hE (by rw [hq]; exact hpop) (hq.trans hq₀.symm),
                fun hq ↦ hq ▸ hq₀⟩
            rw [hset, Finset.card_singleton]
          · rw [List.count_eq_zero_of_not_mem hvh, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro q _ hq
            have hpop_lt : pop4 v < 2 := by
              by_contra hge; push Not at hge
              exact hvh ((hhlist_mem v).mpr ⟨hge, q, hq⟩)
            have hpop_pos : 0 < pop4 v := by
              rw [pop4_eq_card hE (hq ▸ d1.em_lt q)]
              by_contra hz; push Not at hz
              have hzero :
                  (Finset.univ.filter fun i : Fin E ↦ v.testBit i.1 = true).card = 0 := by omega
              have hemp := Finset.card_eq_zero.mp hzero
              apply hv0; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.zero_testBit]
              by_cases hi : i < E
              · cases htb : v.testBit i
                · rfl
                · have hmem : (⟨i, hi⟩ : Fin E) ∈ (∅ : Finset (Fin E)) :=
                    hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩
                  exact absurd hmem (Finset.notMem_empty _)
              · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hq ▸ d1.em_lt q)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
            have hpop1 : (Finset.univ.filter fun i : Fin E ↦ v.testBit i.1 = true).card = 1 := by
              rw [← pop4_eq_card hE (hq ▸ d1.em_lt q)]; omega
            obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hpop1
            apply hv1; refine ⟨r, Nat.eq_of_testBit_eq fun i ↦ ?_⟩
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases hi : i < E
            · have hmem :
                  (⟨i, hi⟩ : Fin E) ∈ ({r} : Finset (Fin E)) ↔ v.testBit i = true := by
                rw [← hr]; simp
              simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
              by_cases hir : r.1 = i
              · simp [hir, hmem.mp hir.symm]
              · simp only [hir, decide_false]
                cases htb : v.testBit i
                · rfl
                · exact absurd (hmem.mpr htb).symm hir
            · have hne : r.1 ≠ i := fun h ↦ hi (h ▸ r.2)
              simp only [hne, decide_false]
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hq ▸ d1.em_lt q)
                (Nat.pow_le_pow_right (by omega) (by omega)))
    exact List.perm_iff_count.mpr hcount_eq
  obtain ⟨πM, hπM⟩ := exists_perm_of_list_perm hperm_em
  let d' := d1.relabel πM (Equiv.refl _) (Equiv.refl _) (fun _ ↦ Equiv.refl _)
  refine ⟨hlist, hcanon_mem, d', hg1.relabel _ _ _ _, ?_⟩
  have hlen : (emOfHlist M E hlist).length = M := by
    have := hperm_em.length_eq; simp [List.length_ofFn] at this; exact this.symm
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  have hiM : i < M := by simpa using hi₁
  simp only [List.getElem_ofFn, d', Decomp.relabel_em]
  have hpb : permBits E (Equiv.refl _) (d1.em (πM.symm ⟨i, hiM⟩)) =
      d1.em (πM.symm ⟨i, hiM⟩) := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < E
    · exact testBit_permBits E (Equiv.refl _) _ ⟨k, hk⟩
    · have hlt1 : permBits E (Equiv.refl _) (d1.em (πM.symm ⟨i, hiM⟩)) < 2 ^ k :=
        lt_of_lt_of_le (permBits_lt E _ _) (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt2 : d1.em (πM.symm ⟨i, hiM⟩) < 2 ^ k :=
        lt_of_lt_of_le (d1.em_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  rw [hpb, hπM ⟨i, hiM⟩, list_getD_eq_getElem _ _ hi₂]

end Stage1

/-! ### 5. Exact Formula for `lineKeySpec` at Line `0` -/

section LineKey0

/-- Compute `lineKeySpec (decompInc hME d) 0` directly from `em` and `pm` (length `M` lists).
Because `lineKeySpec` at line `0` depends only on the `E` disjoint lines (encoded by `em`) and
the `4` missing-point sets (encoded by `pm`), this value is constant across the entire Stage-3
search for a fixed `(em, pm)` pair. -/
@[expose] def lineKey0 (_M E : ℕ) (em pm : List ℕ) : ℕ :=
  let c2 := (em.filter fun m ↦ Nat.beq (pop4 m) 2).length
  let c3 := (em.filter fun m ↦ Nat.beq (pop4 m) 3).length
  let c4 := (em.filter fun m ↦ Nat.beq (pop4 m) 4).length
  let eint := Nat.add c2 (Nat.add (Nat.mul 3 c3) (Nat.mul 6 c4))
  let edeg (r : ℕ) : ℕ :=
    ((List.range E).filter fun t ↦
      !Nat.beq t r && em.any fun m ↦
        Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1 &&
        Nat.beq (Nat.land (Nat.shiftRight m t) 1) 1).length
  let edegs := sortNatList ((List.range E).map edeg)
  let ekey := edegs.foldl (fun acc d ↦ Nat.add (Nat.shiftLeft acc 3) d)
    (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft eint 4) (Nat.sub 15 c4)) 4) (Nat.sub 15 c3))
  let pairCnt (i j : ℕ) : ℕ :=
    (pm.filter fun m ↦
      Nat.beq (Nat.land (Nat.shiftRight m i) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight m j) 1) 0).length
  let ps := sortNatList [pairCnt 0 1, pairCnt 0 2, pairCnt 0 3,
    pairCnt 1 2, pairCnt 1 3, pairCnt 2 3]
  ps.foldl (fun acc c ↦ Nat.add (Nat.shiftLeft acc 4) c) ekey

theorem lineKey0_eq_spec {M E : ℕ} {hME : M = 9 + E} (hE : E ≤ 4)
    (d : Decomp M E) :
    lineKeySpec (decompInc hME d) ⟨0, by omega⟩ =
      lineKey0 M E (List.ofFn d.em) (List.ofFn d.pm) := by
  set inc := decompInc hME d
  set l0 : Fin (M + 4) := ⟨0, by omega⟩
  have hbit : ∀ (m r : ℕ), Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1 = m.testBit r := by
    intro m r
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    change (((m >>> r) &&& 1) == 1) = _; rw [Nat.and_one_is_mod]
    have : (m >>> r) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases ((m >>> r) % 2) <;> rfl
  have hbit0 : ∀ (m r : ℕ), Nat.beq (Nat.land (Nat.shiftRight m r) 1) 0 = !m.testBit r := by
    intro m r
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    change (((m >>> r) &&& 1) == 0) = _; rw [Nat.and_one_is_mod]
    have : (m >>> r) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases ((m >>> r) % 2) <;> rfl
  -- Identify D = {13 + r | r : Fin E} and rest = {q | q : Fin M}
  set D := Finset.univ.filter fun l₂ : Fin (M + 4) ↦
    l₂ ≠ l0 ∧ ∀ p : Fin (M + 4), ¬(inc p l0 = true ∧ inc p l₂ = true)
  have hD_iff : ∀ l₂ : Fin (M + 4), l₂ ∈ D ↔ 13 ≤ l₂.1 := by
    intro l₂
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hdisj⟩
      by_contra hlt
      have h0 : l₂.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      set F : Fin 4 := ⟨(l₂.1 - 1) / 3, by omega⟩
      apply hdisj ⟨M + F.1, by omega⟩
      refine ⟨by simp [inc, decompInc_def, l0], ?_⟩
      simp [inc, decompInc_def, h0, show l₂.1 < 13 by omega, F]
    · intro h13
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [l0] at this; omega,
        fun p ⟨h1, h2⟩ ↦ ?_⟩
      simp only [inc, decompInc_def, l0, ↓reduceIte, decide_eq_true_eq] at h1
      have h0 : l₂.1 ≠ 0 := by omega
      have hn13 : ¬(l₂.1 < 13) := by omega
      have hnp : ¬(p.1 < M) := by omega
      simp [inc, decompInc_def, h0, hn13, hnp] at h2
  have hrest_iff : ∀ p : Fin (M + 4), inc p l0 = false ↔ p.1 < M := by
    intro p; simp only [inc, decompInc_def, l0, ↓reduceIte, decide_eq_false_iff_not]; omega
  have hdeg_eq : ∀ q : Fin M,
      (D.filter fun l₂ ↦ inc ⟨q.1, by omega⟩ l₂ = true).card = pop4 (d.em q) := by
    intro q
    rw [pop4_eq_card hE (d.em_lt q)]
    refine Finset.card_bij (fun l₂ hl₂ ↦ ⟨l₂.1 - 13, by
      have := (hD_iff l₂).mp (Finset.mem_filter.mp hl₂).1; omega⟩) ?_ ?_ ?_
    · intro l₂ hl₂
      rcases Finset.mem_filter.mp hl₂ with ⟨hlD, hinc⟩
      have h13 := (hD_iff l₂).mp hlD
      have h0 : l₂.1 ≠ 0 := by omega
      have hn13 : ¬(l₂.1 < 13) := by omega
      simp only [inc, decompInc_def, h0, ↓reduceIte, hn13, ↓reduceDIte, q.2] at hinc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    · intro a ha b hb heq
      have ha13 := (hD_iff a).mp (Finset.mem_filter.mp ha).1
      have hb13 := (hD_iff b).mp (Finset.mem_filter.mp hb).1
      have hv := congrArg Fin.val heq; dsimp at hv
      exact Fin.ext (by omega)
    · intro r hr
      have htb := (Finset.mem_filter.mp hr).2
      have hrE := r.2
      refine ⟨⟨13 + r.1, by omega⟩,
        Finset.mem_filter.mpr ⟨(hD_iff _).mpr (by dsimp; omega), ?_⟩,
        Fin.ext (by simp)⟩
      have h0 : 13 + r.1 ≠ 0 := by omega
      have hn13 : ¬(13 + r.1 < 13) := by omega
      simp only [inc, decompInc_def, h0, ↓reduceIte, hn13, ↓reduceDIte, q.2,
        Nat.add_sub_cancel_left]
      exact htb
  have hc_eq : ∀ k : ℕ,
      ((Finset.univ.filter fun p : Fin (M + 4) ↦ inc p l0 = false).filter fun p ↦
        (D.filter fun l₂ ↦ inc p l₂ = true).card = k).card =
      ((List.ofFn d.em).filter fun m ↦ Nat.beq (pop4 m) k).length := by
    intro k
    have hlen : ((List.ofFn d.em).filter fun m ↦ Nat.beq (pop4 m) k).length =
        (Finset.univ.filter fun q : Fin M ↦ pop4 (d.em q) = k).card := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
        ((List.nodup_finRange M).filter _)]
      congr 1; ext q
      simp [Function.comp_apply, Nat.beq_eq]
    rw [hlen]
    refine Finset.card_bij (fun p hp ↦ ⟨p.1, (hrest_iff p).mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp).1).2⟩) ?_
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)) ?_
    · intro p hp
      have hcard := (Finset.mem_filter.mp hp).2
      have hlt := (hrest_iff p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hdeg_eq ⟨p.1, hlt⟩]; exact hcard
    · intro q hq
      have hpop := (Finset.mem_filter.mp hq).2
      refine ⟨⟨q.1, by omega⟩, ?_, Fin.ext rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hrest_iff _).mpr q.2⟩, (hdeg_eq q).trans hpop⟩
  -- Compare edegs multiset
  have hedegs : (D.val.map fun l₁ ↦ (D.filter fun l₂ ↦ l₂ ≠ l₁ ∧
      ∃ p : Fin (M + 4), inc p l₁ = true ∧ inc p l₂ = true).card).sort (· ≤ ·) =
      sortNatList ((List.range E).map fun r ↦
        ((List.range E).filter fun t ↦
          !Nat.beq t r && (List.ofFn d.em).any fun m ↦
            Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1 &&
            Nat.beq (Nat.land (Nat.shiftRight m t) 1) 1).length) := by
    let emb : Fin E ↪ Fin (M + 4) :=
      ⟨fun r ↦ ⟨13 + r.1, by omega⟩, fun a b h ↦ by
        have hv : 13 + a.1 = 13 + b.1 := congrArg (Fin.val : Fin (M + 4) → ℕ) h
        exact Fin.ext (by omega)⟩
    have hemb_val : ∀ x : Fin E, (emb x).1 = 13 + x.1 := fun _ ↦ rfl
    have hemb_inc : ∀ (p : Fin (M + 4)) (x : Fin E),
        inc p (emb x) = if hlt : p.1 < M then (d.em ⟨p.1, hlt⟩).testBit x.1 else false := by
      intro p x
      have h0 : 13 + x.1 ≠ 0 := by omega
      have h13 : ¬(13 + x.1 < 13) := by omega
      simp only [inc, decompInc_def, hemb_val, h0, ↓reduceIte, h13, ↓reduceDIte,
        Nat.add_sub_cancel_left]
    have hD_map : D = Finset.univ.map emb := by
      ext l₂; simp only [hD_iff, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨⟨l₂.1 - 13, by omega⟩, Fin.ext (by rw [hemb_val]; dsimp only; omega)⟩,
        fun ⟨r, hr⟩ ↦ by
          have hv := congrArg (Fin.val : Fin (M + 4) → ℕ) hr
          rw [hemb_val] at hv; omega⟩
    have hms_eq : (D.val.map fun l₁ ↦ (D.filter fun l₂ ↦ l₂ ≠ l₁ ∧
        ∃ p : Fin (M + 4), inc p l₁ = true ∧ inc p l₂ = true).card) =
        Multiset.ofList ((List.range E).map fun r ↦
          ((List.range E).filter fun t ↦
            !Nat.beq t r && (List.ofFn d.em).any fun m ↦
              Nat.beq (Nat.land (Nat.shiftRight m r) 1) 1 &&
              Nat.beq (Nat.land (Nat.shiftRight m t) 1) 1).length) := by
      rw [hD_map, Finset.map_val, Multiset.map_map]
      have hfin : (Finset.univ : Finset (Fin E)).val = Multiset.ofList (List.finRange E) := rfl
      have hrng : List.range E = (List.finRange E).map Fin.val :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hfin, Multiset.map_coe, hrng, List.map_map]
      congr 1; apply List.map_congr_left; intro r _
      dsimp only [Function.comp_apply]
      rw [List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange E).filter _)]
      rw [Finset.filter_map, Finset.card_map]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_true, List.mem_ofFn, hbit]
      have hbeq_f : ∀ a b : ℕ, (Nat.beq a b = false) ↔ a ≠ b := fun a b ↦ by
        change ((a == b) = false) ↔ a ≠ b; exact beq_eq_false_iff_ne
      rw [hbeq_f]
      constructor
      · rintro ⟨hne, p, hp1, hp2⟩
        rw [hemb_inc] at hp1 hp2
        by_cases hlt : p.1 < M
        · simp only [hlt, ↓reduceDIte] at hp1 hp2
          exact ⟨fun h ↦ hne (congrArg emb (Fin.ext h)),
            d.em ⟨p.1, hlt⟩, ⟨⟨p.1, hlt⟩, rfl⟩, hp1, hp2⟩
        · simp only [hlt, ↓reduceDIte, Bool.false_eq_true] at hp1
      · rintro ⟨hne, _, ⟨q, rfl⟩, h1, h2⟩
        refine ⟨fun h ↦ hne (congrArg Fin.val (emb.injective h)), ⟨q.1, by omega⟩, ?_, ?_⟩
        · rw [hemb_inc]; simp only [q.2, ↓reduceDIte]; exact h1
        · rw [hemb_inc]; simp only [q.2, ↓reduceDIte]; exact h2
    rw [hms_eq]
    exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (sortNatList_pairwise _)
      ((Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).trans (sortNatList_perm _).symm)
  -- Compare pair counts for the 4 points on l0: {M, M+1, M+2, M+3}
  set p0 : Fin (M + 4) := ⟨M, by omega⟩
  set p1 : Fin (M + 4) := ⟨M + 1, by omega⟩
  set p2 : Fin (M + 4) := ⟨M + 2, by omega⟩
  set p3 : Fin (M + 4) := ⟨M + 3, by omega⟩
  have hpts0 : (Finset.univ.filter fun p : Fin (M + 4) ↦ inc p l0 = true) = {p0, p1, p2, p3} := by
    ext p; simp only [inc, decompInc_def, l0, ↓reduceIte, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      p0, p1, p2, p3]
    omega
  have hpair_eq : ∀ F₁ F₂ : Fin 4, F₁ ≠ F₂ →
      (Finset.univ.filter fun q : Fin (M + 4) ↦
        ∀ p ∈ ({⟨M + F₁.1, by omega⟩, ⟨M + F₂.1, by omega⟩} : Finset (Fin (M + 4))),
          q ≠ p ∧ ∃ l' : Fin (M + 4),
            l' ≠ l0 ∧ inc p l' = true ∧ inc q l' = true).card =
      ((List.ofFn d.pm).filter fun m ↦
        Nat.beq (Nat.land (Nat.shiftRight m F₁.1) 1) 0 &&
        Nat.beq (Nat.land (Nat.shiftRight m F₂.1) 1) 0).length := by
    intro F₁ F₂ hne
    have hlen : ((List.ofFn d.pm).filter fun m ↦
        Nat.beq (Nat.land (Nat.shiftRight m F₁.1) 1) 0 &&
        Nat.beq (Nat.land (Nat.shiftRight m F₂.1) 1) 0).length =
        (Finset.univ.filter fun q : Fin M ↦
          (d.pm q).testBit F₁.1 = false ∧ (d.pm q).testBit F₂.1 = false).card := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      congr 1; ext q
      simp only [Function.comp_apply, List.mem_toFinset, List.mem_filter, List.mem_finRange,
        true_and, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, hbit0, Bool.not_eq_true']
    rw [hlen]
    have hcol : ∀ (F : Fin 4) (q : Fin (M + 4)),
        (q ≠ ⟨M + F.1, by omega⟩ ∧ ∃ l' : Fin (M + 4),
          l' ≠ l0 ∧ inc ⟨M + F.1, by omega⟩ l' = true ∧ inc q l' = true) ↔
        ∃ hlt : q.1 < M, (d.pm ⟨q.1, hlt⟩).testBit F.1 = false := by
      intro F q
      constructor
      · rintro ⟨hqne, l', hl'0, h1, h2⟩
        have hl0' : l'.1 ≠ 0 := fun h ↦ hl'0 (Fin.ext h)
        have h13 : l'.1 < 13 := by
          by_contra hge
          simp [inc, decompInc_def, hl0', hge, show ¬(M + F.1 < M) by omega] at h1
        simp only [inc, decompInc_def, hl0', ↓reduceIte, h13, ↓reduceDIte,
          show ¬(M + F.1 < M) by omega, decide_eq_true_eq] at h1
        have hF : (⟨(l'.1 - 1) / 3, by omega⟩ : Fin 4) = F := Fin.ext (by dsimp; omega)
        by_cases hlt : q.1 < M
        · simp only [inc, decompInc_def, hl0', ↓reduceIte, h13, ↓reduceDIte, hlt, hF] at h2
          exact ⟨hlt, (d.triples_cover F ⟨q.1, hlt⟩).mpr ⟨_, h2⟩⟩
        · simp only [inc, decompInc_def, hl0', ↓reduceIte, h13, ↓reduceDIte, hlt,
            decide_eq_true_eq] at h2
          exact absurd (Fin.ext (by have := congrArg Fin.val hF; dsimp only at this ⊢; omega)) hqne
      · rintro ⟨hlt, hpf⟩
        obtain ⟨k, hk⟩ := (d.triples_cover F ⟨q.1, hlt⟩).mp hpf
        have hF4 := F.2; have hk3 := k.2
        refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          ⟨1 + 3 * F.1 + k.1, by omega⟩,
          fun h ↦ by have := congrArg Fin.val h; dsimp [l0] at this; omega, ?_, ?_⟩
        · have h13 : 1 + 3 * F.1 + k.1 < 13 := by omega
          simp [inc, decompInc_def, h13, show ¬(M + F.1 < M) by omega,
            show (1 + 3 * F.1 + k.1 - 1) / 3 = F.1 by omega]
        · have h0 : 1 + 3 * F.1 + k.1 ≠ 0 := by omega
          have h13 : 1 + 3 * F.1 + k.1 < 13 := by omega
          simp only [inc, decompInc_def, h0, ↓reduceIte, h13, ↓reduceDIte, hlt]
          have hFeq : (⟨(1 + 3 * F.1 + k.1 - 1) / 3, by omega⟩ : Fin 4) = F :=
            Fin.ext (by dsimp; omega)
          have hkeq : (⟨(1 + 3 * F.1 + k.1 - 1) % 3, by omega⟩ : Fin 3) = k :=
            Fin.ext (by dsimp; omega)
          rw [hFeq, hkeq]; exact hk
    refine Finset.card_bij (fun q hq ↦ ⟨q.1, by
      have h1 := (Finset.mem_filter.mp hq).2 ⟨M + F₁.1, by omega⟩ (by simp)
      exact ((hcol F₁ q).mp h1).1⟩) ?_
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)) ?_
    · intro q hq
      have h1 := (hcol F₁ q).mp ((Finset.mem_filter.mp hq).2 ⟨M + F₁.1, by omega⟩ (by simp))
      have h2 := (hcol F₂ q).mp ((Finset.mem_filter.mp hq).2 ⟨M + F₂.1, by omega⟩ (by simp))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2, h2.2⟩
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
      refine ⟨⟨q.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact (hcol F₁ _).mpr ⟨q.2, h1⟩
      · rw [Finset.mem_singleton.mp hp']; exact (hcol F₂ _).mpr ⟨q.2, h2⟩
  have hps_sort :
      (((Finset.univ.filter fun p : Fin (M + 4) ↦ inc p l0 = true).powersetCard 2).val.map
        fun s ↦ (Finset.univ.filter fun q : Fin (M + 4) ↦ ∀ p ∈ s,
          q ≠ p ∧ ∃ l' : Fin (M + 4),
            l' ≠ l0 ∧ inc p l' = true ∧ inc q l' = true).card).sort
        (· ≤ ·) =
      sortNatList
        [((List.ofFn d.pm).filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m 0) 1) 0 &&
            Nat.beq (Nat.land (Nat.shiftRight m 1) 1) 0).length,
         ((List.ofFn d.pm).filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m 0) 1) 0 &&
            Nat.beq (Nat.land (Nat.shiftRight m 2) 1) 0).length,
         ((List.ofFn d.pm).filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m 0) 1) 0 &&
            Nat.beq (Nat.land (Nat.shiftRight m 3) 1) 0).length,
         ((List.ofFn d.pm).filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m 1) 1) 0 &&
            Nat.beq (Nat.land (Nat.shiftRight m 2) 1) 0).length,
         ((List.ofFn d.pm).filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m 1) 1) 0 &&
            Nat.beq (Nat.land (Nat.shiftRight m 3) 1) 0).length,
         ((List.ofFn d.pm).filter fun m ↦ Nat.beq (Nat.land (Nat.shiftRight m 2) 1) 0 &&
            Nat.beq (Nat.land (Nat.shiftRight m 3) 1) 0).length] := by
    have hpow : ({p0, p1, p2, p3} : Finset (Fin (M + 4))).powersetCard 2 =
        {{p0, p1}, {p0, p2}, {p0, p3}, {p1, p2}, {p1, p3}, {p2, p3}} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hcard⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
        have hx := hsub (by simp : x ∈ ({x, y} : Finset _))
        have hy := hsub (by simp : y ∈ ({x, y} : Finset _))
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | (simp [Finset.pair_comm])
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          exact ⟨by simp, Finset.card_pair
            (by intro h; have := congrArg Fin.val h; dsimp [p0, p1, p2, p3] at this; omega)⟩
    have hval : (({p0, p1, p2, p3} : Finset (Fin (M + 4))).powersetCard 2).val =
        Multiset.ofList [{p0, p1}, {p0, p2}, {p0, p3}, {p1, p2}, {p1, p3}, {p2, p3}] := by
      rw [hpow]
      have hne_pair : ∀ (a b c d : Fin (M + 4)), a.1 < b.1 → c.1 < d.1 →
          (a.1 ≠ c.1 ∨ b.1 ≠ d.1) → ({a, b} : Finset _) ≠ {c, d} := by
        intro a b c d hab hcd hne h
        have ha : a ∈ ({c, d} : Finset _) := by rw [← h]; simp
        have hb : b ∈ ({c, d} : Finset _) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      have hnm1 : ({p0, p1} : Finset _) ∉
          ({{p0, p2}, {p0, p3}, {p1, p2}, {p1, p3}, {p2, p3}} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h) <;>
          exact hne_pair _ _ _ _ (by dsimp [p0, p1, p2, p3]; omega)
            (by dsimp [p0, p1, p2, p3]; omega) (by dsimp [p0, p1, p2, p3]; omega) h
      have hnm2 : ({p0, p2} : Finset _) ∉
          ({{p0, p3}, {p1, p2}, {p1, p3}, {p2, p3}} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h) <;>
          exact hne_pair _ _ _ _ (by dsimp [p0, p1, p2, p3]; omega)
            (by dsimp [p0, p1, p2, p3]; omega) (by dsimp [p0, p1, p2, p3]; omega) h
      have hnm3 : ({p0, p3} : Finset _) ∉ ({{p1, p2}, {p1, p3}, {p2, p3}} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;>
          exact hne_pair _ _ _ _ (by dsimp [p0, p1, p2, p3]; omega)
            (by dsimp [p0, p1, p2, p3]; omega) (by dsimp [p0, p1, p2, p3]; omega) h
      have hnm4 : ({p1, p2} : Finset _) ∉ ({{p1, p3}, {p2, p3}} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;>
          exact hne_pair _ _ _ _ (by dsimp [p0, p1, p2, p3]; omega)
            (by dsimp [p0, p1, p2, p3]; omega) (by dsimp [p0, p1, p2, p3]; omega) h
      have hnm5 : ({p1, p3} : Finset _) ∉ ({{p2, p3}} : Finset _) := by
        simp only [Finset.mem_singleton]; intro h
        exact hne_pair _ _ _ _ (by dsimp [p0, p1, p2, p3]; omega)
          (by dsimp [p0, p1, p2, p3]; omega) (by dsimp [p0, p1, p2, p3]; omega) h
      rw [Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2,
        Finset.insert_val_of_notMem hnm3, Finset.insert_val_of_notMem hnm4,
        Finset.insert_val_of_notMem hnm5, Finset.singleton_val]
      rfl
    rw [hpts0, hval, Multiset.map_coe, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_singleton]
    have e01 := hpair_eq 0 1 (by decide)
    have e02 := hpair_eq 0 2 (by decide)
    have e03 := hpair_eq 0 3 (by decide)
    have e12 := hpair_eq 1 2 (by decide)
    have e13 := hpair_eq 1 3 (by decide)
    have e23 := hpair_eq 2 3 (by decide)
    have hv3 : (3 : Fin 4).1 = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.add_zero] at e01 e02 e03 e12 e13 e23
    rw [e01, e02, e03, e12, e13, e23]
    exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (sortNatList_pairwise _)
      ((Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).trans (sortNatList_perm _).symm)
  -- Assemble lineKeySpec = lineKey0
  rw [lineKeySpec_def, eKeySpec_def]; unfold lineKey0
  dsimp only
  have hsh3 : ∀ a b : ℕ, Nat.add (Nat.shiftLeft a 3) b = a * 8 + b := fun a b ↦ by
    change (a <<< 3) + b = _; rw [Nat.shiftLeft_eq]
  have hsh4 : ∀ a b : ℕ, Nat.add (Nat.shiftLeft a 4) b = a * 16 + b := fun a b ↦ by
    change (a <<< 4) + b = _; rw [Nat.shiftLeft_eq]
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ ↦ rfl
  have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ ↦ rfl
  have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ ↦ rfl
  simp only [hsh3, hsh4, hadd, hmul, hsub]
  rw [← hps_sort, ← hedegs, ← hc_eq 2, ← hc_eq 3, ← hc_eq 4]
  simp only [D, Nat.add_assoc, Finset.mem_filter, Finset.mem_univ, true_and]

end LineKey0

end

end PaperLib.PointConfiguration
