module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedral

/-!
# DCI-Group Proof for the Extended Dihedral Group of Order `12`

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that `ExtendedDihedralGroup 3` (of order `12`) is a DCI-group:

- **Automorphism orbit reduction (`isDCIGroup_three_le_five`)**: Every loopless connection set
  `S ⊆ ExtendedDihedralGroup 3` with `|S| ≤ 5` is mapped by `MulAut (ExtendedDihedralGroup 3)`
  (of order `12`) onto one of `136` canonical bitmask representatives `repsD12`.
- **Walk-count separation (`tblSig_eq_cayleyDigraphSig`, `sigD12_mono`)**: Closed directed walk
  counts of lengths `2, 3, 4`, squared `3`-walk totals, out-neighborhood induced degree moments,
  and directed `3`-walk triangle incidence strictly separate all `136` orbit representatives.
- **Complementation (`isDCIGroup_three`)**: Connection sets with `|S| ≥ 6` reduce to
  `|Sᶜ \ {1}| ≤ 5` via `Digraph.cayleySdiffSingletonOneIso` and `Digraph.cayleyComplIso`.

## Main declarations

- `ExtendedDihedralGroup.isDCIGroup_three`
-/

@[expose] public section

namespace ExtendedDihedralGroup

section ExtendedDihedralThreeDCI

private def walkCount {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : ℕ → V → V → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w : V, walkCount D k u w * if D.Adj w v then 1 else 0

private lemma walkCount_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D₁ : Digraph V} {D₂ : Digraph W} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (φ : D₁.Iso D₂) (k : ℕ) (u v : V) : walkCount D₁ k u v = walkCount D₂ k (φ u) (φ v) := by
  induction k generalizing v with
  | zero => simp [walkCount, φ.injective.eq_iff]
  | succ k ih =>
    simp only [walkCount]; refine Fintype.sum_equiv φ.toEquiv _ _ fun w ↦ ?_
    simp only [ih w, RelIso.coe_fn_toEquiv, φ.map_rel_iff]

private def outDeg {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (u : V) : ℕ :=
  ∑ w : V, if D.Adj u w then 1 else 0

private lemma outDeg_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (φ : D₁.Iso D₂) (u : V) : outDeg D₁ u = outDeg D₂ (φ u) := by
  simp only [outDeg]; refine Fintype.sum_equiv φ.toEquiv _ _ fun w ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff]

private lemma outDeg_cayley_self {G : Type*} [Group G] [Fintype G]
    (S : Set G) [DecidableRel (Digraph.cayley G S).Adj] (x : G) :
    outDeg (Digraph.cayley G S) x = outDeg (Digraph.cayley G S) 1 := by
  simpa using outDeg_eq_of_iso (Digraph.cayleyLeftMulIso G S x⁻¹) x

private def cayleyDigraphSig {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (u : V) : ℕ :=
  let nbr := ∑ s : V, (if D.Adj u s then 1 else 0) *
    (∑ t : V, if D.Adj u t ∧ D.Adj s t then 1 else 0) ^ 2
  let asym := ∑ s : V, ∑ t : V, (if D.Adj u s ∧ D.Adj u t ∧ D.Adj s t then 1 else 0) *
    (walkCount D 3 u s) ^ 2 * walkCount D 3 u t
  (((((outDeg D u * 16 + walkCount D 2 u u) * 64 + walkCount D 3 u u) * 256 +
    walkCount D 4 u u) * 4096 + ∑ w : V, (walkCount D 3 u w) ^ 2) * 256 + nbr) * 16384 + asym

private lemma cayleyDigraphSig_eq_of_iso_at {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D₁ : Digraph V} {D₂ : Digraph W} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (φ : D₁.Iso D₂) (u : V) : cayleyDigraphSig D₁ u = cayleyDigraphSig D₂ (φ u) := by
  have hsq : (∑ w : V, (walkCount D₁ 3 u w) ^ 2) = ∑ w : W, (walkCount D₂ 3 (φ u) w) ^ 2 :=
    Fintype.sum_equiv φ.toEquiv _ _ fun w ↦ by
      simp only [walkCount_eq_of_iso φ 3 u w, RelIso.coe_fn_toEquiv]
  have hnbr : (∑ s : V, (if D₁.Adj u s then 1 else 0) *
        (∑ t : V, if D₁.Adj u t ∧ D₁.Adj s t then 1 else 0) ^ 2) =
      ∑ s : W, (if D₂.Adj (φ u) s then 1 else 0) *
        (∑ t : W, if D₂.Adj (φ u) t ∧ D₂.Adj s t then 1 else 0) ^ 2 := by
    refine Fintype.sum_equiv φ.toEquiv _ _ fun s ↦ ?_; congr 1
    · simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff]
    · congr 1; refine Fintype.sum_equiv φ.toEquiv _ _ fun t ↦ ?_
      simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff]
  have hasym : (∑ s : V, ∑ t : V,
        (if D₁.Adj u s ∧ D₁.Adj u t ∧ D₁.Adj s t then 1 else 0) *
          (walkCount D₁ 3 u s) ^ 2 * walkCount D₁ 3 u t) =
      ∑ s : W, ∑ t : W,
        (if D₂.Adj (φ u) s ∧ D₂.Adj (φ u) t ∧ D₂.Adj s t then 1 else 0) *
          (walkCount D₂ 3 (φ u) s) ^ 2 * walkCount D₂ 3 (φ u) t := by
    refine Fintype.sum_equiv φ.toEquiv _ _ fun s ↦ Fintype.sum_equiv φ.toEquiv _ _ fun t ↦ ?_
    simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff, walkCount_eq_of_iso φ 3 u s,
      walkCount_eq_of_iso φ 3 u t]
  simp only [cayleyDigraphSig, outDeg_eq_of_iso φ u, walkCount_eq_of_iso φ 2 u u,
    walkCount_eq_of_iso φ 3 u u, walkCount_eq_of_iso φ 4 u u, hsq, hnbr, hasym]

private lemma cayleyDigraphSig_eq_of_iso {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S₁ S₂ : Set G} [DecidableRel (Digraph.cayley G S₁).Adj]
    [DecidableRel (Digraph.cayley G S₂).Adj]
    (φ : (Digraph.cayley G S₁).Iso (Digraph.cayley G S₂)) :
    cayleyDigraphSig (Digraph.cayley G S₁) 1 = cayleyDigraphSig (Digraph.cayley G S₂) 1 := by
  simpa using cayleyDigraphSig_eq_of_iso_at (φ.trans (Digraph.cayleyLeftMulIso G S₂ (φ 1)⁻¹)) 1

private lemma range_foldl_eq_sum_fin (N : ℕ) (f : ℕ → ℕ) :
    (List.range N).foldl (fun acc i ↦ acc + f i) 0 = ∑ i : Fin N, f i.val := by
  have hfold (L : List ℕ) (hL : L.Nodup) (init : ℕ) :
      L.foldl (fun acc x ↦ acc + f x) init = init + ∑ x ∈ L.toFinset, f x := by
    induction L generalizing init with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hL
      have ha : a ∉ t.toFinset := by simpa using hL.1
      simp only [List.foldl_cons, List.toFinset_cons, Finset.sum_insert ha]; rw [ih hL.2, add_assoc]
  rcases N with _ | n
  · simp
  · rw [hfold (List.range (n + 1)) List.nodup_range, zero_add]
    refine Finset.sum_nbij' (fun i ↦ ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) Fin.val
      (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ by simp [i.isLt])
      (fun i hi ↦ Nat.mod_eq_of_lt (by simpa using hi))
      (fun i _ ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt))
      (fun i hi ↦ by simp at hi; simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

private lemma getD_map_range {α : Type*} (N : ℕ) (f : ℕ → α) (d : α) {v : ℕ} (hv : v < N) :
    ((List.range N).map f).getD v d = f v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv])]; simp

private def inMaskNat (m i : ℕ) : Bool := decide (0 < i) && m.testBit (i - 1)

private def maskSet {G : Type*} {N : ℕ} (idx : G → Fin N) (m : ℕ) : Set G :=
  {g : G | inMaskNat m (idx g).val = true}

private def maskCard (d m : ℕ) : ℕ :=
  (List.range d).foldl (fun acc b ↦ acc + if m.testBit b then 1 else 0) 0

private def tblOutDeg (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range N).foldl (fun acc w ↦ acc + if inMaskNat m (tbl 0 w) then 1 else 0) 0

private def tblWalkStep (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range N).map fun w ↦ (List.range N).foldl
    (fun acc u ↦ acc + prev.getD u 0 * if inMaskNat m (tbl u w) then 1 else 0) 0

private def tblWalkVec (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map fun w ↦ if w = 0 then 1 else 0
  | k + 1 => tblWalkStep N tbl m (tblWalkVec N tbl m k)

private def tblSqSum (N : ℕ) (vec : List ℕ) : ℕ :=
  (List.range N).foldl (fun acc w ↦ acc + (vec.getD w 0) ^ 2) 0

private def tblOutNbrDegSqSum (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range N).foldl (fun acc s ↦ acc + (if inMaskNat m (tbl 0 s) then 1 else 0) *
    ((List.range N).foldl
      (fun a2 t ↦ a2 + if inMaskNat m (tbl 0 t) && inMaskNat m (tbl s t) then 1 else 0) 0) ^ 2) 0

private def tblAsymSum (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) (v3 : List ℕ) : ℕ :=
  (List.range N).foldl (fun acc s ↦ acc + (List.range N).foldl (fun a2 t ↦ a2 +
    (if inMaskNat m (tbl 0 s) && inMaskNat m (tbl 0 t) && inMaskNat m (tbl s t) then 1 else 0) *
      (v3.getD s 0) ^ 2 * v3.getD t 0) 0) 0

private def tblSig (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  let v1 := tblWalkStep N tbl m ((List.range N).map fun w ↦ if w = 0 then 1 else 0)
  let v2 := tblWalkStep N tbl m v1
  let v3 := tblWalkStep N tbl m v2
  let v4 := tblWalkStep N tbl m v3
  (((((tblOutDeg N tbl m * 16 + v2.getD 0 0) * 64 + v3.getD 0 0) * 256 + v4.getD 0 0) * 4096 +
    tblSqSum N v3) * 256 + tblOutNbrDegSqSum N tbl m) * 16384 + tblAsymSum N tbl m v3

private lemma cayley_adj_elem_iff {G : Type*} [Group G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1)) (tbl : ℕ → ℕ → ℕ)
    (htbl : ∀ u v : Fin (d + 1), (idx ((elem u)⁻¹ * elem v)).val = tbl u.val v.val)
    (m : ℕ) (u v : Fin (d + 1)) :
    (Digraph.cayley G (maskSet idx m)).Adj (elem u) (elem v) ↔
      inMaskNat m (tbl u.val v.val) = true := by
  simp only [Digraph.cayley_adj, maskSet, Set.mem_ofPred_eq, htbl]

private lemma tblWalkVec_getD_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (h0 : elem 0 = 1) (hleft : ∀ i, idx (elem i) = i) (hright : ∀ g, elem (idx g) = g)
    (tbl : ℕ → ℕ → ℕ)
    (htbl : ∀ u v : Fin (d + 1), (idx ((elem u)⁻¹ * elem v)).val = tbl u.val v.val)
    (m : ℕ) [DecidableRel (Digraph.cayley G (maskSet idx m)).Adj]
    (k : ℕ) (v : Fin (d + 1)) :
    (tblWalkVec (d + 1) tbl m k).getD v.val 0 =
      walkCount (Digraph.cayley G (maskSet idx m)) k 1 (elem v) := by
  let e : Fin (d + 1) ≃ G := ⟨elem, idx, hleft, hright⟩
  induction k generalizing v with
  | zero =>
    change ((List.range (d + 1)).map fun w ↦ if w = 0 then 1 else 0).getD v.val 0 =
      if (1 : G) = elem v then 1 else 0
    rw [getD_map_range (d + 1) _ 0 v.isLt]
    have hv0 : v.val = 0 ↔ (1 : G) = elem v :=
      ⟨fun h ↦ by rw [← h0, show v = 0 from Fin.ext h],
        fun h ↦ congrArg Fin.val (e.injective (h0.trans h)).symm⟩
    simp [hv0]
  | succ k ih =>
    change (tblWalkStep (d + 1) tbl m (tblWalkVec (d + 1) tbl m k)).getD v.val 0 = _
    dsimp only [tblWalkStep]
    rw [getD_map_range (d + 1) _ 0 v.isLt, range_foldl_eq_sum_fin, walkCount]
    symm; refine Fintype.sum_equiv e.symm _ _ fun w ↦ ?_
    have hw : elem (e.symm w) = w := hright w
    have ihu := ih (e.symm w); rw [hw] at ihu; rw [← ihu]; congr 1
    have hadj := cayley_adj_elem_iff elem idx tbl htbl m (e.symm w) v; rw [hw] at hadj
    exact ite_congr (propext hadj) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma tblSig_eq_cayleyDigraphSig {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (h0 : elem 0 = 1) (hleft : ∀ i, idx (elem i) = i) (hright : ∀ g, elem (idx g) = g)
    (tbl : ℕ → ℕ → ℕ)
    (htbl : ∀ u v : Fin (d + 1), (idx ((elem u)⁻¹ * elem v)).val = tbl u.val v.val)
    (m : ℕ) [DecidableRel (Digraph.cayley G (maskSet idx m)).Adj] :
    tblSig (d + 1) tbl m = cayleyDigraphSig (Digraph.cayley G (maskSet idx m)) 1 := by
  let e : Fin (d + 1) ≃ G := ⟨elem, idx, hleft, hright⟩
  have hadj0 (w : Fin (d + 1)) : inMaskNat m (tbl 0 w.val) = true ↔
      (Digraph.cayley G (maskSet idx m)).Adj 1 (e w) := by
    have h := cayley_adj_elem_iff elem idx tbl htbl m 0 w; rw [h0, Fin.val_zero] at h; exact h.symm
  have hdeg : tblOutDeg (d + 1) tbl m = outDeg (Digraph.cayley G (maskSet idx m)) 1 := by
    dsimp only [tblOutDeg, outDeg]; rw [range_foldl_eq_sum_fin]
    exact Fintype.sum_equiv e _ _ fun w ↦ ite_congr (propext (hadj0 w)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hwk (k : ℕ) : (tblWalkVec (d + 1) tbl m k).getD 0 0 =
      walkCount (Digraph.cayley G (maskSet idx m)) k 1 1 := by
    simpa [h0] using tblWalkVec_getD_eq elem idx h0 hleft hright tbl htbl m k 0
  have hsq : tblSqSum (d + 1) (tblWalkVec (d + 1) tbl m 3) =
      ∑ w : G, (walkCount (Digraph.cayley G (maskSet idx m)) 3 1 w) ^ 2 := by
    dsimp only [tblSqSum]; rw [range_foldl_eq_sum_fin]
    exact Fintype.sum_equiv e _ _ fun w ↦ by
      rw [tblWalkVec_getD_eq elem idx h0 hleft hright tbl htbl m 3 w]; rfl
  have hnbr : tblOutNbrDegSqSum (d + 1) tbl m =
      ∑ s : G, (if (Digraph.cayley G (maskSet idx m)).Adj 1 s then 1 else 0) *
        (∑ t : G, if (Digraph.cayley G (maskSet idx m)).Adj 1 t ∧
          (Digraph.cayley G (maskSet idx m)).Adj s t then 1 else 0) ^ 2 := by
    dsimp only [tblOutNbrDegSqSum]; rw [range_foldl_eq_sum_fin]
    refine Fintype.sum_equiv e _ _ fun s ↦ ?_; congr 1
    · exact ite_congr (propext (hadj0 s)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · congr 1; rw [range_foldl_eq_sum_fin]; refine Fintype.sum_equiv e _ _ fun t ↦ ?_
      have hboth : (inMaskNat m (tbl 0 t.val) && inMaskNat m (tbl s.val t.val)) = true ↔
          (Digraph.cayley G (maskSet idx m)).Adj 1 (e t) ∧
            (Digraph.cayley G (maskSet idx m)).Adj (e s) (e t) := by
        rw [Bool.and_eq_true]
        exact and_congr (hadj0 t) (cayley_adj_elem_iff elem idx tbl htbl m s t).symm
      exact ite_congr (propext hboth) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hasym : tblAsymSum (d + 1) tbl m (tblWalkVec (d + 1) tbl m 3) =
      ∑ s : G, ∑ t : G, (if (Digraph.cayley G (maskSet idx m)).Adj 1 s ∧
          (Digraph.cayley G (maskSet idx m)).Adj 1 t ∧
          (Digraph.cayley G (maskSet idx m)).Adj s t then 1 else 0) *
        (walkCount (Digraph.cayley G (maskSet idx m)) 3 1 s) ^ 2 *
        walkCount (Digraph.cayley G (maskSet idx m)) 3 1 t := by
    dsimp only [tblAsymSum]; rw [range_foldl_eq_sum_fin]
    refine Fintype.sum_equiv e _ _ fun s ↦ ?_; rw [range_foldl_eq_sum_fin]
    refine Fintype.sum_equiv e _ _ fun t ↦ ?_
    have hall : (inMaskNat m (tbl 0 s.val) && inMaskNat m (tbl 0 t.val) &&
        inMaskNat m (tbl s.val t.val)) = true ↔
        (Digraph.cayley G (maskSet idx m)).Adj 1 (e s) ∧
          (Digraph.cayley G (maskSet idx m)).Adj 1 (e t) ∧
          (Digraph.cayley G (maskSet idx m)).Adj (e s) (e t) := by
      rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]
      exact and_congr (hadj0 s)
        (and_congr (hadj0 t) (cayley_adj_elem_iff elem idx tbl htbl m s t).symm)
    rw [tblWalkVec_getD_eq elem idx h0 hleft hright tbl htbl m 3 s,
      tblWalkVec_getD_eq elem idx h0 hleft hright tbl htbl m 3 t]
    congr 2; exact ite_congr (propext hall) (fun _ ↦ rfl) (fun _ ↦ rfl)
  change (((((tblOutDeg (d + 1) tbl m * 16 + (tblWalkVec (d + 1) tbl m 2).getD 0 0) * 64 +
      (tblWalkVec (d + 1) tbl m 3).getD 0 0) * 256 + (tblWalkVec (d + 1) tbl m 4).getD 0 0) * 4096 +
      tblSqSum (d + 1) (tblWalkVec (d + 1) tbl m 3)) * 256 +
      tblOutNbrDegSqSum (d + 1) tbl m) * 16384 +
      tblAsymSum (d + 1) tbl m (tblWalkVec (d + 1) tbl m 3) = _
  rw [hdeg, hwk 2, hwk 3, hwk 4, hsq, hnbr, hasym, cayleyDigraphSig]

private lemma maskCard_eq_outDeg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (hleft : ∀ i, idx (elem i) = i) (hright : ∀ g, elem (idx g) = g)
    (m : ℕ) [DecidableRel (Digraph.cayley G (maskSet idx m)).Adj] :
    maskCard d m = outDeg (Digraph.cayley G (maskSet idx m)) 1 := by
  let e : Fin (d + 1) ≃ G := ⟨elem, idx, hleft, hright⟩
  dsimp only [maskCard, outDeg]; rw [range_foldl_eq_sum_fin]; symm
  rw [← Fintype.sum_equiv e _ (fun w ↦ if (Digraph.cayley G (maskSet idx m)).Adj 1 w then 1 else 0)
    (fun _ ↦ rfl), Fin.sum_univ_succ]
  have h0_adj : ¬ (Digraph.cayley G (maskSet idx m)).Adj 1 (e 0) := by
    simp [Digraph.cayley_adj, maskSet, inMaskNat, e, hleft 0]
  rw [ite_eq_right h0_adj, zero_add]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb_adj : (Digraph.cayley G (maskSet idx m)).Adj 1 (e b.succ) ↔ m.testBit b.val = true := by
    simp [Digraph.cayley_adj, maskSet, inMaskNat, e, hleft b.succ]
  exact ite_congr (propext hb_adj) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma outDeg_compl_sdiff_add {G : Type*} [Group G] [Fintype G]
    (S : Set G) [DecidableRel (Digraph.cayley G S).Adj]
    [DecidableRel (Digraph.cayley G (Sᶜ \ {1})).Adj] (h1 : (1 : G) ∉ S) :
    outDeg (Digraph.cayley G (Sᶜ \ {1})) 1 + outDeg (Digraph.cayley G S) 1 =
      Fintype.card G - 1 := by
  classical
  dsimp only [outDeg]; rw [← Finset.sum_add_distrib]
  have hterm (w : G) : (if (Digraph.cayley G (Sᶜ \ {1})).Adj 1 w then 1 else 0) +
      (if (Digraph.cayley G S).Adj 1 w then 1 else 0) = if w = 1 then 0 else 1 := by
    by_cases hw1 : w = 1
    · subst hw1; simp [Digraph.cayley_adj, h1]
    · by_cases hwS : w ∈ S <;> simp [Digraph.cayley_adj, hw1, hwS]
  simp_rw [hterm]
  rw [(Finset.insert_erase (Finset.mem_univ (1 : G))).symm,
    Finset.sum_insert (Finset.notMem_erase 1 _), ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)]
  simp

private def bitsToNatAux : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNatAux k (fun i ↦ f (i + 1))

private lemma bitsToNatAux_lt (k : ℕ) (f : ℕ → Bool) : bitsToNatAux k f < 2 ^ k := by
  induction k generalizing f with
  | zero => simp [bitsToNatAux]
  | succ k ih =>
    have := ih (fun i ↦ f (i + 1)); dsimp [bitsToNatAux]; cases f 0 <;> simp [pow_succ'] <;> omega

private lemma bitsToNatAux_testBit (k : ℕ) (f : ℕ → Bool) {i : ℕ} (hi : i < k) :
    (bitsToNatAux k f).testBit i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    dsimp [bitsToNatAux]; rcases i with _ | i
    · cases f 0 <;> simp
    · cases h0 : f 0 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_succ,
          show (0 + 2 * bitsToNatAux k fun j ↦ f (j + 1)) / 2 =
            bitsToNatAux k fun j ↦ f (j + 1) by omega,
          show (1 + 2 * bitsToNatAux k fun j ↦ f (j + 1)) / 2 =
            bitsToNatAux k fun j ↦ f (j + 1) by omega] <;>
        exact ih _ (Nat.lt_of_succ_lt_succ hi)

private lemma loopless_eq_maskSet {G : Type*} [Group G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (h0 : elem 0 = 1) (hright : ∀ g, elem (idx g) = g) {S : Set G} (h1 : (1 : G) ∉ S) :
    ∃ m < 2 ^ d, S = maskSet idx m := by
  classical
  let f : ℕ → Bool := fun b ↦
    if hb : b < d then decide (elem ⟨b + 1, Nat.succ_lt_succ hb⟩ ∈ S) else false
  refine ⟨bitsToNatAux d f, bitsToNatAux_lt d f, ?_⟩; ext g
  simp only [maskSet, Set.mem_ofPred_eq, inMaskNat, Bool.and_eq_true, decide_eq_true_eq]
  rcases hidx : idx g with ⟨val, hlt⟩; rcases val with _ | b
  · have hg1 : g = 1 := by rw [← hright g, hidx]; exact h0
    subst hg1; simp [h1]
  · have hb : b < d := Nat.lt_of_succ_lt_succ hlt
    have hg : g = elem ⟨b + 1, Nat.succ_lt_succ hb⟩ := by rw [← hright g, hidx]
    rw [hg, Nat.add_sub_cancel, bitsToNatAux_testBit d f hb]; simp [f, hb]

private def permMaskNat (d : ℕ) (perm : ℕ → ℕ) (m : ℕ) : ℕ :=
  bitsToNatAux d fun b ↦ m.testBit (perm b)

private lemma mulAut_image_maskSet_eq {G : Type*} [Group G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (h0 : elem 0 = 1) (hleft : ∀ i, idx (elem i) = i) (hright : ∀ g, elem (idx g) = g)
    (α : MulAut G) (perm : ℕ → ℕ)
    (hperm : ∀ b : Fin d, (idx (α.symm (elem b.succ))).val = perm b.val + 1) (m : ℕ) :
    α '' maskSet idx m = maskSet idx (permMaskNat d perm m) := by
  ext y
  have himg : y ∈ α '' maskSet idx m ↔ α.symm y ∈ maskSet idx m :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, α.symm_apply_apply],
      fun hy ↦ ⟨α.symm y, hy, α.apply_symm_apply y⟩⟩
  rw [himg]; simp only [maskSet, Set.mem_ofPred_eq]
  refine Fin.cases (motive := fun i ↦ (idx y = i → (inMaskNat m (idx (α.symm y)).val = true ↔
      inMaskNat (permMaskNat d perm m) i.val = true))) ?_ ?_ (idx y) rfl
  · intro hy0; have hy1 : y = 1 := by rw [← hright y, hy0, h0]
    subst hy1; rw [map_one, ← h0, hleft]; simp [inMaskNat]
  · intro b hyb; have hy : y = elem b.succ := by rw [← hright y, hyb]
    rw [hy, hperm b]; dsimp only [inMaskNat, permMaskNat]
    simp only [Fin.val_succ, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel]
    rw [bitsToNatAux_testBit d _ b.isLt]

private def isStrictMonoList : List ℕ → Bool
  | [] => true | [_] => true | a :: b :: rest => decide (a < b) && isStrictMonoList (b :: rest)

private lemma isStrictMonoList_append_overlap {l₁ l₂ : List ℕ} {x : ℕ}
    (h₁ : isStrictMonoList (l₁ ++ [x]) = true) (h₂ : isStrictMonoList (x :: l₂) = true) :
    isStrictMonoList (l₁ ++ x :: l₂) = true := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.nil_append, List.cons_append, isStrictMonoList, Bool.and_eq_true,
        decide_eq_true_eq] at h₁ ⊢; exact ⟨h₁.1, h₂⟩
    | cons b t' =>
      simp only [List.cons_append, isStrictMonoList, Bool.and_eq_true] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

private lemma pairwise_lt_of_isStrictMonoList :
    ∀ l : List ℕ, isStrictMonoList l = true → l.Pairwise (· < ·)
  | [], _ => .nil | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictMonoList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictMonoList (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, ih⟩
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hcr)

private lemma eq_of_sig_eq_on_strictMono {reps : List ℕ} {sig : ℕ → ℕ}
    (hmono : isStrictMonoList (reps.map sig) = true)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ reps) (hr₂ : r₂ ∈ reps) (hsig : sig r₁ = sig r₂) : r₁ = r₂ := by
  have hnodup : (reps.map sig).Nodup :=
    (pairwise_lt_of_isStrictMonoList (reps.map sig) hmono).imp ne_of_lt
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr₂
  have hij : (⟨i, by simp [hi]⟩ : Fin (reps.map sig).length) = ⟨j, by simp [hj]⟩ :=
    (List.nodup_iff_injective_getElem.mp hnodup) (by simpa using hsig)
  cases hij; rfl

private lemma exists_mulAut_of_mask_canon {G : Type*} [Group G]
    {d A : ℕ} (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (h0 : elem 0 = 1) (hleft : ∀ i, idx (elem i) = i) (hright : ∀ g, elem (idx g) = g)
    (tbl : ℕ → ℕ → ℕ)
    (htbl : ∀ u v : Fin (d + 1), (idx ((elem u)⁻¹ * elem v)).val = tbl u.val v.val)
    (autFun : Fin A → MulAut G) (permFun : ℕ → ℕ → ℕ)
    (hperm : ∀ (k : Fin A) (b : Fin d),
      (idx ((autFun k).symm (elem b.succ))).val = permFun k.val b.val + 1)
    (reps : List ℕ) (hmono : isStrictMonoList (reps.map (tblSig (d + 1) tbl)) = true) {m₁ m₂ : ℕ}
    (hc₁ : ∃ k : Fin A, permMaskNat d (permFun k.val) m₁ ∈ reps)
    (hc₂ : ∃ k : Fin A, permMaskNat d (permFun k.val) m₂ ∈ reps)
    (φ : (Digraph.cayley G (maskSet idx m₁)).Iso (Digraph.cayley G (maskSet idx m₂))) :
    ∃ α : MulAut G, α '' maskSet idx m₁ = maskSet idx m₂ := by
  classical
  let _ : Fintype G := Fintype.ofEquiv (Fin (d + 1)) ⟨elem, idx, hleft, hright⟩
  obtain ⟨k₁, hk₁⟩ := hc₁; obtain ⟨k₂, hk₂⟩ := hc₂
  let r₁ := permMaskNat d (permFun k₁.val) m₁; let r₂ := permMaskNat d (permFun k₂.val) m₂
  have hα₁ : autFun k₁ '' maskSet idx m₁ = maskSet idx r₁ :=
    mulAut_image_maskSet_eq elem idx h0 hleft hright (autFun k₁) _ (hperm k₁) m₁
  have hα₂ : autFun k₂ '' maskSet idx m₂ = maskSet idx r₂ :=
    mulAut_image_maskSet_eq elem idx h0 hleft hright (autFun k₂) _ (hperm k₂) m₂
  have hsig : tblSig (d + 1) tbl r₁ = tblSig (d + 1) tbl r₂ := by
    rw [tblSig_eq_cayleyDigraphSig elem idx h0 hleft hright tbl htbl r₁,
      tblSig_eq_cayleyDigraphSig elem idx h0 hleft hright tbl htbl r₂]
    exact cayleyDigraphSig_eq_of_iso ((hα₁ ▸ Digraph.cayleyMulAutIso (autFun k₁) _).symm.trans
      (φ.trans (hα₂ ▸ Digraph.cayleyMulAutIso (autFun k₂) _)))
  have hr_eq : r₁ = r₂ := eq_of_sig_eq_on_strictMono hmono hk₁ hk₂ hsig
  refine ⟨(autFun k₂).symm * autFun k₁, ?_⟩
  calc ((autFun k₂).symm * autFun k₁ : MulAut G) '' maskSet idx m₁
      = (autFun k₂).symm '' (autFun k₁ '' maskSet idx m₁) :=
        (Set.image_image (autFun k₂).symm (autFun k₁) (maskSet idx m₁)).symm
    _ = (autFun k₂).symm '' (autFun k₂ '' maskSet idx m₂) := by rw [hα₁, hr_eq, ← hα₂]
    _ = maskSet idx m₂ := by
        rw [Set.image_image]; ext x; simp

private def elemD12 (k : Fin 12) : ExtendedDihedralGroup 3 :=
  ⟨((k.val % 3 : ℕ) : ZMod 3), ((k.val / 3 : ℕ) : ZMod 4)⟩

private def idxD12 (g : ExtendedDihedralGroup 3) : Fin 12 :=
  ⟨g.rotExp.val + 3 * g.stepExp.val, by have := g.rotExp.val_lt; have := g.stepExp.val_lt; omega⟩

private lemma idxD12_elemD12 (k : Fin 12) : idxD12 (elemD12 k) = k := by revert k; decide

private lemma elemD12_idxD12 (g : ExtendedDihedralGroup 3) : elemD12 (idxD12 g) = g := by
  rcases g with ⟨i, j⟩; revert i j; decide

private def d12CayRow : ℕ → ℕ
  | 0 => 205163983024656 | 1 => 186605193351426 | 2 => 171139535290401
  | 3 => 132372285754041 | 4 => 147837943815066 | 5 => 113813496080811
  | 6 => 92574005762166 | 7 => 74015216088936 | 8 => 58549558027911
  | 9 => 19837270647891 | 10 => 35302928708916 | 11 => 1278480974661 | _ => 0

private def d12CayFun (u v : ℕ) : ℕ := (d12CayRow u >>> (4 * v)) % 16

private lemma d12CayFun_spec (u v : Fin 12) :
    (idxD12 ((elemD12 u)⁻¹ * elemD12 v)).val = d12CayFun u.val v.val := by revert u v; decide

private def d12AutMap (u v : ZMod 3) (s : ZMod 4) (g : ExtendedDihedralGroup 3) :
    ExtendedDihedralGroup 3 :=
  ⟨u * g.rotExp + v * (if g.stepExp = 0 ∨ g.stepExp = 2 then 0 else 1), s * g.stepExp⟩

private def d12AutU (k : Fin 12) : ZMod 3 := if k.val % 2 = 0 then 1 else 2

private def d12AutS (k : Fin 12) : ZMod 4 := if (k.val / 2) % 2 = 0 then 1 else 3

private def d12AutV (k : Fin 12) : ZMod 3 := ((k.val / 4 : ℕ) : ZMod 3)

private lemma d12AutMap_mul (k : Fin 12) (x y : ExtendedDihedralGroup 3) :
    d12AutMap (d12AutU k) (d12AutV k) (d12AutS k) (x * y) =
      d12AutMap (d12AutU k) (d12AutV k) (d12AutS k) x *
        d12AutMap (d12AutU k) (d12AutV k) (d12AutS k) y := by
  rcases x with ⟨i₁, j₁⟩; rcases y with ⟨i₂, j₂⟩; revert k i₁ j₁ i₂ j₂; decide

private lemma d12AutMap_left_inv (k : Fin 12) (x : ExtendedDihedralGroup 3) :
    d12AutMap (d12AutU k) (-d12AutU k * d12AutV k) (d12AutS k)
      (d12AutMap (d12AutU k) (d12AutV k) (d12AutS k) x) = x := by
  rcases x with ⟨i, j⟩; revert k i j; decide

private lemma d12AutMap_right_inv (k : Fin 12) (x : ExtendedDihedralGroup 3) :
    d12AutMap (d12AutU k) (d12AutV k) (d12AutS k)
      (d12AutMap (d12AutU k) (-d12AutU k * d12AutV k) (d12AutS k) x) = x := by
  rcases x with ⟨i, j⟩; revert k i j; decide

private def d12Aut (k : Fin 12) : MulAut (ExtendedDihedralGroup 3) where
  toFun := d12AutMap (d12AutU k) (d12AutV k) (d12AutS k)
  invFun := d12AutMap (d12AutU k) (-d12AutU k * d12AutV k) (d12AutS k)
  left_inv := d12AutMap_left_inv k
  right_inv := d12AutMap_right_inv k
  map_mul' := d12AutMap_mul k

private def d12MaskRow : ℕ → ℕ
  | 0 => 11649936536080 | 1 => 10618892665345 | 2 => 4614780524560
  | 3 => 3583736653825 | 4 => 10490295297040 | 5 => 11585260364545
  | 6 => 3455139285520 | 7 => 4550104353025 | 8 => 9523927597840
  | 9 => 9459251426305 | 10 => 2488771586320 | 11 => 2424095414785 | _ => 0

private def d12MaskPermFun (k b : ℕ) : ℕ := (d12MaskRow k >>> (4 * b)) % 16

private lemma d12MaskPerm_spec (k : Fin 12) (b : Fin 11) :
    (idxD12 ((d12Aut k).symm (elemD12 b.succ))).val = d12MaskPermFun k.val b.val + 1 := by
  revert k b; decide

private def repsD12A : List ℕ :=
  [0, 64, 4, 1, 32, 68, 264, 12, 5, 66, 65, 96, 33, 36, 192, 260, 3, 328, 280, 28, 13, 70, 76, 69,
   265, 100, 37, 97, 296, 44, 98, 196, 324, 268]

private def repsD12B : List ℕ :=
  [261, 7, 193, 67, 224, 35, 292, 29, 344, 78, 330, 329, 77, 281, 92, 360, 45, 101, 108, 312, 60,
   297, 102, 456, 788, 284, 326, 15, 340, 332, 325, 270, 269, 197]

private def repsD12C : List ℕ :=
  [71, 204, 267, 228, 39, 356, 293, 300, 225, 99, 452, 780, 263, 195, 346, 94, 345, 93, 61, 376,
   361, 109, 313, 110, 362, 124, 31, 472, 852, 457, 285, 334, 342, 79]

private def repsD12D : List ℕ :=
  [348, 341, 333, 205, 789, 331, 283, 220, 488, 47, 357, 236, 364, 372, 820, 316, 301, 302, 358,
   229, 299, 103, 796, 453, 327, 460, 844, 781, 271, 199, 484, 295, 812, 227]

private def repsD12 : List ℕ := repsD12A ++ repsD12B ++ repsD12C ++ repsD12D

private lemma sigD12_mono_A :
    isStrictMonoList ((repsD12A ++ [261]).map (tblSig 12 d12CayFun)) = true := by decide

private lemma sigD12_mono_B :
    isStrictMonoList ((repsD12B ++ [71]).map (tblSig 12 d12CayFun)) = true := by decide

private lemma sigD12_mono_C :
    isStrictMonoList ((repsD12C ++ [348]).map (tblSig 12 d12CayFun)) = true := by decide

private lemma sigD12_mono_D :
    isStrictMonoList (repsD12D.map (tblSig 12 d12CayFun)) = true := by decide

private lemma sigD12_mono : isStrictMonoList (repsD12.map (tblSig 12 d12CayFun)) = true := by
  let s := tblSig 12 d12CayFun
  have h1 : isStrictMonoList (repsD12A.map s ++ [s 261]) = true := by
    simpa [List.map_append] using sigD12_mono_A
  have h2 : isStrictMonoList (repsD12B.map s ++ [s 71]) = true := by
    simpa [List.map_append] using sigD12_mono_B
  have h3 : isStrictMonoList (repsD12C.map s ++ [s 348]) = true := by
    simpa [List.map_append] using sigD12_mono_C
  have hCD : isStrictMonoList (repsD12C.map s ++ repsD12D.map s) = true :=
    isStrictMonoList_append_overlap h3 sigD12_mono_D
  have hBCD : isStrictMonoList (repsD12B.map s ++ (repsD12C.map s ++ repsD12D.map s)) = true :=
    isStrictMonoList_append_overlap h2 hCD
  have hABCD :
      isStrictMonoList (repsD12A.map s ++ (repsD12B.map s ++ (repsD12C.map s ++ repsD12D.map s))) =
        true := isStrictMonoList_append_overlap h1 hBCD
  simpa only [repsD12, List.append_assoc, List.map_append] using hABCD

private def checkD12Mask (m : ℕ) : Bool :=
  decide (5 < maskCard 11 m) ||
    (List.finRange 12).any (fun k ↦ repsD12.contains (permMaskNat 11 (d12MaskPermFun k.val) m))

private lemma d12Cover_0 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 0)) = true := by decide

private lemma d12Cover_1 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 1)) = true := by decide

private lemma d12Cover_2 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 2)) = true := by decide

private lemma d12Cover_3 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 3)) = true := by decide

private lemma d12Cover_4 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 4)) = true := by decide

private lemma d12Cover_5 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 5)) = true := by decide

private lemma d12Cover_6 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 6)) = true := by decide

private lemma d12Cover_7 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 7)) = true := by decide

private lemma d12Cover_8 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 8)) = true := by decide

private lemma d12Cover_9 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 9)) = true := by decide

private lemma d12Cover_10 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 10)) = true := by decide

private lemma d12Cover_11 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 11)) = true := by decide

private lemma d12Cover_12 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 12)) = true := by decide

private lemma d12Cover_13 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 13)) = true := by decide

private lemma d12Cover_14 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 14)) = true := by decide

private lemma d12Cover_15 :
    (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * 15)) = true := by decide

private lemma d12Cover_all_chunks :
    (List.range 16).all (fun c ↦ (List.range 128).all (fun i ↦ checkD12Mask (i + 128 * c))) =
      true := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_true, d12Cover_0, d12Cover_1, d12Cover_2,
    d12Cover_3, d12Cover_4, d12Cover_5, d12Cover_6, d12Cover_7, d12Cover_8, d12Cover_9,
    d12Cover_10, d12Cover_11, d12Cover_12, d12Cover_13, d12Cover_14, d12Cover_15]

private lemma d12Cover_all {m : ℕ} (hm : m < 2048) (hcard : maskCard 11 m ≤ 5) :
    ∃ k : Fin 12, permMaskNat 11 (d12MaskPermFun k.val) m ∈ repsD12 := by
  have hchk : checkD12Mask (m % 128 + 128 * (m / 128)) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp d12Cover_all_chunks (m / 128)
      (List.mem_range.mpr (by omega))) (m % 128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show m % 128 + 128 * (m / 128) = m by omega] at hchk
  rcases (Bool.or_eq_true _ _).mp hchk with hgt | hany
  · exact absurd (of_decide_eq_true hgt) (by omega)
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hany; exact ⟨k, List.contains_iff_mem.mp hk⟩

private lemma isDCIGroup_three_le_five
    {S₁ S₂ : Set (ExtendedDihedralGroup 3)}
    [DecidableRel (Digraph.cayley (ExtendedDihedralGroup 3) S₁).Adj]
    (h1S₁ : (1 : ExtendedDihedralGroup 3) ∉ S₁)
    (h1S₂ : (1 : ExtendedDihedralGroup 3) ∉ S₂)
    (hdeg₁ : outDeg (Digraph.cayley (ExtendedDihedralGroup 3) S₁) 1 ≤ 5)
    (φ : (Digraph.cayley (ExtendedDihedralGroup 3) S₁).Iso
      (Digraph.cayley (ExtendedDihedralGroup 3) S₂)) :
    ∃ α : MulAut (ExtendedDihedralGroup 3), α '' S₁ = S₂ := by
  classical
  have hdeg₂ : outDeg (Digraph.cayley (ExtendedDihedralGroup 3) S₂) 1 ≤ 5 := by
    rwa [outDeg_eq_of_iso φ 1, outDeg_cayley_self] at hdeg₁
  obtain ⟨m₁, hm₁_lt, rfl⟩ := loopless_eq_maskSet elemD12 idxD12 rfl elemD12_idxD12 h1S₁
  obtain ⟨m₂, hm₂_lt, rfl⟩ := loopless_eq_maskSet elemD12 idxD12 rfl elemD12_idxD12 h1S₂
  have hc₁ : maskCard 11 m₁ ≤ 5 := by
    rwa [maskCard_eq_outDeg elemD12 idxD12 idxD12_elemD12 elemD12_idxD12 m₁]
  have hc₂ : maskCard 11 m₂ ≤ 5 := by
    rwa [maskCard_eq_outDeg elemD12 idxD12 idxD12_elemD12 elemD12_idxD12 m₂]
  exact exists_mulAut_of_mask_canon elemD12 idxD12 rfl idxD12_elemD12 elemD12_idxD12 d12CayFun
    d12CayFun_spec d12Aut d12MaskPermFun d12MaskPerm_spec repsD12 sigD12_mono
    (d12Cover_all (by simpa using hm₁_lt) hc₁) (d12Cover_all (by simpa using hm₂_lt) hc₂) φ

/-- The extended dihedral group `ExtendedDihedralGroup 3` of order `12` is a DCI-group. -/
theorem isDCIGroup_three : Group.IsDCIGroup (ExtendedDihedralGroup 3) := by
  rw [Group.isDCIGroup_iff_loopless]
  intro S₁ S₂ h1S₁ h1S₂ ⟨φ⟩
  classical
  by_cases hle : outDeg (Digraph.cayley (ExtendedDihedralGroup 3) S₁) 1 ≤ 5
  · exact isDCIGroup_three_le_five h1S₁ h1S₂ hle φ
  · have hsum := outDeg_compl_sdiff_add S₁ h1S₁; rw [card] at hsum
    obtain ⟨α, hα⟩ := isDCIGroup_three_le_five (by simp) (by simp) (by omega)
      (Digraph.cayleySdiffSingletonOneIso (Digraph.cayleyComplIso φ))
    refine ⟨α, ?_⟩
    have hcompl : α '' S₁ᶜ = S₂ᶜ := by
      ext x
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨fun _ ↦ h1S₂, fun _ ↦ ⟨1, h1S₁, map_one α⟩⟩
      · have hx := congrArg (x ∈ ·) hα
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff] at hx
        exact ⟨fun ⟨a, ha, hax⟩ ↦ (hx.mp ⟨a, ⟨ha, fun ha1 ↦ hx1 (by simp [← hax, ha1])⟩, hax⟩).1,
          fun h ↦ let ⟨a, ⟨ha, _⟩, hax⟩ := hx.mpr ⟨h, hx1⟩; ⟨a, ha, hax⟩⟩
    rwa [Set.image_compl_eq α.bijective, compl_inj_iff] at hcompl

end ExtendedDihedralThreeDCI

end ExtendedDihedralGroup
