module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Small DCI-Groups `Q_8` and `Alt(4)`, `SL(2, 3)` Non-DCI Witness, and `Q_8 ⋊ C_3` Recognition

This module establishes positive DCI classifications for the quaternion group `Q_8` and the
alternating group `Alt(4)`, constructs an explicit non-DCI Cayley digraph pair on `SL(2, 3)`, and
recognizes every finite non-abelian semidirect product `Q_8 ⋊ C_3` as isomorphic to `SL(2, 3)`:

1. **Finite Cayley digraph invariants**: computable out-degree, closed-walk count, open `3`-walk
   second moment, and out-neighborhood induced out-degree second moment invariants preserved under
   `Digraph.Iso`, together with a bitmask orbit-separation reduction for finite groups.
2. **Quaternion and alternating DCI-groups**: `QuaternionGroup 2` (order `8`, `20` loopless
   automorphism orbits) and `alternatingGroup (Fin 4)` (order `12`, `66` loopless automorphism
   orbits of size `≤ 5` plus complementation) are DCI-groups.
3. **Non-DCI counterexample on `SL(2, 3)` and `Q_8 ⋊ C_3` recognition**: an explicit involutive
   sign-switching isomorphism on `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` maps `{B₀, -B₀, U₀}`
   to `{B₀, -B₀, -U₀}` with no group automorphism relating the two connection sets, and every
   finite group decomposing as a nontrivial semidirect product of a normal `QuaternionGroup 2`
   subgroup by an element of order `3` is isomorphic to `SL(2, 3)` and hence is not a DCI-group.

## Main declarations

- `Group.isDCIGroup_quaternionGroup_two`,
  `Group.isDCIGroup_alternatingGroup_fin_four`
- `Group.not_isDCIGroup_specialLinearGroup_fin_two_zmod_three`,
  `Group.nonempty_mulEquiv_specialLinearGroup_fin_two_zmod_three_of_quaternion_semidirect`,
  `Group.not_isDCIGroup_of_quaternion_semidirect`
-/

public section

namespace Group

/-! ### 1. Finite Cayley Digraph Invariants and Bitmask Orbit Reduction -/

section FiniteCayleyInvariants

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
  ((outDeg D u * 16 + walkCount D 2 u u) * 32768 + ∑ w : V, (walkCount D 3 u w) ^ 2) * 512 +
    ∑ s : V, (if D.Adj u s then 1 else 0) * (∑ t : V, if D.Adj u t ∧ D.Adj s t then 1 else 0) ^ 2

private lemma cayleyDigraphSig_eq_of_iso_at {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D₁ : Digraph V} {D₂ : Digraph W} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (φ : D₁.Iso D₂) (u : V) :
    cayleyDigraphSig D₁ u = cayleyDigraphSig D₂ (φ u) := by
  have hsq : (∑ w : V, (walkCount D₁ 3 u w) ^ 2) = ∑ w : W, (walkCount D₂ 3 (φ u) w) ^ 2 :=
    Fintype.sum_equiv φ.toEquiv _ _ fun w ↦ by
      simp only [walkCount_eq_of_iso φ 3 u w, RelIso.coe_fn_toEquiv]
  have hnbr : (∑ s : V, (if D₁.Adj u s then 1 else 0) *
        (∑ t : V, if D₁.Adj u t ∧ D₁.Adj s t then 1 else 0) ^ 2) =
      ∑ s : W, (if D₂.Adj (φ u) s then 1 else 0) *
        (∑ t : W, if D₂.Adj (φ u) t ∧ D₂.Adj s t then 1 else 0) ^ 2 := by
    refine Fintype.sum_equiv φ.toEquiv _ _ fun s ↦ ?_
    congr 1
    · simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff]
    · congr 1; refine Fintype.sum_equiv φ.toEquiv _ _ fun t ↦ ?_
      simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff]
  simp only [cayleyDigraphSig, outDeg_eq_of_iso φ u, walkCount_eq_of_iso φ 2 u u, hsq, hnbr]

private lemma cayleyDigraphSig_eq_of_iso {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S₁ S₂ : Set G} [DecidableRel (Digraph.cayley G S₁).Adj]
    [DecidableRel (Digraph.cayley G S₂).Adj]
    (φ : (Digraph.cayley G S₁).Iso (Digraph.cayley G S₂)) :
    cayleyDigraphSig (Digraph.cayley G S₁) 1 = cayleyDigraphSig (Digraph.cayley G S₂) 1 := by
  simpa using cayleyDigraphSig_eq_of_iso_at
    (φ.trans (Digraph.cayleyLeftMulIso G S₂ (φ 1)⁻¹)) 1

private lemma list_foldl_add_eq_sum {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x ↦ acc + f x) init = init + ∑ x ∈ L.toFinset, f x := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∉ t.toFinset := by simpa using hL.1
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sum_insert ha]; rw [ih hL.2, add_assoc]

private lemma range_foldl_eq_sum_fin (N : ℕ) (f : ℕ → ℕ) :
    (List.range N).foldl (fun acc i ↦ acc + f i) 0 = ∑ i : Fin N, f i.val := by
  rcases N with _ | n
  · simp
  · rw [list_foldl_add_eq_sum (List.range (n + 1)) List.nodup_range, zero_add]
    refine Finset.sum_nbij' (fun i ↦ ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
      Fin.val ?_ ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i _; simp [i.isLt]
    · intro i hi; exact Nat.mod_eq_of_lt (by simpa using hi)
    · intro i _; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    · intro i hi
      have hlt : i < n + 1 := by simpa using hi
      simp [Nat.mod_eq_of_lt hlt]

private lemma getD_map_range {α : Type*} (N : ℕ) (f : ℕ → α) (d : α) {v : ℕ} (hv : v < N) :
    ((List.range N).map f).getD v d = f v := by
  have hlt : v < ((List.range N).map f).length := by simp [hv]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; simp

private def inMaskNat (m i : ℕ) : Bool := decide (0 < i) && m.testBit (i - 1)

private def maskSet {G : Type*} {N : ℕ} (idx : G → Fin N) (m : ℕ) : Set G :=
  {g : G | inMaskNat m (idx g).val = true}

private def maskCard (d m : ℕ) : ℕ :=
  (List.range d).foldl (fun acc b ↦ acc + if m.testBit b then 1 else 0) 0

private def tblOutDeg (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range N).foldl (fun acc w ↦ acc + if inMaskNat m (tbl 0 w) then 1 else 0) 0

private def tblWalkStep (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range N).map fun w ↦
    (List.range N).foldl
      (fun acc u ↦ acc + prev.getD u 0 * if inMaskNat m (tbl u w) then 1 else 0) 0

private def tblWalkVec (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map fun w ↦ if w = 0 then 1 else 0
  | k + 1 => tblWalkStep N tbl m (tblWalkVec N tbl m k)

private def tblSqSum (N : ℕ) (vec : List ℕ) : ℕ :=
  (List.range N).foldl (fun acc w ↦ acc + (vec.getD w 0) ^ 2) 0

private def tblOutNbrDegSqSum (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range N).foldl
    (fun acc s ↦ acc + (if inMaskNat m (tbl 0 s) then 1 else 0) *
      ((List.range N).foldl
        (fun a2 t ↦ a2 + if inMaskNat m (tbl 0 t) && inMaskNat m (tbl s t) then 1 else 0) 0) ^ 2) 0

private def tblSig (N : ℕ) (tbl : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  let v1 := tblWalkStep N tbl m ((List.range N).map fun w ↦ if w = 0 then 1 else 0)
  let v2 := tblWalkStep N tbl m v1
  let v3 := tblWalkStep N tbl m v2
  ((tblOutDeg N tbl m * 16 + v2.getD 0 0) * 32768 + tblSqSum N v3) * 512 +
    tblOutNbrDegSqSum N tbl m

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
  have hdeg : tblOutDeg (d + 1) tbl m = outDeg (Digraph.cayley G (maskSet idx m)) 1 := by
    dsimp only [tblOutDeg, outDeg]; rw [range_foldl_eq_sum_fin]
    refine Fintype.sum_equiv e _ _ fun w ↦ ?_
    have hadj := cayley_adj_elem_iff elem idx tbl htbl m 0 w; rw [h0, Fin.val_zero] at hadj
    exact ite_congr (propext hadj.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hv2 : (tblWalkVec (d + 1) tbl m 2).getD 0 0 =
      walkCount (Digraph.cayley G (maskSet idx m)) 2 1 1 := by
    simpa [h0] using tblWalkVec_getD_eq elem idx h0 hleft hright tbl htbl m 2 0
  have hsq : tblSqSum (d + 1) (tblWalkVec (d + 1) tbl m 3) =
      ∑ w : G, (walkCount (Digraph.cayley G (maskSet idx m)) 3 1 w) ^ 2 := by
    dsimp only [tblSqSum]; rw [range_foldl_eq_sum_fin]; refine Fintype.sum_equiv e _ _ fun w ↦ ?_
    rw [tblWalkVec_getD_eq elem idx h0 hleft hright tbl htbl m 3 w]; rfl
  have hnbr : tblOutNbrDegSqSum (d + 1) tbl m =
      ∑ s : G, (if (Digraph.cayley G (maskSet idx m)).Adj 1 s then 1 else 0) *
        (∑ t : G, if (Digraph.cayley G (maskSet idx m)).Adj 1 t ∧
          (Digraph.cayley G (maskSet idx m)).Adj s t then 1 else 0) ^ 2 := by
    dsimp only [tblOutNbrDegSqSum]; rw [range_foldl_eq_sum_fin]
    refine Fintype.sum_equiv e _ _ fun s ↦ ?_
    congr 1
    · have hadj := cayley_adj_elem_iff elem idx tbl htbl m 0 s; rw [h0, Fin.val_zero] at hadj
      exact ite_congr (propext hadj.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · congr 1; rw [range_foldl_eq_sum_fin]; refine Fintype.sum_equiv e _ _ fun t ↦ ?_
      have hadj1 := cayley_adj_elem_iff elem idx tbl htbl m 0 t; rw [h0, Fin.val_zero] at hadj1
      have hadj2 := cayley_adj_elem_iff elem idx tbl htbl m s t
      have hboth : (inMaskNat m (tbl 0 t.val) && inMaskNat m (tbl s.val t.val)) = true ↔
          (Digraph.cayley G (maskSet idx m)).Adj 1 (e t) ∧
            (Digraph.cayley G (maskSet idx m)).Adj (e s) (e t) := by
        rw [Bool.and_eq_true]; exact and_congr hadj1.symm hadj2.symm
      exact ite_congr (propext hboth) (fun _ ↦ rfl) (fun _ ↦ rfl)
  change ((tblOutDeg (d + 1) tbl m * 16 + (tblWalkVec (d + 1) tbl m 2).getD 0 0) * 32768 +
      tblSqSum (d + 1) (tblWalkVec (d + 1) tbl m 3)) * 512 +
      tblOutNbrDegSqSum (d + 1) tbl m = _
  rw [hdeg, hv2, hsq, hnbr, cayleyDigraphSig]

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
  have huniv : (Finset.univ : Finset G) = insert (1 : G) (Finset.univ.erase 1) :=
    (Finset.insert_erase (Finset.mem_univ 1)).symm
  rw [huniv, Finset.sum_insert (Finset.notMem_erase 1 _), ite_eq_left rfl, zero_add]
  have herase : ∑ x ∈ Finset.univ.erase (1 : G), (if x = 1 then 0 else 1) =
      (Finset.univ.erase (1 : G)).card := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)]; simp
  rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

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

private lemma loopless_eq_maskSet {G : Type*} [Group G] {d : ℕ}
    (elem : Fin (d + 1) → G) (idx : G → Fin (d + 1))
    (h0 : elem 0 = 1) (hright : ∀ g, elem (idx g) = g)
    {S : Set G} (h1 : (1 : G) ∉ S) :
    ∃ m < 2 ^ d, S = maskSet idx m := by
  classical
  let f : ℕ → Bool := fun b ↦
    if hb : b < d then decide (elem ⟨b + 1, Nat.succ_lt_succ hb⟩ ∈ S) else false
  refine ⟨bitsToNatAux d f, bitsToNatAux_lt d f, ?_⟩; ext g
  simp only [maskSet, Set.mem_ofPred_eq, inMaskNat, Bool.and_eq_true, decide_eq_true_eq]
  rcases hidx : idx g with ⟨val, hlt⟩
  rcases val with _ | b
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
  refine Fin.cases (motive := fun i ↦
      (idx y = i → (inMaskNat m (idx (α.symm y)).val = true ↔
        inMaskNat (permMaskNat d perm m) i.val = true))) ?_ ?_ (idx y) rfl
  · intro hy0
    have hy1 : y = 1 := by rw [← hright y, hy0, h0]
    subst hy1; rw [map_one, ← h0, hleft]; simp [inMaskNat]
  · intro b hyb
    have hy : y = elem b.succ := by rw [← hright y, hyb]
    rw [hy, hperm b]; dsimp only [inMaskNat, permMaskNat]
    simp only [Fin.val_succ, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel]
    rw [bitsToNatAux_testBit d _ b.isLt]

private def isStrictMonoList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictMonoList (b :: rest)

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
  have hnodup : (reps.map sig).Nodup :=
    (pairwise_lt_of_isStrictMonoList (reps.map sig) hmono).imp ne_of_lt
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr₂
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
  have hφ₁ : (Digraph.cayley G (maskSet idx r₁)).Iso (Digraph.cayley G (maskSet idx m₁)) :=
    (hα₁ ▸ Digraph.cayleyMulAutIso (autFun k₁) _).symm
  have hφ₂ : (Digraph.cayley G (maskSet idx m₂)).Iso (Digraph.cayley G (maskSet idx r₂)) :=
    hα₂ ▸ Digraph.cayleyMulAutIso (autFun k₂) _
  have hsig : tblSig (d + 1) tbl r₁ = tblSig (d + 1) tbl r₂ := by
    rw [tblSig_eq_cayleyDigraphSig elem idx h0 hleft hright tbl htbl r₁,
      tblSig_eq_cayleyDigraphSig elem idx h0 hleft hright tbl htbl r₂]
    exact cayleyDigraphSig_eq_of_iso (hφ₁.trans (φ.trans hφ₂))
  have hr_eq : r₁ = r₂ := eq_of_sig_eq_on_strictMono hmono hk₁ hk₂ hsig
  refine ⟨(autFun k₂).symm * autFun k₁, ?_⟩
  calc ((autFun k₂).symm * autFun k₁ : MulAut G) '' maskSet idx m₁
      = (autFun k₂).symm '' (autFun k₁ '' maskSet idx m₁) :=
        Set.image_comp (autFun k₂).symm (autFun k₁) _
    _ = (autFun k₂).symm '' (autFun k₂ '' maskSet idx m₂) := by rw [hα₁, hr_eq, ← hα₂]
    _ = maskSet idx m₂ := by rw [← Set.image_comp]; ext x; simp

end FiniteCayleyInvariants

/-! ### 2. `QuaternionGroup 2` Homomorphism Lift, Automorphisms, and DCI Classification -/

section QuaternionDCI

private def q8Eval {H : Type*} [Group H] (u v : H) : QuaternionGroup 2 → H
  | .a i => u ^ i.val
  | .xa i => v * u ^ i.val

private lemma zmod4_sub_mod (i j : ZMod 4) : (j - i).val % 4 = (3 * i.val + j.val) % 4 := by
  revert i j; decide

private lemma zmod4_two_add_sub_mod (i j : ZMod 4) :
    ((2 : ZMod 4) + j - i).val % 4 = (2 + 3 * i.val + j.val) % 4 := by revert i j; decide

private def q8LiftHom {H : Type*} [Group H] (u v : H)
    (hu4 : u ^ 4 = 1) (hv2 : v ^ 2 = u ^ 2) (hconj : v * u * v⁻¹ = u⁻¹) :
    QuaternionGroup 2 →* H where
  toFun := q8Eval u v
  map_one' := by change q8Eval u v (.a 0) = 1; simp [q8Eval]
  map_mul' := by
    have hmod (k : ℕ) : u ^ (k % 4) = u ^ k := by
      conv_rhs => rw [← Nat.div_add_mod k 4]
      rw [pow_add, pow_mul, hu4, one_pow, one_mul]
    have hu_inv : u⁻¹ = u ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu4])).symm
    have huv : u * v = v * u ^ 3 := by
      have h1 : v * u⁻¹ * v⁻¹ = u := by
        calc v * u⁻¹ * v⁻¹ = (v * u * v⁻¹)⁻¹ := by group
          _ = (u⁻¹)⁻¹ := by rw [hconj]
          _ = u := inv_inv u
      calc u * v = (v * u⁻¹ * v⁻¹) * v := by rw [h1]
        _ = v * u⁻¹ := by group
        _ = v * u ^ 3 := by rw [hu_inv]
    have hu_comm (k : ℕ) : u ^ k * v = v * u ^ (3 * k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc u ^ (k + 1) * v = u ^ k * (u * v) := by rw [pow_succ, mul_assoc]
          _ = (u ^ k * v) * u ^ 3 := by rw [huv, ← mul_assoc]
          _ = v * u ^ (3 * (k + 1)) := by rw [ih, mul_assoc, ← pow_add, mul_add, mul_one]
    rintro (i | i) (j | j)
    · simp only [QuaternionGroup.a_mul_a, q8Eval, ZMod.val_add, hmod, pow_add]
    · simp only [QuaternionGroup.a_mul_xa, q8Eval]
      rw [← hmod (j - i).val, zmod4_sub_mod i j, hmod, pow_add, ← mul_assoc, ← hu_comm i.val,
        mul_assoc]
    · simp only [QuaternionGroup.xa_mul_a, q8Eval, ZMod.val_add, hmod, pow_add, mul_assoc]
    · simp only [QuaternionGroup.xa_mul_xa, Nat.cast_ofNat, q8Eval]
      rw [← hmod ((2 : ZMod 4) + j - i).val, zmod4_two_add_sub_mod i j, hmod, pow_add, pow_add,
        ← hv2, sq]
      calc v * v * u ^ (3 * i.val) * u ^ j.val
          = v * (v * u ^ (3 * i.val)) * u ^ j.val := by group
        _ = v * (u ^ i.val * v) * u ^ j.val := by rw [← hu_comm i.val]
        _ = v * u ^ i.val * (v * u ^ j.val) := by group

private lemma q8_hom_eq_q8Eval {H : Type*} [Group H] (f : QuaternionGroup 2 →* H)
    (g : QuaternionGroup 2) : f g = q8Eval (f (.a 1)) (f (.xa 0)) g := by
  rcases g with i | i
  · have hi : (QuaternionGroup.a i : QuaternionGroup 2) = (QuaternionGroup.a 1) ^ i.val := by
      simp [QuaternionGroup.a_one_pow]
    conv_lhs => rw [hi, map_pow]
    rfl
  · have hi : (QuaternionGroup.xa i : QuaternionGroup 2) =
        QuaternionGroup.xa 0 * (QuaternionGroup.a 1) ^ i.val := by simp [QuaternionGroup.a_one_pow]
    conv_lhs => rw [hi, map_mul, map_pow]
    rfl

private def elemQ8 : Fin 8 → QuaternionGroup 2
  | 0 => .a 0 | 1 => .a 1 | 2 => .a 2 | 3 => .a 3
  | 4 => .xa 0 | 5 => .xa 1 | 6 => .xa 2 | 7 => .xa 3

private def idxQ8 : QuaternionGroup 2 → Fin 8
  | .a i => ⟨i.val, by have := i.val_lt; omega⟩
  | .xa i => ⟨4 + i.val, by have := i.val_lt; omega⟩

private lemma idxQ8_elemQ8 (i : Fin 8) : idxQ8 (elemQ8 i) = i := by fin_cases i <;> rfl

private lemma elemQ8_idxQ8 (g : QuaternionGroup 2) : elemQ8 (idxQ8 g) = g := by
  rcases g with i | i <;> fin_cases i <;> rfl

private def q8CayRow : ℕ → ℕ
  | 0 => 1985229328 | 1 => 1197809923 | 2 => 1417023538 | 3 => 1699152673
  | 4 => 839930998 | 5 => 553870663 | 6 => 271742548 | 7 => 52512613 | _ => 0

private def q8CayFun (u v : ℕ) : ℕ := (q8CayRow u >>> (4 * v)) % 16

private lemma q8CayFun_spec (u v : Fin 8) :
    (idxQ8 ((elemQ8 u)⁻¹ * elemQ8 v)).val = q8CayFun u.val v.val := by revert u v; decide

private def q8UVIdx : ℕ → Fin 8 × Fin 8
  | 0 => (1, 4) | 1 => (1, 5) | 2 => (1, 6) | 3 => (1, 7)
  | 4 => (3, 4) | 5 => (3, 5) | 6 => (3, 6) | 7 => (3, 7)
  | 8 => (4, 1) | 9 => (4, 3) | 10 => (4, 5) | 11 => (4, 7)
  | 12 => (5, 1) | 13 => (5, 3) | 14 => (5, 4) | 15 => (5, 6)
  | 16 => (6, 1) | 17 => (6, 3) | 18 => (6, 5) | 19 => (6, 7)
  | 20 => (7, 1) | 21 => (7, 3) | 22 => (7, 4) | 23 => (7, 6) | _ => (1, 4)

private def q8InvAutIdx : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 8 | 9 => 16 | 10 => 12 | 11 => 20 | 12 => 10 | 13 => 19 | 14 => 22 | 15 => 15
  | 16 => 9 | 17 => 17 | 18 => 21 | 19 => 13 | 20 => 11 | 21 => 18 | 22 => 14 | 23 => 23 | _ => 0

private lemma q8UVIdx_rel (k : Fin 24) :
    let p := q8UVIdx k.val; let u := elemQ8 p.1; let v := elemQ8 p.2
    u ^ 4 = 1 ∧ v ^ 2 = u ^ 2 ∧ v * u * v⁻¹ = u⁻¹ := by revert k; decide

private lemma q8Eval_leftInv_fin (k : Fin 24) (i : Fin 8) :
    let p := q8UVIdx k.val; let q := q8UVIdx (q8InvAutIdx k.val)
    q8Eval (elemQ8 q.1) (elemQ8 q.2) (q8Eval (elemQ8 p.1) (elemQ8 p.2) (elemQ8 i)) = elemQ8 i := by
  revert k i; decide

private lemma q8Eval_rightInv_fin (k : Fin 24) (i : Fin 8) :
    let p := q8UVIdx k.val; let q := q8UVIdx (q8InvAutIdx k.val)
    q8Eval (elemQ8 p.1) (elemQ8 p.2) (q8Eval (elemQ8 q.1) (elemQ8 q.2) (elemQ8 i)) = elemQ8 i := by
  revert k i; decide

private def q8Aut (k : Fin 24) : MulAut (QuaternionGroup 2) where
  toFun := q8Eval (elemQ8 (q8UVIdx k.val).1) (elemQ8 (q8UVIdx k.val).2)
  invFun := q8Eval (elemQ8 (q8UVIdx (q8InvAutIdx k.val)).1)
    (elemQ8 (q8UVIdx (q8InvAutIdx k.val)).2)
  left_inv g := elemQ8_idxQ8 g ▸ q8Eval_leftInv_fin k (idxQ8 g)
  right_inv g := elemQ8_idxQ8 g ▸ q8Eval_rightInv_fin k (idxQ8 g)
  map_mul' :=
    (q8LiftHom _ _ (q8UVIdx_rel k).1 (q8UVIdx_rel k).2.1 (q8UVIdx_rel k).2.2).map_mul'

private def q8MaskRow : ℕ → ℕ
  | 0 => 106181136 | 1 => 88302096 | 2 => 70668816 | 3 => 56967696
  | 4 => 72757266 | 5 => 90390546 | 6 => 104091666 | 7 => 54878226
  | 8 => 69600531 | 9 => 103023381 | 10 => 86181396 | 11 => 52757526
  | 12 => 39863571 | 13 => 37774101 | 14 => 38810646 | 15 => 36722196
  | 16 => 100934931 | 17 => 67511061 | 18 => 84091926 | 19 => 50669076
  | 20 => 4351251 | 21 => 6439701 | 22 => 5387796 | 23 => 3298326 | _ => 0

private def q8MaskPermFun (k b : ℕ) : ℕ := (q8MaskRow k >>> (4 * b)) % 16

private lemma q8MaskPerm_spec (k : Fin 24) (b : Fin 7) :
    (idxQ8 ((q8Aut k).symm (elemQ8 b.succ))).val = q8MaskPermFun k.val b.val + 1 := by
  revert k b; decide

private def q8Reps : List ℕ :=
  [0, 1, 2, 9, 3, 5, 25, 11, 13, 7, 27, 29, 15, 45, 31, 61, 47, 63, 125, 127]

private lemma q8Reps_sig_mono : isStrictMonoList (q8Reps.map (tblSig 8 q8CayFun)) = true := by
  decide

private lemma q8Cover_check :
    (List.range 128).all (fun m ↦
      (List.finRange 24).any (fun k ↦
        q8Reps.contains (permMaskNat 7 (q8MaskPermFun k.val) m))) = true := by decide

/-- The quaternion group `QuaternionGroup 2` of order `8` is a DCI-group. -/
theorem isDCIGroup_quaternionGroup_two : IsDCIGroup (QuaternionGroup 2) := by
  rw [isDCIGroup_iff_loopless]
  intro S₁ S₂ h1S₁ h1S₂ ⟨φ⟩
  obtain ⟨m₁, hm₁_lt, rfl⟩ := loopless_eq_maskSet elemQ8 idxQ8 rfl elemQ8_idxQ8 h1S₁
  obtain ⟨m₂, hm₂_lt, rfl⟩ := loopless_eq_maskSet elemQ8 idxQ8 rfl elemQ8_idxQ8 h1S₂
  have hcov (m : ℕ) (hm : m < 2 ^ 7) :
      ∃ k : Fin 24, permMaskNat 7 (q8MaskPermFun k.val) m ∈ q8Reps := by
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp q8Cover_check m (by simpa using hm))
    exact ⟨k, List.contains_iff_mem.mp hk⟩
  exact exists_mulAut_of_mask_canon elemQ8 idxQ8 rfl idxQ8_elemQ8 elemQ8_idxQ8 q8CayFun
    q8CayFun_spec q8Aut q8MaskPermFun q8MaskPerm_spec q8Reps q8Reps_sig_mono
    (hcov m₁ hm₁_lt) (hcov m₂ hm₂_lt) φ

end QuaternionDCI

/-! ### 3. `alternatingGroup (Fin 4)` DCI Classification -/

section AlternatingFourDCI

private def elemA4 : Fin 12 → alternatingGroup (Fin 4)
  | 0 => 1
  | 1 => ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 2 => ⟨Equiv.swap 1 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 3 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 4 => ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 5 => ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 6 => ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 7 => ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 8 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 9 => ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 10 => ⟨Equiv.swap 0 2 * Equiv.swap 0 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 11 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def idxA4 (g : alternatingGroup (Fin 4)) : Fin 12 :=
  let a := (g.1 0).val; let b := (g.1 1).val
  have ha : a < 4 := (g.1 0).isLt; have hb : b < 4 := (g.1 1).isLt
  have hne : a ≠ b := fun h ↦
    absurd (g.1.injective (Fin.ext h)) (by decide : (0 : Fin 4) ≠ 1)
  ⟨3 * a + (if b < a then b else b - 1), by split_ifs <;> omega⟩

private lemma idxA4_elemA4 (i : Fin 12) : idxA4 (elemA4 i) = i := by revert i; decide

private lemma card_alternatingGroup_fin_four : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
  rw [card_alternatingGroup]; decide

private lemma elemA4_idxA4 (g : alternatingGroup (Fin 4)) : elemA4 (idxA4 g) = g := by
  have hinj : Function.Injective elemA4 := Function.LeftInverse.injective idxA4_elemA4
  have hbij : Function.Bijective elemA4 :=
    (Fintype.bijective_iff_injective_and_card elemA4).mpr
      ⟨hinj, by rw [Fintype.card_fin, card_alternatingGroup_fin_four]⟩
  obtain ⟨i, rfl⟩ := hbij.2 g; rw [idxA4_elemA4]

private def a4CayRow : ℕ → ℕ
  | 0 => 205163983024656 | 1 => 132372296798466 | 2 => 92611196510241
  | 3 => 147865423971411 | 4 => 186595728693366 | 5 => 74042686122681
  | 6 => 171120364254516 | 7 => 113803786410906 | 8 => 58549558949736
  | 9 => 19819254227781 | 10 => 35294618666631 | 11 => 1250999896491 | _ => 0

private def a4CayFun (u v : ℕ) : ℕ := (a4CayRow u >>> (4 * v)) % 16

private lemma a4CayFun_spec (u v : Fin 12) :
    (idxA4 ((elemA4 u)⁻¹ * elemA4 v)).val = a4CayFun u.val v.val := by revert u v; decide

private def s4Perm (k : Fin 24) : Equiv.Perm (Fin 4) :=
  if h : k.val < 12 then (elemA4 ⟨k.val, h⟩).1
  else (elemA4 ⟨k.val - 12, by omega⟩).1 * Equiv.swap 2 3

private def a4Aut (k : Fin 24) : MulAut (alternatingGroup (Fin 4)) :=
  Equiv.altCongrHom (s4Perm k)

private def a4MaskRow : ℕ → ℕ
  | 0 => 11649936536080 | 1 => 8066540603920 | 2 => 2489614427920 | 3 => 11009901560425
  | 4 => 2227500038020 | 5 => 7731504507445 | 6 => 7976430615145 | 7 => 2824582760245
  | 8 => 11344947470980 | 9 => 2579715331945 | 10 => 8328579455620 | 11 => 11297777848885
  | 12 => 8133217042945 | 13 => 11584134338305 | 14 => 2424331344385 | 15 => 7785168786070
  | 16 => 2308285286995 | 17 => 11085853988680 | 18 => 11201903937430 | 19 => 2613373393480
  | 20 => 8249095066195 | 21 => 2772201310870 | 22 => 11425302447955 | 23 => 7944164213320 | _ => 0

private def a4MaskPermFun (k b : ℕ) : ℕ := (a4MaskRow k >>> (4 * b)) % 16

private lemma a4MaskPerm_spec_lo (k : Fin 12) (b : Fin 11) :
    (idxA4 ((a4Aut ⟨k.val, by omega⟩).symm (elemA4 b.succ))).val =
      a4MaskPermFun k.val b.val + 1 := by revert k b; decide

private lemma a4MaskPerm_spec_hi (k : Fin 12) (b : Fin 11) :
    (idxA4 ((a4Aut ⟨k.val + 12, by omega⟩).symm (elemA4 b.succ))).val =
      a4MaskPermFun (k.val + 12) b.val + 1 := by revert k b; decide

private lemma a4MaskPerm_spec (k : Fin 24) (b : Fin 11) :
    (idxA4 ((a4Aut k).symm (elemA4 b.succ))).val = a4MaskPermFun k.val b.val + 1 := by
  by_cases hk : k.val < 12
  · exact a4MaskPerm_spec_lo ⟨k.val, hk⟩ b
  · have h := a4MaskPerm_spec_hi ⟨k.val - 12, by omega⟩ b
    simpa [show k.val - 12 + 12 = k.val by omega] using h

private def repsA4A : List ℕ :=
  [0, 1, 4, 9, 10, 5, 3, 132, 25, 49, 28, 37, 14, 52, 13, 11, 133, 7, 1156, 89, 90, 330]

private def repsA4B : List ℕ :=
  [29, 77, 54, 53, 27, 58, 150, 142, 141, 180, 149, 51, 15, 39, 60, 1157, 43, 135, 94, 93, 118,
   334]

private def repsA4C : List ℕ :=
  [158, 157, 182, 91, 181, 331, 31, 109, 62, 103, 55, 61, 79, 1165, 1166, 143, 59, 151, 188,
   1159, 47, 316]

private def repsA4 : List ℕ := repsA4A ++ repsA4B ++ repsA4C

private lemma sigA4_mono_A :
    isStrictMonoList ((repsA4A ++ [29]).map (tblSig 12 a4CayFun)) = true := by decide

private lemma sigA4_mono_B :
    isStrictMonoList ((repsA4B ++ [158]).map (tblSig 12 a4CayFun)) = true := by decide

private lemma sigA4_mono_C :
    isStrictMonoList (repsA4C.map (tblSig 12 a4CayFun)) = true := by decide

private lemma sigA4_mono : isStrictMonoList (repsA4.map (tblSig 12 a4CayFun)) = true := by
  have h1 : isStrictMonoList
      (repsA4A.map (tblSig 12 a4CayFun) ++ [tblSig 12 a4CayFun 29]) = true := by
    have h := sigA4_mono_A; rw [List.map_append] at h; exact h
  have h2 : isStrictMonoList
      (repsA4B.map (tblSig 12 a4CayFun) ++ [tblSig 12 a4CayFun 158]) = true := by
    have h := sigA4_mono_B; rw [List.map_append] at h; exact h
  have hC : repsA4C = 158 :: repsA4C.tail := rfl
  have h3 : isStrictMonoList
      (tblSig 12 a4CayFun 158 :: repsA4C.tail.map (tblSig 12 a4CayFun)) = true := by
    have h := sigA4_mono_C; rw [hC, List.map_cons] at h; exact h
  have hBC : isStrictMonoList
      (repsA4B.map (tblSig 12 a4CayFun) ++ repsA4C.map (tblSig 12 a4CayFun)) = true := by
    rw [hC, List.map_cons]; exact isStrictMonoList_append_overlap h2 h3
  have hB : repsA4B = 29 :: repsA4B.tail := rfl
  have hBC' : isStrictMonoList (tblSig 12 a4CayFun 29 ::
      (repsA4B.tail.map (tblSig 12 a4CayFun) ++ repsA4C.map (tblSig 12 a4CayFun))) = true := by
    rw [hB, List.map_cons, List.cons_append] at hBC; exact hBC
  have hABC := isStrictMonoList_append_overlap h1 hBC'
  rw [repsA4, List.append_assoc, List.map_append, List.map_append, hB, List.map_cons,
    List.cons_append]
  exact hABC

private def checkA4Mask (m : ℕ) : Bool :=
  decide (5 < maskCard 11 m) ||
    (List.finRange 24).any (fun k ↦ repsA4.contains (permMaskNat 11 (a4MaskPermFun k.val) m))

private lemma a4Cover_0 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 0)) = true := by
  decide

private lemma a4Cover_1 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 1)) = true := by
  decide

private lemma a4Cover_2 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 2)) = true := by
  decide

private lemma a4Cover_3 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 3)) = true := by
  decide

private lemma a4Cover_4 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 4)) = true := by
  decide

private lemma a4Cover_5 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 5)) = true := by
  decide

private lemma a4Cover_6 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 6)) = true := by
  decide

private lemma a4Cover_7 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 7)) = true := by
  decide

private lemma a4Cover_8 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 8)) = true := by
  decide

private lemma a4Cover_9 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 9)) = true := by
  decide

private lemma a4Cover_10 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 10)) = true := by
  decide

private lemma a4Cover_11 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 11)) = true := by
  decide

private lemma a4Cover_12 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 12)) = true := by
  decide

private lemma a4Cover_13 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 13)) = true := by
  decide

private lemma a4Cover_14 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 14)) = true := by
  decide

private lemma a4Cover_15 : (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * 15)) = true := by
  decide

private lemma a4Cover_chunk (c : Fin 16) :
    (List.range 128).all (fun i ↦ checkA4Mask (i + 128 * c.val)) = true := by
  fin_cases c
  · exact a4Cover_0
  · exact a4Cover_1
  · exact a4Cover_2
  · exact a4Cover_3
  · exact a4Cover_4
  · exact a4Cover_5
  · exact a4Cover_6
  · exact a4Cover_7
  · exact a4Cover_8
  · exact a4Cover_9
  · exact a4Cover_10
  · exact a4Cover_11
  · exact a4Cover_12
  · exact a4Cover_13
  · exact a4Cover_14
  · exact a4Cover_15

private lemma a4Cover_all {m : ℕ} (hm : m < 2048) (hcard : maskCard 11 m ≤ 5) :
    ∃ k : Fin 24, permMaskNat 11 (a4MaskPermFun k.val) m ∈ repsA4 := by
  have hchk : checkA4Mask (m % 128 + 128 * (m / 128)) = true :=
    List.all_eq_true.mp (a4Cover_chunk ⟨m / 128, by omega⟩) (m % 128)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show m % 128 + 128 * (m / 128) = m by omega] at hchk
  rcases (Bool.or_eq_true _ _).mp hchk with hgt | hany
  · exact absurd (of_decide_eq_true hgt) (by omega)
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hany
    exact ⟨k, List.contains_iff_mem.mp hk⟩

private lemma isDCIGroup_alternatingGroup_fin_four_le_five
    {S₁ S₂ : Set (alternatingGroup (Fin 4))}
    [DecidableRel (Digraph.cayley (alternatingGroup (Fin 4)) S₁).Adj]
    (h1S₁ : (1 : alternatingGroup (Fin 4)) ∉ S₁)
    (h1S₂ : (1 : alternatingGroup (Fin 4)) ∉ S₂)
    (hdeg₁ : outDeg (Digraph.cayley (alternatingGroup (Fin 4)) S₁) 1 ≤ 5)
    (φ : (Digraph.cayley (alternatingGroup (Fin 4)) S₁).Iso
      (Digraph.cayley (alternatingGroup (Fin 4)) S₂)) :
    ∃ α : MulAut (alternatingGroup (Fin 4)), α '' S₁ = S₂ := by
  classical
  have hdeg_eq : outDeg (Digraph.cayley (alternatingGroup (Fin 4)) S₁) 1 =
      outDeg (Digraph.cayley (alternatingGroup (Fin 4)) S₂) 1 := by
    rw [outDeg_eq_of_iso φ 1, outDeg_cayley_self]
  have hdeg₂ : outDeg (Digraph.cayley (alternatingGroup (Fin 4)) S₂) 1 ≤ 5 := hdeg_eq ▸ hdeg₁
  obtain ⟨m₁, hm₁_lt, rfl⟩ := loopless_eq_maskSet elemA4 idxA4 rfl elemA4_idxA4 h1S₁
  obtain ⟨m₂, hm₂_lt, rfl⟩ := loopless_eq_maskSet elemA4 idxA4 rfl elemA4_idxA4 h1S₂
  have hc₁ : maskCard 11 m₁ ≤ 5 := by
    rwa [maskCard_eq_outDeg elemA4 idxA4 idxA4_elemA4 elemA4_idxA4 m₁]
  have hc₂ : maskCard 11 m₂ ≤ 5 := by
    rwa [maskCard_eq_outDeg elemA4 idxA4 idxA4_elemA4 elemA4_idxA4 m₂]
  exact exists_mulAut_of_mask_canon elemA4 idxA4 rfl idxA4_elemA4 elemA4_idxA4 a4CayFun
    a4CayFun_spec a4Aut a4MaskPermFun a4MaskPerm_spec repsA4 sigA4_mono
    (a4Cover_all (by simpa using hm₁_lt) hc₁) (a4Cover_all (by simpa using hm₂_lt) hc₂) φ

/-- The alternating group `alternatingGroup (Fin 4)` of order `12` is a DCI-group. -/
theorem isDCIGroup_alternatingGroup_fin_four : IsDCIGroup (alternatingGroup (Fin 4)) := by
  rw [isDCIGroup_iff_loopless]
  intro S₁ S₂ h1S₁ h1S₂ ⟨φ⟩
  classical
  by_cases hle : outDeg (Digraph.cayley (alternatingGroup (Fin 4)) S₁) 1 ≤ 5
  · exact isDCIGroup_alternatingGroup_fin_four_le_five h1S₁ h1S₂ hle φ
  · have hsum := outDeg_compl_sdiff_add S₁ h1S₁; rw [card_alternatingGroup_fin_four] at hsum
    have hle' : outDeg (Digraph.cayley (alternatingGroup (Fin 4)) (S₁ᶜ \ {1})) 1 ≤ 5 := by omega
    obtain ⟨α, hα⟩ := isDCIGroup_alternatingGroup_fin_four_le_five
      (by simp) (by simp) hle' (Digraph.cayleySdiffSingletonOneIso (Digraph.cayleyComplIso φ))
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

end AlternatingFourDCI

/-! ### 4. `SL(2, 3)` Non-DCI Counterexample and `Q_8 ⋊ C_3` Semidirect Recognition -/

section SL2ThreeAndSemidirect

private abbrev SL2Three := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private abbrev SL2Tup := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def sl2Tuple (X : SL2Three) : SL2Tup := (X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1)

private lemma sl2Tuple_injective : Function.Injective sl2Tuple := by
  intro X Y h
  have h00 : X.1 0 0 = Y.1 0 0 := congrArg Prod.fst h
  have h01 : X.1 0 1 = Y.1 0 1 := congrArg (fun t ↦ t.2.1) h
  have h10 : X.1 1 0 = Y.1 1 0 := congrArg (fun t ↦ t.2.2.1) h
  have h11 : X.1 1 1 = Y.1 1 1 := congrArg (fun t ↦ t.2.2.2) h
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def mulSL2Tup (a b : SL2Tup) : SL2Tup :=
  (a.1 * b.1 + a.2.1 * b.2.2.1, a.1 * b.2.1 + a.2.1 * b.2.2.2,
   a.2.2.1 * b.1 + a.2.2.2 * b.2.2.1, a.2.2.1 * b.2.1 + a.2.2.2 * b.2.2.2)

private def powSL2Tup (a : SL2Tup) : ℕ → SL2Tup
  | 0 => (1, 0, 0, 1)
  | n + 1 => mulSL2Tup (powSL2Tup a n) a

private lemma sl2_mul_val (X Y : SL2Three) (i j : Fin 2) :
    (X * Y).1 i j = X.1 i 0 * Y.1 0 j + X.1 i 1 * Y.1 1 j :=
  Fin.sum_univ_two (fun k ↦ X.1 i k * Y.1 k j)

private lemma sl2Tuple_one : sl2Tuple 1 = (1, 0, 0, 1) := rfl

private lemma sl2Tuple_mul (X Y : SL2Three) :
    sl2Tuple (X * Y) = mulSL2Tup (sl2Tuple X) (sl2Tuple Y) := by
  simp only [sl2Tuple, mulSL2Tup, sl2_mul_val]

private lemma sl2Tuple_pow (X : SL2Three) (n : ℕ) :
    sl2Tuple (X ^ n) = powSL2Tup (sl2Tuple X) n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, sl2Tuple_mul, ih]; rfl

private def sl2ThreeEquivTuple :
    SL2Three ≃ {t : SL2Tup // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1} where
  toFun X := ⟨sl2Tuple X, by have hd := X.2; rwa [Matrix.det_fin_two] at hd⟩
  invFun t := ⟨Matrix.of ![![t.1.1, t.1.2.1], ![t.1.2.2.1, t.1.2.2.2]],
    by rw [Matrix.det_fin_two]; exact t.2⟩
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := by ext <;> rfl

private def sl2NegI : SL2Three :=
  ⟨Matrix.of ![![2, 0], ![0, 2]], by rw [Matrix.det_fin_two]; decide⟩

private def sl2B0 : SL2Three :=
  ⟨Matrix.of ![![0, 1], ![2, 2]], by rw [Matrix.det_fin_two]; decide⟩

private def sl2U0 : SL2Three :=
  ⟨Matrix.of ![![0, 1], ![2, 0]], by rw [Matrix.det_fin_two]; decide⟩

private def sl2V0 : SL2Three :=
  ⟨Matrix.of ![![1, 1], ![1, 2]], by rw [Matrix.det_fin_two]; decide⟩

private lemma sl2Tuple_negI : sl2Tuple sl2NegI = (2, 0, 0, 2) := rfl

private lemma sl2Tuple_B0 : sl2Tuple sl2B0 = (0, 1, 2, 2) := rfl

private lemma sl2Tuple_U0 : sl2Tuple sl2U0 = (0, 1, 2, 0) := rfl

private lemma sl2Tuple_V0 : sl2Tuple sl2V0 = (1, 1, 1, 2) := rfl

private lemma sl2NegI_mul_self : sl2NegI * sl2NegI = 1 :=
  sl2Tuple_injective (by rw [sl2Tuple_mul, sl2Tuple_negI, sl2Tuple_one]; decide)

private lemma sl2NegI_inv : sl2NegI⁻¹ = sl2NegI := inv_eq_of_mul_eq_one_right sl2NegI_mul_self

private lemma sl2NegI_comm (X : SL2Three) : sl2NegI * X = X * sl2NegI := by
  apply sl2Tuple_injective
  rw [sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_negI]; dsimp only [mulSL2Tup]; ext <;> ring

private def sl2KeepSign (X : SL2Three) : Bool := decide (X.1 0 1 = 0 ∨ X.1 0 0 = X.1 0 1)

private lemma sl2KeepSign_negI_mul (X : SL2Three) :
    sl2KeepSign (sl2NegI * X) = sl2KeepSign X := by
  have h00 : (sl2NegI * X).1 0 0 = 2 * X.1 0 0 := by
    rw [sl2_mul_val]; change 2 * X.1 0 0 + 0 * X.1 1 0 = _; ring
  have h01 : (sl2NegI * X).1 0 1 = 2 * X.1 0 1 := by
    rw [sl2_mul_val]; change 2 * X.1 0 1 + 0 * X.1 1 1 = _; ring
  have hcheck : ∀ a b : ZMod 3,
      decide (2 * b = 0 ∨ 2 * a = 2 * b) = decide (b = 0 ∨ a = b) := by decide
  dsimp only [sl2KeepSign]; rw [h00, h01]; exact hcheck (X.1 0 0) (X.1 0 1)

private lemma sl2KeepSign_mul_U0 (X : SL2Three) : sl2KeepSign (X * sl2U0) = !sl2KeepSign X := by
  have h00 : (X * sl2U0).1 0 0 = 2 * X.1 0 1 := by
    rw [sl2_mul_val]; change X.1 0 0 * 0 + X.1 0 1 * 2 = _; ring
  have h01 : (X * sl2U0).1 0 1 = X.1 0 0 := by
    rw [sl2_mul_val]; change X.1 0 0 * 1 + X.1 0 1 * 0 = _; ring
  have hnz : ¬ (X.1 0 0 = 0 ∧ X.1 0 1 = 0) := fun ⟨ha, hb⟩ ↦ by
    have hdet := X.2
    rw [Matrix.det_fin_two, ha, hb, zero_mul, zero_mul, sub_self] at hdet
    exact zero_ne_one hdet
  have hcheck : ∀ a b : ZMod 3,
      ¬ (a = 0 ∧ b = 0) → decide (a = 0 ∨ 2 * b = a) = !decide (b = 0 ∨ a = b) := by decide
  dsimp only [sl2KeepSign]; rw [h00, h01]; exact hcheck (X.1 0 0) (X.1 0 1) hnz

private def sl2Switch (X : SL2Three) : SL2Three := if sl2KeepSign X then X else sl2NegI * X

private lemma sl2Switch_invol (X : SL2Three) : sl2Switch (sl2Switch X) = X := by
  dsimp only [sl2Switch]; cases h : sl2KeepSign X
  · simp [h, sl2KeepSign_negI_mul, ← mul_assoc, sl2NegI_mul_self]
  · simp [h]

private lemma sl2Switch_inv_mul (X Y : SL2Three) :
    (sl2Switch X)⁻¹ * sl2Switch Y =
      if sl2KeepSign X == sl2KeepSign Y then X⁻¹ * Y else sl2NegI * (X⁻¹ * Y) := by
  dsimp only [sl2Switch]
  cases hx : sl2KeepSign X <;> cases hy : sl2KeepSign Y
  · change (sl2NegI * X)⁻¹ * (sl2NegI * Y) = X⁻¹ * Y
    rw [mul_inv_rev, sl2NegI_inv]
    calc X⁻¹ * sl2NegI * (sl2NegI * Y) = X⁻¹ * (sl2NegI * sl2NegI) * Y := by group
      _ = X⁻¹ * Y := by rw [sl2NegI_mul_self, mul_one]
  · change (sl2NegI * X)⁻¹ * Y = sl2NegI * (X⁻¹ * Y)
    rw [mul_inv_rev, sl2NegI_inv, ← sl2NegI_comm X⁻¹, mul_assoc]
  · change X⁻¹ * (sl2NegI * Y) = sl2NegI * (X⁻¹ * Y)
    rw [← mul_assoc, ← sl2NegI_comm X⁻¹, mul_assoc]
  · rfl

private lemma sl2Switch_step {U V : SL2Three}
    (hUV : V = sl2NegI * U) (hflip : ∀ X : SL2Three, sl2KeepSign (X * U) = !sl2KeepSign X)
    (X Y : SL2Three) (h : X⁻¹ * Y ∈ ({sl2B0, sl2NegI * sl2B0, U} : Set SL2Three)) :
    (sl2Switch X)⁻¹ * sl2Switch Y ∈ ({sl2B0, sl2NegI * sl2B0, V} : Set SL2Three) := by
  rw [sl2Switch_inv_mul]
  rcases h with hB | hNB | hU
  · split_ifs <;> simp [hB]
  · split_ifs
    · simp [hNB]
    · rw [hNB, ← mul_assoc, sl2NegI_mul_self, one_mul]; simp
  · have hY : Y = X * U := eq_mul_of_inv_mul_eq hU; subst hY
    have hneq : (sl2KeepSign X == sl2KeepSign (X * U)) = false := by
      rw [hflip X]; cases sl2KeepSign X <;> rfl
    rw [hneq, ite_eq_right Bool.false_ne_true, inv_mul_cancel_left, ← hUV]; simp

private lemma sl2B0_cube : sl2B0 ^ 3 = 1 :=
  sl2Tuple_injective (by rw [sl2Tuple_pow, sl2Tuple_B0, sl2Tuple_one]; decide)

private lemma sl2U0_pow_four : sl2U0 ^ 4 = 1 :=
  sl2Tuple_injective (by rw [sl2Tuple_pow, sl2Tuple_U0, sl2Tuple_one]; decide)

private lemma sl2V0_sq_eq_U0_sq : sl2V0 ^ 2 = sl2U0 ^ 2 :=
  sl2Tuple_injective (by rw [sl2Tuple_pow, sl2Tuple_pow, sl2Tuple_V0, sl2Tuple_U0]; decide)

private lemma sl2V0_conj_U0 : sl2V0 * sl2U0 * sl2V0⁻¹ = sl2U0⁻¹ := by
  have hm : sl2U0 * (sl2V0 * sl2U0) = sl2V0 :=
    sl2Tuple_injective (by rw [sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_U0, sl2Tuple_V0]; decide)
  have h1 : sl2U0 * (sl2V0 * sl2U0 * sl2V0⁻¹) = 1 := by
    calc sl2U0 * (sl2V0 * sl2U0 * sl2V0⁻¹)
        = (sl2U0 * (sl2V0 * sl2U0)) * sl2V0⁻¹ := by group
      _ = 1 := by rw [hm, mul_inv_cancel]
  exact eq_inv_of_mul_eq_one_right h1

/-- The special linear group `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` of order `24` is not a
DCI-group. -/
theorem not_isDCIGroup_specialLinearGroup_fin_two_zmod_three :
    ¬ IsDCIGroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  let S₁ : Set SL2Three := {sl2B0, sl2NegI * sl2B0, sl2U0}
  let S₂ : Set SL2Three := {sl2B0, sl2NegI * sl2B0, sl2NegI * sl2U0}
  have hflip₂ (X : SL2Three) : sl2KeepSign (X * (sl2NegI * sl2U0)) = !sl2KeepSign X := by
    rw [← mul_assoc, ← sl2NegI_comm X, mul_assoc, sl2KeepSign_negI_mul, sl2KeepSign_mul_U0]
  have hU_recover : sl2U0 = sl2NegI * (sl2NegI * sl2U0) := by
    rw [← mul_assoc, sl2NegI_mul_self, one_mul]
  let φ : (Digraph.cayley SL2Three S₁).Iso (Digraph.cayley SL2Three S₂) :=
    { toFun := sl2Switch, invFun := sl2Switch
      left_inv := sl2Switch_invol, right_inv := sl2Switch_invol
      map_rel_iff' := fun {X Y} ↦ by
        simp only [Equiv.coe_fn_mk, Digraph.cayley_adj]
        refine ⟨fun h ↦ ?_, sl2Switch_step rfl sl2KeepSign_mul_U0 X Y⟩
        simpa only [sl2Switch_invol] using
          sl2Switch_step hU_recover hflip₂ (sl2Switch X) (sl2Switch Y) h }
  intro hDCI; obtain ⟨α, hα⟩ := hDCI S₁ S₂ ⟨φ⟩
  have hB_mem : α sl2B0 ∈ S₂ := by rw [← hα]; exact ⟨sl2B0, by simp [S₁], rfl⟩
  have hU_mem : α sl2U0 ∈ S₂ := by rw [← hα]; exact ⟨sl2U0, by simp [S₁], rfl⟩
  have hB3 : (α sl2B0) ^ 3 = 1 := by rw [← map_pow, sl2B0_cube, map_one]
  have hU4 : (α sl2U0) ^ 4 = 1 := by rw [← map_pow, sl2U0_pow_four, map_one]
  have hαB : α sl2B0 = sl2B0 := by
    rcases hB_mem with h | h | h
    · exact h
    · rw [h] at hB3; have ht := congrArg sl2Tuple hB3
      rw [sl2Tuple_pow, sl2Tuple_mul, sl2Tuple_negI, sl2Tuple_B0, sl2Tuple_one] at ht
      exact absurd ht (by decide)
    · rw [h] at hB3; have ht := congrArg sl2Tuple hB3
      rw [sl2Tuple_pow, sl2Tuple_mul, sl2Tuple_negI, sl2Tuple_U0, sl2Tuple_one] at ht
      exact absurd ht (by decide)
  have hαU : α sl2U0 = sl2NegI * sl2U0 := by
    rcases hU_mem with h | h | h
    · rw [h] at hU4; have ht := congrArg sl2Tuple hU4
      rw [sl2Tuple_pow, sl2Tuple_B0, sl2Tuple_one] at ht; exact absurd ht (by decide)
    · rw [h] at hU4; have ht := congrArg sl2Tuple hU4
      rw [sl2Tuple_pow, sl2Tuple_mul, sl2Tuple_negI, sl2Tuple_B0, sl2Tuple_one] at ht
      exact absurd ht (by decide)
    · exact h
  have hV₀ : sl2B0 * sl2U0 = sl2V0 * sl2B0 := sl2Tuple_injective
    (by rw [sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_B0, sl2Tuple_U0, sl2Tuple_V0]; decide)
  have hW₀ : sl2B0 * sl2V0 = (sl2U0 * sl2V0) * sl2B0 := sl2Tuple_injective
    (by rw [sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_B0, sl2Tuple_U0, sl2Tuple_V0]
        decide)
  have hαV_rel : sl2B0 * (sl2NegI * sl2U0) = α sl2V0 * sl2B0 := by
    have := congrArg α hV₀; rwa [map_mul, map_mul, hαB, hαU] at this
  have hαV : α sl2V0 = sl2NegI * sl2V0 := mul_right_cancel <| by
    calc α sl2V0 * sl2B0 = sl2B0 * (sl2NegI * sl2U0) := hαV_rel.symm
      _ = sl2NegI * (sl2B0 * sl2U0) := by rw [← mul_assoc, ← sl2NegI_comm sl2B0, mul_assoc]
      _ = (sl2NegI * sl2V0) * sl2B0 := by rw [hV₀, mul_assoc]
  have hαW_rel : sl2B0 * (sl2NegI * sl2V0) = (α (sl2U0 * sl2V0)) * sl2B0 := by
    have := congrArg α hW₀; rwa [map_mul, map_mul, hαB, hαV] at this
  have hαW₁ : α (sl2U0 * sl2V0) * sl2B0 = (sl2U0 * sl2V0) * sl2B0 := by
    rw [map_mul, hαU, hαV]
    calc (sl2NegI * sl2U0) * (sl2NegI * sl2V0) * sl2B0
        = (sl2NegI * sl2NegI) * (sl2U0 * sl2V0) * sl2B0 := by
            rw [mul_assoc sl2NegI sl2U0, ← mul_assoc sl2U0 sl2NegI, ← sl2NegI_comm sl2U0]; group
      _ = (sl2U0 * sl2V0) * sl2B0 := by rw [sl2NegI_mul_self, one_mul]
  have ht := congrArg sl2Tuple (hαW_rel.trans hαW₁)
  rw [sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_B0, sl2Tuple_negI,
    sl2Tuple_U0, sl2Tuple_V0] at ht
  exact absurd ht (by decide)

private lemma q8_valid_pair_mem_fin (i j : Fin 8) :
    let u := elemQ8 i; let v := elemQ8 j
    u ^ 2 ≠ 1 ∧ v ^ 2 = u ^ 2 ∧ v * u * v⁻¹ = u⁻¹ →
      (List.finRange 24).any
        (fun k ↦ decide (i = (q8UVIdx k.val).1 ∧ j = (q8UVIdx k.val).2)) = true := by
  revert i j; decide

private lemma q8Aut_surjective (τ : MulAut (QuaternionGroup 2)) :
    ∃ k : Fin 24, τ = q8Aut k := by
  let u := τ (.a 1); let v := τ (.xa 0)
  have hu2 : u ^ 2 ≠ 1 := fun h ↦ by
    rw [← map_pow] at h
    have ha2 : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = 1 :=
      τ.injective (h.trans (map_one τ).symm)
    revert ha2; decide
  have hv2 : v ^ 2 = u ^ 2 := by
    rw [← map_pow, ← map_pow]
    exact congrArg τ (by decide : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = (.a 1) ^ 2)
  have hconj : v * u * v⁻¹ = u⁻¹ := by
    rw [← map_mul, ← map_inv, ← map_mul, ← map_inv]
    exact congrArg τ (by decide :
      (QuaternionGroup.xa 0 : QuaternionGroup 2) * .a 1 * (.xa 0)⁻¹ = (.a 1)⁻¹)
  have hcond : (elemQ8 (idxQ8 u)) ^ 2 ≠ 1 ∧ (elemQ8 (idxQ8 v)) ^ 2 = (elemQ8 (idxQ8 u)) ^ 2 ∧
      elemQ8 (idxQ8 v) * elemQ8 (idxQ8 u) * (elemQ8 (idxQ8 v))⁻¹ = (elemQ8 (idxQ8 u))⁻¹ := by
    simpa only [elemQ8_idxQ8] using ⟨hu2, hv2, hconj⟩
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (q8_valid_pair_mem_fin (idxQ8 u) (idxQ8 v) hcond)
  obtain ⟨hi_eq, hj_eq⟩ := of_decide_eq_true hk
  have hu_eq : u = elemQ8 (q8UVIdx k.val).1 := by rw [← elemQ8_idxQ8 u, hi_eq]
  have hv_eq : v = elemQ8 (q8UVIdx k.val).2 := by rw [← elemQ8_idxQ8 v, hj_eq]
  refine ⟨k, MulEquiv.ext fun g ↦ ?_⟩
  have hg : τ g = q8Eval u v g := q8_hom_eq_q8Eval τ.toMonoidHom g
  change τ g = q8Eval (elemQ8 (q8UVIdx k.val).1) (elemQ8 (q8UVIdx k.val).2) g
  rw [hg, hu_eq, hv_eq]

private lemma q8Aut_ord3_conj_table (k : Fin 24) :
    ((List.finRange 8).any (fun i ↦ decide (q8Aut k (elemQ8 i) ≠ elemQ8 i)) = true ∧
      (List.finRange 8).all
        (fun i ↦ decide (q8Aut k (q8Aut k (q8Aut k (elemQ8 i))) = elemQ8 i)) = true) →
    (List.finRange 24).any (fun j ↦
      (List.finRange 8).all (fun i ↦
        decide (q8Aut k (q8Aut j (elemQ8 i)) = q8Aut j (q8Aut 11 (elemQ8 i))))) = true := by
  revert k; decide

private lemma exists_mulAut_conj_tau0 (τ : MulAut (QuaternionGroup 2))
    (h1 : ∃ q, τ q ≠ q) (h3 : ∀ q, τ (τ (τ q)) = q) :
    ∃ σ : MulAut (QuaternionGroup 2), ∀ q, τ (σ q) = σ (q8Aut 11 q) := by
  obtain ⟨k, rfl⟩ := q8Aut_surjective τ
  rcases h1 with ⟨q₀, hq₀⟩
  have hany_ne : (List.finRange 8).any (fun i ↦ decide (q8Aut k (elemQ8 i) ≠ elemQ8 i)) = true :=
    List.any_eq_true.mpr ⟨idxQ8 q₀, List.mem_finRange _, decide_eq_true (by rwa [elemQ8_idxQ8])⟩
  have hall_3 : (List.finRange 8).all
      (fun i ↦ decide (q8Aut k (q8Aut k (q8Aut k (elemQ8 i))) = elemQ8 i)) = true :=
    List.all_eq_true.mpr fun i _ ↦ decide_eq_true (h3 (elemQ8 i))
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (q8Aut_ord3_conj_table k ⟨hany_ne, hall_3⟩)
  refine ⟨q8Aut j, fun q ↦ ?_⟩
  have hq := of_decide_eq_true (List.all_eq_true.mp hj (idxQ8 q) (List.mem_finRange _))
  rwa [elemQ8_idxQ8] at hq

private def mulQ8Three (p₁ p₂ : QuaternionGroup 2 × ZMod 3) : QuaternionGroup 2 × ZMod 3 :=
  (p₁.1 * ((q8Aut 11) ^ p₁.2.val) p₂.1, p₁.2 + p₂.2)

private lemma map_mulQ8Three {H : Type*} [Group H]
    (fn : QuaternionGroup 2 →* H) (b : H) (hb3 : b ^ 3 = 1)
    (hstep : ∀ q : QuaternionGroup 2, fn (q8Aut 11 q) = b * fn q * b⁻¹)
    (p₁ p₂ : QuaternionGroup 2 × ZMod 3) :
    fn (mulQ8Three p₁ p₂).1 * b ^ (mulQ8Three p₁ p₂).2.val =
      (fn p₁.1 * b ^ p₁.2.val) * (fn p₂.1 * b ^ p₂.2.val) := by
  have hmod (n : ℕ) : b ^ (n % 3) = b ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, hb3, one_pow, one_mul]
  have hpow (n : ℕ) (q : QuaternionGroup 2) : fn (((q8Aut 11) ^ n) q) * b ^ n = b ^ n * fn q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, hstep, pow_succ]
      calc b * fn (((q8Aut 11) ^ n) q) * b⁻¹ * (b ^ n * b)
          = b * (fn (((q8Aut 11) ^ n) q) * b ^ n) * (b⁻¹ * (b ^ n)⁻¹ * (b ^ n * b)) := by group
        _ = b ^ n * b * fn q := by rw [ih]; group
  dsimp only [mulQ8Three]
  rw [map_mul, ZMod.val_add, hmod, pow_add]
  calc fn p₁.1 * fn (((q8Aut 11) ^ p₁.2.val) p₂.1) * (b ^ p₁.2.val * b ^ p₂.2.val)
      = fn p₁.1 * (fn (((q8Aut 11) ^ p₁.2.val) p₂.1) * b ^ p₁.2.val) * b ^ p₂.2.val := by group
    _ = (fn p₁.1 * b ^ p₁.2.val) * (fn p₂.1 * b ^ p₂.2.val) := by rw [hpow]; group

private def sl2FromQ8 : QuaternionGroup 2 →* SL2Three :=
  q8LiftHom sl2U0 sl2V0 sl2U0_pow_four sl2V0_sq_eq_U0_sq sl2V0_conj_U0

private def q8ToSL2Tup : QuaternionGroup 2 → SL2Tup
  | .a i => powSL2Tup (0, 1, 2, 0) i.val
  | .xa i => mulSL2Tup (1, 1, 1, 2) (powSL2Tup (0, 1, 2, 0) i.val)

private lemma sl2Tuple_sl2FromQ8 (q : QuaternionGroup 2) :
    sl2Tuple (sl2FromQ8 q) = q8ToSL2Tup q := by
  rcases q with i | i
  · change sl2Tuple (sl2U0 ^ i.val) = _; rw [sl2Tuple_pow, sl2Tuple_U0]; rfl
  · change sl2Tuple (sl2V0 * sl2U0 ^ i.val) = _
    rw [sl2Tuple_mul, sl2Tuple_V0, sl2Tuple_pow, sl2Tuple_U0]; rfl

private lemma sl2FromQ8_conj_B0_fin (i : Fin 8) :
    mulSL2Tup (q8ToSL2Tup (q8Aut 11 (elemQ8 i))) (0, 1, 2, 2) =
      mulSL2Tup (0, 1, 2, 2) (q8ToSL2Tup (elemQ8 i)) := by revert i; decide

private lemma sl2FromQ8_conj_B0 (q : QuaternionGroup 2) :
    sl2FromQ8 (q8Aut 11 q) = sl2B0 * sl2FromQ8 q * sl2B0⁻¹ := by
  apply eq_mul_inv_of_mul_eq; apply sl2Tuple_injective
  rw [sl2Tuple_mul, sl2Tuple_mul, sl2Tuple_sl2FromQ8, sl2Tuple_sl2FromQ8, sl2Tuple_B0]
  simpa only [elemQ8_idxQ8] using sl2FromQ8_conj_B0_fin (idxQ8 q)

private lemma sl2Q8Three_ker_fin (i : Fin 8) (j : ZMod 3) :
    mulSL2Tup (q8ToSL2Tup (elemQ8 i)) (powSL2Tup (0, 1, 2, 2) j.val) = (1, 0, 0, 1) →
      i = 0 ∧ j = 0 := by revert i j; decide

private lemma card_sl2Three : Fintype.card SL2Three = 24 := by
  rw [Fintype.card_congr sl2ThreeEquivTuple]; decide

private lemma pow_eq_on_zmod3 {G : Type*} [Group G] {b : G} (hb : orderOf b = 3)
    {j₁ j₂ : ZMod 3} (h : b ^ j₁.val = b ^ j₂.val) : j₁ = j₂ := by
  have hdvd_diff {m n : ℕ} (hle : m ≤ n) (hlt : n < 3) (heq : b ^ m = b ^ n) : m = n := by
    have hpow : b ^ (n - m) = 1 := by
      apply mul_left_cancel (a := b ^ m)
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, heq]
    have hd : orderOf b ∣ n - m := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hb] at hd
    have h0 : n - m = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  apply ZMod.val_injective
  rcases le_total j₁.val j₂.val with hle | hle
  · exact hdvd_diff hle j₂.val_lt h
  · exact (hdvd_diff hle j₁.val_lt h.symm).symm

/-- Every finite group `G` that is a semidirect product of a normal subgroup
`Q ≃* QuaternionGroup 2` and a complementary cyclic subgroup generated by `b` of order `3` acting
nontrivially by conjugation on `Q` is isomorphic to `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
theorem nonempty_mulEquiv_specialLinearGroup_fin_two_zmod_three_of_quaternion_semidirect
    {G : Type*} [Group G] [Finite G] {Q : Subgroup G} [Q.Normal] {b : G}
    (hQ : Nonempty (Q ≃* QuaternionGroup 2)) (hb : orderOf b = 3)
    (hcompl : Q.IsComplement' (Subgroup.zpowers b))
    (hact : ∃ x ∈ Q, b * x * b⁻¹ ≠ x) :
    Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  obtain ⟨eQ⟩ := hQ
  let e : QuaternionGroup 2 ≃* Q := eQ.symm
  have hb3 : b ^ 3 = 1 := hb ▸ pow_orderOf_eq_one b
  let conjQ : MulAut Q :=
    { toFun := fun x ↦ ⟨b * x.1 * b⁻¹, ‹Q.Normal›.conj_mem x.1 x.2 b⟩
      invFun := fun x ↦ ⟨b⁻¹ * x.1 * b, by simpa using ‹Q.Normal›.conj_mem x.1 x.2 b⁻¹⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group)
      map_mul' := fun x y ↦ Subtype.ext (by
        change b * (x.1 * y.1) * b⁻¹ = b * x.1 * b⁻¹ * (b * y.1 * b⁻¹); group) }
  let τ : MulAut (QuaternionGroup 2) := e.trans (conjQ.trans e.symm)
  have hτ_eval (q : QuaternionGroup 2) : (e (τ q) : G) = b * (e q : G) * b⁻¹ := by simp [τ, conjQ]
  have hτ_ne : ∃ q, τ q ≠ q := by
    rcases hact with ⟨x, hxQ, hbx⟩
    refine ⟨e.symm ⟨x, hxQ⟩, fun heq ↦ hbx ?_⟩
    have := hτ_eval (e.symm ⟨x, hxQ⟩); rw [heq, e.apply_symm_apply] at this; exact this.symm
  have hτ_3 (q : QuaternionGroup 2) : τ (τ (τ q)) = q := by
    apply e.injective; apply Subtype.ext; rw [hτ_eval, hτ_eval, hτ_eval]
    calc b * (b * (b * (e q : G) * b⁻¹) * b⁻¹) * b⁻¹
        = (b * (b * b)) * (e q : G) * (b * (b * b))⁻¹ := by group
      _ = b ^ 3 * (e q : G) * (b ^ 3)⁻¹ := by rw [pow_three]
      _ = (e q : G) := by rw [hb3, one_mul, inv_one, mul_one]
  obtain ⟨σ, hσ⟩ := exists_mulAut_conj_tau0 τ hτ_ne hτ_3
  let e' : QuaternionGroup 2 ≃* Q := σ.trans e
  let fn : QuaternionGroup 2 →* G := Q.subtype.comp e'.toMonoidHom
  have hstep (q : QuaternionGroup 2) : fn (q8Aut 11 q) = b * fn q * b⁻¹ := by
    change (e (σ (q8Aut 11 q)) : G) = b * (e (σ q) : G) * b⁻¹; rw [← hσ q, hτ_eval]
  let toG (p : QuaternionGroup 2 × ZMod 3) : G := fn p.1 * b ^ p.2.val
  let toSL2 (p : QuaternionGroup 2 × ZMod 3) : SL2Three := sl2FromQ8 p.1 * sl2B0 ^ p.2.val
  have hbijG : Function.Bijective toG := (Nat.bijective_iff_injective_and_card toG).mpr ⟨?_, ?_⟩
  · have hbijSL2 : Function.Bijective toSL2 :=
      (Fintype.bijective_iff_injective_and_card toSL2).mpr ⟨?_, ?_⟩
    · let eqG : QuaternionGroup 2 × ZMod 3 ≃ G := Equiv.ofBijective toG hbijG
      let eqSL2 : QuaternionGroup 2 × ZMod 3 ≃ SL2Three := Equiv.ofBijective toSL2 hbijSL2
      refine ⟨{ toEquiv := eqG.symm.trans eqSL2, map_mul' := fun x y ↦ ?_ }⟩
      obtain ⟨p₁, rfl⟩ := eqG.surjective x; obtain ⟨p₂, rfl⟩ := eqG.surjective y
      have hmG : eqG (mulQ8Three p₁ p₂) = eqG p₁ * eqG p₂ :=
        map_mulQ8Three fn b hb3 hstep p₁ p₂
      have hmS : eqSL2 (mulQ8Three p₁ p₂) = eqSL2 p₁ * eqSL2 p₂ :=
        map_mulQ8Three sl2FromQ8 sl2B0 sl2B0_cube sl2FromQ8_conj_B0 p₁ p₂
      change eqSL2 (eqG.symm (eqG p₁ * eqG p₂)) = eqSL2 (eqG.symm (eqG p₁)) *
        eqSL2 (eqG.symm (eqG p₂))
      rw [← hmG, eqG.symm_apply_apply, eqG.symm_apply_apply, eqG.symm_apply_apply, hmS]
    · intro p₁ p₂ h
      have hmodB0 (n : ℕ) : sl2B0 ^ (n % 3) = sl2B0 ^ n := by
        conv_rhs => rw [← Nat.div_add_mod n 3]
        rw [pow_add, pow_mul, sl2B0_cube, one_pow, one_mul]
      have hrel : sl2FromQ8 (p₁.1⁻¹ * p₂.1) * sl2B0 ^ (p₂.2 - p₁.2).val = 1 := by
        have h1 : sl2FromQ8 (p₁.1⁻¹ * p₂.1) * sl2B0 ^ p₂.2.val = sl2B0 ^ p₁.2.val := by
          dsimp only [toSL2] at h
          rw [map_mul, map_inv, mul_assoc, ← h]; group
        have h2 : sl2B0 ^ p₁.2.val * sl2B0 ^ (p₂.2 - p₁.2).val = sl2B0 ^ p₂.2.val := by
          rw [← pow_add, ← hmodB0, ← ZMod.val_add, add_sub_cancel]
        calc sl2FromQ8 (p₁.1⁻¹ * p₂.1) * sl2B0 ^ (p₂.2 - p₁.2).val
            = sl2FromQ8 (p₁.1⁻¹ * p₂.1) * sl2B0 ^ p₂.2.val * (sl2B0 ^ p₂.2.val)⁻¹ *
                sl2B0 ^ (p₂.2 - p₁.2).val := by group
          _ = sl2B0 ^ p₁.2.val * sl2B0 ^ (p₂.2 - p₁.2).val * (sl2B0 ^ p₂.2.val)⁻¹ := by
                rw [h1]; group
          _ = 1 := by rw [h2, mul_inv_cancel]
      have ht : sl2Tuple (sl2FromQ8 (p₁.1⁻¹ * p₂.1) * sl2B0 ^ (p₂.2 - p₁.2).val) =
          (1, 0, 0, 1) := (congrArg sl2Tuple hrel).trans sl2Tuple_one
      rw [sl2Tuple_mul, sl2Tuple_sl2FromQ8, sl2Tuple_pow, sl2Tuple_B0,
        ← elemQ8_idxQ8 (p₁.1⁻¹ * p₂.1)] at ht
      obtain ⟨hi0, hj0⟩ := sl2Q8Three_ker_fin _ _ ht
      have hq : p₁.1⁻¹ * p₂.1 = 1 := by rw [← elemQ8_idxQ8 (p₁.1⁻¹ * p₂.1), hi0]; rfl
      exact Prod.ext (inv_mul_eq_one.mp hq) (sub_eq_zero.mp hj0).symm
    · rw [Fintype.card_prod, QuaternionGroup.card, ZMod.card, card_sl2Three]
  · intro p₁ p₂ h
    have hpair : (⟨fn p₁.1, (e' p₁.1).2⟩,
        ⟨b ^ p₁.2.val, pow_mem (Subgroup.mem_zpowers b) p₁.2.val⟩) =
        ((⟨fn p₂.1, (e' p₂.1).2⟩ : Q),
          (⟨b ^ p₂.2.val, pow_mem (Subgroup.mem_zpowers b) p₂.2.val⟩ : Subgroup.zpowers b)) :=
      hcompl.1 h
    exact Prod.ext (e'.injective (congrArg Prod.fst hpair))
      (pow_eq_on_zmod3 hb (congrArg (fun p ↦ (p.2 : G)) hpair))
  · calc Nat.card (QuaternionGroup 2 × ZMod 3)
        = Nat.card (QuaternionGroup 2) * Nat.card (ZMod 3) := Nat.card_prod _ _
      _ = Nat.card Q * Nat.card (Subgroup.zpowers b) := by
          rw [Nat.card_congr e.toEquiv, Nat.card_zpowers, hb,
            Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card]
      _ = Nat.card (Q × Subgroup.zpowers b) := (Nat.card_prod _ _).symm
      _ = Nat.card G := Nat.card_congr (Equiv.ofBijective _ hcompl)

/-- Every finite group `G` decomposing as a nontrivial semidirect product of a normal subgroup
`Q ≃* QuaternionGroup 2` and a complementary cyclic subgroup of order `3` is not a DCI-group. -/
theorem not_isDCIGroup_of_quaternion_semidirect
    {G : Type*} [Group G] [Finite G] {Q : Subgroup G} [Q.Normal] {b : G}
    (hQ : Nonempty (Q ≃* QuaternionGroup 2)) (hb : orderOf b = 3)
    (hcompl : Q.IsComplement' (Subgroup.zpowers b))
    (hact : ∃ x ∈ Q, b * x * b⁻¹ ≠ x) :
    ¬ IsDCIGroup G := by
  obtain ⟨e⟩ :=
    nonempty_mulEquiv_specialLinearGroup_fin_two_zmod_three_of_quaternion_semidirect
      hQ hb hcompl hact
  exact fun hDCI ↦
    not_isDCIGroup_specialLinearGroup_fin_two_zmod_three ((MulEquiv.isDCIGroup_iff e).mp hDCI)

end SL2ThreeAndSemidirect

end Group
