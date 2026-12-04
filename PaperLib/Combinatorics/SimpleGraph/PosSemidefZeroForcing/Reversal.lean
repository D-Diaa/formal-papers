module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic

/-!
# Chronological Zero Forcing Lists, Forcing Chains, and Reversal Duality

Chronological forcing lists, forcing chains, maximal forcing chains, and the reversal theorem for
zero forcing sets and minimum zero forcing sets of simple graphs, proved under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.IsForcingSeq.cons_iff`,
  `PaperLib.SimpleGraph.IsForcingSeq.nodup_map_fst`,
  `PaperLib.SimpleGraph.IsForcingSeq.adj_of_mem`,
  `PaperLib.SimpleGraph.IsChronologicalForcingList`,
  `PaperLib.SimpleGraph.exists_isChronologicalForcingList`.
- `PaperLib.SimpleGraph.IsForcingChain`,
  `PaperLib.SimpleGraph.IsMaximalForcingChain`,
  `PaperLib.SimpleGraph.forcingChainFrom`,
  `PaperLib.SimpleGraph.IsForcingSeq.forcingChainFrom_partition`,
  `PaperLib.SimpleGraph.zeroForcingReversal`.
- `PaperLib.SimpleGraph.IsChronologicalForcingList.zeroForcingReversal_eq_compl_fst`,
  `PaperLib.SimpleGraph.IsChronologicalForcingList.ncard_zeroForcingReversal`,
  `PaperLib.SimpleGraph.IsChronologicalForcingList.isChronologicalForcingList_reverse_swap`,
  `PaperLib.SimpleGraph.IsChronologicalForcingList.isZeroForcingSet_zeroForcingReversal`,
  `PaperLib.SimpleGraph.IsChronologicalForcingList.isMinimumZeroForcingSet_zeroForcingReversal`,
  `PaperLib.SimpleGraph.zeroForcingReversal_top_two`.

## References

- J. Ekstrand, C. Erickson, H. T. Hall, D. Hay, L. Hogben, R. Johnson, N. Kingsley, S. Osborne,
  T. Peters, J. Roat, A. Ross, D. D. Row, N. Warnberg, M. Young, *Positive semidefinite zero
  forcing*, Linear Algebra and its Applications 439 (2013), 1862--1874.
- S. Fallat, K. Meagher, B. Yang, *On the complexity of the positive semidefinite zero forcing
  number*, Linear Algebra and its Applications 491 (2016), 101--122.
- J. A. Bondy, U. S. R. Murty, *Graph Theory*, Springer, 2007.
- R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ChronologicalForcing

variable {V : Type*}

private lemma forcingPrefix_cons_succ (B : Set V) (p : V × V) (L : List (V × V)) (k : ℕ) :
    forcingPrefix B (p :: L) (k + 1) = forcingPrefix (insert p.2 B) L k := by
  ext v
  simp only [forcingPrefix_def, List.take_succ_cons, List.map_cons, Set.mem_union,
    Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
  exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inr) fun h2 ↦ h2.elim (Or.inl ∘ Or.inl) Or.inr,
    fun h ↦ h.elim (fun h1 ↦ h1.elim (Or.inr ∘ Or.inl) Or.inl) (Or.inr ∘ Or.inr)⟩

/-- Head-cons characterization of `SimpleGraph.IsForcingSeq`: `(u, v) :: L` is a valid forcing
sequence from `B` if and only if `u` zero-forces `v` from `B` and `L` is a valid forcing sequence
from `insert v B`. -/
theorem IsForcingSeq.cons_iff {G : SimpleGraph V} {B : Set V} {u v : V} {L : List (V × V)} :
    G.IsForcingSeq B ((u, v) :: L) ↔ G.ZeroForces B u v ∧ G.IsForcingSeq (insert v B) L := by
  rw [isForcingSeq_iff, isForcingSeq_iff]
  constructor
  · intro h
    refine ⟨by simpa using h ⟨0, by simp⟩, fun i ↦ ?_⟩
    have hi := h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    simpa [forcingPrefix_cons_succ] using hi
  · rintro ⟨h0, hrest⟩ ⟨k, hk⟩
    cases k with
    | zero => simpa using h0
    | succ j =>
        have hj : j < L.length := Nat.lt_of_succ_lt_succ hk
        simpa [forcingPrefix_cons_succ] using hrest ⟨j, hj⟩

/-- In any sequential zero forcing list `L`, no vertex performs more than one force:
`(L.map Prod.fst).Nodup`. -/
theorem IsForcingSeq.nodup_map_fst {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) : (L.map Prod.fst).Nodup := by
  induction L generalizing B with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      obtain ⟨h0, hrest⟩ := IsForcingSeq.cons_iff.mp hL
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      obtain ⟨⟨_, w⟩, hmem_rest, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_rest
      have hk_step := hrest ⟨k, hk⟩
      simp only [Fin.getElem_fin] at hk_step
      rw [hget] at hk_step
      have hw_not_ins : w ∉ insert v B := fun hw ↦
        hk_step.2.1 (forcingPrefix_mono (insert v B) rest (Nat.zero_le k) (by simpa using hw))
      have hw_ne_v : w ≠ v := fun h ↦ hw_not_ins (h ▸ Set.mem_insert v B)
      have hw_not_B : w ∉ B := fun h ↦ hw_not_ins (Set.mem_insert_of_mem v h)
      exact hw_ne_v (h0.2.2.2 w hk_step.2.2.1 hw_not_B)

/-- Every pair `(u, v) ∈ L` in a valid forcing sequence satisfies `G.Adj u v`. -/
lemma IsForcingSeq.adj_of_mem {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {u v : V} (hmem : (u, v) ∈ L) : G.Adj u v := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hstep := hL ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hstep
  rw [hget] at hstep
  exact hstep.2.2.1

/-- A **chronological list of forces** for a vertex subset `Z` of `G` is a valid sequential forcing
list `L` starting from `Z` whose colored vertices exhaust `Set.univ`. -/
@[expose]
def IsChronologicalForcingList (G : SimpleGraph V) (Z : Set V) (L : List (V × V)) : Prop :=
  G.IsForcingSeq Z L ∧ Z ∪ {v | v ∈ L.map Prod.snd} = Set.univ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsChronologicalForcingList`. -/
lemma isChronologicalForcingList_def (G : SimpleGraph V) (Z : Set V) (L : List (V × V)) :
    IsChronologicalForcingList G Z L =
      (G.IsForcingSeq Z L ∧ Z ∪ {v | v ∈ L.map Prod.snd} = Set.univ) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsChronologicalForcingList`. -/
@[grind =]
lemma isChronologicalForcingList_iff (G : SimpleGraph V) (Z : Set V) (L : List (V × V)) :
    IsChronologicalForcingList G Z L ↔
      G.IsForcingSeq Z L ∧ Z ∪ {v | v ∈ L.map Prod.snd} = Set.univ := Iff.rfl

/-- Every chronological list of forces certifies that `Z` is a zero forcing set. -/
theorem IsChronologicalForcingList.isZeroForcingSet {G : SimpleGraph V} {Z : Set V}
    {L : List (V × V)} (h : IsChronologicalForcingList G Z L) : G.IsZeroForcingSet Z :=
  isZeroForcingSet_of_isForcingSeq h.1 h.2

/-- Every zero forcing set in a finite graph admits a chronological list of forces. -/
theorem exists_isChronologicalForcingList [Finite V] {G : SimpleGraph V} {Z : Set V}
    (hZ : G.IsZeroForcingSet Z) :
    ∃ L : List (V × V),
      IsChronologicalForcingList G Z L ∧ Z.ncard + L.length = Nat.card V := by
  obtain ⟨L, hseq, _, _, huniv, hcard⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
  exact ⟨L, ⟨hseq, huniv⟩, hcard⟩

end ChronologicalForcing

/-! ### 2. Forcing Chains, Maximal Forcing Chains, and Reversals -/

section ChainsAndReversals

variable {V : Type*}

/-- A **forcing chain** for `L` is a nonempty vertex list `c` in which every consecutive pair
`(c[i], c[i + 1])` occurs in the forcing list `L`. -/
@[expose]
def IsForcingChain (L : List (V × V)) (c : List V) : Prop :=
  c ≠ [] ∧ c.IsChain fun x y ↦ (x, y) ∈ L

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsForcingChain`. -/
lemma isForcingChain_def (L : List (V × V)) (c : List V) :
    IsForcingChain L c = (c ≠ [] ∧ c.IsChain fun x y ↦ (x, y) ∈ L) := rfl

/-- A **maximal forcing chain** of `(Z, L)` is a forcing chain of `L` whose initial vertex lies in
`Z` and whose terminal vertex performs no force in `L`. -/
@[expose]
def IsMaximalForcingChain (Z : Set V) (L : List (V × V)) (c : List V) : Prop :=
  ∃ hne : c ≠ [], IsForcingChain L c ∧ c.head hne ∈ Z ∧ c.getLast hne ∉ L.map Prod.fst

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsMaximalForcingChain`. -/
lemma isMaximalForcingChain_def (Z : Set V) (L : List (V × V)) (c : List V) :
    IsMaximalForcingChain Z L c =
      (∃ hne : c ≠ [],
        IsForcingChain L c ∧ c.head hne ∈ Z ∧ c.getLast hne ∉ L.map Prod.fst) := rfl

/-- The **reversal** of a zero forcing set `Z` with respect to a chronological list `L` is the set
of terminal vertices of all maximal forcing chains of `(Z, L)`. -/
@[expose]
def zeroForcingReversal (Z : Set V) (L : List (V × V)) : Set V :=
  {w : V | ∃ c : List V, ∃ hne : c ≠ [], IsMaximalForcingChain Z L c ∧ c.getLast hne = w}

/-- Definitional unfolding of `PaperLib.SimpleGraph.zeroForcingReversal`. -/
lemma zeroForcingReversal_def (Z : Set V) (L : List (V × V)) :
    zeroForcingReversal Z L =
      {w : V |
        ∃ c : List V, ∃ hne : c ≠ [], IsMaximalForcingChain Z L c ∧ c.getLast hne = w} := rfl

/-- Recursive construction of the unique forward forcing chain traced by `L` from vertex `x`. -/
@[expose]
def forcingChainFrom [DecidableEq V] : List (V × V) → V → List V
  | [], x => [x]
  | (u, v) :: rest, x => if x = u then u :: forcingChainFrom rest v else forcingChainFrom rest x

/-- Base case of `PaperLib.SimpleGraph.forcingChainFrom` on the empty forcing list. -/
@[simp, grind =]
lemma forcingChainFrom_nil [DecidableEq V] (x : V) :
    forcingChainFrom ([] : List (V × V)) x = [x] :=
  rfl

/-- Cons recurrence of `PaperLib.SimpleGraph.forcingChainFrom`. -/
@[simp, grind =]
lemma forcingChainFrom_cons [DecidableEq V] (u v : V) (rest : List (V × V)) (x : V) :
    forcingChainFrom ((u, v) :: rest) x =
      if x = u then u :: forcingChainFrom rest v else forcingChainFrom rest x := rfl

private lemma forcingChainFrom_ne_nil_and_head [DecidableEq V] (L : List (V × V)) (x : V) :
    ∃ hne : forcingChainFrom L x ≠ [], (forcingChainFrom L x).head hne = x := by
  induction L generalizing x with
  | nil => exact ⟨List.cons_ne_nil x [], rfl⟩
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      by_cases hxu : x = u
      · subst hxu; exact ⟨by simp, by simp⟩
      · simpa [hxu] using ih x

private lemma mem_forcingChainFrom_sub [DecidableEq V] {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {w : V} (hw : w ∈ B) {x : V}
    (hx : x ∈ forcingChainFrom L w) : x = w ∨ x ∈ L.map Prod.snd := by
  induction L generalizing B w with
  | nil => simp only [forcingChainFrom_nil, List.mem_singleton] at hx; exact Or.inl hx
  | cons q rs ih =>
      rcases q with ⟨a, b⟩
      obtain ⟨_, hrest⟩ := IsForcingSeq.cons_iff.mp hL
      by_cases hwa : w = a
      · subst hwa
        simp only [forcingChainFrom_cons, reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact Or.inl rfl
        · rcases ih hrest (Set.mem_insert b B) hxr with rfl | hm
          · exact Or.inr (by simp)
          · exact Or.inr (List.mem_cons_of_mem _ hm)
      · simp only [forcingChainFrom_cons, hwa, reduceIte] at hx
        rcases ih hrest (Set.mem_insert_of_mem b hw) hx with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm)

private lemma mem_tail_isForcingChain_mem_snd {L : List (V × V)} {x : V} {xs : List V}
    (hc : (x :: xs).IsChain fun a b ↦ (a, b) ∈ L) {y : V} (hy : y ∈ xs) :
    y ∈ L.map Prod.snd := by
  induction xs generalizing x with
  | nil => simp at hy
  | cons w ws ih =>
      have hrel : (x, w) ∈ L := List.IsChain.rel hc
      rcases List.mem_cons.mp hy with rfl | hws
      · exact List.mem_map.mpr ⟨(x, y), hrel, rfl⟩
      · exact ih (List.IsChain.tail hc) hws

/-- For every `z ∈ Z`, `forcingChainFrom L z` is a maximal forcing chain of `(Z, L)`. -/
theorem IsForcingSeq.isMaximalForcingChain_forcingChainFrom [DecidableEq V] {G : SimpleGraph V}
    {Z : Set V} {L : List (V × V)} (hL : G.IsForcingSeq Z L) {z : V} (hz : z ∈ Z) :
    IsMaximalForcingChain Z L (forcingChainFrom L z) := by
  induction L generalizing Z z with
  | nil =>
      exact ⟨List.cons_ne_nil z [], ⟨List.cons_ne_nil z [], List.isChain_singleton z⟩, hz, by simp⟩
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      obtain ⟨h0, hrest⟩ := IsForcingSeq.cons_iff.mp hL
      by_cases hzu : z = u
      · subst hzu
        obtain ⟨hne_v, hchain_v, _, hlast_v⟩ := ih hrest (Set.mem_insert v Z)
        have hne : forcingChainFrom ((z, v) :: rest) z ≠ [] := by simp
        refine ⟨hne, ⟨hne, ?_⟩, by simp [hz], ?_⟩
        · simp only [forcingChainFrom_cons, reduceIte]
          obtain ⟨_, hhead_eq⟩ := forcingChainFrom_ne_nil_and_head rest v
          cases hcv : forcingChainFrom rest v with
          | nil => exact False.elim (hne_v hcv)
          | cons y ys =>
              have hy : y = v := by simpa [hcv] using hhead_eq
              subst hy
              have hch := hchain_v.2; rw [hcv] at hch
              exact List.IsChain.cons_cons (by simp)
                (hch.imp fun _ _ hab ↦ List.mem_cons_of_mem _ hab)
        · simp only [forcingChainFrom_cons, reduceIte, List.map_cons, List.mem_cons, not_or]
          rw [List.getLast_cons hne_v]
          refine ⟨fun heq ↦ ?_, hlast_v⟩
          rcases mem_forcingChainFrom_sub hrest (Set.mem_insert v Z)
              (heq ▸ List.getLast_mem hne_v) with hzv | hz_snd
          · exact h0.2.1 (hzv ▸ hz)
          · exact Set.disjoint_left.mp hL.disjoint_targets hz (List.mem_cons_of_mem _ hz_snd)
      · obtain ⟨hne_z, hchain_z, _, hlast_z⟩ := ih hrest (Set.mem_insert_of_mem v hz)
        have hne : forcingChainFrom ((u, v) :: rest) z ≠ [] := by simpa [hzu] using hne_z
        refine ⟨hne, ⟨hne, ?_⟩, ?_, ?_⟩
        · simp only [forcingChainFrom_cons, hzu, reduceIte]
          exact hchain_z.2.imp fun _ _ hab ↦ List.mem_cons_of_mem _ hab
        · obtain ⟨_, hhead_eq⟩ := forcingChainFrom_ne_nil_and_head rest z
          simpa [forcingChainFrom_cons, hzu, hhead_eq] using hz
        · simp only [forcingChainFrom_cons, hzu, reduceIte, List.map_cons, List.mem_cons, not_or]
          refine ⟨fun heq ↦ ?_, hlast_z⟩
          rcases mem_forcingChainFrom_sub hrest (Set.mem_insert_of_mem v hz)
              (heq ▸ List.getLast_mem hne_z) with huv | hm
          · exact hzu huv.symm
          · exact Set.disjoint_left.mp hL.disjoint_targets h0.1 (List.mem_cons_of_mem _ hm)

private lemma isChain_imp_of_mem {R S : V → V → Prop} {l : List V} (h : l.IsChain R)
    (himp : ∀ a b, a ∈ l → b ∈ l → R a b → S a b) : l.IsChain S := by
  induction h with
  | nil => exact List.IsChain.nil
  | singleton x => exact List.isChain_singleton x
  | @cons_cons x y xs hrel htail ih =>
      refine List.IsChain.cons_cons
        (himp x y (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hrel)
        (ih fun a b ha hb hr ↦
          himp a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hr)

private lemma eq_forcingChainFrom_of_isMaximalForcingChain [DecidableEq V] {G : SimpleGraph V}
    {Z : Set V} {L : List (V × V)} (hL : G.IsForcingSeq Z L) {c : List V}
    (hc : IsMaximalForcingChain Z L c) :
    ∃ z ∈ Z, c = forcingChainFrom L z := by
  obtain ⟨hne, hchain, hhead, hlast⟩ := hc
  refine ⟨c.head hne, hhead, ?_⟩
  induction L generalizing Z c with
  | nil =>
      cases c with
      | nil => exact False.elim (hne rfl)
      | cons x xs =>
          cases xs with
          | nil => rfl
          | cons y ys =>
              have hmem : (x, y) ∈ ([] : List (V × V)) := List.IsChain.rel hchain.2
              simp at hmem
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      obtain ⟨h0, hrest⟩ := IsForcingSeq.cons_iff.mp hL
      have hnod_fst := IsForcingSeq.nodup_map_fst hL
      rw [List.map_cons, List.nodup_cons] at hnod_fst
      cases c with
      | nil => exact False.elim (hne rfl)
      | cons x xs =>
          simp only [List.head_cons] at hhead ⊢
          have hx_not_xs : ∀ a ∈ xs, a ≠ u := fun a ha hau ↦
            Set.disjoint_left.mp hL.disjoint_targets h0.1
              (hau ▸ mem_tail_isForcingChain_mem_snd hchain.2 ha)
          by_cases hxu : x = u
          · subst x
            simp only [forcingChainFrom_cons, reduceIte]
            cases xs with
            | nil =>
                exact False.elim (hlast (by simp))
            | cons y ys =>
                rcases List.mem_cons.mp (List.IsChain.rel hchain.2) with heq | hmem_rest
                · have hyv : y = v := (Prod.mk.inj heq).2
                  subst y
                  congr 1
                  have hch_rest : (v :: ys).IsChain fun a b ↦ (a, b) ∈ rest :=
                    isChain_imp_of_mem (List.IsChain.tail hchain.2) fun a b ha _ hab ↦
                      (List.mem_cons.mp hab).resolve_left fun h ↦
                        hx_not_xs a ha (Prod.mk.inj h).1
                  exact ih hrest (List.cons_ne_nil v ys) ⟨List.cons_ne_nil v ys, hch_rest⟩
                    (Set.mem_insert v Z) (fun hm ↦ hlast (List.mem_cons_of_mem _ hm))
                · exact False.elim (hnod_fst.1 (List.mem_map.mpr ⟨(u, y), hmem_rest, rfl⟩))
          · simp only [forcingChainFrom_cons, hxu, reduceIte]
            have hch_rest : (x :: xs).IsChain fun a b ↦ (a, b) ∈ rest :=
              isChain_imp_of_mem hchain.2 fun a b ha _ hab ↦
                (List.mem_cons.mp hab).resolve_left fun h ↦ by
                  have hau : a = u := (Prod.mk.inj h).1
                  rcases List.mem_cons.mp ha with rfl | hxs
                  · exact hxu hau
                  · exact hx_not_xs a hxs hau
            exact ih hrest (List.cons_ne_nil x xs) ⟨List.cons_ne_nil x xs, hch_rest⟩
              (Set.mem_insert_of_mem v hhead) (fun hm ↦ hlast (List.mem_cons_of_mem _ hm))

private lemma forcingChainFrom_eq_singleton [DecidableEq V] {L : List (V × V)} {u : V}
    (hu : u ∉ L.map Prod.fst) : forcingChainFrom L u = [u] := by
  induction L with
  | nil => rfl
  | cons q rs ihr =>
      rcases q with ⟨a, b⟩
      rw [List.map_cons, List.mem_cons, not_or] at hu
      simp [hu.1, ihr hu.2]

private lemma forcingChainFrom_disjoint [DecidableEq V] {G : SimpleGraph V} {Z : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq Z L) :
    ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
      Disjoint {x | x ∈ forcingChainFrom L z₁} {x | x ∈ forcingChainFrom L z₂} := by
  induction L generalizing Z with
  | nil => intro z₁ _ z₂ _ hne; simp [hne]
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      obtain ⟨h0, hrest⟩ := IsForcingSeq.cons_iff.mp hL
      have hdisj_r := ih hrest
      have hu_not_fst : u ∉ rest.map Prod.fst := by
        have hnod := IsForcingSeq.nodup_map_fst hL
        rw [List.map_cons, List.nodup_cons] at hnod
        exact hnod.1
      have hchain_u : forcingChainFrom rest u = [u] := forcingChainFrom_eq_singleton hu_not_fst
      intro z₁ hz₁ z₂ hz₂ hne
      by_cases h1 : z₁ = u <;> by_cases h2 : z₂ = u
      · exact False.elim (hne (h1.trans h2.symm))
      · subst z₁
        simp only [forcingChainFrom_cons, reduceIte, h2, List.mem_cons]
        refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hx1 with rfl | hxv
        · exact Set.disjoint_left.mp
            (hdisj_r x (Set.mem_insert_of_mem v hz₁) z₂ (Set.mem_insert_of_mem v hz₂) hne)
            (by simp [hchain_u]) hx2
        · have hzv : v ≠ z₂ := fun h ↦ h0.2.1 (h ▸ hz₂)
          exact Set.disjoint_left.mp
            (hdisj_r v (Set.mem_insert v Z) z₂ (Set.mem_insert_of_mem v hz₂) hzv) hxv hx2
      · subst z₂
        simp only [forcingChainFrom_cons, h1, reduceIte, List.mem_cons]
        refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hx2 with rfl | hxv
        · exact Set.disjoint_left.mp
            (hdisj_r z₁ (Set.mem_insert_of_mem v hz₁) x (Set.mem_insert_of_mem v hz₂) hne)
            hx1 (by simp [hchain_u])
        · have hzv : z₁ ≠ v := fun h ↦ h0.2.1 (h ▸ hz₁)
          exact Set.disjoint_left.mp
            (hdisj_r z₁ (Set.mem_insert_of_mem v hz₁) v (Set.mem_insert v Z) hzv) hx1 hxv
      · simp only [forcingChainFrom_cons, h1, h2, reduceIte]
        exact hdisj_r z₁ (Set.mem_insert_of_mem v hz₁) z₂ (Set.mem_insert_of_mem v hz₂) hne

/-- For any valid forcing sequence `L` from `Z`, the maximal forcing chains
`forcingChainFrom L z` (`z ∈ Z`) are pairwise vertex-disjoint, partition `Z ∪ L.map Prod.snd`, and
have terminal endpoints equal to `(Z ∪ L.map Prod.snd) \ L.map Prod.fst`. -/
theorem IsForcingSeq.forcingChainFrom_partition [DecidableEq V] {G : SimpleGraph V} {Z : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq Z L) :
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
      Disjoint {x | x ∈ forcingChainFrom L z₁} {x | x ∈ forcingChainFrom L z₂}) ∧
    (⋃ z ∈ Z, {x | x ∈ forcingChainFrom L z}) = Z ∪ {v | v ∈ L.map Prod.snd} ∧
    {w : V | ∃ z ∈ Z, ∃ hne : forcingChainFrom L z ≠ [],
        (forcingChainFrom L z).getLast hne = w} =
      (Z ∪ {v | v ∈ L.map Prod.snd}) \ {u | u ∈ L.map Prod.fst} := by
  refine ⟨forcingChainFrom_disjoint hL, ?_⟩
  induction L generalizing Z with
  | nil => refine ⟨by ext x; simp, by ext w; simp⟩
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      obtain ⟨h0, hrest⟩ := IsForcingSeq.cons_iff.mp hL
      have hdisj_r := forcingChainFrom_disjoint hrest
      obtain ⟨hunion_r, hlast_r⟩ := ih hrest
      have hu_not_fst : u ∉ rest.map Prod.fst := by
        have hnod := IsForcingSeq.nodup_map_fst hL
        rw [List.map_cons, List.nodup_cons] at hnod
        exact hnod.1
      have hchain_u : forcingChainFrom rest u = [u] := forcingChainFrom_eq_singleton hu_not_fst
      have huv_ne : u ≠ v := fun h ↦ h0.2.1 (h ▸ h0.1)
      refine ⟨?_, ?_⟩
      · ext x
        have hx_r := Set.ext_iff.mp hunion_r x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, List.map_cons,
          List.mem_cons, Set.mem_union] at hx_r ⊢
        constructor
        · rintro ⟨z, hz, hxz⟩
          by_cases hzu : z = u
          · subst hzu
            simp only [forcingChainFrom_cons, reduceIte, List.mem_cons] at hxz
            rcases hxz with rfl | hxv
            · exact Or.inl hz
            · rcases (hx_r.mp ⟨v, Or.inl rfl, hxv⟩) with (rfl | hxZ) | hxsnd
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl hxZ
              · exact Or.inr (Or.inr hxsnd)
          · simp only [forcingChainFrom_cons, hzu, reduceIte] at hxz
            rcases (hx_r.mp ⟨z, Or.inr hz, hxz⟩) with (rfl | hxZ) | hxsnd
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hxZ
            · exact Or.inr (Or.inr hxsnd)
        · intro hx_rhs
          have hx_lhs : (x = v ∨ x ∈ Z) ∨ x ∈ rest.map Prod.snd := by
            rcases hx_rhs with hxZ | (rfl | hxsnd)
            · exact Or.inl (Or.inr hxZ)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hxsnd
          obtain ⟨y, hy, hxy⟩ := hx_r.mpr hx_lhs
          rcases hy with rfl | hyZ
          · refine ⟨u, h0.1, ?_⟩
            simp [forcingChainFrom_cons, hxy]
          · by_cases hyu : y = u
            · subst y
              rw [hchain_u, List.mem_singleton] at hxy
              subst x
              exact ⟨u, hyZ, by simp [forcingChainFrom_cons]⟩
            · exact ⟨y, hyZ, by simpa [forcingChainFrom_cons, hyu] using hxy⟩
      · ext w
        have hw_all : ∀ q : V,
            (∃ y ∈ insert v Z, ∃ hne_y : forcingChainFrom rest y ≠ [],
              (forcingChainFrom rest y).getLast hne_y = q) ↔
            ((q = v ∨ q ∈ Z) ∨ q ∈ rest.map Prod.snd) ∧ q ∉ rest.map Prod.fst := by
          intro q
          have hq := Set.ext_iff.mp hlast_r q
          simpa only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff] using hq
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, List.map_cons, List.mem_cons]
        obtain ⟨hne_v, _⟩ := forcingChainFrom_ne_nil_and_head rest v
        constructor
        · rintro ⟨z, hz, hne_z, rfl⟩
          by_cases hzu : z = u
          · subst z
            have hlast_eq : (forcingChainFrom ((u, v) :: rest) u).getLast hne_z =
                (forcingChainFrom rest v).getLast hne_v := by
              simp [forcingChainFrom_cons, List.getLast_cons hne_v]
            rw [hlast_eq]
            have hmem_r := (hw_all _).mp ⟨v, Or.inl rfl, hne_v, rfl⟩
            refine ⟨?_, fun h ↦ ?_⟩
            · rcases hmem_r.1 with (h1 | h2) | h3
              · exact Or.inr (Or.inl h1)
              · exact Or.inl h2
              · exact Or.inr (Or.inr h3)
            · rcases h with h_eq_u | h_rest
              · have hu_in_v : u ∈ forcingChainFrom rest v := h_eq_u ▸ List.getLast_mem hne_v
                exact Set.disjoint_left.mp
                  (hdisj_r u (Or.inr hz) v (Or.inl rfl) huv_ne)
                  (by simp [hchain_u]) hu_in_v
              · exact hmem_r.2 h_rest
          · have hne_zr : forcingChainFrom rest z ≠ [] :=
              (forcingChainFrom_ne_nil_and_head rest z).1
            have hlast_eq : (forcingChainFrom ((u, v) :: rest) z).getLast hne_z =
                (forcingChainFrom rest z).getLast hne_zr := by simp [forcingChainFrom_cons, hzu]
            rw [hlast_eq]
            have hmem_r := (hw_all _).mp ⟨z, Or.inr hz, hne_zr, rfl⟩
            refine ⟨?_, fun h ↦ ?_⟩
            · rcases hmem_r.1 with (h1 | h2) | h3
              · exact Or.inr (Or.inl h1)
              · exact Or.inl h2
              · exact Or.inr (Or.inr h3)
            · rcases h with h_eq_u | h_rest
              · have hu_in_z : u ∈ forcingChainFrom rest z := h_eq_u ▸ List.getLast_mem hne_zr
                exact Set.disjoint_left.mp
                  (hdisj_r z (Or.inr hz) u (Or.inr h0.1) hzu)
                  hu_in_z (by simp [hchain_u])
              · exact hmem_r.2 h_rest
        · rintro ⟨hw_un, hw_nf⟩
          rw [not_or] at hw_nf
          have hw_rhs : ((w = v ∨ w ∈ Z) ∨ w ∈ rest.map Prod.snd) ∧ w ∉ rest.map Prod.fst := by
            refine ⟨?_, hw_nf.2⟩
            rcases hw_un with hwZ | (rfl | hwsnd)
            · exact Or.inl (Or.inr hwZ)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hwsnd
          obtain ⟨y, hy, hne_y, rfl⟩ := (hw_all w).mpr hw_rhs
          rcases hy with rfl | hyZ
          · refine ⟨u, h0.1, by simp, ?_⟩
            simp [forcingChainFrom_cons, List.getLast_cons hne_y]
          · by_cases hyu : y = u
            · subst y
              have h_eq : (forcingChainFrom rest u).getLast hne_y = u := by simp [hchain_u]
              exact False.elim (hw_nf.1 h_eq)
            · refine ⟨y, hyZ, by simpa [forcingChainFrom_cons, hyu] using hne_y, ?_⟩
              simp [forcingChainFrom_cons, hyu]

/-- Exact description of `PaperLib.SimpleGraph.zeroForcingReversal`: for any chronological forcing
list `L` of `Z`, the reversal consists precisely of the vertices that perform no force in `L`. -/
theorem IsChronologicalForcingList.zeroForcingReversal_eq_compl_fst {G : SimpleGraph V}
    {Z : Set V} {L : List (V × V)} (h : IsChronologicalForcingList G Z L) :
    zeroForcingReversal Z L = Set.univ \ {u | u ∈ L.map Prod.fst} := by
  classical
  have hpart := (IsForcingSeq.forcingChainFrom_partition h.1).2.2
  rw [h.2] at hpart
  rw [← hpart]
  ext w
  simp only [zeroForcingReversal_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hne, hc, rfl⟩
    obtain ⟨z, hz, rfl⟩ := eq_forcingChainFrom_of_isMaximalForcingChain h.1 hc
    exact ⟨z, hz, hne, rfl⟩
  · rintro ⟨z, hz, hne, rfl⟩
    exact ⟨forcingChainFrom L z, hne,
      IsForcingSeq.isMaximalForcingChain_forcingChainFrom h.1 hz, rfl⟩

/-- Any reversal of a zero forcing set `Z` in a finite graph has the same cardinality as `Z`. -/
theorem IsChronologicalForcingList.ncard_zeroForcingReversal [Finite V] {G : SimpleGraph V}
    {Z : Set V} {L : List (V × V)} (h : IsChronologicalForcingList G Z L) :
    (zeroForcingReversal Z L).ncard = Z.ncard := by
  classical
  rw [h.zeroForcingReversal_eq_compl_fst]
  have hf_card : ({u | u ∈ L.map Prod.fst} : Set V).ncard = L.length := by
    rw [show ({u | u ∈ L.map Prod.fst} : Set V) = ((L.map Prod.fst).toFinset : Set V) by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup (IsForcingSeq.nodup_map_fst h.1),
      List.length_map]
  have hs_card : ({v | v ∈ L.map Prod.snd} : Set V).ncard = L.length := by
    rw [show ({v | v ∈ L.map Prod.snd} : Set V) = ((L.map Prod.snd).toFinset : Set V) by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1.nodup_map_snd, List.length_map]
  have hZ_add : Z.ncard + L.length = Nat.card V := by
    rw [← hs_card, ← Set.ncard_union_eq h.1.disjoint_targets (Set.toFinite _) (Set.toFinite _),
      h.2, Set.ncard_univ]
  have hW_add : (Set.univ \ {u | u ∈ L.map Prod.fst} : Set V).ncard + L.length = Nat.card V := by
    rw [← hf_card, ← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_self, Set.univ_union, Set.ncard_univ]
  omega

/-- **Reversal Theorem (chronological list form)**: reversing `L` and swapping each forced pair
produces a valid chronological list of forces for `zeroForcingReversal Z L`. -/
theorem IsChronologicalForcingList.isChronologicalForcingList_reverse_swap {G : SimpleGraph V}
    {Z : Set V} {L : List (V × V)} (h : IsChronologicalForcingList G Z L) :
    IsChronologicalForcingList G (zeroForcingReversal Z L) (L.reverse.map Prod.swap) := by
  rw [h.zeroForcingReversal_eq_compl_fst]
  set W : Set V := Set.univ \ {u | u ∈ L.map Prod.fst}
  set L' : List (V × V) := L.reverse.map Prod.swap
  have hlen : L'.length = L.length := by simp [L']
  have hnod_fst := IsForcingSeq.nodup_map_fst h.1
  have hprefix : ∀ k ≤ L.length, forcingPrefix W L' k =
      {x : V | ∀ m < L.length - k, ∀ hmL : m < L.length, (L[m]'hmL).1 ≠ x} := by
    intro k hk
    ext x
    simp only [forcingPrefix_def, Set.mem_union, W, Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · rintro (hnot_fst | htake)
      · intro m _ hmL heq
        exact hnot_fst (List.mem_map.mpr ⟨L[m]'hmL, List.getElem_mem _, heq⟩)
      · intro m hm hmL heq
        obtain ⟨p, hp_take, hp_snd⟩ := List.mem_map.mp htake
        obtain ⟨r, hr, hp_eq⟩ := List.mem_take_iff_getElem.mp hp_take
        have hr_lt : r < k := lt_min_iff.mp hr |>.1
        have hp_swap : L'[r]'(by omega) = (L[L.length - 1 - r]'(by omega)).swap := by
          simp [L', List.getElem_reverse]
        have hx_eq : (L[L.length - 1 - r]'(by omega)).1 = x := by
          rw [← hp_snd, ← hp_eq, hp_swap, Prod.snd_swap]
        have hinj := List.nodup_iff_injective_getElem.mp hnod_fst
        have hm_eq : m = L.length - 1 - r := Fin.val_eq_of_eq <| hinj
          (a₁ := ⟨m, by simp [hmL]⟩) (a₂ := ⟨L.length - 1 - r, by simp; omega⟩)
          (by simp [heq, hx_eq])
        omega
    · intro hall
      by_cases hx_fst : x ∈ L.map Prod.fst
      · obtain ⟨m, hm_len, hget_m⟩ := List.mem_iff_getElem.mp hx_fst
        simp only [List.length_map] at hm_len
        simp only [List.getElem_map] at hget_m
        have hm_ge : L.length - k ≤ m := by
          by_contra hlt; push Not at hlt; exact hall m hlt hm_len hget_m
        refine Or.inr ?_
        set r : ℕ := L.length - 1 - m
        have hr_lt_k : r < k := by omega
        have hr_lt_len : r < L'.length := by omega
        refine List.mem_map.mpr ⟨L'[r], List.mem_take_iff_getElem.mpr
          ⟨r, lt_min hr_lt_k hr_lt_len, rfl⟩, ?_⟩
        have hsub : L.length - 1 - r = m := by omega
        simp [L', List.getElem_reverse, hsub, hget_m]
      · exact Or.inl hx_fst
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · have hkL : k < L.length := by omega
    set j : ℕ := L.length - 1 - k
    have hj : j < L.length := by omega
    have hsub_k : L.length - k = j + 1 := by omega
    have hpair : L'[k] = (L[j].2, L[j].1) := by
      simp [L', List.getElem_reverse, j, Prod.swap]
    have hstep_j := h.1 ⟨j, hj⟩
    simp only [Fin.getElem_fin] at hstep_j ⊢
    rw [hpair, hprefix k hkL.le, hsub_k]
    dsimp only
    refine ⟨?_, ?_, hstep_j.2.2.1.symm, ?_⟩
    · intro m hm hmL heq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · have hm_step := h.1 ⟨m, hmL⟩
        simp only [Fin.getElem_fin] at hm_step
        have hu_in_j : L[m].1 ∈ forcingPrefix Z L j :=
          forcingPrefix_mono Z L hlt.le hm_step.1
        exact hstep_j.2.1 (heq ▸ hu_in_j)
      · exact G.ne_of_adj hstep_j.2.2.1 heq
    · intro hall
      exact hall j (Nat.lt_succ_self j) hj rfl
    · intro x hadj_vx hx_not
      by_contra hne_xu
      apply hx_not
      intro m hm hmL heq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · have hm_step := h.1 ⟨m, hmL⟩
        simp only [Fin.getElem_fin] at hm_step
        have hvj_not_m : L[j].2 ∉ forcingPrefix Z L m := fun hmem ↦
          hstep_j.2.1 (forcingPrefix_mono Z L hlt.le hmem)
        have hvj_eq_vm : L[j].2 = L[m].2 :=
          hm_step.2.2.2 L[j].2 (heq ▸ hadj_vx.symm) hvj_not_m
        have hvm_in_j : L[m].2 ∈ forcingPrefix Z L j :=
          forcingPrefix_mono Z L (Nat.succ_le_of_lt hlt)
            (Or.inr (List.mem_map.mpr ⟨L[m], List.mem_take_iff_getElem.mpr
              ⟨m, lt_min (Nat.lt_succ_self m) (by omega), rfl⟩, rfl⟩))
        exact hstep_j.2.1 (hvj_eq_vm ▸ hvm_in_j)
      · exact hne_xu heq.symm
  · have hsnd_eq : {v | v ∈ L'.map Prod.snd} = {u | u ∈ L.map Prod.fst} := by
      ext x; simp [L']
    rw [hsnd_eq, Set.sdiff_union_self, Set.univ_union]

/-- **Reversal Theorem**: every reversal of a zero forcing set is itself a zero forcing set. -/
theorem IsChronologicalForcingList.isZeroForcingSet_zeroForcingReversal {G : SimpleGraph V}
    {Z : Set V} {L : List (V × V)} (h : IsChronologicalForcingList G Z L) :
    G.IsZeroForcingSet (zeroForcingReversal Z L) :=
  h.isChronologicalForcingList_reverse_swap.isZeroForcingSet

/-- Every reversal of a minimum zero forcing set in a finite graph is a minimum zero forcing set. -/
theorem IsChronologicalForcingList.isMinimumZeroForcingSet_zeroForcingReversal [Finite V]
    {G : SimpleGraph V} {Z : Set V} {L : List (V × V)}
    (h : IsChronologicalForcingList G Z L) (hmin : G.IsMinimumZeroForcingSet Z) :
    G.IsMinimumZeroForcingSet (zeroForcingReversal Z L) := by
  rw [isMinimumZeroForcingSet_iff_ncard_eq] at hmin ⊢
  exact ⟨h.isZeroForcingSet_zeroForcingReversal, h.ncard_zeroForcingReversal.trans hmin.2⟩

end ChainsAndReversals

/-- Concrete nontrivial example on `K₂ = (⊤ : SimpleGraph (Fin 2))`: `[(0, 1)]` is a chronological
forcing list for `{0}` whose reversal is `{1}`, which is again a zero forcing set. -/
theorem zeroForcingReversal_top_two :
    IsChronologicalForcingList (⊤ : SimpleGraph (Fin 2)) {0} [(0, 1)] ∧
      zeroForcingReversal ({0} : Set (Fin 2)) [(0, 1)] = {1} ∧
      (⊤ : SimpleGraph (Fin 2)).IsZeroForcingSet
        (zeroForcingReversal ({0} : Set (Fin 2)) [(0, 1)]) := by
  have hchr : IsChronologicalForcingList (⊤ : SimpleGraph (Fin 2)) {0} [(0, 1)] := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      refine ⟨by simp [forcingPrefix_def], by simp [forcingPrefix_def], by decide, fun w _ hw ↦ ?_⟩
      fin_cases w
      · exact False.elim (hw (by simp [forcingPrefix_def]))
      · rfl
    · ext x; fin_cases x <;> simp
  have hrev_eq : zeroForcingReversal ({0} : Set (Fin 2)) [(0, 1)] = {1} := by
    rw [hchr.zeroForcingReversal_eq_compl_fst]
    ext x; fin_cases x <;> simp
  exact ⟨hchr, hrev_eq, hchr.isZeroForcingSet_zeroForcingReversal⟩

end PaperLib.SimpleGraph
