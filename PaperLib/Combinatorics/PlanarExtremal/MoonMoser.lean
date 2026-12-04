module

public import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Nat.Log

/-!
# Moon--Moser Iterated Triangulations and Partial Stellar Triangulations

Develops cycle-length upper bounds under independent sets with clique neighborhoods and under
one-face stellar subdivision, multi-face stellar subdivision of triangular planar rotations,
partial stellar triangulations realizing prescribed non-Hamiltonian circumference caps, and the
Moon--Moser (1963) iterated triangulation family attaining circumference
$c(G) < \frac{7}{2} |V(G)|^{\log_3 2}$ together with its dual $\Omega(\ell^{\log_2 3})$ order
lower bound for $3$-vertex-connected plane triangulations avoiding cycles of length at least
$\ell$.

## Main declarations

* Independent-set and stellar-subdivision cycle-length bounds:
  `SimpleGraph.HasCycleOfLength.le_two_mul_ncard_compl_of_isIndepSet`,
  `SimpleGraph.circumference_le_two_mul_ncard_compl_of_isIndepSet`,
  `SimpleGraph.HasCycleOfLength.le_four_or_exists_induce_compl`,
  `SimpleGraph.HasCycleOfLength.le_two_mul_of_isIndepSet_clique_neighbor`,
  `SimpleGraph.circumference_le_two_mul_of_isIndepSet_clique_neighbor`,
  `SimpleGraph.HasCycleOfLength.stellarSubdivide_le_add_one`,
  `SimpleGraph.circumference_stellarSubdivide_le_add_one`.
* Multi-face stellar subdivision:
  `SimpleGraph.PlanarRotation.exists_dartList_pairwise_not_sameCycle`,
  `SimpleGraph.PlanarRotation.IsTriangularRotation.exists_multiStellarSubdivide`.
* Partial stellar triangulations:
  `SimpleGraph.exists_partial_stellar_triangulation_even`,
  `SimpleGraph.exists_partial_stellar_triangulation_odd`.
* Moon--Moser triangulations and dual order lower bound:
  `SimpleGraph.exists_moonMoser_triangulation`,
  `SimpleGraph.exists_triangulation_order_ge_rpow_no_long_cycle`.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

/-! ### 1. Cycle-Length Bounds via Independent Sets and Clique Neighborhoods -/

section CycleBounds

variable {V : Type*}

private def pathToEnd {G : SimpleGraph V} (t : V) :
    ∀ (u : V) (xs : List V),
      (∀ i (hi : i + 1 < (u :: xs).length), G.Adj (u :: xs)[i] (u :: xs)[i + 1]) →
      G.Adj ((u :: xs).getLast (List.cons_ne_nil u xs)) t →
      G.Walk u t
  | u, [], _, hlast => Walk.cons hlast .nil
  | u, v :: rest, hadj, hlast =>
      Walk.cons (hadj 0 (by simp))
        (pathToEnd t v rest
          (fun i hi ↦ hadj (i + 1) (by simpa using hi))
          (by simpa using hlast))

private lemma pathToEnd_support {G : SimpleGraph V} (t : V) :
    ∀ (u : V) (xs : List V)
      (hadj : ∀ i (hi : i + 1 < (u :: xs).length), G.Adj (u :: xs)[i] (u :: xs)[i + 1])
      (hlast : G.Adj ((u :: xs).getLast (List.cons_ne_nil u xs)) t),
      (pathToEnd t u xs hadj hlast).support = u :: xs ++ [t]
  | _, [], _, _ => rfl
  | _, v :: rest, hadj, hlast => by
      simp only [pathToEnd, List.cons_append]
      exact congrArg (List.cons _) (pathToEnd_support t v rest _ _)

private lemma pathToEnd_length {G : SimpleGraph V} (t : V) :
    ∀ (u : V) (xs : List V)
      (hadj : ∀ i (hi : i + 1 < (u :: xs).length), G.Adj (u :: xs)[i] (u :: xs)[i + 1])
      (hlast : G.Adj ((u :: xs).getLast (List.cons_ne_nil u xs)) t),
      (pathToEnd t u xs hadj hlast).length = (u :: xs).length
  | _, [], _, _ => rfl
  | _, v :: rest, hadj, hlast => by
      simp only [pathToEnd, List.length_cons]
      exact congrArg Nat.succ (pathToEnd_length t v rest _ _)

private lemma pathToEnd_edges_mem {G : SimpleGraph V} (t : V) :
    ∀ (u : V) (xs : List V)
      (hadj : ∀ i (hi : i + 1 < (u :: xs).length), G.Adj (u :: xs)[i] (u :: xs)[i + 1])
      (hlast : G.Adj ((u :: xs).getLast (List.cons_ne_nil u xs)) t) {e : Sym2 V},
      e ∈ (pathToEnd t u xs hadj hlast).edges →
        e = s((u :: xs).getLast (List.cons_ne_nil u xs), t) ∨
          ∃ (i : ℕ) (hi : i + 1 < (u :: xs).length), e = s((u :: xs)[i], (u :: xs)[i + 1])
  | u, [], _, hlast, e, he => by
      change e ∈ (Walk.cons hlast .nil).edges at he
      rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact Or.inl he
  | u, v :: rest, hadj, hlast, e, he => by
      dsimp only [pathToEnd] at he
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact Or.inr ⟨0, by simp, rfl⟩
      · rcases pathToEnd_edges_mem t v rest _ _ he' with h1 | ⟨i, hi, rfl⟩
        · exact Or.inl (by simpa using h1)
        · exact Or.inr ⟨i + 1, by simpa using hi, rfl⟩

private lemma hasCycleOfLength_of_cyclicList {G : SimpleGraph V} (L : List V)
    (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i (hi : i < L.length),
      G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    G.HasCycleOfLength L.length := by
  rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hlen
  have hab : G.Adj a b := by
    have h0 := hadj 0 (by simp)
    have hmod : (0 + 1) % (a :: b :: rest).length = 1 :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
    simpa [hmod] using h0
  have hchain : ∀ i (hi : i + 1 < (b :: rest).length),
      G.Adj (b :: rest)[i] (b :: rest)[i + 1] := by
    intro i hi
    have hi' : i + 1 < (a :: b :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
    have hmod : (i + 1 + 1) % (a :: b :: rest).length = i + 2 :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons] at hi ⊢; omega)
    have h1 := hadj (i + 1) hi'
    simp only [hmod] at h1
    exact h1
  have hlast : G.Adj ((b :: rest).getLast (List.cons_ne_nil b rest)) a := by
    have hidx : (b :: rest).length < (a :: b :: rest).length := by simp
    have hmod : ((b :: rest).length + 1) % (a :: b :: rest).length = 0 := by
      simp [List.length_cons]
    have h := hadj (b :: rest).length hidx
    rw [List.getLast_eq_getElem]
    simpa [hmod, List.length_cons] using h
  refine ⟨a, Walk.cons hab (pathToEnd a b rest hchain hlast), ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def, pathToEnd_support]
      rw [List.nodup_cons] at hnodup
      exact hnodup.2.append (List.nodup_singleton a) (List.disjoint_singleton.mpr hnodup.1)
    · intro hmem
      rw [List.nodup_cons, List.nodup_cons] at hnodup
      rcases pathToEnd_edges_mem a b rest hchain hlast hmem with h1 | ⟨i, hi, h2⟩
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, hba⟩ | ⟨_, hbl⟩
        · exact hab.ne hba.symm
        · have hgl_mem : (b :: rest).getLast (List.cons_ne_nil b rest) ∈ rest := by
            rw [List.getLast_cons hrest_ne]
            exact List.getLast_mem hrest_ne
          exact hnodup.2.1 (hbl ▸ hgl_mem)
      · have ha_mem : a ∈ s((b :: rest)[i], (b :: rest)[i + 1]) := h2 ▸ Sym2.mem_mk_left a b
        rw [Sym2.mem_iff] at ha_mem
        rcases ha_mem with hEq | hEq
        · exact hnodup.1 (hEq ▸ List.getElem_mem _)
        · exact hnodup.1 (hEq ▸ List.getElem_mem _)
  · rw [Walk.length_cons, pathToEnd_length]
    rfl

private lemma cycle_cyclic_embedding {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) :
    ∃ (f : Fin p.length → V),
      Function.Injective f ∧
      (∀ i : Fin p.length, G.Adj (f i) (f ⟨(i.1 + 1) % p.length, Nat.mod_lt _ (by
        have := hp.three_le_length; omega)⟩)) := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support, Nat.add_sub_cancel]
  let f : Fin p.length → V := fun i ↦ p.support.tail[i.1]'(hlen.symm ▸ i.2)
  have hf_eq : ∀ i : Fin p.length, f i = p.getVert (i.1 + 1) := fun i ↦ by
    have h1 : p.getVert (i.1 + 1) = p.support[i.1 + 1]'(by rw [p.length_support]; omega) :=
      p.getVert_eq_support_getElem (by omega)
    rw [h1]
    exact List.getElem_tail (l := p.support) (i := i.1) (h := hlen.symm ▸ i.2)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hij)
  · intro i
    rw [hf_eq i, hf_eq]
    by_cases hlt : i.1 + 1 < p.length
    · have hmod : (i.1 + 1) % p.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using p.adj_getVert_succ hlt
    · have heq : i.1 + 1 = p.length := by omega
      have hmod : (i.1 + 1) % p.length = 0 := by rw [heq, Nat.mod_self]
      change G.Adj (p.getVert (i.1 + 1)) (p.getVert ((i.1 + 1) % p.length + 1))
      rw [hmod, heq, p.getVert_length]
      simpa using p.adj_getVert_succ (by omega : 0 < p.length)

private lemma cycle_indepSet_split {G : SimpleGraph V} {S : Set V} (hS : G.IsIndepSet S)
    {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    let _ : DecidablePred (· ∈ S) := Classical.decPred _
    let m := p.length
    ∃ (f : Fin m → V),
      Function.Injective f ∧
      (∀ i : Fin m, G.Adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (by
        have := hp.three_le_length; omega)⟩)) ∧
      (Finset.univ.filter fun i : Fin m ↦ f i ∈ S).card ≤
        (Finset.univ.filter fun i : Fin m ↦ f i ∉ S).card ∧
      m = (Finset.univ.filter fun i : Fin m ↦ f i ∈ S).card +
        (Finset.univ.filter fun i : Fin m ↦ f i ∉ S).card := by
  classical
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hm_pos : 0 < p.length := by omega
  obtain ⟨f, hfinj, hfadj⟩ := cycle_cyclic_embedding p hp
  let next : Fin p.length → Fin p.length :=
    fun i ↦ ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hm_pos⟩
  have hnext_inj : Function.Injective next := by
    intro i j hij
    have hval : (i.1 + 1) % p.length = (j.1 + 1) % p.length := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.1 + 1 < p.length <;> by_cases hj : j.1 + 1 < p.length
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
    · have hj' : j.1 + 1 = p.length := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
    · have hi' : i.1 + 1 = p.length := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
    · omega
  let IS := Finset.univ.filter fun i : Fin p.length ↦ f i ∈ S
  let IA := Finset.univ.filter fun i : Fin p.length ↦ f i ∉ S
  have hsub : IS.image next ⊆ IA := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hiS : f i ∈ S := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hnextS ↦ ?_⟩
    have hadj := hfadj i
    exact hS hiS hnextS hadj.ne hadj
  have hle : IS.card ≤ IA.card := by
    calc IS.card = (IS.image next).card := (Finset.card_image_of_injective IS hnext_inj).symm
      _ ≤ IA.card := Finset.card_le_card hsub
  have hsum : p.length = IS.card + IA.card := by
    simpa [IS, IA, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p.length)))
        (p := fun i ↦ f i ∈ S)).symm
  exact ⟨f, hfinj, hfadj, hle, hsum⟩

/-- If `S` is an independent set of a finite simple graph `G`, then every cycle in `G` has length
at most `2 * Sᶜ.ncard`. -/
theorem HasCycleOfLength.le_two_mul_ncard_compl_of_isIndepSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) {m : ℕ} (h : G.HasCycleOfLength m) :
    m ≤ 2 * (Sᶜ).ncard := by
  classical
  obtain ⟨u, p, hp, rfl⟩ := h
  obtain ⟨f, hfinj, _, hle, hsum⟩ := cycle_indepSet_split hS p hp
  have hIA_le : (Finset.univ.filter fun i : Fin p.length ↦ f i ∉ S).card ≤ (Sᶜ).ncard := by
    set IA := Finset.univ.filter fun i : Fin p.length ↦ f i ∉ S
    have hsub : (IA.image f : Set V) ⊆ Sᶜ := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (Finset.mem_filter.mp hi).2
    calc IA.card = (IA.image f).card := (Finset.card_image_of_injective IA hfinj).symm
      _ = (IA.image f : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (Sᶜ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- If `S` is an independent set of a finite simple graph `G`, then
`G.circumference ≤ 2 * Sᶜ.ncard`. -/
theorem circumference_le_two_mul_ncard_compl_of_isIndepSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) :
    G.circumference ≤ 2 * (Sᶜ).ncard :=
  circumference_le_iff.mpr fun _ hm ↦ hm.le_two_mul_ncard_compl_of_isIndepSet hS

private lemma mod_cyclic_dist {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
  split_ifs with h
  · rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cyclic_gap_adj {m : ℕ} (hm : 3 ≤ m) {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hclique : ∀ x ∈ S, G.IsClique (G.neighborSet x))
    {f : Fin m → V} (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {i j : Fin m} (hij : i ≠ j)
    (hgap : ∀ k : Fin m, 0 < (k.1 + m - i.1) % m →
      (k.1 + m - i.1) % m < (j.1 + m - i.1) % m → f k ∈ S) :
    G.Adj (f i) (f j) := by
  let next : Fin m → Fin m := fun x ↦ ⟨(x.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hdist_pos : 0 < (j.1 + m - i.1) % m := by
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [mod_cyclic_dist i.2 j.2]
    split_ifs <;> omega
  have hd1 : ((next i).1 + m - i.1) % m = 1 := by
    rw [mod_cyclic_dist i.2 (next i).2]
    have hi := i.2
    have hni : (next i).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
      change (i.1 + 1) % m = _
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show i.1 + 1 = m by omega, Nat.mod_self]
    rw [hni]; split_ifs <;> omega
  have hd2 : ((next (next i)).1 + m - i.1) % m = 2 := by
    rw [mod_cyclic_dist i.2 (next (next i)).2]
    have hi := i.2
    have hnni : (next (next i)).1 =
        if i.1 + 2 < m then i.1 + 2 else if i.1 + 1 < m then 0 else 1 := by
      change ((i.1 + 1) % m + 1) % m = _
      split_ifs with h2 h1
      · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), Nat.mod_eq_of_lt h2]
      · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 + 1 = m by omega, Nat.mod_self]
      · rw [show i.1 + 1 = m by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < m)]
    rw [hnni]; split_ifs <;> omega
  have heq_of_dist : ∀ x y : Fin m, (x.1 + m - i.1) % m = (y.1 + m - i.1) % m → x = y := by
    intro x y hxy
    rw [mod_cyclic_dist i.2 x.2, mod_cyclic_dist i.2 y.2] at hxy
    have := i.2; have := x.2; have := y.2
    apply Fin.ext
    split_ifs at hxy <;> omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hdist_pos) with h1 | h1lt
  · have hni : next i = j := heq_of_dist (next i) j (hd1.trans h1)
    exact hni ▸ hfadj i
  · have hniS : f (next i) ∈ S := hgap (next i) (by omega) (by omega)
    rcases eq_or_lt_of_le (show 2 ≤ (j.1 + m - i.1) % m by omega) with h2 | h2lt
    · have hnni : next (next i) = j := heq_of_dist (next (next i)) j (hd2.trans h2)
      exact hclique (f (next i)) hniS (hfadj i).symm (hnni ▸ hfadj (next i)) (hfinj.ne hij)
    · have hnniS : f (next (next i)) ∈ S := hgap (next (next i)) (by omega) (by omega)
      exact (hS hniS hnniS (hfadj (next i)).ne (hfadj (next i))).elim

private lemma cycle_indepSet_clique_shorten {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hclique : ∀ x ∈ S, G.IsClique (G.neighborSet x))
    {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    ∃ nS nA : ℕ,
      nS ≤ nA ∧ p.length = nS + nA ∧ (S.Subsingleton → nS ≤ 1) ∧
        (3 ≤ nA → (G.induce Sᶜ).HasCycleOfLength nA) := by
  classical
  have h3 : 3 ≤ p.length := hp.three_le_length
  obtain ⟨f, hfinj, hfadj, hle, hsum⟩ := cycle_indepSet_split hS p hp
  set IS := Finset.univ.filter fun i : Fin p.length ↦ f i ∈ S
  set IA := Finset.univ.filter fun i : Fin p.length ↦ f i ∉ S
  refine ⟨IS.card, IA.card, hle, hsum, fun hsub ↦ ?_, fun h3A ↦ ?_⟩
  · rw [Finset.card_le_one]
    intro i hi j hj
    exact hfinj (hsub (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · let idxList : List (Fin p.length) := (List.finRange p.length).filter fun i ↦ decide (f i ∉ S)
    have hidx_nodup : idxList.Nodup := (List.nodup_finRange p.length).filter _
    have hidx_mem : ∀ i : Fin p.length, i ∈ idxList ↔ f i ∉ S := fun i ↦ by simp [idxList]
    have hidx_len : idxList.length = IA.card := by
      rw [← List.toFinset_card_of_nodup hidx_nodup]
      congr 1; ext i; simp [IA, hidx_mem]
    have hidx_sorted : idxList.Pairwise (· < ·) := (List.pairwise_lt_finRange p.length).filter _
    have hidx_lt : ∀ {r s : ℕ} (hr : r < idxList.length) (hs : s < idxList.length),
        r < s → idxList[r] < idxList[s] := fun hr hs hrs ↦
      List.pairwise_iff_getElem.mp hidx_sorted _ _ hr hs hrs
    let L : List (Sᶜ : Set V) := idxList.attach.map fun x ↦ ⟨f x.1, (hidx_mem x.1).mp x.2⟩
    have hL_len : L.length = idxList.length := by simp [L]
    have hL_nodup : L.Nodup := by
      refine (List.nodup_attach.mpr hidx_nodup).map ?_
      rintro ⟨i, _⟩ ⟨j, _⟩ heq
      exact Subtype.ext (hfinj (congrArg Subtype.val heq))
    have hL_adj : ∀ r (hr : r < L.length),
        (G.induce Sᶜ).Adj L[r] (L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
      intro r hr
      have hr' : r < idxList.length := hL_len ▸ hr
      have hr1_mod : (r + 1) % L.length < idxList.length := hL_len ▸ Nat.mod_lt _ (by omega)
      have hL_at : ∀ t (ht : t < idxList.length), (L[t]'(hL_len.symm ▸ ht)).1 = f idxList[t] :=
        fun t ht ↦ by simp [L]
      change G.Adj (L[r]'hr).1 (L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega))).1
      rw [hL_at r hr', hL_at ((r + 1) % L.length) hr1_mod]
      by_cases hlt : r + 1 < idxList.length
      · have hmod : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt (hL_len.symm ▸ hlt)
        simp only [hmod]
        have hij : idxList[r] < idxList[r + 1] := hidx_lt hr' hlt (Nat.lt_succ_self r)
        refine cyclic_gap_adj h3 hS hclique hfinj hfadj (ne_of_lt hij) fun k hk0 hkj ↦ ?_
        by_contra hk
        obtain ⟨s, hs, hks⟩ := List.getElem_of_mem ((hidx_mem k).mpr hk)
        have h1 : idxList[r].1 < k.1 ∧ k.1 < idxList[r + 1].1 := by
          rw [mod_cyclic_dist idxList[r].2 k.2] at hk0 hkj
          rw [mod_cyclic_dist idxList[r].2 idxList[r + 1].2] at hkj
          have := idxList[r].2; have := idxList[r + 1].2; have := k.2
          rw [Fin.lt_def] at hij
          split_ifs at hk0 hkj <;> omega
        by_cases hsr : s ≤ r
        · rcases eq_or_lt_of_le hsr with rfl | hlt'
          · omega
          · have := hidx_lt hs hr' hlt'; rw [hks, Fin.lt_def] at this; omega
        · rcases eq_or_lt_of_le (show r + 1 ≤ s by omega) with rfl | hlt'
          · omega
          · have := hidx_lt hlt hs hlt'; rw [hks, Fin.lt_def] at this; omega
      · have hreq : r = idxList.length - 1 := by omega
        have hmod : (r + 1) % L.length = 0 := by
          rw [hL_len, hreq, Nat.sub_add_cancel (by omega : 1 ≤ idxList.length), Nat.mod_self]
        have h0 : 0 < idxList.length := by omega
        have hij : idxList[0] < idxList[idxList.length - 1] := hidx_lt h0 (by omega) (by omega)
        have hgoal : G.Adj (f idxList[idxList.length - 1]) (f idxList[0]) := by
          refine cyclic_gap_adj h3 hS hclique hfinj hfadj (ne_of_gt hij) fun k hk0 hkj ↦ ?_
          by_contra hk
          obtain ⟨s, hs, hks⟩ := List.getElem_of_mem ((hidx_mem k).mpr hk)
          have h1 : idxList[idxList.length - 1].1 < k.1 ∨ k.1 < idxList[0].1 := by
            rw [mod_cyclic_dist idxList[idxList.length - 1].2 k.2] at hk0 hkj
            rw [mod_cyclic_dist idxList[idxList.length - 1].2 idxList[0].2] at hkj
            have := idxList[0].2; have := idxList[idxList.length - 1].2; have := k.2
            rw [Fin.lt_def] at hij
            split_ifs at hk0 hkj <;> omega
          rcases h1 with hhi | hlo
          · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hs) with rfl | hlt'
            · omega
            · have := hidx_lt hs (by omega) hlt'; rw [hks, Fin.lt_def] at this; omega
          · rcases Nat.eq_zero_or_pos s with rfl | hpos
            · omega
            · have := hidx_lt h0 hs hpos; rw [hks, Fin.lt_def] at this; omega
        simp only [hmod]
        simpa only [hreq] using hgoal
    have hcyc := hasCycleOfLength_of_cyclicList L (by omega) hL_nodup hL_adj
    rwa [hL_len, hidx_len] at hcyc

/-- If `S` is an independent set in `G` whose vertices all have clique neighborhoods, then every
cycle of length `m` in `G` either satisfies `m ≤ 4` or yields a cycle of length `m₀` in
`G.induce Sᶜ` with `m ≤ 2 * m₀`. -/
theorem HasCycleOfLength.le_four_or_exists_induce_compl {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hclique : ∀ x ∈ S, G.IsClique (G.neighborSet x))
    {m : ℕ} (h : G.HasCycleOfLength m) :
    m ≤ 4 ∨ ∃ m₀ : ℕ, (G.induce Sᶜ).HasCycleOfLength m₀ ∧ m ≤ 2 * m₀ := by
  obtain ⟨u, p, hp, rfl⟩ := h
  obtain ⟨nS, nA, hle, hsum, _, hshort⟩ := cycle_indepSet_clique_shorten hS hclique p hp
  by_cases h3 : 3 ≤ nA
  · exact Or.inr ⟨nA, hshort h3, by omega⟩
  · exact Or.inl (by omega)

/-- If `S` is an independent set in `G` whose vertices all have clique neighborhoods, and every
cycle in `G.induce Sᶜ` has length at most `L` (with `2 ≤ L`), then every cycle in `G` has length
at most `2 * L`. -/
theorem HasCycleOfLength.le_two_mul_of_isIndepSet_clique_neighbor {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hclique : ∀ x ∈ S, G.IsClique (G.neighborSet x))
    {L : ℕ} (hL : 2 ≤ L) (hbound : ∀ m₀, (G.induce Sᶜ).HasCycleOfLength m₀ → m₀ ≤ L)
    {m : ℕ} (h : G.HasCycleOfLength m) : m ≤ 2 * L := by
  rcases h.le_four_or_exists_induce_compl hS hclique with h4 | ⟨m₀, hm₀, hle⟩
  · omega
  · have := hbound m₀ hm₀; omega

/-- Circumference version of `HasCycleOfLength.le_two_mul_of_isIndepSet_clique_neighbor`: on a
finite vertex type, if `S` is an independent set with clique neighborhoods and
`(G.induce Sᶜ).circumference ≤ L` (`2 ≤ L`), then `G.circumference ≤ 2 * L`. -/
theorem circumference_le_two_mul_of_isIndepSet_clique_neighbor [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) (hclique : ∀ x ∈ S, G.IsClique (G.neighborSet x))
    {L : ℕ} (hL : 2 ≤ L) (hbound : (G.induce Sᶜ).circumference ≤ L) :
    G.circumference ≤ 2 * L :=
  circumference_le_iff.mpr fun _ hm ↦
    hm.le_two_mul_of_isIndepSet_clique_neighbor hS hclique hL
      (circumference_le_iff.mp hbound)

/-- Single-vertex stellar subdivision increases the maximum cycle length by at most `1`: if
`a, b, c` form a triangle in `G` and every cycle of `G` has length at most `L` (`3 ≤ L`), then
every cycle of `stellarSubdivide G a b c` has length at most `L + 1`. -/
theorem HasCycleOfLength.stellarSubdivide_le_add_one {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {L : ℕ} (hL : 3 ≤ L) (hbound : ∀ m₀, G.HasCycleOfLength m₀ → m₀ ≤ L)
    {m : ℕ} (h : (stellarSubdivide G a b c).HasCycleOfLength m) : m ≤ L + 1 := by
  let S : Set (Option V) := {none}
  have hS : (stellarSubdivide G a b c).IsIndepSet S := fun _ hx _ hy hne ↦
    (hne (hx.trans hy.symm)).elim
  have hclique : ∀ x ∈ S, (stellarSubdivide G a b c).IsClique
      ((stellarSubdivide G a b c).neighborSet x) := by
    rintro x rfl (_ | u) hu (_ | v) hv huv
    · exact (huv rfl).elim
    · exact hu.elim
    · exact hv.elim
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact (huv rfl).elim
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact (huv rfl).elim
  obtain ⟨u, p, hp, rfl⟩ := h
  obtain ⟨nS, nA, _, hsum, hsub, hshort⟩ := cycle_indepSet_clique_shorten hS hclique p hp
  have hnS : nS ≤ 1 := hsub Set.subsingleton_singleton
  by_cases h3 : 3 ≤ nA
  · let e : (stellarSubdivide G a b c).induce Sᶜ ≃g G :=
      { toFun := fun x ↦ match x with
          | ⟨some v, _⟩ => v
          | ⟨none, hx⟩ => (hx rfl).elim
        invFun := fun v ↦ ⟨some v, by simp [S]⟩
        left_inv := by
          rintro ⟨_ | v, hv⟩
          · exact (hv rfl).elim
          · rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
          · exact (hu rfl).elim
          · exact (hu rfl).elim
          · exact (hv rfl).elim
          · rfl }
    have hnA : nA ≤ L := hbound nA (e.hasCycleOfLength_iff.mp (hshort h3))
    omega
  · omega

/-- Circumference version of `HasCycleOfLength.stellarSubdivide_le_add_one`. -/
theorem circumference_stellarSubdivide_le_add_one [Finite V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {L : ℕ} (hL : 3 ≤ L) (hbound : G.circumference ≤ L) :
    (stellarSubdivide G a b c).circumference ≤ L + 1 :=
  circumference_le_iff.mpr fun _ hm ↦
    hm.stellarSubdivide_le_add_one hab hbc hca hL (circumference_le_iff.mp hbound)

end CycleBounds

/-! ### 2. Multi-Face Stellar Subdivision -/

section MultiStellarSubdivide

variable {V W : Type*}

private lemma facePerm_ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.PlanarRotation) (e : G ≃g H) :
    (P.ofIso e).facePerm = (isoDartEquiv e).permCongr P.facePerm := by
  apply Equiv.ext; intro x; apply Dart.ext; apply Prod.ext <;> rfl

private lemma sameCycle_facePerm_ofIso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.PlanarRotation) (e : G ≃g H) (d₁ d₂ : G.Dart) :
    (P.ofIso e).facePerm.SameCycle (isoDartEquiv e d₁) (isoDartEquiv e d₂) ↔
      P.facePerm.SameCycle d₁ d₂ := by
  rw [facePerm_ofIso]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hz : (isoDartEquiv e).permCongr (P.facePerm ^ k) =
        ((isoDartEquiv e).permCongr P.facePerm) ^ k := by
      simpa only [Equiv.permCongrHom_coe] using
        map_zpow (isoDartEquiv e).permCongrHom P.facePerm k
    rw [← hz, Equiv.permCongr_apply, (isoDartEquiv e).symm_apply_apply] at hk
    exact (isoDartEquiv e).injective hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hz : (isoDartEquiv e).permCongr (P.facePerm ^ k) =
        ((isoDartEquiv e).permCongr P.facePerm) ^ k := by
      simpa only [Equiv.permCongrHom_coe] using
        map_zpow (isoDartEquiv e).permCongrHom P.facePerm k
    rw [← hz, Equiv.permCongr_apply, (isoDartEquiv e).symm_apply_apply, hk]

private lemma sameCycle_iff_mem_three {α : Type*} {σ : Perm α} {x y : α}
    (h3 : σ (σ (σ x)) = x) :
    σ.SameCycle x y ↔ y = x ∨ y = σ x ∨ y = σ (σ x) := by
  constructor
  · rintro ⟨k, rfl⟩
    have hinv : σ⁻¹ x = σ (σ x) := by
      rw [Perm.inv_def]; exact σ.symm_apply_eq.mpr h3.symm
    have hinv1 : σ⁻¹ (σ x) = x := by
      rw [Perm.inv_def]; exact σ.symm_apply_eq.mpr rfl
    have hinv2 : σ⁻¹ (σ (σ x)) = σ x := by
      rw [Perm.inv_def]; exact σ.symm_apply_eq.mpr rfl
    induction k using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + k by omega, zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with h | h | h
      · exact Or.inr (Or.inl (congrArg σ h))
      · exact Or.inr (Or.inr (congrArg σ h))
      · exact Or.inl ((congrArg σ h).trans h3)
    | pred k ih =>
      rw [show (-↑k : ℤ) - 1 = (-1) + (-↑k) by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
      rcases ih with h | h | h
      · exact Or.inr (Or.inr ((congrArg (σ⁻¹ : Perm α) h).trans hinv))
      · exact Or.inl ((congrArg (σ⁻¹ : Perm α) h).trans hinv1)
      · exact Or.inr (Or.inl ((congrArg (σ⁻¹ : Perm α) h).trans hinv2))
  · rintro (rfl | rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, rfl⟩
    · exact ⟨2, by simp [sq]⟩

private lemma stellarSubdivide_new_faces_disjoint [Finite V] {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (d₀ : G.Dart) :
    let htri := hP.facePerm_apply_three d₀
    let P' := P.stellarSubdivide d₀ htri
    let d₁ := P.facePerm d₀
    let d₂ := P.facePerm d₁
    let d₀' : (stellarSubdivide G d₀.fst d₀.snd d₁.fst).Dart := d₀.toStellarSubdivide
    let d₁' : (stellarSubdivide G d₀.fst d₀.snd d₁.fst).Dart := d₁.toStellarSubdivide
    let d₂' : (stellarSubdivide G d₀.fst d₀.snd d₁.fst).Dart := d₂.toStellarSubdivide
    (¬ P'.facePerm.SameCycle d₀' d₁') ∧
      (¬ P'.facePerm.SameCycle d₀' d₂') ∧
      (¬ P'.facePerm.SameCycle d₁' d₂') ∧
      (∀ e : G.Dart, ¬ P.facePerm.SameCycle d₀ e →
        P'.facePerm e.toStellarSubdivide = (P.facePerm e).toStellarSubdivide ∧
        ¬ P'.facePerm.SameCycle d₀' e.toStellarSubdivide ∧
        ¬ P'.facePerm.SameCycle d₁' e.toStellarSubdivide ∧
        ¬ P'.facePerm.SameCycle d₂' e.toStellarSubdivide) ∧
      (∀ e₁ e₂ : G.Dart, ¬ P.facePerm.SameCycle d₀ e₁ → ¬ P.facePerm.SameCycle d₀ e₂ →
        (P'.facePerm.SameCycle e₁.toStellarSubdivide e₂.toStellarSubdivide ↔
          P.facePerm.SameCycle e₁ e₂)) := by
  intro htri P' d₁ d₂ d₀' d₁' d₂'
  have hP' : P'.IsTriangularRotation := hP.stellarSubdivide d₀
  obtain ⟨hd₂_fst, _, _, _, hab, hca, hbc⟩ := hP.triangle_of_dart d₀
  obtain ⟨h0_none, hother⟩ := P.stellarSubdivide_facePerm_toStellarSubdivide htri
  have hd₀'_not_some : ∀ e : G.Dart, P'.facePerm.SameCycle d₀' e.toStellarSubdivide → e = d₀ := by
    intro e hsc
    rw [sameCycle_iff_mem_three (hP'.facePerm_apply_three d₀')] at hsc
    rcases hsc with he | he | he
    · apply Dart.ext; apply Prod.ext
      · exact Option.some.inj (congrArg (fun x ↦ x.fst) he)
      · exact Option.some.inj (congrArg (fun x ↦ x.snd) he)
    · exfalso
      have := congrArg (fun x ↦ x.fst) he
      rw [h0_none] at this
      exact Option.some_ne_none _ this
    · exfalso
      have hsnd : (P'.facePerm (P'.facePerm d₀')).snd = none :=
        (P'.facePerm_snd _).trans h0_none
      have := congrArg (fun x ↦ x.snd) he
      rw [hsnd] at this
      exact Option.some_ne_none _ this
  have h01 : ¬ P'.facePerm.SameCycle d₀' d₁' := fun h ↦
    hca.symm (congrArg (fun x : G.Dart ↦ x.fst) (hd₀'_not_some d₁ h))
  have h02 : ¬ P'.facePerm.SameCycle d₀' d₂' := fun h ↦
    hab.symm (hd₂_fst.symm.trans (congrArg (fun x : G.Dart ↦ x.fst) (hd₀'_not_some d₂ h)))
  have h12 : ¬ P'.facePerm.SameCycle d₁' d₂' := by
    intro hsc
    rw [sameCycle_iff_mem_three (hP'.facePerm_apply_three d₁')] at hsc
    rcases hsc with he | he | he
    · exact hbc (hd₂_fst.symm.trans (Option.some.inj (congrArg (fun x ↦ x.fst) he)))
    · have hw_fst : (P'.facePerm d₂').fst = some d₀.fst := by
        rw [he]
        exact (hP'.triangle_of_dart d₁').1.trans (congrArg Option.some (P.facePerm_snd d₀))
      have hw_snd : (P'.facePerm d₂').snd = some d₀.snd :=
        (P'.facePerm_snd d₂').trans (congrArg Option.some hd₂_fst)
      have hw_eq : P'.facePerm d₂' = d₀' := Dart.ext _ _ (Prod.ext hw_fst hw_snd)
      exact h02 (Perm.SameCycle.symm ⟨1, hw_eq⟩)
    · have hfst := congrArg (fun x ↦ x.fst) he
      have h2 := (hP'.triangle_of_dart d₁').1
      rw [h2] at hfst
      have h1 : d₂.fst = d₁.snd := Option.some.inj hfst
      rw [hd₂_fst, P.facePerm_snd d₀] at h1
      exact hab h1.symm
  have hpres : ∀ e : G.Dart, ¬ P.facePerm.SameCycle d₀ e →
      P'.facePerm e.toStellarSubdivide = (P.facePerm e).toStellarSubdivide := fun e he ↦ by
    rw [sameCycle_iff_mem_three htri] at he
    push Not at he
    exact hother e he.1 he.2.1 he.2.2
  have hpres_cyc : ∀ e : G.Dart, ¬ P.facePerm.SameCycle d₀ e →
      P'.facePerm e.toStellarSubdivide = (P.facePerm e).toStellarSubdivide ∧
      P'.facePerm (P'.facePerm e.toStellarSubdivide) =
        (P.facePerm (P.facePerm e)).toStellarSubdivide := fun e he ↦ by
    have he1 : ¬ P.facePerm.SameCycle d₀ (P.facePerm e) := fun h ↦
      he (h.trans (Perm.SameCycle.symm ⟨1, rfl⟩))
    refine ⟨hpres e he, ?_⟩
    rw [hpres e he, hpres (P.facePerm e) he1]
  have hinj : Function.Injective
      (Dart.toStellarSubdivide (G := G) (a := d₀.fst) (b := d₀.snd) (c := d₁.fst)) := by
    intro x y hxy
    apply Dart.ext; apply Prod.ext
    · exact Option.some.inj (congrArg (fun z ↦ z.fst) hxy)
    · exact Option.some.inj (congrArg (fun z ↦ z.snd) hxy)
  refine ⟨h01, h02, h12, fun e he ↦ ?_, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
  · obtain ⟨hp1, hp2⟩ := hpres_cyc e he
    have hnot_in : ∀ d : G.Dart, P.facePerm.SameCycle d₀ d →
        ¬ P'.facePerm.SameCycle d.toStellarSubdivide e.toStellarSubdivide := fun d hd hsc ↦ by
      have hsc' := hsc.symm
      rw [sameCycle_iff_mem_three (hP'.facePerm_apply_three e.toStellarSubdivide),
        hp2, hp1] at hsc'
      rcases hsc' with h | h | h
      · exact he (hinj h ▸ hd)
      · exact he (hd.trans (Perm.SameCycle.symm ⟨1, (hinj h).symm⟩))
      · exact he (hd.trans (Perm.SameCycle.symm ⟨2, by simpa [sq] using (hinj h).symm⟩))
    exact ⟨hp1, hnot_in d₀ (Perm.SameCycle.refl _ _), hnot_in d₁ ⟨1, rfl⟩,
      hnot_in d₂ ⟨2, by change P.facePerm (P.facePerm d₀) = d₂; rfl⟩⟩
  · obtain ⟨hp1, hp2⟩ := hpres_cyc e₁ he₁
    rw [sameCycle_iff_mem_three (hP'.facePerm_apply_three e₁.toStellarSubdivide),
      sameCycle_iff_mem_three (hP.facePerm_apply_three e₁), hp2, hp1]
    simp only [hinj.eq_iff]

/-- Given a finite planar rotation `P` and any `k ≤ orbitCount P.facePerm`, there exists a list
`L : List G.Dart` of length `k` whose darts lie in pairwise distinct `P.facePerm`-orbits. -/
theorem PlanarRotation.exists_dartList_pairwise_not_sameCycle [Finite V]
    {G : SimpleGraph V} (P : G.PlanarRotation) {k : ℕ} (hk : k ≤ orbitCount P.facePerm) :
    ∃ L : List G.Dart, L.length = k ∧ L.Pairwise (fun d₁ d₂ ↦ ¬ P.facePerm.SameCycle d₁ d₂) := by
  cases nonempty_fintype V
  classical
  let Q := Quotient (SameCycle.setoid P.facePerm)
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q = orbitCount P.facePerm := by
    rw [orbitCount_def, Nat.card_eq_fintype_card]
  let eqv : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let full : List G.Dart := (List.finRange (Fintype.card Q)).map fun i ↦ Quotient.out (eqv i)
  have hfull_len : full.length = orbitCount P.facePerm := by simp [full, hcard]
  have hfull_pw : full.Pairwise (fun d₁ d₂ ↦ ¬ P.facePerm.SameCycle d₁ d₂) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (Fintype.card Q)).imp ?_
    intro i j hij hsc
    have hq : eqv i = eqv j := by
      rw [← Quotient.out_eq (eqv i), ← Quotient.out_eq (eqv j)]
      exact Quotient.sound hsc
    exact hij (eqv.injective hq)
  refine ⟨full.take k, ?_, hfull_pw.sublist (List.take_sublist k full)⟩
  rw [List.length_take, hfull_len, min_eq_left hk]

private def sumFinZeroEquiv (V : Type*) : V ≃ V ⊕ Fin 0 where
  toFun := Sum.inl
  invFun
    | Sum.inl v => v
    | Sum.inr i => Fin.elim0 i
  left_inv _ := rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr i => Fin.elim0 i

private def optionSumFinEquiv (V : Type*) (n : ℕ) :
    Option (V ⊕ Fin n) ≃ V ⊕ Fin (n + 1) where
  toFun
    | none => Sum.inr 0
    | some (Sum.inl v) => Sum.inl v
    | some (Sum.inr i) => Sum.inr i.succ
  invFun
    | Sum.inl v => some (Sum.inl v)
    | Sum.inr j => Fin.cases none (fun i ↦ some (Sum.inr i)) j
  left_inv := by rintro (_ | (v | i)) <;> simp
  right_inv := by
    rintro (v | j)
    · rfl
    · refine Fin.cases ?_ ?_ j <;> simp

private lemma multiStellarSubdivide_aux [Finite V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hP : P.IsTriangularRotation) (hconn : G.Connected) (h3 : G.IsVertexConnected 3)
    (L : List G.Dart) (hL : L.Pairwise (fun d₁ d₂ ↦ ¬ P.facePerm.SameCycle d₁ d₂)) :
    ∃ (G' : SimpleGraph (V ⊕ Fin L.length)) (P' : G'.PlanarRotation) (L' : List G'.Dart),
      G'.Connected ∧
      P'.IsTriangularRotation ∧
      G'.IsVertexConnected 3 ∧
      (∀ u v : V, G'.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v) ∧
      (∀ i j : Fin L.length, ¬ G'.Adj (Sum.inr i) (Sum.inr j)) ∧
      (∀ i : Fin L.length, ∀ u : V, G'.Adj (Sum.inr i) (Sum.inl u) ↔
        u = (L.get i).fst ∨ u = (L.get i).snd ∨ u = (P.facePerm (L.get i)).fst) ∧
      L'.length = 3 * L.length ∧
      L'.Pairwise (fun d₁ d₂ ↦ ¬ P'.facePerm.SameCycle d₁ d₂) ∧
      (∀ e : G.Dart, (∀ d ∈ L, ¬ P.facePerm.SameCycle d e) →
        ∀ (hadj : G'.Adj (Sum.inl e.fst) (Sum.inl e.snd)),
          let e' : G'.Dart := ⟨(Sum.inl e.fst, Sum.inl e.snd), hadj⟩
          (P'.facePerm e').fst = Sum.inl (P.facePerm e).fst ∧
          (P'.facePerm e').snd = Sum.inl (P.facePerm e).snd ∧
          (∀ x ∈ L', ¬ P'.facePerm.SameCycle x e') ∧
          ∀ e₂ : G.Dart, (∀ d ∈ L, ¬ P.facePerm.SameCycle d e₂) →
            ∀ (hadj₂ : G'.Adj (Sum.inl e₂.fst) (Sum.inl e₂.snd)),
              P'.facePerm.SameCycle e' ⟨(Sum.inl e₂.fst, Sum.inl e₂.snd), hadj₂⟩ ↔
                P.facePerm.SameCycle e e₂) := by
  induction L with
  | nil =>
    let eqv : V ≃ V ⊕ Fin 0 := sumFinZeroEquiv V
    let G' : SimpleGraph (V ⊕ Fin 0) := G.map eqv.toEmbedding
    let hiso : G ≃g G' := Iso.map eqv G
    let P' := P.ofIso hiso
    refine ⟨G', P', [], hiso.connected_iff.mp hconn, hP.ofIso hiso,
      hiso.symm.isVertexConnected_iff.mp h3, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      rfl, List.Pairwise.nil, ?_⟩
    · intro u v
      exact hiso.map_rel_iff (a := u) (b := v)
    · intro e _ hadj
      have he_eq : (⟨(Sum.inl e.fst, Sum.inl e.snd), hadj⟩ : G'.Dart) = isoDartEquiv hiso e := by
        apply Dart.ext; apply Prod.ext <;> rfl
      refine ⟨?_, ?_, fun _ hx ↦ (List.not_mem_nil hx).elim, fun e₂ _ hadj₂ ↦ ?_⟩
      · rw [he_eq, facePerm_ofIso, Equiv.permCongr_apply, (isoDartEquiv hiso).symm_apply_apply]
        rfl
      · rw [he_eq, facePerm_ofIso, Equiv.permCongr_apply, (isoDartEquiv hiso).symm_apply_apply]
        rfl
      · have he₂_eq : (⟨(Sum.inl e₂.fst, Sum.inl e₂.snd), hadj₂⟩ : G'.Dart) =
            isoDartEquiv hiso e₂ := by
          apply Dart.ext; apply Prod.ext <;> rfl
        rw [he_eq, he₂_eq]
        exact sameCycle_facePerm_ofIso_iff P hiso e e₂
  | cons d₀ rest ih =>
    rw [List.pairwise_cons] at hL
    obtain ⟨hd₀_rest, hrest⟩ := hL
    obtain ⟨G₁, P₁, L₁, hconn₁, hP₁, h3₁, hadj_inl₁, hind₁, hadj_inr₁, hL₁_len, hL₁_pw, hunt₁⟩ :=
      ih hrest
    have hd₀_adj₁ : G₁.Adj (Sum.inl d₀.fst) (Sum.inl d₀.snd) := (hadj_inl₁ _ _).mpr d₀.adj
    let d₀₁ : G₁.Dart := ⟨(Sum.inl d₀.fst, Sum.inl d₀.snd), hd₀_adj₁⟩
    have hd₀_not : ∀ d ∈ rest, ¬ P.facePerm.SameCycle d d₀ :=
      fun d hd hsc ↦ hd₀_rest d hd hsc.symm
    obtain ⟨hd₀_fp_fst, _, hd₀_notL₁, hd₀_sc₁⟩ := hunt₁ d₀ hd₀_not hd₀_adj₁
    obtain ⟨_, _, _, _, hab₁, hca₁, hbc₁⟩ := hP₁.triangle_of_dart d₀₁
    let G₂_raw := stellarSubdivide G₁ d₀₁.fst d₀₁.snd (P₁.facePerm d₀₁).fst
    let P₂_raw := P₁.stellarSubdivide d₀₁ (hP₁.facePerm_apply_three d₀₁)
    have hP₂_raw : P₂_raw.IsTriangularRotation := hP₁.stellarSubdivide d₀₁
    have h3₂_raw : G₂_raw.IsVertexConnected 3 := h3₁.stellarSubdivide hab₁ hbc₁ hca₁.symm
    have hconn₂_raw : G₂_raw.Connected := hconn₁.stellarSubdivide _ _ _
    let d₁₁ := P₁.facePerm d₀₁
    let d₂₁ := P₁.facePerm d₁₁
    obtain ⟨h01, h02, h12, hdisj_other, hsc_other⟩ :=
      stellarSubdivide_new_faces_disjoint hP₁ d₀₁
    let eqv := optionSumFinEquiv V rest.length
    let G' : SimpleGraph (V ⊕ Fin (rest.length + 1)) := G₂_raw.map eqv.toEmbedding
    let hiso : G₂_raw ≃g G' := Iso.map eqv G₂_raw
    let P' := P₂_raw.ofIso hiso
    let liftDart : G₁.Dart → G'.Dart := fun d ↦ isoDartEquiv hiso d.toStellarSubdivide
    let L' : List G'.Dart :=
      liftDart d₀₁ :: liftDart d₁₁ :: liftDart d₂₁ :: L₁.map liftDart
    have hsc_lift : ∀ x y : G₁.Dart,
        P'.facePerm.SameCycle (liftDart x) (liftDart y) ↔
          P₂_raw.facePerm.SameCycle x.toStellarSubdivide y.toStellarSubdivide :=
      fun x y ↦ sameCycle_facePerm_ofIso_iff P₂_raw hiso _ _
    have hmap : ∀ x y : Option (V ⊕ Fin rest.length),
        G'.Adj (eqv x) (eqv y) ↔ G₂_raw.Adj x y :=
      fun x y ↦ hiso.map_rel_iff (a := x) (b := y)
    refine ⟨G', P', L', hiso.connected_iff.mp hconn₂_raw, hP₂_raw.ofIso hiso,
      hiso.symm.isVertexConnected_iff.mp h3₂_raw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      exact (hmap (some (Sum.inl u)) (some (Sum.inl v))).trans (hadj_inl₁ u v)
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · change ¬ G'.Adj (eqv none) (eqv none)
        rw [hmap]; exact stellarSubdivide_adj_none_none
      · change ¬ G'.Adj (eqv none) (eqv (some (Sum.inr j')))
        rw [hmap]
        change ¬ (Sum.inr j' = d₀₁.fst ∨ Sum.inr j' = d₀₁.snd ∨
          Sum.inr j' = (P₁.facePerm d₀₁).fst)
        rw [hd₀_fp_fst]
        simp [d₀₁]
      · change ¬ G'.Adj (eqv (some (Sum.inr i'))) (eqv none)
        rw [hmap]
        change ¬ (Sum.inr i' = d₀₁.fst ∨ Sum.inr i' = d₀₁.snd ∨
          Sum.inr i' = (P₁.facePerm d₀₁).fst)
        rw [hd₀_fp_fst]
        simp [d₀₁]
      · change ¬ G'.Adj (eqv (some (Sum.inr i'))) (eqv (some (Sum.inr j')))
        rw [hmap]
        exact hind₁ i' j'
    · intro i u
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · change G'.Adj (eqv none) (eqv (some (Sum.inl u))) ↔ _
        rw [hmap]
        change (Sum.inl u = d₀₁.fst ∨ Sum.inl u = d₀₁.snd ∨
          Sum.inl u = (P₁.facePerm d₀₁).fst) ↔ _
        rw [hd₀_fp_fst]
        simp [d₀₁]
      · change G'.Adj (eqv (some (Sum.inr i'))) (eqv (some (Sum.inl u))) ↔ _
        rw [hmap]
        exact hadj_inr₁ i' u
    · simp only [L', List.length_cons, List.length_map, hL₁_len]; omega
    · simp only [L', List.pairwise_cons, List.mem_cons, List.mem_map]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ (rfl | rfl | ⟨x, hx, rfl⟩)
        · exact (hsc_lift d₀₁ d₁₁).not.mpr h01
        · exact (hsc_lift d₀₁ d₂₁).not.mpr h02
        · exact (hsc_lift d₀₁ x).not.mpr
            (hdisj_other x (fun h ↦ hd₀_notL₁ x hx h.symm)).2.1
      · rintro _ (rfl | ⟨x, hx, rfl⟩)
        · exact (hsc_lift d₁₁ d₂₁).not.mpr h12
        · exact (hsc_lift d₁₁ x).not.mpr
            (hdisj_other x (fun h ↦ hd₀_notL₁ x hx h.symm)).2.2.1
      · rintro _ ⟨x, hx, rfl⟩
        exact (hsc_lift d₂₁ x).not.mpr
          (hdisj_other x (fun h ↦ hd₀_notL₁ x hx h.symm)).2.2.2
      · rw [List.pairwise_map]
        refine hL₁_pw.imp_of_mem fun {x y} hx hy hxy ↦ ?_
        rw [hsc_lift, hsc_other x y (fun h ↦ hd₀_notL₁ x hx h.symm)
          (fun h ↦ hd₀_notL₁ y hy h.symm)]
        exact hxy
    · intro e he hadj'
      have he_rest : ∀ d ∈ rest, ¬ P.facePerm.SameCycle d e :=
        fun d hd ↦ he d (List.mem_cons_of_mem d₀ hd)
      have he_d₀ : ¬ P.facePerm.SameCycle d₀ e := he d₀ (List.mem_cons_self ..)
      have he_adj₁ : G₁.Adj (Sum.inl e.fst) (Sum.inl e.snd) := (hadj_inl₁ _ _).mpr e.adj
      let e₁ : G₁.Dart := ⟨(Sum.inl e.fst, Sum.inl e.snd), he_adj₁⟩
      obtain ⟨he₁_fst, he₁_snd, he₁_notL₁, he₁_sc₁⟩ := hunt₁ e he_rest he_adj₁
      have he₁_not_d₀₁ : ¬ P₁.facePerm.SameCycle d₀₁ e₁ := by
        rw [hd₀_sc₁ e he_rest he_adj₁]; exact he_d₀
      obtain ⟨he_fp, he_n0, he_n1, he_n2⟩ := hdisj_other e₁ he₁_not_d₀₁
      have he'_eq : (⟨(Sum.inl e.fst, Sum.inl e.snd), hadj'⟩ : G'.Dart) = liftDart e₁ := by
        apply Dart.ext; apply Prod.ext <;> rfl
      have hfp_eq : P'.facePerm (liftDart e₁) = liftDart (P₁.facePerm e₁) := by
        change (P₂_raw.ofIso hiso).facePerm (isoDartEquiv hiso e₁.toStellarSubdivide) = _
        rw [facePerm_ofIso, Equiv.permCongr_apply, (isoDartEquiv hiso).symm_apply_apply, he_fp]
      refine ⟨?_, ?_, ?_, fun e₂ he₂ hadj₂' ↦ ?_⟩
      · rw [he'_eq, hfp_eq]
        change eqv (some (P₁.facePerm e₁).fst) = _
        rw [he₁_fst]; rfl
      · rw [he'_eq, hfp_eq]
        change eqv (some (P₁.facePerm e₁).snd) = _
        rw [he₁_snd]; rfl
      · intro x hx
        rw [he'_eq]
        simp only [L', List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | rfl | ⟨y, hy, rfl⟩
        · exact (hsc_lift d₀₁ e₁).not.mpr he_n0
        · exact (hsc_lift d₁₁ e₁).not.mpr he_n1
        · exact (hsc_lift d₂₁ e₁).not.mpr he_n2
        · rw [hsc_lift, hsc_other y e₁ (fun h ↦ hd₀_notL₁ y hy h.symm) he₁_not_d₀₁]
          exact he₁_notL₁ y hy
      · have he₂_rest : ∀ d ∈ rest, ¬ P.facePerm.SameCycle d e₂ :=
          fun d hd ↦ he₂ d (List.mem_cons_of_mem d₀ hd)
        have he₂_d₀ : ¬ P.facePerm.SameCycle d₀ e₂ := he₂ d₀ (List.mem_cons_self ..)
        have he₂_adj₁ : G₁.Adj (Sum.inl e₂.fst) (Sum.inl e₂.snd) := (hadj_inl₁ _ _).mpr e₂.adj
        let e₂₁ : G₁.Dart := ⟨(Sum.inl e₂.fst, Sum.inl e₂.snd), he₂_adj₁⟩
        have he₂₁_not_d₀₁ : ¬ P₁.facePerm.SameCycle d₀₁ e₂₁ := by
          rw [hd₀_sc₁ e₂ he₂_rest he₂_adj₁]; exact he₂_d₀
        have he₂'_eq : (⟨(Sum.inl e₂.fst, Sum.inl e₂.snd), hadj₂'⟩ : G'.Dart) = liftDart e₂₁ := by
          apply Dart.ext; apply Prod.ext <;> rfl
        rw [he'_eq, he₂'_eq, hsc_lift, hsc_other e₁ e₂₁ he₁_not_d₀₁ he₂₁_not_d₀₁,
          he₁_sc₁ e₂ he₂_rest he₂_adj₁]

/-- **Multi-face stellar subdivision**: given a finite connected $3$-vertex-connected triangular
planar rotation `(G, P)` and a list `L : List G.Dart` of darts in pairwise distinct
`P.facePerm`-orbits, subdividing all faces in `L` produces a finite connected $3$-vertex-connected
triangular planar rotation `(G', P')` on `V ⊕ Fin L.length` (hence on `Nat.card V + L.length`
vertices) where:
* the `L.length` newly added vertices `Sum.inr _` form an independent set, each adjacent precisely
  to the `3` vertices of its subdivided triangle in `G` (hence having a clique neighborhood),
* every cycle in `G'` has length at most `2 * Nat.card V`, and if every cycle in `G` has length at
  most `M` (`2 ≤ M`), then every cycle in `G'` has length at most `2 * M`,
* and `G'` carries a list `L' : List G'.Dart` of `3 * L.length` darts in pairwise distinct
  `P'.facePerm`-orbits. -/
theorem PlanarRotation.IsTriangularRotation.exists_multiStellarSubdivide [Finite V]
    {G : SimpleGraph V} {P : G.PlanarRotation} (hP : P.IsTriangularRotation)
    (hconn : G.Connected) (h3 : G.IsVertexConnected 3)
    (L : List G.Dart) (hL : L.Pairwise (fun d₁ d₂ ↦ ¬ P.facePerm.SameCycle d₁ d₂)) :
    ∃ (G' : SimpleGraph (V ⊕ Fin L.length)) (P' : G'.PlanarRotation) (L' : List G'.Dart),
      G'.Connected ∧
      P'.IsTriangularRotation ∧
      G'.IsVertexConnected 3 ∧
      (∀ u v : V, G'.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v) ∧
      G'.IsIndepSet (Set.range (Sum.inr : Fin L.length → V ⊕ Fin L.length)) ∧
      (∀ i : Fin L.length, ∀ u : V, G'.Adj (Sum.inr i) (Sum.inl u) ↔
        u = (L.get i).fst ∨ u = (L.get i).snd ∨ u = (P.facePerm (L.get i)).fst) ∧
      L'.length = 3 * L.length ∧
      L'.Pairwise (fun d₁ d₂ ↦ ¬ P'.facePerm.SameCycle d₁ d₂) ∧
      (∀ m : ℕ, G'.HasCycleOfLength m → m ≤ 2 * Nat.card V) ∧
      (∀ M : ℕ, 2 ≤ M → (∀ m, G.HasCycleOfLength m → m ≤ M) →
        ∀ m, G'.HasCycleOfLength m → m ≤ 2 * M) := by
  obtain ⟨G', P', L', hconn', hP', h3', hadj_inl, hind_raw, hadj_inr, hL'_len, hL'_pw, _⟩ :=
    multiStellarSubdivide_aux hP hconn h3 L hL
  let S : Set (V ⊕ Fin L.length) := Set.range Sum.inr
  have hS : G'.IsIndepSet S := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hind_raw i j
  have hclique : ∀ x ∈ S, G'.IsClique (G'.neighborSet x) := by
    rintro _ ⟨i, rfl⟩ (u | j) hu (v | k) hv huv
    · have hu' := (hadj_inr i u).mp hu
      have hv' := (hadj_inr i v).mp hv
      have huv' : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
      obtain ⟨_, hab, hca, hbc, _, _, _⟩ := hP.triangle_of_dart (L.get i)
      rw [hadj_inl]
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
      · exact (huv' rfl).elim
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact (huv' rfl).elim
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact (huv' rfl).elim
    · exact (hind_raw i k hv).elim
    · exact (hind_raw i j hu).elim
    · exact (hind_raw i j hu).elim
  let eCompl : G'.induce Sᶜ ≃g G :=
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl v, _⟩ => v
        | ⟨Sum.inr i, hx⟩ => (hx ⟨i, rfl⟩).elim
      invFun := fun v ↦ ⟨Sum.inl v, by rintro ⟨i, hi⟩; exact Sum.inr_ne_inl hi⟩
      left_inv := by
        rintro ⟨v | i, hx⟩
        · rfl
        · exact (hx ⟨i, rfl⟩).elim
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨u | i, hu⟩ ⟨v | j, hv⟩
        · exact (hadj_inl u v).symm
        · exact (hv ⟨j, rfl⟩).elim
        · exact (hu ⟨i, rfl⟩).elim
        · exact (hu ⟨i, rfl⟩).elim }
  have hcompl_card : (Sᶜ).ncard = Nat.card V := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr eCompl.toEquiv
  refine ⟨G', P', L', hconn', hP', h3', hadj_inl, hS, hadj_inr, hL'_len, hL'_pw, ?_, ?_⟩
  · intro m hm
    simpa [hcompl_card] using hm.le_two_mul_ncard_compl_of_isIndepSet hS
  · intro M hM hG m hm
    exact hm.le_two_mul_of_isIndepSet_clique_neighbor hS hclique hM
      (fun m₀ hm₀ ↦ hG m₀ (eCompl.hasCycleOfLength_iff.mp hm₀))

end MultiStellarSubdivide

/-! ### 3. Partial Stellar Triangulations -/

section PartialStellarTriangulations

/-- For every `t ≥ 4` and `t ≤ m ≤ 3 * t - 4`, there exists a connected $3$-vertex-connected
plane triangulation `(G, P)` on `Fin m` (`|E(G)| + 6 = 3 * m`) containing no cycle of length
strictly greater than `2 * t` (equivalently, `G.circumference ≤ 2 * t`). -/
theorem exists_partial_stellar_triangulation_even {t m : ℕ} (ht : 4 ≤ t) (hlo : t ≤ m)
    (hhi : m ≤ 3 * t - 4) :
    ∃ (G : SimpleGraph (Fin m)) (P : G.PlanarRotation),
      G.Connected ∧ P.IsTriangularRotation ∧ G.IsTopologicallyPlanar ∧
        G.edgeSet.ncard + 6 = 3 * m ∧ G.IsVertexConnected 3 ∧
        G.circumference ≤ 2 * t ∧ ∀ k : ℕ, 2 * t < k → ¬ G.HasCycleOfLength k := by
  obtain ⟨G₀, P₀, hconn₀, hP₀, _, _, h3₀_opt⟩ :=
    exists_triangulation_planarRotation (n := t) (by omega)
  have h3₀ : G₀.IsVertexConnected 3 := h3₀_opt (by omega)
  have hfaces : orbitCount P₀.facePerm + 4 = 2 * t := by
    simpa [Nat.card_fin] using hP₀.orbitCount_facePerm_add_four hconn₀ (by rw [Nat.card_fin]; omega)
  obtain ⟨L, hL_len, hL_pw⟩ :=
    P₀.exists_dartList_pairwise_not_sameCycle (k := m - t) (by omega)
  obtain ⟨G', P', _, hconn', hP', h3', _, _, _, _, _, hcyc_le, _⟩ :=
    hP₀.exists_multiStellarSubdivide hconn₀ h3₀ L hL_pw
  let eqv : Fin t ⊕ Fin L.length ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega))
  let G : SimpleGraph (Fin m) := G'.map eqv.toEmbedding
  let hiso : G' ≃g G := Iso.map eqv G'
  let P := P'.ofIso hiso
  have hP : P.IsTriangularRotation := hP'.ofIso hiso
  have hconn : G.Connected := hiso.connected_iff.mp hconn'
  have h3 : G.IsVertexConnected 3 := hiso.symm.isVertexConnected_iff.mp h3'
  have hcard3 : 3 ≤ Nat.card (Fin m) := by rw [Nat.card_fin]; omega
  have hno : ∀ k : ℕ, G.HasCycleOfLength k → k ≤ 2 * t := fun k hk ↦ by
    simpa [Nat.card_fin] using hcyc_le k (hiso.hasCycleOfLength_iff.mpr hk)
  refine ⟨G, P, hconn, hP, hP.isTopologicallyPlanar hconn hcard3,
    by simpa [Nat.card_fin] using hP.ncard_edgeSet_add_six hconn hcard3, h3,
    circumference_le_iff.mpr hno, fun k hk hcyc ↦ absurd (hno k hcyc) (by omega)⟩

/-- For every `t ≥ 4` and `t + 1 ≤ m ≤ 3 * t - 3`, there exists a connected $3$-vertex-connected
plane triangulation `(G, P)` on `Fin m` (`|E(G)| + 6 = 3 * m`) containing no cycle of length
strictly greater than `2 * t + 1` (equivalently, `G.circumference ≤ 2 * t + 1`). -/
theorem exists_partial_stellar_triangulation_odd {t m : ℕ} (ht : 4 ≤ t) (hlo : t + 1 ≤ m)
    (hhi : m ≤ 3 * t - 3) :
    ∃ (G : SimpleGraph (Fin m)) (P : G.PlanarRotation),
      G.Connected ∧ P.IsTriangularRotation ∧ G.IsTopologicallyPlanar ∧
        G.edgeSet.ncard + 6 = 3 * m ∧ G.IsVertexConnected 3 ∧
        G.circumference ≤ 2 * t + 1 ∧ ∀ k : ℕ, 2 * t + 1 < k → ¬ G.HasCycleOfLength k := by
  obtain ⟨G₁, P₁, hconn₁, hP₁, _, hedge₁, h3₁, hcirc₁, _⟩ :=
    exists_partial_stellar_triangulation_even ht (m := m - 1) (by omega) (by omega)
  have hpos : 0 < G₁.edgeSet.ncard := by omega
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite G₁.edgeSet)).mp hpos
  induction e using Sym2.ind with
  | _ u v =>
    let d₀ : G₁.Dart := ⟨(u, v), G₁.mem_edgeSet.mp he⟩
    obtain ⟨_, hab_adj, hca_adj, hbc_adj, hab, hca_rev, hbc⟩ := hP₁.triangle_of_dart d₀
    let G' := stellarSubdivide G₁ d₀.fst d₀.snd (P₁.facePerm d₀).fst
    let P' := P₁.stellarSubdivide d₀ (hP₁.facePerm_apply_three d₀)
    have hP' : P'.IsTriangularRotation := hP₁.stellarSubdivide d₀
    have h3' : G'.IsVertexConnected 3 := h3₁.stellarSubdivide hab hbc hca_rev.symm
    have hconn' : G'.Connected := hconn₁.stellarSubdivide _ _ _
    have hcirc' : G'.circumference ≤ 2 * t + 1 :=
      circumference_stellarSubdivide_le_add_one hab_adj hbc_adj hca_adj (by omega) hcirc₁
    let eqv : Option (Fin (m - 1)) ≃ Fin m :=
      (finSuccEquiv (m - 1)).symm.trans (finCongr (by omega))
    let G : SimpleGraph (Fin m) := G'.map eqv.toEmbedding
    let hiso : G' ≃g G := Iso.map eqv G'
    let P := P'.ofIso hiso
    have hP : P.IsTriangularRotation := hP'.ofIso hiso
    have hconn : G.Connected := hiso.connected_iff.mp hconn'
    have h3 : G.IsVertexConnected 3 := hiso.symm.isVertexConnected_iff.mp h3'
    have hcard3 : 3 ≤ Nat.card (Fin m) := by rw [Nat.card_fin]; omega
    have hcirc : G.circumference ≤ 2 * t + 1 := by rwa [← hiso.circumference_eq]
    refine ⟨G, P, hconn, hP, hP.isTopologicallyPlanar hconn hcard3,
      by simpa [Nat.card_fin] using hP.ncard_edgeSet_add_six hconn hcard3, h3, hcirc,
      fun k hk hcyc ↦ absurd (hcyc.le_circumference.trans hcirc) (by omega)⟩

end PartialStellarTriangulations

/-! ### 4. Moon--Moser Iterated Triangulations -/

section MoonMoserTriangulation

private lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma moonMoser_two_mul_order (k : ℕ) :
    2 * ((3 ^ (k + 1) + 5) / 2) = 3 * 3 ^ k + 5 := by
  have hodd := three_pow_mod_two (k + 1)
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  omega

private lemma moonMoser_order_step (k : ℕ) :
    (3 ^ (k + 1) + 5) / 2 + 3 ^ (k + 1) = (3 ^ (k + 2) + 5) / 2 := by
  have h1 := moonMoser_two_mul_order k
  have h2 : 2 * ((3 ^ (k + 2) + 5) / 2) = 3 * 3 ^ (k + 1) + 5 := moonMoser_two_mul_order (k + 1)
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  rw [← hpow] at h1
  omega

private lemma exists_moonMoser_iter (k : ℕ) :
    let n := (3 ^ (k + 1) + 5) / 2
    ∃ (G : SimpleGraph (Fin n)) (P : G.PlanarRotation) (L : List G.Dart),
      G.Connected ∧ P.IsTriangularRotation ∧ G.IsVertexConnected 3 ∧
        (∀ m : ℕ, G.HasCycleOfLength m → m ≤ 4 * 2 ^ k) ∧
        L.length = 3 ^ (k + 1) ∧ L.Pairwise (fun d₁ d₂ ↦ ¬ P.facePerm.SameCycle d₁ d₂) := by
  induction k with
  | zero =>
    have h3 : (completeGraph (Fin 4)).IsVertexConnected 3 :=
      isVertexConnected_three_completeGraph_fin4
    have hconn : (completeGraph (Fin 4)).Connected := h3.connected (by decide)
    have hP := isTriangularRotation_planarRotationCompleteGraphFin4
    have hfaces : orbitCount planarRotationCompleteGraphFin4.facePerm + 4 = 2 * 4 := by
      simpa [Nat.card_fin] using hP.orbitCount_facePerm_add_four hconn (by simp)
    obtain ⟨L, hL_len, hL_pw⟩ :=
      planarRotationCompleteGraphFin4.exists_dartList_pairwise_not_sameCycle (k := 3) (by omega)
    refine ⟨completeGraph (Fin 4), planarRotationCompleteGraphFin4, L, hconn, hP, h3,
      fun m hm ↦ ?_, hL_len, hL_pw⟩
    have := hm.le_circumference
    rw [circumference_completeGraph_fin4] at this
    simpa using this
  | succ k ih =>
    obtain ⟨G₀, P₀, L₀, hconn₀, hP₀, h3₀, hcyc₀, hL₀_len, hL₀_pw⟩ := ih
    obtain ⟨G', P', L', hconn', hP', h3', _, _, _, hL'_len, hL'_pw, _, hcyc_double⟩ :=
      hP₀.exists_multiStellarSubdivide hconn₀ h3₀ L₀ hL₀_pw
    have hstep := moonMoser_order_step k
    let eqv : Fin ((3 ^ (k + 1) + 5) / 2) ⊕ Fin L₀.length ≃ Fin ((3 ^ (k + 2) + 5) / 2) :=
      finSumFinEquiv.trans (finCongr (by rw [hL₀_len, hstep]))
    let G : SimpleGraph (Fin ((3 ^ (k + 2) + 5) / 2)) := G'.map eqv.toEmbedding
    let hiso : G' ≃g G := Iso.map eqv G'
    let P := P'.ofIso hiso
    let L : List G.Dart := L'.map (isoDartEquiv hiso)
    have hL_pw : L.Pairwise (fun d₁ d₂ ↦ ¬ P.facePerm.SameCycle d₁ d₂) := by
      rw [List.pairwise_map]
      exact hL'_pw.imp fun h hsc ↦ h ((sameCycle_facePerm_ofIso_iff P' hiso _ _).mp hsc)
    refine ⟨G, P, L, hiso.connected_iff.mp hconn', hP'.ofIso hiso,
      hiso.symm.isVertexConnected_iff.mp h3', fun m hm ↦ ?_, ?_, hL_pw⟩
    · have h2le : 2 ≤ 4 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
      have hle := hcyc_double (4 * 2 ^ k) h2le hcyc₀ m (hiso.hasCycleOfLength_iff.mpr hm)
      calc m ≤ 2 * (4 * 2 ^ k) := hle
        _ = 4 * 2 ^ (k + 1) := by ring
    · simp only [L, List.length_map, hL'_len, hL₀_len, pow_succ']

private lemma moonMoser_real_bound (k : ℕ) :
    ((4 * 2 ^ k : ℕ) : ℝ) <
      (7 / 2 : ℝ) * (((3 ^ (k + 1) + 5) / 2 : ℕ) : ℝ) ^ Real.logb 3 2 := by
  have hlog2 : Real.logb 2 3 < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have h87 : (8 / 7 : ℝ) < (3 / 2 : ℝ) ^ Real.logb 3 2 := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 8 / 7)
      (Real.rpow_nonneg (by norm_num) _) Real.logb_two_three_pos,
      Real.rpow_logb_three_two_rpow_logb_two_three (by norm_num)]
    calc (8 / 7 : ℝ) ^ Real.logb 2 3 < (8 / 7 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog2
      _ < 3 / 2 := by norm_num
  have h3pow_rpow : ((3 : ℝ) ^ k) ^ Real.logb 3 2 = (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  have hn_gt : (3 / 2 : ℝ) * (3 : ℝ) ^ k < (((3 ^ (k + 1) + 5) / 2 : ℕ) : ℝ) := by
    have h2nR : (2 : ℝ) * (((3 ^ (k + 1) + 5) / 2 : ℕ) : ℝ) = 3 * (3 : ℝ) ^ k + 5 := by
      exact_mod_cast moonMoser_two_mul_order k
    linarith
  have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hprod : ((3 / 2 : ℝ) * (3 : ℝ) ^ k) ^ Real.logb 3 2 =
      (3 / 2 : ℝ) ^ Real.logb 3 2 * (2 : ℝ) ^ k := by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) k), h3pow_rpow]
  have hlt1 : (4 : ℝ) * (2 : ℝ) ^ k <
      (7 / 2 : ℝ) * ((3 / 2 : ℝ) ^ Real.logb 3 2 * (2 : ℝ) ^ k) := by nlinarith
  have hlt2 : ((3 / 2 : ℝ) * (3 : ℝ) ^ k) ^ Real.logb 3 2 <
      (((3 ^ (k + 1) + 5) / 2 : ℕ) : ℝ) ^ Real.logb 3 2 :=
    Real.rpow_lt_rpow (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k)) hn_gt
      Real.logb_three_two_pos
  push_cast
  nlinarith

/-- **Moon--Moser Theorem** (1963): for every `k : ℕ` (so `m = k + 1 ≥ 1`), letting
`n = (3 ^ (k + 1) + 5) / 2`, there exists a connected $3$-vertex-connected plane triangulation
`(G, P)` on `Fin n` (`|E(G)| + 6 = 3 * n`) with no cycle of length strictly exceeding `4 * 2 ^ k`,
satisfying `G.circumference < (7 / 2) * n ^ (log_3 2)` and avoiding all cycles of length at least
`(7 / 2) * n ^ (log_3 2)`. -/
theorem exists_moonMoser_triangulation (k : ℕ) :
    let n := (3 ^ (k + 1) + 5) / 2
    ∃ (G : SimpleGraph (Fin n)) (P : G.PlanarRotation),
      G.Connected ∧ P.IsTriangularRotation ∧ G.IsTopologicallyPlanar ∧
        G.IsVertexConnected 3 ∧ G.edgeSet.ncard + 6 = 3 * n ∧
        (∀ m : ℕ, 4 * 2 ^ k < m → ¬ G.HasCycleOfLength m) ∧
        (G.circumference : ℝ) < (7 / 2 : ℝ) * (n : ℝ) ^ Real.logb 3 2 ∧
        ∀ m : ℕ, (7 / 2 : ℝ) * (n : ℝ) ^ Real.logb 3 2 ≤ (m : ℝ) → ¬ G.HasCycleOfLength m := by
  intro n
  obtain ⟨G, P, _, hconn, hP, h3, hcyc, _, _⟩ := exists_moonMoser_iter k
  have h4 : 4 ≤ n := by
    have : 3 ≤ 3 ^ (k + 1) := le_trans (by decide : 3 ≤ 3 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k + 1))
    omega
  have hcard3 : 3 ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  have hcirc_le : G.circumference ≤ 4 * 2 ^ k := circumference_le_iff.mpr hcyc
  have hbound : (G.circumference : ℝ) < (7 / 2 : ℝ) * (n : ℝ) ^ Real.logb 3 2 :=
    (Nat.cast_le.mpr hcirc_le).trans_lt (moonMoser_real_bound k)
  refine ⟨G, P, hconn, hP, hP.isTopologicallyPlanar hconn hcard3, h3,
    by simpa [Nat.card_fin] using hP.ncard_edgeSet_add_six hconn hcard3,
    fun m hm hcy ↦ absurd (hcyc m hcy) (by omega), hbound, fun m hm hcy ↦ ?_⟩
  have hmc : (m : ℝ) ≤ (G.circumference : ℝ) := Nat.cast_le.mpr hcy.le_circumference
  linarith

end MoonMoserTriangulation

/-! ### 5. Moon--Moser Dual Order Lower Bound -/

section MoonMoserCorollary

private lemma eight_rpow_logb_two_three : (8 : ℝ) ^ Real.logb 2 3 = 27 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast]
  norm_num

/-- **Moon--Moser Dual Order Lower Bound**: there exists an absolute constant `D₁ > 0`
(explicitly `D₁ = 1 / 18`) such that for every `ℓ ≥ 5`, there exists a connected
$3$-vertex-connected plane triangulation `(G, P)` on `Fin n` with `4 ≤ n`,
`D₁ * ℓ ^ (log_2 3) ≤ n`, and no cycle of length at least `ℓ`. -/
theorem exists_triangulation_order_ge_rpow_no_long_cycle :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ ℓ : ℕ, 5 ≤ ℓ →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : G.PlanarRotation),
        4 ≤ n ∧ G.Connected ∧ P.IsTriangularRotation ∧ G.IsTopologicallyPlanar ∧
          G.IsVertexConnected 3 ∧ D₁ * (ℓ : ℝ) ^ Real.logb 2 3 ≤ (n : ℝ) ∧
          ∀ m : ℕ, ℓ ≤ m → ¬ G.HasCycleOfLength m := by
  refine ⟨1 / 18, by norm_num, fun ℓ hℓ ↦ ?_⟩
  by_cases h8 : ℓ ≤ 8
  · have h3 : (completeGraph (Fin 4)).IsVertexConnected 3 :=
      isVertexConnected_three_completeGraph_fin4
    have hconn : (completeGraph (Fin 4)).Connected := h3.connected (by decide)
    have hP := isTriangularRotation_planarRotationCompleteGraphFin4
    refine ⟨4, completeGraph (Fin 4), planarRotationCompleteGraphFin4, le_rfl, hconn, hP,
      hP.isTopologicallyPlanar hconn (by simp), h3, ?_, fun m hm hcyc ↦ ?_⟩
    · have hle : (ℓ : ℝ) ^ Real.logb 2 3 ≤ (8 : ℝ) ^ Real.logb 2 3 :=
        Real.rpow_le_rpow (Nat.cast_nonneg ℓ) (by exact_mod_cast h8) Real.logb_two_three_pos.le
      rw [eight_rpow_logb_two_three] at hle
      norm_num
      linarith
    · have := hcyc.le_circumference
      rw [circumference_completeGraph_fin4] at this
      omega
  · set q := (ℓ - 1) / 4
    have hq2 : 2 ≤ q := by omega
    set k := Nat.log 2 q
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hq2)
    have hpow_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) q
    have h4lt : 4 * 2 ^ k < ℓ := by omega
    have hℓ_le : ℓ ≤ 8 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    let n := (3 ^ (k + 1) + 5) / 2
    obtain ⟨G, P, hconn, hP, hpl, h3, _, hno, _, _⟩ := exists_moonMoser_triangulation k
    have h4n : 4 ≤ n := by
      have : 9 ≤ 3 ^ (k + 1) := le_trans (by decide : 9 ≤ 3 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k + 1))
      omega
    refine ⟨n, G, P, h4n, hconn, hP, hpl, h3, ?_, fun m hm ↦ hno m (by omega)⟩
    have h2pow_rpow : ((2 : ℝ) ^ k) ^ Real.logb 2 3 = (3 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
        Real.rpow_natCast]
    have hℓ_rpow : (ℓ : ℝ) ^ Real.logb 2 3 ≤ 27 * (3 : ℝ) ^ k := by
      calc (ℓ : ℝ) ^ Real.logb 2 3
          ≤ ((8 * 2 ^ k : ℕ) : ℝ) ^ Real.logb 2 3 :=
            Real.rpow_le_rpow (Nat.cast_nonneg ℓ) (Nat.cast_le.mpr hℓ_le) Real.logb_two_three_pos.le
        _ = ((8 : ℝ) * (2 : ℝ) ^ k) ^ Real.logb 2 3 := by push_cast; rfl
        _ = (8 : ℝ) ^ Real.logb 2 3 * ((2 : ℝ) ^ k) ^ Real.logb 2 3 :=
            Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) k)
        _ = 27 * (3 : ℝ) ^ k := by rw [eight_rpow_logb_two_three, h2pow_rpow]
    have h2nR : (2 : ℝ) * (n : ℝ) = 3 * (3 : ℝ) ^ k + 5 := by
      exact_mod_cast moonMoser_two_mul_order k
    linarith

end MoonMoserCorollary

end SimpleGraph
