module

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph

import PaperLib.Combinatorics.Ramsey.DegreeLayers

/-!
# Exact Friendship–Clique Ramsey Numbers for Small Cliques $K_3$, $K_4$, and $K_5$

This module establishes the Baskoro–Broersma–Surahmat formula $R(F_\ell, K_n) = 2\ell(n - 1) + 1$
for the three small clique orders $n = 3, 4, 5$, combining Stahl's matching–clique Ramsey theorem
and the degree-layer machinery of `PaperLib.Combinatorics.Ramsey.DegreeLayers` with the
universal lower bound of `PaperLib.Combinatorics.Ramsey.FriendshipGraph`:

1. **Friendship–triangle Ramsey number** (Li–Rousseau; Gupta–Gupta–Sudan):
   $R(F_\ell, K_3) = 4\ell + 1$ for all $\ell \ge 2$, deduced from $2\ell$-regularity, a perfect
   matching between $N_G(v)$ and the $2\ell$-clique $V \setminus N_G[v]$, and a cyclic matching in
   $K_{2\ell} \setminus \ell K_2$.
2. **Friendship–$K_4$ Ramsey number** (Baskoro–Broersma–Surahmat):
   $R(F_\ell, K_4) = 6\ell + 1$ for all $\ell \ge 4$, proved via the degree layers of an
   independent $3$-set and sub-layer independent extensions ruling out $|X_{1, u}| = 2\ell - 2$
   at maximum degree $2\ell + 1$.
3. **Friendship–$K_5$ Ramsey number** (Chen–Zhang):
   $R(F_\ell, K_5) = 8\ell + 1$ for all $\ell \ge 5$, proved via the degree layers of an
   independent $4$-set, the second clique-number bound $\omega(G) \le 2\ell - 2$, layer-2 bridge
   disjointness, and the flower-lemma exclusion property across the three deficit cases
   $s \in \{0, 1, 2\}$.

## Main declarations

- `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_three_le`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_three`,
  `SimpleGraph.hasFanCliqueRamseyFormula_three`:
  exact evaluation $R(F_\ell, K_3) = 4\ell + 1$ ($\ell \ge 2$) and `HasFanCliqueRamseyFormula 3`.
- `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_four_le`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_four`,
  `SimpleGraph.hasFanCliqueRamseyFormula_four`:
  exact evaluation $R(F_\ell, K_4) = 6\ell + 1$ ($\ell \ge 4$) and `HasFanCliqueRamseyFormula 4`.
- `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_five_le`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_five`,
  `SimpleGraph.hasFanCliqueRamseyFormula_five`:
  exact evaluation $R(F_\ell, K_5) = 8\ell + 1$ ($\ell \ge 5$) and `HasFanCliqueRamseyFormula 5`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Private Auxiliary Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma cliqueUnion_two_add_edge [DecidableEq V] {S : Finset V} {a b : V} {k : ℕ}
    (ha : a ∉ S) (hb : b ∉ S) (hab : G.Adj a b)
    (hM : cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (S : Set V)) :
    cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑
      G.induce ((insert a (insert b S) : Finset V) : Set V) := by
  rw [← show (S : Set V) ∪ (({a, b} : Finset V) : Set V) = (insert a (insert b S) : Finset V) from
    by ext x; simp]
  exact cliqueUnion_two_isContained_induce_union
    (disjoint_coe.mpr (disjoint_insert_right.mpr ⟨ha, disjoint_singleton_right.mpr hb⟩)) hM
    (cliqueUnion_two_isContained_one_iff.mpr ⟨⟨a, by simp⟩, ⟨b, by simp⟩, hab⟩)

private lemma contradict_not_friendshipGraph [Fintype V] [DecidableRel G.Adj]
    {v : V} {A : Finset V} {k l : ℕ} (hF : ¬ friendshipGraph l ⊑ G)
    (hA : A ⊆ G.neighborFinset v)
    (hM : cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (A : Set V)) (hle : l ≤ k) : False :=
  hF <| friendshipGraph_isContained_iff_neighborFinset.mpr ⟨v,
    cliqueUnion_two_isContained_of_le hle
      (cliqueUnion_two_isContained_induce_mono (coe_subset.mpr hA) hM)⟩

private lemma exists_adj_of_isIndepSet_not_top_compl {U : Finset V} {w : V}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hw : w ∉ U) : ∃ u ∈ U, G.Adj w u := by
  classical
  by_contra! hno
  refine hK ((top_isContained_compl_iff_exists_isNIndepSet G _).mpr
    ⟨insert w U, fun x hx y hy hne hadj ↦ ?_, by rw [card_insert_of_notMem hw]⟩)
  rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with rfl | hyU <;>
    first | exact hne rfl | exact hno y hyU hadj | exact hno x hxU hadj.symm
          | exact hU hxU hyU hne hadj

private lemma exists_isNIndepSet_of_not_friendshipGraph [Fintype V] {l m : ℕ}
    (hF : ¬ friendshipGraph l ⊑ G)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤ Fintype.card V) :
    ∃ U : Finset V, G.IsNIndepSet m U :=
  (isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := G)
    (by simpa only [Nat.card_eq_fintype_card] using hR)).resolve_left hF

/-- Decomposes a finite set `S` of size `2 * k` closed under a fixed-point-free involution `p`
into `k` disjoint pairs `(a i, p (a i))`. -/
private lemma exists_involution_pairing {p : V → V} {k : ℕ} {S : Finset V}
    (hcard : S.card = 2 * k) (hclosed : ∀ x ∈ S, p x ∈ S)
    (hne : ∀ x ∈ S, p x ≠ x) (hinv : ∀ x ∈ S, p (p x) = x) :
    ∃ a b : Fin k → V, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧ (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧ (∀ i, b i = p (a i)) := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x, hxS⟩ := card_pos.mp (by omega : 0 < S.card)
    have hpxS : p x ∈ S := hclosed x hxS
    have hpx_ne : p x ≠ x := hne x hxS
    let S' : Finset V := (S.erase x).erase (p x)
    have hS'_sub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hS'_card : S'.card = 2 * k := by
      have h1 : (S.erase x).card + 1 = S.card := card_erase_add_one hxS
      have h2 : S'.card + 1 = (S.erase x).card :=
        card_erase_add_one (mem_erase.mpr ⟨hpx_ne, hpxS⟩)
      omega
    have hS'_closed : ∀ y ∈ S', p y ∈ S' := fun y hy ↦ by
      have hyS := hS'_sub hy
      have hy_ne_px := (mem_erase.mp hy).1
      have hy_ne_x := (mem_erase.mp (mem_erase.mp hy).2).1
      refine mem_erase.mpr ⟨fun hEq ↦ hy_ne_x ?_, mem_erase.mpr ⟨fun hEq ↦ hy_ne_px ?_,
        hclosed y hyS⟩⟩
      · calc y = p (p y) := (hinv y hyS).symm
          _ = p (p x) := congrArg p hEq
          _ = x := hinv x hxS
      · calc y = p (p y) := (hinv y hyS).symm
          _ = p x := congrArg p hEq
    obtain ⟨a', b', ha', hb', hab', ha'S, hb'S, hb'p⟩ :=
      ih hS'_card hS'_closed (fun y hy ↦ hne y (hS'_sub hy)) (fun y hy ↦ hinv y (hS'_sub hy))
    have ha'_ne_x : ∀ i, a' i ≠ x := fun i ↦ (mem_erase.mp (mem_erase.mp (ha'S i)).2).1
    have ha'_ne_px : ∀ i, a' i ≠ p x := fun i ↦ (mem_erase.mp (ha'S i)).1
    have hb'_ne_x : ∀ i, b' i ≠ x := fun i ↦ (mem_erase.mp (mem_erase.mp (hb'S i)).2).1
    have hb'_ne_px : ∀ i, b' i ≠ p x := fun i ↦ (mem_erase.mp (hb'S i)).1
    refine ⟨Fin.cases x a', Fin.cases (p x) b', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases (Fin.cases (fun _ ↦ rfl) fun j h ↦ absurd h.symm (ha'_ne_x j))
        (fun i ↦ Fin.cases (fun h ↦ absurd h (ha'_ne_x i)) fun j h ↦ congrArg Fin.succ (ha' h))
    · refine Fin.cases (Fin.cases (fun _ ↦ rfl) fun j h ↦ absurd h.symm (hb'_ne_px j))
        (fun i ↦ Fin.cases (fun h ↦ absurd h (hb'_ne_px i)) fun j h ↦ congrArg Fin.succ (hb' h))
    · refine Fin.cases (Fin.cases hpx_ne.symm fun j ↦ (hb'_ne_x j).symm)
        (fun i ↦ Fin.cases (ha'_ne_px i) (hab' i))
    · exact Fin.cases hxS fun i ↦ hS'_sub (ha'S i)
    · exact Fin.cases hpxS fun i ↦ hS'_sub (hb'S i)
    · exact Fin.cases rfl hb'p

/-- Every graph on a `2 * l`-element finset `N` (`2 ≤ l`) in which each vertex has exactly
`2 * l - 2` neighbors inside `N` (i.e., $K_{2\ell} \setminus \ell K_2$) contains an `l`-edge
matching `cliqueUnion (fun _ : Fin l ↦ 2)`. -/
private lemma cliqueUnion_two_isContained_induce_of_card_neighbor_eq [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {N : Finset V} {l : ℕ} (hl : 2 ≤ l) (hN : N.card = 2 * l)
    (hdegN : ∀ u ∈ N, (G.neighborFinset u ∩ N).card = 2 * l - 2) :
    cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (N : Set V) := by
  have huniq : ∀ u ∈ N, ((N.erase u) \ G.neighborFinset u).card = 1 := fun u hu ↦ by
    have hsub : G.neighborFinset u ∩ N ⊆ N.erase u := fun w hw ↦
      mem_erase.mpr ⟨((mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
    have hdiff : (N.erase u) \ G.neighborFinset u = (N.erase u) \ (G.neighborFinset u ∩ N) := by
      ext w
      simp only [mem_sdiff, mem_erase, mem_inter]
      tauto
    rw [hdiff, card_sdiff_of_subset hsub, hdegN u hu]
    have h1 := card_erase_add_one hu
    omega
  let p : V → V := fun u ↦
    if h : u ∈ N then (card_eq_one.mp (huniq u h)).choose else u
  have hp_eq : ∀ u (hu : u ∈ N), (N.erase u) \ G.neighborFinset u = {p u} := fun u hu ↦ by
    simpa [p, hu] using (card_eq_one.mp (huniq u hu)).choose_spec
  have hp_spec : ∀ u ∈ N, p u ∈ N ∧ p u ≠ u ∧ ¬ G.Adj u (p u) := fun u hu ↦ by
    have hmem : p u ∈ (N.erase u) \ G.neighborFinset u := by
      rw [hp_eq u hu]
      exact mem_singleton_self _
    rcases mem_sdiff.mp hmem with ⟨h1, h2⟩
    rcases mem_erase.mp h1 with ⟨hne, hN'⟩
    exact ⟨hN', hne, fun hadj ↦ h2 ((mem_neighborFinset ..).mpr hadj)⟩
  have hp_uniq : ∀ u ∈ N, ∀ w ∈ N, w ≠ u → ¬ G.Adj u w → w = p u := fun u hu w hw hne hna ↦ by
    have hmem : w ∈ (N.erase u) \ G.neighborFinset u :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hw⟩, fun h ↦ hna ((mem_neighborFinset ..).mp h)⟩
    rw [hp_eq u hu, mem_singleton] at hmem
    exact hmem
  have hp_inv : ∀ u ∈ N, p (p u) = u := fun u hu ↦
    (hp_uniq (p u) (hp_spec u hu).1 u hu (hp_spec u hu).2.1.symm
      (fun hadj ↦ (hp_spec u hu).2.2 hadj.symm)).symm
  obtain ⟨a, b, ha, hb, hab, haN, hbN, hbp⟩ :=
    exists_involution_pairing hN (fun u hu ↦ (hp_spec u hu).1)
      (fun u hu ↦ (hp_spec u hu).2.1) hp_inv
  let shift : Fin l → Fin l := fun i ↦ ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := fun i j hEq ↦ Fin.ext <| by
    have hv : (i.val + 1) % l = (j.val + 1) % l := congrArg Fin.val hEq
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi' : i.val + 1 = l <;> by_cases hj' : j.val + 1 = l
    · omega
    · rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [hj', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hshift_ne : ∀ i : Fin l, shift i ≠ i := fun i hEq ↦ by
    have hv : (i.val + 1) % l = i.val := congrArg Fin.val hEq
    have hi := i.isLt
    by_cases hi' : i.val + 1 = l
    · rw [hi', Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  refine cliqueUnion_two_isContained_iff.mpr
    ⟨fun i ↦ ⟨a i, haN i⟩, fun i ↦ ⟨b (shift i), hbN (shift i)⟩,
      fun i j h ↦ ha (congrArg Subtype.val h),
      fun i j h ↦ hshift_inj (hb (congrArg Subtype.val h)),
      fun i j h ↦ hab i (shift j) (congrArg Subtype.val h), fun i ↦ ?_⟩
  by_contra hna
  have hEq : b (shift i) = p (a i) :=
    hp_uniq (a i) (haN i) (b (shift i)) (hbN (shift i)) (hab i (shift i)).symm hna
  rw [← hbp i] at hEq
  exact hshift_ne i (hb hEq)

end Helpers

/-! ### 1. Friendship–Triangle Ramsey Number $R(F_\ell, K_3) = 4\ell + 1$ -/

section Triangle

/-- Upper bound in the friendship–triangle Ramsey theorem (Li–Rousseau; Gupta–Gupta–Sudan):
for every `l ≥ 2`, `R(F_l, K_3) ≤ 4 * l + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_three_le {l : ℕ} (hl : 2 ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 3)) ≤ 4 * l + 1 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hF, hK⟩
  classical
  have hR2 : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 2)) ≤
      2 * l * (2 - 1) + 1 := by
    rw [edgeRamseyNumber₂_friendshipGraph_top_two]
    omega
  have hdeg : ∀ x : Fin (4 * l + 1), G.degree x = 2 * l := fun x ↦ by
    have hle := degree_le_two_mul_add_sub_two_of_not_friendshipGraph (l := l) (m := 2)
      (by omega) (by decide) hF hK x
    have hge := two_mul_le_degree_of_not_friendshipGraph (l := l) (m := 2) (by decide)
      (by simp; omega) hF hK hR2 x
    omega
  let v : Fin (4 * l + 1) := ⟨0, by omega⟩
  let N : Finset (Fin (4 * l + 1)) := G.neighborFinset v
  let C : Finset (Fin (4 * l + 1)) := (univ.erase v) \ N
  have hN_card : N.card = 2 * l := by rw [card_neighborFinset_eq_degree, hdeg v]
  have hN_sub : N ⊆ univ.erase v := fun x hx ↦
    mem_erase.mpr ⟨((mem_neighborFinset ..).mp hx).ne.symm, mem_univ x⟩
  have hC_card : C.card = 2 * l := by
    have h1 := card_sdiff_of_subset hN_sub
    have h2 : (univ.erase v).card + 1 = 4 * l + 1 := by simp
    change C.card = _ at h1
    omega
  have hC_disj : Disjoint C N := disjoint_sdiff.symm
  have hC_cl : G.IsClique (C : Set (Fin (4 * l + 1))) := fun x hx y hy hne ↦ by
    by_contra hxy
    have hx_ne : x ≠ v := (mem_erase.mp (mem_sdiff.mp hx).1).1
    have hy_ne : y ≠ v := (mem_erase.mp (mem_sdiff.mp hy).1).1
    have hx_na : ¬ G.Adj v x := fun h ↦ (mem_sdiff.mp hx).2 ((mem_neighborFinset ..).mpr h)
    have hy_na : ¬ G.Adj v y := fun h ↦ (mem_sdiff.mp hy).2 ((mem_neighborFinset ..).mpr h)
    refine hK ((top_isContained_compl_iff_exists_isNIndepSet G 3).mpr ⟨{v, x, y}, ?_, ?_⟩)
    · intro a ha b hb hab hadj
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact hab rfl | exact hx_na hadj | exact hx_na hadj.symm
              | exact hy_na hadj | exact hy_na hadj.symm
              | exact hxy hadj | exact hxy hadj.symm
    · rw [card_insert_of_notMem (by simp [hx_ne.symm, hy_ne.symm]), card_pair hne]
  have hC_to_N : ∀ x ∈ C, (G.neighborFinset x ∩ N).card = 1 := fun x hx ↦ by
    have hpart : G.neighborFinset x = (G.neighborFinset x ∩ C) ∪ (G.neighborFinset x ∩ N) := by
      ext y
      simp only [mem_union, mem_inter, mem_neighborFinset]
      refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hyN : y ∈ N
      · exact Or.inr ⟨hadj, hyN⟩
      · refine Or.inl ⟨hadj, mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, mem_univ y⟩, hyN⟩⟩
        rintro rfl
        exact (mem_sdiff.mp hx).2 ((mem_neighborFinset ..).mpr hadj.symm)
    have hC_inter : G.neighborFinset x ∩ C = C.erase x := by
      ext y
      simp only [mem_inter, mem_neighborFinset, mem_erase]
      exact ⟨fun ⟨hadj, hyC⟩ ↦ ⟨hadj.ne.symm, hyC⟩,
        fun ⟨hne, hyC⟩ ↦ ⟨hC_cl hx hyC hne.symm, hyC⟩⟩
    have hcard := congrArg Finset.card hpart
    rw [card_neighborFinset_eq_degree, hdeg x,
      card_union_of_disjoint (hC_disj.mono inter_subset_right inter_subset_right),
      hC_inter] at hcard
    have hCe := card_erase_add_one hx
    omega
  have hN_to_C_le : ∀ u ∈ N, (G.neighborFinset u ∩ C).card ≤ 1 := fun u hu ↦ by
    by_contra! hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := one_lt_card.mp hgt
    rcases mem_inter.mp hx₁ with ⟨hux₁, hx₁C⟩
    rcases mem_inter.mp hx₂ with ⟨hux₂, hx₂C⟩
    have hS_card : 2 * (l - 1) ≤ (C \ {x₁, x₂}).card := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, hx₁C, hx₂C]), card_pair h12, hC_card]
      omega
    exact contradict_not_friendshipGraph (v := x₁) hF
      (by
        simp only [insert_subset_iff, mem_neighborFinset]
        exact ⟨((mem_neighborFinset ..).mp hux₁).symm, hC_cl hx₁C hx₂C h12, fun z hz ↦
          (mem_neighborFinset ..).mpr
            (hC_cl hx₁C (mem_sdiff.mp hz).1 fun h ↦ (mem_sdiff.mp hz).2 (by simp [h]))⟩)
      (cliqueUnion_two_add_edge (S := C \ {x₁, x₂}) (a := u) (b := x₂)
        (fun h ↦ Finset.disjoint_left.mp hC_disj (mem_sdiff.mp h).1 hu)
        (fun h ↦ (mem_sdiff.mp h).2 (by simp))
        ((mem_neighborFinset ..).mp hux₂)
        (cliqueUnion_two_isContained_induce_of_isClique
          (hC_cl.subset (coe_subset.mpr sdiff_subset)) hS_card))
      (by omega)
  have hsum_CN : ∑ u ∈ N, (G.neighborFinset u ∩ C).card = 2 * l := by
    calc ∑ u ∈ N, (G.neighborFinset u ∩ C).card
        = ∑ u ∈ N, ∑ x ∈ C, if G.Adj u x then 1 else 0 := sum_congr rfl fun u _ ↦ by
          rw [← card_filter, inter_comm]; congr 1; ext x; simp [mem_neighborFinset]
      _ = ∑ x ∈ C, ∑ u ∈ N, if G.Adj u x then 1 else 0 := sum_comm
      _ = ∑ x ∈ C, (G.neighborFinset x ∩ N).card := sum_congr rfl fun x _ ↦ by
          rw [← card_filter, inter_comm]; congr 1; ext u; simp [mem_neighborFinset, G.adj_comm]
      _ = ∑ _ ∈ C, 1 := sum_congr rfl fun x hx ↦ hC_to_N x hx
      _ = 2 * l := by simp [hC_card]
  have hN_to_C : ∀ u ∈ N, (G.neighborFinset u ∩ C).card = 1 := fun u hu ↦ by
    have hle := hN_to_C_le u hu
    by_contra hne1
    have h0 : (G.neighborFinset u ∩ C).card = 0 := by omega
    have hrest : ∑ w ∈ N.erase u, (G.neighborFinset w ∩ C).card ≤ (N.erase u).card := by
      simpa using sum_le_sum fun w hw ↦ hN_to_C_le w (mem_of_mem_erase hw)
    have hsplit := add_sum_erase N (fun w ↦ (G.neighborFinset w ∩ C).card) hu
    have herase := card_erase_add_one hu
    omega
  have hdegN : ∀ u ∈ N, (G.neighborFinset u ∩ N).card = 2 * l - 2 := fun u hu ↦ by
    have hpart : G.neighborFinset u =
        insert v ((G.neighborFinset u ∩ C) ∪ (G.neighborFinset u ∩ N)) := by
      ext y
      simp only [mem_insert, mem_union, mem_inter, mem_neighborFinset]
      refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
      · by_cases hyv : y = v
        · exact Or.inl hyv
        · by_cases hyN : y ∈ N
          · exact Or.inr (Or.inr ⟨hadj, hyN⟩)
          · exact Or.inr (Or.inl ⟨hadj, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyv, mem_univ y⟩, hyN⟩⟩)
      · rcases h with rfl | ⟨hadj, _⟩ | ⟨hadj, _⟩
        · exact ((mem_neighborFinset ..).mp hu).symm
        · exact hadj
        · exact hadj
    have hv_not : v ∉ (G.neighborFinset u ∩ C) ∪ (G.neighborFinset u ∩ N) := by
      simp only [mem_union, mem_inter, not_or]
      exact ⟨fun h ↦ (mem_erase.mp (mem_sdiff.mp h.2).1).1 rfl,
        fun h ↦ G.irrefl ((mem_neighborFinset ..).mp h.2)⟩
    have hcard := congrArg Finset.card hpart
    rw [card_neighborFinset_eq_degree, hdeg u, card_insert_of_notMem hv_not,
      card_union_of_disjoint (hC_disj.mono inter_subset_right inter_subset_right),
      hN_to_C u hu] at hcard
    omega
  exact contradict_not_friendshipGraph (v := v) hF Subset.rfl
    (cliqueUnion_two_isContained_induce_of_card_neighbor_eq hl hN_card hdegN) le_rfl

/-- **Friendship–triangle Ramsey number** (Li–Rousseau; Gupta–Gupta–Sudan):
for every `l ≥ 2`, `R(F_l, K_3) = 4 * l + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_three {l : ℕ} (hl : 2 ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 3)) = 4 * l + 1 := by
  refine le_antisymm (edgeRamseyNumber₂_friendshipGraph_top_three_le hl) ?_
  have hlb :=
    two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top l (by decide : 1 ≤ 3)
  omega

/-- The Baskoro–Broersma–Surahmat formula `SimpleGraph.HasFanCliqueRamseyFormula 3` holds
unconditionally. -/
theorem hasFanCliqueRamseyFormula_three : HasFanCliqueRamseyFormula 3 := by
  rw [hasFanCliqueRamseyFormula_iff]
  intro l hl
  rw [edgeRamseyNumber₂_friendshipGraph_top_three (by omega)]
  omega

end Triangle

/-! ### 2. Friendship–$K_4$ Ramsey Number $R(F_\ell, K_4) = 6\ell + 1$ -/

section CliqueFour

/-- Upper bound in the friendship–$K_4$ Ramsey theorem (Baskoro–Broersma–Surahmat):
for every `l ≥ 4`, `R(F_l, K_4) ≤ 6 * l + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_four_le {l : ℕ} (hl : 4 ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 4)) ≤ 6 * l + 1 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hF, hK⟩
  classical
  have hR3 : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 3)) ≤
      2 * l * (3 - 1) + 1 := by
    have h := edgeRamseyNumber₂_friendshipGraph_top_three_le (l := l) (by omega)
    omega
  have hdeg_le : ∀ v : Fin (6 * l + 1), G.degree v ≤ 2 * l + 1 := fun v ↦ by
    simpa using degree_le_two_mul_add_sub_two_of_not_friendshipGraph (l := l) (m := 3)
      (by omega) (by decide) hF hK v
  have hclique : G.cliqueNum ≤ 2 * l - 1 :=
    cliqueNum_le_two_mul_sub_one_of_not_friendshipGraph (l := l) (m := 3) (by decide)
      (by omega) (by simp; omega) hF hK hR3
  obtain ⟨U, hU⟩ := exists_isNIndepSet_of_not_friendshipGraph hF
    (hR3.trans (by simp; omega))
  have hU_ind : G.IsIndepSet (U : Set (Fin (6 * l + 1))) := hU.isIndepSet
  have hU_card : U.card = 3 := hU.card_eq
  have hK' : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ := by rwa [hU_card]
  have hsum_layers :
      (G.degreeLayer U 1).card + (G.degreeLayer U 2).card + (G.degreeLayer U 3).card =
        6 * l - 2 := by
    have h := sum_Icc_card_degreeLayer hU_ind hK'
    rw [hU_card, show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
    simpa [Fintype.card_fin, add_assoc] using h
  have hsum_deg :
      (G.degreeLayer U 1).card + 2 * (G.degreeLayer U 2).card + 3 * (G.degreeLayer U 3).card =
        ∑ u ∈ U, G.degree u := by
    have h := sum_Icc_mul_card_degreeLayer_eq_sum_degree hU_ind
    rw [hU_card, show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
    simpa [add_assoc] using h
  have hpair_le : ∀ u ∈ U, (G.degreeSublayer U 1 u).card + G.degree u ≤ 4 * l - 2 := by
    intro u hu
    set X₁ := G.degreeSublayer U 1 u
    have hX1_le : X₁.card ≤ 2 * l - 2 := by
      have h : X₁.card + 1 ≤ G.cliqueNum :=
        card_degreeSublayer_one_le_cliqueNum_sub_one hU_ind hK' hu
      omega
    have hdu_le : G.degree u ≤ 2 * l + 1 := hdeg_le u
    by_contra! hgt
    have hX1_eq : X₁.card = 2 * l - 2 := by omega
    have hdu_eq : G.degree u = 2 * l + 1 := by omega
    have hdu_eq' : G.degree u = 2 * l + U.card - 2 := by omega
    obtain ⟨Q, hQ⟩ := exists_isSublayerIndepExt_of_degree_eq hU_ind hK' hF hu hdu_eq'
    set R : Finset (Fin (6 * l + 1)) := G.neighborFinset u \ X₁
    have hR_card : R.card = 3 := by
      have hsub : X₁ ⊆ G.neighborFinset u := degreeSublayer_subset_neighborFinset
      rw [show R.card = (G.neighborFinset u).card - X₁.card from card_sdiff_of_subset hsub,
        card_neighborFinset_eq_degree]
      omega
    have hQ_sub : Q ⊆ R := hQ.1
    have hQ_card : Q.card = 2 := by rw [hQ.2.1, hU_card]
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (by rw [card_sdiff_of_subset hQ_sub]; omega : 0 < (R \ Q).card)
    rcases mem_sdiff.mp hq₀ with ⟨hq₀R, hq₀Q⟩
    rcases mem_sdiff.mp hq₀R with ⟨hq₀N, hq₀X1⟩
    have hq₀_noQ : ∀ q ∈ Q, ¬ G.Adj q₀ q := fun q hq hadj ↦ by
      rcases mem_sdiff.mp (hQ_sub hq) with ⟨hqN, hqX1⟩
      exact contradict_not_friendshipGraph (v := u) hF
        (by
          simp only [insert_subset_iff]
          exact ⟨hq₀N, hqN, degreeSublayer_subset_neighborFinset⟩)
        (cliqueUnion_two_add_edge hq₀X1 hqX1 hadj
          (cliqueUnion_two_isContained_induce_of_isClique
            (isClique_degreeSublayer_one hU_ind hK' hu)
            (by omega : 2 * (l - 1) ≤ X₁.card)))
        (by omega)
    have hq₀_allX1 : ∀ w ∈ X₁, G.Adj q₀ w := fun w hw ↦ by
      have hI := hQ.isNIndepSet_insert (by omega) hw
      have hq₀_not : q₀ ∉ insert w Q := by
        simp only [mem_insert, not_or]
        exact ⟨fun h ↦ hq₀X1 (h ▸ hw), hq₀Q⟩
      obtain ⟨z, hz, hq₀z⟩ := exists_adj_of_isIndepSet_not_top_compl hI.isIndepSet
        (by rwa [hI.card_eq]) hq₀_not
      rcases mem_insert.mp hz with rfl | hzQ
      · exact hq₀z
      · exact absurd hq₀z (hq₀_noQ z hzQ)
    have hcl_big : G.IsClique ((insert q₀ (insert u X₁) : Finset (Fin (6 * l + 1))) : Set _) := by
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · rcases mem_insert.mp hy' with rfl | hyX1
        · exact ((mem_neighborFinset ..).mp hq₀N).symm
        · exact hq₀_allX1 y hyX1
      · rcases mem_insert.mp hx' with rfl | hxX1
        · exact (mem_neighborFinset ..).mp hq₀N
        · exact (hq₀_allX1 x hxX1).symm
      · exact isClique_insert_degreeSublayer_one hU_ind hK' hu hx' hy' hne
    have hcard_big : (insert q₀ (insert u X₁)).card = 2 * l := by
      have huX1 : u ∉ X₁ := fun h ↦ (mem_degreeSublayer.mp h).1 hu
      have hq₀_not : q₀ ∉ insert u X₁ := by
        simp only [mem_insert, not_or]
        exact ⟨((mem_neighborFinset ..).mp hq₀N).ne.symm, hq₀X1⟩
      rw [card_insert_of_notMem hq₀_not, card_insert_of_notMem huX1, hX1_eq]
      omega
    have hle := hcl_big.card_le_cliqueNum
    omega
  have hupper : (G.degreeLayer U 1).card + ∑ u ∈ U, G.degree u ≤ 12 * l - 6 := by
    calc (G.degreeLayer U 1).card + ∑ u ∈ U, G.degree u
        = (∑ u ∈ U, (G.degreeSublayer U 1 u).card) + ∑ u ∈ U, G.degree u := by
          rw [sum_card_degreeSublayer_one]
      _ = ∑ u ∈ U, ((G.degreeSublayer U 1 u).card + G.degree u) := by rw [← sum_add_distrib]
      _ ≤ ∑ _ ∈ U, (4 * l - 2) := sum_le_sum fun u hu ↦ hpair_le u hu
      _ = 12 * l - 6 := by simp [hU_card]; omega
  omega

/-- **Friendship–$K_4$ Ramsey number** (Baskoro–Broersma–Surahmat):
for every `l ≥ 4`, `R(F_l, K_4) = 6 * l + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_four {l : ℕ} (hl : 4 ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 4)) = 6 * l + 1 := by
  refine le_antisymm (edgeRamseyNumber₂_friendshipGraph_top_four_le hl) ?_
  have hlb :=
    two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top l (by decide : 1 ≤ 4)
  omega

/-- The Baskoro–Broersma–Surahmat formula `SimpleGraph.HasFanCliqueRamseyFormula 4` holds
unconditionally. -/
theorem hasFanCliqueRamseyFormula_four : HasFanCliqueRamseyFormula 4 := by
  rw [hasFanCliqueRamseyFormula_iff]
  intro l hl
  rw [edgeRamseyNumber₂_friendshipGraph_top_four hl]
  omega

end CliqueFour

/-! ### 3. Friendship–$K_5$ Ramsey Number $R(F_\ell, K_5) = 8\ell + 1$ -/

section CliqueFive

private lemma k5_sublayerIndepExt_subset_layers {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U Q : Finset V} {u : V}
    (hU_ind : G.IsIndepSet (U : Set V)) (hU_card : U.card = 4) (hu : u ∈ U)
    (hQ : G.IsSublayerIndepExt U u Q) :
    Q ⊆ G.degreeLayer U 2 ∪ (G.degreeLayer U 3 ∪ G.degreeLayer U 4) := fun c hc ↦ by
  rcases mem_sdiff.mp (hQ.1 hc) with ⟨hcN, hcX1⟩
  have hcU : c ∉ U := fun hcU' ↦
    hU_ind hu hcU' ((mem_neighborFinset ..).mp hcN).ne ((mem_neighborFinset ..).mp hcN)
  have hge1 : 1 ≤ (G.neighborFinset c ∩ U).card :=
    card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset ..).mpr
      ((mem_neighborFinset ..).mp hcN).symm, hu⟩⟩
  have hne1 : (G.neighborFinset c ∩ U).card ≠ 1 := fun h1 ↦
    hcX1 (mem_degreeSublayer.mpr ⟨hcU, h1, (mem_neighborFinset ..).mp hcN⟩)
  have hle4 : (G.neighborFinset c ∩ U).card ≤ 4 :=
    (card_le_card inter_subset_right).trans hU_card.le
  rcases (by omega : (G.neighborFinset c ∩ U).card = 2 ∨
      (G.neighborFinset c ∩ U).card = 3 ∨ (G.neighborFinset c ∩ U).card = 4) with h2 | h3 | h4
  · exact mem_union_left _ (mem_degreeLayer.mpr ⟨hcU, h2⟩)
  · exact mem_union_right _ (mem_union_left _ (mem_degreeLayer.mpr ⟨hcU, h3⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_degreeLayer.mpr ⟨hcU, h4⟩))

private lemma k5_second_neighbor_in_U {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U Q : Finset V} {u c : V}
    (hu : u ∈ U) (hQ : G.IsSublayerIndepExt U u Q) (hc : c ∈ Q ∩ G.degreeLayer U 2) :
    ∃ w ∈ U.erase u, c ∈ G.degreeSublayer U 2 w := by
  rcases mem_inter.mp hc with ⟨hcQ, hcL2⟩
  have hu_mem : u ∈ G.neighborFinset c ∩ U :=
    mem_inter.mpr ⟨(mem_neighborFinset ..).mpr
      ((mem_neighborFinset ..).mp (mem_sdiff.mp (hQ.1 hcQ)).1).symm, hu⟩
  have hpos : 0 < ((G.neighborFinset c ∩ U).erase u).card := by
    have h1 := card_erase_add_one hu_mem
    have h2 := (mem_degreeLayer.mp hcL2).2
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  rcases mem_erase.mp hw with ⟨hwu, hwI⟩
  rcases mem_inter.mp hwI with ⟨hcw, hwU⟩
  exact ⟨w, mem_erase.mpr ⟨hwu, hwU⟩,
    mem_inter.mpr ⟨hcL2, (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hcw).symm⟩⟩

private lemma k5_exclusion_of_card_sublayer_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U Q : Finset V} {u₁ u₂ : V} {l : ℕ}
    (hl : 5 ≤ l) (hU_ind : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) (hF : ¬ friendshipGraph l ⊑ G)
    (hclique : G.cliqueNum ≤ 2 * l - 2) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (h12 : u₁ ≠ u₂)
    (hQ : G.IsSublayerIndepExt U u₁ Q) (hX1_ge5 : 5 ≤ (G.degreeSublayer U 1 u₁).card)
    (hX2_eq : (G.degreeSublayer U 1 u₂).card = 2 * l - 3) :
    Q ∩ G.degreeSublayer U 2 u₂ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
  rcases mem_inter.mp hc with ⟨hcQ, hcX22⟩
  have hcL2 : c ∈ G.degreeLayer U 2 := degreeSublayer_subset_degreeLayer hcX22
  have hcu₁ : G.Adj u₁ c := (mem_neighborFinset ..).mp (mem_sdiff.mp (hQ.1 hcQ)).1
  have hcX21 : c ∈ G.degreeSublayer U 2 u₁ :=
    mem_inter.mpr ⟨hcL2, (mem_neighborFinset ..).mpr hcu₁⟩
  obtain ⟨b, hbX2, hcb⟩ : ∃ b ∈ G.degreeSublayer U 1 u₂, ¬ G.Adj c b := by
    by_contra! hall
    have hcl_big : G.IsClique ((insert c (insert u₂ (G.degreeSublayer U 1 u₂)) :
        Finset V) : Set V) := by
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · rcases mem_insert.mp hy' with rfl | hyX
        · exact (mem_degreeSublayer.mp hcX22).2.2.symm
        · exact hall y hyX
      · rcases mem_insert.mp hx' with rfl | hxX
        · exact (mem_degreeSublayer.mp hcX22).2.2
        · exact (hall x hxX).symm
      · exact isClique_insert_degreeSublayer_one hU_ind hK hu₂ hx' hy' hne
    have hu₂_not : u₂ ∉ G.degreeSublayer U 1 u₂ := fun h ↦ (mem_degreeSublayer.mp h).1 hu₂
    have hc_not : c ∉ insert u₂ (G.degreeSublayer U 1 u₂) := by
      simp only [mem_insert, not_or]
      exact ⟨fun h ↦ (mem_degreeLayer.mp hcL2).1 (h ▸ hu₂),
        fun h ↦ Finset.disjoint_left.mp (disjoint_degreeLayer_of_ne (by decide : 2 ≠ 1))
          hcL2 (degreeSublayer_subset_degreeLayer h)⟩
    have hle := hcl_big.card_le_cliqueNum
    rw [card_insert_of_notMem hc_not, card_insert_of_notMem hu₂_not, hX2_eq] at hle
    omega
  have hab_all : ∀ a ∈ G.degreeSublayer U 1 u₁, G.Adj b a := fun a ha ↦ by
    by_contra hba
    refine not_isIndepSet_triple_bridge hU_ind hK hu₁ hu₂ h12 ha hbX2 hcX21 hcX22 ?_
    intro x hx y hy hne hadj
    have hca : ¬ G.Adj c a := hQ.not_adj_of_mem hcQ ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact hne rfl | exact hba hadj.symm | exact hba hadj
            | exact hca hadj.symm | exact hca hadj | exact hcb hadj.symm | exact hcb hadj
  have hge5 : 5 ≤ (G.neighborFinset b ∩ G.degreeSublayer U 1 u₁).card := by
    have hsub : G.degreeSublayer U 1 u₁ ⊆ G.neighborFinset b ∩ G.degreeSublayer U 1 u₁ :=
      fun a ha ↦ mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (hab_all a ha), ha⟩
    have h2 := card_le_card hsub
    omega
  have hle3 : (G.neighborFinset b ∩ G.degreeSublayer U 1 u₁).card ≤ 3 := by
    simpa using card_neighborFinset_inter_degreeSublayer_one_le (l := l) (t := 2)
      hU_ind hK hF hu₂ hu₁ h12.symm hbX2 (by decide) (by omega) (by omega)
  omega

private lemma k5_three_mul_card_le_of_disjoint_Q {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U I₀ T : Finset V} {Q : V → Finset V}
    (hT_L2 : T ⊆ G.degreeLayer U 2) (hQT : ∀ u ∈ I₀, Q u ⊆ T)
    (hQ_card : ∀ u ∈ I₀, (Q u).card = 3)
    (hQ_disj : ∀ u₁ ∈ I₀, ∀ u₂ ∈ I₀, u₁ ≠ u₂ →
      Disjoint (Q u₁ ∩ G.degreeLayer U 2) (Q u₂ ∩ G.degreeLayer U 2)) :
    3 * I₀.card ≤ T.card := by
  have hdisj : (I₀ : Set V).PairwiseDisjoint Q := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
    change Disjoint (Q u₁) (Q u₂)
    rw [(inter_eq_left.mpr ((hQT u₁ hu₁).trans hT_L2)).symm,
      (inter_eq_left.mpr ((hQT u₂ hu₂).trans hT_L2)).symm]
    exact hQ_disj u₁ hu₁ u₂ hu₂ h12
  calc 3 * I₀.card = ∑ _ ∈ I₀, 3 := by simp [mul_comm]
    _ = ∑ u ∈ I₀, (Q u).card := sum_congr rfl fun u hu ↦ (hQ_card u hu).symm
    _ = (I₀.biUnion Q).card := (card_biUnion hdisj).symm
    _ ≤ T.card := card_le_card (biUnion_subset.mpr hQT)

private lemma k5_sum_degree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {l : ℕ}
    (hU_card : U.card = 4) (hdeg_le : ∀ v : V, G.degree v ≤ 2 * l + 2) :
    ∑ u ∈ U, G.degree u ≤ 8 * l + 4 + (U.filter fun u ↦ G.degree u = 2 * l + 2).card := by
  set I₀ := U.filter fun u ↦ G.degree u = 2 * l + 2
  set k := I₀.card
  have hk_le : k ≤ 4 := (card_filter_le _ _).trans hU_card.le
  have hsplit := sum_filter_add_sum_filter_not U (fun u ↦ G.degree u = 2 * l + 2)
    (fun u ↦ G.degree u)
  change (∑ u ∈ I₀, G.degree u) + _ = _ at hsplit
  have h1 : ∑ u ∈ I₀, G.degree u = k * (2 * l + 2) := by
    calc ∑ u ∈ I₀, G.degree u
        = ∑ _ ∈ I₀, (2 * l + 2) := sum_congr rfl fun u hu ↦ (mem_filter.mp hu).2
      _ = k * (2 * l + 2) := by simp [k]
  have hcard_not : (U.filter (fun u ↦ ¬ G.degree u = 2 * l + 2)).card = 4 - k := by
    have h := card_filter_add_card_filter_not (s := U) (p := fun u ↦ G.degree u = 2 * l + 2)
    change k + _ = _ at h; omega
  have h2 : ∑ u ∈ U.filter (fun u ↦ ¬ G.degree u = 2 * l + 2), G.degree u ≤
      (4 - k) * (2 * l + 1) := by
    calc ∑ u ∈ U.filter (fun u ↦ ¬ G.degree u = 2 * l + 2), G.degree u
        ≤ ∑ _ ∈ U.filter (fun u ↦ ¬ G.degree u = 2 * l + 2), (2 * l + 1) :=
          sum_le_sum fun u hu ↦ by have := hdeg_le u; have := (mem_filter.mp hu).2; omega
      _ = (4 - k) * (2 * l + 1) := by simp [hcard_not]
  have hsub : (4 - k) * (2 * l + 1) + k * (2 * l + 1) = 4 * (2 * l + 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
  have hmul : k * (2 * l + 2) = k * (2 * l + 1) + k := by
    rw [show 2 * l + 2 = (2 * l + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

private lemma k5_subset_layer2_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U Q : Finset V} {u : V}
    (hU_ind : G.IsIndepSet (U : Set V)) (hU_card : U.card = 4) (hu : u ∈ U)
    (hQ : G.IsSublayerIndepExt U u Q)
    (hX3 : (G.degreeLayer U 3).card = 0) (hX4 : (G.degreeLayer U 4).card = 0) :
    Q ⊆ G.degreeLayer U 2 := fun c hc ↦ by
  rcases mem_union.mp (k5_sublayerIndepExt_subset_layers hU_ind hU_card hu hQ hc) with h2 | h34
  · exact h2
  · rcases mem_union.mp h34 with h3 | h4
    · exact False.elim (notMem_empty c ((card_eq_zero.mp hX3) ▸ h3))
    · exact False.elim (notMem_empty c ((card_eq_zero.mp hX4) ▸ h4))

/-- Upper bound in the friendship–$K_5$ Ramsey theorem (Chen–Zhang):
for every `l ≥ 5`, `R(F_l, K_5) ≤ 8 * l + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_five_le {l : ℕ} (hl : 5 ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 5)) ≤ 8 * l + 1 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G; by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hF, hK⟩
  classical
  have hR4 : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 4)) ≤
      2 * l * (4 - 1) + 1 := by
    have := edgeRamseyNumber₂_friendshipGraph_top_four_le (l := l) (by omega); omega
  have hdeg_le : ∀ v : Fin (8 * l + 1), G.degree v ≤ 2 * l + 2 := fun v ↦ by
    simpa using degree_le_two_mul_add_sub_two_of_not_friendshipGraph (l := l) (m := 4)
      (by omega) (by decide) hF hK v
  have hclique : G.cliqueNum ≤ 2 * l - 2 :=
    cliqueNum_le_two_mul_sub_two_of_not_friendshipGraph (l := l) (m := 4) (by decide)
      (by simp; omega) hF hK hR4 (by omega)
      (fun t ht3 ht4 ↦ by have ht : t = 3 := (by omega); subst ht; omega)
  obtain ⟨U, hU⟩ := exists_isNIndepSet_of_not_friendshipGraph hF (hR4.trans (by simp; omega))
  have hU_ind : G.IsIndepSet (U : Set (Fin (8 * l + 1))) := hU.isIndepSet
  have hU_card : U.card = 4 := hU.card_eq
  have hK' : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ := by rwa [hU_card]
  have hsum_layers :
      (G.degreeLayer U 1).card + (G.degreeLayer U 2).card +
        (G.degreeLayer U 3).card + (G.degreeLayer U 4).card = 8 * l - 3 := by
    have h := sum_Icc_card_degreeLayer hU_ind hK'
    rw [hU_card, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
    simpa [Fintype.card_fin, add_assoc] using h
  have hsum_deg :
      (G.degreeLayer U 1).card + 2 * (G.degreeLayer U 2).card +
        3 * (G.degreeLayer U 3).card + 4 * (G.degreeLayer U 4).card =
          ∑ u ∈ U, G.degree u := by
    have h := sum_Icc_mul_card_degreeLayer_eq_sum_degree hU_ind
    rw [hU_card, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
    simpa [add_assoc] using h
  have hX1_le : ∀ u ∈ U, (G.degreeSublayer U 1 u).card ≤ 2 * l - 3 := fun u hu ↦ by
    have := card_degreeSublayer_one_le_cliqueNum_sub_one hU_ind hK' hu; omega
  have hX1_total_le : (G.degreeLayer U 1).card ≤ 8 * l - 12 := by
    calc (G.degreeLayer U 1).card
        = ∑ u ∈ U, (G.degreeSublayer U 1 u).card := sum_card_degreeSublayer_one.symm
      _ ≤ ∑ _ ∈ U, (2 * l - 3) := sum_le_sum hX1_le
      _ = 8 * l - 12 := by simp [hU_card]; omega
  let I₀ : Finset (Fin (8 * l + 1)) := U.filter fun u ↦ G.degree u = 2 * l + 2
  set k := I₀.card
  set s := 8 * l - 12 - (G.degreeLayer U 1).card
  have hk_le : k ≤ 4 := (card_filter_le _ _).trans hU_card.le
  have hdeg_upper : ∑ u ∈ U, G.degree u ≤ 8 * l + 4 + k := k5_sum_degree_le hU_card hdeg_le
  have hcount : 2 + s + (G.degreeLayer U 3).card + 2 * (G.degreeLayer U 4).card ≤ k := by omega
  have hX1_ge : ∀ u ∈ U, 2 * l - 3 - s ≤ (G.degreeSublayer U 1 u).card := fun u hu ↦ by
    have hsplit := add_sum_erase U (fun v ↦ (G.degreeSublayer U 1 v).card) hu
    rw [sum_card_degreeSublayer_one] at hsplit
    have hcard_e : (U.erase u).card = 3 := by have := card_erase_add_one hu; omega
    have hrest : ∑ v ∈ U.erase u, (G.degreeSublayer U 1 v).card ≤ 6 * l - 9 := by
      calc ∑ v ∈ U.erase u, (G.degreeSublayer U 1 v).card
          ≤ ∑ _ ∈ U.erase u, (2 * l - 3) := sum_le_sum fun v hv ↦ hX1_le v (mem_of_mem_erase hv)
        _ = 6 * l - 9 := by simp [hcard_e]; omega
    omega
  have hex_Q : ∀ u ∈ I₀, ∃ Q : Finset (Fin (8 * l + 1)), G.IsSublayerIndepExt U u Q := fun u hu ↦
    exists_isSublayerIndepExt_of_degree_eq hU_ind hK' hF (mem_filter.mp hu).1
      (by have := (mem_filter.mp hu).2; omega)
  let Q : Fin (8 * l + 1) → Finset (Fin (8 * l + 1)) := fun u ↦
    if h : u ∈ I₀ then (hex_Q u h).choose else ∅
  have hQ : ∀ u ∈ I₀, G.IsSublayerIndepExt U u (Q u) := fun u hu ↦ by
    simpa [Q, hu] using (hex_Q u hu).choose_spec
  have hQ_card : ∀ u ∈ I₀, (Q u).card = 3 := fun u hu ↦ by rw [(hQ u hu).2.1, hU_card]
  have hQ_disj : ∀ u₁ ∈ I₀, ∀ u₂ ∈ I₀, u₁ ≠ u₂ →
      Disjoint (Q u₁ ∩ G.degreeLayer U 2) (Q u₂ ∩ G.degreeLayer U 2) := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
    have h1 := hX1_ge u₁ (mem_filter.mp hu₁).1; have h2 := hX1_ge u₂ (mem_filter.mp hu₂).1
    have hemp := inter_degreeLayer_two_eq_empty_of_isSublayerIndepExt hU_ind hK'
      (mem_filter.mp hu₁).1 (mem_filter.mp hu₂).1 h12 (hQ u₁ hu₁) (hQ u₂ hu₂) (by omega)
    exact Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ notMem_empty c
      (hemp ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hc₁).1, (mem_inter.mp hc₂).1⟩,
        (mem_inter.mp hc₁).2⟩)
  have hQ_no_L2 : ∀ u ∈ I₀, (∀ w ∈ U.erase u, (G.degreeSublayer U 1 w).card = 2 * l - 3) →
      3 ≤ (G.degreeLayer U 3).card + (G.degreeLayer U 4).card := fun u hu hall ↦ by
    have huU : u ∈ U := (mem_filter.mp hu).1
    have hsub : Q u ⊆ G.degreeLayer U 3 ∪ G.degreeLayer U 4 := fun c hc ↦ by
      rcases mem_union.mp (k5_sublayerIndepExt_subset_layers hU_ind hU_card huU (hQ u hu) hc) with
        hcL2 | hc34
      · obtain ⟨w, hw, hcw⟩ := k5_second_neighbor_in_U huU (hQ u hu) (mem_inter.mpr ⟨hc, hcL2⟩)
        rcases mem_erase.mp hw with ⟨hwu, hwU⟩
        have hge5 : 5 ≤ (G.degreeSublayer U 1 u).card := by have := hX1_ge u huU; omega
        have hemp := k5_exclusion_of_card_sublayer_eq hl hU_ind hK' hF hclique huU hwU hwu.symm
          (hQ u hu) hge5 (hall w hw)
        exact False.elim (notMem_empty c (hemp ▸ mem_inter.mpr ⟨hc, hcw⟩))
      · exact hc34
    calc 3 = (Q u).card := (hQ_card u hu).symm
      _ ≤ (G.degreeLayer U 3 ∪ G.degreeLayer U 4).card := card_le_card hsub
      _ = (G.degreeLayer U 3).card + (G.degreeLayer U 4).card :=
          card_union_of_disjoint (disjoint_degreeLayer_of_ne (by decide : 3 ≠ 4))
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with hs0 | hs1 | hs2
  · obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < I₀.card)
    have := hQ_no_L2 u₁ hu₁ fun w hw ↦ by
      have := hX1_le w (mem_of_mem_erase hw); have := hX1_ge w (mem_of_mem_erase hw); omega
    omega
  · obtain ⟨u₀, hu₀U, hu₀_lt⟩ : ∃ u₀ ∈ U, (G.degreeSublayer U 1 u₀).card < 2 * l - 3 := by
      by_contra! hall
      have : (G.degreeLayer U 1).card = 8 * l - 12 := by
        calc (G.degreeLayer U 1).card
            = ∑ u ∈ U, (G.degreeSublayer U 1 u).card := sum_card_degreeSublayer_one.symm
          _ = ∑ _ ∈ U, (2 * l - 3) :=
              sum_congr rfl fun u hu ↦ le_antisymm (hX1_le u hu) (hall u hu)
          _ = 8 * l - 12 := by simp [hU_card]; omega
      omega
    have hu₀_eq : (G.degreeSublayer U 1 u₀).card = 2 * l - 4 := by have := hX1_ge u₀ hu₀U; omega
    have hrest_eq : ∀ w ∈ U.erase u₀, (G.degreeSublayer U 1 w).card = 2 * l - 3 := fun w hw ↦ by
      have hsplit := add_sum_erase U (fun v ↦ (G.degreeSublayer U 1 v).card) hu₀U
      rw [sum_card_degreeSublayer_one] at hsplit
      have hsplit2 := add_sum_erase (U.erase u₀) (fun v ↦ (G.degreeSublayer U 1 v).card) hw
      have hcard2 : ((U.erase u₀).erase w).card = 2 := by
        have := card_erase_add_one hu₀U; have := card_erase_add_one hw; omega
      have hrest2 : ∑ v ∈ (U.erase u₀).erase w, (G.degreeSublayer U 1 v).card ≤ 4 * l - 6 := by
        calc ∑ v ∈ (U.erase u₀).erase w, (G.degreeSublayer U 1 v).card
            ≤ ∑ _ ∈ (U.erase u₀).erase w, (2 * l - 3) :=
              sum_le_sum fun v hv ↦ hX1_le v (mem_of_mem_erase (mem_of_mem_erase hv))
          _ = 4 * l - 6 := by simp [hcard2]; omega
      have := hX1_le w (mem_of_mem_erase hw); omega
    have hu₀_notI₀ : u₀ ∉ I₀ := fun h ↦ by have := hQ_no_L2 u₀ h hrest_eq; omega
    have hk_eq : k = 3 := by
      have h1 : I₀ ⊆ U.erase u₀ := fun u hu ↦
        mem_erase.mpr ⟨fun hEq ↦ hu₀_notI₀ (hEq ▸ hu), (mem_filter.mp hu).1⟩
      have := card_le_card h1; have := card_erase_add_one hu₀U; omega
    have hQ_in : ∀ u ∈ I₀, Q u ⊆ G.degreeSublayer U 2 u₀ := fun u hu c hc ↦ by
      have huU : u ∈ U := (mem_filter.mp hu).1
      have hcL2 := k5_subset_layer2_of_zero hU_ind hU_card huU (hQ u hu) (by omega) (by omega) hc
      obtain ⟨w, hw, hcw⟩ := k5_second_neighbor_in_U huU (hQ u hu) (mem_inter.mpr ⟨hc, hcL2⟩)
      by_cases hwu₀ : w = u₀
      · rwa [← hwu₀]
      · rcases mem_erase.mp hw with ⟨hwu, hwU⟩
        have hge5 : 5 ≤ (G.degreeSublayer U 1 u).card := by have := hX1_ge u huU; omega
        have hemp := k5_exclusion_of_card_sublayer_eq hl hU_ind hK' hF hclique huU hwU hwu.symm
          (hQ u hu) hge5 (hrest_eq w (mem_erase.mpr ⟨hwu₀, hwU⟩))
        exact False.elim (notMem_empty c (hemp ▸ mem_inter.mpr ⟨hc, hcw⟩))
    have h9_le := k5_three_mul_card_le_of_disjoint_Q degreeSublayer_subset_degreeLayer
      hQ_in hQ_card hQ_disj
    have hX2u₀_le5 : (G.degreeSublayer U 2 u₀).card ≤ 5 := by
      have hsub : G.degreeSublayer U 2 u₀ ⊆ G.neighborFinset u₀ \ G.degreeSublayer U 1 u₀ :=
        fun c hc ↦ mem_sdiff.mpr ⟨degreeSublayer_subset_neighborFinset hc, fun hc1 ↦
          Finset.disjoint_left.mp (disjoint_degreeLayer_of_ne (by decide : 2 ≠ 1))
            (degreeSublayer_subset_degreeLayer hc) (degreeSublayer_subset_degreeLayer hc1)⟩
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset degreeSublayer_subset_neighborFinset,
        card_neighborFinset_eq_degree] at hle
      have : G.degree u₀ ≠ 2 * l + 2 := fun hEq ↦ hu₀_notI₀ (mem_filter.mpr ⟨hu₀U, hEq⟩)
      have := hdeg_le u₀; omega
    omega
  · have hQ_in : ∀ u ∈ I₀, Q u ⊆ G.degreeLayer U 2 := fun u hu ↦
      k5_subset_layer2_of_zero hU_ind hU_card (mem_filter.mp hu).1 (hQ u hu) (by omega) (by omega)
    have h12_le := k5_three_mul_card_le_of_disjoint_Q Subset.rfl hQ_in hQ_card hQ_disj
    omega

/-- **Friendship–$K_5$ Ramsey number** (Chen–Zhang):
for every `l ≥ 5`, `R(F_l, K_5) = 8 * l + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_five {l : ℕ} (hl : 5 ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 5)) = 8 * l + 1 := by
  refine le_antisymm (edgeRamseyNumber₂_friendshipGraph_top_five_le hl) ?_
  have hlb :=
    two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top l (by decide : 1 ≤ 5)
  omega

/-- The Baskoro–Broersma–Surahmat formula `SimpleGraph.HasFanCliqueRamseyFormula 5` holds
unconditionally. -/
theorem hasFanCliqueRamseyFormula_five : HasFanCliqueRamseyFormula 5 := by
  rw [hasFanCliqueRamseyFormula_iff]
  intro l hl
  rw [edgeRamseyNumber₂_friendshipGraph_top_five hl]
  omega

end CliqueFive

end SimpleGraph
