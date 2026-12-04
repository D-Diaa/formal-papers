module

public import PaperLib.Combinatorics.ExtremalGraphTheory.AlphaCoreDisintegration
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.HubCircumferenceStructure
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Ring

/-!
# Large-Order Uniqueness in Luo's Clique Bound for Bounded Circumference

This module establishes, under standard Lean axioms, the large-order sharpness and uniqueness
characterization of `SimpleGraph.extremalSplitGraph n k ((k - 1) / 2)` for Luo's $r$-clique bound
on $2$-connected $C_{\ge k}$-free graphs (re-exporting the $\alpha$-disintegration core and
Luo's upper bound from `AlphaCoreDisintegration`, and the structural properties of
`SimpleGraph.extremalSplitGraph` from `ExtremalSplitConnectivity`).

## Main declarations

* `SimpleGraph.exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half`: for every
  $k \ge 5$ and $2 \le r \le \lfloor (k - 1) / 2 \rfloor + 1$, there exists a threshold $N$ such
  that every $2$-vertex-connected $C_{\ge k}$-free graph $G$ on $n \ge N$ vertices satisfies
  $|K_r(G)| \le f_r(n, k, \lfloor (k - 1) / 2 \rfloor)$, with equality if and only if
  $G \cong H_{n, k, \lfloor (k - 1) / 2 \rfloor}$.
-/

public section

namespace SimpleGraph

/-! ### Peeling equality, depth pigeonhole, and cycle-closing lemmas -/

private lemma choose_strict_mono_left {a b m : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (hab : a < b) :
    a.choose m < b.choose m := by
  by_cases hle : m ≤ a
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hstep : a.choose (m' + 1) < (a + 1).choose (m' + 1) := by
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    exact lt_of_lt_of_le hstep (Nat.choose_le_choose _ hab)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.choose_pos hmb

private lemma extremalCliqueCount_strict_lt_half {n k a r : ℕ} (hk : 5 ≤ k) (hr2 : 2 ≤ r)
    (hr : r ≤ (k - 1) / 2 + 1) (ha : a < (k - 1) / 2)
    (hn : k + k.choose r + 1 ≤ n) :
    extremalCliqueCount n k a r < extremalCliqueCount n k ((k - 1) / 2) r := by
  set t := (k - 1) / 2
  rw [extremalCliqueCount_eq_of_le (by omega) (by omega),
    extremalCliqueCount_eq_of_le (by omega) (by omega)]
  have hch : a.choose (r - 1) + 1 ≤ t.choose (r - 1) :=
    choose_strict_mono_left (by omega) (by omega) ha
  have hkc_le : (k - a).choose r ≤ k.choose r := Nat.choose_le_choose r (by omega)
  have hmul1 : (n - k + a) * a.choose (r - 1) + (n - k + a) ≤
      (n - k + a) * t.choose (r - 1) := by
    calc (n - k + a) * a.choose (r - 1) + (n - k + a)
        = (n - k + a) * (a.choose (r - 1) + 1) := by ring
      _ ≤ (n - k + a) * t.choose (r - 1) := Nat.mul_le_mul_left _ hch
  have hmul2 : (n - k + a) * t.choose (r - 1) ≤ (n - k + t) * t.choose (r - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private lemma card_cliqueFinsetOn_insert_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} {r : ℕ}
    (hv : v ∉ S) :
    (G.cliqueFinsetOn (insert v S) r).card ≤
      (G.cliqueFinsetOn S r).card + (G.neighborFinset v ∩ S).card.choose (r - 1) := by
  have hpart : G.cliqueFinsetOn (insert v S) r =
      G.cliqueFinsetOn S r ∪ (G.cliqueFinsetOn (insert v S) r).filter (fun s ↦ v ∈ s) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, mem_cliqueFinsetOn_iff]
    constructor
    · rintro ⟨hsub, hcl⟩
      by_cases hvs : v ∈ s
      · exact Or.inr ⟨⟨hsub, hcl⟩, hvs⟩
      · refine Or.inl ⟨fun x hx ↦ ?_, hcl⟩
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
        · exact absurd hx hvs
        · exact hxS
    · rintro (⟨hsub, hcl⟩ | ⟨h, _⟩)
      · exact ⟨hsub.trans (Finset.subset_insert v S), hcl⟩
      · exact h
  have hdisj : Disjoint (G.cliqueFinsetOn S r)
      ((G.cliqueFinsetOn (insert v S) r).filter (fun s ↦ v ∈ s)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [mem_cliqueFinsetOn_iff] at hs1
    rw [Finset.mem_filter] at hs2
    exact hv (hs1.1 hs2.2)
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  gcongr
  calc ((G.cliqueFinsetOn (insert v S) r).filter (fun s ↦ v ∈ s)).card
      ≤ ((G.neighborFinset v ∩ S).powersetCard (r - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun s ↦ s.erase v) ?_ ?_
        · intro s hs
          simp only [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinsetOn_iff] at hs
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hs.2, hs.1.2.2]⟩
          rw [Finset.mem_erase] at hx
          rw [Finset.mem_inter, mem_neighborFinset]
          refine ⟨hs.1.2.1 hs.2 hx.2 hx.1.symm, ?_⟩
          rcases Finset.mem_insert.mp (hs.1.1 hx.2) with rfl | hxS
          · exact absurd rfl hx.1
          · exact hxS
        · intro s₁ hs₁ s₂ hs₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
          dsimp only at hEq
          rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, hEq]
    _ = (G.neighborFinset v ∩ S).card.choose (r - 1) := Finset.card_powersetCard _ _

private lemma card_cliqueFinsetOn_le_peeling {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t r m0 : ℕ}
    (hcm0 : (G.alphaCore t).card ≤ m0) :
    ∀ {S : Finset V}, G.alphaCore t ⊆ S → m0 ≤ S.card →
      (G.cliqueFinsetOn S r).card ≤ m0.choose r + (S.card - m0) * t.choose (r - 1) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro hcore hm0S
    by_cases hbase : S.card = m0
    · rw [← hn, hbase, Nat.sub_self, zero_mul, add_zero]
      exact (card_cliqueFinsetOn_le G S r).trans (by rw [hbase])
    · have hgt : (G.alphaCore t).card < S.card := by omega
      have hex : ∃ u ∈ S, (G.neighborFinset u ∩ S).card ≤ t := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt hgt (Finset.card_le_card (subset_alphaCore_of_forall_lt hall))
      obtain ⟨u, huS, hudeg⟩ := hex
      have hucore : u ∉ G.alphaCore t := fun huc ↦ by
        have hlt := forall_lt_degree_alphaCore G t u huc
        have hle := Finset.card_le_card
          (Finset.inter_subset_inter (Finset.Subset.rfl : G.neighborFinset u ⊆ _) hcore)
        omega
      let S' := S.erase u
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem huS
      have hcore' : G.alphaCore t ⊆ S' := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxu ↦ hucore (hxu ▸ hx), hcore hx⟩
      have hrec := ih S'.card (by omega) rfl hcore' (by omega)
      have hst := card_cliqueFinsetOn_insert_le (G := G) (S := S') (v := u) (r := r)
        (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS] at hst
      have hdu : (G.neighborFinset u ∩ S').card ≤ t :=
        (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset u S))).trans
          hudeg
      have hch : (G.neighborFinset u ∩ S').card.choose (r - 1) ≤ t.choose (r - 1) :=
        Nat.choose_le_choose _ hdu
      have hsubEq : n - m0 = (S'.card - m0) + 1 := by omega
      rw [hsubEq, Nat.add_mul, one_mul]
      omega

private lemma exists_exact_peeling_order {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ t + 1)
    {S : Finset V} (hcore : G.alphaCore t ⊆ S) :
    ∀ {m0 : ℕ}, (G.alphaCore t).card ≤ m0 → m0 ≤ S.card →
      (G.cliqueFinsetOn S r).card = m0.choose r + (S.card - m0) * t.choose (r - 1) →
      ∃ (K : Finset V) (m : ℕ) (v : Fin m → V),
        K ⊆ S ∧ K.card = m0 ∧ m = S.card - m0 ∧ Function.Injective v ∧
        (∀ i, v i ∈ S ∧ v i ∉ K) ∧
        (∀ x ∈ S, x ∈ K ∨ ∃ i, v i = x) ∧
        (∀ i : Fin m,
          (G.neighborFinset (v i) ∩
            (K ∪ Finset.univ.filter (fun w ↦ ∃ j : Fin m, i.1 < j.1 ∧ v j = w))).card = t) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro m0 hcm0 hm0S heq
    by_cases hbase : S.card = m0
    · refine ⟨S, 0, Fin.elim0, Finset.Subset.rfl, hbase, by omega,
        Function.injective_of_subsingleton _, fun i ↦ Fin.elim0 i, fun x hx ↦ Or.inl hx,
        fun i ↦ Fin.elim0 i⟩
    · have hgt : (G.alphaCore t).card < S.card := by omega
      have hex : ∃ u ∈ S, (G.neighborFinset u ∩ S).card ≤ t := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt hgt (Finset.card_le_card (subset_alphaCore_of_forall_lt hall))
      obtain ⟨u, huS, hudeg⟩ := hex
      have hucore : u ∉ G.alphaCore t := fun huc ↦ by
        have hlt := forall_lt_degree_alphaCore G t u huc
        have hle := Finset.card_le_card
          (Finset.inter_subset_inter (Finset.Subset.rfl : G.neighborFinset u ⊆ _) hcore)
        omega
      let S' := S.erase u
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem huS
      have hcore' : G.alphaCore t ⊆ S' := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxu ↦ hucore (hxu ▸ hx), hcore hx⟩
      have hdegS' : (G.neighborFinset u ∩ S').card ≤ t :=
        (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset u S))).trans
          hudeg
      have hstep := card_cliqueFinsetOn_insert_le (G := G) (S := S') (v := u) (r := r)
        (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS] at hstep
      have hS'_ub := card_cliqueFinsetOn_le_peeling (G := G) (r := r) hcm0 hcore' (by omega)
      have hch_u : (G.neighborFinset u ∩ S').card.choose (r - 1) ≤ t.choose (r - 1) :=
        Nat.choose_le_choose _ hdegS'
      have hsubEq : n - m0 = (S'.card - m0) + 1 := by omega
      have hS'_eq : (G.cliqueFinsetOn S' r).card =
          m0.choose r + (S'.card - m0) * t.choose (r - 1) := by
        rw [hsubEq, Nat.add_mul, one_mul] at heq; omega
      have hch_eq : (G.neighborFinset u ∩ S').card.choose (r - 1) = t.choose (r - 1) := by
        rw [hsubEq, Nat.add_mul, one_mul] at heq; omega
      have hdeg_eq : (G.neighborFinset u ∩ S').card = t := by
        by_contra hne
        have := choose_strict_mono_left (by omega : 1 ≤ r - 1) (by omega : r - 1 ≤ t)
          (lt_of_le_of_ne hdegS' hne)
        omega
      obtain ⟨K, m', v', hKS', hKm0, hm'eq, hv'inj, hv'mem, hv'cov, hv'deg⟩ :=
        ih S'.card (by omega) hcore' rfl hcm0 (by omega) hS'_eq
      let v : Fin (m' + 1) → V := fun i ↦
        if h : i.1 = 0 then u else v' ⟨i.1 - 1, by omega⟩
      refine ⟨K, m' + 1, v, hKS'.trans (Finset.erase_subset u S), hKm0, by omega, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [v] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (by omega)
        · exfalso
          have hm := (hv'mem ⟨j.1 - 1, by omega⟩).1
          rw [← hij] at hm
          exact Finset.notMem_erase u S hm
        · exfalso
          have hm := (hv'mem ⟨i.1 - 1, by omega⟩).1
          rw [hij] at hm
          exact Finset.notMem_erase u S hm
        · have hsub := hv'inj hij
          exact Fin.ext (by have := congrArg Fin.val hsub; dsimp at this; omega)
      · intro i
        dsimp only [v]
        split_ifs with hi
        · exact ⟨huS, fun huK ↦ Finset.notMem_erase u S (hKS' huK)⟩
        · have hm := hv'mem ⟨i.1 - 1, by omega⟩
          exact ⟨Finset.mem_of_mem_erase hm.1, hm.2⟩
      · intro x hx
        by_cases hxu : x = u
        · exact Or.inr ⟨⟨0, by omega⟩, by simp only [v, ↓reduceDIte, hxu]⟩
        · rcases hv'cov x (Finset.mem_erase.mpr ⟨hxu, hx⟩) with hxK | ⟨j, rfl⟩
          · exact Or.inl hxK
          · refine Or.inr ⟨⟨j.1 + 1, by omega⟩, ?_⟩
            have hne0 : ¬ (j.1 + 1 = 0) := by omega
            simp only [v, hne0, ↓reduceDIte, Nat.add_sub_cancel]
      · intro i
        by_cases hi : i.1 = 0
        · have hvi : v i = u := by simp only [v, hi, ↓reduceDIte]
          rw [hvi]
          have hset : K ∪ Finset.univ.filter (fun w ↦ ∃ j : Fin (m' + 1), i.1 < j.1 ∧ v j = w) =
              S' := by
            ext w
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (hwK | ⟨j, hj, rfl⟩)
              · exact hKS' hwK
              · have hj0 : ¬ (j.1 = 0) := by omega
                simpa only [v, hj0, ↓reduceDIte] using (hv'mem ⟨j.1 - 1, by omega⟩).1
            · intro hwS'
              rcases hv'cov w hwS' with hwK | ⟨j, rfl⟩
              · exact Or.inl hwK
              · refine Or.inr ⟨⟨j.1 + 1, by omega⟩, by dsimp only; omega, ?_⟩
                have hne0 : ¬ (j.1 + 1 = 0) := by omega
                simp only [v, hne0, ↓reduceDIte, Nat.add_sub_cancel]
          rw [hset, hdeg_eq]
        · let i' : Fin m' := ⟨i.1 - 1, by omega⟩
          have hvi : v i = v' i' := by simp only [v, hi, ↓reduceDIte, i']
          rw [hvi]
          have hset : K ∪ Finset.univ.filter (fun w ↦ ∃ j : Fin (m' + 1), i.1 < j.1 ∧ v j = w) =
              K ∪ Finset.univ.filter (fun w ↦ ∃ j : Fin m', i'.1 < j.1 ∧ v' j = w) := by
            ext w
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (hwK | ⟨j, hj, rfl⟩)
              · exact Or.inl hwK
              · have hj0 : ¬ (j.1 = 0) := by omega
                exact Or.inr ⟨⟨j.1 - 1, by omega⟩, by dsimp only [i']; omega,
                  by simp only [v, hj0, ↓reduceDIte]⟩
            · rintro (hwK | ⟨j, hj, rfl⟩)
              · exact Or.inl hwK
              · refine Or.inr ⟨⟨j.1 + 1, by omega⟩, by dsimp only [i'] at hj ⊢; omega, ?_⟩
                have hne0 : ¬ (j.1 + 1 = 0) := by omega
                simp only [v, hne0, ↓reduceDIte, Nat.add_sub_cancel]
          rw [hset]
          exact hv'deg i'

private def depthBound (k0 t M : ℕ) : ℕ → ℕ
  | 0 => k0
  | d + 1 => depthBound k0 t M d + M * (depthBound k0 t M d).choose t

private lemma exists_hub_with_many_common_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t D M : ℕ} (ht : 1 ≤ t)
    (hpf : G.IsPathGraphFree D) {K : Finset V} {m : ℕ} {v : Fin m → V}
    (hv_inj : Function.Injective v)
    (hv_notK : ∀ i, v i ∉ K)
    (hv_cov : ∀ x : V, x ∈ K ∨ ∃ i, v i = x)
    (hv_deg : ∀ i : Fin m,
      (G.neighborFinset (v i) ∩
        (K ∪ Finset.univ.filter (fun w ↦ ∃ j : Fin m, i.1 < j.1 ∧ v j = w))).card = t)
    (hn : depthBound K.card t M D < Fintype.card V) :
    ∃ (A Y : Finset V), A.card = t ∧ Disjoint A Y ∧ M ≤ Y.card ∧
      ∀ y ∈ Y, ∀ a ∈ A, G.Adj y a := by
  let rightSet : Fin m → Finset V := fun i ↦
    K ∪ Finset.univ.filter (fun w ↦ ∃ j : Fin m, i.1 < j.1 ∧ v j = w)
  let N : Fin m → Finset V := fun i ↦ G.neighborFinset (v i) ∩ rightSet i
  have hN_card : ∀ i, (N i).card = t := hv_deg
  have hN_ne : ∀ i, (N i).Nonempty := fun i ↦ Finset.card_pos.mp (by rw [hN_card i]; omega)
  have hdepth_ex : ∃ depth : V → ℕ,
      (∀ x ∈ K, depth x = 0) ∧
      (∀ i : Fin m, (∀ w ∈ N i, depth w < depth (v i)) ∧
        ∃ w ∈ N i, depth (v i) = depth w + 1) := by
    suffices h : ∀ s ≤ m, ∃ d : V → ℕ,
        (∀ x ∈ K, d x = 0) ∧
        (∀ i : Fin m, m - s ≤ i.1 →
          (∀ w ∈ N i, d w < d (v i)) ∧ ∃ w ∈ N i, d (v i) = d w + 1) by
      obtain ⟨d, hK0, hstep⟩ := h m le_rfl
      exact ⟨d, hK0, fun i ↦ hstep i (by omega)⟩
    intro s
    induction s with
    | zero => intro _; exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun i hi ↦ by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨d0, hK0, hstep0⟩ := ih (by omega)
      let idx : Fin m := ⟨m - (s + 1), by omega⟩
      have himg_ne : ((N idx).image d0).Nonempty := (hN_ne idx).image d0
      let Mval : ℕ := ((N idx).image d0).max' himg_ne
      let d1 : V → ℕ := Function.update d0 (v idx) (Mval + 1)
      have hupd_ne : ∀ {x : V}, x ≠ v idx → d1 x = d0 x := fun hx ↦
        Function.update_of_ne hx _ d0
      have hN_ne_idx : ∀ {i : Fin m}, m - (s + 1) ≤ i.1 → ∀ w ∈ N i, w ≠ v idx := by
        intro i hi w hw hEq
        have hwR := (Finset.mem_inter.mp hw).2
        rcases Finset.mem_union.mp hwR with hwK | hwF
        · exact hv_notK idx (hEq ▸ hwK)
        · rcases (Finset.mem_filter.mp hwF).2 with ⟨j, hj, hjeq⟩
          have := congrArg Fin.val (hv_inj (hjeq.trans hEq)); dsimp [idx] at this; omega
      refine ⟨d1, fun x hxK ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hupd_ne (fun h ↦ hv_notK idx (h ▸ hxK))]; exact hK0 x hxK
      · by_cases heq_i : i = idx
        · subst heq_i
          have hd_idx : d1 (v idx) = Mval + 1 := Function.update_self (v idx) (Mval + 1) d0
          refine ⟨fun w hw ↦ ?_, ?_⟩
          · rw [hd_idx, hupd_ne (hN_ne_idx hi w hw)]
            have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem d0 hw)
            omega
          · obtain ⟨w, hw, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem _ himg_ne)
            refine ⟨w, hw, ?_⟩
            rw [hd_idx, hupd_ne (hN_ne_idx hi w hw), hmax]
        · have hi' : m - s ≤ i.1 := by
            have : i.1 ≠ m - (s + 1) := fun h ↦ heq_i (Fin.ext h)
            omega
          have hvi_ne : v i ≠ v idx := fun h ↦ heq_i (hv_inj h)
          obtain ⟨hlt0, w, hw, heq0⟩ := hstep0 i hi'
          refine ⟨fun u hu ↦ ?_, w, hw, ?_⟩
          · rw [hupd_ne hvi_ne, hupd_ne (hN_ne_idx hi u hu)]; exact hlt0 u hu
          · rw [hupd_ne hvi_ne, hupd_ne (hN_ne_idx hi w hw)]; exact heq0
  obtain ⟨depth, hdepthK, hdepthStep⟩ := hdepth_ex
  have hpath : ∀ d : ℕ, ∀ u : V, depth u = d →
      ∃ (z : V) (p : G.Walk u z), p.IsPath ∧ p.length = d ∧ ∀ w ∈ p.support, depth w ≤ d := by
    intro d
    induction d with
    | zero =>
      intro u hu
      refine ⟨u, Walk.nil, Walk.IsPath.nil, rfl, fun w hw ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      rw [hw, hu]
    | succ d ih =>
      intro u hu
      have hu_notK : u ∉ K := fun huK ↦ by have := hdepthK u huK; omega
      rcases hv_cov u with huK | ⟨i, rfl⟩
      · exact absurd huK hu_notK
      · obtain ⟨_, w, hwN, hdw⟩ := hdepthStep i
        obtain ⟨z, p, hp, hplen, hple⟩ := ih w (by omega)
        have hadj : G.Adj (v i) w := (mem_neighborFinset G (v i) w).mp (Finset.mem_inter.mp hwN).1
        have hnotmem : v i ∉ p.support := fun hmem ↦ by have := hple (v i) hmem; omega
        refine ⟨z, Walk.cons hadj p, Walk.IsPath.cons hp hnotmem, by simp [hplen], fun x hx ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := hple x hx; omega
  have hdepth_lt : ∀ u : V, depth u < D := fun u ↦ by
    obtain ⟨_, p, hp, hplen, _⟩ := hpath (depth u) u rfl
    have hlt := hpf p hp; omega
  by_contra hno
  push Not at hno
  have hno' : ∀ A : Finset V, A.card = t →
      (Finset.univ.filter (fun y : V ↦ y ∉ A ∧ ∀ a ∈ A, G.Adj y a)).card < M := by
    intro A hA
    by_contra hge
    push Not at hge
    let Y := Finset.univ.filter (fun y : V ↦ y ∉ A ∧ ∀ a ∈ A, G.Adj y a)
    have hdisj : Disjoint A Y := Finset.disjoint_left.mpr fun a ha hy ↦
      (Finset.mem_filter.mp hy).2.1 ha
    obtain ⟨y, hy, a, ha, hna⟩ := hno A Y hA hdisj hge
    exact hna ((Finset.mem_filter.mp hy).2.2 a ha)
  let L : ℕ → Finset V := fun d ↦ Finset.univ.filter (fun x : V ↦ depth x ≤ d)
  have hL_bound : ∀ d : ℕ, (L d).card ≤ depthBound K.card t M d := by
    intro d
    induction d with
    | zero =>
      change (L 0).card ≤ K.card
      refine Finset.card_le_card fun x hx ↦ ?_
      have hx0 : depth x = 0 := Nat.le_zero.mp (Finset.mem_filter.mp hx).2
      rcases hv_cov x with hxK | ⟨i, rfl⟩
      · exact hxK
      · obtain ⟨_, _, _, hdw⟩ := hdepthStep i; omega
    | succ d ih =>
      let diff := L (d + 1) \ L d
      have hsub : L d ⊆ L (d + 1) := fun x hx ↦ by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
      have hle_card : (L d).card ≤ (L (d + 1)).card := Finset.card_le_card hsub
      have hsplit : (L (d + 1)).card = (L d).card + diff.card := by
        rw [Finset.card_sdiff_of_subset hsub]; omega
      have hdiff_sub : diff ⊆
          ((L d).powersetCard t).biUnion
            (fun A ↦ Finset.univ.filter (fun y : V ↦ y ∉ A ∧ ∀ a ∈ A, G.Adj y a)) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
        have hx_notK : x ∉ K := fun hxK ↦ by have := hdepthK x hxK; omega
        rcases hv_cov x with hxK | ⟨i, rfl⟩
        · exact absurd hxK hx_notK
        · rw [Finset.mem_biUnion]
          refine ⟨N i, Finset.mem_powersetCard.mpr ⟨fun w hw ↦ ?_, hN_card i⟩, ?_⟩
          · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
            have hlt := (hdepthStep i).1 w hw; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hmem ↦ ?_, fun a ha ↦
              (mem_neighborFinset G (v i) a).mp (Finset.mem_inter.mp ha).1⟩
            exact G.loopless.irrefl _
              ((mem_neighborFinset G (v i) (v i)).mp (Finset.mem_inter.mp hmem).1)
      have hdiff_le : diff.card ≤ M * (L d).card.choose t := by
        calc diff.card
            ≤ (((L d).powersetCard t).biUnion
                (fun A ↦ Finset.univ.filter (fun y : V ↦ y ∉ A ∧ ∀ a ∈ A, G.Adj y a))).card :=
              Finset.card_le_card hdiff_sub
          _ ≤ ∑ A ∈ (L d).powersetCard t,
                (Finset.univ.filter (fun y : V ↦ y ∉ A ∧ ∀ a ∈ A, G.Adj y a)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _A ∈ (L d).powersetCard t, M := Finset.sum_le_sum fun A hA ↦
              le_of_lt (hno' A (Finset.mem_powersetCard.mp hA).2)
          _ = M * (L d).card.choose t := by
              rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, Nat.mul_comm]
      have hmul : M * (L d).card.choose t ≤ M * (depthBound K.card t M d).choose t :=
        Nat.mul_le_mul_left M (Nat.choose_le_choose t ih)
      change (L (d + 1)).card ≤ depthBound K.card t M d + M * (depthBound K.card t M d).choose t
      omega
  have hLD_univ : L D = Finset.univ := by
    ext x
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_of_lt (hdepth_lt x)
  have hle := hL_bound D
  rw [hLD_univ, Finset.card_univ] at hle
  omega

/-! ### Isomorphism reconstruction from extremal subgraph containment -/

private lemma card_cliqueFinset_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (r : ℕ) :
    (G.cliqueFinset r).card = (H.cliqueFinset r).card := by
  refine Finset.card_bij (fun s _ ↦ s.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro s hs
    rw [mem_cliqueFinset_iff] at hs ⊢
    refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    exact e.map_rel_iff.mpr (hs.1 hx' hy' fun h ↦ hxy (congrArg e h))
  · intro s₁ _ s₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro t ht
    rw [mem_cliqueFinset_iff] at ht
    refine ⟨t.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_cliqueFinset_iff]
      refine ⟨?_, by rw [Finset.card_map, ht.2]⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact e.symm.map_rel_iff.mpr (ht.1 hx' hy' fun h ↦ hxy (congrArg e.symm h))
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩

private lemma exists_iso_extremalSplitGraph_of_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hk : 5 ≤ k)
    (hn : k ≤ Fintype.card V) (hr2 : 2 ≤ r) (hr : r ≤ (k - 1) / 2 + 1)
    {A C : Finset V} (hAC : Disjoint A C) (hA : A.card = (k - 1) / 2)
    (hC : C.card = k - 2 * ((k - 1) / 2))
    (hsub : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A ∨ (u ∈ C ∧ v ∈ C))
    (hcard : (G.cliqueFinset r).card =
      extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r) :
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2)) := by
  classical
  set n := Fintype.card V
  set t := (k - 1) / 2
  let B : Finset V := Finset.univ \ (A ∪ C)
  have hAC_card : (A ∪ C).card = k - t := by
    rw [Finset.card_union_of_disjoint hAC, hA, hC]; omega
  have hB_card : B.card = n - (k - t) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hAC_card]
  let eA : A ≃ Fin t := Fintype.equivFinOfCardEq (by simp [hA])
  let eC : C ≃ Fin (k - 2 * t) := Fintype.equivFinOfCardEq (by simp [hC])
  let eB : B ≃ Fin (n - (k - t)) := Fintype.equivFinOfCardEq (by simp [hB_card])
  let toFin : V → Fin n := fun x ↦
    if h1 : x ∈ A then ⟨(eA ⟨x, h1⟩).1, by omega⟩
    else if h2 : x ∈ C then ⟨t + (eC ⟨x, h2⟩).1, by omega⟩
    else ⟨(k - t) + (eB ⟨x, by
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
      exact ⟨h1, h2⟩⟩).1, by omega⟩
  have htoFin_inj : Function.Injective toFin := by
    intro x y hxy
    have hval := congrArg Fin.val hxy
    dsimp only [toFin] at hval
    by_cases hxA : x ∈ A
    · by_cases hyA : y ∈ A
      · simp only [hxA, hyA, ↓reduceDIte] at hval
        exact congrArg Subtype.val (eA.injective (Fin.ext hval))
      · by_cases hyC : y ∈ C <;> simp only [hxA, hyA, hyC, ↓reduceDIte] at hval <;> omega
    · by_cases hxC : x ∈ C
      · by_cases hyA : y ∈ A
        · simp only [hxA, hxC, hyA, ↓reduceDIte] at hval; omega
        · by_cases hyC : y ∈ C
          · simp only [hxA, hxC, hyA, hyC, ↓reduceDIte] at hval
            exact congrArg Subtype.val
              (eC.injective (show eC ⟨x, hxC⟩ = eC ⟨y, hyC⟩ from Fin.ext (by omega)))
          · simp only [hxA, hxC, hyA, hyC, ↓reduceDIte] at hval; omega
      · by_cases hyA : y ∈ A
        · simp only [hxA, hxC, hyA, ↓reduceDIte] at hval; omega
        · by_cases hyC : y ∈ C
          · simp only [hxA, hxC, hyA, hyC, ↓reduceDIte] at hval; omega
          · simp only [hxA, hxC, hyA, hyC, ↓reduceDIte] at hval
            have hxB : x ∈ B := by
              simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
              exact ⟨hxA, hxC⟩
            have hyB : y ∈ B := by
              simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
              exact ⟨hyA, hyC⟩
            exact congrArg Subtype.val
              (eB.injective (show eB ⟨x, hxB⟩ = eB ⟨y, hyB⟩ from Fin.ext (by omega)))
  let e : V ≃ Fin n := Equiv.ofBijective toFin
    ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFin_inj, by simp [n]⟩)
  have he_A : ∀ x : V, (e x).1 < t ↔ x ∈ A := fun x ↦ by
    change (toFin x).1 < t ↔ x ∈ A
    dsimp only [toFin]
    by_cases h1 : x ∈ A
    · simp only [h1, ↓reduceDIte, iff_true]; omega
    · by_cases h2 : x ∈ C <;> simp only [h1, h2, ↓reduceDIte, iff_false] <;> omega
  have he_AC : ∀ x : V, (e x).1 < k - t ↔ x ∈ A ∨ x ∈ C := fun x ↦ by
    change (toFin x).1 < k - t ↔ x ∈ A ∨ x ∈ C
    dsimp only [toFin]
    by_cases h1 : x ∈ A
    · simp only [h1, ↓reduceDIte, true_or, iff_true]; omega
    · by_cases h2 : x ∈ C
      · simp only [h1, h2, ↓reduceDIte, or_true, iff_true]; omega
      · simp only [h1, h2, ↓reduceDIte, or_self, iff_false]; omega
  let H : SimpleGraph V := (extremalSplitGraph n k t).comap e
  let eiso : H ≃g extremalSplitGraph n k t :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hGH : G ≤ H := by
    intro u v huv
    change (extremalSplitGraph n k t).Adj (e u) (e v)
    rw [extremalSplitGraph_adj]
    refine ⟨fun h ↦ G.ne_of_adj huv (e.injective h), ?_⟩
    rcases hsub u v huv with huA | hvA | ⟨huC, hvC⟩
    · exact Or.inl ((he_A u).mpr huA)
    · exact Or.inr (Or.inl ((he_A v).mpr hvA))
    · exact Or.inr (Or.inr ⟨(he_AC u).mpr (Or.inr huC), (he_AC v).mpr (Or.inr hvC)⟩)
  have hcl_sub : G.cliqueFinset r ⊆ H.cliqueFinset r := by
    intro s hs
    rw [mem_cliqueFinset_iff] at hs ⊢
    exact ⟨fun x hx y hy hxy ↦ hGH (hs.1 hx hy hxy), hs.2⟩
  have hH_card : (H.cliqueFinset r).card = extremalCliqueCount n k t r := by
    rw [card_cliqueFinset_eq_of_iso eiso r,
      card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)]
  have hcl_eq : G.cliqueFinset r = H.cliqueFinset r :=
    Finset.eq_of_subset_of_card_le hcl_sub (by rw [hH_card, hcard])
  have hEq : G = H := by
    ext u v
    constructor
    · exact fun h ↦ hGH h
    · intro huv
      have huv' : (extremalSplitGraph n k t).Adj (e u) (e v) := huv
      rw [extremalSplitGraph_adj] at huv'
      have hne : u ≠ v := fun h ↦ huv'.1 (congrArg e h)
      have hex_cl : ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ r ≤ S.card ∧ H.IsClique (S : Set V) := by
        by_cases h1 : (e u).1 < k - t ∧ (e v).1 < k - t
        · refine ⟨A ∪ C, Finset.mem_union.mpr ((he_AC u).mp h1.1),
            Finset.mem_union.mpr ((he_AC v).mp h1.2), by omega, ?_⟩
          intro x hx y hy hxy
          change (extremalSplitGraph n k t).Adj (e x) (e y)
          rw [extremalSplitGraph_adj]
          exact ⟨fun h ↦ hxy (e.injective h),
            Or.inr (Or.inr ⟨(he_AC x).mpr (Finset.mem_union.mp hx),
              (he_AC y).mpr (Finset.mem_union.mp hy)⟩)⟩
        · by_cases huA : (e u).1 < t
          · have hvnotA : v ∉ A := fun hvA ↦
              h1 ⟨by omega, by have := (he_A v).mpr hvA; omega⟩
            refine ⟨insert v A, Finset.mem_insert_of_mem ((he_A u).mp huA),
              Finset.mem_insert_self v A,
              by rw [Finset.card_insert_of_notMem hvnotA, hA]; omega, ?_⟩
            intro x hx y hy hxy
            change (extremalSplitGraph n k t).Adj (e x) (e y)
            rw [extremalSplitGraph_adj]
            refine ⟨fun h ↦ hxy (e.injective h), ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact absurd rfl hxy
              · exact Or.inr (Or.inl ((he_A y).mpr hyA))
            · exact Or.inl ((he_A x).mpr hxA)
          · have hvA : (e v).1 < t := by omega
            have hunotA : u ∉ A := fun h ↦ huA ((he_A u).mpr h)
            refine ⟨insert u A, Finset.mem_insert_self u A,
              Finset.mem_insert_of_mem ((he_A v).mp hvA),
              by rw [Finset.card_insert_of_notMem hunotA, hA]; omega, ?_⟩
            intro x hx y hy hxy
            change (extremalSplitGraph n k t).Adj (e x) (e y)
            rw [extremalSplitGraph_adj]
            refine ⟨fun h ↦ hxy (e.injective h), ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact absurd rfl hxy
              · exact Or.inr (Or.inl ((he_A y).mpr hyA))
            · exact Or.inl ((he_A x).mpr hxA)
      obtain ⟨S, huS, hvS, hScard, hScl⟩ := hex_cl
      let Srem := (S.erase u).erase v
      have hvS' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm, hvS⟩
      have hSrem_card : r - 2 ≤ Srem.card := by
        rw [Finset.card_erase_of_mem hvS', Finset.card_erase_of_mem huS]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hSrem_card
      let s := insert u (insert v T)
      have hv_notT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
      have hu_notT : u ∉ T := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
      have hs_sub : s ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huS
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hvS
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hTsub hx))
      have hs_card : s.card = r := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hu_notT]),
          Finset.card_insert_of_notMem hv_notT, hTcard]; omega
      have hs_mem : s ∈ H.cliqueFinset r :=
        (mem_cliqueFinset_iff).mpr ⟨hScl.subset (Finset.coe_subset.mpr hs_sub), hs_card⟩
      rw [← hcl_eq, mem_cliqueFinset_iff] at hs_mem
      exact hs_mem.1 (Finset.mem_insert_self u _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) hne
  exact ⟨hEq ▸ eiso⟩

/-! ### Component clique decomposition outside a hub for even circumference -/

private noncomputable def compFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (c : (G.induce (A : Set V)ᶜ).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦
    ∃ h : v ∉ A, (G.induce (A : Set V)ᶜ).connectedComponentMk ⟨v, h⟩ = c

private lemma mem_compFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {c : (G.induce (A : Set V)ᶜ).ConnectedComponent} {v : V} :
    v ∈ compFinset G A c ↔
      ∃ h : v ∉ A, (G.induce (A : Set V)ᶜ).connectedComponentMk ⟨v, h⟩ = c := by
  classical
  simp [compFinset]

private lemma compFinset_disjoint_hub {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    (c : (G.induce (A : Set V)ᶜ).ConnectedComponent) : Disjoint (compFinset G A c) A := by
  rw [Finset.disjoint_left]
  intro v hv
  exact (mem_compFinset_iff.mp hv).1

private lemma compFinset_disjoint_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset V} {c₁ c₂ : (G.induce (A : Set V)ᶜ).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compFinset G A c₁) (compFinset G A c₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨h1, hc1⟩ := mem_compFinset_iff.mp hv1
  obtain ⟨_, hc2⟩ := mem_compFinset_iff.mp hv2
  exact hne (hc1.symm.trans hc2)

private lemma compFinset_closed {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {c : (G.induce (A : Set V)ᶜ).ConnectedComponent} {u v : V}
    (hu : u ∈ compFinset G A c) (huv : G.Adj u v) : v ∈ A ∨ v ∈ compFinset G A c := by
  by_cases hvA : v ∈ A
  · exact Or.inl hvA
  · right
    obtain ⟨huA, huc⟩ := mem_compFinset_iff.mp hu
    refine mem_compFinset_iff.mpr ⟨hvA, ?_⟩
    have hadj : (G.induce (A : Set V)ᶜ).Adj ⟨u, huA⟩ ⟨v, hvA⟩ := huv
    exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans huc

private lemma exists_path_in_compFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Finset V} {c : (G.induce (A : Set V)ᶜ).ConnectedComponent}
    {u v : V} (hu : u ∈ compFinset G A c) (hv : v ∈ compFinset G A c) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ compFinset G A c := by
  classical
  obtain ⟨huA, huc⟩ := mem_compFinset_iff.mp hu
  obtain ⟨hvA, hvc⟩ := mem_compFinset_iff.mp hv
  have hreach : (G.induce (A : Set V)ᶜ).Reachable ⟨u, huA⟩ ⟨v, hvA⟩ :=
    ConnectedComponent.eq.mp (huc.trans hvc.symm)
  obtain ⟨w⟩ := hreach
  let q := w.toPath
  refine ⟨q.1.map (Embedding.induce (A : Set V)ᶜ).toHom, q.2.map (Subtype.val_injective), ?_⟩
  have haux : ∀ {a b : ((A : Set V)ᶜ : Set V)} (r : (G.induce (A : Set V)ᶜ).Walk a b),
      (G.induce (A : Set V)ᶜ).connectedComponentMk a = c →
      ∀ x ∈ (r.map (Embedding.induce (A : Set V)ᶜ).toHom).support, x ∈ compFinset G A c := by
    intro a b r
    induction r with
    | nil =>
      rename_i a
      intro ha x hx
      simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hx
      rw [hx]; exact mem_compFinset_iff.mpr ⟨a.2, ha⟩
    | @cons a b d hadj r' ih =>
      intro ha x hx
      simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact mem_compFinset_iff.mpr ⟨a.2, ha⟩
      · exact ih ((ConnectedComponent.eq.mpr hadj.reachable.symm).trans ha) x hx
  exact haux q.1 huc

private lemma sum_card_compFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Finset V}
    [Fintype (G.induce (A : Set V)ᶜ).ConnectedComponent] :
    (∑ c : (G.induce (A : Set V)ᶜ).ConnectedComponent, (compFinset G A c).card) =
      Fintype.card V - A.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset
      (G.induce (A : Set V)ᶜ).ConnectedComponent) (compFinset G A) :=
    fun _ _ _ _ hne ↦ compFinset_disjoint_of_ne hne
  rw [← Finset.card_biUnion hdisj]
  have hEq : Finset.univ.biUnion (compFinset G A) = Finset.univ \ A := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compFinset_iff,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨_, hvA, _⟩; exact hvA
    · intro hvA; exact ⟨(G.induce (A : Set V)ᶜ).connectedComponentMk ⟨v, hvA⟩, hvA, rfl⟩
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]

private noncomputable def compCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (r : ℕ)
    (c : (G.induce (A : Set V)ᶜ).ConnectedComponent) : Finset (Finset V) := by
  classical
  exact (G.cliqueFinset r).filter fun s ↦ (s ∩ compFinset G A c).Nonempty

private lemma subset_union_compFinset_of_mem_compCliques {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {r : ℕ}
    {c : (G.induce (A : Set V)ᶜ).ConnectedComponent} {s : Finset V}
    (hs : s ∈ compCliques G A r c) : s ⊆ A ∪ compFinset G A c := by
  classical
  simp only [compCliques, Finset.mem_filter, mem_cliqueFinset_iff] at hs
  obtain ⟨x, hx⟩ := hs.2
  rw [Finset.mem_inter] at hx
  intro y hy
  rw [Finset.mem_union]
  by_cases hxy : x = y
  · exact Or.inr (hxy ▸ hx.2)
  · exact compFinset_closed hx.2 (hs.1.1 hx.1 hy hxy)

private lemma card_cliqueFinset_eq_on_add_sum_comp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {r : ℕ}
    [Fintype (G.induce (A : Set V)ᶜ).ConnectedComponent] :
    (G.cliqueFinset r).card =
      (G.cliqueFinsetOn A r).card +
      ∑ c : (G.induce (A : Set V)ᶜ).ConnectedComponent, (compCliques G A r c).card := by
  classical
  have hdisjC : Set.PairwiseDisjoint (Finset.univ : Finset
      (G.induce (A : Set V)ᶜ).ConnectedComponent) (compCliques G A r) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (compCliques G A r c₁) (compCliques G A r c₂)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hsub := subset_union_compFinset_of_mem_compCliques hs1
    simp only [compCliques, Finset.mem_filter] at hs2
    obtain ⟨x, hx⟩ := hs2.2
    rw [Finset.mem_inter] at hx
    rcases Finset.mem_union.mp (hsub hx.1) with hxA | hx1
    · exact Finset.disjoint_left.mp (compFinset_disjoint_hub c₂) hx.2 hxA
    · exact Finset.disjoint_left.mp (compFinset_disjoint_of_ne hne) hx1 hx.2
  have hdisjA : Disjoint (G.cliqueFinsetOn A r)
      (Finset.univ.biUnion (compCliques G A r)) := by
    rw [Finset.disjoint_left]
    intro s hsA hsC
    rw [mem_cliqueFinsetOn_iff] at hsA
    rw [Finset.mem_biUnion] at hsC
    obtain ⟨c, _, hsc⟩ := hsC
    simp only [compCliques, Finset.mem_filter] at hsc
    obtain ⟨x, hx⟩ := hsc.2
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp (compFinset_disjoint_hub c) hx.2 (hsA.1 hx.1)
  have hEq : G.cliqueFinset r =
      G.cliqueFinsetOn A r ∪ Finset.univ.biUnion (compCliques G A r) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_cliqueFinsetOn_iff, compCliques, Finset.mem_filter, mem_cliqueFinset_iff]
    constructor
    · intro hs
      by_cases hsub : s ⊆ A
      · exact Or.inl ⟨hsub, hs⟩
      · rw [Finset.not_subset] at hsub
        obtain ⟨x, hxs, hxA⟩ := hsub
        refine Or.inr ⟨(G.induce (A : Set V)ᶜ).connectedComponentMk ⟨x, hxA⟩, hs, x, ?_⟩
        exact Finset.mem_inter.mpr ⟨hxs, mem_compFinset_iff.mpr ⟨hxA, rfl⟩⟩
    · rintro (⟨_, hs⟩ | ⟨_, hs, _⟩) <;> exact hs
  rw [hEq, Finset.card_union_of_disjoint hdisjA, Finset.card_biUnion hdisjC]

private lemma card_cliques_containing_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (v : V) (T : Finset V) :
    ((G.cliqueFinset r).filter fun s ↦ v ∈ s ∧ s.erase v ⊆ T).card ≤ T.card.choose (r - 1) := by
  calc ((G.cliqueFinset r).filter fun s ↦ v ∈ s ∧ s.erase v ⊆ T).card
      ≤ (T.powersetCard (r - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun s ↦ s.erase v) ?_ ?_
        · intro s hs
          simp only [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinset_iff] at hs
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨hs.2.2, by rw [Finset.card_erase_of_mem hs.2.1, hs.1.2]⟩
        · intro s₁ hs₁ s₂ hs₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
          dsimp only at hEq
          rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, hEq]
    _ = T.card.choose (r - 1) := Finset.card_powersetCard _ _

private lemma card_cliques_containing_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {u v : V} (huv : u ≠ v) (T : Finset V) :
    ((G.cliqueFinset r).filter fun s ↦ u ∈ s ∧ v ∈ s ∧ (s.erase u).erase v ⊆ T).card ≤
      T.card.choose (r - 2) := by
  calc ((G.cliqueFinset r).filter fun s ↦ u ∈ s ∧ v ∈ s ∧ (s.erase u).erase v ⊆ T).card
      ≤ (T.powersetCard (r - 2)).card := by
        refine Finset.card_le_card_of_injOn (fun s ↦ (s.erase u).erase v) ?_ ?_
        · intro s hs
          simp only [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinset_iff] at hs
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          have hv' : v ∈ s.erase u := Finset.mem_erase.mpr ⟨huv.symm, hs.2.2.1⟩
          refine ⟨hs.2.2.2, ?_⟩
          rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hs.2.1, hs.1.2]
          omega
        · intro s₁ hs₁ s₂ hs₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
          dsimp only at hEq
          have hv1 : v ∈ s₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hs₁.2.2.1⟩
          have hv2 : v ∈ s₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hs₂.2.2.1⟩
          have he1 : s₁.erase u = s₂.erase u := by
            rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hEq]
          rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, he1]
    _ = T.card.choose (r - 2) := Finset.card_powersetCard _ _

private lemma card_compCliques_le_of_card_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {r : ℕ}
    {c : (G.induce (A : Set V)ᶜ).ConnectedComponent} (h1 : (compFinset G A c).card = 1) :
    (compCliques G A r c).card ≤ (compFinset G A c).card * A.card.choose (r - 1) := by
  classical
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp h1
  rw [h1, one_mul]
  refine (Finset.card_le_card (?_ : compCliques G A r c ⊆
      (G.cliqueFinset r).filter fun s ↦ x ∈ s ∧ s.erase x ⊆ A)).trans
    (card_cliques_containing_le x A)
  intro s hs
  have hsub := subset_union_compFinset_of_mem_compCliques hs
  simp only [compCliques, Finset.mem_filter] at hs ⊢
  obtain ⟨y, hy⟩ := hs.2
  rw [Finset.mem_inter, hxEq, Finset.mem_singleton] at hy
  refine ⟨hs.1, hy.2 ▸ hy.1, fun z hz ↦ ?_⟩
  rw [Finset.mem_erase] at hz
  rcases Finset.mem_union.mp (hsub hz.2) with hzA | hzD
  · exact hzA
  · rw [hxEq, Finset.mem_singleton] at hzD; exact absurd hzD hz.1

private lemma card_compCliques_le_of_star_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {r : ℕ}
    (hA2 : 2 ≤ A.card) {c : (G.induce (A : Set V)ᶜ).ConnectedComponent}
    {a₁ c₁ : V} (hc₁ : c₁ ∈ compFinset G A c)
    (hstar : ∀ x ∈ compFinset G A c, x ≠ c₁ → ∀ a ∈ A, G.Adj x a → a = a₁)
    (hind : ∀ u ∈ compFinset G A c, u ≠ c₁ → ∀ v ∈ compFinset G A c, v ≠ c₁ → ¬ G.Adj u v) :
    (compCliques G A r c).card ≤ (compFinset G A c).card * A.card.choose (r - 1) := by
  classical
  let D := compFinset G A c
  let F0 := (G.cliqueFinset r).filter fun s ↦ c₁ ∈ s ∧ s.erase c₁ ⊆ A
  let Fx : V → Finset (Finset V) := fun x ↦
    (G.cliqueFinset r).filter fun s ↦ x ∈ s ∧ s.erase x ⊆ ({a₁, c₁} : Finset V)
  have hsub : compCliques G A r c ⊆ F0 ∪ (D.erase c₁).biUnion Fx := by
    intro s hs
    have hsU := subset_union_compFinset_of_mem_compCliques hs
    simp only [compCliques, Finset.mem_filter] at hs
    by_cases hex : ∃ x ∈ D.erase c₁, x ∈ s
    · obtain ⟨x, hxD, hxs⟩ := hex
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxD, ?_⟩)
      simp only [Fx, Finset.mem_filter]
      refine ⟨hs.1, hxs, fun y hy ↦ ?_⟩
      rw [Finset.mem_erase] at hy
      have hadj : G.Adj x y := (mem_cliqueFinset_iff.mp hs.1).1 hxs hy.2 hy.1.symm
      rw [Finset.mem_erase] at hxD
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_union.mp (hsU hy.2) with hyA | hyD
      · exact Or.inl (hstar x hxD.2 hxD.1 y hyA hadj)
      · by_cases hyc₁ : y = c₁
        · exact Or.inr hyc₁
        · exact absurd hadj (hind x hxD.2 hxD.1 y hyD hyc₁)
    · push Not at hex
      refine Finset.mem_union_left _ ?_
      simp only [F0, Finset.mem_filter]
      obtain ⟨x, hx⟩ := hs.2
      rw [Finset.mem_inter] at hx
      have hxc₁ : x = c₁ := by
        by_contra hne; exact hex x (Finset.mem_erase.mpr ⟨hne, hx.2⟩) hx.1
      refine ⟨hs.1, hxc₁ ▸ hx.1, fun y hy ↦ ?_⟩
      rw [Finset.mem_erase] at hy
      rcases Finset.mem_union.mp (hsU hy.2) with hyA | hyD
      · exact hyA
      · exact absurd hy.2 (hex y (Finset.mem_erase.mpr ⟨hy.1, hyD⟩))
  have hFx_le : ∀ x ∈ D.erase c₁, (Fx x).card ≤ A.card.choose (r - 1) := fun x _ ↦
    (card_cliques_containing_le x {a₁, c₁}).trans
      (Nat.choose_le_choose _ ((Finset.card_le_two).trans hA2))
  have hcard_er : (D.erase c₁).card = D.card - 1 := Finset.card_erase_of_mem hc₁
  have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨c₁, hc₁⟩
  calc (compCliques G A r c).card
      ≤ (F0 ∪ (D.erase c₁).biUnion Fx).card := Finset.card_le_card hsub
    _ ≤ F0.card + ((D.erase c₁).biUnion Fx).card := Finset.card_union_le _ _
    _ ≤ A.card.choose (r - 1) + ∑ x ∈ D.erase c₁, (Fx x).card :=
        Nat.add_le_add (card_cliques_containing_le c₁ A) Finset.card_biUnion_le
    _ ≤ A.card.choose (r - 1) + ∑ _x ∈ D.erase c₁, A.card.choose (r - 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum hFx_le) _
    _ = A.card.choose (r - 1) + (D.card - 1) * A.card.choose (r - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hcard_er]
    _ = D.card * A.card.choose (r - 1) := by
        have hEq : D.card = 1 + (D.card - 1) := by omega
        conv_rhs => rw [hEq, Nat.add_mul, one_mul]

private lemma card_compCliques_le_of_not_fully_joined_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {r : ℕ}
    (hr2 : 2 ≤ r) (hA2 : 2 ≤ A.card) {c : (G.induce (A : Set V)ᶜ).ConnectedComponent}
    {d₁ d₂ : V} (hd12 : d₁ ≠ d₂) (hDeq : compFinset G A c = {d₁, d₂})
    (hmiss : ∃ a₀ ∈ A, ¬ G.Adj d₁ a₀) :
    (compCliques G A r c).card ≤ (compFinset G A c).card * A.card.choose (r - 1) := by
  classical
  obtain ⟨a₀, ha₀A, hnotadj⟩ := hmiss
  let A' := A.erase a₀
  have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem ha₀A
  let F1 := (G.cliqueFinset r).filter fun s ↦ d₁ ∈ s ∧ s.erase d₁ ⊆ A'
  let F2 := (G.cliqueFinset r).filter fun s ↦ d₂ ∈ s ∧ s.erase d₂ ⊆ A
  let F12 := (G.cliqueFinset r).filter fun s ↦ d₁ ∈ s ∧ d₂ ∈ s ∧ (s.erase d₁).erase d₂ ⊆ A'
  have hsub : compCliques G A r c ⊆ F1 ∪ (F2 ∪ F12) := by
    intro s hs
    have hsU := subset_union_compFinset_of_mem_compCliques hs
    simp only [compCliques, Finset.mem_filter] at hs
    have hd1_not_a₀ : d₁ ∈ s → a₀ ∉ s := fun hd1 ha0 ↦
      hnotadj ((mem_cliqueFinset_iff.mp hs.1).1 hd1 ha0
        (fun h ↦ Finset.disjoint_left.mp (compFinset_disjoint_hub c)
          (by rw [hDeq]; simp) (h ▸ ha₀A)))
    by_cases hd1 : d₁ ∈ s
    · by_cases hd2 : d₂ ∈ s
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        simp only [F12, Finset.mem_filter]
        refine ⟨hs.1, hd1, hd2, fun x hx ↦ ?_⟩
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        refine Finset.mem_erase.mpr ⟨fun h ↦ hd1_not_a₀ hd1 (h ▸ hx.2.2), ?_⟩
        rcases Finset.mem_union.mp (hsU hx.2.2) with hxA | hxD
        · exact hxA
        · rw [hDeq, Finset.mem_insert, Finset.mem_singleton] at hxD
          rcases hxD with rfl | rfl
          · exact absurd rfl hx.2.1
          · exact absurd rfl hx.1
      · refine Finset.mem_union_left _ ?_
        simp only [F1, Finset.mem_filter]
        refine ⟨hs.1, hd1, fun x hx ↦ ?_⟩
        rw [Finset.mem_erase] at hx
        refine Finset.mem_erase.mpr ⟨fun h ↦ hd1_not_a₀ hd1 (h ▸ hx.2), ?_⟩
        rcases Finset.mem_union.mp (hsU hx.2) with hxA | hxD
        · exact hxA
        · rw [hDeq, Finset.mem_insert, Finset.mem_singleton] at hxD
          rcases hxD with rfl | rfl
          · exact absurd rfl hx.1
          · exact absurd hx.2 hd2
    · obtain ⟨x, hx⟩ := hs.2
      rw [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton] at hx
      have hd2 : d₂ ∈ s := by
        rcases hx.2 with rfl | rfl
        · exact absurd hx.1 hd1
        · exact hx.1
      refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      simp only [F2, Finset.mem_filter]
      refine ⟨hs.1, hd2, fun x hx ↦ ?_⟩
      rw [Finset.mem_erase] at hx
      rcases Finset.mem_union.mp (hsU hx.2) with hxA | hxD
      · exact hxA
      · rw [hDeq, Finset.mem_insert, Finset.mem_singleton] at hxD
        rcases hxD with h | h
        · exact absurd (h ▸ hx.2) hd1
        · exact absurd h hx.1
  have hpascal : (A.card - 1).choose (r - 1) + (A.card - 1).choose (r - 2) =
      A.card.choose (r - 1) := by
    have hA_eq : A.card = (A.card - 1) + 1 := by omega
    have hr_eq : r - 1 = (r - 2) + 1 := by omega
    have hp := Nat.choose_succ_succ (A.card - 1) (r - 2)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hA_eq, ← hr_eq] at hp
    omega
  have hDcard : (compFinset G A c).card = 2 := by rw [hDeq, Finset.card_pair hd12]
  have h1 : F1.card ≤ (A.card - 1).choose (r - 1) := by
    rw [← hA'_card]; exact card_cliques_containing_le (G := G) (r := r) d₁ A'
  have h2 : F2.card ≤ A.card.choose (r - 1) :=
    card_cliques_containing_le (G := G) (r := r) d₂ A
  have h12 : F12.card ≤ (A.card - 1).choose (r - 2) := by
    rw [← hA'_card]; exact card_cliques_containing_two_le (G := G) (r := r) hd12 A'
  have hunion : (compCliques G A r c).card ≤ F1.card + F2.card + F12.card := by
    calc (compCliques G A r c).card
        ≤ (F1 ∪ (F2 ∪ F12)).card := Finset.card_le_card hsub
      _ ≤ F1.card + (F2 ∪ F12).card := Finset.card_union_le _ _
      _ ≤ F1.card + (F2.card + F12.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = F1.card + F2.card + F12.card := by omega
  rw [hDcard]; omega

private lemma extremalCliqueCount_even_eq {n t r : ℕ} (ht : 2 ≤ t) (hr2 : 2 ≤ r)
    (hn : 2 * t + 2 ≤ n) :
    extremalCliqueCount n (2 * t + 2) t r =
      t.choose r + (n - t) * t.choose (r - 1) + t.choose (r - 2) := by
  rw [extremalCliqueCount_eq_of_le (by omega) hn]
  have hsub2 : n - (2 * t + 2) + t = n - t - 2 := by omega
  have hr1 : r = (r - 1) + 1 := by omega
  have hr2' : r - 1 = (r - 2) + 1 := by omega
  have hpas : (t + 2).choose r = t.choose r + 2 * t.choose (r - 1) + t.choose (r - 2) := by
    have h1 := Nat.choose_succ_succ (t + 1) (r - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hr1, show t + 1 + 1 = t + 2 by omega] at h1
    have h2 := Nat.choose_succ_succ t (r - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hr1] at h2
    have h3 := Nat.choose_succ_succ t (r - 2)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hr2'] at h3
    omega
  have hnt : n - t = (n - t - 2) + 2 := by omega
  rw [show 2 * t + 2 - t = t + 2 by omega, hsub2, hpas]
  conv_rhs => rw [hnt, Nat.add_mul]
  omega

/-! ### Main large-order uniqueness theorem -/

/-- Large-order sharpness and uniqueness in Luo's clique bound for $2$-connected graphs of bounded
circumference: for every $k \ge 5$ and $2 \le r \le \lfloor (k - 1) / 2 \rfloor + 1$, there exists
a threshold $N$ such that every $2$-vertex-connected $C_{\ge k}$-free graph $G$ on $n \ge N$
vertices satisfies $|K_r(G)| \le f_r(n, k, \lfloor (k - 1) / 2 \rfloor)$, with equality if and
only if $G \cong H_{n, k, \lfloor (k - 1) / 2 \rfloor}$. -/
theorem exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half
    {k r : ℕ} (hk : 5 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ (k - 1) / 2 + 1) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.IsVertexConnected 2 → G.IsLongCycleFree k →
      (G.cliqueFinset r).card ≤
        extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r ∧
      ((G.cliqueFinset r).card =
        extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r ↔
        Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2))) := by
  set t := (k - 1) / 2
  set D := (k - 2) * (k - 2) + 1
  set M := D + t + 3
  refine ⟨max (depthBound (k - t) t M D + 1) (k + k.choose r + 1), ?_⟩
  intro V _ _ G _ hn h2 hcyc
  set n := Fintype.card V
  have hn_depth : depthBound (k - t) t M D < n := by omega
  have hn_large : k + k.choose r + 1 ≤ n := by omega
  have hn_k : k ≤ n := by omega
  have ht2 : 2 ≤ t := by omega
  have hub : (G.cliqueFinset r).card ≤ extremalCliqueCount n k t r := by
    have hluo := card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
      (G := G) hk hn_k hr2 h2 hcyc
    have hmax : max (extremalCliqueCount n k 2 r) (extremalCliqueCount n k t r) =
        extremalCliqueCount n k t r := by
      by_cases ht_eq : t = 2
      · rw [ht_eq, max_self]
      · exact max_eq_right (le_of_lt (extremalCliqueCount_strict_lt_half hk hr2 hr
          (by omega) hn_large))
    exact hluo.trans (by rw [hmax])
  refine ⟨hub, ⟨?_, ?_⟩⟩
  · intro hcard
    classical
    obtain ⟨G', _, hGG', hcyc', hmax'⟩ := exists_maximal_isLongCycleFree G hcyc
    have h2' : G'.IsVertexConnected 2 := by
      rw [isVertexConnected_iff] at h2 ⊢
      refine ⟨h2.1, fun {S} hS u v ↦ ?_⟩
      obtain ⟨w⟩ := h2.2 hS u v
      exact ⟨w.map (⟨id, fun hab ↦ hGG' hab⟩ : G.induce Sᶜ →g G'.induce Sᶜ)⟩
    have hcl_le : (G.cliqueFinset r).card ≤ (G'.cliqueFinset r).card := by
      refine Finset.card_le_card fun s hs ↦ ?_
      rw [mem_cliqueFinset_iff] at hs ⊢
      exact ⟨fun x hx y hy hxy ↦ hGG' (hs.1 hx hy hxy), hs.2⟩
    have hub' : (G'.cliqueFinset r).card ≤ extremalCliqueCount n k t r := by
      have hluo := card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
        (G := G') hk hn_k hr2 h2' hcyc'
      have hmax : max (extremalCliqueCount n k 2 r) (extremalCliqueCount n k t r) =
          extremalCliqueCount n k t r := by
        by_cases ht_eq : t = 2
        · rw [ht_eq, max_self]
        · exact max_eq_right (le_of_lt (extremalCliqueCount_strict_lt_half hk hr2 hr
            (by omega) hn_large))
      exact hluo.trans (by rw [hmax])
    have hcard' : (G'.cliqueFinset r).card = extremalCliqueCount n k t r := by omega
    have hcore_le : (G'.alphaCore t).card ≤ k - t := by
      by_cases hempty : G'.alphaCore t = ∅
      · rw [hempty, Finset.card_empty]; omega
      · have hne : (G'.alphaCore t).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        have hbd := card_alphaCore_le_sub_two_of_maximal hk hn_k h2' hcyc' hmax' hne
        change t + 2 ≤ (G'.alphaCore t).card ∧ (G'.alphaCore t).card ≤ k - 2 at hbd
        by_contra hgt
        set a := k - (G'.alphaCore t).card
        have ha_lt : a < t := by omega
        have hsub_core : G'.alphaCore a = G'.alphaCore t :=
          alphaCore_sub_eq_of_maximal hk hn_k h2' hcyc' hmax' hne
        have hpeel := card_cliqueFinset_le_of_alphaCore G' (α := a) (by omega : 1 ≤ r)
        have hcl_core : (G'.cliqueFinsetOn (G'.alphaCore a) r).card ≤ (k - a).choose r := by
          refine (card_cliqueFinsetOn_le G' (G'.alphaCore a) r).trans ?_
          rw [hsub_core, show k - a = (G'.alphaCore t).card by omega]
        have hcard_a : (G'.alphaCore a).card = k - a := by rw [hsub_core]; omega
        have hle_a : (G'.cliqueFinset r).card ≤ extremalCliqueCount n k a r := by
          rw [extremalCliqueCount_eq_of_le (by omega) hn_k]
          rw [hcard_a] at hpeel
          have hsubEq : n - (k - a) = n - k + a := by omega
          rw [hsubEq] at hpeel
          omega
        have hlt : extremalCliqueCount n k a r < extremalCliqueCount n k t r :=
          extremalCliqueCount_strict_lt_half hk hr2 hr ha_lt hn_large
        omega
    have hcard_on : (G'.cliqueFinsetOn (Finset.univ : Finset V) r).card =
        (k - t).choose r + ((Finset.univ : Finset V).card - (k - t)) * t.choose (r - 1) := by
      rw [card_cliqueFinsetOn_univ, hcard', extremalCliqueCount_eq_of_le (by omega) hn_k,
        Finset.card_univ]
      have hsubEq : n - k + t = n - (k - t) := by omega
      rw [hsubEq]
    obtain ⟨K, m, v, _, hKcard, _, hv_inj, hv_mem, hv_cov, hv_deg⟩ :=
      exists_exact_peeling_order (G := G') hr2 hr (Finset.subset_univ _) hcore_le
        (by rw [Finset.card_univ]; omega) hcard_on
    have hpf' : G'.IsPathGraphFree D :=
      isPathGraphFree_of_isVertexConnected_two_of_isLongCycleFree (by omega) h2' hcyc'
    obtain ⟨A, Y, hAcard, hAY, hYcard, hjoin⟩ :=
      exists_hub_with_many_common_neighbors (G := G') (by omega) hpf' hv_inj
        (fun i ↦ (hv_mem i).2) (fun x ↦ hv_cov x (Finset.mem_univ x)) hv_deg
        (by rw [hKcard]; exact hn_depth)
    by_cases hpar : k = 2 * t + 1
    · have hind := isIndepSet_compl_of_hub_of_isLongCycleFree_odd ht2 h2'
        (hpar ▸ hcyc') hpf' hAcard hAY (by omega : D + t + 2 ≤ Y.card) hjoin
      obtain ⟨c, hcY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      have hcA : c ∉ A := Finset.disjoint_right.mp hAY hcY
      refine exists_iso_extremalSplitGraph_of_subgraph hk hn_k hr2 hr
        (Finset.disjoint_singleton_right.mpr hcA) hAcard (by simp; omega) ?_ hcard
      intro u v huv
      rcases hind u v (hGG' huv) with hu | hv
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
    · have hk_even : k = 2 * t + 2 := by omega
      have hcyc_even : G'.IsLongCycleFree (2 * t + 2) := hk_even ▸ hcyc'
      have hex_pair : ∃ c₀ : (G'.induce (A : Set V)ᶜ).ConnectedComponent,
          ∃ d₁ d₂ : V, d₁ ≠ d₂ ∧ compFinset G' A c₀ = {d₁, d₂} ∧ G'.Adj d₁ d₂ ∧
            (∀ a ∈ A, G'.Adj d₁ a) ∧ (∀ a ∈ A, G'.Adj d₂ a) := by
        by_contra hno
        push Not at hno
        have hcomp_le : ∀ c : (G'.induce (A : Set V)ᶜ).ConnectedComponent,
            (compCliques G' A r c).card ≤ (compFinset G' A c).card * t.choose (r - 1) := by
          intro c
          have hpos : 1 ≤ (compFinset G' A c).card := by
            obtain ⟨⟨v, hvA⟩, rfl⟩ := Quot.exists_rep c
            exact Finset.one_le_card.mpr ⟨v, mem_compFinset_iff.mpr ⟨hvA, rfl⟩⟩
          by_cases h1 : (compFinset G' A c).card = 1
          · rw [← hAcard]; exact card_compCliques_le_of_card_one h1
          · rcases card_eq_two_or_star_indep_of_component_even ht2 h2' hcyc_even hpf' hAcard
              hAY hYcard hjoin (compFinset_disjoint_hub c) (by omega)
              (fun u hu v hv ↦ exists_path_in_compFinset hu hv)
              (fun u hu v huv ↦ compFinset_closed hu huv) with h2card | hstar
            · obtain ⟨d₁, d₂, hd12, hDeq⟩ := Finset.card_eq_two.mp h2card
              have hd12_adj : G'.Adj d₁ d₂ := by
                obtain ⟨p, _, hpD⟩ := exists_path_in_compFinset (by rw [hDeq]; simp : d₁ ∈ _)
                  (by rw [hDeq]; simp : d₂ ∈ _)
                cases p with
                | nil => exact absurd rfl hd12
                | @cons _ w _ hadj p' =>
                  have hwD : w ∈ compFinset G' A c := hpD w (by simp)
                  rw [hDeq, Finset.mem_insert, Finset.mem_singleton] at hwD
                  rcases hwD with rfl | rfl
                  · exact absurd hadj (G'.loopless.irrefl _)
                  · exact hadj
              have hnotfull := hno c d₁ d₂ hd12 hDeq hd12_adj
              by_cases hall1 : ∀ a ∈ A, G'.Adj d₁ a
              · rw [← hAcard]
                exact card_compCliques_le_of_not_fully_joined_pair hr2 (by omega) hd12.symm
                  (by rw [hDeq, Finset.pair_comm]) (hnotfull hall1)
              · push Not at hall1
                rw [← hAcard]
                exact card_compCliques_le_of_not_fully_joined_pair hr2 (by omega) hd12 hDeq hall1
            · obtain ⟨a₁, _, c₁, hc₁, hst, hind⟩ := hstar
              rw [← hAcard]
              exact card_compCliques_le_of_star_indep (by omega) hc₁ hst hind
        have htot : (G'.cliqueFinset r).card ≤
            t.choose r + (n - t) * t.choose (r - 1) := by
          rw [card_cliqueFinset_eq_on_add_sum_comp (A := A)]
          have hA_cl : (G'.cliqueFinsetOn A r).card ≤ t.choose r := by
            rw [← hAcard]; exact card_cliqueFinsetOn_le G' A r
          have hsum : (∑ c : (G'.induce (A : Set V)ᶜ).ConnectedComponent,
              (compCliques G' A r c).card) ≤ (n - t) * t.choose (r - 1) := by
            calc ∑ c, (compCliques G' A r c).card
                ≤ ∑ c, (compFinset G' A c).card * t.choose (r - 1) :=
                  Finset.sum_le_sum fun c _ ↦ hcomp_le c
              _ = (∑ c, (compFinset G' A c).card) * t.choose (r - 1) := (Finset.sum_mul ..).symm
              _ = (n - t) * t.choose (r - 1) := by rw [sum_card_compFinset, hAcard]
          omega
        have heven : extremalCliqueCount n (2 * t + 2) t r =
            t.choose r + (n - t) * t.choose (r - 1) + t.choose (r - 2) :=
          extremalCliqueCount_even_eq ht2 hr2 (by omega)
        have hpos_ch : 1 ≤ t.choose (r - 2) := Nat.choose_pos (by omega)
        rw [hk_even] at hcard'
        omega
      obtain ⟨c₀, d₁, d₂, hd12, hDeq, hd12_adj, hd1join, hd2join⟩ := hex_pair
      have hother_one : ∀ c : (G'.induce (A : Set V)ᶜ).ConnectedComponent,
          c ≠ c₀ → (compFinset G' A c).card ≤ 1 := by
        intro c hne
        by_contra hgt1
        obtain ⟨_, _, a₁, a₂, p, _, _, _, ha₁, ha₂, ha₁₂, _, _, hp, hplen, hpint⟩ :=
          exists_hub_path_of_component h2' (by omega : 2 ≤ A.card) (compFinset_disjoint_hub c)
            (by omega) (fun u hu v hv ↦ exists_path_in_compFinset hu hv)
            (fun u hu v huv ↦ compFinset_closed hu huv)
        have hd1A : d₁ ∉ A :=
          Finset.disjoint_left.mp (compFinset_disjoint_hub c₀) (by rw [hDeq]; simp)
        have hd2A : d₂ ∉ A :=
          Finset.disjoint_left.mp (compFinset_disjoint_hub c₀) (by rw [hDeq]; simp)
        have hd1p : d₁ ∉ p.support := fun hmem ↦ by
          have h1 : d₁ ≠ a₁ := fun h ↦ hd1A (h ▸ ha₁)
          have h2 : d₁ ≠ a₂ := fun h ↦ hd1A (h ▸ ha₂)
          exact Finset.disjoint_left.mp (compFinset_disjoint_of_ne hne)
            (hpint d₁ hmem h1 h2) (by rw [hDeq]; simp)
        have hd2p : d₂ ∉ p.support := fun hmem ↦ by
          have h1 : d₂ ≠ a₁ := fun h ↦ hd2A (h ▸ ha₁)
          have h2 : d₂ ≠ a₂ := fun h ↦ hd2A (h ▸ ha₂)
          exact Finset.disjoint_left.mp (compFinset_disjoint_of_ne hne)
            (hpint d₂ hmem h1 h2) (by rw [hDeq]; simp)
        have hpA : ∀ x ∈ p.support, x ∈ A → x = a₁ ∨ x = a₂ := fun x hxp hxA ↦ by
          by_contra hne'
          push Not at hne'
          exact Finset.disjoint_left.mp (compFinset_disjoint_hub c)
            (hpint x hxp hne'.1 hne'.2) hxA
        exact not_fully_joined_pair_and_hub_path_even ht2 hAcard hAY hYcard hjoin hpf' hcyc_even
          hd1A hd2A hd12_adj hd1join hd2join ha₁ ha₂ ha₁₂ hp hplen hpA hd1p hd2p
      let C := compFinset G' A c₀
      have hCcard : C.card = k - 2 * t := by
        rw [show C = {d₁, d₂} from hDeq, Finset.card_pair hd12]; omega
      refine exists_iso_extremalSplitGraph_of_subgraph hk hn_k hr2 hr
        (compFinset_disjoint_hub c₀).symm hAcard hCcard ?_ hcard
      intro u v huv
      by_cases huA : u ∈ A
      · exact Or.inl huA
      · by_cases hvA : v ∈ A
        · exact Or.inr (Or.inl hvA)
        · right; right
          let c := (G'.induce (A : Set V)ᶜ).connectedComponentMk ⟨u, huA⟩
          have huC : u ∈ compFinset G' A c := mem_compFinset_iff.mpr ⟨huA, rfl⟩
          have hvC : v ∈ compFinset G' A c := by
            rcases compFinset_closed huC (hGG' huv) with hvA' | hvC'
            · exact absurd hvA' hvA
            · exact hvC'
          have hcc0 : c = c₀ := by
            by_contra hne
            have hle1 := hother_one c hne
            have hge2 : 2 ≤ (compFinset G' A c).card := by
              have hsub : ({u, v} : Finset V) ⊆ compFinset G' A c := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              exact (Finset.card_pair (G.ne_of_adj huv)).symm.trans_le (Finset.card_le_card hsub)
            omega
          rw [hcc0] at huC hvC
          exact ⟨huC, hvC⟩
  · rintro ⟨e⟩
    rw [card_cliqueFinset_eq_of_iso e r]
    exact card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)

end SimpleGraph
