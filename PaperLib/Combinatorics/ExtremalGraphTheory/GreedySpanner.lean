/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.Positivity

/-!
# Moore Edge Bound and Greedy `(2k - 1)`-Spanners for Finite Simple Graphs

This module proves the Moore-type upper bound on the edge count of finite graphs of girth at least
`2k + 1` and constructs greedy `(2k - 1)`-spanners of any finite simple graph.

## Main declarations

* `SimpleGraph.card_edgeFinset_le_of_le_egirth`: any finite simple graph `H` on `V` with
  `(2 * k + 1 : ℕ∞) ≤ H.egirth` (`1 ≤ k`) satisfies
  `(H.edgeFinset.card : ℝ) ≤ Fintype.card V + (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ))`.
* `SimpleGraph.exists_spanner_le_of_pos`: every finite simple graph `G` admits a spanning
  subgraph `H ≤ G` with `(2 * k + 1 : ℕ∞) ≤ H.egirth` such that every edge of `G` has endpoints
  connected by a walk of length at most `2 * k - 1` in `H`.
-/

public section

namespace SimpleGraph

private def pathWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) → V),
      (∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) → G.Walk (f 0) (f (Fin.last m))
  | 0, _, _ => .nil
  | _ + 1, f, hadj =>
    Walk.cons (show G.Adj (f 0) (f (Fin.succ 0)) from hadj 0)
      (pathWalk (fun i ↦ f i.succ) (fun i ↦ hadj i.succ))

private lemma length_pathWalk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) :
    (pathWalk f hadj).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Walk.cons _ (pathWalk (fun i ↦ f i.succ) (fun i ↦ hadj i.succ))).length = m + 1
    rw [Walk.length_cons, ih]

private lemma support_pathWalk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) :
    (pathWalk f hadj).support = List.ofFn f := by
  induction m with
  | zero =>
    change [f 0] = List.ofFn f
    rw [List.ofFn_succ, List.ofFn_zero]
  | succ m ih =>
    change (Walk.cons _ (pathWalk (fun i ↦ f i.succ) (fun i ↦ hadj i.succ))).support =
      List.ofFn f
    rw [Walk.support_cons, ih]
    exact (List.ofFn_succ (f := f)).symm

private lemma isPath_pathWalk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ))
    (hinj : Function.Injective f) : (pathWalk f hadj).IsPath :=
  Walk.IsPath.mk' (by rw [support_pathWalk, List.nodup_ofFn]; exact hinj)

private lemma mem_edges_pathWalk_iff {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ))
    (e : Sym2 V) :
    e ∈ (pathWalk f hadj).edges ↔ ∃ i : Fin m, e = s(f i.castSucc, f i.succ) := by
  induction m with
  | zero => simp [pathWalk]
  | succ m ih =>
    change e ∈ (Walk.cons (hadj 0)
      (pathWalk (fun i ↦ f i.succ) (fun i ↦ hadj i.succ))).edges ↔ _
    rw [Walk.edges_cons, List.mem_cons, ih, Fin.exists_fin_succ]
    rfl

private lemma exists_high_minDegree_subset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (hcard : d * Fintype.card V < H.edgeFinset.card) :
    ∃ T : Finset V, T.Nonempty ∧ ∀ v ∈ T, d < (T.filter fun u ↦ H.Adj v u).card := by
  classical
  have haux : ∀ S : Finset V,
      (∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter fun u ↦ H.Adj v u).card ≤ d) →
      (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card ≤ d * S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hno
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · have hempty : (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (∅ : Finset V)) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
          rw [Finset.mem_filter] at he
          exact Sym2.ind (fun v _ h ↦ Finset.notMem_empty v (h v (by simp))) e he.2
        rw [hempty]
        simp
      · obtain ⟨v, hvS, hvdeg⟩ := hno S Set.Subset.rfl hSne
        have hih := ih (S.erase v) (Finset.erase_ssubset hvS)
          (fun T hTS hTne ↦ hno T (hTS.trans (Finset.erase_subset v S)) hTne)
        have hpart :
            (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S).card ≤
              (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S.erase v).card +
                (S.filter fun u ↦ H.Adj v u).card := by
          have hunion :
              (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S) ⊆
                (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S.erase v) ∪
                  ((S.filter fun u ↦ H.Adj v u).image fun u ↦ s(v, u)) := by
            intro e he
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image,
              mem_edgeFinset] at he ⊢
            by_cases hve : v ∈ e
            · refine Or.inr ?_
              induction e using Sym2.ind with
              | _ a b =>
                simp only [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact ⟨b, ⟨he.2 b (by simp), he.1⟩, rfl⟩
                · exact ⟨a, ⟨he.2 a (by simp), he.1.symm⟩, Sym2.eq_swap⟩
            · refine Or.inl ⟨he.1, fun w hw ↦ ?_⟩
              exact Finset.mem_erase.mpr ⟨fun h ↦ hve (h ▸ hw), he.2 w hw⟩
          refine (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans ?_)
          exact Nat.add_le_add_left Finset.card_image_le _
        have hS_eq : S.card = (S.erase v).card + 1 :=
          (Finset.card_erase_add_one hvS).symm
        calc
          (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S).card
              ≤ (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S.erase v).card +
                  (S.filter fun u ↦ H.Adj v u).card := hpart
          _ ≤ d * (S.erase v).card + d := Nat.add_le_add hih hvdeg
          _ = d * S.card := by rw [hS_eq, Nat.mul_add, Nat.mul_one]
  by_contra hcon
  push Not at hcon
  have hle := haux Finset.univ fun T _ hTne ↦ hcon T hTne
  have hall : (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) =
      H.edgeFinset := by
    ext e; simp
  rw [hall, Finset.card_univ] at hle
  omega

private lemma card_paths_ge_of_egirth {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k d m : ℕ}
    (hm : m ≤ k) (r : V)
    (hdeg : ∀ v : V, d + 1 ≤ (H.neighborFinset v).card)
    (hgirth : (2 * k + 1 : ℕ∞) ≤ H.egirth) :
    d ^ (m - 1) * (if m = 0 then 1 else d + 1) ≤
      (Finset.univ.filter fun f : Fin (m + 1) → V ↦
        f 0 = r ∧ (∀ i : Fin m, H.Adj (f i.castSucc) (f i.succ)) ∧
          Function.Injective f).card := by
  classical
  let P : (n : ℕ) → Finset (Fin (n + 1) → V) := fun n ↦
    Finset.univ.filter fun f : Fin (n + 1) → V ↦
      f 0 = r ∧ (∀ i : Fin n, H.Adj (f i.castSucc) (f i.succ)) ∧ Function.Injective f
  suffices hmain : ∀ m ≤ k, d ^ (m - 1) * (if m = 0 then 1 else d + 1) ≤ (P m).card from
    hmain m hm
  have hP0 : 1 ≤ (P 0).card := by
    refine Finset.card_pos.mpr ⟨fun _ ↦ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩⟩
    · intro i; exact i.elim0
    · intro i j _; exact Fin.eq_zero i |>.trans (Fin.eq_zero j).symm
  have hP1 : d + 1 ≤ (P 1).card := by
    let emb : (H.neighborFinset r) → Fin (1 + 1) → V := fun u i ↦ if i = 0 then r else u.1
    have hemb_mem (u : H.neighborFinset r) : emb u ∈ P 1 := by
      have hadj : H.Adj r u.1 := (mem_neighborFinset H r u.1).mp u.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i; exact hadj
      · fin_cases i <;> fin_cases j <;> simp only [emb] at hij <;> try rfl
        · exact False.elim (hadj.ne hij)
        · exact False.elim (hadj.ne hij.symm)
    have hemb_inj : Function.Injective emb := by
      intro u₁ u₂ h
      ext
      have h1 := congr_fun h 1
      simpa [emb] using h1
    have hcard_le : Fintype.card (H.neighborFinset r) ≤ Fintype.card (P 1) :=
      Fintype.card_le_of_injective (fun u ↦ ⟨emb u, hemb_mem u⟩)
        fun u₁ u₂ h ↦ hemb_inj (congr_arg Subtype.val h)
    rw [Fintype.card_coe, Fintype.card_coe] at hcard_le
    exact (hdeg r).trans hcard_le
  have hstep : ∀ n : ℕ, 1 ≤ n → n < k → d * (P n).card ≤ (P (n + 1)).card := by
    intro n hn1 hnk
    let stepSet := Σ f : P n,
      (((H.neighborFinset (f.1 (Fin.last n))).erase (f.1 ⟨n - 1, by omega⟩)) : Finset V)
    have hcard_step : d * (P n).card ≤ Fintype.card stepSet := by
      rw [Fintype.card_sigma, mul_comm, Finset.sum_coe_sort_eq_attach]
      calc
        (P n).card * d = ∑ _ ∈ (P n).attach, d := by simp
        _ ≤ ∑ f ∈ (P n).attach,
            Fintype.card
              ↥((H.neighborFinset (f.1 (Fin.last n))).erase (f.1 ⟨n - 1, by omega⟩)) :=
          Finset.sum_le_sum fun f _ ↦ by
            rw [Fintype.card_coe]
            have := hdeg (f.1 (Fin.last n))
            have hcard_erase := Finset.pred_card_le_card_erase (a := f.1 ⟨n - 1, by omega⟩)
              (s := H.neighborFinset (f.1 (Fin.last n)))
            omega
    let mapFn : stepSet → P (n + 1) := fun ⟨⟨f, hfmem⟩, ⟨u, humem⟩⟩ ↦ by
      have hf := (Finset.mem_filter.mp hfmem).2
      have hu_er := Finset.mem_erase.mp humem
      have hu_ne_prev : u ≠ f ⟨n - 1, by omega⟩ := hu_er.1
      have hu_adj : H.Adj (f (Fin.last n)) u := (mem_neighborFinset H _ _).mp hu_er.2
      let f' : Fin (n + 2) → V := Fin.snoc f u
      have hf'_zero : f' 0 = r := by
        rw [← Fin.castSucc_zero (n := n + 1)]
        simpa [f', Fin.snoc_castSucc] using hf.1
      have hf'_adj : ∀ i : Fin (n + 1), H.Adj (f' i.castSucc) (f' i.succ) := by
        intro i
        induction i using Fin.lastCases with
        | last =>
          have hcs : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
          have hsu : (Fin.last n).succ = Fin.last (n + 1) := rfl
          rw [hcs, hsu]
          simpa [f', Fin.snoc_castSucc, Fin.snoc_last] using hu_adj
        | cast j =>
          dsimp only [f']
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hf.2.1 j
      have hf'_inj : Function.Injective f' := by
        have hnotin : ∀ j : Fin (n + 1), f j ≠ u := by
          intro j hju
          rcases eq_or_ne j (Fin.last n) with rfl | hjlast
          · exact hu_adj.ne hju
          · have hj_lt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              fun h ↦ hjlast (Fin.ext h)
            have hj_lt_pred : j.val < n - 1 := by
              refine Nat.lt_of_le_of_ne (by omega) fun h ↦ hu_ne_prev ?_
              rw [← hju]; congr 1; exact Fin.ext h
            let d' : ℕ := n - j.val
            have hd'_ge : 2 ≤ d' := by omega
            let g : Fin (d' + 1) → V := fun t ↦ f ⟨j.val + t.val, by omega⟩
            have hg_adj : ∀ t : Fin d', H.Adj (g t.castSucc) (g t.succ) := fun t ↦ by
              let idx : Fin n := ⟨j.val + t.val, by omega⟩
              have h1 : f ⟨j.val + t.castSucc.val, by omega⟩ = f idx.castSucc :=
                congrArg f (Fin.ext rfl)
              have h2 : f ⟨j.val + t.succ.val, by omega⟩ = f idx.succ :=
                congrArg f (Fin.ext (by simp [idx]; omega))
              dsimp only [g]
              rw [h1, h2]
              exact hf.2.1 idx
            have hg_inj : Function.Injective g := fun t₁ t₂ ht ↦ by
              have hidx := hf.2.2 ht
              exact Fin.ext (by simp only [Fin.mk.injEq] at hidx; omega)
            have hg0 : g 0 = u := by dsimp [g]; simp [← hju]
            have hglast : g (Fin.last d') = f (Fin.last n) := by
              dsimp [g]; congr 1; exact Fin.ext (by simp [d']; omega)
            let p : H.Walk u (f (Fin.last n)) := (pathWalk g hg_adj).copy hg0 hglast
            have hp_path : p.IsPath := by
              simpa [p] using isPath_pathWalk g hg_adj hg_inj
            have hp_not_mem : s(f (Fin.last n), u) ∉ p.edges := by
              rw [Walk.edges_copy, mem_edges_pathWalk_iff]
              rintro ⟨t, ht⟩
              have ht' : s(f (Fin.last n), u) = s(g t.castSucc, g t.succ) := ht
              rw [← hglast, ← hg0, Sym2.eq_iff] at ht'
              rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have e1 := hg_inj h1; have e2 := hg_inj h2
                simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_castSucc,
                  Fin.val_succ] at e1 e2
                omega
              · have e1 := hg_inj h1; have e2 := hg_inj h2
                simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_castSucc,
                  Fin.val_succ] at e1 e2
                omega
            let cyc : H.Walk (f (Fin.last n)) (f (Fin.last n)) := Walk.cons hu_adj p
            have hcyc : cyc.IsCycle := (Walk.cons_isCycle_iff p hu_adj).mpr ⟨hp_path, hp_not_mem⟩
            have hlen : cyc.length ≤ 2 * k := by
              simp only [cyc, Walk.length_cons, p, Walk.length_copy, length_pathWalk]
              omega
            have hle := hcyc.egirth_le_length
            have htot : (2 * k + 1 : ℕ∞) ≤ (cyc.length : ℕ∞) := hgirth.trans hle
            have hnat : 2 * k + 1 ≤ cyc.length := Nat.cast_le.mp htot
            omega
        intro a b hab
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => rfl
          | cast b =>
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hnotin b hab.symm)
        | cast a =>
          induction b using Fin.lastCases with
          | last =>
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hnotin a hab)
          | cast b =>
            simp only [f', Fin.snoc_castSucc] at hab
            exact congr_arg Fin.castSucc (hf.2.2 hab)
      exact ⟨f', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'_zero, hf'_adj, hf'_inj⟩⟩
    have hmap_inj : Function.Injective mapFn := by
      rintro ⟨⟨f₁, hf1⟩, ⟨u₁, hu1⟩⟩ ⟨⟨f₂, hf2⟩, ⟨u₂, hu2⟩⟩ heq
      dsimp only [mapFn] at heq
      have hfun := congr_arg Subtype.val heq
      change (Fin.snoc f₁ u₁ : Fin (n + 2) → V) = Fin.snoc f₂ u₂ at hfun
      have hf_eq : f₁ = f₂ := funext fun j ↦ by
        have := congr_fun hfun j.castSucc
        simpa [Fin.snoc_castSucc] using this
      have hu_eq : u₁ = u₂ := by
        have := congr_fun hfun (Fin.last (n + 1))
        simpa [Fin.snoc_last] using this
      subst hf_eq hu_eq
      rfl
    have hcard_map : Fintype.card stepSet ≤ Fintype.card (P (n + 1)) :=
      Fintype.card_le_of_injective mapFn hmap_inj
    rw [Fintype.card_coe] at hcard_map
    exact hcard_step.trans hcard_map
  intro m hm
  induction m with
  | zero => simpa using hP0
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm_ne
    · simpa using hP1
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
      have hmlt : m < k := Nat.lt_of_succ_le hm
      have hih := ih hmlt.le
      simp only [hm_ne, ↓reduceIte] at hih
      simp only [add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one]
      calc
        d ^ m * (d + 1) = d * (d ^ (m - 1) * (d + 1)) := by
          cases m with
          | zero => omega
          | succ m' => simp [pow_succ]; ring
        _ ≤ d * (P m).card := Nat.mul_le_mul_left d hih
        _ ≤ (P (m + 1)).card := hstep m hm1 hmlt

/-- **Moore-type edge bound for high-girth graphs**: any finite simple graph `H` on `V` with
extended girth at least `2 * k + 1` (`1 ≤ k`) satisfies
`(H.edgeFinset.card : ℝ) ≤ Fintype.card V + (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ))`. -/
theorem card_edgeFinset_le_of_le_egirth {V : Type*} [Fintype V] (H : SimpleGraph V)
    [Fintype H.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hgirth : (2 * k + 1 : ℕ∞) ≤ H.egirth) :
    (H.edgeFinset.card : ℝ) ≤ Fintype.card V + (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  classical
  let n : ℕ := Fintype.card V
  by_cases hle : H.edgeFinset.card ≤ n
  · calc
      (H.edgeFinset.card : ℝ) ≤ n := Nat.cast_le.mpr hle
      _ ≤ n + (n : ℝ) ^ (1 + 1 / (k : ℝ)) := le_add_of_nonneg_right (by positivity)
  · have hlt : n < H.edgeFinset.card := Nat.lt_of_not_ge hle
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn : n = 0 := Nat.le_zero.mp (not_lt.mp hn0)
      have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hempty : H.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e ↦
        Sym2.ind (fun v _ ↦ hVempty.elim v) e
      simp [hempty] at hlt
    let d : ℕ := (H.edgeFinset.card - 1) / n
    have hd_pos : 1 ≤ d := (Nat.le_div_iff_mul_le hn_pos).mpr (by omega)
    have hcard_gt : d * n < H.edgeFinset.card := by
      have hdiv : d * n ≤ H.edgeFinset.card - 1 := Nat.div_mul_le_self (H.edgeFinset.card - 1) n
      omega
    have hcard_le_next : H.edgeFinset.card ≤ (d + 1) * n := by
      have hdiv : H.edgeFinset.card - 1 < (d + 1) * n := by
        rw [Nat.add_one_mul]
        exact Nat.lt_div_mul_add hn_pos
      omega
    obtain ⟨T, hTne, hTdeg⟩ := exists_high_minDegree_subset H d (by convert hcard_gt)
    let r : T := ⟨Classical.choose hTne, Classical.choose_spec hTne⟩
    let H' : SimpleGraph T := H.induce (T : Set V)
    have hgirth' : (2 * k + 1 : ℕ∞) ≤ H'.egirth := by
      refine le_egirth.mpr fun u w hw ↦ ?_
      have hw_map :
          (w.map (SimpleGraph.Embedding.induce (G := H) (T : Set V)).toHom).IsCycle :=
        hw.map (SimpleGraph.Embedding.induce (G := H) (T : Set V)).injective
      have htot := hgirth.trans hw_map.egirth_le_length
      rwa [Walk.length_map] at htot
    have hdeg' : ∀ v : T, d + 1 ≤ (H'.neighborFinset v).card := fun v ↦ by
      have h1 := hTdeg v.1 v.2
      let S := T.filter fun u ↦ H.Adj v.1 u
      have hinj : Function.Injective
          (fun u : S ↦ (⟨⟨u.1, (Finset.mem_filter.mp u.2).1⟩, by
            simp only [mem_neighborFinset, H', SimpleGraph.induce_adj]
            exact (Finset.mem_filter.mp u.2).2⟩ : H'.neighborFinset v)) := fun a b hab ↦
        Subtype.ext (congr_arg (fun x ↦ x.1.1) hab)
      have hsub_le : S.card ≤ (H'.neighborFinset v).card := by
        rw [← Fintype.card_coe S, ← Fintype.card_coe (H'.neighborFinset v)]
        exact Fintype.card_le_of_injective _ hinj
      exact (Nat.succ_le_of_lt h1).trans hsub_le
    have hpaths := card_paths_ge_of_egirth H' le_rfl r hdeg' hgirth'
    let P_k := Finset.univ.filter fun f : Fin (k + 1) → T ↦
      f 0 = r ∧ (∀ i : Fin k, H'.Adj (f i.castSucc) (f i.succ)) ∧ Function.Injective f
    have hend_inj : Set.InjOn (fun f : Fin (k + 1) → T ↦ f (Fin.last k)) (P_k : Set _) := by
      intro f₁ hf1 f₂ hf2 heq
      rcases Finset.mem_filter.mp hf1 with ⟨_, hf1₀, hf1_adj, hf1_inj⟩
      rcases Finset.mem_filter.mp hf2 with ⟨_, hf2₀, hf2_adj, hf2_inj⟩
      by_contra hne
      let w₁ : H'.Walk r (f₁ (Fin.last k)) := (pathWalk f₁ hf1_adj).copy hf1₀ rfl
      let w₂ : H'.Walk r (f₁ (Fin.last k)) := (pathWalk f₂ hf2_adj).copy hf2₀ heq.symm
      have hw1_path : w₁.IsPath := by simpa [w₁] using isPath_pathWalk f₁ hf1_adj hf1_inj
      have hw2_path : w₂.IsPath := by simpa [w₂] using isPath_pathWalk f₂ hf2_adj hf2_inj
      have hw_ne : w₁ ≠ w₂ := by
        intro hw_eq
        have hsupp : w₁.support = w₂.support := congr_arg Walk.support hw_eq
        simp only [w₁, w₂, Walk.support_copy, support_pathWalk, List.ofFn_inj] at hsupp
        exact hne hsupp
      obtain ⟨_, _, _, c, hc, hclen⟩ :=
        Walk.IsPath.exists_isCycle_length_le_add_of_ne hw1_path hw2_path hw_ne
      have hlen1 : w₁.length = k := by simp [w₁, length_pathWalk]
      have hlen2 : w₂.length = k := by simp [w₂, length_pathWalk]
      have hctot : (2 * k + 1 : ℕ∞) ≤ (c.length : ℕ∞) := hgirth'.trans hc.egirth_le_length
      have hnat : 2 * k + 1 ≤ c.length := Nat.cast_le.mp hctot
      omega
    have hPk_le_T : P_k.card ≤ T.card := by
      calc
        P_k.card ≤ (Finset.univ : Finset T).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hend_inj
        _ = T.card := Fintype.card_coe T
    have hT_le_n : T.card ≤ n := T.card_le_univ
    have hk_ne : k ≠ 0 := by omega
    have hpow_lt : d ^ k < n := by
      simp only [hk_ne, ↓reduceIte] at hpaths
      have hd_lt : d ^ k < d ^ (k - 1) * (d + 1) := by
        have : d ^ (k - 1) * d < d ^ (k - 1) * (d + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) (pow_pos hd_pos _)
        have hpow_eq : d ^ (k - 1) * d = d ^ k := by
          rw [← pow_succ]; congr 1; omega
        exact hpow_eq ▸ this
      exact hd_lt.trans_le (hpaths.trans (hPk_le_T.trans hT_le_n))
    have hd_rpow : (d : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hdk : (d : ℝ) ^ (k : ℝ) < (n : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hpow_lt
      calc
        (d : ℝ) = ((d : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
        _ < (n : ℝ) ^ (1 / (k : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) hdk (one_div_pos.mpr hk_pos)
    calc
      (H.edgeFinset.card : ℝ) ≤ ((d + 1 : ℕ) * n : ℕ) := by exact_mod_cast hcard_le_next
      _ = (d : ℝ) * n + n := by push_cast; ring
      _ ≤ (n : ℝ) ^ (1 / (k : ℝ)) * n + n := by gcongr
      _ = n + (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
        rw [Real.rpow_add (Nat.cast_pos.mpr hn_pos), Real.rpow_one]
        ring

/-- **Greedy `(2k - 1)`-spanner existence**: every finite simple graph `G` on `V` admits a
spanning subgraph `H ≤ G` with `(2 * k + 1 : ℕ∞) ≤ H.egirth` such that every edge of `G` has
endpoints joined by a walk of length at most `2 * k - 1` in `H`. -/
theorem exists_spanner_le_of_pos {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (2 * k + 1 : ℕ∞) ≤ H.egirth ∧
      ∀ u v : V, G.Adj u v → ∃ p : H.Walk u v, p.length ≤ 2 * k - 1 := by
  classical
  have := Fintype.ofFinite V
  let valid : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ H ≤ G ∧ (2 * k + 1 : ℕ∞) ≤ H.egirth
  have hbot : (⊥ : SimpleGraph V) ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, by simp [egirth_bot]⟩
  obtain ⟨H, hHmem, hHmax⟩ := Finset.exists_max_image valid (fun H ↦ H.edgeSet.ncard) ⟨⊥, hbot⟩
  rcases Finset.mem_filter.mp hHmem with ⟨_, hHG, hHgirth⟩
  refine ⟨H, hHG, hHgirth, fun u v huv ↦ ?_⟩
  by_cases hHuv : H.Adj u v
  · exact ⟨Walk.cons hHuv .nil, by simp; omega⟩
  · let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hH'_le : H' ≤ G := sup_le hHG fun a b hab ↦ by
      simp only [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    have hH_lt : H.edgeSet.ncard < H'.edgeSet.ncard := by
      have hss : H.edgeSet ⊂ H'.edgeSet := by
        refine ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
        · simp only [H', edgeSet_sup, Set.mem_union]
          exact Or.inl he
        · have hm : s(u, v) ∈ H'.edgeSet := by
            change H'.Adj u v
            exact Or.inr ⟨Set.mem_singleton _, huv.ne⟩
          rw [← heq] at hm
          exact hHuv hm
      exact Set.ncard_lt_ncard hss (Set.toFinite _)
    have hnot_valid : H' ∉ valid := fun hmem ↦ hH_lt.not_ge (hHmax H' hmem)
    have hnot_girth : ¬ (2 * k + 1 : ℕ∞) ≤ H'.egirth := fun hle ↦
      hnot_valid (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'_le, hle⟩)
    rw [le_egirth] at hnot_girth
    push Not at hnot_girth
    obtain ⟨w, c, hc, hclen⟩ := hnot_girth
    have hclen_le : c.length ≤ 2 * k := by
      have hnat : c.length < 2 * k + 1 := ENat.natCast_lt_natCast.mp hclen
      omega
    have he_mem : s(u, v) ∈ c.edges := by
      by_contra hnot
      have hsub : ∀ e ∈ c.edges, e ∈ H.edgeSet := fun e he ↦ by
        have he' := c.edges_subset_edgeSet he
        simp only [H', edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
          Set.mem_singleton_iff] at he'
        rcases he' with h | h
        · exact h
        · exact False.elim (hnot (h.1 ▸ he))
      let cH : H.Walk w w := c.transfer H hsub
      have hcH : cH.IsCycle := hc.transfer hsub
      have htot := hHgirth.trans hcH.egirth_le_length
      have hnat : 2 * k + 1 ≤ cH.length := Nat.cast_le.mp htot
      have hlen : cH.length = c.length := Walk.length_transfer c hsub
      omega
    have hu_supp : u ∈ c.support := c.fst_mem_support_of_mem_edges he_mem
    let c₀ : H'.Walk u u := c.rotate u hu_supp
    have hc₀ : c₀.IsCycle := hc.rotate hu_supp
    have hc₀_len : c₀.length = c.length := Walk.length_rotate c u hu_supp
    have hc₀_edges : s(u, v) ∈ c₀.edges := (Walk.rotate_edges c u hu_supp).mem_iff.mpr he_mem
    cases hcase : c₀ with
    | nil => exact False.elim (hc₀.not_nil (by simp [hcase]))
    | @cons _ y _ hadj p =>
      have hp_supp_nodup : p.support.Nodup := by
        have hsn := hc₀.support_nodup
        rw [hcase, Walk.support_cons, List.tail_cons] at hsn
        exact hsn
      by_cases hy : y = v
      · subst hy
        have hp_not_mem : s(u, y) ∉ p.edges := by
          have hed := hc₀.edges_nodup
          rw [hcase, Walk.edges_cons, List.nodup_cons] at hed
          exact hed.1
        have hp_sub : ∀ e ∈ p.reverse.edges, e ∈ H.edgeSet := fun e he ↦ by
          rw [Walk.edges_reverse, List.mem_reverse] at he
          have he' := p.edges_subset_edgeSet he
          simp only [H', edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
            Set.mem_singleton_iff] at he'
          rcases he' with h | h
          · exact h
          · exact False.elim (hp_not_mem (h.1 ▸ he))
        refine ⟨p.reverse.transfer H hp_sub, ?_⟩
        rw [Walk.length_transfer, Walk.length_reverse]
        have : c₀.length = p.length + 1 := by simp [hcase]
        omega
      · have hp_edges : s(u, v) ∈ p.edges := by
          rw [hcase, Walk.edges_cons, List.mem_cons] at hc₀_edges
          rcases hc₀_edges with h | h
          · exfalso
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hy h2.symm
            · exact hadj.ne h1
          · exact h
        have hpr_edges : s(u, v) ∈ p.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact hp_edges
        have hpr_nodup : p.reverse.support.Nodup := by
          rw [Walk.support_reverse, List.nodup_reverse]; exact hp_supp_nodup
        cases hpr : p.reverse with
        | nil => simp [hpr] at hpr_edges
        | @cons _ z _ h₁ q =>
          have hq_not_u : u ∉ q.support := by
            have hn := hpr_nodup
            rw [hpr, Walk.support_cons, List.nodup_cons] at hn
            exact hn.1
          have hq_not_mem : s(u, v) ∉ q.edges := fun hm ↦
            hq_not_u (q.fst_mem_support_of_mem_edges hm)
          have hzv : z = v := by
            rw [hpr, Walk.edges_cons, List.mem_cons] at hpr_edges
            rcases hpr_edges with heq | hm
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2.symm
              · exact False.elim (h₁.ne h1)
            · exact False.elim (hq_not_mem hm)
          subst hzv
          let w' : H'.Walk u z := (q.concat hadj.symm).reverse
          have hw_not_mem : s(u, z) ∉ w'.edges := by
            rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_concat, List.concat_eq_append,
              List.mem_append, List.mem_singleton]
            rintro (hm | heq)
            · exact hq_not_mem hm
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hadj.ne h1
              · exact hy h2.symm
          have hw_sub : ∀ e ∈ w'.edges, e ∈ H.edgeSet := fun e he ↦ by
            have he' := w'.edges_subset_edgeSet he
            simp only [H', edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
              Set.mem_singleton_iff] at he'
            rcases he' with h | h
            · exact h
            · exact False.elim (hw_not_mem (h.1 ▸ he))
          refine ⟨w'.transfer H hw_sub, ?_⟩
          rw [Walk.length_transfer]
          have hlen_w : w'.length = q.length + 1 := by simp [w']
          have hlen_pr : p.reverse.length = q.length + 1 := by simp [hpr]
          have hlen_c0 : c₀.length = p.length + 1 := by simp [hcase]
          rw [Walk.length_reverse] at hlen_pr
          omega

end SimpleGraph
