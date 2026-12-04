/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# König's Odd-Cycle Characterization of Bipartite Graphs and Shortest Induced Odd Cycles

Establishes König's characterization of bipartite (`2`-colorable) simple graphs over arbitrary
vertex types `V : Type*` together with the existence of a chordless shortest odd cycle in every
non-bipartite graph under standard Lean axioms:

1. **Shortest induced odd cycle**
   (`SimpleGraph.exists_shortest_odd_inducedCycle_of_not_isBipartite`): every non-bipartite graph
   `G : SimpleGraph V` admits a minimum index `m : ℕ` such that `G` contains an induced odd cycle
   `cycleGraph (2 * m + 3) ↪g G` (`G.HasInducedCycle (2 * m + 3)`), while containing no subgraph
   copy of `cycleGraph (2 * j + 3)` for any `j < m`.
2. **König's theorem** (`SimpleGraph.isBipartite_iff_forall_odd_cycleGraph_free`,
   `SimpleGraph.isBipartite_iff_forall_not_hasInducedCycle_odd`): a simple graph `G` is bipartite
   if and only if it contains no odd cycle, and if and only if it contains no induced odd cycle.
3. **Edge-count lower bound**
   (`SimpleGraph.card_edgeFinset_ge_of_not_isBipartite_of_free_odd_cycles`): any finite
   non-bipartite graph forbidding `{C_3, C_5, …, C_{2k+1}}` has at least `2k + 3` edges.

## Main declarations

- `SimpleGraph.exists_shortest_odd_inducedCycle_of_not_isBipartite`
- `SimpleGraph.isBipartite_iff_forall_odd_cycleGraph_free`
- `SimpleGraph.isBipartite_iff_forall_not_hasInducedCycle_odd`
- `SimpleGraph.card_edgeFinset_ge_of_not_isBipartite_of_free_odd_cycles`
-/

public section

open Finset

namespace SimpleGraph

section ShortestOddCycle

private lemma add_one_mod_eq {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (t + 1) % n = if t % n + 1 = n then 0 else t % n + 1 := by
  have hlt : t % n < n := Nat.mod_lt t hn
  have hdiv : t + 1 = n * (t / n) + (t % n + 1) := by
    have := Nat.div_add_mod t n
    omega
  split_ifs with hlast
  · have hmul : t + 1 = n * (t / n + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hmul, Nat.mul_mod_right]
  · have hlt' : t % n + 1 < n := by omega
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']

private def IsPeriodicWalk {V : Type*} (G : SimpleGraph V) (L : ℕ) (f : ℕ → V) : Prop :=
  1 ≤ L ∧ (∀ t : ℕ, f (t + L) = f t) ∧ ∀ t : ℕ, G.Adj (f t) (f (t + 1))

private lemma IsPeriodicWalk.shift {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : ℕ → V}
    (hf : IsPeriodicWalk G L f) (k : ℕ) : IsPeriodicWalk G L (fun t ↦ f (k + t)) := by
  refine ⟨hf.1, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only
    rw [← add_assoc, hf.2.1]
  · dsimp only
    rw [← add_assoc]
    exact hf.2.2 (k + t)

private lemma walk_getVert_adj {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∀ t : ℕ, t < w.length → G.Adj (w.getVert t) (w.getVert (t + 1)) := by
  induction w with
  | nil => intro _ ht; simp at ht
  | @cons x y z hadj p ih =>
    intro t ht
    cases t with
    | zero => simpa using hadj
    | succ t' =>
      simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at ht
      simpa using ih t' ht

private lemma isPeriodicWalk_of_closed_walk {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hlen : 1 ≤ w.length) :
    IsPeriodicWalk G w.length (fun t ↦ w.getVert (t % w.length)) := by
  refine ⟨hlen, fun t ↦ by simp [Nat.add_mod_right], fun t ↦ ?_⟩
  dsimp only
  have hr_lt : t % w.length < w.length := Nat.mod_lt t hlen
  rw [add_one_mod_eq hlen t]
  split_ifs with hlast
  · have hadj := walk_getVert_adj w (t % w.length) hr_lt
    rw [hlast, Walk.getVert_length] at hadj
    simpa using hadj
  · exact walk_getVert_adj w (t % w.length) hr_lt

private lemma exists_odd_periodicWalk_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) :
    ∃ m : ℕ, ∃ f : ℕ → V, IsPeriodicWalk G (2 * m + 1) f := by
  classical
  by_contra hno
  push Not at hno
  let base : G.ConnectedComponent → V := fun c ↦ Classical.choose c.exists_rep
  have hbase : ∀ c : G.ConnectedComponent, G.connectedComponentMk (base c) = c :=
    fun c ↦ Classical.choose_spec c.exists_rep
  have hreach : ∀ v : V, G.Reachable (base (G.connectedComponentMk v)) v := fun v ↦
    ConnectedComponent.exact (hbase (G.connectedComponentMk v))
  let pathTo : ∀ v : V, G.Walk (base (G.connectedComponentMk v)) v :=
    fun v ↦ Classical.choice (hreach v)
  let col : V → Fin 2 := fun v ↦ ⟨(pathTo v).length % 2, Nat.mod_lt _ two_pos⟩
  refine hnb ⟨Coloring.mk col fun {u v} hadj heq ↦ ?_⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr (Adj.reachable hadj)
  let r := base (G.connectedComponentMk u)
  let pu : G.Walk r u := pathTo u
  let pv : G.Walk r v := (pathTo v).copy (congrArg base hcomp.symm) rfl
  have hpv_len : pv.length = (pathTo v).length := Walk.length_copy _ _ _
  have hpar : pu.length % 2 = pv.length % 2 := by
    have hval := congrArg Fin.val heq
    dsimp only [col, pu] at hval
    rwa [hpv_len]
  let closed : G.Walk r r := pu.append ((Walk.cons hadj Walk.nil).append pv.reverse)
  have hcl_len : closed.length = pu.length + (1 + pv.length) := by
    simp [closed, add_comm]
  have hodd : closed.length % 2 = 1 := by omega
  let m := closed.length / 2
  have hm_eq : closed.length = 2 * m + 1 := by omega
  have hf : IsPeriodicWalk G (2 * m + 1) (fun t ↦ closed.getVert (t % closed.length)) :=
    hm_eq ▸ isPeriodicWalk_of_closed_walk closed (by omega)
  exact hno m _ hf

private lemma periodicWalk_slice_same {V : Type*} {G : SimpleGraph V} {L d : ℕ} {f : ℕ → V}
    (hf : IsPeriodicWalk G L f) (hd_pos : 1 ≤ d) (hd_lt : d < L) (heq : f 0 = f d) :
    IsPeriodicWalk G d (fun t ↦ f (t % d)) ∧
      IsPeriodicWalk G (L - d) (fun t ↦ f (d + t % (L - d))) := by
  refine ⟨⟨hd_pos, fun t ↦ by simp [Nat.add_mod_right], fun t ↦ ?_⟩,
    ⟨by omega, fun t ↦ by simp [Nat.add_mod_right], fun t ↦ ?_⟩⟩
  · dsimp only
    rw [add_one_mod_eq hd_pos t]
    split_ifs with hlast
    · have hf_eq : f d = f (t % d + 1) := congrArg f hlast.symm
      rw [heq, hf_eq]
      exact hf.2.2 (t % d)
    · exact hf.2.2 (t % d)
  · dsimp only
    have hs_pos : 1 ≤ L - d := by omega
    rw [add_one_mod_eq hs_pos t]
    split_ifs with hlast
    · have hf_eq : f (d + 0) = f (d + t % (L - d) + 1) := by
        rw [add_zero, heq.symm, ← hf.2.1 0, zero_add]
        exact congrArg f (by omega)
      rw [hf_eq]
      exact hf.2.2 (d + t % (L - d))
    · rw [← add_assoc]
      exact hf.2.2 (d + t % (L - d))

private lemma periodicWalk_slice_chord {V : Type*} {G : SimpleGraph V} {L d : ℕ} {f : ℕ → V}
    (hf : IsPeriodicWalk G L f) (hd2 : 2 ≤ d) (hchord : G.Adj (f 0) (f d)) :
    IsPeriodicWalk G (d + 1) (fun t ↦ f (t % (d + 1))) := by
  refine ⟨by omega, fun t ↦ by simp [Nat.add_mod_right], fun t ↦ ?_⟩
  dsimp only
  have hd1 : 1 ≤ d + 1 := by omega
  have hr_lt : t % (d + 1) < d + 1 := Nat.mod_lt t hd1
  rw [add_one_mod_eq hd1 t]
  split_ifs with hlast
  · have hrd : t % (d + 1) = d := by omega
    rw [hrd]
    exact hchord.symm
  · exact hf.2.2 (t % (d + 1))

/-- **Existence of a shortest induced odd cycle**: every non-bipartite simple graph
`G : SimpleGraph V` admits an index `m : ℕ` such that `G` contains an induced odd cycle of length
`2 * m + 3` (`G.HasInducedCycle (2 * m + 3)`) while forbidding `cycleGraph (2 * j + 3)` for every
`j < m`. -/
theorem exists_shortest_odd_inducedCycle_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) :
    ∃ m : ℕ, G.HasInducedCycle (2 * m + 3) ∧
      ∀ j : ℕ, j < m → (cycleGraph (2 * j + 3)).Free G := by
  classical
  have hex := exists_odd_periodicWalk_of_not_isBipartite hnb
  let m₀ : ℕ := Nat.find hex
  obtain ⟨f, hf⟩ : ∃ f : ℕ → V, IsPeriodicWalk G (2 * m₀ + 1) f := Nat.find_spec hex
  have hmin : ∀ k : ℕ, k < m₀ → ¬ ∃ g : ℕ → V, IsPeriodicWalk G (2 * k + 1) g :=
    fun k hk ↦ Nat.find_min hex hk
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hlen1 : 2 * m₀ + 1 = 1 := by omega
    have hf1 : IsPeriodicWalk G 1 f := hlen1 ▸ hf
    have hloop : G.Adj (f 0) (f 0) := by
      have h1 := hf1.2.2 0
      rwa [hf1.2.1 0] at h1
    exact G.loopless.irrefl (f 0) hloop
  let m : ℕ := m₀ - 1
  let L : ℕ := 2 * m + 3
  have hL_eq : 2 * m₀ + 1 = L := by omega
  have hfL : IsPeriodicWalk G L f := hL_eq ▸ hf
  have hno_shorter : ∀ s : ℕ, 1 ≤ s → s < L → Odd s → ¬ ∃ g : ℕ → V, IsPeriodicWalk G s g := by
    intro s hs1 hsL ⟨k, hk⟩
    have hkm : k < m₀ := by omega
    rw [hk]
    exact hmin k hkm
  have hinj : ∀ ⦃i j : ℕ⦄, i < L → j < L → f i = f j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi heq.symm (Ne.symm hne) (by omega)
    let g := fun t ↦ f (i + t)
    have hg : IsPeriodicWalk G L g := hfL.shift i
    have hgd : g 0 = g (j - i) := by
      dsimp only [g]
      rw [add_zero, Nat.add_sub_of_le hlt.le]
      exact heq
    obtain ⟨hg1, hg2⟩ := periodicWalk_slice_same hg (by omega) (by omega) hgd
    rcases Nat.even_or_odd (j - i) with hev | hodd
    · obtain ⟨r, hr⟩ := hev
      have hodd2 : Odd (L - (j - i)) := ⟨m + 1 - r, by omega⟩
      exact hno_shorter (L - (j - i)) (by omega) (by omega) hodd2 ⟨_, hg2⟩
    · exact hno_shorter (j - i) (by omega) (by omega) hodd ⟨_, hg1⟩
  have hno_chord : ∀ ⦃i j : ℕ⦄, i < j → j < L → 2 ≤ j - i → j - i ≤ L - 2 →
      ¬ G.Adj (f i) (f j) := by
    intro i j hij hj hd_lo hd_hi hadj
    let d := j - i
    let g₁ := fun t ↦ f (i + t)
    have hg₁ : IsPeriodicWalk G L g₁ := hfL.shift i
    have hadj₁ : G.Adj (g₁ 0) (g₁ d) := by
      dsimp only [g₁, d]
      rwa [add_zero, Nat.add_sub_of_le hij.le]
    have hslice₁ := periodicWalk_slice_chord hg₁ hd_lo hadj₁
    let g₂ := fun t ↦ f (j + t)
    have hg₂ : IsPeriodicWalk G L g₂ := hfL.shift j
    have hadj₂ : G.Adj (g₂ 0) (g₂ (L - d)) := by
      dsimp only [g₂, d]
      have hsum : j + (L - (j - i)) = i + L := by omega
      rw [add_zero, hsum, hfL.2.1 i]
      exact hadj.symm
    have hslice₂ := periodicWalk_slice_chord hg₂ (by omega) hadj₂
    rcases Nat.even_or_odd (d + 1) with hev | hodd
    · obtain ⟨r, hr⟩ := hev
      have hodd2 : Odd (L - d + 1) := ⟨m + 2 - r, by omega⟩
      exact hno_shorter (L - d + 1) (by omega) (by omega) hodd2 ⟨_, hslice₂⟩
    · exact hno_shorter (d + 1) (by omega) (by omega) hodd ⟨_, hslice₁⟩
  have hfun_inj : Function.Injective (fun x : Fin L ↦ f x.1) :=
    fun a b hab ↦ Fin.ext (hinj a.isLt b.isLt hab)
  have emb : cycleGraph L ↪g G :=
    { toFun := fun x ↦ f x.1
      inj' := hfun_inj
      map_rel_iff' := by
        intro a b
        change G.Adj (f a.1) (f b.1) ↔ (cycleGraph (2 * m + 3)).Adj a b
        rw [cycleGraph_adj]
        have ha : a.1 < 2 * m + 3 := a.isLt
        have hb : b.1 < 2 * m + 3 := b.isLt
        have hsub_iff : ∀ u v : Fin (2 * m + 3), u - v = 1 ↔
            v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = 2 * m + 2) := by
          intro u v
          have hu := u.isLt; have hv := v.isLt
          rw [Fin.ext_iff, Fin.val_one]
          rcases le_or_gt v u with hle | hgt
          · rw [Fin.sub_val_of_le hle]
            have hle' : v.1 ≤ u.1 := hle
            omega
          · rw [Fin.val_sub]
            have hgt' : u.1 < v.1 := hgt
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hsub_iff a b, hsub_iff b a]
        constructor
        · intro hadj
          rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
          · by_cases h1 : a.1 + 1 = b.1
            · omega
            · by_cases hwrap : a.1 = 0 ∧ b.1 = 2 * m + 2
              · omega
              · exact False.elim (hno_chord hlt hb (by omega) (by omega) hadj)
          · exact False.elim (G.loopless.irrefl (f a.1) (heq ▸ hadj))
          · by_cases h1 : b.1 + 1 = a.1
            · omega
            · by_cases hwrap : b.1 = 0 ∧ a.1 = 2 * m + 2
              · omega
              · exact False.elim (hno_chord hgt ha (by omega) (by omega) hadj.symm)
        · rintro ((h | ⟨ha0, hbL⟩) | (h | ⟨hb0, haL⟩))
          · rw [← h]; exact (hfL.2.2 b.1).symm
          · rw [ha0, hbL, ← hfL.2.1 0, zero_add]
            exact (hfL.2.2 (2 * m + 2)).symm
          · rw [← h]; exact hfL.2.2 a.1
          · rw [hb0, haL, ← hfL.2.1 0, zero_add]
            exact hfL.2.2 (2 * m + 2) }
  refine ⟨m, ⟨emb⟩, fun j hj ⟨copyJ⟩ ↦ ?_⟩
  let s := 2 * j + 3
  have hs1 : 1 ≤ s := by omega
  have hadj_cyc : ∀ t : ℕ, (cycleGraph s).Adj ⟨t % s, Nat.mod_lt _ hs1⟩
      ⟨(t + 1) % s, Nat.mod_lt _ hs1⟩ := fun t ↦ by
    have hstep : (⟨(t + 1) % s, Nat.mod_lt _ hs1⟩ : Fin s) =
        ⟨t % s, Nat.mod_lt _ hs1⟩ + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one]
      change (t + 1) % s = (t % s + 1) % s
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < s)]
    rw [hstep]
    change (cycleGraph (2 * j + 3)).Adj _ _
    rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left _ 1)
  have hgJ : IsPeriodicWalk G s (fun t ↦ copyJ ⟨t % s, Nat.mod_lt _ hs1⟩) :=
    ⟨hs1, fun t ↦ by simp [Nat.add_mod_right], fun t ↦ copyJ.toHom.map_adj (hadj_cyc t)⟩
  exact hno_shorter s hs1 (by omega) ⟨j + 1, by omega⟩ ⟨_, hgJ⟩

/-- **König's theorem (subgraph form)**: a simple graph `G` is bipartite if and only if it contains
no copy of any odd cycle `cycleGraph (2 * m + 3)`. -/
theorem isBipartite_iff_forall_odd_cycleGraph_free {V : Type*} (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ m : ℕ, (cycleGraph (2 * m + 3)).Free G := by
  refine ⟨fun ⟨c⟩ m ⟨f⟩ ↦ not_isBipartite_cycleGraph_odd m ⟨c.comp f.toHom⟩, fun hfree ↦ ?_⟩
  by_contra hnb
  obtain ⟨m, ⟨emb⟩, _⟩ := exists_shortest_odd_inducedCycle_of_not_isBipartite hnb
  exact hfree m ⟨emb.toCopy⟩

/-- **König's theorem (induced-cycle form)**: a simple graph `G` is bipartite if and only if it
contains no induced odd cycle `G.HasInducedCycle (2 * m + 3)`. -/
theorem isBipartite_iff_forall_not_hasInducedCycle_odd {V : Type*} (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ m : ℕ, ¬ G.HasInducedCycle (2 * m + 3) := by
  refine ⟨fun h m ↦ h.not_hasInducedCycle_odd m, fun hno ↦ ?_⟩
  by_contra hnb
  obtain ⟨m, hind, _⟩ := exists_shortest_odd_inducedCycle_of_not_isBipartite hnb
  exact hno m hind

/-- Any non-bipartite simple graph with finite edge set forbidding `{C_3, C_5, …, C_{2k+1}}` has at
least `2 * k + 3` edges. -/
theorem card_edgeFinset_ge_of_not_isBipartite_of_free_odd_cycles {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (hfree : ∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G)
    (hnb : ¬ G.IsBipartite) :
    2 * k + 3 ≤ #G.edgeFinset := by
  obtain ⟨m, ⟨emb⟩, _⟩ := exists_shortest_odd_inducedCycle_of_not_isBipartite hnb
  have hkm : k ≤ m := by
    by_contra hlt
    have hj1 : 1 ≤ m + 1 := by omega
    have hjk : m + 1 ≤ k := by omega
    have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    exact hfree (m + 1) hj1 hjk (heq ▸ ⟨emb.toCopy⟩)
  let s := 2 * m + 3
  have hs3 : 3 ≤ s := by omega
  let eMap : Fin s → G.edgeSet := fun x ↦
    ⟨s(emb x, emb (x + 1)), emb.toHom.map_adj (by
      rw [cycleGraph_adj]
      exact Or.inr (add_sub_cancel_left x 1))⟩
  have heMap_inj : Function.Injective eMap := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    simp only [eMap, Sym2.eq_iff, emb.injective.eq_iff] at hval
    rcases hval with ⟨hx, _⟩ | ⟨hx1, hy1⟩
    · exact hx
    · subst hx1
      have h0 : (2 : Fin s) = 0 := by
        have : y + (1 + 1) = y + 0 := by simpa [add_assoc] using hy1
        exact add_left_cancel this
      have h0val := congrArg Fin.val h0
      change 2 % s = 0 at h0val
      rw [Nat.mod_eq_of_lt hs3] at h0val
      omega
  have hcard : s ≤ Fintype.card G.edgeSet := by
    simpa using Fintype.card_le_of_injective eMap heMap_inj
  rw [edgeFinset_card]
  omega

end ShortestOddCycle

end SimpleGraph
