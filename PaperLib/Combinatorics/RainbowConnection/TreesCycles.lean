module

public import PaperLib.Combinatorics.RainbowConnection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rainbow Connection Numbers of Cycles and Tree Characterization

This module computes the exact rainbow connection number of every cycle graph `cycleGraph k`
(`1` for `k = 3`, and `⌈k / 2⌉ = (k + 1) / 2` for `k ≥ 4`) and proves the extremal characterization
that a finite connected simple graph `G` on `n` vertices satisfies `rc(G) = n - 1` if and only if
`G` is a tree (`G.IsTree`).

## Main results

- `PaperLib.SimpleGraph.rainbowConnectionNumber_cycleGraph_three`:
  `(cycleGraph 3).rainbowConnectionNumber = 1`.
- `PaperLib.SimpleGraph.rainbowConnectionNumber_cycleGraph`: for `4 ≤ k`,
  `(cycleGraph k).rainbowConnectionNumber = ((k + 1) / 2 : ℕ)`.
- `PaperLib.SimpleGraph.Connected.rainbowConnectionNumber_eq_card_sub_one_iff_isTree`: for finite
  connected `G`, `G.rainbowConnectionNumber = (Fintype.card V - 1 : ℕ) ↔ G.IsTree`.

## References

- G. Chartrand, G. L. Johns, K. A. McKeon, and P. Zhang, *Rainbow connection in graphs*,
  Mathematica Bohemica **133** (2008), 85–98, DOI `10.21136/mb.2008.133947`.
- I. Schiermeyer, *Rainbow Connection in Graphs with Minimum Degree Three*, Springer, 2009,
  DOI `10.1007/978-3-642-10217-2_42`.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  DOI `10.1201/9780429438868`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2008,
  DOI `10.1007/978-1-84628-970-5`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- The `3`-cycle `cycleGraph 3` has rainbow connection number `1`. -/
@[simp]
theorem rainbowConnectionNumber_cycleGraph_three :
    (cycleGraph 3).rainbowConnectionNumber = 1 := by
  rw [rainbowConnectionNumber_eq_one_iff_of_nontrivial]
  exact cycleGraph_three_eq_top

private lemma mod_eq_sub_of_bounds {x k : ℕ} (h1 : k ≤ x) (h2 : x < 2 * k) :
    x % k = x - k := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_val_eq_one_iff {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) :
    (a - b).1 = 1 ↔ a.1 = (b.1 + 1) % k := by
  match k, hk with
  | n + 3, _ =>
    rw [Fin.sub_def]
    simp only
    have ha := a.2; have hb := b.2
    by_cases hb_top : b.1 + 1 < n + 3
    · rw [Nat.mod_eq_of_lt hb_top]
      by_cases hab : b.1 ≤ a.1
      · rw [show n + 3 - b.1 + a.1 = (a.1 - b.1) + (n + 3) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have hb_eq : b.1 = n + 2 := by omega
      rw [show b.1 + 1 = n + 3 by omega, Nat.mod_self, hb_eq,
        show n + 3 - (n + 2) + a.1 = a.1 + 1 by omega]
      by_cases ha_top : a.1 + 1 < n + 3
      · rw [Nat.mod_eq_of_lt ha_top]; omega
      · rw [show a.1 + 1 = n + 3 by omega, Nat.mod_self]; omega

private lemma cycleGraph_adj_mod_iff {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) :
    (cycleGraph k).Adj a b ↔ a.1 = (b.1 + 1) % k ∨ b.1 = (a.1 + 1) % k := by
  rw [cycleGraph_adj', fin_sub_val_eq_one_iff hk a b, fin_sub_val_eq_one_iff hk b a]

private lemma cycleGraph_succ_adj {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleGraph k).Adj i ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
  (cycleGraph_adj_mod_iff hk _ _).mpr (Or.inr rfl)

private def cycleEdge {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : (cycleGraph k).edgeSet :=
  ⟨s(i, ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩), cycleGraph_succ_adj hk i⟩

private lemma cycleEdge_injective {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (cycleEdge hk) := by
  intro i j h
  have hs : (s(i, ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) : Sym2 (Fin k)) =
      s(j, ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := Subtype.mk.inj h
  rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hi : i.1 = (j.1 + 1) % k := congrArg Fin.val h1
    have hj : (i.1 + 1) % k = j.1 := congrArg Fin.val h2
    have hlt_i := i.2; have hlt_j := j.2
    by_cases hij : j.1 + 1 < k <;> by_cases hji : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hij] at hi; rw [Nat.mod_eq_of_lt hji] at hj; omega
    · rw [Nat.mod_eq_of_lt hij] at hi; rw [mod_eq_sub_of_bounds (by omega) (by omega)] at hj; omega
    · rw [mod_eq_sub_of_bounds (by omega) (by omega)] at hi; rw [Nat.mod_eq_of_lt hji] at hj; omega
    · rw [mod_eq_sub_of_bounds (by omega) (by omega)] at hi hj; omega

private lemma cycleEdge_surjective {k : ℕ} (hk : 3 ≤ k) :
    Function.Surjective (cycleEdge hk) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases (cycleGraph_adj_mod_iff hk a b).mp he with hab | hba
    · refine ⟨b, Subtype.ext ?_⟩
      change s(b, ⟨(b.1 + 1) % k, _⟩) = s(a, b)
      rw [Sym2.eq_swap]; congr 1; exact Fin.ext hab.symm
    · refine ⟨a, Subtype.ext ?_⟩
      change s(a, ⟨(a.1 + 1) % k, _⟩) = s(a, b)
      congr 1; exact Fin.ext hba.symm

private noncomputable def cycleEdgeEquiv {k : ℕ} (hk : 3 ≤ k) :
    Fin k ≃ (cycleGraph k).edgeSet :=
  Equiv.ofBijective (cycleEdge hk) ⟨cycleEdge_injective hk, cycleEdge_surjective hk⟩

private def cycleForwardWalk {k : ℕ} (hk : 3 ≤ k) :
    ∀ (u : Fin k) (d : ℕ), (cycleGraph k).Walk u ⟨(u.1 + d) % k, Nat.mod_lt _ (by omega)⟩
  | u, 0 => Walk.nil.copy rfl (Fin.ext (by simp [Nat.mod_eq_of_lt u.2]))
  | u, d + 1 =>
    let x : Fin k := ⟨(u.1 + d) % k, Nat.mod_lt _ (by omega)⟩
    have hx_succ : (⟨(x.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(u.1 + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [x, Nat.add_assoc]
    (cycleForwardWalk hk u d).append ((cycleGraph_succ_adj hk x).toWalk.copy rfl hx_succ)

private lemma edgeList_cycleForwardWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) :
    ∀ d : ℕ, (cycleForwardWalk hk u d).edgeList =
      (List.range d).map fun t ↦ cycleEdge hk ⟨(u.1 + t) % k, Nat.mod_lt _ (by omega)⟩
  | 0 => by simp [cycleForwardWalk]
  | d + 1 => by
    simp only [cycleForwardWalk, Walk.edgeList_append, edgeList_cycleForwardWalk hk u d,
      List.range_succ, List.map_append, List.map_singleton, Walk.edgeList_copy, Adj.toWalk,
      Walk.edgeList_cons, Walk.edgeList_nil, cycleEdge]

private lemma isKRainbowConnected_cycleGraph_ceil_half {k : ℕ} (hk : 4 ≤ k) :
    (cycleGraph k).IsKRainbowConnected ((k + 1) / 2) := by
  have hk3 : 3 ≤ k := by omega
  let m : ℕ := (k + 1) / 2
  have hm_pos : 0 < m := by omega
  let c : (cycleGraph k).EdgeLabeling (Fin m) := fun e ↦
    ⟨((cycleEdgeEquiv hk3).symm e).1 % m, Nat.mod_lt _ hm_pos⟩
  have hc_edge : ∀ i : Fin k, c (cycleEdge hk3 i) = ⟨i.1 % m, Nat.mod_lt _ hm_pos⟩ := by
    intro i
    change (⟨((cycleEdgeEquiv hk3).symm ((cycleEdgeEquiv hk3) i)).1 % m, _⟩ : Fin m) = _
    simp
  have hnodup_fwd : ∀ (u : Fin k) {d : ℕ}, d ≤ k / 2 →
      (cycleForwardWalk hk3 u d).IsRainbow c := by
    intro u d hd
    rw [Walk.isRainbow_iff, edgeList_cycleForwardWalk, List.map_map, List.nodup_iff_injective_get]
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have ht₁' : t₁ < d := by simpa using ht₁
    have ht₂' : t₂ < d := by simpa using ht₂
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, Function.comp_apply,
      hc_edge, Fin.mk.injEq] at heq
    by_contra hne
    have ht_ne : t₁ ≠ t₂ := fun h ↦ hne (Fin.ext h)
    suffices hord : ∀ s₁ s₂ : ℕ, s₁ < s₂ → s₂ < d →
        ((u.1 + s₁) % k) % m ≠ ((u.1 + s₂) % k) % m by
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · exact hord t₁ t₂ hlt ht₂' heq
      · exact hord t₂ t₁ hgt ht₁' heq.symm
    intro s₁ s₂ hlt hs₂ hmod_eq
    let a := (u.1 + s₁) % k
    let b := (u.1 + s₂) % k
    have ha_lt : a < k := Nat.mod_lt _ (by omega)
    have hb_lt : b < k := Nat.mod_lt _ (by omega)
    have hdelta : b = (a + (s₂ - s₁)) % k := by
      dsimp [a, b]
      rw [Nat.mod_add_mod, show u.1 + s₁ + (s₂ - s₁) = u.1 + s₂ by omega]
    change a % m = b % m at hmod_eq
    by_cases hwrap : a + (s₂ - s₁) < k
    · have hb_eq : b = a + (s₂ - s₁) := by rw [hdelta, Nat.mod_eq_of_lt hwrap]
      by_cases hb_m : b < m
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb_m] at hmod_eq; omega
      · by_cases ha_m : m ≤ a
        · rw [mod_eq_sub_of_bounds ha_m (by omega),
            mod_eq_sub_of_bounds (by omega) (by omega)] at hmod_eq; omega
        · rw [Nat.mod_eq_of_lt (by omega),
            mod_eq_sub_of_bounds (by omega) (by omega)] at hmod_eq; omega
    · have hb_eq : b = a + (s₂ - s₁) - k := by
        rw [hdelta, mod_eq_sub_of_bounds (by omega) (by omega)]
      rw [mod_eq_sub_of_bounds (show m ≤ a by omega) (by omega),
        Nat.mod_eq_of_lt (show b < m by omega)] at hmod_eq
      omega
  refine ⟨c, isRainbowConnectedColoring_iff_forall.mpr fun u v ↦ ?_⟩
  let d₁ : ℕ := (v.1 + k - u.1) % k
  by_cases hd₁ : d₁ ≤ k / 2
  · have hv_eq : (⟨(u.1 + d₁) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = v := by
      ext; dsimp [d₁]
      rw [Nat.add_mod_mod, show u.1 + (v.1 + k - u.1) = v.1 + k by have := u.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
    exact ⟨(cycleForwardWalk hk3 u d₁).copy rfl hv_eq, by simpa using hnodup_fwd u hd₁⟩
  · let d₂ : ℕ := (u.1 + k - v.1) % k
    have hd₂ : d₂ ≤ k / 2 := by
      dsimp [d₁, d₂] at hd₁ ⊢
      have := u.2; have := v.2
      by_cases huv : u.1 ≤ v.1
      · have h1 : (v.1 + k - u.1) % k = v.1 - u.1 := by
          rw [show v.1 + k - u.1 = (v.1 - u.1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (u.1 + k - v.1) % k = u.1 + k - v.1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (v.1 + k - u.1) % k = v.1 + k - u.1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (u.1 + k - v.1) % k = u.1 - v.1 := by
          rw [show u.1 + k - v.1 = (u.1 - v.1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    have hu_eq : (⟨(v.1 + d₂) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = u := by
      ext; dsimp [d₂]
      rw [Nat.add_mod_mod, show v.1 + (u.1 + k - v.1) = u.1 + k by have := v.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
    exact ⟨((cycleForwardWalk hk3 v d₂).copy rfl hu_eq).reverse,
      ((Walk.isRainbow_copy _ _ _ _).mpr (hnodup_fwd v hd₂)).reverse⟩

private lemma mod_circ_dist_step {k a b w : ℕ} (hk : 3 ≤ k) (ha : a < k) (hb : b < k)
    (hw : w < k) (hstep : a = (b + 1) % k ∨ b = (a + 1) % k) :
    min ((w + k - a) % k) ((a + k - w) % k) ≤
      min ((w + k - b) % k) ((b + k - w) % k) + 1 := by
  have mod_diff : ∀ x y : ℕ, x < k → y < k →
      (y + k - x) % k = if x ≤ y then y - x else y + k - x := by
    intro x y hx hy
    split_ifs with hxy
    · rw [show y + k - x = (y - x) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [mod_diff a w ha hw, mod_diff w a hw ha, mod_diff b w hb hw, mod_diff w b hw hb]
  rcases hstep with hs | hs
  · by_cases hbl : b + 1 < k
    · rw [Nat.mod_eq_of_lt hbl] at hs; split_ifs <;> omega
    · have hb_top : b = k - 1 := by omega
      have ha_zero : a = 0 := by rw [hs, show b + 1 = k by omega, Nat.mod_self]
      split_ifs <;> omega
  · by_cases hal : a + 1 < k
    · rw [Nat.mod_eq_of_lt hal] at hs; split_ifs <;> omega
    · have ha_top : a = k - 1 := by omega
      have hb_zero : b = 0 := by rw [hs, show a + 1 = k by omega, Nat.mod_self]
      split_ifs <;> omega

private lemma cycleGraph_walk_dist_bound {k : ℕ} (hk : 3 ≤ k) {u v : Fin k}
    (p : (cycleGraph k).Walk u v) :
    min ((v.1 + k - u.1) % k) ((u.1 + k - v.1) % k) ≤ p.length := by
  induction p with
  | nil =>
    rw [Nat.add_sub_cancel_left, Nat.mod_self, min_self]
    exact Nat.zero_le _
  | @cons a b w hab q ih =>
    rw [Walk.length_cons]
    exact (mod_circ_dist_step hk a.2 b.2 w.2 ((cycleGraph_adj_mod_iff hk a b).mp hab)).trans
      (Nat.add_le_add_right ih 1)

private lemma odd_cycleGraph_arc_edges {m : ℕ} (hm : 3 ≤ m) (u : Fin (2 * m - 1))
    {p : (cycleGraph (2 * m - 1)).Walk u ⟨(u.1 + (m - 1)) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩}
    (hp_len : p.length ≤ m - 1) :
    ∀ t < m - 1,
      cycleEdge (by omega) ⟨(u.1 + t) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩ ∈ p.edgeList := by
  let k := 2 * m - 1
  have hk3 : 3 ≤ k := by omega
  let v : Fin k := ⟨(u.1 + (m - 1)) % k, Nat.mod_lt _ (by omega)⟩
  have hgen : ∀ (d : ℕ), d ≤ m - 1 → ∀ (x w : Fin k) (q : (cycleGraph k).Walk x w),
      q.length ≤ d → (w.1 + k - x.1) % k = d →
      ∀ t < d, cycleEdge hk3 ⟨(x.1 + t) % k, Nat.mod_lt _ (by omega)⟩ ∈ q.edgeList := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ _ t ht; omega
    | succ d ih =>
      intro hd x w q hq_len hxv t ht
      match x, w, q, hq_len, hxv with
      | x0, _, .nil, _, hxv =>
        exfalso
        rw [Nat.add_sub_cancel_left, Nat.mod_self] at hxv; omega
      | x0, v, .cons (v := y) hxy q', hq_len, hxv =>
        have hv := v.2
        have hx0_lt := x0.2
        simp only [Walk.length_cons] at hq_len
        have hy_dist := cycleGraph_walk_dist_bound hk3 q'
        have hy := y.2
        have hy_fwd : y.1 = (x0.1 + 1) % k := by
          rcases (cycleGraph_adj_mod_iff hk3 x0 y).mp hxy with hback | hfwd
          · exfalso
            have hvy : (v.1 + k - y.1) % k = d + 2 := by
              by_cases hyl : y.1 + 1 < k
              · rw [Nat.mod_eq_of_lt hyl] at hback
                by_cases hle : x0.1 ≤ v.1
                · rw [show v.1 + k - x0.1 = (v.1 - x0.1) + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)] at hxv
                  rw [show v.1 + k - y.1 = (v.1 - y.1) + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at hxv
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have hy_top : y.1 = k - 1 := by omega
                have hx0_z : x0.1 = 0 := by rw [hback, show y.1 + 1 = k by omega, Nat.mod_self]
                rw [hx0_z, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hv] at hxv
                rw [hy_top, Nat.mod_eq_of_lt (by omega)]; omega
            have hys : (y.1 + k - v.1) % k = k - (d + 2) := by
              by_cases hle : v.1 < y.1
              · rw [Nat.mod_eq_of_lt (by omega)] at hvy
                rw [show y.1 + k - v.1 = (y.1 - v.1) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show v.1 + k - y.1 = (v.1 - y.1) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hvy
                rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hvy, hys] at hy_dist
            have hmin_ge : d + 1 ≤ min (d + 2) (k - (d + 2)) := le_min (by omega) (by omega)
            have hlt_bad : d + 1 ≤ q'.length := hmin_ge.trans hy_dist
            omega
          · exact hfwd
        have hy_fin : y = ⟨(x0.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hy_fwd
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · rw [Walk.edgeList_cons]
          refine List.mem_cons.mpr (Or.inl ?_)
          have hx0_eq : (⟨(x0.1 + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x0 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt hx0_lt])
          rw [hx0_eq]
          exact Subtype.ext (by change s(x0, ⟨(x0.1 + 1) % k, _⟩) = s(x0, y); rw [← hy_fin])
        · rw [Walk.edgeList_cons]
          refine List.mem_cons.mpr (Or.inr ?_)
          have hvy_d : (v.1 + k - y.1) % k = d := by
            by_cases hxl : x0.1 + 1 < k
            · rw [Nat.mod_eq_of_lt hxl] at hy_fwd
              by_cases hle : y.1 ≤ v.1
              · rw [show v.1 + k - x0.1 = (v.1 - x0.1) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hxv
                rw [show v.1 + k - y.1 = (v.1 - y.1) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]; omega
              · by_cases hxle : x0.1 ≤ v.1
                · have hxv0 : v.1 = x0.1 := by omega
                  rw [hxv0, Nat.add_sub_cancel_left, Nat.mod_self] at hxv; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at hxv
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hx_top : x0.1 = k - 1 := by omega
              have hy0 : y.1 = 0 := by rw [hy_fwd, show x0.1 + 1 = k by omega, Nat.mod_self]
              rw [hy0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
              by_cases hv_top : v.1 = k - 1
              · rw [hv_top, hx_top, Nat.add_sub_cancel_left, Nat.mod_self] at hxv; omega
              · rw [hx_top, Nat.mod_eq_of_lt (by omega)] at hxv; omega
          have hih := ih (by omega) y v q' (by omega) hvy_d (t - 1) (by omega)
          have hidx_eq : (⟨(x0.1 + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(y.1 + (t - 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only; rw [hy_fwd, Nat.mod_add_mod]; congr 1; omega
          rwa [hidx_eq]
  have huv_d : (v.1 + k - u.1) % k = m - 1 := by
    have hu := u.2
    have hv_def : v.1 = (u.1 + (m - 1)) % k := rfl
    by_cases hwrap : u.1 + (m - 1) < k
    · have hv_eq : v.1 = u.1 + (m - 1) := by rw [hv_def, Nat.mod_eq_of_lt hwrap]
      rw [show v.1 + k - u.1 = (m - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · have hv_eq : v.1 = u.1 + (m - 1) - k := by
        rw [hv_def, mod_eq_sub_of_bounds (by omega) (by omega)]
      rw [show v.1 + k - u.1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  exact hgen (m - 1) le_rfl u v p hp_len huv_d

private lemma odd_cycleGraph_window_univ {m : ℕ} (hm3 : 3 ≤ m)
    {c : (cycleGraph (2 * m - 1)).EdgeLabeling (Fin (m - 1))}
    (hc : (cycleGraph (2 * m - 1)).IsRainbowConnectedColoring c) (u : Fin (2 * m - 1)) :
    ((Finset.range (m - 1)).image fun t ↦
      c (cycleEdge (by omega) ⟨(u.1 + t) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩)) =
      Finset.univ := by
  have hk3 : 3 ≤ 2 * m - 1 := by omega
  let v : Fin (2 * m - 1) := ⟨(u.1 + (m - 1)) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff_forall.mp hc u v
  have hlen_le : p.length ≤ m - 1 := by simpa using hp.length_le_card_of_fintype
  have hedges := odd_cycleGraph_arc_edges hm3 u hlen_le
  have hnodup : (p.edgeList.map (c ·)).Nodup := Walk.isRainbow_iff.mp hp
  have hinj : Set.InjOn
      (fun t : ℕ ↦ c (cycleEdge hk3 ⟨(u.1 + t) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩))
      (Finset.range (m - 1)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    let e₁ := cycleEdge hk3 ⟨(u.1 + t₁) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩
    let e₂ := cycleEdge hk3 ⟨(u.1 + t₂) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩
    have hinj_p : Set.InjOn (c ·) {e | e ∈ p.edgeList} := by
      intro a ha b hb hab
      rw [List.nodup_iff_injective_get] at hnodup
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
      have hidx := @hnodup ⟨ia, by rw [List.length_map]; exact hia⟩
        ⟨ib, by rw [List.length_map]; exact hib⟩ (by simpa using hab)
      simp only [Fin.mk.injEq] at hidx; subst hidx; rfl
    have he_eq : e₁ = e₂ := hinj_p (hedges t₁ ht₁) (hedges t₂ ht₂) heq
    have hmod_eq : (u.1 + t₁) % (2 * m - 1) = (u.1 + t₂) % (2 * m - 1) :=
      congrArg Fin.val (cycleEdge_injective hk3 he_eq)
    have := u.2
    by_cases h1 : u.1 + t₁ < 2 * m - 1 <;> by_cases h2 : u.1 + t₂ < 2 * m - 1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt h1, mod_eq_sub_of_bounds (by omega) (by omega)] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt h2, mod_eq_sub_of_bounds (by omega) (by omega)] at hmod_eq; omega
    · rw [mod_eq_sub_of_bounds (by omega) (by omega),
        mod_eq_sub_of_bounds (by omega) (by omega)] at hmod_eq; omega
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fin]

private lemma not_isKRainbowConnected_odd_cycleGraph {m : ℕ} (hm3 : 3 ≤ m) :
    ¬ (cycleGraph (2 * m - 1)).IsKRainbowConnected (m - 1) := by
  intro hbad
  rcases isKRainbowConnected_iff.mp hbad with ⟨c, hc⟩
  let k := 2 * m - 1
  have hk3 : 3 ≤ k := by omega
  let cycC (t : ℕ) : Fin (m - 1) :=
    c (cycleEdge hk3 ⟨t % k, Nat.mod_lt _ (by omega)⟩)
  have hcycC_mod : ∀ t : ℕ, cycC (t % k) = cycC t := by
    intro t; dsimp [cycC]; congr 2; ext; exact Nat.mod_mod t k
  let winSet (u : Fin k) : Finset (Fin (m - 1)) :=
    (Finset.range (m - 1)).image fun t ↦ cycC (u.1 + t)
  have hwin_univ : ∀ u : Fin k, winSet u = Finset.univ := odd_cycleGraph_window_univ hm3 hc
  have hperiod : ∀ u : Fin k, cycC (u.1 + (m - 1)) = cycC u.1 := by
    intro u
    let u1 : Fin k := ⟨(u.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    let rest : Finset (Fin (m - 1)) :=
      (Finset.range (m - 2)).image fun s ↦ cycC (u.1 + 1 + s)
    have hsplit0 : winSet u = insert (cycC u.1) rest := by
      ext col
      simp only [winSet, rest, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · left; simp
        · right; exact ⟨t - 1, by omega, by congr 1; omega⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨s + 1, by omega, by congr 1; omega⟩
    have hsplit1 : winSet u1 = insert (cycC (u.1 + (m - 1))) rest := by
      ext col
      simp only [winSet, u1, rest, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hmod : cycC ((u.1 + 1) % k + t) = cycC (u.1 + 1 + t) := by
          rw [← hcycC_mod ((u.1 + 1) % k + t), Nat.mod_add_mod, hcycC_mod]
        rw [hmod]
        by_cases hlast : t = m - 2
        · left; subst hlast; congr 1; omega
        · right; exact ⟨t, by omega, rfl⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · refine ⟨m - 2, by omega, ?_⟩
          rw [← hcycC_mod ((u.1 + 1) % k + (m - 2)), Nat.mod_add_mod, hcycC_mod]
          congr 1; omega
        · refine ⟨s, by omega, ?_⟩
          rw [← hcycC_mod ((u.1 + 1) % k + s), Nat.mod_add_mod, hcycC_mod]
    have hu1_card : (winSet u1).card = m - 1 := by rw [hwin_univ u1]; simp
    have hrest_le : rest.card ≤ m - 2 := Finset.card_image_le.trans (by simp)
    have hnot1 : cycC (u.1 + (m - 1)) ∉ rest := by
      intro hm_in; rw [hsplit1, Finset.insert_eq_of_mem hm_in] at hu1_card; omega
    have heq_sets : insert (cycC u.1) rest = insert (cycC (u.1 + (m - 1))) rest := by
      rw [← hsplit0, ← hsplit1, hwin_univ u, hwin_univ u1]
    have hmem_ins : cycC (u.1 + (m - 1)) ∈ insert (cycC u.1) rest := by
      rw [heq_sets]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hmem_ins).resolve_right hnot1
  have hp1 : cycC m = cycC 1 := by
    simpa [show 1 + (m - 1) = m by omega] using hperiod ⟨1, by omega⟩
  have hp2 : cycC 0 = cycC m := by
    have h := hperiod ⟨m, by omega⟩
    change cycC (m + (m - 1)) = cycC m at h
    rw [show m + (m - 1) = k by omega, ← hcycC_mod k, Nat.mod_self] at h
    exact h
  have h01 : cycC 0 = cycC 1 := hp2.trans hp1
  have hcard0 : (winSet ⟨0, by omega⟩).card = m - 1 := by rw [hwin_univ ⟨0, by omega⟩]; simp
  have hsub_drop : winSet ⟨0, by omega⟩ ⊆ ((Finset.range (m - 1)).erase 0).image cycC := by
    intro col hcol
    rcases Finset.mem_image.mp hcol with ⟨t, ht, rfl⟩
    change cycC (0 + t) ∈ _
    rw [Nat.zero_add]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_range.mpr (by omega)⟩, h01.symm⟩
    · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨by omega, ht⟩, rfl⟩
  have hle_m2 : (winSet ⟨0, by omega⟩).card ≤ m - 2 := by
    refine (Finset.card_le_card hsub_drop).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  omega

/-- For every `k ≥ 4`, the cycle graph `cycleGraph k` has rainbow connection number
`((k + 1) / 2 : ℕ)` (`⌈k / 2⌉`). -/
theorem rainbowConnectionNumber_cycleGraph {k : ℕ} (hk : 4 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber = ((k + 1) / 2 : ℕ) := by
  apply le_antisymm
  · exact rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr
      (isKRainbowConnected_cycleGraph_ceil_half hk)
  · let m : ℕ := (k + 1) / 2
    have hm2 : 2 ≤ m := by omega
    rw [show ((m : ℕ) : ℕ∞) = ((m - 1 : ℕ) : ℕ∞) + 1 from by
      exact_mod_cast (by omega : m = (m - 1) + 1)]
    rw [add_one_le_rainbowConnectionNumber_iff]
    by_cases heven : k = 2 * m
    · intro hbad
      rcases isKRainbowConnected_iff.mp hbad with ⟨c, hc⟩
      have hk3 : 3 ≤ k := by omega
      let u0 : Fin k := ⟨0, by omega⟩
      let vm : Fin k := ⟨m, by omega⟩
      obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff_forall.mp hc u0 vm
      have hlen_le : p.length ≤ m - 1 := by simpa using hp.length_le_card_of_fintype
      have hdist := cycleGraph_walk_dist_bound hk3 p
      have hd_eq : min ((vm.1 + k - u0.1) % k) ((u0.1 + k - vm.1) % k) = m := by
        change min ((m + k - 0) % k) ((0 + k - m) % k) = m
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.zero_add,
          show k - m = m by omega, Nat.mod_eq_of_lt (by omega), min_self]
      omega
    · have hodd : k = 2 * m - 1 := by omega
      have hm3 : 3 ≤ m := by omega
      rw [hodd]
      exact not_isKRainbowConnected_odd_cycleGraph hm3

private lemma acyclic_first_edge_of_mem_support {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {x y x' : V} {P : G.Walk x y} (hP : P.IsPath)
    (hxx' : G.Adj x x') (hx'_in : x' ∈ P.support) (hs₁ : s(x, x') ∈ G.edgeSet) :
    (⟨s(x, x'), hs₁⟩ : G.edgeSet) ∈ P.edgeList := by
  cases P with
  | nil => exact (hxx'.ne (List.mem_singleton.mp hx'_in).symm).elim
  | cons hxz Q =>
    have hx'_eq : x' = Walk.snd (Walk.cons hxz Q) := hacyc.eq_snd_of_adj_start hP hxx' hx'_in
    simp only [Walk.snd_cons] at hx'_eq
    subst hx'_eq
    simp [Walk.edgeList_cons]

private lemma isTree_rainbowConnectionNumber_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) :
    ((Fintype.card V - 1 : ℕ) : ℕ∞) ≤ G.rainbowConnectionNumber := by
  classical
  by_cases hsub : Subsingleton V
  · have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    simp [show Fintype.card V - 1 = 0 by omega]
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hcard_ge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    rw [show ((Fintype.card V - 1 : ℕ) : ℕ∞) = ((Fintype.card V - 2 : ℕ) : ℕ∞) + 1 from by
      exact_mod_cast (by omega : Fintype.card V - 1 = (Fintype.card V - 2) + 1)]
    rw [add_one_le_rainbowConnectionNumber_iff]
    intro hbad
    rcases isKRainbowConnected_iff.mp hbad with ⟨c, hc⟩
    have hedge_card : Fintype.card G.edgeSet = Fintype.card V - 1 := by
      have h1 := hTree.card_edgeFinset
      rw [← G.edgeFinset_card]
      omega
    have hnot_inj : ¬ Function.Injective c := by
      intro hinj
      have hle := Fintype.card_le_of_injective c hinj
      rw [hedge_card, Fintype.card_fin] at hle; omega
    rcases Function.not_injective_iff.mp hnot_inj with ⟨⟨e₁, hs₁⟩, ⟨e₂, hs₂⟩, he_col, he_ne⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hadj₁ : G.Adj a₁ b₁ := hs₁
        have hadj₂ : G.Adj a₂ b₂ := hs₂
        let distPair (x y : V) : ℕ := (Classical.choose (hTree.existsUnique_path x y)).length
        let pairs : Finset (V × V) := ({a₁, b₁} : Finset V) ×ˢ ({a₂, b₂} : Finset V)
        obtain ⟨⟨x, y⟩, hxy_mem, hxy_max⟩ :=
          pairs.exists_max_image (fun q ↦ distPair q.1 q.2) ⟨(a₁, a₂), by simp [pairs]⟩
        simp only [pairs, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy_mem
        let x' : V := if x = a₁ then b₁ else a₁
        let y' : V := if y = a₂ then b₂ else a₂
        have hxx' : G.Adj x x' ∧ s(x, x') = s(a₁, b₁) := by
          rcases hxy_mem.1 with rfl | rfl
          · simp [x', hadj₁]
          · simp [x', hadj₁.ne.symm, hadj₁.symm, Sym2.eq_swap]
        have hyy' : G.Adj y y' ∧ s(y, y') = s(a₂, b₂) := by
          rcases hxy_mem.2 with rfl | rfl
          · simp [y', hadj₂]
          · simp [y', hadj₂.ne.symm, hadj₂.symm, Sym2.eq_swap]
        let Pxy : G.Walk x y := Classical.choose (hTree.existsUnique_path x y)
        have hPxy_path : Pxy.IsPath := (Classical.choose_spec (hTree.existsUnique_path x y)).1
        have hPxy_uniq := (Classical.choose_spec (hTree.existsUnique_path x y)).2
        have hx'_in : x' ∈ Pxy.support := by
          by_contra hx'_not
          let P' : G.Walk x' y := Walk.cons hxx'.1.symm Pxy
          have hP'_path : P'.IsPath := hPxy_path.cons hx'_not
          have hP'_eq : Classical.choose (hTree.existsUnique_path x' y) = P' :=
            ((Classical.choose_spec (hTree.existsUnique_path x' y)).2 P' hP'_path).symm
          have hmax_le := hxy_max (x', y) (by
            simp only [pairs, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rcases hxy_mem.1 with rfl | rfl <;> simp [x'], hxy_mem.2⟩)
          dsimp [distPair] at hmax_le; rw [hP'_eq] at hmax_le; simp [P', Pxy] at hmax_le
        have hy'_in : y' ∈ Pxy.support := by
          by_contra hy'_not
          let P' : G.Walk x y' := Pxy.concat hyy'.1
          have hP'_path : P'.IsPath := hPxy_path.concat hy'_not hyy'.1
          have hP'_eq : Classical.choose (hTree.existsUnique_path x y') = P' :=
            ((Classical.choose_spec (hTree.existsUnique_path x y')).2 P' hP'_path).symm
          have hmax_le := hxy_max (x, y') (by
            simp only [pairs, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨hxy_mem.1, by rcases hxy_mem.2 with rfl | rfl <;> simp [y']⟩)
          dsimp [distPair] at hmax_le; rw [hP'_eq] at hmax_le; simp [P', Pxy] at hmax_le
        have he₁_in : (⟨s(a₁, b₁), hs₁⟩ : G.edgeSet) ∈ Pxy.edgeList := by
          have h := acyclic_first_edge_of_mem_support hTree.2 hPxy_path hxx'.1 hx'_in
            (hxx'.2 ▸ hs₁)
          exact (show (⟨s(x, x'), hxx'.2 ▸ hs₁⟩ : G.edgeSet) = ⟨s(a₁, b₁), hs₁⟩ from
            Subtype.ext hxx'.2) ▸ h
        have he₂_in : (⟨s(a₂, b₂), hs₂⟩ : G.edgeSet) ∈ Pxy.edgeList := by
          have hy'_rev : y' ∈ Pxy.reverse.support := by
            rwa [Walk.support_reverse, List.mem_reverse]
          have h := acyclic_first_edge_of_mem_support hTree.2 hPxy_path.reverse hyy'.1 hy'_rev
            (hyy'.2 ▸ hs₂)
          rw [Walk.edgeList_reverse, List.mem_reverse] at h
          exact (show (⟨s(y, y'), hyy'.2 ▸ hs₂⟩ : G.edgeSet) = ⟨s(a₂, b₂), hs₂⟩ from
            Subtype.ext hyy'.2) ▸ h
        obtain ⟨Qxy, hQ_path, hQ_rain⟩ := isRainbowConnectedColoring_iff_isPath.mp hc x y
        have hQ_eq : Qxy = Pxy := hPxy_uniq Qxy hQ_path
        subst hQ_eq
        have hnodup_c : (Pxy.edgeList.map (c ·)).Nodup := Walk.isRainbow_iff.mp hQ_rain
        rw [List.nodup_iff_injective_get] at hnodup_c
        obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem he₁_in
        obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem he₂_in
        have hidx := @hnodup_c ⟨i₁, by rw [List.length_map]; exact hi₁⟩
          ⟨i₂, by rw [List.length_map]; exact hi₂⟩ (by
            simp [List.get_eq_getElem, hget₁, hget₂, he_col])
        simp only [Fin.mk.injEq] at hidx; subst hidx
        exact he_ne (hget₁.symm.trans hget₂)

/-- A finite connected graph `G` on `n` vertices satisfies `rc(G) = n - 1` if and only if `G` is a
tree. -/
theorem Connected.rainbowConnectionNumber_eq_card_sub_one_iff_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.rainbowConnectionNumber = (Fintype.card V - 1 : ℕ) ↔ G.IsTree := by
  classical
  refine ⟨fun hrc ↦ ⟨hG, ?_⟩, fun hTree ↦
    le_antisymm (Connected.rainbowConnectionNumber_le_card_sub_one hG)
      (isTree_rainbowConnectionNumber_ge hTree)⟩
  by_contra hnot_acyc
  rcases not_isAcyclic_iff_exists_isCycle.mp hnot_acyc with ⟨v₀, p, hp_cyc⟩
  let k : ℕ := p.length
  have hk3 : 3 ≤ k := hp_cyc.three_le_length
  rcases (cycleGraph_isContained_iff (by omega)).mpr ⟨v₀, p, hp_cyc, rfl⟩ with ⟨f, hf_inj⟩
  let U : Set V := Set.range f
  have hU_card : U.ncard = k := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_ge : k ≤ Fintype.card V := by
    have hle := Set.ncard_le_ncard (Set.subset_univ U) (Set.toFinite _)
    rwa [hU_card, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  let eU : Fin k ≃ U := Equiv.ofInjective f hf_inj
  let H : SimpleGraph U := (cycleGraph k).map eU.toEmbedding
  have hiso : cycleGraph k ≃g H := Iso.map eU (cycleGraph k)
  have hH_le : H ≤ G.induce U := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨_, i, j, hij, hi, hj⟩
    have hfi : f i = a := congrArg Subtype.val hi
    have hfj : f j = b := congrArg Subtype.val hj
    change G.Adj a b
    rw [← hfi, ← hfj]
    exact f.map_rel hij
  have hH_rc : H.IsKRainbowConnected (k - 2) := by
    rw [← hiso.isKRainbowConnected_iff]
    by_cases hk_eq3 : k = 3
    · rw [hk_eq3]; exact isKRainbowConnected_one_iff.mpr cycleGraph_three_eq_top
    · exact (isKRainbowConnected_cycleGraph_ceil_half (by omega)).mono (by omega)
  have hUne : U.Nonempty := ⟨f ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
  have hG_rc := Connected.isKRainbowConnected_add_compl_ncard hG hUne (hH_rc.mono_graph hH_le)
  have hcompl_card : Uᶜ.ncard = Fintype.card V - k := by
    have hsum := Set.ncard_add_ncard_compl U
    rw [hU_card, Nat.card_eq_fintype_card] at hsum
    omega
  rw [hcompl_card, show k - 2 + (Fintype.card V - k) = Fintype.card V - 2 by omega] at hG_rc
  have hle : G.rainbowConnectionNumber ≤ (Fintype.card V - 2 : ℕ) :=
    rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr hG_rc
  rw [hrc] at hle
  have := Nat.cast_le.mp hle
  omega

end PaperLib.SimpleGraph
