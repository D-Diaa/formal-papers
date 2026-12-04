module

public import PaperLib.Dynamics.FixedPoint.BooleanNetwork

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-of-Two Limit Cycles for Vertex-Disjoint Cycle Digraphs

This module proves that if a finite digraph `G` has vertex-disjoint directed cycles whose lengths
are all powers of two, then every periodic configuration of every Boolean network `f ∈ F(G)` has
minimal period a power of two.

## Main definitions

* `PaperLib.BooleanNetwork.digraphSquare`: the two-step digraph `G^2`.
* `PaperLib.BooleanNetwork.outNeSelf`: vertices with an out-neighbor distinct from themselves.
* `PaperLib.BooleanNetwork.IsPowTwo`, `SCCSet`, `HasDisjointPowTwoCycles`: vertex-disjoint
  power-of-two cycle structure.

## Main results

* `PaperLib.BooleanNetwork.pow_two_periods_of_iterate_two`: if every periodic point of `f^[2]`
  has power-of-two minimal period, then so does every periodic point of `f`.
* `PaperLib.BooleanNetwork.hasDisjointPowTwoCycles_square`: `G^2` inherits vertex-disjoint
  power-of-two cycles and `N(G^2) ⊆ N(G)`.
* `PaperLib.BooleanNetwork.interactionGraph_iterate_two_le_square`: `G_{f^[2]} ≤ G_f^2`.
* `PaperLib.BooleanNetwork.periodic_length_pow_two_of_disjoint_pow_two_cycles`: every periodic
  configuration of every `f ∈ F(G)` has minimal period a power of two.

## References

* J. Demongeot, M. Noual, S. Sené, *Combinatorics of Boolean automata circuits dynamics*,
  Discrete Appl. Math. 160 (2012), 398–415. doi:10.1016/j.dam.2011.11.005
-/

public section

namespace PaperLib.BooleanNetwork

open Function Relation

universe u

/-! ### Power-of-two limit cycles on disjoint-cycle digraphs -/

/-- The two-step digraph `G^2` with an arc `(u, w)` whenever there exists `z` with `G.Adj u z`
and `G.Adj z w`. -/
@[expose]
def digraphSquare {V : Type u} (G : Digraph V) : Digraph V where
  Adj u w := ∃ z : V, G.Adj u z ∧ G.Adj z w

theorem digraphSquare_adj_iff {V : Type u} (G : Digraph V) (u w : V) :
    (digraphSquare G).Adj u w ↔ ∃ z : V, G.Adj u z ∧ G.Adj z w := Iff.rfl

@[simp] theorem isPowTwo_one : IsPowTwo 1 := ⟨0, rfl⟩

@[simp] theorem isPowTwo_two_pow (k : ℕ) : IsPowTwo (2 ^ k) := ⟨k, rfl⟩

/-- The set `N(G)` of vertices having an out-neighbor distinct from themselves. -/
@[expose]
def outNeSelf {V : Type u} (G : Digraph V) : Set V :=
  { v : V | ∃ w : V, w ≠ v ∧ G.Adj v w }

/-- The strong component of `v` in `G`. -/
@[expose]
def SCCSet {V : Type u} (G : Digraph V) (v : V) : Set V :=
  { w : V | ReflTransGen G.Adj v w ∧ ReflTransGen G.Adj w v }

@[simp] theorem mem_sccSet_self {V : Type u} (G : Digraph V) (v : V) : v ∈ SCCSet G v :=
  ⟨.refl, .refl⟩

theorem mem_sccSet_iff {V : Type u} (G : Digraph V) (v w : V) :
    w ∈ SCCSet G v ↔ ReflTransGen G.Adj v w ∧ ReflTransGen G.Adj w v := Iff.rfl

/-- Every strong component of `G` with at least one directed cycle is a single chordless cycle of
length a power of two (equivalently, no two directed cycles share a vertex and all cycles have
power-of-two length). -/
@[expose]
def HasDisjointPowTwoCycles {V : Type u} (G : Digraph V) : Prop :=
  ∀ v : V, TransGen G.Adj v v →
    ∃ (ℓ : ℕ) (a : Fin ℓ → V), IsPowTwo ℓ ∧ 0 < ℓ ∧ Function.Injective a ∧
      Set.range a = SCCSet G v ∧
      ∀ u w, u ∈ SCCSet G v → w ∈ SCCSet G v →
        (G.Adj u w ↔ ∃ i : Fin ℓ, u = a i ∧
          w = a ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

/-- If every periodic point of `f^[2]` has minimal period a power of two, then every periodic
point of `f` has minimal period a power of two. -/
theorem pow_two_periods_of_iterate_two {α : Type u} {f : α → α}
    (h2 : ∀ x ∈ Function.periodicPts (f^[2]), IsPowTwo (Function.minimalPeriod (f^[2]) x)) :
    ∀ x ∈ Function.periodicPts f, IsPowTwo (Function.minimalPeriod f x) := by
  intro x hx
  have hx2 : x ∈ Function.periodicPts (f^[2]) := by
    obtain ⟨p, hp, hpt⟩ := hx
    exact ⟨p, hp, hpt.iterate 2⟩
  obtain ⟨k, hk⟩ := h2 x hx2
  have hdiv : Function.minimalPeriod (f^[2]) x =
      Function.minimalPeriod f x / Nat.gcd (Function.minimalPeriod f x) 2 :=
    Function.minimalPeriod_iterate_eq_div_gcd (by decide : (2 : ℕ) ≠ 0)
  rw [hdiv] at hk
  have hpos : 0 < Function.minimalPeriod f x := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hgcd : Nat.gcd (Function.minimalPeriod f x) 2 = 1 ∨
      Nat.gcd (Function.minimalPeriod f x) 2 = 2 := by
    have hdvd : Nat.gcd (Function.minimalPeriod f x) 2 ∣ 2 := Nat.gcd_dvd_right _ _
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hgt : 0 < Nat.gcd (Function.minimalPeriod f x) 2 := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  rcases hgcd with h1 | h2g
  · rw [h1, Nat.div_one] at hk; exact ⟨k, hk⟩
  · have hdvd2 : 2 ∣ Function.minimalPeriod f x := h2g ▸ Nat.gcd_dvd_left _ _
    rw [h2g] at hk
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Nat.mul_comm, ← hk]
    exact (Nat.mul_div_cancel' hdvd2).symm

private theorem reflTransGen_of_square {V : Type u} {G : Digraph V} {u w : V}
    (h : ReflTransGen (digraphSquare G).Adj u w) : ReflTransGen G.Adj u w := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨z, h1, h2⟩ := hstep
    exact (ih.tail h1).tail h2

private theorem transGen_of_square {V : Type u} {G : Digraph V} {u w : V}
    (h : TransGen (digraphSquare G).Adj u w) : TransGen G.Adj u w := by
  induction h with
  | single hstep =>
    obtain ⟨z, h1, h2⟩ := hstep
    exact TransGen.tail (TransGen.single h1) h2
  | tail _ hstep ih =>
    obtain ⟨z, h1, h2⟩ := hstep
    exact (ih.tail h1).tail h2

private theorem rtg_mono {V : Type u} {r s : V → V → Prop} (h : ∀ a b, r a b → s a b)
    {x y : V} (hr : ReflTransGen r x y) : ReflTransGen s x y := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

private theorem tg_mono {V : Type u} {r s : V → V → Prop} (h : ∀ a b, r a b → s a b)
    {x y : V} (hr : TransGen r x y) : TransGen s x y := by
  induction hr with
  | single hxy => exact TransGen.single (h _ _ hxy)
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

private theorem tg_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (g : α → β)
    (h : ∀ a b, R a b → S (g a) (g b)) {a b : α} (hr : TransGen R a b) :
    TransGen S (g a) (g b) := by
  induction hr with
  | single h1 => exact TransGen.single (h _ _ h1)
  | tail _ h1 ih => exact ih.tail (h _ _ h1)

private theorem hasDisjointPowTwoCycles_of_le {V : Type u} {G G' : Digraph V}
    (hle : ∀ u w, G'.Adj u w → G.Adj u w) (hG : HasDisjointPowTwoCycles G) :
    HasDisjointPowTwoCycles G' := by
  intro v hv
  have hvG : TransGen G.Adj v v := tg_mono hle hv
  obtain ⟨ℓ, a, hpow, hℓ, hinj, hrange, hadj⟩ := hG v hvG
  have hsub : SCCSet G' v ⊆ SCCSet G v := fun w ⟨h1, h2⟩ ↦ ⟨rtg_mono hle h1, rtg_mono hle h2⟩
  have hreach_cycle : ∀ {u w : V}, u ∈ SCCSet G' v → ReflTransGen G'.Adj u w →
      w ∈ SCCSet G' v → ∀ i j : Fin ℓ, u = a i → w = a j →
      ∀ k : ℕ, k ≤ (j.val + ℓ - i.val) % ℓ →
        ReflTransGen G'.Adj u (a ⟨(i.val + k) % ℓ, Nat.mod_lt _ hℓ⟩) := by
    intro u w hu hrt hw i j hui hwj
    have hpath : ∀ {x y : V}, x ∈ SCCSet G v → y ∈ SCCSet G v → ReflTransGen G'.Adj x y →
        ∀ ix iy : Fin ℓ, x = a ix → y = a iy →
        ∀ d : ℕ, (ix.val + d) % ℓ = iy.val → d < ℓ →
          (∀ m, m ≤ d → ReflTransGen G'.Adj x (a ⟨(ix.val + m) % ℓ, Nat.mod_lt _ hℓ⟩)) ∨
          (d = 0) := by
      intro x y hx hy hxy
      induction hxy using ReflTransGen.head_induction_on with
      | refl =>
        intro ix iy hix hiy d hd hdlt
        have : ix = iy := hinj (hix.symm.trans hiy)
        subst this
        by_cases hd0 : d = 0
        · exact Or.inr hd0
        · exfalso
          have h1 : (ix.val + d) % ℓ ≠ ix.val := by
            have := ix.isLt
            by_cases hsum : ix.val + d < ℓ
            · rw [Nat.mod_eq_of_lt hsum]; omega
            · rw [show ix.val + d = (ix.val + d - ℓ) + ℓ by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega
          exact h1 hd
      | @head p q hstep hrest ih =>
        intro ip iq hip hiq d hd hdlt
        have hpG : p ∈ SCCSet G v := hx
        have hqG : q ∈ SCCSet G v := by
          have hpq : ReflTransGen G.Adj p q := ReflTransGen.single (hle _ _ hstep)
          have hqp : ReflTransGen G.Adj q p := (rtg_mono hle hrest).trans (hy.2.trans hpG.1)
          exact ⟨hpG.1.trans hpq, hqp.trans hpG.2⟩
        have hadj_pq : G.Adj p q := hle _ _ hstep
        obtain ⟨i', hp', hq'⟩ := (hadj p q hpG hqG).1 hadj_pq
        have hi'_eq : i' = ip := hinj (hp'.symm.trans hip)
        subst i'
        by_cases hd0 : d = 0
        · exact Or.inr hd0
        · left
          intro m hm
          by_cases hm0 : m = 0
          · subst hm0
            have h0 : (⟨(ip.val + 0) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ip :=
              Fin.ext (by simp [Nat.mod_eq_of_lt ip.isLt])
            rw [h0, ← hip]
          · let inxt : Fin ℓ := ⟨(ip.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
            have hstep' : ReflTransGen G'.Adj p (a inxt) := hq' ▸ ReflTransGen.single hstep
            have hd' : (inxt.val + (d - 1)) % ℓ = iq.val := by
              dsimp only [inxt]
              rw [Nat.mod_add_mod, show ip.val + 1 + (d - 1) = ip.val + d by omega, hd]
            rcases ih hqG inxt iq hq' hiq (d - 1) hd' (by omega) with hih | hd1
            · have hm1 := hih (m - 1) (by omega)
              have hidx : (inxt.val + (m - 1)) % ℓ = (ip.val + m) % ℓ := by
                dsimp only [inxt]
                rw [Nat.mod_add_mod, show ip.val + 1 + (m - 1) = ip.val + m by omega]
              have := hstep'.trans (hq' ▸ hm1)
              simpa [hidx] using this
            · have hm1 : m = 1 := by omega
              subst hm1; exact hstep'
    intro k hk
    by_cases hij : i = j
    · subst hij
      have hmod : (i.val + ℓ - i.val) % ℓ = 0 := by
        rw [show i.val + ℓ - i.val = ℓ by omega, Nat.mod_self]
      rw [hmod] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 : (⟨(i.val + 0) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      rw [h0, ← hui]
    · have hmod : (i.val + (j.val + ℓ - i.val) % ℓ) % ℓ = j.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hi := i.isLt; have hj := j.isLt
        rw [show i.val + (j.val + ℓ - i.val) = j.val + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      rcases hpath (hsub hu) (hsub hw) hrt i j hui hwj ((j.val + ℓ - i.val) % ℓ) hmod
          (Nat.mod_lt _ hℓ) with h | h0
      · exact h k hk
      · exfalso; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hmod
        exact hij (Fin.ext hmod)
  have hv_mem : v ∈ SCCSet G v := ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  obtain ⟨iv, hiv⟩ : ∃ iv : Fin ℓ, v = a iv := by
    have : v ∈ Set.range a := hrange.symm ▸ hv_mem
    obtain ⟨iv, hiv⟩ := this; exact ⟨iv, hiv.symm⟩
  have hstep_v : ∃ w, G'.Adj v w ∧ ReflTransGen G'.Adj w v := by
    suffices ∀ x y, TransGen G'.Adj x y → ∃ w, G'.Adj x w ∧ ReflTransGen G'.Adj w y from
      this v v hv
    intro x y hxy
    induction hxy with
    | single h => exact ⟨_, h, ReflTransGen.refl⟩
    | tail _ h ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h1, h2.tail h⟩
  obtain ⟨w, hvw, hwv⟩ := hstep_v
  have hwG : w ∈ SCCSet G v := ⟨ReflTransGen.single (hle _ _ hvw), rtg_mono hle hwv⟩
  obtain ⟨i', hvi', hwi'⟩ := (hadj v w hv_mem hwG).1 (hle _ _ hvw)
  have hi'_eq : i' = iv := hinj (hvi'.symm.trans hiv)
  subst i'
  let inxt : Fin ℓ := ⟨(iv.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
  have hw_scc' : w ∈ SCCSet G' v := ⟨ReflTransGen.single hvw, hwv⟩
  have hall_reach : ∀ j : Fin ℓ, ReflTransGen G'.Adj v (a j) ∧ ReflTransGen G'.Adj (a j) v := by
    intro j
    by_cases hj : j = iv
    · subst hj; rw [← hiv]; exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
    · have h1 : ReflTransGen G'.Adj w (a j) := by
        have hreach_wj := hreach_cycle hw_scc' hwv ⟨ReflTransGen.refl, ReflTransGen.refl⟩
          inxt iv hwi' hiv
        have hd_le : (j.val + ℓ - inxt.val) % ℓ ≤ (iv.val + ℓ - inxt.val) % ℓ := by
          by_cases hℓ1 : ℓ = 1
          · have : j = iv := Fin.ext (by have := j.isLt; have := iv.isLt; omega)
            exact (hj this).elim
          · have hinxt_val : inxt.val = (iv.val + 1) % ℓ := rfl
            have hjlt := j.isLt; have hivlt := iv.isLt
            have hjne : j.val ≠ iv.val := fun h ↦ hj (Fin.ext h)
            by_cases hwrap : iv.val + 1 = ℓ
            · have h0 : inxt.val = 0 := by rw [hinxt_val, hwrap, Nat.mod_self]
              rw [h0]
              have hmod1 : (j.val + ℓ - 0) % ℓ = j.val := by
                rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
              have hmod2 : (iv.val + ℓ - 0) % ℓ = iv.val := by
                rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hivlt]
              rw [hmod1, hmod2]; omega
            · have h1 : inxt.val = iv.val + 1 := by
                rw [hinxt_val, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have hmod2 : (iv.val + ℓ - (iv.val + 1)) % ℓ = ℓ - 1 := by
                rw [show iv.val + ℓ - (iv.val + 1) = ℓ - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hmod2]
              have := Nat.mod_lt (j.val + ℓ - (iv.val + 1)) hℓ; omega
        have hr := hreach_wj ((j.val + ℓ - inxt.val) % ℓ) hd_le
        have hidx : (inxt.val + (j.val + ℓ - inxt.val) % ℓ) % ℓ = j.val := by
          have hlt_i := inxt.isLt; have hlt_j := j.isLt
          generalize inxt.val = ix at hlt_i ⊢
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show ix + (j.val + ℓ - ix) = j.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt_j]
        simpa [hidx] using hr
      have h2 : ReflTransGen G'.Adj (a j) v := by
        have hreach_wj := hreach_cycle hw_scc' hwv ⟨ReflTransGen.refl, ReflTransGen.refl⟩
          inxt iv hwi' hiv
        have hstep_all : ∀ k : Fin ℓ, ReflTransGen G'.Adj v (a k) := fun k ↦ by
          by_cases hk : k = iv
          · subst hk; rw [← hiv]
          · have hd_le : (k.val + ℓ - inxt.val) % ℓ ≤ (iv.val + ℓ - inxt.val) % ℓ := by
              by_cases hℓ1 : ℓ = 1
              · exact (hk (Fin.ext (by have := k.isLt; have := iv.isLt; omega))).elim
              · have hinxt_val : inxt.val = (iv.val + 1) % ℓ := rfl
                have hklt := k.isLt; have hivlt := iv.isLt
                have hkne : k.val ≠ iv.val := fun h ↦ hk (Fin.ext h)
                by_cases hwrap : iv.val + 1 = ℓ
                · have h0 : inxt.val = 0 := by rw [hinxt_val, hwrap, Nat.mod_self]
                  rw [h0, Nat.sub_zero, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hivlt]; omega
                · have h1 : inxt.val = iv.val + 1 := by
                    rw [hinxt_val, Nat.mod_eq_of_lt (by omega)]
                  rw [h1]
                  have hmod2 : (iv.val + ℓ - (iv.val + 1)) % ℓ = ℓ - 1 := by
                    rw [show iv.val + ℓ - (iv.val + 1) =
                      ℓ - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod2]
                  have := Nat.mod_lt (k.val + ℓ - (iv.val + 1)) hℓ; omega
            have hr := hreach_wj ((k.val + ℓ - inxt.val) % ℓ) hd_le
            have hidx : (inxt.val + (k.val + ℓ - inxt.val) % ℓ) % ℓ = k.val := by
              have hlt_i := inxt.isLt; have hlt_k := k.isLt
              generalize inxt.val = ix at hlt_i ⊢
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show ix + (k.val + ℓ - ix) = k.val + ℓ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt_k]
            exact (ReflTransGen.single hvw).trans (by simpa [hidx] using hr)
        have hstep_from_j : ∀ m : ℕ, m ≤ (iv.val + ℓ - j.val) % ℓ →
            ReflTransGen G'.Adj (a j) (a ⟨(j.val + m) % ℓ, Nat.mod_lt _ hℓ⟩) := by
          have hedge : ∀ k : Fin ℓ, G'.Adj (a k) (a ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
            intro k
            by_cases hk : k = iv
            · subst hk; rwa [← hiv, ← hwi']
            · have hreach_k : ReflTransGen G'.Adj (a k) v →
                  G'.Adj (a k) (a ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
                intro hrk
                rcases ReflTransGen.cases_head hrk with hEq | ⟨q, hkq, hqv⟩
                · exact (hk (hinj (hEq.trans hiv))).elim
                · have hqG : q ∈ SCCSet G v :=
                    ⟨(rtg_mono hle (hstep_all k)).tail (hle _ _ hkq), rtg_mono hle hqv⟩
                  have hakG : a k ∈ SCCSet G v := by rw [← hrange]; exact ⟨k, rfl⟩
                  obtain ⟨k', hk1, hk2⟩ := (hadj (a k) q hakG hqG).1 (hle _ _ hkq)
                  have hk'_eq : k' = k := hinj hk1.symm
                  subst k'
                  exact hk2 ▸ hkq
              have hmem_walk : ∀ {x : V}, x ∈ SCCSet G v → ReflTransGen G'.Adj x v →
                  ∀ ix : Fin ℓ, x = a ix →
                  ∀ t : ℕ, t ≤ (iv.val + ℓ - ix.val) % ℓ →
                    ReflTransGen G'.Adj (a ⟨(ix.val + t) % ℓ, Nat.mod_lt _ hℓ⟩) v := by
                intro x hx hxv
                induction hxv using ReflTransGen.head_induction_on with
                | refl =>
                  intro ix hix t ht
                  have hix_eq : ix = iv := hinj (hix.symm.trans hiv)
                  subst ix
                  have h0 : (iv.val + ℓ - iv.val) % ℓ = 0 := by
                    rw [show iv.val + ℓ - iv.val = ℓ by omega, Nat.mod_self]
                  rw [h0] at ht
                  have ht0 : t = 0 := by omega
                  subst ht0
                  have h0 : (⟨(iv.val + 0) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = iv :=
                    Fin.ext (by simp [Nat.mod_eq_of_lt iv.isLt])
                  rw [h0, ← hiv]
                | @head p q hpq hqv ih =>
                  intro ip hip t ht
                  have hqG : q ∈ SCCSet G v :=
                    ⟨hx.1.tail (hle _ _ hpq), rtg_mono hle hqv⟩
                  obtain ⟨i'', hp'', hq''⟩ := (hadj p q hx hqG).1 (hle _ _ hpq)
                  have hi''_eq : i'' = ip := hinj (hp''.symm.trans hip)
                  subst i''
                  by_cases ht0 : t = 0
                  · subst ht0
                    have h0 : (⟨(ip.val + 0) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ip :=
                      Fin.ext (by simp [Nat.mod_eq_of_lt ip.isLt])
                    rw [h0, ← hip]
                    exact ReflTransGen.head hpq hqv
                  · let iq : Fin ℓ := ⟨(ip.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
                    have hle' : t - 1 ≤ (iv.val + ℓ - iq.val) % ℓ := by
                      have hip_ne : ip.val ≠ iv.val := by
                        intro heq
                        have hip_eq : ip = iv := Fin.ext heq
                        subst ip
                        have h0 : (iv.val + ℓ - iv.val) % ℓ = 0 := by
                          rw [show iv.val + ℓ - iv.val = ℓ by omega, Nat.mod_self]
                        omega
                      have hℓ1 : 1 < ℓ := by
                        have := ip.isLt; have := iv.isLt; omega
                      have hiplt := ip.isLt; have hivlt := iv.isLt
                      by_cases hwrap : ip.val + 1 = ℓ
                      · have h0 : iq.val = 0 := by simp [iq, hwrap]
                        rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hivlt]
                        have hmod : (iv.val + ℓ - ip.val) % ℓ = iv.val + 1 := by
                          rw [show iv.val + ℓ - ip.val = iv.val + 1 by omega,
                            Nat.mod_eq_of_lt (by omega)]
                        omega
                      · have h1 : iq.val = ip.val + 1 := Nat.mod_eq_of_lt (by omega)
                        rw [h1]
                        by_cases hlt : ip.val < iv.val
                        · rw [show iv.val + ℓ - ip.val = (iv.val - ip.val) + ℓ by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at ht
                          rw [show iv.val + ℓ - (ip.val + 1) = (iv.val - ip.val - 1) + ℓ by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                          omega
                        · rw [Nat.mod_eq_of_lt (by omega)] at ht
                          rw [Nat.mod_eq_of_lt (by omega)]
                          omega
                    have := ih hqG iq hq'' (t - 1) hle'
                    have hidx : (iq.val + (t - 1)) % ℓ = (ip.val + t) % ℓ := by
                      dsimp only [iq]
                      rw [Nat.mod_add_mod, show ip.val + 1 + (t - 1) = ip.val + t by omega]
                    simpa [hidx] using this
              have hkv : ReflTransGen G'.Adj (a k) v := by
                have hk_le : (k.val + ℓ - inxt.val) % ℓ ≤ (iv.val + ℓ - inxt.val) % ℓ := by
                  by_cases hℓ1 : ℓ = 1
                  · exact (hk (Fin.ext (by have := k.isLt; have := iv.isLt; omega))).elim
                  · have hinxt_val : inxt.val = (iv.val + 1) % ℓ := rfl
                    have hklt := k.isLt; have hivlt := iv.isLt
                    have hkne : k.val ≠ iv.val := fun h ↦ hk (Fin.ext h)
                    by_cases hwrap : iv.val + 1 = ℓ
                    · have h0 : inxt.val = 0 := by rw [hinxt_val, hwrap, Nat.mod_self]
                      rw [h0, Nat.sub_zero, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right,
                        Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hivlt]; omega
                    · have h1 : inxt.val = iv.val + 1 := by
                        rw [hinxt_val, Nat.mod_eq_of_lt (by omega)]
                      rw [h1]
                      have hmod2 : (iv.val + ℓ - (iv.val + 1)) % ℓ = ℓ - 1 := by
                        rw [show iv.val + ℓ - (iv.val + 1) = ℓ - 1 by omega,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [hmod2]
                      have := Nat.mod_lt (k.val + ℓ - (iv.val + 1)) hℓ; omega
                have := hmem_walk hwG hwv inxt hwi' ((k.val + ℓ - inxt.val) % ℓ) hk_le
                have hidx : (inxt.val + (k.val + ℓ - inxt.val) % ℓ) % ℓ = k.val := by
                  have hlt_i := inxt.isLt; have hlt_k := k.isLt
                  generalize inxt.val = ix at hlt_i ⊢
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show ix + (k.val + ℓ - ix) = k.val + ℓ by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hlt_k]
                simpa [hidx] using this
              exact hreach_k hkv
          intro m _
          induction m with
          | zero =>
            have h0 : (⟨(j.val + 0) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = j :=
              Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
            rw [h0]
          | succ m ih =>
            let im : Fin ℓ := ⟨(j.val + m) % ℓ, Nat.mod_lt _ hℓ⟩
            have hstep' := hedge im
            have hidx : (im.val + 1) % ℓ = (j.val + (m + 1)) % ℓ := by
              dsimp only [im]; rw [Nat.mod_add_mod, Nat.add_assoc]
            exact (ih (by omega)).tail (by simpa [hidx] using hstep')
        have hr := hstep_from_j ((iv.val + ℓ - j.val) % ℓ) le_rfl
        have hidx : (j.val + (iv.val + ℓ - j.val) % ℓ) % ℓ = iv.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have := j.isLt; have := iv.isLt
          rw [show j.val + (iv.val + ℓ - j.val) = iv.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simpa [hidx, ← hiv] using hr
      exact ⟨(ReflTransGen.single hvw).trans h1, h2⟩
  have hEq : SCCSet G' v = SCCSet G v := by
    apply Set.Subset.antisymm hsub
    intro w hw
    rw [← hrange] at hw
    obtain ⟨j, rfl⟩ := hw
    exact hall_reach j
  refine ⟨ℓ, a, hpow, hℓ, hinj, hEq.symm ▸ hrange, fun u w hu hw ↦ ?_⟩
  rw [hEq] at hu hw
  constructor
  · intro h'; exact (hadj u w hu hw).1 (hle _ _ h')
  · intro h'
    obtain ⟨i, rfl, rfl⟩ := (hadj u w hu hw).2 h' |> fun h'' ↦ h'
    -- Every cycle edge `(a i, a ((i+1)%ℓ))` is in `G'`, since `a i` reaches `v` and `v` reaches `a
    -- i`
    -- and every `G'`-step from `a i` inside `SCCSet G v` goes to `a ((i+1)%ℓ)`.
    have hstep_i : ∃ z, G'.Adj (a i) z ∧ z ∈ SCCSet G' v := by
      have h1 : ReflTransGen G'.Adj (a i) v := (hall_reach i).2
      have h2 : ReflTransGen G'.Adj v (a i) := (hall_reach i).1
      rcases ReflTransGen.cases_head h1 with hEq | ⟨z, hiz, hzv⟩
      · refine ⟨w, ?_, ?_⟩
        · have hi_eq : i = iv := hinj (hEq.trans hiv)
          subst i
          rw [← hiv]; exact hvw
        · have hi_eq : i = iv := hinj (hEq.trans hiv)
          subst i
          exact hw_scc'
      · exact ⟨z, hiz, ⟨(hall_reach i).1.tail hiz, hzv⟩⟩
    obtain ⟨z, hiz, hz_scc⟩ := hstep_i
    obtain ⟨i', h1', h2'⟩ := (hadj (a i) z hu (hsub hz_scc)).1 (hle _ _ hiz)
    have : i' = i := hinj h1'.symm
    subst this
    exact h2' ▸ hiz

/-- Structure of the digraph square `G^2`: if `G` has vertex-disjoint power-of-two cycles, then so
does `G^2`, with `N(G^2) ⊆ N(G)`. -/
theorem hasDisjointPowTwoCycles_square {V : Type u} {G : Digraph V}
    (hG : HasDisjointPowTwoCycles G) :
    HasDisjointPowTwoCycles (digraphSquare G) ∧
    outNeSelf (digraphSquare G) ⊆ outNeSelf G := by
  refine ⟨?_, ?_⟩
  · intro v hv
    have hvG : TransGen G.Adj v v := transGen_of_square hv
    obtain ⟨ℓ, a, ⟨k, hk⟩, hℓ, hinj, hrange, hadj⟩ := hG v hvG
    have hsub : SCCSet (digraphSquare G) v ⊆ SCCSet G v := fun w ⟨h1, h2⟩ ↦
      ⟨reflTransGen_of_square h1, reflTransGen_of_square h2⟩
    have hv_mem : v ∈ SCCSet G v := ⟨ReflTransGen.refl, ReflTransGen.refl⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin ℓ, v = a i₀ := by
      have : v ∈ Set.range a := hrange.symm ▸ hv_mem
      obtain ⟨i₀, hi₀⟩ := this; exact ⟨i₀, hi₀.symm⟩
    cases k with
    | zero =>
      have hℓ1 : ℓ = 1 := by simpa using hk
      subst hℓ1
      refine ⟨1, fun _ ↦ v, ⟨0, rfl⟩, Nat.one_pos, fun i j _ ↦ Fin.ext (by omega), ?_, ?_⟩
      · ext w
        simp only [Set.mem_range, exists_const]
        constructor
        · rintro rfl; exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
        · intro hw
          have hwG := hsub hw
          rw [← hrange] at hwG
          obtain ⟨j, rfl⟩ := hwG
          have : j = i₀ := Fin.ext (by omega)
          rw [this, ← hi₀]
      · intro u w hu hw
        have hu1 : u = v := by
          have := hsub hu; rw [← hrange] at this; obtain ⟨j, rfl⟩ := this
          rw [show j = i₀ from Fin.ext (by omega), ← hi₀]
        have hw1 : w = v := by
          have := hsub hw; rw [← hrange] at this; obtain ⟨j, rfl⟩ := this
          rw [show j = i₀ from Fin.ext (by omega), ← hi₀]
        subst u; subst w
        have hv_loop : G.Adj v v := by
          rw [hi₀]
          exact (hadj _ _ (by rw [← hi₀]; exact hv_mem) (by rw [← hi₀]; exact hv_mem)).2
            ⟨i₀, rfl, by congr 1; apply Fin.ext; simp⟩
        exact ⟨fun _ ↦ ⟨⟨0, Nat.one_pos⟩, rfl, rfl⟩, fun _ ↦ ⟨v, hv_loop, hv_loop⟩⟩
    | succ k' =>
      let m := 2 ^ k'
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by positivity)
      have hℓ2m : ℓ = 2 * m := by rw [hk, pow_succ, Nat.mul_comm]
      let b : Fin m → V := fun r ↦ a ⟨(i₀.val + 2 * r.val) % ℓ, Nat.mod_lt _ hℓ⟩
      have hb_inj : Function.Injective b := by
        intro r₁ r₂ hr
        have hmod := congrArg Fin.val (hinj hr)
        have h1 : (i₀.val + 2 * r₁.val) % (2 * m) = (i₀.val + 2 * r₂.val) % (2 * m) := by
          simpa [hℓ2m] using hmod
        have hr1 := r₁.isLt; have hr2 := r₂.isLt
        have hdiff : (2 * r₁.val) % (2 * m) = (2 * r₂.val) % (2 * m) := by
          have := congrArg (fun t ↦ (t + (2 * m - i₀.val % (2 * m))) % (2 * m)) h1
          have hi0_lt : i₀.val % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
          have hsub_i0 (t : ℕ) : (i₀.val + t + (2 * m - i₀.val % (2 * m))) % (2 * m) =
              t % (2 * m) := by
            rw [show i₀.val + t + (2 * m - i₀.val % (2 * m)) =
              (i₀.val / (2 * m)) * (2 * m) + (i₀.val % (2 * m) + (2 * m - i₀.val % (2 * m))) + t
              by have := Nat.div_add_mod i₀.val (2 * m); nlinarith]
            rw [Nat.add_sub_cancel' (le_of_lt hi0_lt),
              show i₀.val / (2 * m) * (2 * m) + 2 * m + t =
                t + (i₀.val / (2 * m) + 1) * (2 * m) by ring, Nat.add_mul_mod_self_right]
          simpa [Nat.mod_add_mod, hsub_i0] using this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdiff
        exact Fin.ext (by omega)
      have hstep_b : ∀ r : Fin m,
          (digraphSquare G).Adj (b r) (b ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩) := by
        intro r
        let mid : V := a ⟨(i₀.val + 2 * r.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
        have hmid_mem : mid ∈ SCCSet G v := by rw [← hrange]; exact ⟨_, rfl⟩
        have hbr_mem : b r ∈ SCCSet G v := by rw [← hrange]; exact ⟨_, rfl⟩
        have hbn_mem : b ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩ ∈ SCCSet G v := by
          rw [← hrange]; exact ⟨_, rfl⟩
        refine ⟨mid, (hadj _ _ hbr_mem hmid_mem).2 ⟨_, rfl, ?_⟩,
          (hadj _ _ hmid_mem hbn_mem).2 ⟨_, rfl, ?_⟩⟩
        · apply congrArg a; apply Fin.ext; simp [Nat.mod_add_mod]
        · apply congrArg a; apply Fin.ext
          simp only
          rw [Nat.mod_add_mod]
          have : (i₀.val + 2 * ((r.val + 1) % m)) % ℓ = (i₀.val + 2 * r.val + 1 + 1) % ℓ := by
            let c : ℕ := i₀.val
            change (c + 2 * ((r.val + 1) % m)) % ℓ = (c + 2 * r.val + 1 + 1) % ℓ
            rw [hℓ2m]
            have h2m : 2 * ((r.val + 1) % m) = (2 * (r.val + 1)) % (2 * m) :=
              (Nat.mul_mod_mul_left 2 (r.val + 1) m).symm
            rw [Nat.add_mod, h2m, Nat.mod_mod, ← Nat.add_mod]
            congr 1
          exact this
      have hsq_adj : ∀ u w, u ∈ SCCSet G v → w ∈ SCCSet G v →
          (digraphSquare G).Adj u w →
          ∃ i : Fin ℓ, u = a i ∧ w = a ⟨(i.val + 2) % ℓ, Nat.mod_lt _ hℓ⟩ := by
        intro u w hu hw ⟨z, huz, hzw⟩
        have hz : z ∈ SCCSet G v :=
          ⟨hu.1.tail huz, (ReflTransGen.single hzw).trans hw.2⟩
        obtain ⟨i, rfl, hz_eq⟩ := (hadj u z hu hz).1 huz
        rw [hz_eq] at hzw hz
        obtain ⟨j, hj1, rfl⟩ := (hadj _ w hz hw).1 hzw
        have hj_eq : j = ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := hinj hj1.symm
        subst hj_eq
        refine ⟨i, rfl, ?_⟩
        apply congrArg a; apply Fin.ext; simp [Nat.mod_add_mod, Nat.add_assoc]
      have hrange_b : Set.range b = SCCSet (digraphSquare G) v := by
        ext w
        constructor
        · rintro ⟨r, rfl⟩
          have hreach_from : ∀ t : ℕ, ReflTransGen (digraphSquare G).Adj v
              (b ⟨t % m, Nat.mod_lt _ hm_pos⟩) := by
            intro t
            induction t with
            | zero =>
              have hb0 : b ⟨0 % m, Nat.mod_lt _ hm_pos⟩ = v := by
                simp only [b, Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt i₀.isLt,
                  hi₀]
              rw [hb0]
            | succ t ih =>
              have hst := hstep_b ⟨t % m, Nat.mod_lt _ hm_pos⟩
              have hidx : (t % m + 1) % m = (t + 1) % m := by rw [Nat.mod_add_mod]
              exact ih.tail (by simpa [hidx] using hst)
          have hreach_to : ∀ t : ℕ, t ≤ m →
              ReflTransGen (digraphSquare G).Adj (b ⟨(m - t) % m, Nat.mod_lt _ hm_pos⟩) v := by
            intro t
            induction t with
            | zero =>
              intro _
              have hb0 : b ⟨(m - 0) % m, Nat.mod_lt _ hm_pos⟩ = v := by
                simp only [b, Nat.sub_zero, Nat.mod_self, Nat.mul_zero, Nat.add_zero,
                  Nat.mod_eq_of_lt i₀.isLt, hi₀]
              rw [hb0]
            | succ t ih =>
              intro ht
              have hst := hstep_b ⟨(m - (t + 1)) % m, Nat.mod_lt _ hm_pos⟩
              have hidx : ((m - (t + 1)) % m + 1) % m = (m - t) % m := by
                rw [Nat.mod_add_mod, show m - (t + 1) + 1 = m - t by omega]
              have hst' : (digraphSquare G).Adj
                  (b ⟨(m - (t + 1)) % m, Nat.mod_lt _ hm_pos⟩)
                  (b ⟨(m - t) % m, Nat.mod_lt _ hm_pos⟩) := by
                convert hst using 2; exact Fin.ext hidx.symm
              exact ReflTransGen.head hst' (ih (by omega))
          refine ⟨by simpa [Nat.mod_eq_of_lt r.isLt] using hreach_from r.val, ?_⟩
          have hr_eq : (m - (m - r.val)) % m = r.val := by
            rw [show m - (m - r.val) = r.val by have := r.isLt; omega, Nat.mod_eq_of_lt r.isLt]
          simpa [hr_eq] using hreach_to (m - r.val) (Nat.sub_le _ _)
        · intro hw
          have hwalk : ∀ {x y : V}, x ∈ SCCSet G v → y ∈ SCCSet G v →
              ReflTransGen (digraphSquare G).Adj x y →
              x ∈ Set.range b → y ∈ Set.range b := by
            intro x y hx hy hxy
            induction hxy using ReflTransGen.head_induction_on with
            | refl => exact id
            | @head p q hpq hqy ih =>
              intro ⟨r, hr⟩
              have hqG : q ∈ SCCSet G v :=
                ⟨hx.1.trans (reflTransGen_of_square (ReflTransGen.single hpq)),
                (reflTransGen_of_square hqy).trans hy.2⟩
              obtain ⟨i, hip, hiq⟩ := hsq_adj p q hx hqG hpq
              have hr_val : i.val = (i₀.val + 2 * r.val) % ℓ := by
                have := hinj (hr.trans hip)
                exact (congrArg Fin.val this).symm
              apply ih hqG
              refine ⟨⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
              rw [hiq]
              apply congrArg a; apply Fin.ext
              simp only [hr_val, Nat.mod_add_mod]
              let c : ℕ := i₀.val
              change (c + 2 * ((r.val + 1) % m)) % ℓ = (c + 2 * r.val + 2) % ℓ
              rw [hℓ2m]
              have h2m : 2 * ((r.val + 1) % m) = (2 * (r.val + 1)) % (2 * m) :=
                (Nat.mul_mod_mul_left 2 (r.val + 1) m).symm
              rw [Nat.add_mod, h2m, Nat.mod_mod, ← Nat.add_mod]
              congr 1
          exact hwalk hv_mem (hsub hw) hw.1 ⟨⟨0, hm_pos⟩, by
            simp only [b, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt i₀.isLt, hi₀]⟩
      refine ⟨m, b, ⟨k', rfl⟩, hm_pos, hb_inj, hrange_b, fun u w hu hw ↦ ?_⟩
      constructor
      · intro hsq
        obtain ⟨i, rfl, rfl⟩ := hsq_adj u w (hsub hu) (hsub hw) hsq
        rw [← hrange_b] at hu
        obtain ⟨r, hr⟩ := hu
        have hi_eq : i = ⟨(i₀.val + 2 * r.val) % ℓ, Nat.mod_lt _ hℓ⟩ := hinj hr.symm
        refine ⟨r, hr.symm, ?_⟩
        rw [hi_eq]
        apply congrArg a; apply Fin.ext
        have hcalc : (i₀.val + 2 * ((r.val + 1) % m)) % ℓ = ((i₀.val + 2 * r.val) % ℓ + 2) % ℓ := by
          rw [Nat.mod_add_mod]
          let c : ℕ := i₀.val
          change (c + 2 * ((r.val + 1) % m)) % ℓ = (c + 2 * r.val + 2) % ℓ
          rw [hℓ2m]
          have h2m : 2 * ((r.val + 1) % m) = (2 * (r.val + 1)) % (2 * m) :=
            (Nat.mul_mod_mul_left 2 (r.val + 1) m).symm
          rw [Nat.add_mod, h2m, Nat.mod_mod, ← Nat.add_mod]
          congr 1
        exact hcalc.symm
      · rintro ⟨r, rfl, rfl⟩
        exact hstep_b r
  · intro v ⟨w, hwne, z, hvz, hzw⟩
    by_cases hzv : z = v
    · subst hzv; exact ⟨w, hwne, hzw⟩
    · exact ⟨z, hzv, hvz⟩

/-- The interaction graph of `f^[2]` is a subgraph of `G_f^2`. -/
theorem interactionGraph_iterate_two_le_square {V : Type u} [Finite V]
    (f : (V → Bool) → (V → Bool)) :
    ∀ u w, (interactionGraph (f^[2])).Adj u w →
      (digraphSquare (interactionGraph f)).Adj u w := by
  classical
  intro u w hadj
  obtain ⟨x, y, hxy, hne⟩ := hadj
  have hex : ∃ z, (interactionGraph f).Adj z w ∧ f x z ≠ f y z := by
    by_contra hno
    push Not at hno
    apply hne
    exact depends_only_on_inNeighbors f w hno
  obtain ⟨z, hzw, hfz⟩ := hex
  exact ⟨z, ⟨x, y, hxy, hfz⟩, hzw⟩

private theorem cycle_length_square_le {V : Type u} [Finite V] {G : Digraph V}
    (hG : HasDisjointPowTwoCycles G) (m : ℕ)
    (hm : ∀ v, TransGen G.Adj v v →
      ∀ ℓ (a : Fin ℓ → V), Function.Injective a → Set.range a = SCCSet G v → ℓ ≤ 2 * m) :
    ∀ v, TransGen (digraphSquare G).Adj v v →
      ∀ ℓ (b : Fin ℓ → V), Function.Injective b →
        Set.range b = SCCSet (digraphSquare G) v → ℓ ≤ max 1 m := by
  intro v hv ℓ b hinj hrange
  obtain ⟨ℓG, a, ⟨k, hk⟩, hℓG, hinjG, hrangeG, hadjG⟩ := hG v (transGen_of_square hv)
  have hℓG_le : ℓG ≤ 2 * m := hm v (transGen_of_square hv) ℓG a hinjG hrangeG
  -- Compare `ℓ` with `ℓG` via `SCCSet (digraphSquare G) v ⊆ SCCSet G v`.
  have : Fintype V := Fintype.ofFinite V
  have hcard_b : ℓ = (SCCSet (digraphSquare G) v).ncard := by
    rw [← hrange, Set.ncard_range_of_injective hinj]
    simp
  have hcard_a : ℓG = (SCCSet G v).ncard := by
    rw [← hrangeG, Set.ncard_range_of_injective hinjG]
    simp
  have hsub : SCCSet (digraphSquare G) v ⊆ SCCSet G v := fun w ⟨h1, h2⟩ ↦
    ⟨reflTransGen_of_square h1, reflTransGen_of_square h2⟩
  -- For `k = 0`, `ℓG = 1` so `ℓ ≤ 1`; for `k ≥ 1`, `SCCSet G^2 v` has exact size `2^(k-1)`.
  cases k with
  | zero =>
    have h1 : ℓG = 1 := by simpa using hk
    have : ℓ ≤ ℓG := by
      rw [hcard_b, hcard_a]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  | succ k' =>
    -- Every vertex of `SCCSet G v` with opposite parity is not in `SCCSet (digraphSquare G) v`
    -- (proved by parity of index in `a`!).
    have hv_mem : v ∈ SCCSet G v := ⟨ReflTransGen.refl, ReflTransGen.refl⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin ℓG, v = a i₀ := by
      have : v ∈ Set.range a := hrangeG.symm ▸ hv_mem
      obtain ⟨i₀, hi₀⟩ := this; exact ⟨i₀, hi₀.symm⟩
    have hparity : ∀ w ∈ SCCSet (digraphSquare G) v,
        ∃ i : Fin ℓG, w = a i ∧ i.val % 2 = i₀.val % 2 := by
      intro w hw
      have hwalk : ∀ {x y : V}, x ∈ SCCSet G v → y ∈ SCCSet G v →
          ReflTransGen (digraphSquare G).Adj x y →
          ∀ ix : Fin ℓG, x = a ix → ∃ iy : Fin ℓG, y = a iy ∧ iy.val % 2 = ix.val % 2 := by
        intro x y hx hy hxy
        induction hxy using ReflTransGen.head_induction_on with
        | refl => intro ix hix; exact ⟨ix, hix, rfl⟩
        | @head p q hpq hqy ih =>
          intro ip hip
          obtain ⟨z, hpz, hzq⟩ := hpq
          have hzG : z ∈ SCCSet G v :=
            ⟨hx.1.tail hpz,
             (ReflTransGen.single hzq).trans ((reflTransGen_of_square hqy).trans hy.2)⟩
          have hqG : q ∈ SCCSet G v :=
            ⟨hzG.1.tail hzq, (reflTransGen_of_square hqy).trans hy.2⟩
          obtain ⟨i1, hp1, hz1⟩ := (hadjG p z hx hzG).1 hpz
          obtain ⟨i2, hz2, hq2⟩ := (hadjG z q hzG hqG).1 hzq
          have h1 : i1 = ip := hinjG (hp1.symm.trans hip)
          subst i1
          have h2 : i2 = ⟨(ip.val + 1) % ℓG, Nat.mod_lt _ hℓG⟩ := hinjG (hz2.symm.trans hz1)
          subst i2
          obtain ⟨iy, hiy, hmod⟩ := ih hqG ⟨((ip.val + 1) % ℓG + 1) % ℓG, Nat.mod_lt _ hℓG⟩ hq2
          refine ⟨iy, hiy, hmod.trans ?_⟩
          change ((ip.val + 1) % ℓG + 1) % ℓG % 2 = ip.val % 2
          rw [Nat.mod_add_mod, show ip.val + 1 + 1 = ip.val + 2 by omega]
          have h2dvd : 2 ∣ ℓG := by rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod_right]
      exact hwalk hv_mem (hsub hw) hw.1 i₀ hi₀
    -- Map `Fin ℓ → Fin (ℓG / 2)` injectively!
    let half : Fin ℓ → Fin (ℓG / 2) := fun r ↦
      let i := Classical.choose (hparity (b r) (hrange.symm ▸ ⟨r, rfl⟩))
      ⟨i.val / 2, by
        have := i.isLt
        have h2dvd : 2 ∣ ℓG := by rw [hk, pow_succ]; exact dvd_mul_left 2 _
        omega⟩
    have hhalf_inj : Function.Injective half := by
      intro r₁ r₂ h
      have hs1 := Classical.choose_spec (hparity (b r₁) (hrange.symm ▸ ⟨r₁, rfl⟩))
      have hs2 := Classical.choose_spec (hparity (b r₂) (hrange.symm ▸ ⟨r₂, rfl⟩))
      have hdiv : (Classical.choose (hparity (b r₁) (hrange.symm ▸ ⟨r₁, rfl⟩))).val / 2 =
          (Classical.choose (hparity (b r₂) (hrange.symm ▸ ⟨r₂, rfl⟩))).val / 2 :=
        congrArg Fin.val h
      have hval : (Classical.choose (hparity (b r₁) (hrange.symm ▸ ⟨r₁, rfl⟩))).val =
          (Classical.choose (hparity (b r₂) (hrange.symm ▸ ⟨r₂, rfl⟩))).val := by
        have := hs1.2.trans hs2.2.symm; omega
      have hi : Classical.choose (hparity (b r₁) (hrange.symm ▸ ⟨r₁, rfl⟩)) =
          Classical.choose (hparity (b r₂) (hrange.symm ▸ ⟨r₂, rfl⟩)) := Fin.ext hval
      exact hinj ((hs1.1.trans (congrArg a hi)).trans hs2.1.symm)
    have hle_half : ℓ ≤ ℓG / 2 := by
      have := Fintype.card_le_of_injective half hhalf_inj
      simpa using this
    omega

/-- If `G` is a finite digraph whose directed cycles are vertex-disjoint and all have length a
power of two, then every periodic configuration of every `f ∈ F(G)` has minimal period a power of
two. -/
theorem periodic_length_pow_two_of_disjoint_pow_two_cycles {V : Type u} [Finite V] :
    ∀ {G : Digraph V}, HasDisjointPowTwoCycles G →
      ∀ {f : (V → Bool) → (V → Bool)}, f ∈ NetworksOver G →
        ∀ x ∈ Function.periodicPts f, IsPowTwo (Function.minimalPeriod f x) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Induct on maximum cycle length bound `m` (descending by halving), then on `|N(G)|`.
  suffices hmain : ∀ (m n : ℕ) {G : Digraph V},
      HasDisjointPowTwoCycles G →
      (∀ v, TransGen G.Adj v v → ∀ ℓ (a : Fin ℓ → V),
        Function.Injective a → Set.range a = SCCSet G v → ℓ ≤ m) →
      (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G).card ≤ n →
      ∀ {f : (V → Bool) → (V → Bool)}, f ∈ NetworksOver G →
        ∀ x ∈ Function.periodicPts f, IsPowTwo (Function.minimalPeriod f x) by
    intro G hG f hf x hx
    refine hmain (Fintype.card V) (Fintype.card V) hG (fun v _ ℓ a hinj _ ↦ ?_)
      (Finset.card_le_univ _) hf x hx
    simpa using Fintype.card_le_of_injective a hinj
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih_m =>
    intro n
    induction n with
    | zero =>
      intro G hG hm hn f hf x hx
      have hNempty : ∀ v, v ∉ outNeSelf G := fun v hv ↦ by
        have hmem : v ∈ Finset.univ.filter (fun w : V ↦ w ∈ outNeSelf G) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩
        have := Finset.card_pos.2 ⟨v, hmem⟩
        omega
      -- Every arc of `G` is a self-loop, so every `f_v` depends only on `x_v`, hence `f^[2] x = x`.
      have hself : ∀ u v, G.Adj u v → u = v := fun u v huv ↦ by
        by_contra hne
        exact hNempty u ⟨v, Ne.symm hne, huv⟩
      have hper2 : f^[2] x = x := by
        -- Every coordinate of `f` satisfies `(f y) v = g_v (y v)` for a `Bool → Bool` function
        -- `g_v`.
        -- For any `g : Bool → Bool`, every periodic point of `g` has `g^[2] b = b`.
        have hcoord : ∀ v, ∃ g : Bool → Bool, ∀ y : V → Bool, f y v = g (y v) := fun v ↦ by
          refine ⟨fun b ↦ f (fun _ ↦ b) v, fun y ↦ ?_⟩
          apply depends_only_on_inNeighbors f v
          intro u hu; rw [hf] at hu
          rw [hself u v hu]
        funext v
        obtain ⟨g, hg⟩ := hcoord v
        have hiter : ∀ t (y : V → Bool), f^[t] y v = g^[t] (y v) := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro y
            rw [Function.iterate_succ_apply', hg, ih, Function.iterate_succ_apply']
        obtain ⟨p, hp, hpt⟩ := hx
        have hgv : g^[p] (x v) = x v := by
          have := congrFun hpt v; rwa [hiter p x] at this
        have h2v : g^[2] (x v) = x v := by
          -- Case split on the 4 functions `Bool → Bool`.
          cases hg0 : g false <;> cases hg1 : g true
          · have hconst : ∀ k ≥ 1, ∀ b, g^[k] b = false := by
              intro k hk; induction k with
              | zero => omega
              | succ k ih =>
                intro b; rw [Function.iterate_succ_apply']
                cases g^[k] b <;> assumption
            have hx0 : x v = false := by rw [← hgv]; exact hconst p hp (x v)
            rw [hx0]; exact hconst 2 (by omega) false
          · have hid : ∀ b, g b = b := fun b ↦ by cases b <;> assumption
            simp [Function.iterate_succ_apply', hid]
          · have hnot : ∀ b, g b = !b := fun b ↦ by cases b <;> assumption
            simp [Function.iterate_succ_apply', hnot]
          · have hconst : ∀ k ≥ 1, ∀ b, g^[k] b = true := by
              intro k hk; induction k with
              | zero => omega
              | succ k ih =>
                intro b; rw [Function.iterate_succ_apply']
                cases g^[k] b <;> assumption
            have hx1 : x v = true := by rw [← hgv]; exact hconst p hp (x v)
            rw [hx1]; exact hconst 2 (by omega) true
        rw [hiter 2 x, h2v]
      have hdvd : Function.minimalPeriod f x ∣ 2 :=
        Function.IsPeriodicPt.minimalPeriod_dvd hper2
      have hpos : 0 < Function.minimalPeriod f x := Function.minimalPeriod_pos_of_mem_periodicPts hx
      have hle2 := Nat.le_of_dvd (by omega) hdvd
      by_cases h1 : Function.minimalPeriod f x = 1
      · exact ⟨0, h1⟩
      · exact ⟨1, by omega⟩
    | succ n ih_n =>
      intro G hG hm hn f hf x hx
      by_cases hm1 : m ≤ 1
      · -- Case `m ≤ 1` (all cycles of `G` are loops) and `|N(G)| ≤ n + 1`.
        by_cases hcard : (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G).card ≤ n
        · exact ih_n hG hm hcard hf x hx
        · have hNne : (outNeSelf G).Nonempty := by
            have hpos : 0 < (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G).card := by omega
            obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
            exact ⟨v, (Finset.mem_filter.1 hv).2⟩
          -- `G` with self-loops removed is acyclic, so `G` restricted to `outNeSelf G` has a source
          -- `i`.
          let GnoLoop : Digraph (outNeSelf G) :=
            ⟨fun u w ↦ u.1 ≠ w.1 ∧ G.Adj u.1 w.1⟩
          have hnoLoop : IsAcyclicDigraph GnoLoop := by
            intro w hw
            have htrG : TransGen G.Adj w.1 w.1 :=
              tg_map Subtype.val (fun (_ _ : outNeSelf G) (h : GnoLoop.Adj _ _) ↦ h.2) hw
            obtain ⟨ℓ, a, -, hℓ, hinj, hrange, -⟩ := hG w.1 htrG
            have hℓ1 : ℓ ≤ 1 := (hm w.1 htrG ℓ a hinj hrange).trans hm1
            have hsub : Set.Subsingleton (SCCSet G w.1) := by
              rw [← hrange]
              intro u hu v hv
              obtain ⟨iu, rfl⟩ := hu
              obtain ⟨iv, rfl⟩ := hv
              have : iu = iv := Fin.ext (by have := iu.isLt; have := iv.isLt; omega)
              rw [this]
            have hhead : ∀ {x y : outNeSelf G}, TransGen GnoLoop.Adj x y →
                GnoLoop.Adj x y ∨ ∃ u : outNeSelf G, GnoLoop.Adj x u ∧
                  TransGen GnoLoop.Adj u y := by
              intro x y hxy; induction hxy with
              | single h => exact Or.inl h
              | tail _ h ih =>
                rcases ih with h1 | ⟨u, h1, h2⟩
                · exact Or.inr ⟨_, h1, TransGen.single h⟩
                · exact Or.inr ⟨u, h1, h2.tail h⟩
            rcases hhead hw with h | ⟨u, hu1, hu2⟩
            · exact h.1 rfl
            · have huG : u.1 ∈ SCCSet G w.1 :=
                ⟨ReflTransGen.single hu1.2,
                 (tg_map Subtype.val (fun (_ _ : outNeSelf G) (h : GnoLoop.Adj _ _) ↦ h.2)
                   hu2).to_reflTransGen⟩
              have hwG : w.1 ∈ SCCSet G w.1 := ⟨ReflTransGen.refl, ReflTransGen.refl⟩
              exact hu1.1 (hsub hwG huG)
          have : Nonempty (outNeSelf G) := hNne.to_subtype
          obtain ⟨⟨i, hiN⟩, hisrc⟩ := exists_source_of_isAcyclicDigraph hnoLoop
          have hno_other_in : ∀ u : V, u ≠ i → ¬ G.Adj u i := by
            intro u hui hui_adj
            have huN : u ∈ outNeSelf G := ⟨i, Ne.symm hui, hui_adj⟩
            exact hisrc ⟨u, huN⟩ ⟨hui, hui_adj⟩
          by_cases hil : G.Adj i i
          · -- `i` has itself as unique in-neighbor: `f^[2] y i = y i`, drop `i` from `N(G^(α))`.
            have hfi_flip : ∀ y : V → Bool, f^[2] y i = y i := by
              have hdep_only : ∀ y₁ y₂ : V → Bool, y₁ i = y₂ i → f y₁ i = f y₂ i :=
                fun y₁ y₂ hy ↦ depends_only_on_inNeighbors f i fun u hu ↦ by
                  rw [hf] at hu
                  by_cases hui : u = i
                  · subst hui; exact hy
                  · exact (hno_other_in u hui hu).elim
              have hdep_i : DependsEssentially f i i := by
                rw [← interactionGraph_adj, hf]; exact hil
              obtain ⟨y₁, y₂, -, hne⟩ := hdep_i
              have h01 : f (zeroConfig V) i ≠ f (fun _ ↦ true) i := by
                intro heq
                have hc (y : V → Bool) : f y i = f (zeroConfig V) i := by
                  cases hy : y i
                  · exact hdep_only y (zeroConfig V) hy
                  · exact (hdep_only y (fun _ ↦ true) hy).trans heq.symm
                exact hne ((hc y₁).trans (hc y₂).symm)
              intro y
              rw [Function.iterate_succ_apply', Function.iterate_one]
              cases h0 : f (zeroConfig V) i <;> cases h1 : f (fun _ ↦ true) i
              · exact (h01 (h0.trans h1.symm)).elim
              · have hid (z : V → Bool) : f z i = z i := by
                  cases hz : z i
                  · exact (hdep_only z (zeroConfig V) hz).trans h0
                  · exact (hdep_only z (fun _ ↦ true) hz).trans h1
                rw [hid, hid]
              · have hnot (z : V → Bool) : f z i = !z i := by
                  cases hz : z i
                  · exact (hdep_only z (zeroConfig V) hz).trans h0
                  · exact (hdep_only z (fun _ ↦ true) hz).trans h1
                rw [hnot, hnot, Bool.not_not]
              · exact (h01 (h0.trans h1.symm)).elim
            refine pow_two_periods_of_iterate_two ?_ x hx
            intro y hy
            let α : Bool := y i
            let fα : (V → Bool) → (V → Bool) := fun z ↦ f^[2] (Function.update z i α)
            let Gα : Digraph V := interactionGraph fα
            have hGα_le : ∀ u w, Gα.Adj u w → (digraphSquare G).Adj u w := by
              intro u w ⟨z₁, z₂, hz12, hne⟩
              have hu_ne : u ≠ i := by
                intro hui; subst hui
                apply hne
                have heq : Function.update z₁ u α = Function.update z₂ u α := by
                  funext v; by_cases hv : v = u
                  · subst hv; simp
                  · simp [hv, hz12 v hv]
                simp [fα, heq]
              have hadj2 : (interactionGraph (f^[2])).Adj u w :=
                ⟨Function.update z₁ i α, Function.update z₂ i α, fun v hv ↦ by
                  by_cases hvi : v = i
                  · subst hvi; simp
                  · simp [hvi, hz12 v hv], hne⟩
              rw [← hf]
              exact interactionGraph_iterate_two_le_square f u w hadj2
            have hi_not_Gα : i ∉ outNeSelf Gα := by
              rintro ⟨w, -, z₁, z₂, hz12, hne⟩
              apply hne
              have heq : Function.update z₁ i α = Function.update z₂ i α := by
                funext v; by_cases hv : v = i
                · subst hv; simp
                · simp [hv, hz12 v hv]
              simp [fα, heq]
            have hsq_struct := hasDisjointPowTwoCycles_square hG
            have hGα_struct : HasDisjointPowTwoCycles Gα :=
              hasDisjointPowTwoCycles_of_le hGα_le hsq_struct.1
            have hGα_m : ∀ v, TransGen Gα.Adj v v → ∀ ℓ (a : Fin ℓ → V),
                Function.Injective a → Set.range a = SCCSet Gα v → ℓ ≤ m := by
              intro v hv ℓ a hinj hrange
              have hle_max := cycle_length_square_le hG m (fun v hv ℓ a hinj hrange ↦ by
                have := hm v hv ℓ a hinj hrange; omega) v (tg_mono hGα_le hv)
              have hcard_a : ℓ = (SCCSet Gα v).ncard := by
                rw [← hrange, Set.ncard_range_of_injective hinj]; simp
              have hv_sq : TransGen (digraphSquare G).Adj v v := tg_mono hGα_le hv
              obtain ⟨ℓs, as, -, -, hinjs, hranges, -⟩ := hsq_struct.1 v hv_sq
              have hle_s : ℓs ≤ max 1 m := hle_max ℓs as hinjs hranges
              have hsub_s : SCCSet Gα v ⊆ SCCSet (digraphSquare G) v := fun w ⟨h1, h2⟩ ↦
                ⟨rtg_mono hGα_le h1, rtg_mono hGα_le h2⟩
              have hcard_s : ℓs = (SCCSet (digraphSquare G) v).ncard := by
                rw [← hranges, Set.ncard_range_of_injective hinjs]; simp
              have hℓ_le_s : ℓ ≤ ℓs := by
                rw [hcard_a, hcard_s]; exact Set.ncard_le_ncard hsub_s (Set.toFinite _)
              have hmax_le : max 1 m ≤ m := by
                have h1m : 1 ≤ m := by
                  have htr : TransGen G.Adj i i := TransGen.single hil
                  obtain ⟨ℓi, ai, -, hℓi, hinji, hrangei, -⟩ := hG i htr
                  have := hm i htr ℓi ai hinji hrangei; omega
                omega
              omega
            have hGα_N : (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf Gα).card ≤ n := by
              have hss : (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf Gα) ⊂
                  (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G) := by
                refine Finset.ssubset_iff_subset_ne.2 ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  exact hsq_struct.2 (by
                    obtain ⟨w, hwne, hadj⟩ := hv; exact ⟨w, hwne, hGα_le v w hadj⟩)
                · have : i ∈ Finset.univ.filter (fun v : V ↦ v ∈ outNeSelf Gα) := by
                    rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hiN⟩
                  exact hi_not_Gα (Finset.mem_filter.1 this).2
              have hlt := Finset.card_lt_card hss
              omega
            have hfα_iter : ∀ t, fα^[t] y = (f^[2])^[t] y := by
              intro t; induction t with
              | zero => rfl
              | succ t ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
                dsimp only [fα]
                have hyi : ((f^[2])^[t] y) i = α := by
                  clear ih
                  induction t with
                  | zero => rfl
                  | succ s ihs => rw [Function.iterate_succ_apply', hfi_flip, ihs]
                have hupd : Function.update ((f^[2])^[t] y) i α = (f^[2])^[t] y := by
                  funext v; by_cases hv : v = i
                  · subst hv; rw [Function.update_self]; exact hyi.symm
                  · simp [hv]
                rw [hupd]
            have hy_fα : y ∈ Function.periodicPts fα := by
              obtain ⟨p, hp, hpt⟩ := hy
              exact ⟨p, hp, by change fα^[p] y = y; rw [hfα_iter]; exact hpt⟩
            have hper_eq : Function.minimalPeriod fα y = Function.minimalPeriod (f^[2]) y := by
              apply Nat.dvd_antisymm
              · exact Function.IsPeriodicPt.minimalPeriod_dvd
                  (by change fα^[_] y =
                    y; rw [hfα_iter]; exact Function.isPeriodicPt_minimalPeriod _ _)
              · exact Function.IsPeriodicPt.minimalPeriod_dvd
                  (by change (f^[2])^[_] y =
                    y; rw [← hfα_iter]; exact Function.isPeriodicPt_minimalPeriod _ _)
            rw [← hper_eq]
            exact ih_n hGα_struct hGα_m hGα_N rfl y hy_fα
          · -- `i` is a source in `G`: `f y i = α` is constant, drop `i` from `N(G')`.
            have hconst : ∀ y : V → Bool, f y i = f (zeroConfig V) i := fun y ↦
              depends_only_on_inNeighbors f i fun u hu ↦ by
                rw [hf] at hu
                by_cases hui : u = i
                · subst hui; exact (hil hu).elim
                · exact (hno_other_in u hui hu).elim
            let α : Bool := f (zeroConfig V) i
            let f' : (V → Bool) → (V → Bool) := fun y ↦ f (Function.update y i α)
            let G' : Digraph V := interactionGraph f'
            have hG'_le : ∀ u w, G'.Adj u w → G.Adj u w := by
              intro u w ⟨z₁, z₂, hz12, hne⟩
              have hu_ne : u ≠ i := by
                intro hui; subst hui
                apply hne
                have heq : Function.update z₁ u α = Function.update z₂ u α := by
                  funext v; by_cases hv : v = u
                  · subst hv; simp
                  · simp [hv, hz12 v hv]
                simp [f', heq]
              rw [← hf]
              exact ⟨Function.update z₁ i α, Function.update z₂ i α, fun v hv ↦ by
                by_cases hvi : v = i
                · subst hvi; simp
                · simp [hvi, hz12 v hv], hne⟩
            have hi_not_G' : i ∉ outNeSelf G' := by
              rintro ⟨w, -, z₁, z₂, hz12, hne⟩
              apply hne
              have heq : Function.update z₁ i α = Function.update z₂ i α := by
                funext v; by_cases hv : v = i
                · subst hv; simp
                · simp [hv, hz12 v hv]
              simp [f', heq]
            have hG'_struct : HasDisjointPowTwoCycles G' := hasDisjointPowTwoCycles_of_le hG'_le hG
            have hG'_m : ∀ v, TransGen G'.Adj v v → ∀ ℓ (a : Fin ℓ → V),
                Function.Injective a → Set.range a = SCCSet G' v → ℓ ≤ m := by
              intro v hv ℓ a hinj hrange
              have hvG : TransGen G.Adj v v := tg_mono hG'_le hv
              obtain ⟨ℓG, aG, -, -, hinjG, hrangeG, -⟩ := hG v hvG
              have hcard_a : ℓ = (SCCSet G' v).ncard := by
                rw [← hrange, Set.ncard_range_of_injective hinj]; simp
              have hcard_G : ℓG = (SCCSet G v).ncard := by
                rw [← hrangeG, Set.ncard_range_of_injective hinjG]; simp
              have hle1 : ℓ ≤ ℓG := by
                rw [hcard_a, hcard_G]
                exact Set.ncard_le_ncard (fun w ⟨h1, h2⟩ ↦ ⟨rtg_mono hG'_le h1, rtg_mono hG'_le h2⟩)
                  (Set.toFinite _)
              exact hle1.trans (hm v hvG ℓG aG hinjG hrangeG)
            have hG'_N : (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G').card ≤ n := by
              have hss : (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G') ⊂
                  (Finset.univ.filter fun v : V ↦ v ∈ outNeSelf G) := by
                refine Finset.ssubset_iff_subset_ne.2 ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  obtain ⟨w, hwne, hadj⟩ := hv; exact ⟨w, hwne, hG'_le v w hadj⟩
                · have : i ∈ Finset.univ.filter (fun v : V ↦ v ∈ outNeSelf G') := by
                    rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hiN⟩
                  exact hi_not_G' (Finset.mem_filter.1 this).2
              have hlt := Finset.card_lt_card hss
              omega
            have hxi : ∀ t, (f^[t] x) i = α := by
              intro t
              obtain ⟨p, hp, hpt⟩ := hx
              cases t with
              | zero =>
                have hx_eq : x = f (f^[p - 1] x) := by
                  rw [← Function.iterate_succ_apply' f (p - 1) x, Nat.succ_eq_add_one,
                    Nat.sub_add_cancel hp]
                  exact hpt.symm
                rw [Function.iterate_zero_apply, hx_eq, hconst]
              | succ t =>
                rw [Function.iterate_succ_apply', hconst]
            have hf'_iter : ∀ t, f'^[t] x = f^[t] x := by
              intro t; induction t with
              | zero => rfl
              | succ t ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
                dsimp only [f']
                have hupd : Function.update (f^[t] x) i α = f^[t] x := by
                  funext v; by_cases hv : v = i
                  · subst hv; simp [hxi t]
                  · simp [hv]
                rw [hupd]
            have hx_f' : x ∈ Function.periodicPts f' := by
              obtain ⟨p, hp, hpt⟩ := hx
              exact ⟨p, hp, by change f'^[p] x = x; rw [hf'_iter]; exact hpt⟩
            have hper_eq : Function.minimalPeriod f' x = Function.minimalPeriod f x := by
              apply Nat.dvd_antisymm
              · exact Function.IsPeriodicPt.minimalPeriod_dvd
                  (by change f'^[_] x =
                    x; rw [hf'_iter]; exact Function.isPeriodicPt_minimalPeriod _ _)
              · exact Function.IsPeriodicPt.minimalPeriod_dvd
                  (by change f^[_] x =
                    x; rw [← hf'_iter]; exact Function.isPeriodicPt_minimalPeriod _ _)
            rw [← hper_eq]
            exact ih_n hG'_struct hG'_m hG'_N rfl x hx_f'
      · -- Case `m ≥ 2`: pass to `f^[2]` (`G_{f^[2]} ≤ G^2`, max cycle ≤ `m / 2 < m`).
        have hm2 : 2 ≤ m := by omega
        refine pow_two_periods_of_iterate_two ?_ x hx
        intro y hy
        let G2 := interactionGraph (f^[2])
        have hle_sq : ∀ u w, G2.Adj u w → (digraphSquare G).Adj u w := by
          intro u w huw; rw [← hf]
          exact interactionGraph_iterate_two_le_square f u w huw
        have hsq := (hasDisjointPowTwoCycles_square hG).1
        have hG2_struct : HasDisjointPowTwoCycles G2 := hasDisjointPowTwoCycles_of_le hle_sq hsq
        have hm_half_lt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
        have hG2_m : ∀ v, TransGen G2.Adj v v → ∀ ℓ (a : Fin ℓ → V),
            Function.Injective a → Set.range a = SCCSet G2 v → ℓ ≤ m / 2 := by
          intro v hv ℓ a hinj hrange
          have hv_sq : TransGen (digraphSquare G).Adj v v := tg_mono hle_sq hv
          have hsq_le := cycle_length_square_le hG (m / 2)
            (fun u hu ℓu au hinju hrangeu ↦ by
              have hpow : IsPowTwo ℓu := by
                obtain ⟨ℓu', au', hpow', -, hinju', hrangeu', -⟩ := hG u hu
                have h1 : ℓu = (SCCSet G u).ncard := by
                  rw [← hrangeu, Set.ncard_range_of_injective hinju]; simp
                have h2 : ℓu' = (SCCSet G u).ncard := by
                  rw [← hrangeu', Set.ncard_range_of_injective hinju']; simp
                rwa [h1, ← h2]
              have hle_m := hm u hu ℓu au hinju hrangeu
              -- Since `ℓu` is a power of 2 and `ℓu ≤ m`, wait: could `ℓu > 2 * (m / 2)` if `m` is
              -- odd?
              -- YES, if `m` is odd and `ℓu = m`, then `ℓu` is odd and a power of 2, so `ℓu = 1`!
              obtain ⟨k, rfl⟩ := hpow
              cases k with
              | zero => simp; omega
              | succ k' =>
                have : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ, Nat.mul_comm]
                omega)
          obtain ⟨ℓs, as, -, -, hinjs, hranges, -⟩ := hsq v hv_sq
          have hle_max := hsq_le v hv_sq ℓs as hinjs hranges
          have hcard_a : ℓ = (SCCSet G2 v).ncard := by
            rw [← hrange, Set.ncard_range_of_injective hinj]; simp
          have hcard_s : ℓs = (SCCSet (digraphSquare G) v).ncard := by
            rw [← hranges, Set.ncard_range_of_injective hinjs]; simp
          have hℓ_le_s : ℓ ≤ ℓs := by
            rw [hcard_a, hcard_s]
            exact Set.ncard_le_ncard (fun w ⟨h1, h2⟩ ↦ ⟨rtg_mono hle_sq h1, rtg_mono hle_sq h2⟩)
              (Set.toFinite _)
          have hmax_le : max 1 (m / 2) ≤ m / 2 := by omega
          omega
        exact ih_m (m / 2) hm_half_lt (Fintype.card V) hG2_struct hG2_m
          (Finset.card_le_univ _) rfl y hy

end PaperLib.BooleanNetwork
