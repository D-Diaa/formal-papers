module

public import PaperLib.Combinatorics.SimpleGraph.FriendsAndStrangers.Components
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Int.GCD

/-!
# Cycle-Base Connectivity Criterion and Star-on-Cycle Components

This module proves the Defant–Kravitz connectivity criterion for friends-and-strangers graphs on
cycle bases and the star-on-cycle component structure isomorphism for `2 ≤ n` (together with
boundary sharpness checks at `n = 0` and `n = 1`).

## Main declarations

- **Cycle connectivity criterion**:
  `PaperLib.SimpleGraph.AcyclicOrientation.forall_doubleFlipEquiv_iff_isAcyclic_and_gcd_eq_one`,
  `PaperLib.SimpleGraph.connected_friendsAndStrangers_cycleGraph_iff`,
  `PaperLib.SimpleGraph.connected_friendsAndStrangers_cycleGraph_iff_forall_dvd`,
  `PaperLib.SimpleGraph.not_gcd_eq_one_connected_friendsAndStrangers_cycleGraph_zero`.
- **Star-on-cycle component structure**:
  `PaperLib.SimpleGraph.cycleGraphStarGraphComponentIso`,
  `PaperLib.SimpleGraph.isEmpty_iso_cycleGraph_zero_friendsAndStrangers_cycleGraph_bot_zero`,
  `PaperLib.SimpleGraph.isEmpty_iso_cycleGraph_zero_friendsAndStrangers_cycleGraph_starGraph_one`.
-/

public section

open Function Relation

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

namespace AcyclicOrientation

open _root_.SimpleGraph.AcyclicOrientation

section ConnectivityCriterion

private lemma walkForwardCount_segment_eq {V : Type*} {G : SimpleGraph V}
    (α : G.AcyclicOrientation) {v : V} (c : G.Walk v v)
    (hstep_fwd : ∀ i : ℕ, i + 1 < c.length →
      α.toDigraph.Adj (c.getVert i) (c.getVert (i + 1)))
    (hstep_bwd : ¬ α.toDigraph.Adj (c.getVert (c.length - 1)) (c.getVert 0))
    {a : V} (p : G.Walk a v) {k : ℕ} (hk : k < c.length) (hlen : k + p.length = c.length)
    (hp_vert : ∀ i : ℕ, i < p.length → p.getVert i = c.getVert (k + i)) :
    walkForwardCount α p = if p.length ≤ 1 then 0 else p.length - 1 := by
  match p with
  | .nil => simp
  | .cons (u := x) (v := _) (w := v') hadj .nil =>
    have hx : x = c.getVert (c.length - 1) := by
      have := hp_vert 0 (by simp); rw [Walk.getVert_zero] at this
      rw [this, show k + 0 = c.length - 1 by simp at hlen; omega]
    have hnot : ¬ α.toDigraph.Adj x v' := by
      rw [hx]; simpa [c.getVert_zero] using hstep_bwd
    rw [walkForwardCount_cons_of_not_adj _ _ _ hnot]; simp
  | .cons (u := x) (v := y) (w := _) hadj (.cons hadj' r) =>
    have h01 : α.toDigraph.Adj x y := by
      have h0 := hp_vert 0 (by simp); have h1 := hp_vert 1 (by simp)
      rw [Walk.getVert_zero] at h0; rw [Walk.getVert_cons_succ, Walk.getVert_zero] at h1
      rw [h0, h1]; exact hstep_fwd k (by simp at hlen; omega)
    have hlen' : k + 1 + (Walk.cons hadj' r).length = c.length := by
      simp only [Walk.length_cons] at hlen ⊢; omega
    have ihq := walkForwardCount_segment_eq α c hstep_fwd hstep_bwd (.cons hadj' r)
      (by simp only [Walk.length_cons] at hlen; omega) hlen' fun i hi ↦ by
      have h := hp_vert (i + 1) (by simp only [Walk.length_cons] at hi ⊢; omega)
      rw [Walk.getVert_cons_succ] at h
      rw [h, show k + (i + 1) = k + 1 + i by omega]
    rw [walkForwardCount_cons_of_adj _ _ _ h01, ihq]
    cases r with
    | nil => simp
    | cons _ _ => simp [Walk.length_cons]; omega

private lemma isAcyclic_of_forall_doubleFlipEquiv {V : Type*} {G : SimpleGraph V} [Finite V]
    (h : ∀ α β : G.AcyclicOrientation, DoubleFlipEquiv α β) : G.IsAcyclic := by
  classical
  cases nonempty_fintype V
  intro v c hc
  let toLin := Fintype.equivFin V
  let idx : V → ℕ := fun w ↦
    if hw : ∃ i : Fin c.length, c.getVert i.1 = w then hw.choose.1 else c.length
  have hidx_eq : ∀ i : Fin c.length, idx (c.getVert i.1) = i.1 := fun i ↦ by
    have hex : ∃ j : Fin c.length, c.getVert j.1 = c.getVert i.1 := ⟨i, rfl⟩
    dsimp [idx]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg Fin.val (Fin.ext (hc.getVert_injOn'
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) hex.choose_spec))
  let key : V → ℕ ×ₗ Fin (Fintype.card V) := fun w ↦ toLex (idx w, toLin w)
  have hkey_inj : Function.Injective key := fun _ _ h ↦
    toLin.injective (congrArg (fun p : ℕ ×ₗ Fin (Fintype.card V) ↦ (ofLex p).2) h)
  let α := ofHeight G key fun _ _ hadj ↦ lt_or_gt_of_ne (hkey_inj.ne hadj.ne)
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hstep_fwd : ∀ i : ℕ, i + 1 < c.length →
      α.toDigraph.Adj (c.getVert i) (c.getVert (i + 1)) := fun i hi ↦ by
    rw [ofHeight_adj_iff]
    refine ⟨c.adj_getVert_succ (by omega), Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩
    have hi1 := hidx_eq ⟨i, by omega⟩; have hi2 := hidx_eq ⟨i + 1, hi⟩
    dsimp at hi1 hi2; change idx (c.getVert i) < idx (c.getVert (i + 1)); omega
  have hstep_bwd : ¬ α.toDigraph.Adj (c.getVert (c.length - 1)) (c.getVert 0) := by
    rw [ofHeight_adj_iff, not_and_or]
    refine Or.inr (not_lt_of_gt (Prod.Lex.lt_iff.mpr (Or.inl ?_)))
    have hi1 := hidx_eq ⟨0, by omega⟩; have hi2 := hidx_eq ⟨c.length - 1, by omega⟩
    dsimp at hi1 hi2; change idx (c.getVert 0) < idx (c.getVert (c.length - 1)); omega
  have hc_fwd : walkForwardCount α c = c.length - 1 := by
    rw [walkForwardCount_segment_eq α c hstep_fwd hstep_bwd c (by omega) (zero_add _)
      (fun i _ ↦ by simp)]
    simp [show ¬ c.length ≤ 1 by omega]
  have hc_rev : walkForwardCount α.reverse c = 1 := by
    rw [walkForwardCount_reverse_orientation]; have := walkForwardCount_add_reverse α c; omega
  have := (h α α.reverse).flipEquiv.walkForwardCount_closed_eq c; omega

private noncomputable def compSumWalkCount {V : Type*} {G : SimpleGraph V} [Fintype V]
    (ρ : G.AcyclicOrientation) : ℤ :=
  ∑ v : V, (walkForwardCount ρ
    (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some : ℤ)

private lemma compSumWalkCount_inFlip_modEq {V : Type*} {G : SimpleGraph V} [Fintype V]
    {d : ℕ} (hd : ∀ c : G.ConnectedComponent, d ∣ Nat.card c)
    (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s) :
    compSumWalkCount (inFlip ρ s hs) ≡ compSumWalkCount ρ + 1 [ZMOD (d : ℤ)] := by
  classical
  have hterm : ∀ v : V,
      (walkForwardCount (inFlip ρ s hs)
        (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some : ℤ) +
        (if (G.connectedComponentMk v).out = s then 1 else 0) =
      (walkForwardCount ρ
        (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some : ℤ) +
        (if v = s then 1 else 0) := fun v ↦ by
    exact_mod_cast inFlip_walkForwardCount_add_ite ρ s hs
      (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    fun v (_ : v ∈ Finset.univ) ↦ hterm v
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hdvd : (d : ℤ) ∣ ∑ v : V, (if (G.connectedComponentMk v).out = s then (1 : ℤ) else 0) := by
    by_cases hcs : (G.connectedComponentMk s).out = s
    · have hiff : ∀ v : V, (G.connectedComponentMk v).out = s ↔
          G.connectedComponentMk v = G.connectedComponentMk s := fun v ↦
        ⟨fun h ↦ by
          have hq : G.connectedComponentMk (G.connectedComponentMk v).out =
            G.connectedComponentMk v := Quot.out_eq _
          rw [h] at hq; exact hq.symm, fun h ↦ by rw [h, hcs]⟩
      have hset : (G.connectedComponentMk s).supp =
          ↑(Finset.univ.filter fun v : V ↦ (G.connectedComponentMk v).out = s) := by
        ext v; simp [ConnectedComponent.mem_supp_iff, hiff v]
      have hcard_eq : (Finset.univ.filter fun v : V ↦ (G.connectedComponentMk v).out = s).card =
          Nat.card (G.connectedComponentMk s) := by
        rw [← ConnectedComponent.ncard_supp, hset, Set.ncard_coe_finset]
      rw [show (∑ v : V, if (G.connectedComponentMk v).out = s then (1 : ℤ) else 0) =
          (Nat.card (G.connectedComponentMk s) : ℤ) by rw [Finset.sum_boole, hcard_eq]]
      exact Int.natCast_dvd_natCast.mpr (hd _)
    · have hzero : ∀ v : V, (if (G.connectedComponentMk v).out = s then (1 : ℤ) else 0) = 0 :=
        fun v ↦ by
          have hne : (G.connectedComponentMk v).out ≠ s := fun h ↦ by
            have hq : G.connectedComponentMk (G.connectedComponentMk v).out =
              G.connectedComponentMk v := Quot.out_eq _
            rw [h] at hq
            have hcs' : (G.connectedComponentMk s).out = (G.connectedComponentMk v).out := by
              rw [hq]
            exact hcs (hcs'.trans h)
          simp [hne]
      simp [Finset.sum_eq_zero fun v _ ↦ hzero v]
  obtain ⟨k, hk⟩ := hdvd
  change compSumWalkCount (inFlip ρ s hs) +
      ∑ v : V, (if (G.connectedComponentMk v).out = s then (1 : ℤ) else 0) =
    compSumWalkCount ρ + 1 at hsum
  rw [Int.ModEq, show compSumWalkCount (inFlip ρ s hs) =
    compSumWalkCount ρ + 1 - (d : ℤ) * k by linarith]
  simp [Int.sub_emod, Int.mul_emod_right]

private lemma compSumWalkCount_doubleFlipStep_modEq {V : Type*} {G : SimpleGraph V} [Fintype V]
    {d : ℕ} (hd : ∀ c : G.ConnectedComponent, d ∣ Nat.card c)
    {ρ₁ ρ₂ : G.AcyclicOrientation} (hstep : DoubleFlipStep ρ₁ ρ₂) :
    compSumWalkCount ρ₁ ≡ compSumWalkCount ρ₂ [ZMOD (d : ℤ)] := by
  obtain ⟨-, -, -, -, -, -, ρm, h1, h2⟩ := hstep
  obtain ⟨s, hs, rfl⟩ := inFlipStep_iff_exists_inFlip.mp h1
  obtain ⟨t, ht, h2'⟩ := inFlipStep_iff_exists_inFlip.mp h2
  have hm1 := compSumWalkCount_inFlip_modEq hd ρ₁ s hs
  have hm2 := compSumWalkCount_inFlip_modEq hd ρ₂ t ht
  rw [← h2'] at hm2
  exact Int.ModEq.add_right_cancel' 1 (hm1.symm.trans hm2)

private lemma gcd_eq_one_of_forall_doubleFlipEquiv {V : Type*} {G : SimpleGraph V} [Finite V]
    [Nonempty V] [Fintype G.ConnectedComponent]
    (h : ∀ α β : G.AcyclicOrientation, DoubleFlipEquiv α β) :
    Finset.univ.gcd (fun c : G.ConnectedComponent ↦ Nat.card c) = 1 := by
  cases nonempty_fintype V
  let d := Finset.univ.gcd (fun c : G.ConnectedComponent ↦ Nat.card c)
  have hd : ∀ c : G.ConnectedComponent, d ∣ Nat.card c := fun c ↦ Finset.gcd_dvd (Finset.mem_univ c)
  have hd_pos : 0 < d := by
    let v₀ : V := Classical.arbitrary V
    have : Nonempty (G.connectedComponentMk v₀) := ⟨⟨v₀, rfl⟩⟩
    exact Nat.pos_of_ne_zero fun h0 ↦
      Nat.card_pos.ne' (zero_dvd_iff.mp (h0 ▸ hd (G.connectedComponentMk v₀)))
  by_contra hne1
  obtain ⟨α⟩ := nonempty_acyclicOrientation G; obtain ⟨σ, hσ⟩ := exists_isLinearExtensionOf α
  let s := σ ⟨0, Fintype.card_pos⟩
  have hs := isSource_apply_zero_of_isLinearExtensionOf hσ Fintype.card_pos
  let β := inFlip α s hs
  have hmod_of_de : ∀ {ρ₁ ρ₂ : G.AcyclicOrientation}, DoubleFlipEquiv ρ₁ ρ₂ →
      compSumWalkCount ρ₁ ≡ compSumWalkCount ρ₂ [ZMOD (d : ℤ)] := fun hde ↦ by
    induction hde with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (compSumWalkCount_doubleFlipStep_modEq hd hstep)
  have hmod_de := hmod_of_de (h α β)
  have hcomb : compSumWalkCount α + 0 ≡ compSumWalkCount α + 1 [ZMOD (d : ℤ)] := by
    simpa [β] using hmod_de.trans (compSumWalkCount_inFlip_modEq hd α s hs)
  have h01 : (0 : ℤ) ≡ 1 [ZMOD (d : ℤ)] := Int.ModEq.add_left_cancel' (compSumWalkCount α) hcomb
  have hle1 : (d : ℤ) ≤ 1 :=
    Int.le_of_dvd zero_lt_one (Int.modEq_zero_iff_dvd.mp h01.symm |> fun h ↦ by simpa using h)
  omega

private lemma finset_sum_modEq {ι : Type*} {S : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD m]) : ∑ i ∈ S, f i ≡ ∑ i ∈ S, g i [ZMOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert x S' hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x S')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma exists_int_linear_comb_gcd {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ S, c i * (f i : ℤ) = ((S.gcd f : ℕ) : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert x S' hx ih =>
    obtain ⟨c', hc'⟩ := ih
    refine ⟨fun i ↦ if i = x then Nat.gcdA (f x) (S'.gcd f)
        else Nat.gcdB (f x) (S'.gcd f) * c' i, ?_⟩
    rw [Finset.sum_insert hx]; simp only [↓reduceIte]
    have hcongr : ∑ i ∈ S',
        (if i = x then Nat.gcdA (f x) (S'.gcd f) else Nat.gcdB (f x) (S'.gcd f) * c' i) *
          (f i : ℤ) = Nat.gcdB (f x) (S'.gcd f) * ∑ i ∈ S', c' i * (f i : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ x := fun h ↦ hx (h ▸ hi)
      simp only [hne, ↓reduceIte]; ring
    rw [hcongr, hc', Finset.gcd_insert]
    rw [show Nat.gcdA (f x) (S'.gcd f) * (f x : ℤ) +
          Nat.gcdB (f x) (S'.gcd f) * ((S'.gcd f : ℕ) : ℤ) =
        (f x : ℤ) * Nat.gcdA (f x) (S'.gcd f) +
          ((S'.gcd f : ℕ) : ℤ) * Nat.gcdB (f x) (S'.gcd f) by ring]
    exact (Nat.gcd_eq_gcd_ab (f x) (S'.gcd f)).symm

private lemma exists_bezout_nat_eq_add_mul {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (f : ι → ℕ) (hf : ∀ i ∈ S, 0 < f i) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hgcd : Nat.gcd n₀ (S.gcd f) = 1) (k₀ : ℕ) :
    ∃ (a : ι → ℕ) (q : ℕ), ∑ i ∈ S, a i * f i = k₀ + q * n₀ := by
  classical
  obtain ⟨c, hc⟩ := exists_int_linear_comb_gcd S f; obtain ⟨i₀, hi₀⟩ := hne
  let g := S.gcd f
  let b : ι → ℕ := fun i ↦ (((k₀ : ℤ) * Nat.gcdB n₀ g * c i) % (n₀ : ℤ) + n₀).toNat
  let a : ι → ℕ := fun i ↦ b i + if i = i₀ then k₀ * n₀ else 0
  have hnZ : (0 : ℤ) < n₀ := Int.natCast_pos.mpr hn₀
  have hb_mod : ∀ i, (b i : ℤ) ≡ (k₀ : ℤ) * Nat.gcdB n₀ g * c i [ZMOD (n₀ : ℤ)] := fun i ↦ by
    have hnn : 0 ≤ ((k₀ : ℤ) * Nat.gcdB n₀ g * c i) % (n₀ : ℤ) + n₀ := by
      have := Int.emod_nonneg ((k₀ : ℤ) * Nat.gcdB n₀ g * c i) hnZ.ne'; omega
    rw [show (b i : ℤ) = ((k₀ : ℤ) * Nat.gcdB n₀ g * c i) % (n₀ : ℤ) + n₀ from
      Int.toNat_of_nonneg hnn, Int.ModEq, Int.add_emod_right, Int.emod_emod]
  have hsum_mod : (∑ i ∈ S, (a i : ℤ) * (f i : ℤ)) ≡ (k₀ : ℤ) [ZMOD (n₀ : ℤ)] := by
    have ha_mod : ∀ i, (a i : ℤ) ≡ (k₀ : ℤ) * Nat.gcdB n₀ g * c i [ZMOD (n₀ : ℤ)] := fun i ↦ by
      dsimp [a]; push_cast; split_ifs
      · simpa [Int.ModEq, Int.add_emod, Int.mul_emod_left] using hb_mod i
      · simpa using hb_mod i
    have hsum1 : (∑ i ∈ S, (a i : ℤ) * (f i : ℤ)) ≡
        ∑ i ∈ S, ((k₀ : ℤ) * Nat.gcdB n₀ g * c i) * (f i : ℤ) [ZMOD (n₀ : ℤ)] :=
      finset_sum_modEq fun i _ ↦ (ha_mod i).mul_right _
    have hsum_eq : ∑ i ∈ S, ((k₀ : ℤ) * Nat.gcdB n₀ g * c i) * (f i : ℤ) =
        (k₀ : ℤ) * (Nat.gcdB n₀ g * (g : ℤ)) := by
      have h1 : (k₀ : ℤ) * (Nat.gcdB n₀ g * (g : ℤ)) =
          ((k₀ : ℤ) * Nat.gcdB n₀ g) * ∑ i ∈ S, c i * (f i : ℤ) := by
        rw [show (g : ℤ) = ((S.gcd f : ℕ) : ℤ) from rfl, ← hc]; ring
      rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hbez : (n₀ : ℤ) * Nat.gcdA n₀ g + (g : ℤ) * Nat.gcdB n₀ g = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hgcd]; rfl
    have hright : (k₀ : ℤ) * (Nat.gcdB n₀ g * (g : ℤ)) ≡ (k₀ : ℤ) [ZMOD (n₀ : ℤ)] := by
      rw [mul_comm (Nat.gcdB n₀ g),
        show (g : ℤ) * Nat.gcdB n₀ g = 1 - (n₀ : ℤ) * Nat.gcdA n₀ g by omega,
        Int.ModEq, show (k₀ : ℤ) * (1 - (n₀ : ℤ) * Nat.gcdA n₀ g) =
          (k₀ : ℤ) - (n₀ : ℤ) * ((k₀ : ℤ) * Nat.gcdA n₀ g) by ring]
      simp [Int.sub_emod, Int.mul_emod_right]
    rw [hsum_eq] at hsum1; exact hsum1.trans hright
  have hge : k₀ ≤ ∑ i ∈ S, a i * f i := by
    have ha : k₀ * n₀ ≤ a i₀ := by dsimp [a]; simp only [↓reduceIte]; omega
    exact (calc k₀ = k₀ * 1 * 1 := by ring
      _ ≤ k₀ * n₀ * f i₀ := Nat.mul_le_mul (Nat.mul_le_mul_left k₀ hn₀) (hf i₀ hi₀)
      _ ≤ a i₀ * f i₀ := Nat.mul_le_mul_right _ ha).trans
      (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i * f i)) hi₀)
  have hdvd : n₀ ∣ (∑ i ∈ S, a i * f i) - k₀ := Int.natCast_dvd_natCast.mp <| by
    rw [Int.ofNat_sub hge, ← Int.modEq_iff_dvd]; push_cast; exact hsum_mod.symm
  obtain ⟨q, hq⟩ := hdvd; exact ⟨a, q, by rw [mul_comm q n₀, ← hq, Nat.add_sub_cancel' hge]⟩

private def induceOrientation {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    (T : Set V) : (G.induce T).AcyclicOrientation where
  toDigraph := ⟨fun u v ↦ ρ.toDigraph.Adj u.1 v.1⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact fun huv hvu ↦ ρ.not_adj_symm huv hvu
    · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj]; exact ρ.adj_iff_or_rev.symm
  isAcyclic := by
    have hlift : ∀ {u v : T}, TransGen (fun x y : T ↦ ρ.toDigraph.Adj x.1 y.1) u v →
        TransGen ρ.toDigraph.Adj u.1 v.1 := fun huv ↦ by
      induction huv with | single h => exact .single h | tail _ h ih => exact ih.tail h
    exact fun u hu ↦ ρ.isAcyclic u.1 (hlift hu)

private def combineOrientation {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    (α₀ : (G.induce S).AcyclicOrientation) (α₁ : (G.induce Sᶜ).AcyclicOrientation) :
    G.AcyclicOrientation where
  toDigraph := ⟨fun u v ↦
    (∃ (hu : u ∈ S) (hv : v ∈ S), α₀.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (∃ (hu : u ∉ S) (hv : v ∉ S), α₁.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro (⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩) (⟨hv', _, hvu⟩ | ⟨hv', _, hvu⟩)
      · exact α₀.not_adj_symm huv hvu
      · exact hv' hv
      · exact hv hv'
      · exact α₁.not_adj_symm huv hvu
    · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj]
      refine ⟨?_, fun huv ↦ ?_⟩
      · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩))
        · exact α₀.adj_of_toDigraph_adj h
        · exact α₁.adj_of_toDigraph_adj h
        · exact (α₀.adj_of_toDigraph_adj h).symm
        · exact (α₁.adj_of_toDigraph_adj h).symm
      · by_cases hu : u ∈ S
        · have hv := hclosed u hu v huv
          rcases α₀.adj_iff_or_rev.mp (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) with h | h
          · exact Or.inl (Or.inl ⟨hu, hv, h⟩)
          · exact Or.inr (Or.inl ⟨hv, hu, h⟩)
        · have hv : v ∉ S := fun hv' ↦ hu (hclosed v hv' u huv.symm)
          rcases α₁.adj_iff_or_rev.mp (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) with h | h
          · exact Or.inl (Or.inr ⟨hu, hv, h⟩)
          · exact Or.inr (Or.inr ⟨hv, hu, h⟩)
  isAcyclic := by
    have hlift : ∀ {u w : V}, TransGen (fun x y : V ↦
        (∃ (hx : x ∈ S) (hy : y ∈ S), α₀.toDigraph.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
          (∃ (hx : x ∉ S) (hy : y ∉ S), α₁.toDigraph.Adj ⟨x, hx⟩ ⟨y, hy⟩)) u w →
        (∃ (hu : u ∈ S) (hw : w ∈ S), TransGen α₀.toDigraph.Adj ⟨u, hu⟩ ⟨w, hw⟩) ∨
          (∃ (hu : u ∉ S) (hw : w ∉ S), TransGen α₁.toDigraph.Adj ⟨u, hu⟩ ⟨w, hw⟩) := fun huv ↦ by
      induction huv with
      | single h => rcases h with ⟨hu, hw, h⟩ | ⟨hu, hw, h⟩ <;> [exact Or.inl ⟨hu, hw, .single h⟩;
          exact Or.inr ⟨hu, hw, .single h⟩]
      | tail _ h ih =>
        rcases ih with ⟨hu, hy, ih0⟩ | ⟨hu, hy, ih1⟩
        · rcases h with ⟨_, hz, h0⟩ | ⟨hy', _⟩
          · exact Or.inl ⟨hu, hz, ih0.tail h0⟩
          · exact (hy' hy).elim
        · rcases h with ⟨hy', _⟩ | ⟨_, hz, h1⟩
          · exact (hy hy').elim
          · exact Or.inr ⟨hu, hz, ih1.tail h1⟩
    exact fun v hv ↦ by
      rcases hlift hv with ⟨hv1, _, ht⟩ | ⟨hv1, _, ht⟩
      · exact α₀.isAcyclic ⟨v, hv1⟩ ht
      · exact α₁.isAcyclic ⟨v, hv1⟩ ht

@[simp]
private lemma combineOrientation_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    (α₀ : (G.induce S).AcyclicOrientation) (α₁ : (G.induce Sᶜ).AcyclicOrientation) (u v : V) :
    (combineOrientation hclosed α₀ α₁).toDigraph.Adj u v ↔
      (∃ (hu : u ∈ S) (hv : v ∈ S), α₀.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ (hu : u ∉ S) (hv : v ∉ S), α₁.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩) := Iff.rfl

private lemma combineOrientation_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) (α : G.AcyclicOrientation) :
    combineOrientation hclosed (induceOrientation α S) (induceOrientation α Sᶜ) = α := by
  ext u v; rw [combineOrientation_adj]
  refine ⟨by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h, fun huv ↦ ?_⟩
  by_cases hu : u ∈ S
  · exact Or.inl ⟨hu, hclosed u hu v (α.adj_of_toDigraph_adj huv), huv⟩
  · exact Or.inr ⟨hu, fun hv ↦ hu (hclosed v hv u (α.adj_of_toDigraph_adj huv).symm), huv⟩

private lemma combineOrientation_inFlipStep_left {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    {α₀ α₀' : (G.induce S).AcyclicOrientation} (α₁ : (G.induce Sᶜ).AcyclicOrientation)
    (h : InFlipStep α₀ α₀') :
    InFlipStep (combineOrientation hclosed α₀ α₁) (combineOrientation hclosed α₀' α₁) := by
  obtain ⟨s, hs, rfl⟩ := inFlipStep_iff_exists_inFlip.mp h
  have hsG : (combineOrientation hclosed α₀ α₁).toDigraph.IsSource s.1 := by
    rw [Digraph.isSource_iff]; rintro u (⟨_, _, h0⟩ | ⟨_, hs', _⟩)
    · exact hs ⟨u, _⟩ h0
    · exact hs' s.2
  refine inFlipStep_iff_exists_inFlip.mpr ⟨s.1, hsG, ?_⟩
  ext u v; rw [inFlip_toDigraph_adj, combineOrientation_adj]
  constructor
  · rintro (⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩)
    · rw [inFlip_toDigraph_adj] at h0
      rcases h0 with ⟨hvs, hsu⟩ | ⟨hus, hvs, huv⟩
      · exact Or.inl ⟨congrArg Subtype.val hvs, Or.inl ⟨s.2, hu, hsu⟩⟩
      · exact Or.inr ⟨fun h ↦ hus (Subtype.ext h), fun h ↦ hvs (Subtype.ext h),
          Or.inl ⟨hu, hv, huv⟩⟩
    · exact Or.inr ⟨fun h ↦ hu (h ▸ s.2), fun h ↦ hv (h ▸ s.2), Or.inr ⟨hu, hv, h1⟩⟩
  · rintro (⟨rfl, hsu⟩ | ⟨hus, hvs, huv⟩)
    · rcases hsu with ⟨_, hu, h0⟩ | ⟨hs', _⟩
      · exact Or.inl ⟨hu, s.2, (inFlip_toDigraph_adj α₀ s hs ⟨u, hu⟩ s).mpr (Or.inl ⟨rfl, h0⟩)⟩
      · exact (hs' s.2).elim
    · rcases huv with ⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩
      · exact Or.inl ⟨hu, hv, (inFlip_toDigraph_adj α₀ s hs ⟨u, hu⟩ ⟨v, hv⟩).mpr
          (Or.inr ⟨fun h ↦ hus (congrArg Subtype.val h), fun h ↦ hvs (congrArg Subtype.val h), h0⟩)⟩
      · exact Or.inr ⟨hu, hv, h1⟩

private lemma combineOrientation_inFlipStep_right {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    (α₀ : (G.induce S).AcyclicOrientation) {α₁ α₁' : (G.induce Sᶜ).AcyclicOrientation}
    (h : InFlipStep α₁ α₁') :
    InFlipStep (combineOrientation hclosed α₀ α₁) (combineOrientation hclosed α₀ α₁') := by
  obtain ⟨s, hs, rfl⟩ := inFlipStep_iff_exists_inFlip.mp h
  have hsG : (combineOrientation hclosed α₀ α₁).toDigraph.IsSource s.1 := by
    rw [Digraph.isSource_iff]; rintro u (⟨_, hs', _⟩ | ⟨_, _, h1⟩)
    · exact s.2 hs'
    · exact hs ⟨u, _⟩ h1
  refine inFlipStep_iff_exists_inFlip.mpr ⟨s.1, hsG, ?_⟩
  ext u v; rw [inFlip_toDigraph_adj, combineOrientation_adj]
  constructor
  · rintro (⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩)
    · exact Or.inr ⟨fun h ↦ s.2 (h ▸ hu), fun h ↦ s.2 (h ▸ hv), Or.inl ⟨hu, hv, h0⟩⟩
    · rw [inFlip_toDigraph_adj] at h1
      rcases h1 with ⟨hvs, hsu⟩ | ⟨hus, hvs, huv⟩
      · exact Or.inl ⟨congrArg Subtype.val hvs, Or.inr ⟨s.2, hu, hsu⟩⟩
      · exact Or.inr ⟨fun h ↦ hus (Subtype.ext h), fun h ↦ hvs (Subtype.ext h),
          Or.inr ⟨hu, hv, huv⟩⟩
  · rintro (⟨rfl, hsu⟩ | ⟨hus, hvs, huv⟩)
    · rcases hsu with ⟨hs', _⟩ | ⟨_, hu, h1⟩
      · exact (s.2 hs').elim
      · exact Or.inr ⟨hu, s.2, (inFlip_toDigraph_adj α₁ s hs ⟨u, hu⟩ s).mpr (Or.inl ⟨rfl, h1⟩)⟩
    · rcases huv with ⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩
      · exact Or.inl ⟨hu, hv, h0⟩
      · exact Or.inr ⟨hu, hv, (inFlip_toDigraph_adj α₁ s hs ⟨u, hu⟩ ⟨v, hv⟩).mpr
          (Or.inr ⟨fun h ↦ hus (congrArg Subtype.val h), fun h ↦ hvs (congrArg Subtype.val h), h1⟩)⟩

private lemma combineOrientation_doubleFlipStep {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    {α₀ α₀' : (G.induce S).AcyclicOrientation} {α₁ α₁' : (G.induce Sᶜ).AcyclicOrientation}
    (h0 : OutFlipStep α₀ α₀') (h1 : InFlipStep α₁ α₁') :
    DoubleFlipStep (combineOrientation hclosed α₀ α₁) (combineOrientation hclosed α₀' α₁') := by
  obtain ⟨t, ht, _⟩ := outFlipStep_iff_exists_outFlip.mp h0
  obtain ⟨s, hs, _⟩ := inFlipStep_iff_exists_inFlip.mp h1
  have hsG : (combineOrientation hclosed α₀ α₁).toDigraph.IsSource s.1 := by
    rw [Digraph.isSource_iff]; rintro u (⟨_, hs', _⟩ | ⟨_, _, hu⟩)
    · exact s.2 hs'
    · exact hs ⟨u, _⟩ hu
  have htG : (combineOrientation hclosed α₀ α₁).toDigraph.IsSink t.1 := by
    rw [Digraph.isSink_iff]; rintro w (⟨_, _, hw⟩ | ⟨ht', _, _⟩)
    · exact ht ⟨w, _⟩ hw
    · exact ht' t.2
  refine ⟨s.1, t.1, hsG, htG, fun hst ↦ s.2 (hclosed t.1 t.2 s.1 hst.symm),
    fun heq ↦ s.2 (heq ▸ t.2), combineOrientation hclosed α₀ α₁',
    combineOrientation_inFlipStep_right hclosed α₀ h1,
    combineOrientation_inFlipStep_left hclosed α₁' h0⟩

private lemma combineOrientation_doubleFlipEquiv_of_exact {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    {k : ℕ} {α₀ α₀' : (G.induce S).AcyclicOrientation}
    {α₁ α₁' : (G.induce Sᶜ).AcyclicOrientation}
    (h0 : OutFlipReachableExact k α₀ α₀') (h1 : InFlipReachableExact k α₁ α₁') :
    DoubleFlipEquiv (combineOrientation hclosed α₀ α₁) (combineOrientation hclosed α₀' α₁') := by
  obtain ⟨s₀, h0_0, h0_last, h0_steps⟩ := h0.exists_seq
  obtain ⟨s₁, h1_0, h1_last, h1_steps⟩ := h1.exists_seq
  have hprefix : ∀ i : ℕ, (hi : i ≤ k) →
      DoubleFlipEquiv (combineOrientation hclosed α₀ α₁)
        (combineOrientation hclosed (s₀ ⟨i, Nat.lt_succ_of_le hi⟩)
          (s₁ ⟨i, Nat.lt_succ_of_le hi⟩)) := fun i ↦ by
    induction i with
    | zero => intro _; rw [← h0_0, ← h1_0]; exact .refl _
    | succ i ih =>
      intro hi
      have hstep := combineOrientation_doubleFlipStep hclosed
        (h0_steps ⟨i, by omega⟩) (h1_steps ⟨i, by omega⟩)
      exact (ih (by omega)).trans (.single hstep)
  have hk := hprefix k le_rfl
  change DoubleFlipEquiv (combineOrientation hclosed α₀ α₁)
    (combineOrientation hclosed (s₀ (Fin.last k)) (s₁ (Fin.last k))) at hk
  rwa [h0_last, h1_last] at hk

private lemma combineOrientation_inFlipReachableExact_left {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S)
    {k : ℕ} {α₀ α₀' : (G.induce S).AcyclicOrientation}
    (α₁ : (G.induce Sᶜ).AcyclicOrientation) (h : InFlipReachableExact k α₀ α₀') :
    InFlipReachableExact k (combineOrientation hclosed α₀ α₁)
      (combineOrientation hclosed α₀' α₁) := by
  induction h with
  | zero => exact .zero _
  | step hstep _ ih => exact .step (combineOrientation_inFlipStep_left hclosed α₁ hstep) ih

private lemma inFlipReachableExact_mul {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {ρ : G.AcyclicOrientation} (h : InFlipReachableExact m ρ ρ) (a : ℕ) :
    InFlipReachableExact (a * m) ρ ρ := by
  induction a with
  | zero => simpa only [zero_mul] using .zero ρ
  | succ a ih => rw [Nat.succ_mul]; exact ih.add h

private lemma outFlipReachableExact_mul {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {ρ : G.AcyclicOrientation} (h : OutFlipReachableExact m ρ ρ) (a : ℕ) :
    OutFlipReachableExact (a * m) ρ ρ :=
  inFlipReachableExact_mul h a

private lemma exists_outFlipReachableExact {V : Type*} {G : SimpleGraph V} [Finite V] [Nonempty V]
    (m : ℕ) (ρ : G.AcyclicOrientation) :
    ∃ ρ' : G.AcyclicOrientation, OutFlipReachableExact m ρ ρ' := by
  cases nonempty_fintype V
  induction m with
  | zero => exact ⟨ρ, .zero ρ⟩
  | succ m ih =>
    obtain ⟨ρ₁, hreach⟩ := ih; obtain ⟨σ, hσ⟩ := exists_isLinearExtensionOf ρ₁
    have ht := isSink_apply_last_of_isLinearExtensionOf hσ Fintype.card_pos
    exact ⟨outFlip ρ₁ _ ht, hreach.concat (outFlipStep_outFlip ρ₁ _ ht)⟩

private lemma doubleFlipEquiv_of_isAcyclic_and_gcd_eq_one {V : Type*} {G : SimpleGraph V}
    [Finite V] [Nonempty V] [Fintype G.ConnectedComponent]
    (hacyc : G.IsAcyclic) (hgcd : Finset.univ.gcd (fun c : G.ConnectedComponent ↦ Nat.card c) = 1)
    (α β : G.AcyclicOrientation) : DoubleFlipEquiv α β := by
  classical
  cases nonempty_fintype V
  rcases subsingleton_or_nontrivial G.ConnectedComponent with hsub | hnt
  · let c₀ := G.connectedComponentMk (Classical.arbitrary V)
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c₀} := by
      ext c; simp [Subsingleton.elim c c₀]
    have hcard_c₀ : Nat.card c₀ = 1 := by simpa [huniv] using hgcd
    have hcard_V : Nat.card V = 1 := by
      rw [← sum_connectedComponent_ncard_supp G, Finset.sum_eq_single c₀]
      · rw [ConnectedComponent.ncard_supp, hcard_c₀]
      · intro c _ hc; exact (hc (Subsingleton.elim c c₀)).elim
      · intro hc; exact (hc (Finset.mem_univ c₀)).elim
    have : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hcard_V).1
    have heq : α = β := by
      ext u v; rw [Subsingleton.elim u v]
      exact ⟨fun h ↦ (α.ne_of_adj h rfl).elim, fun h ↦ (β.ne_of_adj h rfl).elim⟩
    rw [heq]
  · let c₀ := G.connectedComponentMk (Classical.arbitrary V)
    let S : Set V := c₀.supp
    have hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S := fun _ hu _ huv ↦
      c₀.mem_supp_of_adj_mem_supp hu huv
    have : Nonempty S := c₀.nonempty_supp.to_subtype
    have : Nonempty (Sᶜ : Set V) := by
      obtain ⟨c₁, hc₁⟩ := exists_ne c₀
      exact ⟨⟨c₁.out, fun hmem ↦ hc₁ ((Quot.out_eq c₁).symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hmem))⟩⟩
    let α₀ := induceOrientation α S; let α₁ := induceOrientation α Sᶜ
    let β₀ := induceOrientation β S; let β₁ := induceOrientation β Sᶜ
    have hin1 : InFlipReachable α₁ β₁ := flipEquiv_iff_inFlipReachable.mp
      (flipEquiv_iff_forall_isCycle_walkForwardCount_eq.mpr
        fun _ p hp ↦ (hacyc.induce Sᶜ p hp).elim)
    have hex_in : ∀ {ρ₁ ρ₂ : (G.induce Sᶜ).AcyclicOrientation},
        InFlipReachable ρ₁ ρ₂ → ∃ m, InFlipReachableExact m ρ₁ ρ₂ := fun hr ↦ by
      induction hr with
      | refl => exact ⟨0, .zero _⟩
      | tail _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, hk.concat hs⟩
    obtain ⟨m, hm⟩ := hex_in hin1
    obtain ⟨γ₀, hγ₀⟩ := exists_outFlipReachableExact m α₀
    have hstep1 : DoubleFlipEquiv α (combineOrientation hclosed γ₀ β₁) := by
      rw [← combineOrientation_induce hclosed α]
      exact combineOrientation_doubleFlipEquiv_of_exact hclosed hγ₀ hm
    have hout0 : OutFlipReachable γ₀ β₀ := flipEquiv_iff_outFlipReachable.mp
      (flipEquiv_iff_forall_isCycle_walkForwardCount_eq.mpr fun _ p hp ↦ (hacyc.induce S p hp).elim)
    have hex_out : ∀ {ρ₁ ρ₂ : (G.induce S).AcyclicOrientation},
        OutFlipReachable ρ₁ ρ₂ → ∃ k₀, OutFlipReachableExact k₀ ρ₁ ρ₂ := fun hr ↦ by
      induction hr with
      | refl => exact ⟨0, .zero _⟩
      | tail _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, hk.concat hs⟩
    obtain ⟨k₀, hk₀⟩ := hex_out hout0
    let Rest : Finset G.ConnectedComponent := Finset.univ.erase c₀
    have hRest_ne : Rest.Nonempty :=
      let ⟨c₁, hc₁⟩ := exists_ne c₀; ⟨c₁, Finset.mem_erase.mpr ⟨hc₁, Finset.mem_univ c₁⟩⟩
    have hRest_pos : ∀ c ∈ Rest, 0 < Nat.card c := fun c _ ↦ by
      have : Nonempty c := c.nonempty_supp.to_subtype; exact Nat.card_pos
    have hgcd_split : Nat.gcd (Fintype.card S) (Rest.gcd fun c ↦ Nat.card c) = 1 := by
      have h1 : Finset.univ = insert c₀ Rest := (Finset.insert_erase (Finset.mem_univ c₀)).symm
      rw [h1, Finset.gcd_insert] at hgcd
      change Nat.gcd (Nat.card c₀) (Rest.gcd fun c ↦ Nat.card c) = 1 at hgcd
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨a, q, hbez⟩ := exists_bezout_nat_eq_add_mul Rest hRest_ne
      (fun c ↦ Nat.card c) hRest_pos Fintype.card_pos hgcd_split k₀
    have hloop_c₀ : OutFlipReachableExact (k₀ + q * Fintype.card S) γ₀ β₀ :=
      hk₀.add (outFlipReachableExact_mul (outFlipReachableExact_card_self β₀) q)
    have hloop_comp : ∀ c ∈ Rest, InFlipReachableExact (a c * Nat.card c) β₁ β₁ := fun c hc ↦ by
      let Tc : Set (Sᶜ : Set V) := {x : (Sᶜ : Set V) | x.1 ∈ c.supp}
      have hc_closed : ∀ u ∈ Tc, ∀ v : (Sᶜ : Set V), (G.induce Sᶜ).Adj u v → v ∈ Tc :=
        fun _ hu _ huv ↦ c.mem_supp_of_adj_mem_supp hu huv
      have hloop_Tc := inFlipReachableExact_card_self (induceOrientation β₁ Tc)
      have hcard_Tc : Fintype.card Tc = Nat.card c := by
        let eTc : Tc ≃ c := ⟨fun x ↦ ⟨x.1.1, x.2⟩,
          fun y ↦ ⟨⟨y.1, fun hy ↦ (Finset.mem_erase.mp hc).1
            (ConnectedComponent.eq_of_common_vertex y.2 hy)⟩, y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr eTc.symm, Nat.card_eq_fintype_card]
      rw [hcard_Tc] at hloop_Tc
      have hlifted := combineOrientation_inFlipReachableExact_left hc_closed
        (induceOrientation β₁ Tcᶜ) (inFlipReachableExact_mul hloop_Tc (a c))
      rwa [combineOrientation_induce hc_closed β₁] at hlifted
    have hloop_sum : InFlipReachableExact (∑ c ∈ Rest, a c * Nat.card c) β₁ β₁ := by
      have hsub : ∀ R ⊆ Rest, InFlipReachableExact (∑ c ∈ R, a c * Nat.card c) β₁ β₁ := fun R ↦ by
        induction R using Finset.induction_on with
        | empty => intro _; simp only [Finset.sum_empty]; exact .zero β₁
        | @insert c R' hcR' ih =>
          intro hsub; rw [Finset.sum_insert hcR']
          exact (hloop_comp c (hsub (Finset.mem_insert_self c R'))).add
            (ih (Finset.Subset.trans (Finset.subset_insert c R') hsub))
      exact hsub Rest Finset.Subset.rfl
    rw [hbez] at hloop_sum
    have hstep2 : DoubleFlipEquiv (combineOrientation hclosed γ₀ β₁) β := by
      have hcomb := combineOrientation_doubleFlipEquiv_of_exact hclosed hloop_c₀ hloop_sum
      rwa [combineOrientation_induce hclosed β] at hcomb
    exact hstep1.trans hstep2

/-- Every pair of acyclic orientations of a finite nonempty graph `G` is double-flip equivalent if
and only if `G` is a forest (`G.IsAcyclic`) whose connected component sizes have greatest common
divisor `1`. -/
theorem forall_doubleFlipEquiv_iff_isAcyclic_and_gcd_eq_one {V : Type*} {G : SimpleGraph V}
    [Finite V] [Nonempty V] [Fintype G.ConnectedComponent] :
    (∀ α β : G.AcyclicOrientation, DoubleFlipEquiv α β) ↔
      G.IsAcyclic ∧ Finset.univ.gcd (fun c : G.ConnectedComponent ↦ Nat.card c) = 1 :=
  ⟨fun h ↦ ⟨isAcyclic_of_forall_doubleFlipEquiv h, gcd_eq_one_of_forall_doubleFlipEquiv h⟩,
    fun ⟨hacyc, hgcd⟩ ↦ doubleFlipEquiv_of_isAcyclic_and_gcd_eq_one hacyc hgcd⟩

end ConnectivityCriterion

end AcyclicOrientation

section CycleConnectivityTheorem

/-- **Defant–Kravitz cycle connectivity criterion**: for `1 ≤ n` and any
graph `Y` on `n` vertices, `friendsAndStrangers (cycleGraph n) Y` is connected if and only if
`Yᶜ` is a forest whose connected component sizes have greatest common divisor `1`. -/
theorem connected_friendsAndStrangers_cycleGraph_iff {n : ℕ} (hn : 1 ≤ n)
    {W : Type*} [Fintype W] (hcard : Fintype.card W = n) (Y : SimpleGraph W)
    [Fintype (Yᶜ).ConnectedComponent] :
    (friendsAndStrangers (cycleGraph n) Y).Connected ↔
      (Yᶜ).IsAcyclic ∧
        Finset.univ.gcd (fun c : (Yᶜ).ConnectedComponent ↦ Nat.card c) = 1 := by
  have hbij : Nonempty (Fin n ≃ W) := ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hneW : Nonempty W := by obtain ⟨e⟩ := hbij; exact ⟨e ⟨0, hn⟩⟩
  rw [← AcyclicOrientation.forall_doubleFlipEquiv_iff_isAcyclic_and_gcd_eq_one]
  refine ⟨fun hconn α β ↦ ?_, fun hde ↦
    { preconnected := fun σ τ ↦ friendsAndStrangers_cycleGraph_reachable_iff.mpr (hde _ _)
      nonempty := hbij }⟩
  obtain ⟨σ, hσ⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij α
  obtain ⟨τ, hτ⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij β
  have hreach := friendsAndStrangers_cycleGraph_reachable_iff.mp (hconn.preconnected σ τ)
  rwa [← AcyclicOrientation.unique_ofLinearExtension hσ,
    ← AcyclicOrientation.unique_ofLinearExtension hτ] at hreach

/-- Typeclass-free divisibility form of
`PaperLib.SimpleGraph.connected_friendsAndStrangers_cycleGraph_iff`,
requiring no `[Fintype (Yᶜ).ConnectedComponent]` instance. -/
theorem connected_friendsAndStrangers_cycleGraph_iff_forall_dvd {n : ℕ} (hn : 1 ≤ n)
    {W : Type*} [Fintype W] (hcard : Fintype.card W = n) (Y : SimpleGraph W) :
    (friendsAndStrangers (cycleGraph n) Y).Connected ↔
      (Yᶜ).IsAcyclic ∧ ∀ d : ℕ, (∀ c : (Yᶜ).ConnectedComponent, d ∣ Nat.card c) → d = 1 := by
  classical
  let _ : Fintype (Yᶜ).ConnectedComponent := Fintype.ofFinite _
  rw [connected_friendsAndStrangers_cycleGraph_iff hn hcard Y]
  exact and_congr_right fun _ ↦
    ⟨fun hgcd d hd ↦ Nat.eq_one_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun c _ ↦ hd c),
      fun hd ↦ hd _ fun c ↦ Finset.gcd_dvd (Finset.mem_univ c)⟩

/-- Boundary sharpness for the cycle connectivity criterion at `n = 0`:
`friendsAndStrangers (cycleGraph 0) Y` is connected on `Fin 0`, whereas the empty component family
has `Finset.gcd = 0 ≠ 1`. -/
theorem not_gcd_eq_one_connected_friendsAndStrangers_cycleGraph_zero :
    (friendsAndStrangers (cycleGraph 0) (⊥ : SimpleGraph (Fin 0))).Connected ∧
      (Finset.univ : Finset (⊥ : SimpleGraph (Fin 0))ᶜ.ConnectedComponent).gcd
        (fun c ↦ Nat.card c) ≠ 1 := by
  refine ⟨{ preconnected := fun σ τ ↦ by rw [Subsingleton.elim σ τ]
            nonempty := ⟨Equiv.refl (Fin 0)⟩ }, ?_⟩
  have hempty : (Finset.univ : Finset (⊥ : SimpleGraph (Fin 0))ᶜ.ConnectedComponent) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun c ↦ (c.out : Fin 0).elim0
  rw [hempty]; decide

end CycleConnectivityTheorem

/-! ### 4. Connected components of `friendsAndStrangers (cycleGraph n) (starGraph r)` -/

section StarCycle

private noncomputable def starStepRight {n : ℕ} [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) : Fin n ≃ W :=
  (Equiv.swap (σ.symm r) (σ.symm r + 1)).trans σ

private noncomputable def starStepLeft {n : ℕ} [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) : Fin n ≃ W :=
  (Equiv.swap (σ.symm r) (σ.symm r - 1)).trans σ

private lemma starStepRight_symm_center {n : ℕ} {W : Type*} [NeZero n] (r : W)
    (σ : Fin n ≃ W) : (starStepRight r σ).symm r = σ.symm r + 1 := by
  apply (starStepRight r σ).injective; rw [Equiv.apply_symm_apply]
  change r = σ (Equiv.swap (σ.symm r) (σ.symm r + 1) (σ.symm r + 1))
  rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]

private lemma starStepLeft_starStepRight {n : ℕ} {W : Type*} [NeZero n] (r : W)
    (σ : Fin n ≃ W) : starStepLeft r (starStepRight r σ) = σ := by
  dsimp [starStepLeft]; rw [starStepRight_symm_center, add_sub_cancel_right]; dsimp [starStepRight]
  ext x; dsimp; rw [Equiv.swap_comm (σ.symm r + 1) (σ.symm r)]; simp

private lemma starStepRight_starStepLeft {n : ℕ} {W : Type*} [NeZero n] (r : W)
    (σ : Fin n ≃ W) : starStepRight r (starStepLeft r σ) = σ := by
  have hcc : (starStepLeft r σ).symm r = σ.symm r - 1 := by
    apply (starStepLeft r σ).injective; rw [Equiv.apply_symm_apply]
    change r = σ (Equiv.swap (σ.symm r) (σ.symm r - 1) (σ.symm r - 1))
    rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]
  dsimp [starStepRight]; rw [hcc, sub_add_cancel]; dsimp [starStepLeft]
  ext x; dsimp; rw [Equiv.swap_comm (σ.symm r - 1) (σ.symm r)]; simp

private lemma fin_one_val_of_two_le {n : ℕ} (hn : 2 ≤ n) [NeZero n] : ((1 : Fin n) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma adj_starStepRight {n : ℕ} (hn : 2 ≤ n) [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) :
    (friendsAndStrangers (cycleGraph n) (starGraph r)).Adj σ (starStepRight r σ) := by
  let p := σ.symm r
  have hp_ne : p ≠ p + 1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_add, fin_one_val_of_two_le hn] at hv
    rcases eq_or_ne (p.1 + 1) n with heq | hne
    · rw [heq, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hC : (cycleGraph n).Adj p (p + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [cycleGraph_adj]; exact Or.inr (add_sub_cancel_left p 1)
  have hS : (starGraph r).Adj (σ p) (σ (p + 1)) := by
    rw [starGraph_adj]; exact ⟨(σ.injective.ne hp_ne), Or.inl (by simp [p])⟩
  exact friendsAndStrangers_adj_swap σ hC hS

private lemma adj_friendsAndStrangers_cycleGraph_starGraph_iff {n : ℕ} (hn : 2 ≤ n)
    [NeZero n] {W : Type*} (r : W) (σ τ : Fin n ≃ W) :
    (friendsAndStrangers (cycleGraph n) (starGraph r)).Adj σ τ ↔
      τ = starStepRight r σ ∨ τ = starStepLeft r σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, hC, hS, hEq⟩ := friendsAndStrangers_adj_swap_iff.mp h
    rw [starGraph_adj] at hS
    have hnb : ∀ {p q : Fin n}, p = σ.symm r → (cycleGraph n).Adj p q →
        (Equiv.swap p q).trans σ = starStepRight r σ ∨
          (Equiv.swap p q).trans σ = starStepLeft r σ := by
      intro p q hp hCq; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hq : q ∈ (cycleGraph (m + 2)).neighborSet p := hCq
      rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl <;>
        [exact Or.inr (by subst hp; rfl); exact Or.inl (by subst hp; rfl)]
    rcases hS.2 with ha | hb
    · rw [hEq]; exact hnb (σ.symm_apply_eq.mpr ha.symm).symm hC
    · rw [hEq, Equiv.swap_comm]; exact hnb (σ.symm_apply_eq.mpr hb.symm).symm hC.symm
  · rcases h with rfl | rfl
    · exact adj_starStepRight hn r σ
    · have hadj := adj_starStepRight hn r (starStepLeft r σ)
      rw [starStepRight_starStepLeft] at hadj; exact hadj.symm

private lemma starStepRight_iterate_lt {n : ℕ} (hn : 2 ≤ n) [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) (h0 : σ ⟨0, by omega⟩ = r) (m : ℕ) (hm : m < n) (i : Fin n) :
    ((starStepRight r)^[m] σ) i =
      if i.1 < m then σ (i + 1) else if i.1 = m then r else σ i := by
  induction m generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.not_lt_zero, ↓reduceIte]
    by_cases hi : i.1 = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi; simp only [hi, ↓reduceIte]; rw [this, h0]
    · simp only [hi, ↓reduceIte]
  | succ m ih =>
    have ihm := ih (by omega)
    have hcenter : ((starStepRight r)^[m] σ).symm r = ⟨m, by omega⟩ := by
      apply ((starStepRight r)^[m] σ).injective
      rw [Equiv.apply_symm_apply, ihm ⟨m, by omega⟩]; simp
    rw [Function.iterate_succ_apply']
    change ((starStepRight r)^[m] σ)
      (Equiv.swap (((starStepRight r)^[m] σ).symm r)
        (((starStepRight r)^[m] σ).symm r + 1) i) = _
    rw [hcenter, show (⟨m, by omega⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ from by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]]
    by_cases him : i.1 < m
    · have hne1 : i ≠ ⟨m, by omega⟩ := Fin.ne_of_lt (show i.1 < (⟨m, by omega⟩ : Fin n).1 from him)
      have hne2 : i ≠ ⟨m + 1, hm⟩ :=
        Fin.ne_of_lt (show i.1 < (⟨m + 1, hm⟩ : Fin n).1 by dsimp; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ihm i]
      simp only [him, show i.1 < m + 1 by omega, ↓reduceIte]
    · by_cases him_eq : i.1 = m
      · have hi' : i = ⟨m, by omega⟩ := Fin.ext him_eq
        rw [hi', Equiv.swap_apply_left, ihm ⟨m + 1, hm⟩]
        simp only [show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega,
          show (m : ℕ) < m + 1 by omega, ↓reduceIte]
        congr 1; ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
      · by_cases hi_succ : i.1 = m + 1
        · have hi' : i = ⟨m + 1, hm⟩ := Fin.ext hi_succ
          rw [hi', Equiv.swap_apply_right, ihm ⟨m, by omega⟩]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ him_eq (congrArg Fin.val h))
            (fun h ↦ hi_succ (congrArg Fin.val h)), ihm i]
          simp [him, him_eq, hi_succ, show ¬ i.1 < m + 1 by omega]

private noncomputable def starRotRest (n : ℕ) (hn : 2 ≤ n) : Fin n ≃ Fin n where
  toFun i := if i.1 = 0 then ⟨0, by omega⟩
    else ⟨1 + (i.1 - 1 + 1) % (n - 1),
      by have := Nat.mod_lt (i.1 - 1 + 1) (by omega : 0 < n - 1); omega⟩
  invFun i := if i.1 = 0 then ⟨0, by omega⟩
    else ⟨1 + (i.1 - 1 + (n - 2)) % (n - 1),
      by have := Nat.mod_lt (i.1 - 1 + (n - 2)) (by omega : 0 < n - 1); omega⟩
  left_inv i := by
    ext; dsimp; by_cases h0 : i.1 = 0
    · simp [h0]
    · have hnz : 1 + (i.1 - 1 + 1) % (n - 1) ≠ 0 := by omega
      simp only [h0, hnz, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mod_add_mod]
      rw [show i.1 - 1 + 1 + (n - 2) = (i.1 - 1) + (n - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    ext; dsimp; by_cases h0 : i.1 = 0
    · simp [h0]
    · have hnz : 1 + (i.1 - 1 + (n - 2)) % (n - 1) ≠ 0 := by omega
      simp only [h0, hnz, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mod_add_mod]
      rw [show i.1 - 1 + (n - 2) + 1 = (i.1 - 1) + (n - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega

private lemma starRotRest_val (n : ℕ) (hn : 2 ≤ n) (x : Fin n) :
    (starRotRest n hn x).1 = if x.1 = 0 then 0 else 1 + (x.1 - 1 + 1) % (n - 1) := by
  dsimp [starRotRest]; split_ifs <;> rfl

private lemma starRotRest_iterate_apply {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (i : Fin n) :
    ((starRotRest n hn)^[q] i).1 =
      if i.1 = 0 then 0 else 1 + (i.1 - 1 + q) % (n - 1) := by
  induction q generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, add_zero]
    split_ifs with h0
    · exact h0
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  | succ q ih =>
    rw [Function.iterate_succ_apply', starRotRest_val, ih]
    split_ifs with h0 hi0
    · rfl
    · omega
    · omega
    · simp only [Nat.add_sub_cancel_left, Nat.mod_add_mod, add_assoc]

private lemma iterate_apply_succ_of_eq {α : Type*} (f : α → α) {a b : ℕ} (h : a + 1 = b)
    (x : α) : f^[b] x = f (f^[a] x) := by
  subst h; rw [Function.iterate_succ_apply']

private lemma starStepRight_iterate_n {n : ℕ} (hn : 2 ≤ n) [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) (h0 : σ ⟨0, by omega⟩ = r) (i : Fin n) :
    ((starStepRight r)^[n] σ) i = σ (starRotRest n hn i) := by
  have ih := starStepRight_iterate_lt hn r σ h0 (n - 1) (by omega)
  have hcenter : ((starStepRight r)^[n - 1] σ).symm r = ⟨n - 1, by omega⟩ := by
    apply ((starStepRight r)^[n - 1] σ).injective
    rw [Equiv.apply_symm_apply, ih ⟨n - 1, by omega⟩]; simp
  have hlast : (⟨n - 1, by omega⟩ : Fin n) + 1 = (0 : Fin n) := by
    ext; rw [Fin.val_add, fin_one_val_of_two_le hn, Fin.val_zero]
    rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  rw [iterate_apply_succ_of_eq (starStepRight r) (show n - 1 + 1 = n by omega) σ]
  change ((starStepRight r)^[n - 1] σ)
    (Equiv.swap (((starStepRight r)^[n - 1] σ).symm r)
      (((starStepRight r)^[n - 1] σ).symm r + 1) i) = σ (starRotRest n hn i)
  rw [hcenter, hlast]
  by_cases hi0 : i.1 = 0
  · have hi0' : i = (0 : Fin n) := Fin.ext (by simp [hi0])
    have hnr : ((starStepRight r)^[n - 1] σ) ⟨n - 1, by omega⟩ = r := by
      rw [ih ⟨n - 1, by omega⟩]; simp
    have hrot0 : starRotRest n hn (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (by
      rw [starRotRest_val]; simp)
    rw [hi0', Equiv.swap_apply_right, hnr, hrot0, h0]
  · have hrot_pos : starRotRest n hn i =
        ⟨1 + (i.1 - 1 + 1) % (n - 1),
          by have := Nat.mod_lt (i.1 - 1 + 1) (by omega : 0 < n - 1); omega⟩ := Fin.ext (by
      rw [starRotRest_val]; simp [hi0])
    rw [hrot_pos]
    by_cases hil : i.1 = n - 1
    · have hil' : i = ⟨n - 1, by omega⟩ := Fin.ext hil
      rw [hil', Equiv.swap_apply_left, ih 0]
      have hz : ((0 : Fin n) : ℕ) = 0 := rfl
      simp only [hz, show (0 : ℕ) < n - 1 by omega, ↓reduceIte]
      congr 1; ext; rw [Fin.val_add, fin_one_val_of_two_le hn, Fin.val_zero]
      change (0 + 1) % n = 1 + (n - 1 - 1 + 1) % (n - 1)
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), show n - 1 - 1 + 1 = n - 1 by omega, Nat.mod_self]
    · have hne0 : i ≠ (0 : Fin n) := fun h ↦ hi0 (by simp [h])
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hil (congrArg Fin.val h)) hne0, ih i]
      simp only [show i.1 < n - 1 by omega, ↓reduceIte]
      congr 1; ext; rw [Fin.val_add, fin_one_val_of_two_le hn]
      change (i.1 + 1) % n = 1 + (i.1 - 1 + 1) % (n - 1)
      rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n), show i.1 - 1 + 1 = i.1 by omega,
        Nat.mod_eq_of_lt (by omega)]; omega

private lemma starStepRight_iterate_mul_n {n : ℕ} (hn : 2 ≤ n) [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) (h0 : σ ⟨0, by omega⟩ = r) (q : ℕ) (i : Fin n) :
    ((starStepRight r)^[q * n] σ) i = σ ((starRotRest n hn)^[q] i) := by
  induction q generalizing i with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm (q * n) n, Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0' : ((starStepRight r)^[q * n] σ) ⟨0, by omega⟩ = r := by
      rw [ih ⟨0, by omega⟩, show (starRotRest n hn)^[q] ⟨0, by omega⟩ = ⟨0, by omega⟩ from
        Fin.ext (by rw [starRotRest_iterate_apply]; simp), h0]
    rw [starStepRight_iterate_n hn r _ h0' i, ih]

private lemma starStepRight_iterate_dvd_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n] {W : Type*} (r : W)
    (σ : Fin n ≃ W) (h0 : σ ⟨0, by omega⟩ = r) (k : ℕ) :
    (starStepRight r)^[k] σ = σ ↔ n * (n - 1) ∣ k := by
  have hcenter_it : ∀ m : ℕ, ((starStepRight r)^[m] σ).symm r =
      ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
    induction m with
    | zero => simpa using σ.symm_apply_eq.mpr h0.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', starStepRight_symm_center, ih]
      ext; simp [Fin.val_add, Nat.add_mod]
  constructor
  · intro heq
    have hc := congrArg (fun e : Fin n ≃ W ↦ e.symm r) heq
    rw [hcenter_it k, σ.symm_apply_eq.mpr h0.symm] at hc
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hc)
    rw [hq, mul_comm] at heq
    have h1 := congrArg (fun e : Fin n ≃ W ↦ e ⟨1, by omega⟩) heq
    rw [starStepRight_iterate_mul_n hn r σ h0 q ⟨1, by omega⟩] at h1
    have hrot1 := congrArg Fin.val (σ.injective h1)
    rw [starRotRest_iterate_apply] at hrot1
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, zero_add] at hrot1
    exact hq ▸ mul_dvd_mul_left n (Nat.dvd_of_mod_eq_zero (by omega))
  · rintro ⟨t, rfl⟩
    ext i
    rw [show n * (n - 1) * t = ((n - 1) * t) * n by ring,
      starStepRight_iterate_mul_n hn r σ h0 ((n - 1) * t) i]
    congr 1; ext; rw [starRotRest_iterate_apply]
    split_ifs with hi0
    · exact hi0.symm
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycleGraph_adj_of_two_le {N : ℕ} (hN : 2 ≤ N) [NeZero N] (i j : Fin N) :
    (cycleGraph N).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  exact cycleGraph_adj

/-- **Star-on-cycle component isomorphism**: for `2 ≤ n`, every connected component of
`friendsAndStrangers (cycleGraph n) (starGraph r)` is isomorphic to `cycleGraph (n * (n - 1))`. -/
noncomputable def cycleGraphStarGraphComponentIso
    {n : ℕ} (hn : 2 ≤ n) {W : Type*} (r : W)
    (c : (friendsAndStrangers (cycleGraph n) (starGraph r)).ConnectedComponent) :
    cycleGraph (n * (n - 1)) ≃g c.toSimpleGraph := by
  classical
  let N := n * (n - 1)
  have : NeZero n := ⟨by omega⟩
  have : NeZero N := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  let σ₀ : Fin n ≃ W := c.out
  have hσ₀ : (friendsAndStrangers (cycleGraph n) (starGraph r)).connectedComponentMk σ₀ = c :=
    Quot.out_eq c
  let m₀ := (n - (σ₀.symm r).1) % n
  let σ : Fin n ≃ W := (starStepRight r)^[m₀] σ₀
  have hσ_reach : (friendsAndStrangers (cycleGraph n) (starGraph r)).Reachable σ₀ σ := by
    have hgen : ∀ k : ℕ, (friendsAndStrangers (cycleGraph n) (starGraph r)).Reachable
        σ₀ ((starStepRight r)^[k] σ₀) := fun k ↦ by
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']; exact ih.trans (adj_starStepRight hn r _).reachable
    exact hgen m₀
  have hσ_mem : σ ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff, ← ConnectedComponent.sound hσ_reach]; exact hσ₀
  have h0 : σ ⟨0, by omega⟩ = r := by
    have hcenter_it : ∀ m : ℕ, ((starStepRight r)^[m] σ₀).symm r =
        ⟨((σ₀.symm r).1 + m) % n, Nat.mod_lt _ (by omega)⟩ := fun m ↦ by
      induction m with
      | zero => ext; simp [Nat.mod_eq_of_lt (σ₀.symm r).isLt]
      | succ m ih =>
        rw [Function.iterate_succ_apply', starStepRight_symm_center, ih]
        ext; rw [Fin.val_add, fin_one_val_of_two_le hn]; dsimp; rw [Nat.mod_add_mod, add_assoc]
    have hs : σ.symm r = ⟨0, by omega⟩ := by
      dsimp [σ]; rw [hcenter_it m₀]; ext; dsimp [m₀]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases hpz : (σ₀.symm r).1 = 0
      · simp [hpz]
      · rw [show (σ₀.symm r).1 + (n - (σ₀.symm r).1) = n by omega, Nat.mod_self]
    exact (σ.symm_apply_eq.mp hs).symm
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hperiod : ∀ a b : ℕ, (starStepRight r)^[a] σ = (starStepRight r)^[b] σ ↔ a % N = b % N := by
    have hcycle : ∀ m : ℕ, (starStepRight r)^[m] σ = (starStepRight r)^[m % N] σ := fun m ↦ by
      conv_lhs => rw [← Nat.div_add_mod m N, add_comm, Function.iterate_add_apply]
      rw [(starStepRight_iterate_dvd_iff hn r σ h0 _).mpr ⟨m / N, rfl⟩]
    have hinj : Function.Injective (starStepRight (n := n) r) := fun x y hxy ↦ by
      have := congrArg (starStepLeft (n := n) r) hxy
      rwa [starStepLeft_starStepRight, starStepLeft_starStepRight] at this
    have hsplit : ∀ (x : Fin n ≃ W) {a b : ℕ}, a ≤ b →
        (starStepRight r)^[b] x = (starStepRight r)^[a] ((starStepRight r)^[b - a] x) :=
      fun x {a b} hab ↦ by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab]
    have hle_case : ∀ {a b : ℕ}, a ≤ b →
        (starStepRight r)^[a] σ = (starStepRight r)^[b] σ → a % N = b % N := fun {a b} hab heq ↦ by
      rw [hsplit σ hab] at heq
      obtain ⟨k, hk⟩ := (starStepRight_iterate_dvd_iff hn r σ h0 _).mp (hinj.iterate a heq).symm
      rw [← Nat.add_sub_of_le hab, hk, Nat.add_mul_mod_self_left]
    intro a b
    refine ⟨fun heq ↦ ?_, fun hmod ↦ by rw [hcycle a, hcycle b, hmod]⟩
    rcases le_total a b with hab | hba
    · exact hle_case hab heq
    · exact (hle_case hba heq.symm).symm
  have hreach_it : ∀ k : ℕ, (starStepRight r)^[k] σ ∈ c.supp := fun k ↦ by
    induction k with
    | zero => exact hσ_mem
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact c.mem_supp_of_adj_mem_supp ih (adj_starStepRight hn r _)
  have hmem_iff : ∀ τ : Fin n ≃ W, τ ∈ c.supp ↔ ∃ k : Fin N, (starStepRight r)^[k.1] σ = τ := by
    refine fun τ ↦ ⟨fun hτ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ hreach_it k.1⟩
    obtain ⟨p⟩ := c.reachable_of_mem_supp hσ_mem hτ
    have hwalk : ∀ {x τ' : Fin n ≃ W},
        (friendsAndStrangers (cycleGraph n) (starGraph r)).Walk x τ' →
        (∃ m : ℕ, (starStepRight r)^[m] σ = x) → ∃ m' : ℕ, (starStepRight r)^[m'] σ = τ' := by
      intro x τ' q; induction q with
      | nil => exact id
      | @cons x y z hadj q ih =>
        rintro ⟨m, rfl⟩; rw [adj_friendsAndStrangers_cycleGraph_starGraph_iff hn] at hadj
        rcases hadj with rfl | rfl
        · exact ih ⟨m + 1, by rw [Function.iterate_succ_apply']⟩
        · cases m with
          | zero =>
            have hN_eq := (starStepRight_iterate_dvd_iff hn r σ h0 N).mpr dvd_rfl
            have hprev : starStepLeft r σ = (starStepRight r)^[N - 1] σ := by
              conv_lhs => rw [← hN_eq, show N = (N - 1) + 1 by omega, Function.iterate_succ_apply']
              exact starStepLeft_starStepRight r _
            exact ih ⟨N - 1, by simp [hprev]⟩
          | succ m' =>
            exact ih ⟨m', by rw [Function.iterate_succ_apply', starStepLeft_starStepRight]⟩
    obtain ⟨m, hm⟩ := hwalk p ⟨0, rfl⟩
    refine ⟨⟨m % N, Nat.mod_lt m hN_pos⟩, ?_⟩
    dsimp; rw [← hm, hperiod (m % N) m, Nat.mod_mod]
  let e : Fin N ≃ c.supp := Equiv.ofBijective (fun k ↦ ⟨(starStepRight r)^[k.1] σ, hreach_it k.1⟩)
    ⟨fun a b hab ↦ Fin.ext (by
      have hv := (hperiod a.1 b.1).mp (congrArg Subtype.val hab)
      rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv),
     fun ⟨τ, hτ⟩ ↦ let ⟨k, hk⟩ := (hmem_iff τ).mp hτ; ⟨k, Subtype.ext hk⟩⟩
  have hN2 : 2 ≤ N := calc 2 = 2 * 1 := by ring
    _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  have hstepR : ∀ k : Fin N, starStepRight r (e k).1 = (e (k + 1)).1 := fun k ↦ by
    change starStepRight r ((starStepRight r)^[k.1] σ) = (starStepRight r)^[(k + 1).1] σ
    have hk1 : (k + 1).1 = (k.1 + 1) % N := by rw [Fin.val_add, fin_one_val_of_two_le hN2]
    rw [← Function.iterate_succ_apply' (starStepRight r) k.1 σ, hperiod, hk1, Nat.mod_mod]
  have hstepL : ∀ k : Fin N, starStepLeft r (e k).1 = (e (k - 1)).1 := fun k ↦ by
    have hR := hstepR (k - 1); rw [sub_add_cancel] at hR; rw [← hR, starStepLeft_starStepRight]
  refine ⟨e, fun {i j} ↦ ?_⟩
  change (friendsAndStrangers (cycleGraph n) (starGraph r)).Adj (e i).1 (e j).1 ↔
    (cycleGraph N).Adj i j
  rw [adj_friendsAndStrangers_cycleGraph_starGraph_iff hn, hstepR, hstepL]
  have hinj : ∀ a b : Fin N, (e a).1 = (e b).1 ↔ a = b := fun a b ↦
    ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
  rw [hinj, hinj, cycleGraph_adj_of_two_le hN2]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1]; exact add_sub_cancel_left i 1))
      (fun h2 ↦ Or.inl (by rw [h2]; exact sub_sub_cancel i 1)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [← h1]; exact (sub_sub_cancel i j).symm))
      (fun h2 ↦ Or.inl (by
        have hadd := (sub_add_cancel j i).symm.trans (add_comm (j - i) i)
        rwa [h2] at hadd))⟩

/-- Boundary sharpness for `2 ≤ n` at `n = 0`: `friendsAndStrangers (cycleGraph 0) ⊥` has a
single vertex, so no connected component can be isomorphic to `cycleGraph (0 * (0 - 1))`. -/
theorem isEmpty_iso_cycleGraph_zero_friendsAndStrangers_cycleGraph_bot_zero
    (c : (friendsAndStrangers (cycleGraph 0) (⊥ : SimpleGraph (Fin 0))).ConnectedComponent) :
    IsEmpty (cycleGraph (0 * (0 - 1)) ≃g c.toSimpleGraph) :=
  ⟨fun φ ↦ (φ.symm ⟨c.out, Quot.out_eq c⟩).elim0⟩

/-- Boundary sharpness for `2 ≤ n` at `n = 1`: `friendsAndStrangers (cycleGraph 1) (starGraph 0)`
has a single vertex, whereas `cycleGraph (1 * (1 - 1))` is empty, so no connected component can
be isomorphic to `cycleGraph (1 * (1 - 1))`. -/
theorem isEmpty_iso_cycleGraph_zero_friendsAndStrangers_cycleGraph_starGraph_one
    (c : (friendsAndStrangers (cycleGraph 1) (starGraph (0 : Fin 1))).ConnectedComponent) :
    IsEmpty (cycleGraph (1 * (1 - 1)) ≃g c.toSimpleGraph) :=
  ⟨fun φ ↦ (φ.symm ⟨c.out, Quot.out_eq c⟩).elim0⟩

end StarCycle

end PaperLib.SimpleGraph
