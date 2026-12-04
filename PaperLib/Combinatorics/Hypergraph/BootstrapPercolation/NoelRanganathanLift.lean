module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.NoelRanganathanSequence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noel–Ranganathan Dimension-Lifting Propagation Theorem

This module proves that the Noel–Ranganathan dimension-lifting hypergraph `noelRanganathanLift G₀ m`
(`3 ≤ r`, `1 ≤ m`) preserves both forward `K_{r+1}^{(r)}`-civilised and full
`K_{r+1}^{(r)}`-civilised propagation while multiplying the exact `K_{r+1}^{(r)}`-bootstrap
running time from `T` to `m * T + 3 * (r + 1) * (m - 1)`.

## Main declarations

- `TauCeti.UniformHypergraph.noelRanganathanLift_isForwardCivilised`: preservation of forward
  `K_{r+1}^{(r)}`-civilised propagation and exact running time formula.
- `TauCeti.UniformHypergraph.noelRanganathanLift_bootstrapTime`: exact running time
  `m * M_{r+1}^r(G₀) + 3 * (r + 1) * (m - 1)` of `noelRanganathanLift G₀ m`.
- `TauCeti.UniformHypergraph.noelRanganathanLift_isCivilised`: preservation of full
  `K_{r+1}^{(r)}`-civilised propagation (including Condition `(2)`).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

open HypergraphBootstrapPercolation

section NoelRanganathanLift

variable {r : ℕ} {V : Type*}

private lemma liftSeq_divBounds {r T m : ℕ} (hm : 1 ≤ m)
    (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    let B := T + 3 * (r + 1)
    0 < B ∧ ν.1 / B < m ∧ (¬ ν.1 % B < T → ν.1 / B < m - 1) := by
  intro B
  have hB : 0 < B := by omega
  have hT_eq : (m - 1) * B + T = m * T + 3 * (r + 1) * (m - 1) := by
    cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring
  have hq : ν.1 / B < m := by
    by_contra! hle
    have h1 : m * B ≤ (ν.1 / B) * B := Nat.mul_le_mul_right B hle
    have h2 : (ν.1 / B) * B ≤ ν.1 := Nat.div_mul_le_self ν.1 B
    have h3 : (m - 1) * B + T < m * B := by
      cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring_nf; omega
    omega
  refine ⟨hB, hq, fun hrem ↦ ?_⟩
  by_contra! hle
  have hq_eq : ν.1 / B = m - 1 := by omega
  have hdiv := Nat.div_add_mod ν.1 B
  rw [hq_eq, Nat.mul_comm B (m - 1)] at hdiv
  omega

private lemma three_subset_exists_prop {α : Type*} {X f : Finset α}
    {r : ℕ} (hr : 3 ≤ r) (hX : #X = r + 2)
    {P : Finset α → Prop} (hall : ∀ g ∈ X.powersetCard (r + 1), g ≠ f → P g)
    {A : Finset α} (hAX : A ⊆ X) (hA : #A ≤ 3) :
    ∃ g, P g ∧ A ⊆ g := by
  classical
  have hdiff : 1 < #(X \ A) := by
    rw [card_sdiff_of_subset hAX, hX]; omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp hdiff
  have hy₁X : y₁ ∈ X := (mem_sdiff.mp hy₁).1
  have hy₂X : y₂ ∈ X := (mem_sdiff.mp hy₂).1
  have hy₁A : y₁ ∉ A := (mem_sdiff.mp hy₁).2
  have hy₂A : y₂ ∉ A := (mem_sdiff.mp hy₂).2
  have h1 : X.erase y₁ ∈ X.powersetCard (r + 1) :=
    mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hy₁X, hX]; omega⟩
  have h2 : X.erase y₂ ∈ X.powersetCard (r + 1) :=
    mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hy₂X, hX]; omega⟩
  by_cases hEq1 : X.erase y₁ = f
  · refine ⟨X.erase y₂, hall _ h2 fun hEq2 ↦ ?_, fun a ha ↦
      mem_erase.mpr ⟨fun h ↦ hy₂A (h ▸ ha), hAX ha⟩⟩
    have hy₂_in : y₂ ∈ X.erase y₁ := mem_erase.mpr ⟨hyne.symm, hy₂X⟩
    rw [hEq1, ← hEq2] at hy₂_in
    exact (mem_erase.mp hy₂_in).1 rfl
  · exact ⟨X.erase y₁, hall _ h1 hEq1, fun a ha ↦
      mem_erase.mpr ⟨fun h ↦ hy₁A (h ▸ ha), hAX ha⟩⟩

private lemma mem_liftSeqPool_dummy_subset_liftW [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ} {e : Fin T → Finset V}
    (he_card : ∀ t : Fin T, #(e t) = r) {m : ℕ} (hm : 1 ≤ m)
    {g : Finset (NoelRanganathanLiftVertex r V m)}
    (hg : g ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ∨
      ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)),
        noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν = g)
    {i : Fin (m - 1)} {c : Fin (2 * (r + 1))} (hc : .dummy i c ∈ g) :
    ∃ s : Fin (3 * (r + 1)), s.1 ≤ r + 1 + c.1 ∧ r + 1 + c.1 < s.1 + (r + 2) ∧
      g ⊆ noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i s := by
  classical
  rcases hg with hg0 | ⟨ν, rfl⟩
  · rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩] at hg0
    rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion, mem_biUnion] at hg0
    rcases hg0 with rfl | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨i', _, hgad⟩
    · rw [mem_noelRanganathanApexEdge_iff] at hc
      rcases hc with h | ⟨_, _, h⟩ <;> cases h
    · rcases mem_image.mp (hbase hc) with ⟨_, _, h⟩
      simp only [noelRanganathanBaseEmb_apply] at h; cases h
    · rcases mem_image.mp hj with ⟨f, _, rfl⟩
      rw [mem_noelRanganathanApexEdge_iff] at hc
      rcases hc with h | ⟨_, _, h⟩ <;> cases h
    · rcases mem_biUnion.mp hgad with ⟨s, _, hs⟩
      rw [noelRanganathanGadgetEdges_def] at hs
      have hsub : g ⊆ noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i' s :=
        (mem_powersetCard.mp (mem_erase.mp (mem_erase.mp hs).2).2).1
      have hsub_c := hsub hc
      rw [noelRanganathanGadgetWindow_def] at hsub_c
      rcases mem_image.mp hsub_c with ⟨idx, hidx, hidxEq⟩
      rcases (noelRanganathanGadgetVertex_eq_dummy_iff (G₀.edge_card e₀ he₀) he_card i' idx i c).mp
        hidxEq with ⟨rfl, hval⟩
      rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
      exact ⟨s, by omega, by omega, hsub⟩
  · have hb := liftSeq_divBounds hm ν
    by_cases hrem : ν.1 % (T + 3 * (r + 1)) < T
    · rw [noelRanganathanLiftSeqEdge_of_mod_lt hrem hb.2.1] at hc
      rw [mem_noelRanganathanApexEdge_iff] at hc
      rcases hc with h | ⟨_, _, h⟩ <;> cases h
    · have hmod := Nat.mod_lt ν.1 hb.1
      set i' : Fin (m - 1) := ⟨ν.1 / (T + 3 * (r + 1)), hb.2.2 hrem⟩
      set s' : Fin (3 * (r + 1) + 1) :=
        ⟨ν.1 % (T + 3 * (r + 1)) - T + 1, by omega⟩
      rw [noelRanganathanLiftSeqEdge_of_not_mod_lt hrem i'.2 s'.2] at hc ⊢
      by_cases hslast : s'.1 < 3 * (r + 1)
      · rw [noelRanganathanGadgetFace_def] at hc
        rcases mem_image.mp hc with ⟨idx, hidx, hidxEq⟩
        rcases (noelRanganathanGadgetVertex_eq_dummy_iff (G₀.edge_card e₀ he₀) he_card
          i' idx i c).mp
          hidxEq with ⟨rfl, hval⟩
        rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
        dsimp only [s', Fin.val_mk] at *
        refine ⟨⟨s'.1, hslast⟩, by dsimp only [s', Fin.val_mk]; omega,
          by dsimp only [s', Fin.val_mk]; omega, fun x hx ↦ ?_⟩
        rw [noelRanganathanGadgetFace_def] at hx
        rw [noelRanganathanGadgetWindow_def]
        rcases mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha1,
          by dsimp only [s', Fin.val_mk] at *; omega⟩, rfl⟩
      · have hseq : s' = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
        have hface := congrArg (noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i') hseq
        rw [hface, noelRanganathanGadgetFace_last, mem_noelRanganathanApexEdge_iff] at hc
        rcases hc with h | ⟨_, _, h⟩ <;> cases h

private lemma mem_liftSeqPool_not_two_apex [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ} {e : Fin T → Finset V}
    (he_card : ∀ t : Fin T, #(e t) = r) {m : ℕ} (hm : 1 ≤ m)
    {g : Finset (NoelRanganathanLiftVertex r V m)}
    (hg : g ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ∨
      ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)),
        noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν = g)
    {i₁ i₂ : Fin m} (hi₁ : .apex i₁ ∈ g) (hi₂ : .apex i₂ ∈ g) : i₁ = i₂ := by
  classical
  have hapex_liftW : ∀ (i : Fin (m - 1)) (s : Fin (3 * (r + 1))),
      (NoelRanganathanLiftVertex.apex i₁ : NoelRanganathanLiftVertex r V m) ∈
        noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i s →
      (NoelRanganathanLiftVertex.apex i₂ : NoelRanganathanLiftVertex r V m) ∈
        noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i s → i₁ = i₂ := by
    intro i s h1 h2
    rw [noelRanganathanGadgetWindow_def] at h1 h2
    rcases mem_image.mp h1 with ⟨a, ha, haEq⟩
    rcases mem_image.mp h2 with ⟨b, hb, hbEq⟩
    rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
    rcases (mem_filter.mp hb).2 with ⟨hb1, hb2⟩
    have hidx : ∀ (idx : Fin (4 * (r + 1))) (j : Fin m),
        noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i idx = .apex j →
        (idx.1 < r + 1 ∧ j.1 = i.1) ∨ (3 * (r + 1) ≤ idx.1 ∧ j.1 = i.1 + 1) := by
      intro idx j hEq
      by_cases hlt1 : idx.1 < r + 1
      · have hmem : (NoelRanganathanLiftVertex.apex j : NoelRanganathanLiftVertex r V m) ∈
            noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i 0 := by
          rw [noelRanganathanGadgetFace_def]
          exact mem_image.mpr
            ⟨idx, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, by dsimp; omega⟩, hEq⟩
        rw [noelRanganathanGadgetFace_zero, mem_noelRanganathanApexEdge_iff] at hmem
        rcases hmem with h | ⟨_, _, h⟩
        · cases h; exact .inl ⟨hlt1, rfl⟩
        · cases h
      · by_cases hlt2 : idx.1 < 3 * (r + 1)
        · rw [noelRanganathanGadgetVertex_of_dummy _ _ _ _ (Nat.not_lt.mp hlt1) hlt2] at hEq
          cases hEq
        · have hmem : (NoelRanganathanLiftVertex.apex j : NoelRanganathanLiftVertex r V m) ∈
              noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i
                (Fin.last (3 * (r + 1))) := by
            rw [noelRanganathanGadgetFace_def]
            exact mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, by dsimp [Fin.last]; omega,
              by dsimp [Fin.last]; omega⟩, hEq⟩
          rw [noelRanganathanGadgetFace_last, mem_noelRanganathanApexEdge_iff] at hmem
          rcases hmem with h | ⟨_, _, h⟩
          · cases h; exact .inr ⟨by omega, rfl⟩
          · cases h
    rcases hidx a i₁ haEq with ⟨ha_lo, hja⟩ | ⟨ha_hi, hja⟩ <;>
      rcases hidx b i₂ hbEq with ⟨hb_lo, hjb⟩ | ⟨hb_hi, hjb⟩
    · exact Fin.ext (hja.trans hjb.symm)
    · omega
    · omega
    · exact Fin.ext (hja.trans hjb.symm)
  rcases hg with hg0 | ⟨ν, rfl⟩
  · rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩] at hg0
    rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion, mem_biUnion] at hg0
    rcases hg0 with rfl | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨i, _, hgad⟩
    · rw [mem_noelRanganathanApexEdge_iff] at hi₁ hi₂
      rcases hi₁ with h1 | ⟨w1, _, h1⟩ <;> rcases hi₂ with h2 | ⟨w2, _, h2⟩
      · exact NoelRanganathanLiftVertex.apex.inj (h1.trans h2.symm)
      · change NoelRanganathanLiftVertex.base w2 = _ at h2; cases h2
      · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
      · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
    · rcases mem_image.mp (hbase hi₁) with ⟨_, _, h⟩
      simp only [noelRanganathanBaseEmb_apply] at h; cases h
    · rcases mem_image.mp hj with ⟨f, _, rfl⟩
      rw [mem_noelRanganathanApexEdge_iff] at hi₁ hi₂
      rcases hi₁ with h1 | ⟨w1, _, h1⟩ <;> rcases hi₂ with h2 | ⟨w2, _, h2⟩
      · exact NoelRanganathanLiftVertex.apex.inj (h1.trans h2.symm)
      · change NoelRanganathanLiftVertex.base w2 = _ at h2; cases h2
      · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
      · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
    · rcases mem_biUnion.mp hgad with ⟨s, _, hs⟩
      rw [noelRanganathanGadgetEdges_def] at hs
      have hsub := (mem_powersetCard.mp (mem_erase.mp (mem_erase.mp hs).2).2).1
      exact hapex_liftW i s (hsub hi₁) (hsub hi₂)
  · have hb := liftSeq_divBounds hm ν
    by_cases hrem : ν.1 % (T + 3 * (r + 1)) < T
    · rw [noelRanganathanLiftSeqEdge_of_mod_lt hrem hb.2.1] at hi₁ hi₂
      rw [mem_noelRanganathanApexEdge_iff] at hi₁ hi₂
      rcases hi₁ with h1 | ⟨w1, _, h1⟩ <;> rcases hi₂ with h2 | ⟨w2, _, h2⟩
      · exact NoelRanganathanLiftVertex.apex.inj (h1.trans h2.symm)
      · change NoelRanganathanLiftVertex.base w2 = _ at h2; cases h2
      · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
      · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
    · have hmod := Nat.mod_lt ν.1 hb.1
      set i : Fin (m - 1) := ⟨ν.1 / (T + 3 * (r + 1)), hb.2.2 hrem⟩
      set s' : Fin (3 * (r + 1) + 1) :=
        ⟨ν.1 % (T + 3 * (r + 1)) - T + 1, by omega⟩
      rw [noelRanganathanLiftSeqEdge_of_not_mod_lt hrem i.2 s'.2] at hi₁ hi₂
      by_cases hslast : s'.1 < 3 * (r + 1)
      · have hsub : noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s' ⊆
            noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i ⟨s'.1, hslast⟩ :=
          fun x hx ↦ by
            rw [noelRanganathanGadgetFace_def] at hx
            rw [noelRanganathanGadgetWindow_def]
            rcases mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
            exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha1,
              by dsimp only [s', Fin.val_mk] at *; omega⟩, rfl⟩
        exact hapex_liftW i ⟨s'.1, hslast⟩ (hsub hi₁) (hsub hi₂)
      · have hseq : s' = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
        have hface := congrArg (noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i) hseq
        rw [hface, noelRanganathanGadgetFace_last, mem_noelRanganathanApexEdge_iff] at hi₁ hi₂
        rcases hi₁ with h1 | ⟨w1, _, h1⟩ <;> rcases hi₂ with h2 | ⟨w2, _, h2⟩
        · exact NoelRanganathanLiftVertex.apex.inj (h1.trans h2.symm)
        · change NoelRanganathanLiftVertex.base w2 = _ at h2; cases h2
        · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1
        · change NoelRanganathanLiftVertex.base w1 = _ at h1; cases h1

private lemma mem_liftSeqPrefix_apex_iff [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ} {e : Fin T → Finset V}
    (_he_notMem : ∀ t : Fin T, e t ∉ G₀.edges) (he_card : ∀ t : Fin T, #(e t) = r)
    {m : ℕ} (hm : 1 ≤ m) (τ : ℤ) (i : Fin m) {g : Finset V} (hg : #g = r) :
    let B := T + 3 * (r + 1)
    let s : ℤ := if τ < (i.1 * B : ℤ) then -1
      else if τ < (i.1 * B + T : ℤ) then τ - (i.1 * B : ℤ) else (T : ℤ)
    (if τ < 0 then
      noelRanganathanApexEdge r V m i g ∈
        ((noelRanganathanLiftOfWitness G₀ e₀ e m hm).eraseEdge
          (noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀)).edges
     else
      noelRanganathanApexEdge r V m i g ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ∨
        ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)),
          (ν.1 : ℤ) < τ ∧ noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν =
            noelRanganathanApexEdge r V m i g) ↔
    (if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
     else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) := by
  classical
  intro B s
  have hB : 0 < B := by omega
  have hmul_nonneg : (0 : ℤ) ≤ (i.1 : ℤ) * (B : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmemG₀ : noelRanganathanApexEdge r V m i g ∈
      noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ↔
      (i.1 = 0 ∧ g = e₀) ∨ g ∈ (G₀.eraseEdge e₀).edges := by
    rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩]
    rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion, mem_biUnion]
    constructor
    · rintro (h0 | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨i', _, hgad⟩)
      · obtain ⟨hi0, rfl⟩ := noelRanganathanApexEdge_inj h0
        exact .inl ⟨congrArg Fin.val hi0, rfl⟩
      · rcases mem_image.mp (hbase (mem_noelRanganathanApexEdge_iff.mpr (.inl rfl))) with
          ⟨_, _, h⟩
        simp only [noelRanganathanBaseEmb_apply] at h; cases h
      · rcases mem_image.mp hj with ⟨f, hf, hEq⟩
        exact .inr ((noelRanganathanApexEdge_inj hEq).2 ▸ hf)
      · rcases mem_biUnion.mp hgad with ⟨s', _, hs'⟩
        exact absurd hs' (noelRanganathanApexEdge_notMem_gadgetEdges
          (G₀.edge_card e₀ he₀) he_card i g i' s')
    · rintro (⟨hi0, rfl⟩ | hg_erase)
      · exact .inl (congrArg (fun j ↦ noelRanganathanApexEdge r V m j g) (Fin.ext hi0))
      · exact .inr (.inr (.inl ⟨i, mem_univ _, mem_image_of_mem _ hg_erase⟩))
  have hmemSeq : ∀ ν : Fin (m * T + 3 * (r + 1) * (m - 1)),
      noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν =
        noelRanganathanApexEdge r V m i g ↔
      (∃ t : Fin T, ν.1 = i.1 * B + t.1 ∧ e t = g) ∨
      (1 ≤ i.1 ∧ ν.1 = (i.1 - 1) * B + T + (3 * (r + 1) - 1) ∧ g = e₀) := by
    intro ν
    have hb := liftSeq_divBounds hm ν
    by_cases hrem : ν.1 % B < T
    · rw [noelRanganathanLiftSeqEdge_of_mod_lt hrem hb.2.1]
      constructor
      · intro hEq
        obtain ⟨hi, he⟩ := noelRanganathanApexEdge_inj hEq
        have hq : ν.1 / B = i.1 := by simpa using congrArg Fin.val hi
        refine .inl ⟨⟨ν.1 % B, hrem⟩, ?_, he⟩
        have hdiv := Nat.div_add_mod ν.1 B
        dsimp only [B, Fin.val_mk] at hdiv ⊢
        rw [hq, Nat.mul_comm (T + 3 * (r + 1)) i.1] at hdiv; omega
      · rintro (⟨t, hν, rfl⟩ | ⟨hi1, hν, _⟩)
        · have hq : ν.1 / B = i.1 := by
            rw [hν, Nat.add_comm (i.1 * B) t.1, Nat.add_mul_div_right _ _ hB,
              Nat.div_eq_of_lt (by dsimp [B]; omega : t.1 < B), Nat.zero_add]
          have hr' : ν.1 % B = t.1 := by
            rw [hν, Nat.add_comm (i.1 * B) t.1, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by dsimp [B]; omega : t.1 < B)]
          congr 1
          · ext; exact hq
          · congr 1; ext; exact hr'
        · have hr' : ν.1 % B = B - 1 := by
            have hrew : ν.1 = (B - 1) + (i.1 - 1) * B := by dsimp [B] at *; omega
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : B - 1 < B)]
          dsimp [B] at hr' hrem; omega
    · have hmod := Nat.mod_lt ν.1 hb.1
      set j : Fin (m - 1) := ⟨ν.1 / B, hb.2.2 hrem⟩
      set s' : Fin (3 * (r + 1) + 1) :=
        ⟨ν.1 % B - T + 1, by dsimp [B] at hmod ⊢; omega⟩
      rw [noelRanganathanLiftSeqEdge_of_not_mod_lt hrem j.2 s'.2]
      by_cases hslast : s'.1 < 3 * (r + 1)
      · constructor
        · intro hEq
          obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy
            (G₀.edge_card e₀ he₀) he_card j
            (by dsimp [s']; omega) hslast
          rw [hEq, mem_noelRanganathanApexEdge_iff] at hc
          rcases hc with h | ⟨_, _, h⟩ <;> cases h
        · rintro (⟨t, hν, _⟩ | ⟨_, hν, _⟩)
          · have hr' : ν.1 % B = t.1 := by
              rw [hν, Nat.add_comm (i.1 * B) t.1, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp [B]; omega : t.1 < B)]
            exact absurd t.2 (hr' ▸ hrem)
          · have hr' : ν.1 % B = B - 1 := by
              have hrew : ν.1 = (B - 1) + (i.1 - 1) * B := by dsimp [B] at *; omega
              rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : B - 1 < B)]
            dsimp [s', B] at hslast hr' hν; omega
      · have hseq : s' = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
        have hface := congrArg (noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card j) hseq
        rw [hface, noelRanganathanGadgetFace_last]
        constructor
        · intro hEq
          obtain ⟨hi, he⟩ := noelRanganathanApexEdge_inj hEq
          have hi_val := congrArg Fin.val hi
          have hv : ν.1 % (T + 3 * (r + 1)) - T + 1 = 3 * (r + 1) := congrArg Fin.val hseq
          dsimp [s', j, Fin.last, B] at hslast hi_val
          have hr' : ν.1 % B = B - 1 := by dsimp [B]; omega
          have hdiv := Nat.div_add_mod ν.1 B
          simp only [B] at *
          rw [Nat.mul_comm (T + 3 * (r + 1)) (ν.1 / (T + 3 * (r + 1)))] at hdiv
          have hq_eq : i.1 - 1 = ν.1 / (T + 3 * (r + 1)) := by rw [← hi_val, Nat.add_sub_cancel]
          have hmul_eq : (i.1 - 1) * (T + 3 * (r + 1)) =
              (ν.1 / (T + 3 * (r + 1))) * (T + 3 * (r + 1)) :=
            congrArg (· * (T + 3 * (r + 1))) hq_eq
          rw [← hmul_eq] at hdiv
          exact .inr ⟨by omega, by omega, he.symm⟩
        · rintro (⟨t, hν, _⟩ | ⟨hi1, hν, rfl⟩)
          · have hr' : ν.1 % B = t.1 := by
              rw [hν, Nat.add_comm (i.1 * B) t.1, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp [B]; omega : t.1 < B)]
            dsimp [B] at hr' hrem; omega
          · have hrew : ν.1 = (B - 1) + (i.1 - 1) * B := by dsimp [B] at *; omega
            have hq : ν.1 / B = i.1 - 1 := by
              rw [hrew, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega : B - 1 < B),
                Nat.zero_add]
            congr 1; ext; dsimp [j]; omega
  by_cases hτ0 : τ < 0
  · have hs_neg : s < 0 := by
      dsimp [s] at *
      split_ifs <;> omega
    simp only [hτ0, hs_neg, ↓reduceIte]
    rw [mem_eraseEdge_edges_iff]
    rw [noelRanganathanLiftOfWitness_edges, hmemG₀]
    refine ⟨fun ⟨hne0, h⟩ ↦ h.resolve_left fun ⟨hi0, hge⟩ ↦ hne0 (by
      congr 1; exact Fin.ext hi0), fun h ↦ ⟨fun hEq0 ↦ ?_, .inr h⟩⟩
    exact (mem_eraseEdge_edges_iff.mp h).1 (noelRanganathanApexEdge_inj hEq0).2
  · simp only [hτ0, ↓reduceIte]
    by_cases hτ_lo : τ < (i.1 * B : ℤ)
    · have hs_neg : s < 0 := by dsimp [s] at *; split_ifs; omega
      simp only [hs_neg, ↓reduceIte]
      rw [hmemG₀, mem_eraseEdge_edges_iff]
      refine ⟨?_, fun h ↦ .inl (.inr h)⟩
      rintro ((⟨hi0, rfl⟩ | h) | ⟨ν, hντ, hEq⟩)
      · rw [hi0] at hτ_lo; simp at hτ_lo; omega
      · exact h
      · rcases (hmemSeq ν).mp hEq with ⟨t, hν, _⟩ | ⟨hi1, hν, _⟩
        · omega
        · have : (i.1 - 1) * B + T + (3 * (r + 1) - 1) + 1 = i.1 * B := by
            cases hi_eq : i.1 with | zero => omega | succ i' => simp [Nat.succ_mul, B]; omega
          omega
    · have hs_nonneg : ¬ (s < 0) := by dsimp [s] at *; split_ifs <;> omega
      simp only [hs_nonneg, ↓reduceIte]
      have he₀_in : noelRanganathanApexEdge r V m i e₀ ∈
          noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ∨
          ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)),
            (ν.1 : ℤ) < τ ∧ noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν =
              noelRanganathanApexEdge r V m i e₀ := by
        by_cases hi0 : i.1 = 0
        · refine .inl ?_
          rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩]
          exact mem_insert.mpr (.inl (congrArg (fun j ↦ noelRanganathanApexEdge r V m j e₀)
            (Fin.ext hi0)))
        · have hidx_lt : (i.1 - 1) * B + T + (3 * (r + 1) - 1) < m * T + 3 * (r + 1) * (m - 1) := by
            have h1 : (i.1 - 1) * B + B ≤ (m - 1) * B := by
              have h1' := Nat.mul_le_mul_right B (show i.1 - 1 + 1 ≤ m - 1 by omega)
              rwa [Nat.add_mul, Nat.one_mul] at h1'
            have hT_eq : (m - 1) * B + T = m * T + 3 * (r + 1) * (m - 1) := by
              cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring
            have hi1 : i.1 = (i.1 - 1) + 1 := by omega
            have hmul : i.1 * B = (i.1 - 1) * B + B := by
              conv_lhs => rw [hi1]
              ring
            dsimp [B] at h1 hT_eq hmul ⊢; omega
          have hseq_e₀ : noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
              ⟨(i.1 - 1) * B + T + (3 * (r + 1) - 1), hidx_lt⟩ =
              noelRanganathanApexEdge r V m i e₀ := by
            have hrew : (i.1 - 1) * B + T + (3 * (r + 1) - 1) = (B - 1) + (i.1 - 1) * B := by
              dsimp [B]; omega
            have hmod : ((i.1 - 1) * B + T + (3 * (r + 1) - 1)) % B = B - 1 := by
              rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : B - 1 < B)]
            have hdiv : ((i.1 - 1) * B + T + (3 * (r + 1) - 1)) / B = i.1 - 1 := by
              rw [hrew, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega : B - 1 < B),
                Nat.zero_add]
            have hrem : ¬ ((i.1 - 1) * B + T + (3 * (r + 1) - 1)) % B < T := by
              rw [hmod]; dsimp [B]; omega
            dsimp only [B, Fin.val_mk] at hmod hdiv hrem ⊢
            rw [noelRanganathanLiftSeqEdge_of_not_mod_lt hrem
              (by rw [hdiv]; omega) (by rw [hmod]; omega)]
            have hlast : (⟨((i.1 - 1) * (T + 3 * (r + 1)) + T + (3 * (r + 1) - 1)) %
                (T + 3 * (r + 1)) - T + 1, by rw [hmod]; omega⟩ : Fin (3 * (r + 1) + 1)) =
                Fin.last (3 * (r + 1)) := by
              ext; simp only [Fin.last]; omega
            rw [hlast, noelRanganathanGadgetFace_last]
            congr 1; ext
            dsimp only [B]; rw [hdiv]
            exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)
          refine .inr ⟨⟨(i.1 - 1) * B + T + (3 * (r + 1) - 1), hidx_lt⟩, ?_, hseq_e₀⟩
          have hstep_eq : (i.1 - 1) * B + T + (3 * (r + 1) - 1) + 1 = i.1 * B := by
            have hi1 : i.1 = (i.1 - 1) + 1 := by omega
            calc (i.1 - 1) * B + T + (3 * (r + 1) - 1) + 1
                = (i.1 - 1) * B + B := by dsimp [B]; omega
              _ = ((i.1 - 1) + 1) * B := by ring
              _ = i.1 * B := by rw [← hi1]
          dsimp only [Fin.val_mk]; omega
      rw [hmemG₀]
      constructor
      · rintro ((⟨_, rfl⟩ | h) | ⟨ν, hντ, hEq⟩)
        · exact .inl he₀
        · exact .inl (mem_eraseEdge_edges_iff.mp h).2
        · rcases (hmemSeq ν).mp hEq with ⟨t, hν, rfl⟩ | ⟨_, _, rfl⟩
          · refine .inr ⟨t, ?_, rfl⟩
            dsimp [s] at *; split_ifs at * <;> omega
          · exact .inl he₀
      · rintro (hgG | ⟨t, hts, rfl⟩)
        · by_cases hge₀ : g = e₀
          · by_cases hi0 : i.1 = 0
            · exact .inl (.inl ⟨hi0, hge₀⟩)
            · rw [hge₀]
              rcases he₀_in with h | ⟨ν, hντ, hEq⟩
              · rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩] at h
                rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion,
                  mem_biUnion] at h
                rcases h with h0 | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨i', _, hgad⟩
                · exact absurd (congrArg Fin.val (noelRanganathanApexEdge_inj h0).1) hi0
                · rcases mem_image.mp (hbase (mem_noelRanganathanApexEdge_iff.mpr (.inl rfl))) with
                    ⟨_, _, h⟩
                  simp only [noelRanganathanBaseEmb_apply] at h; cases h
                · rcases mem_image.mp hj with ⟨f, hf, hEq⟩
                  exact .inl (.inr ((noelRanganathanApexEdge_inj hEq).2 ▸ hf))
                · rcases mem_biUnion.mp hgad with ⟨s', _, hs'⟩
                  exact absurd hs' (noelRanganathanApexEdge_notMem_gadgetEdges
                    (G₀.edge_card e₀ he₀) he_card i e₀ i' s')
              · exact .inr ⟨ν, hντ, hEq⟩
          · exact .inl (.inr (mem_eraseEdge_edges_iff.mpr ⟨hge₀, hgG⟩))
        · have hidx_lt : i.1 * B + t.1 < m * T + 3 * (r + 1) * (m - 1) := by
            have h1 : i.1 * B ≤ (m - 1) * B := Nat.mul_le_mul_right B (by omega)
            have hT_eq : (m - 1) * B + T = m * T + 3 * (r + 1) * (m - 1) := by
              cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring
            dsimp [B] at h1 hT_eq ⊢; omega
          refine .inr ⟨⟨i.1 * B + t.1, hidx_lt⟩, ?_, ((hmemSeq _).mpr (.inl ⟨t, rfl, rfl⟩))⟩
          dsimp [s] at hts ⊢; split_ifs at hts <;> omega

private lemma liftSeq_hb_dummy [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ} {e : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges) (he_inj : Function.Injective e)
    (he_card : ∀ t : Fin T, #(e t) = r) (U : Fin T → Finset V)
    (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    (τ : ℤ) (_hτ_lo : -1 ≤ τ) (hτ_hi : τ ≤ (m * T + 3 * (r + 1) * (m - 1) : ℤ))
    (f X : Finset (NoelRanganathanLiftVertex r V m))
    (hf_not :
      let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
      let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
      let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
      if τ < 0 then f ∉ (Glift.eraseEdge el0).edges
      else f ∉ Glift.edges ∧ ∀ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), (ν.1 : ℤ) < τ → el ν ≠ f)
    (hXcard : #X = r + 2) (hfX : f ∈ X.powersetCard (r + 1))
    (hall : ∀ g ∈ X.powersetCard (r + 1), g ≠ f →
      let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
      let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
      let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
      if τ < 0 then g ∈ (Glift.eraseEdge el0).edges
      else g ∈ Glift.edges ∨ ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), (ν.1 : ℤ) < τ ∧ el ν = g)
    {i : Fin (m - 1)} {c : Fin (2 * (r + 1))} (hc : .dummy i c ∈ X) :
    let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
    let Ul := noelRanganathanLiftSeqClique (G₀.edge_card e₀ he₀) e he_card U hm
    ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), τ = ν.1 ∧ f = el ν ∧ X = Ul ν := by
  classical
  intro el Ul
  let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
  let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
  let P : Finset (NoelRanganathanLiftVertex r V m) → Prop := fun g ↦
    if τ < 0 then g ∈ (Glift.eraseEdge el0).edges
    else g ∈ Glift.edges ∨ ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), (ν.1 : ℤ) < τ ∧ el ν = g
  have hP_pool : ∀ {g}, P g → g ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ∨
      ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), el ν = g := by
    intro g hg
    dsimp [P, Glift] at hg
    split_ifs at hg with hτ0
    · exact .inl (noelRanganathanLiftOfWitness_edges G₀ e₀ e m hm ▸
        (mem_eraseEdge_edges_iff.mp hg).2)
    · rcases hg with hg0 | ⟨ν, _, rfl⟩
      · exact .inl (noelRanganathanLiftOfWitness_edges G₀ e₀ e m hm ▸ hg0)
      · exact .inr ⟨ν, rfl⟩
  let lo : ℕ := if c.1 < r + 1 then 0 else r + 1
  let hi : ℕ := if c.1 < r + 1 then 3 * (r + 1) else 4 * (r + 1)
  have hwin_inj : ∀ a b : Fin (4 * (r + 1)), lo ≤ a.1 → a.1 < hi → lo ≤ b.1 → b.1 < hi →
      noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i a =
        noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i b → a = b := by
    intro a b ha1 ha2 hb1 hb2 hEq
    by_cases hchalf : c.1 < r + 1
    · simp only [lo, hi, hchalf, ↓reduceIte] at ha1 ha2 hb1 hb2
      exact noelRanganathanGadgetVertex_inj_left (G₀.edge_card e₀ he₀) he_card i ha2 hb2 hEq
    · simp only [lo, hi, hchalf, ↓reduceIte] at ha1 ha2 hb1 hb2
      exact noelRanganathanGadgetVertex_inj_right (G₀.edge_card e₀ he₀) he_card i ha1 hb1 hEq
  have hx_idx : ∀ x ∈ X, ∃ idx : Fin (4 * (r + 1)), lo ≤ idx.1 ∧ idx.1 < hi ∧
      noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i idx = x := by
    intro x hx
    obtain ⟨g, hgP, hsub⟩ := three_subset_exists_prop hr hXcard hall
      (insert_subset hx (singleton_subset_iff.mpr hc))
      (le_trans (card_insert_le _ _) (by simp))
    obtain ⟨s, hs1, hs2, hgW⟩ := mem_liftSeqPool_dummy_subset_liftW he₀ he_card hm
      (hP_pool hgP) (hsub (mem_insert_of_mem (mem_singleton_self _)))
    have hgW_x := hgW (hsub (mem_insert_self _ _))
    rw [noelRanganathanGadgetWindow_def] at hgW_x
    rcases mem_image.mp hgW_x with ⟨idx, hidx, rfl⟩
    rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
    by_cases hchalf : c.1 < r + 1
    · simp only [lo, hi, hchalf, ↓reduceIte]
      exact ⟨idx, by omega, by omega, rfl⟩
    · simp only [lo, hi, hchalf, ↓reduceIte]
      exact ⟨idx, by omega, by omega, rfl⟩
  let S : Finset (Fin (4 * (r + 1))) := univ.filter fun idx ↦
    lo ≤ idx.1 ∧ idx.1 < hi ∧
      noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i idx ∈ X
  have hS_img : S.image (noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i) = X := by
    ext x
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨_, _, hx⟩, hEq⟩ ↦ hEq ▸ hx, fun hx ↦
      let ⟨idx, h1, h2, hEq⟩ := hx_idx x hx; ⟨idx, ⟨h1, h2, hEq ▸ hx⟩, hEq⟩⟩
  have hScard : #S = r + 2 := by
    rw [← hXcard, ← hS_img, card_image_of_injOn]
    intro a ha b hb hEq
    exact hwin_inj a b (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2.1
      (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2.1 hEq
  have hSne : S.Nonempty := card_pos.mp (by omega)
  let pmin := S.min' hSne
  let pmax := S.max' hSne
  have hpmin_S : pmin ∈ S := min'_mem S hSne
  have hpmax_S : pmax ∈ S := max'_mem S hSne
  have hspan_lo : pmin.1 + (r + 1) ≤ pmax.1 := by
    have hsub : S.image Fin.val ⊆ Finset.Icc pmin.1 pmax.1 := fun k hk ↦ by
      rcases mem_image.mp hk with ⟨idx, hidx, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mp (min'_le S idx hidx),
        Fin.le_iff_val_le_val.mp (le_max' S idx hidx)⟩
    have hle := card_le_card hsub
    rw [card_image_of_injective S Fin.val_injective, hScard, Nat.card_Icc] at hle; omega
  have hpmin_X : noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i pmin ∈ X :=
    (mem_filter.mp hpmin_S).2.2.2
  have hpmax_X : noelRanganathanGadgetVertex (G₀.edge_card e₀ he₀) he_card i pmax ∈ X :=
    (mem_filter.mp hpmax_S).2.2.2
  obtain ⟨g, hgP, hsub⟩ := three_subset_exists_prop hr hXcard hall
    (insert_subset hpmin_X (insert_subset hc (singleton_subset_iff.mpr hpmax_X)))
    (le_trans (card_insert_le _ _) (le_trans (Nat.add_le_add_right (card_insert_le _ _) 1)
      (by simp)))
  obtain ⟨s, hs1, hs2, hgW⟩ := mem_liftSeqPool_dummy_subset_liftW he₀ he_card hm
    (hP_pool hgP) (hsub (mem_insert_of_mem (mem_insert_self _ _)))
  have hgW_a := hgW (hsub (mem_insert_self _ _))
  have hgW_b := hgW (hsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  rw [noelRanganathanGadgetWindow_def] at hgW_a hgW_b
  rcases mem_image.mp hgW_a with ⟨a, ha, haEq⟩
  rcases mem_image.mp hgW_b with ⟨b, hb, hbEq⟩
  rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
  rcases (mem_filter.mp hb).2 with ⟨hb1, hb2⟩
  have ha_win : lo ≤ a.1 ∧ a.1 < hi := by
    by_cases hchalf : c.1 < r + 1
    · have hc_val : c.1 < r + 1 := hchalf
      simp only [lo, hi, hchalf, ↓reduceIte]; omega
    · have hc_val : r + 1 ≤ c.1 := Nat.not_lt.mp hchalf
      simp only [lo, hi, hchalf, ↓reduceIte]; omega
  have hb_win : lo ≤ b.1 ∧ b.1 < hi := by
    by_cases hchalf : c.1 < r + 1
    · have hc_val : c.1 < r + 1 := hchalf
      simp only [lo, hi, hchalf, ↓reduceIte]; omega
    · have hc_val : r + 1 ≤ c.1 := Nat.not_lt.mp hchalf
      simp only [lo, hi, hchalf, ↓reduceIte]; omega
  have ha' := hwin_inj a pmin ha_win.1 ha_win.2 (mem_filter.mp hpmin_S).2.1
    (mem_filter.mp hpmin_S).2.2.1 haEq
  have hb' := hwin_inj b pmax hb_win.1 hb_win.2 (mem_filter.mp hpmax_S).2.1
    (mem_filter.mp hpmax_S).2.2.1 hbEq
  have hva := congrArg Fin.val ha'
  have hvb := congrArg Fin.val hb'
  have hS_eq : S = univ.filter fun idx : Fin (4 * (r + 1)) ↦
      s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 2) := by
    refine eq_of_subset_of_card_le (fun idx hidx ↦ ?_) ?_
    · have hlo := min'_le S idx hidx
      have hhi := le_max' S idx hidx
      exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
    · have hc := card_noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i s
      rw [noelRanganathanGadgetWindow_def, card_image_of_injOn (fun a ha b hb hEq ↦ ?_)] at hc
      · omega
      · rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
        rcases (mem_filter.mp hb).2 with ⟨hb1, hb2⟩
        by_cases hchalf : c.1 < r + 1
        · exact noelRanganathanGadgetVertex_inj_left _ _ i (by omega) (by omega) hEq
        · exact noelRanganathanGadgetVertex_inj_right _ _ i (by omega) (by omega) hEq
  have hX_eq : X = noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i s := by
    rw [← hS_img, hS_eq, noelRanganathanGadgetWindow_def]
  rw [hX_eq] at hfX hall ⊢
  let B := T + 3 * (r + 1)
  have hB : 0 < B := by omega
  have hν_lt : i.1 * B + T + s.1 < m * T + 3 * (r + 1) * (m - 1) := by
    have h1 : (i.1 + 1) * B ≤ (m - 1) * B := Nat.mul_le_mul_right B (by omega)
    have hT_eq : (m - 1) * B + T = m * T + 3 * (r + 1) * (m - 1) := by
      cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring
    have hsucc_mul : (i.1 + 1) * B = i.1 * B + B := by simp [Nat.succ_mul]
    dsimp [B] at h1 hT_eq hsucc_mul ⊢; omega
  let ν : Fin (m * T + 3 * (r + 1) * (m - 1)) := ⟨i.1 * B + T + s.1, hν_lt⟩
  have hν_div : ν.1 / B = i.1 := by
    have hrew : ν.1 = i.1 * B + (T + s.1) := by dsimp [ν]; omega
    rw [hrew, Nat.add_comm (i.1 * B) (T + s.1), Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt (by dsimp [B]; omega), Nat.zero_add]
  have hν_mod : ν.1 % B = T + s.1 := by
    have hrew : ν.1 = i.1 * B + (T + s.1) := by dsimp [ν]; omega
    rw [hrew, Nat.add_comm (i.1 * B) (T + s.1), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by dsimp [B]; omega)]
  dsimp only [B] at hν_div hν_mod
  have hU_eq : Ul ν = noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card i s := by
    dsimp only [Ul]
    have hnot : ¬ (ν.1 % (T + 3 * (r + 1)) < T) := by omega
    rw [noelRanganathanLiftSeqClique_of_not_mod_lt hnot (by omega) (by omega)]
    congr 1
    · ext; exact hν_div
    · ext; dsimp; omega
  have he_eq : el ν = noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.succ := by
    dsimp only [el]
    have hnot : ¬ (ν.1 % (T + 3 * (r + 1)) < T) := by omega
    rw [noelRanganathanLiftSeqEdge_of_not_mod_lt hnot (by omega) (by omega)]
    congr 1
    · ext; exact hν_div
    · ext; dsimp [Fin.succ]; omega
  have hpred_eq : Fin.cases el0 el ν.castSucc =
      noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.castSucc := by
    have hnot : ¬ (ν.1 % (T + 3 * (r + 1)) < T) := by omega
    dsimp [el0, el]
    rw [noelRanganathanLiftSeq_pred_of_not_mod_lt hnot (by omega) (by omega)]
    congr 1
    · ext; exact hν_div
    · ext; dsimp [Fin.castSucc]; omega
  have hel0_mem : el0 ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm := by
    dsimp [el0]
    rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩]
    exact mem_insert_self _ _
  have hf_cases : f = noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.castSucc ∨
      f = noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.succ := by
    by_contra! hne
    have hfB : f ∈ noelRanganathanGadgetEdges (G₀.edge_card e₀ he₀) he_card i s := by
      rw [noelRanganathanGadgetEdges_def]
      exact mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, hfX⟩⟩
    have hf_erase : f ∈ (Glift.eraseEdge el0).edges := by
      rw [mem_eraseEdge_edges_iff]
      refine ⟨fun hEq0 ↦ ?_, ?_⟩
      · obtain ⟨d, hd⟩ := mem_noelRanganathanGadgetEdges_has_dummy (G₀.edge_card e₀ he₀) he_card hfB
        dsimp [el0] at hEq0
        rw [hEq0, mem_noelRanganathanApexEdge_iff] at hd
        rcases hd with h | ⟨_, _, h⟩ <;> cases h
      · rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
          dite_eq_left ⟨he₀, he_card⟩]
        have hf_in_gad : f ∈ univ.biUnion fun j : Fin (m - 1) ↦
            univ.biUnion fun s' : Fin (3 * (r + 1)) ↦
              noelRanganathanGadgetEdges (G₀.edge_card e₀ he₀) he_card j s' :=
          mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨s, mem_univ _, hfB⟩⟩
        exact mem_insert_of_mem (mem_union_right _ (mem_union_right _ hf_in_gad))
    dsimp [Glift, el0] at hf_not
    split_ifs at hf_not with hτ0
    · exact hf_not hf_erase
    · exact hf_not.1 (mem_eraseEdge_edges_iff.mp hf_erase).2
  have he_notMem_e₀ : ∀ t : Fin T, e t ≠ e₀ := fun t hEq ↦ he_notMem t (hEq ▸ he₀)
  have hel_inj := noelRanganathanLiftSeqEdge_injective (G₀.edge_card e₀ he₀)
    he_notMem_e₀ he_inj he_card hm
  rcases hf_cases with rfl | rfl
  · exfalso
    have hne_succ : noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.succ ≠
        noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.castSucc := fun hEq ↦ by
      rw [← he_eq, ← hpred_eq] at hEq
      cases hnv : ν.1 with
      | zero =>
        have h0 : ν.castSucc = 0 := Fin.ext hnv
        rw [h0, Fin.cases_zero] at hEq
        have hmem := hel0_mem
        rw [← hEq] at hmem
        exact noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm ν hmem
      | succ k =>
        have hs : ν.castSucc = Fin.succ ⟨k, by omega⟩ := Fin.ext hnv
        rw [hs, Fin.cases_succ] at hEq
        have := congrArg Fin.val (hel_inj hEq); dsimp at this; omega
    have hP_succ := hall _ (noelRanganathanGadgetFace_succ_mem_window_powersetCard
      (G₀.edge_card e₀ he₀) he_card i s) hne_succ
    dsimp only [Glift, el0] at hf_not hP_succ
    simp only [noelRanganathanLiftOfWitness_edges] at hf_not hP_succ
    split_ifs at hf_not hP_succ with hτ0
    · have hmem := (mem_eraseEdge_edges_iff.mp hP_succ).2
      rw [← he_eq, noelRanganathanLiftOfWitness_edges] at hmem
      exact noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm ν hmem
    · rcases hP_succ with h0 | ⟨ν', hν'τ, hEq⟩
      · rw [← he_eq] at h0
        exact noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm ν h0
      · rw [← he_eq] at hEq
        have hν' := hel_inj hEq
        subst hν'
        rw [← hpred_eq] at hf_not
        cases hnv : ν.1 with
        | zero =>
          have h0 : ν.castSucc = 0 := Fin.ext hnv
          rw [h0, Fin.cases_zero] at hf_not
          exact hf_not.1 hel0_mem
        | succ k =>
          have hs : ν.castSucc = Fin.succ ⟨k, by omega⟩ := Fin.ext hnv
          rw [hs, Fin.cases_succ] at hf_not
          exact hf_not.2 ⟨k, by omega⟩ (by dsimp only [Fin.val_mk] at hnv ⊢; omega) rfl
  · refine ⟨ν, ?_, he_eq.symm, hU_eq.symm⟩
    have hne_cast : noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.castSucc ≠
        noelRanganathanGadgetFace (G₀.edge_card e₀ he₀) he_card i s.succ := fun hEq ↦ by
      rw [← he_eq, ← hpred_eq] at hEq
      cases hnv : ν.1 with
      | zero =>
        have h0 : ν.castSucc = 0 := Fin.ext hnv
        rw [h0, Fin.cases_zero] at hEq
        have hmem := hel0_mem
        rw [hEq] at hmem
        exact noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm ν hmem
      | succ k =>
        have hs : ν.castSucc = Fin.succ ⟨k, by omega⟩ := Fin.ext hnv
        rw [hs, Fin.cases_succ] at hEq
        have := congrArg Fin.val (hel_inj hEq); dsimp at this; omega
    have hP_cast := hall _ (noelRanganathanGadgetFace_castSucc_mem_window_powersetCard
      (G₀.edge_card e₀ he₀) he_card i s) hne_cast
    rw [← hpred_eq] at hP_cast
    rw [← he_eq] at hf_not
    dsimp only [Glift, el0] at hf_not hP_cast
    simp only [noelRanganathanLiftOfWitness_edges] at hf_not hP_cast
    cases hnv : ν.1 with
    | zero =>
      have h0 : ν.castSucc = 0 := Fin.ext hnv
      rw [h0, Fin.cases_zero] at hP_cast
      split_ifs at hf_not hP_cast with hτ0
      · exfalso; exact (mem_eraseEdge_edges_iff.mp hP_cast).1 rfl
      · have : ¬ ((ν.1 : ℤ) < τ) := fun hlt ↦ hf_not.2 ν hlt rfl; omega
    | succ k =>
      have hs : ν.castSucc = Fin.succ ⟨k, by omega⟩ := Fin.ext hnv
      rw [hs, Fin.cases_succ] at hP_cast
      split_ifs at hf_not hP_cast with hτ0
      · exfalso
        have hmem := (mem_eraseEdge_edges_iff.mp hP_cast).2
        rw [noelRanganathanLiftOfWitness_edges] at hmem
        exact noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm ⟨k, by omega⟩ hmem
      · rcases hP_cast with h0 | ⟨ν', hν'τ, hEq⟩
        · exact absurd h0
            (noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm ⟨k, by omega⟩)
        · have hν' := hel_inj hEq
          subst hν'
          have : ¬ ((ν.1 : ℤ) < τ) := fun hlt ↦ hf_not.2 ν hlt rfl
          dsimp only [B, Fin.val_mk] at *; omega

private lemma liftSeq_hb [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ} {e : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges) (he_inj : Function.Injective e)
    (he_card : ∀ t : Fin T, #(e t) = r) (U : Fin T → Finset V)
    (hb : ∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
      (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
       else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
      #X = r + 1 → f ∈ X.powersetCard r →
      (∀ g ∈ X.powersetCard r, g ≠ f →
        if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
        else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
      ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t)
    (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    (τ : ℤ) (hτ_lo : -1 ≤ τ) (hτ_hi : τ ≤ (m * T + 3 * (r + 1) * (m - 1) : ℤ))
    (f X : Finset (NoelRanganathanLiftVertex r V m))
    (hf_not :
      let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
      let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
      let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
      if τ < 0 then f ∉ (Glift.eraseEdge el0).edges
      else f ∉ Glift.edges ∧ ∀ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), (ν.1 : ℤ) < τ → el ν ≠ f)
    (hXcard : #X = r + 2) (hfX : f ∈ X.powersetCard (r + 1))
    (hall : ∀ g ∈ X.powersetCard (r + 1), g ≠ f →
      let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
      let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
      let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
      if τ < 0 then g ∈ (Glift.eraseEdge el0).edges
      else g ∈ Glift.edges ∨ ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), (ν.1 : ℤ) < τ ∧ el ν = g) :
    let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
    let Ul := noelRanganathanLiftSeqClique (G₀.edge_card e₀ he₀) e he_card U hm
    ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), τ = ν.1 ∧ f = el ν ∧ X = Ul ν := by
  classical
  by_cases hdummy : ∃ (i : Fin (m - 1)) (c : Fin (2 * (r + 1))), .dummy i c ∈ X
  · obtain ⟨i, c, hc⟩ := hdummy
    exact liftSeq_hb_dummy he₀ he_notMem he_inj he_card U hr hm τ hτ_lo hτ_hi f X hf_not hXcard
      hfX hall hc
  · push Not at hdummy
    intro el Ul
    let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
    let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
    let P : Finset (NoelRanganathanLiftVertex r V m) → Prop := fun g ↦
      if τ < 0 then g ∈ (Glift.eraseEdge el0).edges
      else g ∈ Glift.edges ∨ ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), (ν.1 : ℤ) < τ ∧ el ν = g
    have hP_pool : ∀ {g}, P g → g ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm ∨
        ∃ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), el ν = g := by
      intro g hg
      dsimp [P, Glift] at hg
      split_ifs at hg with hτ0
      · exact .inl (noelRanganathanLiftOfWitness_edges G₀ e₀ e m hm ▸
          (mem_eraseEdge_edges_iff.mp hg).2)
      · rcases hg with hg0 | ⟨ν, _, rfl⟩
        · exact .inl (noelRanganathanLiftOfWitness_edges G₀ e₀ e m hm ▸ hg0)
        · exact .inr ⟨ν, rfl⟩
    have hex_apex : ∃ i : Fin m, .apex i ∈ X := by
      by_contra! hno_apex
      have hX_base : X ⊆ univ.image (noelRanganathanBaseEmb r V m) := by
        intro x hx
        cases x with
        | base v =>
          rw [← noelRanganathanBaseEmb_apply r V m v]
          exact mem_image_of_mem _ (mem_univ v)
        | apex i => exact absurd hx (hno_apex i)
        | dummy i c => exact absurd hx (hdummy i c)
      have hf_erase : f ∈ (Glift.eraseEdge el0).edges := by
        rw [mem_eraseEdge_edges_iff]
        refine ⟨fun hEq0 ↦ ?_, ?_⟩
        · have hapex0 : (NoelRanganathanLiftVertex.apex ⟨0, hm⟩ :
              NoelRanganathanLiftVertex r V m) ∈ X :=
            (mem_powersetCard.mp hfX).1
              (hEq0.symm ▸ mem_noelRanganathanApexEdge_iff.mpr (.inl rfl))
          exact hno_apex ⟨0, hm⟩ hapex0
        · rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
            dite_eq_left ⟨he₀, he_card⟩]
          exact mem_insert_of_mem (mem_union_left _ (mem_powersetCard.mpr
            ⟨(mem_powersetCard.mp hfX).1.trans hX_base, (mem_powersetCard.mp hfX).2⟩))
      dsimp [Glift, el0] at hf_not
      split_ifs at hf_not with hτ0
      · exact hf_not hf_erase
      · exact hf_not.1 (mem_eraseEdge_edges_iff.mp hf_erase).2
    obtain ⟨i, hiX⟩ := hex_apex
    have huniq_apex : ∀ j : Fin m, .apex j ∈ X → j = i := by
      intro j hjX
      by_contra hji
      obtain ⟨g, hgP, hsub⟩ := three_subset_exists_prop hr hXcard hall
        (insert_subset hjX (singleton_subset_iff.mpr hiX))
        (le_trans (card_insert_le _ _) (by simp))
      exact hji (mem_liftSeqPool_not_two_apex he₀ he_card hm (hP_pool hgP)
        (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _))))
    let U' : Finset V := (X.erase (.apex i)).preimage (noelRanganathanBaseEmb r V m)
      (noelRanganathanBaseEmb r V m).injective.injOn
    have hX_eq : noelRanganathanApexEdge r V m i U' = X := by
      ext x
      simp only [mem_noelRanganathanApexEdge_iff, U', mem_preimage, mem_erase,
        noelRanganathanBaseEmb_apply]
      constructor
      · rintro (rfl | ⟨v, ⟨_, hv⟩, rfl⟩)
        · exact hiX
        · exact hv
      · intro hxX
        cases x with
        | apex j => exact .inl (congrArg _ (huniq_apex j hxX))
        | dummy j c => exact absurd hxX (hdummy j c)
        | base v => exact .inr ⟨v, ⟨by simp, hxX⟩, rfl⟩
    have hU'card : #U' = r + 1 := by
      have hnot : (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∉
          U'.map (noelRanganathanBaseEmb r V m) := by simp [noelRanganathanBaseEmb_apply]
      have hc : #(noelRanganathanApexEdge r V m i U') = #U' + 1 := by
        rw [noelRanganathanApexEdge_def, card_insert_of_notMem hnot, card_map]
      rw [hX_eq, hXcard] at hc; omega
    have hf_has_apex :
        (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∈ f := by
      by_contra hf_no
      have hf_eq : f = U'.map (noelRanganathanBaseEmb r V m) := by
        refine eq_of_subset_of_card_le (fun x hxf ↦ ?_)
          (by rw [card_map, hU'card, (mem_powersetCard.mp hfX).2])
        have hxX := (mem_powersetCard.mp hfX).1 hxf
        rw [← hX_eq, mem_noelRanganathanApexEdge_iff] at hxX
        rcases hxX with hEq | ⟨v, hv, rfl⟩
        · exact absurd (hEq ▸ hxf) hf_no
        · rw [← noelRanganathanBaseEmb_apply r V m v]; exact mem_map_of_mem _ hv
      have hf_erase : f ∈ (Glift.eraseEdge el0).edges := by
        rw [mem_eraseEdge_edges_iff]
        refine ⟨fun hEq0 ↦ ?_, ?_⟩
        · have hapex0 : (NoelRanganathanLiftVertex.apex ⟨0, hm⟩ :
              NoelRanganathanLiftVertex r V m) ∈ f :=
            hEq0.symm ▸ mem_noelRanganathanApexEdge_iff.mpr (.inl rfl)
          rw [hf_eq, mem_map] at hapex0
          rcases hapex0 with ⟨(v : V), _, h⟩
          simp only [noelRanganathanBaseEmb_apply] at h; cases h
        · rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
            dite_eq_left ⟨he₀, he_card⟩, hf_eq]
          refine mem_insert_of_mem (mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
            rw [card_map, hU'card]⟩))
          rcases mem_map.mp hx with ⟨(v : V), _, rfl⟩
          exact mem_image_of_mem _ (mem_univ v)
      dsimp [Glift, el0] at hf_not
      split_ifs at hf_not with hτ0
      · exact hf_not hf_erase
      · exact hf_not.1 (mem_eraseEdge_edges_iff.mp hf_erase).2
    let f₀ : Finset V := (f.erase (.apex i)).preimage (noelRanganathanBaseEmb r V m)
      (noelRanganathanBaseEmb r V m).injective.injOn
    have hf_eq : noelRanganathanApexEdge r V m i f₀ = f := by
      ext x
      simp only [mem_noelRanganathanApexEdge_iff, f₀, mem_preimage, mem_erase,
        noelRanganathanBaseEmb_apply]
      constructor
      · rintro (rfl | ⟨v, ⟨_, hv⟩, rfl⟩)
        · exact hf_has_apex
        · exact hv
      · intro hxf
        have hxX := (mem_powersetCard.mp hfX).1 hxf
        rw [← hX_eq, mem_noelRanganathanApexEdge_iff] at hxX
        rcases hxX with rfl | ⟨v, _, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨v, ⟨by simp, hxf⟩, rfl⟩
    have hf₀U' : f₀ ∈ U'.powersetCard r := by
      refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩
      · have hbv : (NoelRanganathanLiftVertex.base v : NoelRanganathanLiftVertex r V m) ∈
            noelRanganathanApexEdge r V m i f₀ :=
          mem_noelRanganathanApexEdge_iff.mpr (.inr ⟨v, hv, rfl⟩)
        rw [hf_eq] at hbv
        have hxX := (mem_powersetCard.mp hfX).1 hbv
        rw [← hX_eq, mem_noelRanganathanApexEdge_iff] at hxX
        rcases hxX with h | ⟨w, hw, hwEq⟩
        · cases h
        · exact (NoelRanganathanLiftVertex.base.inj hwEq) ▸ hw
      · have hnot : (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∉
            f₀.map (noelRanganathanBaseEmb r V m) := by simp [noelRanganathanBaseEmb_apply]
        have hc : #(noelRanganathanApexEdge r V m i f₀) = #f₀ + 1 := by
          rw [noelRanganathanApexEdge_def, card_insert_of_notMem hnot, card_map]
        rw [hf_eq, (mem_powersetCard.mp hfX).2] at hc; omega
    let B := T + 3 * (r + 1)
    have hB : 0 < B := by omega
    let s : ℤ := if τ < (i.1 * B : ℤ) then -1
      else if τ < (i.1 * B + T : ℤ) then τ - (i.1 * B : ℤ) else (T : ℤ)
    have hs_lo : -1 ≤ s := by dsimp [s]; split_ifs <;> omega
    have hs_hi : s ≤ T := by dsimp [s]; split_ifs <;> omega
    have hf₀_not : if s < 0 then f₀ ∉ (G₀.eraseEdge e₀).edges
        else f₀ ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f₀ := by
      have hiff := mem_liftSeqPrefix_apex_iff he₀ he_notMem he_card hm τ i
        (mem_powersetCard.mp hf₀U').2
      dsimp only at hiff
      let s' : ℤ := if τ < (i.1 : ℤ) * ↑(T + 3 * (r + 1)) then -1
        else if τ < (i.1 : ℤ) * ↑(T + 3 * (r + 1)) + (T : ℤ) then
          τ - (i.1 : ℤ) * ↑(T + 3 * (r + 1)) else (T : ℤ)
      have hs_eq' : s = s' := rfl
      rw [hs_eq']
      dsimp only [s'] at hiff ⊢
      dsimp only [Glift, el0] at hf_not
      simp only [noelRanganathanLiftOfWitness_edges] at hf_not
      by_cases hs0 : (if τ < (i.1 : ℤ) * ↑(T + 3 * (r + 1)) then -1
          else if τ < (i.1 : ℤ) * ↑(T + 3 * (r + 1)) + (T : ℤ) then
            τ - (i.1 : ℤ) * ↑(T + 3 * (r + 1)) else (T : ℤ)) < 0
      · simp only [hs0, ↓reduceIte] at hiff ⊢
        rw [← hiff, hf_eq]
        split_ifs at hf_not ⊢ with hτ0
        · exact hf_not
        · rintro (h0 | ⟨ν, hντ, hνEq⟩)
          · exact hf_not.1 h0
          · exact hf_not.2 ν hντ hνEq
      · simp only [hs0, ↓reduceIte] at hiff ⊢
        have hmul_nonneg' : (0 : ℤ) ≤ ↑(i.1) * ↑(T + 3 * (r + 1)) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hτ_nonneg : ¬ (τ < 0) := by
          split_ifs at hs0 <;> omega
        simp only [hτ_nonneg, ↓reduceIte] at hf_not hiff
        rw [hf_eq] at hiff
        refine ⟨fun hG ↦ ?_, fun t hts hEq ↦ ?_⟩
        · rcases hiff.mpr (.inl hG) with h0 | ⟨ν, hντ, hνEq⟩
          · exact hf_not.1 h0
          · exact absurd hνEq (hf_not.2 ν hντ)
        · rcases hiff.mpr (.inr ⟨t, hts, hEq⟩) with h0 | ⟨ν, hντ, hνEq⟩
          · exact hf_not.1 h0
          · exact hf_not.2 ν hντ hνEq
    have hall₀ : ∀ g ∈ U'.powersetCard r, g ≠ f₀ →
        if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
        else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g := by
      intro g hgU' hgf₀
      have hiff := mem_liftSeqPrefix_apex_iff he₀ he_notMem he_card hm τ i
        (mem_powersetCard.mp hgU').2
      dsimp only at hiff ⊢
      rw [← hiff]
      have hsub_g : noelRanganathanApexEdge r V m i g ⊆ X := by
        rw [← hX_eq]
        intro x hx
        rcases mem_noelRanganathanApexEdge_iff.mp hx with rfl | ⟨v, hv, rfl⟩
        · exact mem_noelRanganathanApexEdge_iff.mpr (.inl rfl)
        · exact mem_noelRanganathanApexEdge_iff.mpr
            (.inr ⟨v, (mem_powersetCard.mp hgU').1 hv, rfl⟩)
      have hall' := hall (noelRanganathanApexEdge r V m i g)
        (mem_powersetCard.mpr
          ⟨hsub_g, card_noelRanganathanApexEdge i (mem_powersetCard.mp hgU').2⟩)
        (fun hEq ↦ hgf₀ (noelRanganathanApexEdge_inj (hEq.trans hf_eq.symm)).2)
      simpa only [noelRanganathanLiftOfWitness_edges] using hall'
    obtain ⟨t, hs_eq, hf₀_eq, hU'_eq⟩ := hb s hs_lo hs_hi f₀ U' hf₀_not hU'card hf₀U' hall₀
    have hτ_range : (i.1 * B : ℤ) ≤ τ ∧ τ < (i.1 * B + T : ℤ) ∧ τ - (i.1 * B : ℤ) = (t.1 : ℤ) := by
      dsimp [s] at hs_eq
      by_cases h1 : τ < (i.1 * B : ℤ)
      · simp only [h1, ↓reduceIte] at hs_eq; omega
      · by_cases h2 : τ < (i.1 * B + T : ℤ)
        · simp only [h1, h2, ↓reduceIte] at hs_eq; exact ⟨by omega, h2, hs_eq⟩
        · simp only [h1, h2, ↓reduceIte] at hs_eq; omega
    have hν_lt : i.1 * B + t.1 < m * T + 3 * (r + 1) * (m - 1) := by
      have h1 : i.1 * B ≤ (m - 1) * B := Nat.mul_le_mul_right B (by omega)
      have hT_eq : (m - 1) * B + T = m * T + 3 * (r + 1) * (m - 1) := by
        cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring
      omega
    let ν : Fin (m * T + 3 * (r + 1) * (m - 1)) := ⟨i.1 * B + t.1, hν_lt⟩
    have hν_div : ν.1 / B = i.1 := by
      dsimp [ν]
      rw [Nat.add_comm (i.1 * B) t.1, Nat.add_mul_div_right _ _ hB,
        Nat.div_eq_of_lt (by dsimp [B]; omega), Nat.zero_add]
    have hν_mod : ν.1 % B = t.1 := by
      dsimp [ν]
      rw [Nat.add_comm (i.1 * B) t.1, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by dsimp [B]; omega)]
    refine ⟨ν, by dsimp [ν]; omega, ?_, ?_⟩
    · dsimp only [el]
      have hrem : ν.1 % (T + 3 * (r + 1)) < T := by
        dsimp [B] at hν_mod; rw [hν_mod]; exact t.2
      rw [noelRanganathanLiftSeqEdge_of_mod_lt hrem (by dsimp [B] at hν_div; omega)]
      dsimp [B] at hν_div hν_mod
      have h1 : (⟨ν.1 / (T + 3 * (r + 1)), hν_div ▸ i.2⟩ : Fin m) = i := Fin.ext hν_div
      have h2 : (⟨ν.1 % (T + 3 * (r + 1)), hrem⟩ : Fin T) = t := Fin.ext hν_mod
      rw [h1, h2, ← hf₀_eq, hf_eq]
    · dsimp only [Ul]
      have hrem : ν.1 % (T + 3 * (r + 1)) < T := by
        dsimp [B] at hν_mod; rw [hν_mod]; exact t.2
      rw [noelRanganathanLiftSeqClique_of_mod_lt hrem (by dsimp [B] at hν_div; omega)]
      dsimp [B] at hν_div hν_mod
      have h1 : (⟨ν.1 / (T + 3 * (r + 1)), hν_div ▸ i.2⟩ : Fin m) = i := Fin.ext hν_div
      have h2 : (⟨ν.1 % (T + 3 * (r + 1)), hrem⟩ : Fin T) = t := Fin.ext hν_mod
      rw [h1, h2, ← hU'_eq, hX_eq]

private lemma liftOfWitness_isCivilised [Fintype V] {G₀ : UniformHypergraph r V}
    (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m) {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges)
    {T : ℕ} {e : Fin T → Finset V} {U : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges) (he_inj : Function.Injective e)
    (hU_card : ∀ t : Fin T, #(U t) = r + 1) (full : Bool)
    (ha : ∀ t : Fin T,
      Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
      e t ∈ (U t).powersetCard r ∧
      ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
        if full then f ∈ (G₀.eraseEdge e₀).edges
        else f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f)
    (hb : ∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
      (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
       else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
      #X = r + 1 → f ∈ X.powersetCard r →
      (∀ g ∈ X.powersetCard r, g ≠ f →
        if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
        else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
      ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) :
    let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
    Glift.bootstrapTime (complete (r + 1) (Fin (r + 2))) = m * T + 3 * (r + 1) * (m - 1) ∧
    (if full then Glift.IsCivilised else Glift.IsForwardCivilised) := by
  classical
  have he_card : ∀ t : Fin T, #(e t) = r := fun t ↦ (mem_powersetCard.mp (ha t).2.1).2
  have hel0 : noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀ ∈
      (noelRanganathanLiftOfWitness G₀ e₀ e m hm).edges := by
    rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
      dite_eq_left ⟨he₀, he_card⟩]
    exact mem_insert_self _ _
  have he_notMem' : ∀ ν : Fin (m * T + 3 * (r + 1) * (m - 1)),
      noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν ∉
        (noelRanganathanLiftOfWitness G₀ e₀ e m hm).edges := by
    rw [noelRanganathanLiftOfWitness_edges]
    exact noelRanganathanLiftSeqEdge_notMem he₀ he_notMem he_card hm
  have he_inj' := noelRanganathanLiftSeqEdge_injective (G₀.edge_card e₀ he₀)
    (fun t (hEq : e t = e₀) ↦ he_notMem t (hEq.symm ▸ he₀)) he_inj he_card hm
  have hU_card' : ∀ ν : Fin (m * T + 3 * (r + 1) * (m - 1)), #(noelRanganathanLiftSeqClique
      (G₀.edge_card e₀ he₀) e he_card U hm ν) = r + 2 := fun ν ↦ by
    have hb' := liftSeq_divBounds hm ν
    by_cases hrem : ν.1 % (T + 3 * (r + 1)) < T
    · rw [noelRanganathanLiftSeqClique_of_mod_lt hrem hb'.2.1, noelRanganathanApexEdge_def,
        card_insert_of_notMem, card_map, hU_card]
      simp [noelRanganathanBaseEmb_apply]
    · have hmod := Nat.mod_lt ν.1 hb'.1
      rw [noelRanganathanLiftSeqClique_of_not_mod_lt hrem (hb'.2.2 hrem) (by omega)]
      exact card_noelRanganathanGadgetWindow (G₀.edge_card e₀ he₀) he_card _ _
  cases full
  · simpa using isForwardCivilised_of_chain_criterion hel0 he_notMem' he_inj' hU_card'
      (fun ν ↦ by simpa using noelRanganathanLiftSeq_ha_gen he₀ he_card hU_card false ha hm ν)
      (fun s hs1 hs2 f X hf1 hX hf2 hall ↦ by
        simpa using liftSeq_hb he₀ he_notMem he_inj he_card U hb hr hm s hs1
          (by exact_mod_cast hs2) f X hf1 hX hf2 hall)
  · simpa using isCivilised_of_chain_criterion hel0 he_notMem' he_inj' hU_card'
      (fun ν ↦ by simpa using noelRanganathanLiftSeq_ha_gen he₀ he_card hU_card true ha hm ν)
      (fun s hs1 hs2 f X hf1 hX hf2 hall ↦ by
        simpa using liftSeq_hb he₀ he_notMem he_inj he_card U hb hr hm s hs1
          (by exact_mod_cast hs2) f X hf1 hX hf2 hall)

/-- **Noel–Ranganathan dimension lifting (forward civilised and exact running time)**:
if `3 ≤ r`, `1 ≤ m`, and `G₀` is forward `K_{r+1}^{(r)}`-civilised, then `noelRanganathanLift G₀ m`
is forward `K_{r+2}^{(r+1)}`-civilised with exact running time
`m * G₀.bootstrapTime (complete r (Fin (r + 1))) + 3 * (r + 1) * (m - 1)`. -/
theorem noelRanganathanLift_isForwardCivilised [Fintype V] {G₀ : UniformHypergraph r V}
    (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m) (hG₀ : G₀.IsForwardCivilised) :
    (noelRanganathanLift G₀ m).bootstrapTime (complete (r + 1) (Fin (r + 2))) =
      m * G₀.bootstrapTime (complete r (Fin (r + 1))) + 3 * (r + 1) * (m - 1) ∧
    (noelRanganathanLift G₀ m).IsForwardCivilised := by
  by_cases hc : G₀.IsCivilised
  · have hcm : G₀.IsCivilised ∧ 1 ≤ m := ⟨hc, hm⟩
    obtain ⟨he₀, he_notMem, he_inj, hU_card, ha_plus, hb⟩ := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hcm.1.exists_chain_witness))
    have hlift : noelRanganathanLift G₀ m =
        noelRanganathanLiftOfWitness G₀ (Classical.choose hcm.1.exists_chain_witness)
          (Classical.choose (Classical.choose_spec hcm.1.exists_chain_witness)) m hm := by
      ext f
      simp only [noelRanganathanLift_def, dite_eq_left hcm, noelRanganathanLiftOfWitness_edges]
    rw [hlift]
    simpa using liftOfWitness_isCivilised hr hm he₀ he_notMem he_inj hU_card false
      (fun t ↦ ⟨(ha_plus t).1, (ha_plus t).2.1, fun f hf h1 h2 ↦
        .inl (mem_eraseEdge_edges_iff.mp ((ha_plus t).2.2 f hf h1 h2)).2⟩) hb
  · have hfm : G₀.IsForwardCivilised ∧ 1 ≤ m := ⟨hG₀, hm⟩
    have hnot : ¬ (G₀.IsCivilised ∧ 1 ≤ m) := fun h ↦ hc h.1
    obtain ⟨he₀, he_notMem, he_inj, hU_card, ha, hb⟩ := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hfm.1.exists_chain_witness))
    have hlift : noelRanganathanLift G₀ m =
        noelRanganathanLiftOfWitness G₀ (Classical.choose hfm.1.exists_chain_witness)
          (Classical.choose (Classical.choose_spec hfm.1.exists_chain_witness)) m hm := by
      ext f
      simp only [noelRanganathanLift_def, dite_eq_right hnot, dite_eq_left hfm,
        noelRanganathanLiftOfWitness_edges]
    rw [hlift]
    simpa using liftOfWitness_isCivilised hr hm he₀ he_notMem he_inj hU_card false ha hb

/-- **Noel–Ranganathan dimension lifting (exact running time)**: if `3 ≤ r`, `1 ≤ m`, and `G₀` is
forward `K_{r+1}^{(r)}`-civilised, then
`(noelRanganathanLift G₀ m).bootstrapTime (complete (r + 1) (Fin (r + 2))) =
m * G₀.bootstrapTime (complete r (Fin (r + 1))) + 3 * (r + 1) * (m - 1)`. -/
theorem noelRanganathanLift_bootstrapTime [Fintype V] {G₀ : UniformHypergraph r V}
    (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m) (hG₀ : G₀.IsForwardCivilised) :
    (noelRanganathanLift G₀ m).bootstrapTime (complete (r + 1) (Fin (r + 2))) =
      m * G₀.bootstrapTime (complete r (Fin (r + 1))) + 3 * (r + 1) * (m - 1) :=
  (noelRanganathanLift_isForwardCivilised hr hm hG₀).1

/-- **Noel–Ranganathan dimension lifting (full civilised)**: if `3 ≤ r`, `1 ≤ m`, and `G₀` is
`K_{r+1}^{(r)}`-civilised, then `noelRanganathanLift G₀ m` is `K_{r+2}^{(r+1)}`-civilised. -/
theorem noelRanganathanLift_isCivilised [Fintype V] {G₀ : UniformHypergraph r V}
    (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m) (hG₀ : G₀.IsCivilised) :
    (noelRanganathanLift G₀ m).IsCivilised := by
  have hcm : G₀.IsCivilised ∧ 1 ≤ m := ⟨hG₀, hm⟩
  obtain ⟨he₀, he_notMem, he_inj, hU_card, ha_plus, hb⟩ := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hcm.1.exists_chain_witness))
  have hlift : noelRanganathanLift G₀ m =
      noelRanganathanLiftOfWitness G₀ (Classical.choose hcm.1.exists_chain_witness)
        (Classical.choose (Classical.choose_spec hcm.1.exists_chain_witness)) m hm := by
    ext f
    simp only [noelRanganathanLift_def, dite_eq_left hcm, noelRanganathanLiftOfWitness_edges]
  rw [hlift]
  simpa using (liftOfWitness_isCivilised hr hm he₀ he_notMem he_inj hU_card true ha_plus hb).2

end NoelRanganathanLift

end TauCeti.UniformHypergraph
