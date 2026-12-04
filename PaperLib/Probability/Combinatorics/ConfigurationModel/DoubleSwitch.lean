module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.SwitchingRatios

/-!
# Configuration Model: Stage 2 Double-Edge Switching Ratios

This module proves the Stage 2 (`p → p - 1`, `t = 0`) two-sided switching inequalities connecting
`SimpleGraph.pairingClass d l p 0` and `SimpleGraph.pairingClass d l (p - 1) 0` via two commuting
2-switches (`SimpleGraph.switchPairing`):

1. **Upper bound (`card_pairingClass_multi_mul_le`)**: for `1 ≤ p` and `1 ≤ Δ`,
   `#(C(l, p, 0)) * (4 * p * (L - (2 * l + 4 * p + 10 * Δ ^ 2)) ^ 2) ≤`
   `#(C(l, p - 1, 0)) * (degFactorialTwo d) ^ 2`.
2. **Lower bound (`card_pairingClass_multi_mul_ge`)**: for `1 ≤ p`,
   reverse-switching two non-loop, non-double same-vertex pairs `(a₁, a₂)` at `u` and `(b₁, b₂)` at
   `v` with `u ≠ v`, `edgeMult σ' u v = 0`, and `{σ' a₁, σ' a₂}` vertex-disjoint from
   `{σ' b₁, σ' b₂}` maps injectively into the six classes `C(l, p, 0)`, `C(l, p + 1, 0)`,
   `C(l, p + 2, 0)`, `C(l, p, 1)`, `C(l, p + 1, 1)`, and `C(l, p, 2)` depending on the initial
   multiplicities `m₁, m₂ ∈ {0, 1, 2}` of `{x₁, y₁}` and `{x₂, y₂}`.

## Main declarations

- `SimpleGraph.card_pairingClass_multi_mul_le`
- `SimpleGraph.card_pairingClass_multi_mul_ge`
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset Nat

section PairInd

variable {V : Type*} [DecidableEq V]

/-- Indicator `1` when `{w₁, w₂} = {a, b}` as ordered/swapped pairs, `0` otherwise. -/
private def pairInd (a b w₁ w₂ : V) : ℕ :=
  if (w₁ = a ∧ w₂ = b) ∨ (w₁ = b ∧ w₂ = a) then 1 else 0

private lemma ite_pair_add_eq {a b : V} (hab : a ≠ b) (w₁ w₂ : V) :
    (if a = w₁ ∧ b = w₂ then 1 else 0) + (if b = w₁ ∧ a = w₂ then 1 else 0) =
      pairInd a b w₁ w₂ := by
  unfold pairInd
  by_cases h1 : w₁ = a ∧ w₂ = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp [hab, hab.symm]
  · by_cases h2 : w₁ = b ∧ w₂ = a
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hab, hab.symm]
    · have h1' : ¬ (a = w₁ ∧ b = w₂) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬ (b = w₁ ∧ a = w₂) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
      simp [h1, h2, h1', h2']

private lemma pairInd_self (a b : V) : pairInd a b a b = 1 := by
  simp [pairInd]

private lemma pairInd_self_symm (a b : V) : pairInd a b b a = 1 := by
  simp [pairInd]

private lemma pairInd_eq_zero_of_ne {a b w₁ w₂ : V}
    (h1 : w₁ ≠ a ∨ w₂ ≠ b) (h2 : w₁ ≠ b ∨ w₂ ≠ a) : pairInd a b w₁ w₂ = 0 := by
  unfold pairInd
  rw [ite_eq_right]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)

end PairInd

section Stage2DoubleSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `excessMultiCount σ = 0`, every distinct vertex pair has `edgeMult σ u v ≤ 2`. -/
private lemma edgeMult_le_two_of_excess_zero {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) (ht : excessMultiCount σ = 0) {u v : V} (huv : u ≠ v) :
    edgeMult σ u v ≤ 2 := by
  have h2t := two_mul_excessMultiCount hσ
  by_contra hgt
  have hpos : 0 < orderedExcessMultiCount σ := by
    rw [orderedExcessMultiCount_def]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
    exact Nat.sub_pos_of_lt (Nat.lt_of_not_ge hgt)
  omega

/-- Number of ordered pairs `(a₁, a₂)` of distinct half-edges at the same vertex whose partners
share a common vertex distinct from `a₁.1` with multiplicity `2`. When `excessMultiCount σ = 0`,
every multi-pair has multiplicity exactly `2`, so the count is `4 * multiPairCount σ`. -/
private lemma card_orderedDoubleEdges {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) (ht : excessMultiCount σ = 0) :
    #(Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ q.1).1 = (σ q.2).1 ∧ (σ q.1).1 ≠ q.1.1) =
    4 * multiPairCount σ := by
  have h2m := two_mul_multiPairCount hσ
  let S := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
    q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ q.1).1 = (σ q.2).1 ∧ (σ q.1).1 ≠ q.1.1
  let M := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2
  have hmaps : Set.MapsTo (fun q : HalfEdge d × HalfEdge d ↦ (q.1.1, (σ q.1).1))
      (S : Set (HalfEdge d × HalfEdge d)) (M : Set (V × V)) := by
    intro q hq
    simp only [S, M, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨hq.2.2.2.symm, ?_⟩
    rw [edgeMult_eq_card_halfEdge]
    exact Finset.one_lt_card.mpr ⟨q.1, by simp, q.2, by simp [hq.1.symm, hq.2.2.1.symm], hq.2.1⟩
  have hfib : ∀ p ∈ M, #(S.filter fun q ↦ (q.1.1, (σ q.1).1) = p) = 2 := by
    intro ⟨u, v⟩ hp
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have heq2 : edgeMult σ u v = 2 :=
      le_antisymm (edgeMult_le_two_of_excess_zero hσ ht hp.1) hp.2
    let E := Finset.univ.filter fun e : HalfEdge d ↦ e.1 = u ∧ (σ e).1 = v
    have hEcard : #E = 2 := by rw [← edgeMult_eq_card_halfEdge]; exact heq2
    have hbij : #(S.filter fun q ↦ (q.1.1, (σ q.1).1) = (u, v)) = #(E.offDiag) := by
      refine Finset.card_bij (fun q _ ↦ q)
        (fun q hq ↦ by
          simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.mem_offDiag] at hq ⊢
          exact ⟨⟨hq.2.1, hq.2.2⟩, ⟨hq.1.1.symm.trans hq.2.1, hq.1.2.2.1.symm.trans hq.2.2⟩,
            hq.1.2.1⟩)
        (fun _ _ _ _ h ↦ h)
        (fun q hq ↦ ⟨q, by
          simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.mem_offDiag] at hq ⊢
          exact ⟨⟨hq.1.1.trans hq.2.1.1.symm, hq.2.2, hq.1.2.trans hq.2.1.2.symm,
            hq.1.2.symm ▸ hq.1.1.symm ▸ hp.1.symm⟩, hq.1.1, hq.1.2⟩, rfl⟩)
    rw [hbij, Finset.offDiag_card, hEcard]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul]
  have hM : #M = orderedMultiPairCount σ := rfl
  omega

/-- For any pairing `σ`, the number of half-edges lying in a non-loop bundle of multiplicity `≥ 3`
is at most `6 * excessMultiCount σ`. -/
private lemma card_halfEdge_excess_le {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) :
    #(Finset.univ.filter fun e : HalfEdge d ↦ (σ e).1 ≠ e.1 ∧ 3 ≤ edgeMult σ e.1 (σ e).1) ≤
      6 * excessMultiCount σ := by
  let S := Finset.univ.filter fun e : HalfEdge d ↦ (σ e).1 ≠ e.1 ∧ 3 ≤ edgeMult σ e.1 (σ e).1
  let P := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  have hmaps : Set.MapsTo (fun e : HalfEdge d ↦ (e.1, (σ e).1)) (S : Set (HalfEdge d))
      (P : Set (V × V)) := fun e he ↦ by
    simp only [S, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1.symm
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hle : ∑ p ∈ P, #(S.filter fun e ↦ (e.1, (σ e).1) = p) ≤
      ∑ p ∈ P, 3 * (edgeMult σ p.1 p.2 - 2) := by
    refine Finset.sum_le_sum fun ⟨u, v⟩ _ ↦ ?_
    change #(S.filter fun e ↦ (e.1, (σ e).1) = (u, v)) ≤ 3 * (edgeMult σ u v - 2)
    by_cases h3 : 3 ≤ edgeMult σ u v
    · have hsub : (S.filter fun e ↦ (e.1, (σ e).1) = (u, v)) ⊆
          (Finset.univ.filter fun e : HalfEdge d ↦ e.1 = u ∧ (σ e).1 = v) := fun e he ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at he ⊢
        exact he.2
      have hcard := (Finset.card_le_card hsub).trans (edgeMult_eq_card_halfEdge σ u v).symm.le
      omega
    · have hemp : (S.filter fun e ↦ (e.1, (σ e).1) = (u, v)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at he
        rcases he with ⟨⟨_, hge3⟩, rfl, rfl⟩
        exact h3 hge3
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  have hsum : ∑ p ∈ P, 3 * (edgeMult σ p.1 p.2 - 2) = 3 * orderedExcessMultiCount σ := by
    rw [← Finset.mul_sum, orderedExcessMultiCount_def]
  have h2t := two_mul_excessMultiCount hσ
  omega

/-- For any permutation `σ` and fixed vertex `w`, the number of half-edges whose endpoint or
partner's endpoint is `w` is at most `2 * Δ`. -/
private lemma card_halfEdge_endpoints_eq_le {d : V → ℕ} (σ : Equiv.Perm (HalfEdge d)) (w : V) :
    #(Finset.univ.filter fun e : HalfEdge d ↦ e.1 = w ∨ (σ e).1 = w) ≤ 2 * Finset.univ.sup d := by
  have hsub : (Finset.univ.filter fun e : HalfEdge d ↦ e.1 = w ∨ (σ e).1 = w) ⊆
      (Finset.univ.filter fun e : HalfEdge d ↦ e.1 = w) ∪
      (Finset.univ.filter fun e : HalfEdge d ↦ (σ e).1 = w) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    exact he
  have h1 : #(Finset.univ.filter fun e : HalfEdge d ↦ e.1 = w) ≤ Finset.univ.sup d :=
    (card_halfEdge_fst_eq w).le.trans (Finset.le_sup (Finset.mem_univ w))
  have h2 : #(Finset.univ.filter fun e : HalfEdge d ↦ (σ e).1 = w) ≤ Finset.univ.sup d := by
    rw [card_halfEdge_partner σ (fun e ↦ e.1 = w)]
    exact h1
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

omit [Fintype V] in
private lemma edgeMult_switchPairing_pairInd {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) {a b x y : HalfEdge d}
    (hab : σ a = b) (hxy : σ x = y) (hab_v : a.1 ≠ b.1) (hxy_v : x.1 ≠ y.1)
    (hax_v : a.1 ≠ x.1) (hby_v : b.1 ≠ y.1)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (w₁ w₂ : V) :
    edgeMult (switchPairing σ b x) w₁ w₂ + pairInd a.1 b.1 w₁ w₂ + pairInd x.1 y.1 w₁ w₂ =
      edgeMult σ w₁ w₂ + pairInd a.1 x.1 w₁ w₂ + pairInd b.1 y.1 w₁ w₂ := by
  have heq := edgeMult_switchPairing_eq_add_sub hσ hab hxy hax hay hbx hby w₁ w₂
  have h1 := ite_pair_add_eq hab_v w₁ w₂
  have h2 := ite_pair_add_eq hxy_v w₁ w₂
  have h3 := ite_pair_add_eq hax_v w₁ w₂
  have h4 := ite_pair_add_eq hby_v w₁ w₂
  omega

omit [Fintype V] in
/-- Exact multiplicity formula for a non-colliding 2-switch `(a, b), (x, y) ↦ (a, x), (b, y)`. -/
private lemma edgeMult_switchPairing_clean_eq {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) {a b x y : HalfEdge d}
    (hab : σ a = b) (hxy : σ x = y) (hab_v : a.1 ≠ b.1) (hxy_v : x.1 ≠ y.1)
    (hax_v : a.1 ≠ x.1) (hay_v : a.1 ≠ y.1) (hbx_v : b.1 ≠ x.1) (hby_v : b.1 ≠ y.1)
    (hm_xy : edgeMult σ x.1 y.1 = 1) (hm_ax : edgeMult σ a.1 x.1 = 0)
    (hm_by : edgeMult σ b.1 y.1 = 0) (w₁ w₂ : V) :
    edgeMult (switchPairing σ b x) w₁ w₂ =
      if (w₁ = a.1 ∧ w₂ = b.1) ∨ (w₁ = b.1 ∧ w₂ = a.1) then edgeMult σ w₁ w₂ - 1
      else if (w₁ = x.1 ∧ w₂ = y.1) ∨ (w₁ = y.1 ∧ w₂ = x.1) then 0
      else if (w₁ = a.1 ∧ w₂ = x.1) ∨ (w₁ = x.1 ∧ w₂ = a.1) then 1
      else if (w₁ = b.1 ∧ w₂ = y.1) ∨ (w₁ = y.1 ∧ w₂ = b.1) then 1
      else edgeMult σ w₁ w₂ := by
  have heq := edgeMult_switchPairing_pairInd hσ hab hxy hab_v hxy_v hax_v hby_v
    (fun h ↦ hax_v (congrArg Sigma.fst h)) (fun h ↦ hay_v (congrArg Sigma.fst h))
    (fun h ↦ hbx_v (congrArg Sigma.fst h)) (fun h ↦ hby_v (congrArg Sigma.fst h)) w₁ w₂
  have hm_yx : edgeMult σ y.1 x.1 = 1 := (edgeMult_comm hσ y.1 x.1).trans hm_xy
  have hm_xa : edgeMult σ x.1 a.1 = 0 := (edgeMult_comm hσ x.1 a.1).trans hm_ax
  have hm_yb : edgeMult σ y.1 b.1 = 0 := (edgeMult_comm hσ y.1 b.1).trans hm_by
  split_ifs with c1 c2 c3 c4
  · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pairInd_self, pairInd_eq_zero_of_ne (.inl hax_v) (.inl hay_v),
        pairInd_eq_zero_of_ne (.inr hbx_v) (.inl hax_v),
        pairInd_eq_zero_of_ne (.inl hab_v) (.inl hay_v)] at heq; omega
    · rw [pairInd_self_symm, pairInd_eq_zero_of_ne (.inl hbx_v) (.inl hby_v),
        pairInd_eq_zero_of_ne (.inl hab_v.symm) (.inl hbx_v),
        pairInd_eq_zero_of_ne (.inr hay_v) (.inl hby_v)] at heq; omega
  · rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pairInd_self, pairInd_eq_zero_of_ne (.inl hax_v.symm) (.inl hbx_v.symm),
        pairInd_eq_zero_of_ne (.inl hax_v.symm) (.inr hay_v.symm),
        pairInd_eq_zero_of_ne (.inl hbx_v.symm) (.inl hxy_v)] at heq; omega
    · rw [pairInd_self_symm, pairInd_eq_zero_of_ne (.inl hay_v.symm) (.inl hby_v.symm),
        pairInd_eq_zero_of_ne (.inl hay_v.symm) (.inl hxy_v.symm),
        pairInd_eq_zero_of_ne (.inl hby_v.symm) (.inr hbx_v.symm)] at heq; omega
  · rcases c3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pairInd_self, pairInd_eq_zero_of_ne (.inr hbx_v.symm) (.inl hab_v),
        pairInd_eq_zero_of_ne (.inl hax_v) (.inl hay_v),
        pairInd_eq_zero_of_ne (.inl hab_v) (.inl hay_v)] at heq; omega
    · rw [pairInd_self_symm, pairInd_eq_zero_of_ne (.inl hax_v.symm) (.inl hbx_v.symm),
        pairInd_eq_zero_of_ne (.inr hay_v) (.inl hxy_v),
        pairInd_eq_zero_of_ne (.inl hbx_v.symm) (.inl hxy_v)] at heq; omega
  · rcases c4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pairInd_self, pairInd_eq_zero_of_ne (.inl hab_v.symm) (.inr hay_v.symm),
        pairInd_eq_zero_of_ne (.inl hbx_v) (.inl hby_v),
        pairInd_eq_zero_of_ne (.inl hab_v.symm) (.inl hbx_v)] at heq; omega
    · rw [pairInd_self_symm, pairInd_eq_zero_of_ne (.inl hay_v.symm) (.inl hby_v.symm),
        pairInd_eq_zero_of_ne (.inl hxy_v.symm) (.inr hbx_v),
        pairInd_eq_zero_of_ne (.inl hay_v.symm) (.inl hxy_v.symm)] at heq; omega
  · unfold pairInd at heq
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4] at heq
    omega

/-- **Stage 2 switching upper bound (`p → p - 1`, `t = 0`)**: for `1 ≤ p` and `1 ≤ Δ`,
`#(C(l, p, 0)) * (4 * p * (L - (2 * l + 4 * p + 10 * Δ ^ 2)) ^ 2) ≤ #(C(l, p - 1, 0)) * L₂ ^ 2`. -/
theorem card_pairingClass_multi_mul_le (d : V → ℕ) (l p : ℕ) (hp : 1 ≤ p)
    (hΔ : 1 ≤ Finset.univ.sup d) :
    #(pairingClass d l p 0) *
        (4 * p * (∑ w : V, d w - (2 * l + 4 * p + 10 * (Finset.univ.sup d) ^ 2)) ^ 2) ≤
      #(pairingClass d l (p - 1) 0) * (degFactorialTwo d) ^ 2 := by
  set L := ∑ w : V, d w
  set Δ := Finset.univ.sup d
  let C₁ := pairingClass d l p 0
  let C₀ := pairingClass d l (p - 1) 0
  let Same := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2
  let Fwd (σ : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun r : (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
      let a₁ := r.1.1
      let a₂ := r.1.2
      let x₁ := r.2.1
      let x₂ := r.2.2
      a₁.1 = a₂.1 ∧ a₁ ≠ a₂ ∧ (σ a₁).1 = (σ a₂).1 ∧ (σ a₁).1 ≠ a₁.1 ∧
      IsCleanPartner σ a₁.1 (σ a₁).1 x₁ ∧ IsCleanPartner σ a₁.1 (σ a₁).1 x₂ ∧
      x₂.1 ≠ x₁.1 ∧ x₂.1 ≠ (σ x₁).1 ∧ (σ x₂).1 ≠ x₁.1 ∧ (σ x₂).1 ≠ (σ x₁).1
  let A := C₁.sigma Fwd
  let B := C₀ ×ˢ (Same ×ˢ Same)
  have hAB : #A ≤ #B := by
    refine Finset.card_le_card_of_injOn
      (fun s ↦ (switchPairing (switchPairing s.1 (s.1 s.2.1.1) s.2.2.1) (s.1 s.2.1.2) s.2.2.2,
        ((s.2.1.1, s.2.1.2), (s.1 s.2.1.1, s.1 s.2.1.2)))) ?_ ?_
    · intro ⟨σ, ⟨a₁, a₂⟩, ⟨x₁, x₂⟩⟩ hs
      simp only [A, C₁, Fwd, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨⟨hσ, hlc, hpc, htc⟩, ha_v, ha_ne, hb_v, huv, hc1, hc2,
        hx21, hx2y1, hy2x1, hy2y1⟩
      set b₁ := σ a₁
      set b₂ := σ a₂
      set y₁ := σ x₁
      set y₂ := σ x₂
      set u := a₁.1
      set v := b₁.1
      set σ₁ := switchPairing σ b₁ x₁
      set σ' := switchPairing σ₁ b₂ x₂
      have hσ₁ : IsPairing σ₁ := isPairing_switchPairing hσ b₁ x₁
      have hσ' : IsPairing σ' := isPairing_switchPairing hσ₁ b₂ x₂
      have huv_ne : u ≠ v := huv.symm
      have hm_uv : edgeMult σ u v = 2 := by
        have hge2 : 2 ≤ edgeMult σ u v := by
          rw [edgeMult_eq_card_halfEdge]
          exact Finset.one_lt_card.mpr ⟨a₁, by simp [u, v, b₁], a₂,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_v.symm, hb_v.symm⟩, ha_ne⟩
        exact le_antisymm (edgeMult_le_two_of_excess_zero hσ htc huv_ne) hge2
      have hxy1 : x₁.1 ≠ y₁.1 := hc1.1
      have hm_xy1 : edgeMult σ x₁.1 y₁.1 = 1 := hc1.2.1
      have hx1u : x₁.1 ≠ u := hc1.2.2.1
      have hx1v : x₁.1 ≠ v := hc1.2.2.2.1
      have hy1u : y₁.1 ≠ u := hc1.2.2.2.2.1
      have hy1v : y₁.1 ≠ v := hc1.2.2.2.2.2.1
      have hux1 : edgeMult σ u x₁.1 = 0 := hc1.2.2.2.2.2.2.1
      have hvy1 : edgeMult σ v y₁.1 = 0 := hc1.2.2.2.2.2.2.2
      have hxy2 : x₂.1 ≠ y₂.1 := hc2.1
      have hm_xy2 : edgeMult σ x₂.1 y₂.1 = 1 := hc2.2.1
      have hx2u : x₂.1 ≠ u := hc2.2.2.1
      have hx2v : x₂.1 ≠ v := hc2.2.2.2.1
      have hy2u : y₂.1 ≠ u := hc2.2.2.2.2.1
      have hy2v : y₂.1 ≠ v := hc2.2.2.2.2.2.1
      have hux2 : edgeMult σ u x₂.1 = 0 := hc2.2.2.2.2.2.2.1
      have hvy2 : edgeMult σ v y₂.1 = 0 := hc2.2.2.2.2.2.2.2
      have hb_ne : b₁ ≠ b₂ := fun h ↦ ha_ne (σ.injective h)
      have ha1x1 : a₁ ≠ x₁ := fun h ↦ hx1u (congrArg Sigma.fst h.symm)
      have ha1y1 : a₁ ≠ y₁ := fun h ↦ hy1u (congrArg Sigma.fst h.symm)
      have hb1x1 : b₁ ≠ x₁ := fun h ↦ hx1v (congrArg Sigma.fst h.symm)
      have hb1y1 : b₁ ≠ y₁ := fun h ↦ hy1v (congrArg Sigma.fst h.symm)
      have hσ₁_a2 : σ₁ a₂ = b₂ :=
        switchPairing_apply_other hσ rfl rfl ha_ne.symm
          (fun h ↦ huv (ha_v.trans (congrArg Sigma.fst h)).symm)
          (fun h ↦ hx1u (ha_v.trans (congrArg Sigma.fst h)).symm)
          (fun h ↦ hy1u (ha_v.trans (congrArg Sigma.fst h)).symm)
      have hσ₁_x2 : σ₁ x₂ = y₂ :=
        switchPairing_apply_other hσ rfl rfl (fun h ↦ hx2u (congrArg Sigma.fst h))
          (fun h ↦ hx2v (congrArg Sigma.fst h)) (fun h ↦ hx21 (congrArg Sigma.fst h))
          (fun h ↦ hx2y1 (congrArg Sigma.fst h))
      have ha2x2 : a₂ ≠ x₂ := fun h ↦ hx2u (ha_v.trans (congrArg Sigma.fst h)).symm
      have ha2y2 : a₂ ≠ y₂ := fun h ↦ hy2u (ha_v.trans (congrArg Sigma.fst h)).symm
      have hb2x2 : b₂ ≠ x₂ := fun h ↦ hx2v (hb_v.trans (congrArg Sigma.fst h)).symm
      have hb2y2 : b₂ ≠ y₂ := fun h ↦ hy2v (hb_v.trans (congrArg Sigma.fst h)).symm
      have hloop₁ : loopCount σ₁ = l := by
        have hlh : loopHalfEdgeCount σ₁ + (if u = v then 2 else 0) +
            (if x₁.1 = y₁.1 then 2 else 0) =
            loopHalfEdgeCount σ + (if u = x₁.1 then 2 else 0) +
            (if v = y₁.1 then 2 else 0) :=
          loopHalfEdgeCount_switchPairing hσ rfl rfl ha1x1 ha1y1 hb1x1 hb1y1
        have h2l := two_mul_loopCount hσ
        have h2l₁ := two_mul_loopCount hσ₁
        simp only [huv_ne, hxy1, hx1u.symm, hy1v.symm, ↓reduceIte] at hlh
        omega
      have hloop' : loopCount σ' = l := by
        have hlh : loopHalfEdgeCount σ' + (if a₂.1 = b₂.1 then 2 else 0) +
            (if x₂.1 = y₂.1 then 2 else 0) =
            loopHalfEdgeCount σ₁ + (if a₂.1 = x₂.1 then 2 else 0) +
            (if b₂.1 = y₂.1 then 2 else 0) :=
          loopHalfEdgeCount_switchPairing hσ₁ hσ₁_a2 hσ₁_x2 ha2x2 ha2y2 hb2x2 hb2y2
        have h2l₁ := two_mul_loopCount hσ₁
        have h2l' := two_mul_loopCount hσ'
        rw [← ha_v, ← hb_v] at hlh
        simp only [huv_ne, hxy2, hx2u.symm, hy2v.symm, ↓reduceIte] at hlh
        omega
      have hm₁ : ∀ w₁ w₂ : V, edgeMult σ₁ w₁ w₂ =
          if (w₁ = u ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = u) then 1
          else if (w₁ = x₁.1 ∧ w₂ = y₁.1) ∨ (w₁ = y₁.1 ∧ w₂ = x₁.1) then 0
          else if (w₁ = u ∧ w₂ = x₁.1) ∨ (w₁ = x₁.1 ∧ w₂ = u) then 1
          else if (w₁ = v ∧ w₂ = y₁.1) ∨ (w₁ = y₁.1 ∧ w₂ = v) then 1
          else edgeMult σ w₁ w₂ := fun w₁ w₂ ↦ by
        have hc := edgeMult_switchPairing_clean_eq hσ rfl rfl huv_ne hxy1 hx1u.symm hy1u.symm
          hx1v.symm hy1v.symm hm_xy1 hux1 hvy1 w₁ w₂
        change edgeMult σ₁ w₁ w₂ = _ at hc
        rw [hc]
        split_ifs with h1
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hm_uv]
          · rw [edgeMult_comm hσ v u, hm_uv]
        · rfl
        · rfl
        · rfl
        · rfl
      have hux2_1 : edgeMult σ₁ u x₂.1 = 0 := by
        rw [hm₁ u x₂.1]
        simp only [hx2v, hx1u.symm, hy1u.symm, hx21, huv_ne, false_and, and_false, or_self,
          ↓reduceIte, hux2]
      have hvy2_1 : edgeMult σ₁ v y₂.1 = 0 := by
        rw [hm₁ v y₂.1]
        simp only [hy2u, hy2v, hx1v.symm, hy1v.symm, hy2x1, hy2y1, huv, and_false,
          or_self, ↓reduceIte, hvy2]
      have hm_xy2_1 : edgeMult σ₁ x₂.1 y₂.1 = 1 := by
        rw [hm₁ x₂.1 y₂.1]
        simp only [hx2u, hx2v, hx21, hx2y1, hy2u, hy2v, hy2x1, hy2y1, and_false,
          or_self, ↓reduceIte, hm_xy2]
      have hm' : ∀ w₁ w₂ : V, edgeMult σ' w₁ w₂ =
          if (w₁ = u ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = u) then 0
          else if (w₁ = x₂.1 ∧ w₂ = y₂.1) ∨ (w₁ = y₂.1 ∧ w₂ = x₂.1) then 0
          else if (w₁ = u ∧ w₂ = x₂.1) ∨ (w₁ = x₂.1 ∧ w₂ = u) then 1
          else if (w₁ = v ∧ w₂ = y₂.1) ∨ (w₁ = y₂.1 ∧ w₂ = v) then 1
          else edgeMult σ₁ w₁ w₂ := fun w₁ w₂ ↦ by
        have hc := edgeMult_switchPairing_clean_eq hσ₁ hσ₁_a2 hσ₁_x2
          (by rw [← ha_v, ← hb_v]; exact huv_ne) hxy2
          (by rw [← ha_v]; exact hx2u.symm) (by rw [← ha_v]; exact hy2u.symm)
          (by rw [← hb_v]; exact hx2v.symm) (by rw [← hb_v]; exact hy2v.symm)
          hm_xy2_1 (by rw [← ha_v]; exact hux2_1) (by rw [← hb_v]; exact hvy2_1) w₁ w₂
        change edgeMult σ' w₁ w₂ = _ at hc
        rw [← ha_v, ← hb_v] at hc
        rw [hc]
        split_ifs with h1
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have : edgeMult σ₁ u v = 1 := by rw [hm₁ u v]; simp
            omega
          · have : edgeMult σ₁ v u = 1 := by rw [hm₁ v u]; simp
            omega
        · rfl
        · rfl
        · rfl
        · rfl
      have ht' : excessMultiCount σ' = 0 := by
        have h2t' := two_mul_excessMultiCount hσ'
        have hord : orderedExcessMultiCount σ' = 0 := by
          rw [orderedExcessMultiCount_def]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
          have hle : edgeMult σ' q.1 q.2 ≤ 2 := by
            rw [hm' q.1 q.2]
            split_ifs
            all_goals try omega
            rw [hm₁ q.1 q.2]
            split_ifs
            all_goals try omega
            exact edgeMult_le_two_of_excess_zero hσ htc hne
          exact Nat.sub_eq_zero_of_le hle
        omega
      have hp' : multiPairCount σ' = p - 1 := by
        have h2m := two_mul_multiPairCount hσ
        have h2m' := two_mul_multiPairCount hσ'
        let M := Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ 2 ≤ edgeMult σ q.1 q.2
        let M' := Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ 2 ≤ edgeMult σ' q.1 q.2
        have hset : M' = M \ {(u, v), (v, u)} := by
          ext ⟨w₁, w₂⟩
          simp only [M, M', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          by_cases hw : w₁ = w₂
          · subst hw; simp
          · by_cases h1 : (w₁ = u ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = u)
            · rw [hm' w₁ w₂, ite_eq_left h1]; simp [h1]
            · rw [hm' w₁ w₂, ite_eq_right h1]
              split_ifs with c2 c3 c4
              · have h0 : ¬ (2 ≤ edgeMult σ w₁ w₂) := by
                  rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    [omega; (rw [edgeMult_comm hσ y₂.1 x₂.1]; omega)]
                simp [hw, h1, h0]
              · have h0 : ¬ (2 ≤ edgeMult σ w₁ w₂) := by
                  rcases c3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    [omega; (rw [edgeMult_comm hσ x₂.1 u]; omega)]
                simp [hw, h1, h0]
              · have h0 : ¬ (2 ≤ edgeMult σ w₁ w₂) := by
                  rcases c4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    [omega; (rw [edgeMult_comm hσ y₂.1 v]; omega)]
                simp [hw, h1, h0]
              · rw [hm₁ w₁ w₂, ite_eq_right h1]
                split_ifs with c5 c6 c7
                · have h0 : ¬ (2 ≤ edgeMult σ w₁ w₂) := by
                    rcases c5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      [omega; (rw [edgeMult_comm hσ y₁.1 x₁.1]; omega)]
                  simp [hw, h1, h0]
                · have h0 : ¬ (2 ≤ edgeMult σ w₁ w₂) := by
                    rcases c6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      [omega; (rw [edgeMult_comm hσ x₁.1 u]; omega)]
                  simp [hw, h1, h0]
                · have h0 : ¬ (2 ≤ edgeMult σ w₁ w₂) := by
                    rcases c7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      [omega; (rw [edgeMult_comm hσ y₁.1 v]; omega)]
                  simp [hw, h1, h0]
                · simp [hw, h1]
        have hsub : {(u, v), (v, u)} ⊆ M := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hq with rfl | rfl
          · exact ⟨huv_ne, hm_uv.ge⟩
          · exact ⟨huv, (edgeMult_comm hσ v u).symm ▸ hm_uv.ge⟩
        have hcardM' : #M' = #M - 2 := by
          rw [hset, Finset.card_sdiff_of_subset hsub,
            Finset.card_pair (fun h ↦ huv_ne (Prod.mk.inj h).1)]
        have hord : orderedMultiPairCount σ = #M := rfl
        have hord' : orderedMultiPairCount σ' = #M' := rfl
        omega
      simp only [B, C₀, Same, Finset.mem_coe, Finset.mem_product, mem_pairingClass,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hσ', hloop', hp', ht'⟩, ⟨ha_v, ha_ne⟩, ⟨hb_v, hb_ne⟩⟩
    · intro ⟨σ₁, ⟨a₁, a₂⟩, ⟨x₁, x₂⟩⟩ h₁ ⟨σ₂, ⟨a₁', a₂'⟩, ⟨x₁', x₂'⟩⟩ h₂ hEq
      rcases Prod.mk.inj hEq with ⟨hσeq, hqeq⟩
      rcases Prod.mk.inj hqeq with ⟨haeq, hbeq⟩
      rcases Prod.mk.inj haeq with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hbeq with ⟨hb1eq, hb2eq⟩
      simp only [A, C₁, Fwd, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have get_x : ∀ {σ : Equiv.Perm (HalfEdge d)} {x₁ x₂ : HalfEdge d},
          IsPairing σ → a₁.1 = a₂.1 → a₁ ≠ a₂ → (σ a₁).1 = (σ a₂).1 → (σ a₁).1 ≠ a₁.1 →
          IsCleanPartner σ a₁.1 (σ a₁).1 x₁ → IsCleanPartner σ a₁.1 (σ a₁).1 x₂ →
          x₂.1 ≠ x₁.1 → x₂.1 ≠ (σ x₁).1 → (σ x₂).1 ≠ x₁.1 → (σ x₂).1 ≠ (σ x₁).1 →
          switchPairing (switchPairing σ (σ a₁) x₁) (σ a₂) x₂ a₁ = x₁ ∧
          switchPairing (switchPairing σ (σ a₁) x₁) (σ a₂) x₂ a₂ = x₂ := by
        intro σ x₁ x₂ hσ ha_v ha_ne hb_v huv hc1 hc2 hx21 hx2y1 _ _
        have hx1u : x₁.1 ≠ a₁.1 := hc1.2.2.1
        have hy1u : (σ x₁).1 ≠ a₁.1 := hc1.2.2.2.2.1
        have hx2u : x₂.1 ≠ a₁.1 := hc2.2.2.1
        have hx2v : x₂.1 ≠ (σ a₁).1 := hc2.2.2.2.1
        have hy2u : (σ x₂).1 ≠ a₁.1 := hc2.2.2.2.2.1
        have hσ₁ := isPairing_switchPairing hσ (σ a₁) x₁
        have h1_a1 : switchPairing σ (σ a₁) x₁ a₁ = x₁ :=
          switchPairing_apply_fst rfl (hσ.apply_ne a₁).symm
            (fun h ↦ hx1u (congrArg Sigma.fst h.symm))
        have h1_a2 : switchPairing σ (σ a₁) x₁ a₂ = σ a₂ :=
          switchPairing_apply_other hσ rfl rfl ha_ne.symm
            (fun h ↦ huv (ha_v.trans (congrArg Sigma.fst h)).symm)
            (fun h ↦ hx1u (ha_v.trans (congrArg Sigma.fst h)).symm)
            (fun h ↦ hy1u (ha_v.trans (congrArg Sigma.fst h)).symm)
        have h1_x2 : switchPairing σ (σ a₁) x₁ x₂ = σ x₂ :=
          switchPairing_apply_other hσ rfl rfl (fun h ↦ hx2u (congrArg Sigma.fst h))
            (fun h ↦ hx2v (congrArg Sigma.fst h)) (fun h ↦ hx21 (congrArg Sigma.fst h))
            (fun h ↦ hx2y1 (congrArg Sigma.fst h))
        refine ⟨?_, ?_⟩
        · rw [switchPairing_apply_other hσ₁ h1_a2 h1_x2 ha_ne
            (fun h ↦ huv (hb_v.trans (congrArg Sigma.fst h.symm)))
            (fun h ↦ hx2u (congrArg Sigma.fst h.symm))
            (fun h ↦ hy2u (congrArg Sigma.fst h.symm)), h1_a1]
        · exact switchPairing_apply_fst h1_a2
            (fun h ↦ huv (hb_v.trans (ha_v ▸ congrArg Sigma.fst h.symm)))
            (fun h ↦ hx2u (ha_v.trans (congrArg Sigma.fst h)).symm)
      have hx_1 := get_x h₁.1.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2.1
        h₁.2.2.2.2.2.2.1 h₁.2.2.2.2.2.2.2.1 h₁.2.2.2.2.2.2.2.2.1 h₁.2.2.2.2.2.2.2.2.2.1
        h₁.2.2.2.2.2.2.2.2.2.2
      have hx_2 := get_x h₂.1.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2.1
        h₂.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.2.1
        h₂.2.2.2.2.2.2.2.2.2.2
      have hx1eq : x₁ = x₁' := by rw [← hx_1.1, ← hx_2.1, hσeq]
      have hx2eq : x₂ = x₂' := by rw [← hx_1.2, ← hx_2.2, hσeq]
      subst hx1eq; subst hx2eq
      have hσ_eq : σ₁ = σ₂ := by
        have hstep := congrArg (fun τ ↦ switchPairing (switchPairing τ (σ₁ a₂) x₂) (σ₁ a₁) x₁) hσeq
        rw [switchPairing_involution, switchPairing_involution,
          hb1eq, hb2eq, switchPairing_involution, switchPairing_involution] at hstep
        exact hstep
      subst hσ_eq; rfl
  have hA_ge : #C₁ * (4 * p * (L - (2 * l + 4 * p + 10 * Δ ^ 2)) ^ 2) ≤ #A := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    rcases mem_pairingClass.mp hσ with ⟨hσp, hlc, hpc, htc⟩
    let Dbl := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ q.1).1 = (σ q.2).1 ∧ (σ q.1).1 ≠ q.1.1
    have hDbl : #Dbl = 4 * p := by rw [← hpc]; exact card_orderedDoubleEdges hσp htc
    let Cln (u v : V) := Finset.univ.filter fun x : HalfEdge d ↦ IsCleanPartner σ u v x
    let Cln2 (u v : V) (x₁ : HalfEdge d) :=
      (Cln u v).filter fun x₂ : HalfEdge d ↦
        x₂.1 ≠ x₁.1 ∧ x₂.1 ≠ (σ x₁).1 ∧ (σ x₂).1 ≠ x₁.1 ∧ (σ x₂).1 ≠ (σ x₁).1
    have hFwd_eq : #(Fwd σ) = ∑ q ∈ Dbl, ∑ x₁ ∈ Cln q.1.1 (σ q.1).1,
        #(Cln2 q.1.1 (σ q.1).1 x₁) := by
      have h1 : #(Fwd σ) = #((Dbl.sigma fun q ↦ Cln q.1.1 (σ q.1).1).sigma fun r ↦
          Cln2 r.1.1.1 (σ r.1.1).1 r.2) :=
        Finset.card_bij (fun r _ ↦ ⟨⟨r.1, r.2.1⟩, r.2.2⟩)
          (fun r hr ↦ by
            simp only [Fwd, Dbl, Cln, Cln2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
              true_and] at hr ⊢
            exact ⟨⟨⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩, hr.2.2.2.2.1⟩,
              hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩)
          (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
            have h1 := (Sigma.mk.inj_iff.mp h).1
            exact Prod.ext (Sigma.mk.inj_iff.mp h1).1
              (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
                (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
          (fun ⟨⟨q, x₁⟩, x₂⟩ hs ↦ ⟨(q, (x₁, x₂)), by
            simp only [Fwd, Dbl, Cln, Cln2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
              true_and] at hs ⊢
            exact ⟨hs.1.1.1, hs.1.1.2.1, hs.1.1.2.2.1, hs.1.1.2.2.2, hs.1.2, hs.2.1, hs.2.2⟩, rfl⟩)
      rw [h1, Finset.card_sigma, Finset.sum_sigma]
    rw [hFwd_eq, ← hDbl, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hcl_ge : L - (2 * l + 4 * p + 6 * Δ ^ 2) ≤ #(Cln q.1.1 (σ q.1).1) := by
      have hcl := card_isCleanPartner_ge hσp hΔ q.1.1 (σ q.1).1
      rw [hlc, hpc, htc] at hcl; simpa only [mul_zero, add_zero] using hcl
    have h4Δ : 4 * Δ ≤ 4 * Δ ^ 2 := by nlinarith
    have hcl2_ge : ∀ x₁ : HalfEdge d,
        L - (2 * l + 4 * p + 10 * Δ ^ 2) ≤ #(Cln2 q.1.1 (σ q.1).1 x₁) := fun x₁ ↦ by
      let Bad := (Finset.univ.filter fun x₂ : HalfEdge d ↦ x₂.1 = x₁.1 ∨ (σ x₂).1 = x₁.1) ∪
          (Finset.univ.filter fun x₂ : HalfEdge d ↦ x₂.1 = (σ x₁).1 ∨ (σ x₂).1 = (σ x₁).1)
      have hcov : Cln q.1.1 (σ q.1).1 ⊆ Cln2 q.1.1 (σ q.1).1 x₁ ∪ Bad := fun x₂ hx₂ ↦ by
        by_cases hbad : x₂.1 = x₁.1 ∨ (σ x₂).1 = x₁.1 ∨ x₂.1 = (σ x₁).1 ∨ (σ x₂).1 = (σ x₁).1
        · simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · push Not at hbad
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx₂, hbad.1, hbad.2.2.1, hbad.2.1, hbad.2.2.2⟩)
      have hBad_le : #Bad ≤ 4 * Δ := (Finset.card_union_le _ _).trans <| by
        have := card_halfEdge_endpoints_eq_le σ x₁.1
        have := card_halfEdge_endpoints_eq_le σ (σ x₁).1; omega
      have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega
    have hcl_ge2 : L - (2 * l + 4 * p + 10 * Δ ^ 2) ≤ #(Cln q.1.1 (σ q.1).1) := by omega
    rw [hDbl]
    calc (L - (2 * l + 4 * p + 10 * Δ ^ 2)) ^ 2
        = (L - (2 * l + 4 * p + 10 * Δ ^ 2)) * (L - (2 * l + 4 * p + 10 * Δ ^ 2)) := sq _
      _ ≤ #(Cln q.1.1 (σ q.1).1) * (L - (2 * l + 4 * p + 10 * Δ ^ 2)) :=
          Nat.mul_le_mul_right _ hcl_ge2
      _ = ∑ _x₁ ∈ Cln q.1.1 (σ q.1).1, (L - (2 * l + 4 * p + 10 * Δ ^ 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x₁ ∈ Cln q.1.1 (σ q.1).1, #(Cln2 q.1.1 (σ q.1).1 x₁) :=
          Finset.sum_le_sum fun x₁ _ ↦ hcl2_ge x₁
  have hB_eq : #B = #C₀ * (degFactorialTwo d) ^ 2 := by
    rw [Finset.card_product, Finset.card_product, degFactorialTwo_eq_card_sameVertex d, sq]
  exact hA_ge.trans (hAB.trans hB_eq.le)

/-- Helper for Stage 2 lower bound: number of ordered pairs `(a₁, a₂)` of distinct half-edges at
the same vertex whose partners share a common vertex distinct from `a₁.1` with multiplicity `2`. -/
private lemma card_dbl2_le {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    #(Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ q.1).1 = (σ q.2).1 ∧ (σ q.1).1 ≠ q.1.1 ∧
      edgeMult σ q.1.1 (σ q.1).1 = 2) ≤ 4 * multiPairCount σ := by
  let D := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
    q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ q.1).1 = (σ q.2).1 ∧ (σ q.1).1 ≠ q.1.1 ∧
    edgeMult σ q.1.1 (σ q.1).1 = 2
  let M := Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ edgeMult σ q.1 q.2 = 2
  have hmaps : Set.MapsTo (fun q : HalfEdge d × HalfEdge d ↦ (q.1.1, (σ q.1).1))
      (D : Set _) (M : Set _) := fun q hq ↦ by
    simp only [D, M, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.2.2.2.1.symm, hq.2.2.2.2⟩
  have hfib : ∀ q ∈ M, #(D.filter fun r ↦ (r.1.1, (σ r.1).1) = q) = 2 := by
    intro ⟨u, v⟩ hq
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let E := Finset.univ.filter fun e : HalfEdge d ↦ e.1 = u ∧ (σ e).1 = v
    have hE : #E = 2 := by rw [← edgeMult_eq_card_halfEdge]; exact hq.2
    have hbij : #(D.filter fun r ↦ (r.1.1, (σ r.1).1) = (u, v)) = #(E.offDiag) :=
      Finset.card_bij (fun r _ ↦ r)
        (fun r hr ↦ by
          simp only [D, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.mem_offDiag] at hr ⊢
          exact ⟨⟨hr.2.1, hr.2.2⟩, ⟨hr.1.1.symm.trans hr.2.1, hr.1.2.2.1.symm.trans hr.2.2⟩,
            hr.1.2.1⟩)
        (fun _ _ _ _ h ↦ h)
        (fun r hr ↦ ⟨r, by
          simp only [D, E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.mem_offDiag] at hr ⊢
          exact ⟨⟨hr.1.1.trans hr.2.1.1.symm, hr.2.2, hr.1.2.trans hr.2.1.2.symm,
            hr.1.2.symm ▸ hr.1.1.symm ▸ hq.1.symm,
            hr.1.1.symm ▸ hr.1.2.symm ▸ hq.2⟩, hr.1.1, hr.1.2⟩, rfl⟩)
    rw [hbij, Finset.offDiag_card, hE]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul]
  have hMsub : M ⊆ Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ 2 ≤ edgeMult σ q.1 q.2 := by
    intro q hq
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, by omega⟩
  have hMle : #M ≤ orderedMultiPairCount σ := Finset.card_le_card hMsub
  have h2m := two_mul_multiPairCount hσ
  omega

/-- Helper for Stage 2 lower bound: lower bound on the number of good reverse-switch quadruples
for a pairing `σ' ∈ C(l, p - 1, 0)`. -/
private lemma card_revDoubleSwitch_ge {d : V → ℕ} {σ' : Equiv.Perm (HalfEdge d)}
    {l p : ℕ} (hσ' : σ' ∈ pairingClass d l (p - 1) 0) :
    (degFactorialTwo d) ^ 2 -
      (4 * (2 * l + 4 * (p - 1)) * Finset.univ.sup d * degFactorialTwo d +
        5 * (Finset.univ.sup d) ^ 2 * degFactorialTwo d +
        (Finset.univ.sup d) ^ 3 * degFactorialTwo d) ≤
    #(((Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2) ×ˢ
        (Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)).filter
      fun r : (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
        ((σ' r.1.1).1 ≠ r.1.1.1 ∧ edgeMult σ' r.1.1.1 (σ' r.1.1).1 = 1) ∧
        ((σ' r.1.2).1 ≠ r.1.2.1 ∧ edgeMult σ' r.1.2.1 (σ' r.1.2).1 = 1) ∧
        ((σ' r.2.1).1 ≠ r.2.1.1 ∧ edgeMult σ' r.2.1.1 (σ' r.2.1).1 = 1) ∧
        ((σ' r.2.2).1 ≠ r.2.2.1 ∧ edgeMult σ' r.2.2.1 (σ' r.2.2).1 = 1) ∧
        r.1.1.1 ≠ r.2.1.1 ∧ edgeMult σ' r.1.1.1 r.2.1.1 = 0 ∧
        (σ' r.1.1).1 ≠ (σ' r.2.1).1 ∧ (σ' r.1.1).1 ≠ (σ' r.2.2).1 ∧
        (σ' r.1.2).1 ≠ (σ' r.2.1).1 ∧ (σ' r.1.2).1 ≠ (σ' r.2.2).1) := by
  set Δ := Finset.univ.sup d
  let Same := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2
  let GoodEdge (a : HalfEdge d) : Prop := (σ' a).1 ≠ a.1 ∧ edgeMult σ' a.1 (σ' a).1 = 1
  rcases mem_pairingClass.mp hσ' with ⟨hσ'p, hlc', hpc', htc'⟩
  have hSameCard : #Same = degFactorialTwo d := (degFactorialTwo_eq_card_sameVertex d).symm
  have hBadE : #(Finset.univ.filter fun a : HalfEdge d ↦ ¬ GoodEdge a) ≤ 2 * l + 4 * (p - 1) := by
    have hsub : (Finset.univ.filter fun a : HalfEdge d ↦ ¬ GoodEdge a) ⊆
        (Finset.univ.filter fun a : HalfEdge d ↦ (σ' a).1 = a.1) ∪
        (Finset.univ.filter fun a : HalfEdge d ↦
          (σ' a).1 ≠ a.1 ∧ 2 ≤ edgeMult σ' a.1 (σ' a).1) := by
      intro a ha
      simp only [GoodEdge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
      by_cases hloop : (σ' a).1 = a.1
      · exact Or.inl hloop
      · refine Or.inr ⟨hloop, ?_⟩
        have hge1 : 1 ≤ edgeMult σ' a.1 (σ' a).1 := by
          rw [edgeMult_eq_card_halfEdge]; exact Finset.card_pos.mpr ⟨a, by simp⟩
        have hne1 : edgeMult σ' a.1 (σ' a).1 ≠ 1 := fun h1 ↦ ha ⟨hloop, h1⟩
        omega
    have h1 : #(Finset.univ.filter fun a : HalfEdge d ↦ (σ' a).1 = a.1) = 2 * l := by
      rw [← hlc']; exact (two_mul_loopCount hσ'p).symm
    have h2 : #(Finset.univ.filter fun a : HalfEdge d ↦
        (σ' a).1 ≠ a.1 ∧ 2 ≤ edgeMult σ' a.1 (σ' a).1) = 4 * (p - 1) := by
      rw [card_halfEdge_multi_eq hσ'p, hpc', htc']; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hBadSame : #(Same.filter fun q ↦ ¬ (GoodEdge q.1 ∧ GoodEdge q.2)) ≤
      2 * (2 * l + 4 * (p - 1)) * Δ := by
    let B1 := Same.filter fun q ↦ ¬ GoodEdge q.1
    let B2 := Same.filter fun q ↦ ¬ GoodEdge q.2
    have hcov : (Same.filter fun q ↦ ¬ (GoodEdge q.1 ∧ GoodEdge q.2)) ⊆ B1 ∪ B2 := by
      intro q hq
      simp only [B1, B2, Finset.mem_filter, Finset.mem_union] at hq ⊢
      by_cases h1 : GoodEdge q.1
      · exact Or.inr ⟨hq.1, fun h2 ↦ hq.2 ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hq.1, h1⟩
    have hB1 : #B1 ≤ (2 * l + 4 * (p - 1)) * Δ := by
      let Bad := Finset.univ.filter fun a : HalfEdge d ↦ ¬ GoodEdge a
      have hmaps : Set.MapsTo Prod.fst (B1 : Set (HalfEdge d × HalfEdge d))
          (Bad : Set (HalfEdge d)) := fun q hq ↦ by
        simp only [B1, Bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ a ∈ Bad, #(B1.filter fun q ↦ q.1 = a)
          ≤ ∑ _a ∈ Bad, Δ := Finset.sum_le_sum fun a _ ↦ by
            have hle : #(B1.filter fun q ↦ q.1 = a) ≤
                #(Finset.univ.filter fun b : HalfEdge d ↦ b.1 = a.1) :=
              Finset.card_le_card_of_injOn Prod.snd
                (fun q hq ↦ by
                  simp only [B1, Same, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hq ⊢
                  exact hq.1.1.1.symm.trans (congrArg Sigma.fst hq.2))
                (fun q₁ h₁ q₂ h₂ hEq ↦ Prod.ext
                  ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hEq)
            exact hle.trans
              ((card_halfEdge_fst_eq a.1).le.trans (Finset.le_sup (Finset.mem_univ _)))
        _ = #Bad * Δ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * l + 4 * (p - 1)) * Δ := Nat.mul_le_mul_right _ hBadE
    have hB2 : #B2 = #B1 :=
      Finset.card_bij (fun q _ ↦ (q.2, q.1))
        (fun q hq ↦ by
          simp only [B1, B2, Same, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨⟨hq.1.1.symm, hq.1.2.symm⟩, hq.2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        (fun ⟨a, b⟩ hq ↦ ⟨(b, a), by
          simp only [B1, B2, Same, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨⟨hq.1.1.symm, hq.1.2.symm⟩, hq.2⟩, rfl⟩)
    have hu := (Finset.card_le_card hcov).trans (Finset.card_union_le B1 B2)
    have hmul : 2 * ((2 * l + 4 * (p - 1)) * Δ) = 2 * (2 * l + 4 * (p - 1)) * Δ := by ring
    omega
  let BadG := (Same ×ˢ Same).filter fun r ↦
    ¬ (GoodEdge r.1.1 ∧ GoodEdge r.1.2 ∧ GoodEdge r.2.1 ∧ GoodEdge r.2.2)
  have hBadG : #BadG ≤ 4 * (2 * l + 4 * (p - 1)) * Δ * degFactorialTwo d := by
    let BS := Same.filter fun q ↦ ¬ (GoodEdge q.1 ∧ GoodEdge q.2)
    have hsub : BadG ⊆ (BS ×ˢ Same) ∪ (Same ×ˢ BS) := by
      intro r hr
      simp only [BadG, BS, Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hr ⊢
      by_cases h1 : GoodEdge r.1.1 ∧ GoodEdge r.1.2
      · exact Or.inr ⟨hr.1.1, hr.1.2, fun h2 ↦ hr.2 ⟨h1.1, h1.2, h2.1, h2.2⟩⟩
      · exact Or.inl ⟨⟨hr.1.1, h1⟩, hr.1.2⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_product, hSameCard] at hcard
    calc #BadG ≤ #BS * degFactorialTwo d + degFactorialTwo d * #BS := hcard
      _ = 2 * #BS * degFactorialTwo d := by ring
      _ ≤ 2 * (2 * (2 * l + 4 * (p - 1)) * Δ) * degFactorialTwo d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hBadSame)
      _ = 4 * (2 * l + 4 * (p - 1)) * Δ * degFactorialTwo d := by ring
  let BadEq := (Same ×ˢ Same).filter fun r ↦ r.1.1.1 = r.2.1.1
  have hBadEq : #BadEq ≤ Δ ^ 2 * degFactorialTwo d := by
    have hmaps : Set.MapsTo Prod.fst
        (BadEq : Set ((HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)))
        (Same : Set (HalfEdge d × HalfEdge d)) := fun r hr ↦ by
      simp only [BadEq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hr ⊢
      exact hr.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ Same, #(BadEq.filter fun r ↦ r.1 = q)
        ≤ ∑ _q ∈ Same, Δ ^ 2 := Finset.sum_le_sum fun q _ ↦ by
          let U := Finset.univ.filter fun e : HalfEdge d ↦ e.1 = q.1.1
          have hle : #(BadEq.filter fun r ↦ r.1 = q) ≤ #(U ×ˢ U) :=
            Finset.card_le_card_of_injOn Prod.snd
              (fun r hr ↦ by
                simp only [BadEq, Same, U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_univ, true_and] at hr ⊢
                rcases hr with ⟨⟨⟨_, ⟨hbv, _⟩⟩, heq⟩, rfl⟩
                exact ⟨heq.symm, hbv.symm.trans heq.symm⟩)
              (fun r₁ h₁ r₂ h₂ hEq ↦ Prod.ext
                ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hEq)
          have hU : #U ≤ Δ :=
            (card_halfEdge_fst_eq q.1.1).le.trans (Finset.le_sup (Finset.mem_univ _))
          rw [Finset.card_product, ← sq] at hle
          exact hle.trans (Nat.pow_le_pow_left hU 2)
      _ = #Same * Δ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ ^ 2 * degFactorialTwo d := by rw [hSameCard, mul_comm]
  let BadAdj := (Same ×ˢ Same).filter fun r ↦ edgeMult σ' r.1.1.1 r.2.1.1 ≠ 0
  have hBadAdj : #BadAdj ≤ Δ ^ 3 * degFactorialTwo d := by
    have hmaps : Set.MapsTo Prod.fst
        (BadAdj : Set ((HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)))
        (Same : Set (HalfEdge d × HalfEdge d)) := fun r hr ↦ by
      simp only [BadAdj, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hr ⊢
      exact hr.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ Same, #(BadAdj.filter fun r ↦ r.1 = q)
        ≤ ∑ _q ∈ Same, Δ ^ 3 := Finset.sum_le_sum fun q _ ↦ by
          let U := Finset.univ.filter fun e : HalfEdge d ↦ e.1 = q.1.1
          let W := Finset.univ.filter fun b : HalfEdge d ↦ edgeMult σ' q.1.1 b.1 ≠ 0
          have hW : #W ≤ Δ ^ 2 := by
            have hsub : W ⊆ U.biUnion fun e ↦
                Finset.univ.filter fun b : HalfEdge d ↦ b.1 = (σ' e).1 := fun b hb ↦ by
              simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              rw [edgeMult_eq_card_halfEdge, ← Nat.pos_iff_ne_zero, Finset.card_pos] at hb
              rcases hb with ⟨e, he⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2.symm⟩⟩
            calc #W ≤ #(U.biUnion fun e ↦
                    Finset.univ.filter fun b : HalfEdge d ↦ b.1 = (σ' e).1) :=
                  Finset.card_le_card hsub
              _ ≤ ∑ e ∈ U, #(Finset.univ.filter fun b : HalfEdge d ↦ b.1 = (σ' e).1) :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ U, Δ := Finset.sum_le_sum fun e _ ↦
                  (card_halfEdge_fst_eq (σ' e).1).le.trans (Finset.le_sup (Finset.mem_univ _))
              _ = #U * Δ := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ Δ * Δ := Nat.mul_le_mul_right _
                  ((card_halfEdge_fst_eq q.1.1).le.trans (Finset.le_sup (Finset.mem_univ _)))
              _ = Δ ^ 2 := (sq Δ).symm
          let Fq := BadAdj.filter fun r ↦ r.1 = q
          have hmaps2 : Set.MapsTo
              (fun r : (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦ r.2.1)
              (Fq : Set _) (W : Set _) := fun r hr ↦ by
            simp only [Fq, BadAdj, W, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hr ⊢
            rcases hr with ⟨⟨_, hne⟩, rfl⟩; exact hne
          rw [Finset.card_eq_sum_card_fiberwise hmaps2]
          calc ∑ b₁ ∈ W, #(Fq.filter fun r ↦ r.2.1 = b₁)
              ≤ ∑ _b₁ ∈ W, Δ := Finset.sum_le_sum fun b₁ _ ↦ by
                have hle : #(Fq.filter fun r ↦ r.2.1 = b₁) ≤
                    #(Finset.univ.filter fun b₂ : HalfEdge d ↦ b₂.1 = b₁.1) :=
                  Finset.card_le_card_of_injOn (fun r ↦ r.2.2)
                    (fun r hr ↦ by
                      simp only [Fq, BadAdj, Same, Finset.mem_coe, Finset.mem_filter,
                        Finset.mem_product, Finset.mem_univ, true_and] at hr ⊢
                      rcases hr with ⟨⟨⟨⟨_, ⟨hbv, _⟩⟩, _⟩, _⟩, rfl⟩; exact hbv.symm)
                    (fun r₁ h₁ r₂ h₂ hEq ↦ Prod.ext
                      ((Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.trans
                        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.symm)
                      (Prod.ext ((Finset.mem_filter.mp h₁).2.trans
                        (Finset.mem_filter.mp h₂).2.symm) hEq))
                exact hle.trans
                  ((card_halfEdge_fst_eq b₁.1).le.trans (Finset.le_sup (Finset.mem_univ _)))
            _ = #W * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ Δ ^ 2 * Δ := Nat.mul_le_mul_right _ hW
            _ = Δ ^ 3 := by ring
      _ = #Same * Δ ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ ^ 3 * degFactorialTwo d := by rw [hSameCard, mul_comm]
  have hBadPartner : ∀ (f g : HalfEdge d × HalfEdge d → HalfEdge d),
      (∀ b₁ : HalfEdge d, #(Same.filter fun q ↦ g q = b₁) ≤ Δ) →
      #((Same ×ˢ Same).filter fun r ↦ (σ' (f r.1)).1 = (σ' (g r.2)).1) ≤
        Δ ^ 2 * degFactorialTwo d := fun f g hfib_g ↦ by
    let BadP := (Same ×ˢ Same).filter fun r ↦ (σ' (f r.1)).1 = (σ' (g r.2)).1
    have hmaps : Set.MapsTo Prod.fst
        (BadP : Set ((HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)))
        (Same : Set (HalfEdge d × HalfEdge d)) := fun r hr ↦ by
      simp only [BadP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hr ⊢
      exact hr.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ Same, #(BadP.filter fun r ↦ r.1 = q)
        ≤ ∑ _q ∈ Same, Δ ^ 2 := Finset.sum_le_sum fun q _ ↦ by
          let Bset := Finset.univ.filter fun b : HalfEdge d ↦ (σ' b).1 = (σ' (f q)).1
          have hBset : #Bset ≤ Δ := by
            rw [card_halfEdge_partner σ' (fun e ↦ e.1 = (σ' (f q)).1)]
            exact (card_halfEdge_fst_eq _).le.trans (Finset.le_sup (Finset.mem_univ _))
          let Fq := BadP.filter fun r ↦ r.1 = q
          have hmaps2 : Set.MapsTo
              (fun r : (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦ g r.2)
              (Fq : Set _) (Bset : Set _) := fun r hr ↦ by
            simp only [Fq, BadP, Bset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hr ⊢
            rcases hr with ⟨⟨_, heq⟩, rfl⟩; exact heq.symm
          rw [Finset.card_eq_sum_card_fiberwise hmaps2]
          calc ∑ b ∈ Bset, #(Fq.filter fun r ↦ g r.2 = b)
              ≤ ∑ _b ∈ Bset, Δ := Finset.sum_le_sum fun b _ ↦
                (Finset.card_le_card_of_injOn Prod.snd
                  (fun r hr ↦ by
                    simp only [Fq, BadP, Finset.mem_coe, Finset.mem_filter,
                      Finset.mem_product] at hr ⊢
                    exact ⟨hr.1.1.1.2, hr.2⟩)
                  (fun r₁ h₁ r₂ h₂ hEq ↦ Prod.ext
                    ((Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.trans
                      (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.symm) hEq)).trans
                  (hfib_g b)
            _ = #Bset * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ Δ * Δ := Nat.mul_le_mul_right _ hBset
            _ = Δ ^ 2 := (sq Δ).symm
      _ = #Same * Δ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ ^ 2 * degFactorialTwo d := by rw [hSameCard, mul_comm]
  have hfib_fst : ∀ b₁ : HalfEdge d, #(Same.filter fun q ↦ q.1 = b₁) ≤ Δ := fun b₁ ↦
    (Finset.card_le_card_of_injOn Prod.snd
      (fun q hq ↦ by
        simp only [Same, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.1.1.symm.trans (congrArg Sigma.fst hq.2))
      (fun q₁ h₁ q₂ h₂ hEq ↦ Prod.ext
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hEq)).trans
      ((card_halfEdge_fst_eq b₁.1).le.trans (Finset.le_sup (Finset.mem_univ _)))
  have hfib_snd : ∀ b₂ : HalfEdge d, #(Same.filter fun q ↦ q.2 = b₂) ≤ Δ := fun b₂ ↦
    (Finset.card_le_card_of_injOn Prod.fst
      (fun q hq ↦ by
        simp only [Same, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.1.1.trans (congrArg Sigma.fst hq.2))
      (fun q₁ h₁ q₂ h₂ hEq ↦ Prod.ext hEq
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))).trans
      ((card_halfEdge_fst_eq b₂.1).le.trans (Finset.le_sup (Finset.mem_univ _)))
  let P11 := (Same ×ˢ Same).filter fun r ↦ (σ' r.1.1).1 = (σ' r.2.1).1
  let P12 := (Same ×ˢ Same).filter fun r ↦ (σ' r.1.1).1 = (σ' r.2.2).1
  let P21 := (Same ×ˢ Same).filter fun r ↦ (σ' r.1.2).1 = (σ' r.2.1).1
  let P22 := (Same ×ˢ Same).filter fun r ↦ (σ' r.1.2).1 = (σ' r.2.2).1
  have hP11 : #P11 ≤ Δ ^ 2 * degFactorialTwo d := hBadPartner Prod.fst Prod.fst hfib_fst
  have hP12 : #P12 ≤ Δ ^ 2 * degFactorialTwo d := hBadPartner Prod.fst Prod.snd hfib_snd
  have hP21 : #P21 ≤ Δ ^ 2 * degFactorialTwo d := hBadPartner Prod.snd Prod.fst hfib_fst
  have hP22 : #P22 ≤ Δ ^ 2 * degFactorialTwo d := hBadPartner Prod.snd Prod.snd hfib_snd
  let Rev := (Same ×ˢ Same).filter fun r ↦
    GoodEdge r.1.1 ∧ GoodEdge r.1.2 ∧ GoodEdge r.2.1 ∧ GoodEdge r.2.2 ∧
    r.1.1.1 ≠ r.2.1.1 ∧ edgeMult σ' r.1.1.1 r.2.1.1 = 0 ∧
    (σ' r.1.1).1 ≠ (σ' r.2.1).1 ∧ (σ' r.1.1).1 ≠ (σ' r.2.2).1 ∧
    (σ' r.1.2).1 ≠ (σ' r.2.1).1 ∧ (σ' r.1.2).1 ≠ (σ' r.2.2).1
  have hcov : Same ×ˢ Same ⊆ Rev ∪ (BadG ∪ BadEq ∪ BadAdj ∪ P11 ∪ P12 ∪ P21 ∪ P22) := fun r hr ↦ by
    by_cases hG : GoodEdge r.1.1 ∧ GoodEdge r.1.2 ∧ GoodEdge r.2.1 ∧ GoodEdge r.2.2
    · by_cases hEq : r.1.1.1 = r.2.1.1
      · exact Finset.mem_union_right _ (by simp [BadEq, hr, hEq])
      · by_cases hAdj : edgeMult σ' r.1.1.1 r.2.1.1 ≠ 0
        · exact Finset.mem_union_right _ (by simp [BadAdj, hr, hAdj])
        · push Not at hAdj
          by_cases h11 : (σ' r.1.1).1 = (σ' r.2.1).1
          · exact Finset.mem_union_right _ (by simp [P11, hr, h11])
          · by_cases h12 : (σ' r.1.1).1 = (σ' r.2.2).1
            · exact Finset.mem_union_right _ (by simp [P12, hr, h12])
            · by_cases h21 : (σ' r.1.2).1 = (σ' r.2.1).1
              · exact Finset.mem_union_right _ (by simp [P21, hr, h21])
              · by_cases h22 : (σ' r.1.2).1 = (σ' r.2.2).1
                · exact Finset.mem_union_right _ (by simp [P22, hr, h22])
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                    ⟨hr, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2, hEq, hAdj, h11, h12, h21, h22⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hG⟩)
  have hcard_cov := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hbu : #(BadG ∪ BadEq ∪ BadAdj ∪ P11 ∪ P12 ∪ P21 ∪ P22) ≤
      #BadG + #BadEq + #BadAdj + #P11 + #P12 + #P21 + #P22 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_union_le _ _
  have hSS : #(Same ×ˢ Same) = (degFactorialTwo d) ^ 2 := by
    rw [Finset.card_product, hSameCard, sq]
  have h5 : 5 * Δ ^ 2 * degFactorialTwo d = 5 * (Δ ^ 2 * degFactorialTwo d) := by ring
  change _ ≤ #Rev
  omega

/-- Helper for Stage 2 lower bound: exact edge-multiplicity, loop-count, multi-pair-count, and
excess-multiplicity transitions under a good reverse double switch. -/
private lemma revDoubleSwitch_counts {d : V → ℕ} {σ' : Equiv.Perm (HalfEdge d)}
    {l p : ℕ} (hp : 1 ≤ p) (hσ' : σ' ∈ pairingClass d l (p - 1) 0)
    {a₁ a₂ b₁ b₂ : HalfEdge d}
    (ha_v : a₁.1 = a₂.1) (ha_ne : a₁ ≠ a₂) (hb_v : b₁.1 = b₂.1) (hb_ne : b₁ ≠ b₂)
    (hx1u : (σ' a₁).1 ≠ a₁.1) (hm_ux1 : edgeMult σ' a₁.1 (σ' a₁).1 = 1)
    (hx2u : (σ' a₂).1 ≠ a₂.1) (hm_ux2 : edgeMult σ' a₂.1 (σ' a₂).1 = 1)
    (hy1v : (σ' b₁).1 ≠ b₁.1) (hm_vy1 : edgeMult σ' b₁.1 (σ' b₁).1 = 1)
    (hy2v : (σ' b₂).1 ≠ b₂.1) (hm_vy2 : edgeMult σ' b₂.1 (σ' b₂).1 = 1)
    (huv : a₁.1 ≠ b₁.1) (hm_uv : edgeMult σ' a₁.1 b₁.1 = 0)
    (h11 : (σ' a₁).1 ≠ (σ' b₁).1) (h12 : (σ' a₁).1 ≠ (σ' b₂).1)
    (h21 : (σ' a₂).1 ≠ (σ' b₁).1) (h22 : (σ' a₂).1 ≠ (σ' b₂).1) :
    let σ := switchPairing (switchPairing σ' (σ' a₁) b₁) (σ' a₂) b₂
    let m₁ := edgeMult σ' (σ' a₁).1 (σ' b₁).1
    let m₂ := edgeMult σ' (σ' a₂).1 (σ' b₂).1
    IsPairing σ ∧
    σ a₁ = b₁ ∧ σ a₂ = b₂ ∧ σ (σ' a₁) = σ' b₁ ∧ σ (σ' a₂) = σ' b₂ ∧
    edgeMult σ a₁.1 b₁.1 = 2 ∧
    edgeMult σ (σ' a₁).1 (σ' b₁).1 = m₁ + 1 ∧
    edgeMult σ (σ' a₂).1 (σ' b₂).1 = m₂ + 1 ∧
    m₁ ≤ 2 ∧ m₂ ≤ 2 ∧
    loopCount σ = l ∧
    multiPairCount σ = p + (if m₁ = 1 then 1 else 0) + (if m₂ = 1 then 1 else 0) ∧
    excessMultiCount σ = (if m₁ = 2 then 1 else 0) + (if m₂ = 2 then 1 else 0) := by
  rcases mem_pairingClass.mp hσ' with ⟨hσ'p, hlc', hpc', htc'⟩
  set x₁ := σ' a₁
  set x₂ := σ' a₂
  set y₁ := σ' b₁
  set y₂ := σ' b₂
  set u := a₁.1
  set v := b₁.1
  set σ₁ := switchPairing σ' x₁ b₁
  set σ := switchPairing σ₁ x₂ b₂
  have hσ₁ : IsPairing σ₁ := isPairing_switchPairing hσ'p x₁ b₁
  have hσ : IsPairing σ := isPairing_switchPairing hσ₁ x₂ b₂
  have hx2u' : x₂.1 ≠ u := ha_v ▸ hx2u
  have hy2v' : y₂.1 ≠ v := hb_v ▸ hy2v
  have hm_ux2' : edgeMult σ' u x₂.1 = 1 := ha_v ▸ hm_ux2
  have hm_vy2' : edgeMult σ' v y₂.1 = 1 := hb_v ▸ hm_vy2
  have hx12 : x₁.1 ≠ x₂.1 := fun heq ↦ by
    have hge2 : 2 ≤ edgeMult σ' u x₁.1 := by
      rw [edgeMult_eq_card_halfEdge]
      exact Finset.one_lt_card.mpr ⟨a₁, by simp [u, x₁], a₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_v.symm, heq.symm⟩, ha_ne⟩
    omega
  have hy12 : y₁.1 ≠ y₂.1 := fun heq ↦ by
    have hge2 : 2 ≤ edgeMult σ' v y₁.1 := by
      rw [edgeMult_eq_card_halfEdge]
      exact Finset.one_lt_card.mpr ⟨b₁, by simp [v, y₁], b₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_v.symm, heq.symm⟩, hb_ne⟩
    omega
  have hx1v : x₁.1 ≠ v := fun heq ↦ by
    have : 1 ≤ edgeMult σ' u v := by
      rw [edgeMult_eq_card_halfEdge]; exact Finset.card_pos.mpr ⟨a₁, by simp [u, x₁, heq]⟩
    omega
  have hx2v : x₂.1 ≠ v := fun heq ↦ by
    have : 1 ≤ edgeMult σ' u v := by
      rw [edgeMult_eq_card_halfEdge]
      exact Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_v.symm, heq⟩⟩
    omega
  have hy1u : y₁.1 ≠ u := fun heq ↦ by
    have : 1 ≤ edgeMult σ' v u := by
      rw [edgeMult_eq_card_halfEdge]; exact Finset.card_pos.mpr ⟨b₁, by simp [v, y₁, heq]⟩
    rw [edgeMult_comm hσ'p v u] at this; omega
  have hy2u : y₂.1 ≠ u := fun heq ↦ by
    have : 1 ≤ edgeMult σ' v u := by
      rw [edgeMult_eq_card_halfEdge]
      exact Finset.card_pos.mpr ⟨b₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_v.symm, heq⟩⟩
    rw [edgeMult_comm hσ'p v u] at this; omega
  have ha1b1 : a₁ ≠ b₁ := fun h ↦ huv (congrArg Sigma.fst h)
  have ha1y1 : a₁ ≠ y₁ := fun h ↦ hy1u (congrArg Sigma.fst h).symm
  have hx1b1 : x₁ ≠ b₁ := fun h ↦ hx1v (congrArg Sigma.fst h)
  have hx1y1 : x₁ ≠ y₁ := fun h ↦ h11 (congrArg Sigma.fst h)
  have hσ₁_a2 : σ₁ a₂ = x₂ :=
    switchPairing_apply_other hσ'p rfl rfl ha_ne.symm
      (fun h ↦ hx1u (ha_v.trans (congrArg Sigma.fst h)).symm)
      (fun h ↦ huv (ha_v.trans (congrArg Sigma.fst h)))
      (fun h ↦ hy1u (ha_v.trans (congrArg Sigma.fst h)).symm)
  have hσ₁_b2 : σ₁ b₂ = y₂ :=
    switchPairing_apply_other hσ'p rfl rfl
      (fun h ↦ huv (hb_v.trans (congrArg Sigma.fst h)).symm)
      (fun h ↦ hx1v (hb_v.trans (congrArg Sigma.fst h)).symm)
      hb_ne.symm
      (fun h ↦ hy1v (hb_v.trans (congrArg Sigma.fst h)).symm)
  have ha2b2 : a₂ ≠ b₂ := fun h ↦ huv (ha_v.trans ((congrArg Sigma.fst h).trans hb_v.symm))
  have ha2y2 : a₂ ≠ y₂ := fun h ↦ hy2u (ha_v.trans (congrArg Sigma.fst h)).symm
  have hx2b2 : x₂ ≠ b₂ := fun h ↦ hx2v ((congrArg Sigma.fst h).trans hb_v.symm)
  have hx2y2 : x₂ ≠ y₂ := fun h ↦ h22 (congrArg Sigma.fst h)
  have hσ₁_a1 : σ₁ a₁ = b₁ :=
    switchPairing_apply_fst rfl (fun h ↦ hx1u (congrArg Sigma.fst h.symm)) ha1b1
  have hσ₁_x1 : σ₁ x₁ = y₁ :=
    switchPairing_apply_thd (σ := σ') (b := x₁) (x := b₁) (y := y₁)
      rfl hx1y1.symm (fun h ↦ hy1v (congrArg Sigma.fst h))
  have hσ_a1 : σ a₁ = b₁ := by
    rw [switchPairing_apply_other hσ₁ hσ₁_a2 hσ₁_b2 ha_ne
      (fun h ↦ hx2u' (congrArg Sigma.fst h.symm))
      (fun h ↦ huv ((congrArg Sigma.fst h).trans hb_v.symm))
      (fun h ↦ hy2u (congrArg Sigma.fst h.symm)), hσ₁_a1]
  have hσ_a2 : σ a₂ = b₂ :=
    switchPairing_apply_fst hσ₁_a2 (fun h ↦ hx2u (congrArg Sigma.fst h.symm)) ha2b2
  have hσ_x1 : σ x₁ = y₁ := by
    rw [switchPairing_apply_other hσ₁ hσ₁_a2 hσ₁_b2
      (fun h ↦ hx1u ((congrArg Sigma.fst h).trans ha_v.symm))
      (fun h ↦ hx12 (congrArg Sigma.fst h))
      (fun h ↦ hx1v ((congrArg Sigma.fst h).trans hb_v.symm))
      (fun h ↦ h12 (congrArg Sigma.fst h)), hσ₁_x1]
  have hσ_x2 : σ x₂ = y₂ :=
    switchPairing_apply_thd (σ := σ₁) (b := x₂) (x := b₂) (y := y₂)
      hσ₁_b2 hx2y2.symm (fun h ↦ hy2v (congrArg Sigma.fst h))
  have hloop₁ : loopCount σ₁ = l := by
    have hlh := loopHalfEdgeCount_switchPairing hσ'p (a := a₁) (b := x₁) (x := b₁) (y := y₁)
      rfl rfl ha1b1 ha1y1 hx1b1 hx1y1
    have h2l' := two_mul_loopCount hσ'p
    have h2l₁ := two_mul_loopCount hσ₁
    change loopHalfEdgeCount σ₁ + (if u = x₁.1 then 2 else 0) + (if v = y₁.1 then 2 else 0) =
      loopHalfEdgeCount σ' + (if u = v then 2 else 0) + (if x₁.1 = y₁.1 then 2 else 0) at hlh
    simp only [hx1u.symm, hy1v.symm, huv, h11, ↓reduceIte] at hlh
    omega
  have hloop : loopCount σ = l := by
    have hlh := loopHalfEdgeCount_switchPairing hσ₁ (a := a₂) (b := x₂) (x := b₂) (y := y₂)
      hσ₁_a2 hσ₁_b2 ha2b2 ha2y2 hx2b2 hx2y2
    have h2l₁ := two_mul_loopCount hσ₁
    have h2l := two_mul_loopCount hσ
    rw [← ha_v, ← hb_v] at hlh
    change loopHalfEdgeCount σ + (if u = x₂.1 then 2 else 0) + (if v = y₂.1 then 2 else 0) =
      loopHalfEdgeCount σ₁ + (if u = v then 2 else 0) + (if x₂.1 = y₂.1 then 2 else 0) at hlh
    simp only [hx2u'.symm, hy2v'.symm, huv, h22, ↓reduceIte] at hlh
    omega
  have hmult_eq : ∀ w₁ w₂ : V,
      edgeMult σ w₁ w₂ + pairInd u x₁.1 w₁ w₂ + pairInd v y₁.1 w₁ w₂ +
        pairInd u x₂.1 w₁ w₂ + pairInd v y₂.1 w₁ w₂ =
      edgeMult σ' w₁ w₂ + 2 * pairInd u v w₁ w₂ +
        pairInd x₁.1 y₁.1 w₁ w₂ + pairInd x₂.1 y₂.1 w₁ w₂ := by
    intro w₁ w₂
    have he1 := edgeMult_switchPairing_pairInd hσ'p (a := a₁) (b := x₁) (x := b₁) (y := y₁)
      rfl rfl hx1u.symm hy1v.symm huv h11 ha1b1 ha1y1 hx1b1 hx1y1 w₁ w₂
    have he2 := edgeMult_switchPairing_pairInd hσ₁ (a := a₂) (b := x₂) (x := b₂) (y := y₂)
      hσ₁_a2 hσ₁_b2 hx2u.symm hy2v.symm (by rw [← ha_v, ← hb_v]; exact huv) h22
      ha2b2 ha2y2 hx2b2 hx2y2 w₁ w₂
    rw [← ha_v, ← hb_v] at he2
    change edgeMult σ₁ w₁ w₂ + pairInd u x₁.1 w₁ w₂ + pairInd v y₁.1 w₁ w₂ =
      edgeMult σ' w₁ w₂ + pairInd u v w₁ w₂ + pairInd x₁.1 y₁.1 w₁ w₂ at he1
    change edgeMult σ w₁ w₂ + pairInd u x₂.1 w₁ w₂ + pairInd v y₂.1 w₁ w₂ =
      edgeMult σ₁ w₁ w₂ + pairInd u v w₁ w₂ + pairInd x₂.1 y₂.1 w₁ w₂ at he2
    omega
  set m₁ := edgeMult σ' x₁.1 y₁.1
  set m₂ := edgeMult σ' x₂.1 y₂.1
  have hm1_le : m₁ ≤ 2 := edgeMult_le_two_of_excess_zero hσ'p htc' h11
  have hm2_le : m₂ ≤ 2 := edgeMult_le_two_of_excess_zero hσ'p htc' h22
  have hm_σ_uv : edgeMult σ u v = 2 := by
    have h := hmult_eq u v
    rw [pairInd_self u v, pairInd_eq_zero_of_ne (.inr hx1v.symm) (.inl hx1u.symm),
      pairInd_eq_zero_of_ne (.inl huv) (.inl hy1u.symm),
      pairInd_eq_zero_of_ne (.inr hx2v.symm) (.inl hx2u'.symm),
      pairInd_eq_zero_of_ne (.inl huv) (.inl hy2u.symm),
      pairInd_eq_zero_of_ne (.inl hx1u.symm) (.inl hy1u.symm),
      pairInd_eq_zero_of_ne (.inl hx2u'.symm) (.inl hy2u.symm), hm_uv] at h
    omega
  have hm_σ_1 : edgeMult σ x₁.1 y₁.1 = m₁ + 1 := by
    have h := hmult_eq x₁.1 y₁.1
    rw [pairInd_self x₁.1 y₁.1, pairInd_eq_zero_of_ne (.inl hx1u) (.inr hy1u),
      pairInd_eq_zero_of_ne (.inl hx1v) (.inl h11),
      pairInd_eq_zero_of_ne (.inl hx1u) (.inl hx12),
      pairInd_eq_zero_of_ne (.inl hx1v) (.inl h12),
      pairInd_eq_zero_of_ne (.inl hx1u) (.inl hx1v),
      pairInd_eq_zero_of_ne (.inl hx12) (.inl h12)] at h
    omega
  have hm_σ_2 : edgeMult σ x₂.1 y₂.1 = m₂ + 1 := by
    have h := hmult_eq x₂.1 y₂.1
    rw [pairInd_self x₂.1 y₂.1, pairInd_eq_zero_of_ne (.inl hx2u') (.inl hx12.symm),
      pairInd_eq_zero_of_ne (.inl hx2v) (.inl h21),
      pairInd_eq_zero_of_ne (.inl hx2u') (.inr hy2u),
      pairInd_eq_zero_of_ne (.inl hx2v) (.inl h22),
      pairInd_eq_zero_of_ne (.inl hx2u') (.inl hx2v),
      pairInd_eq_zero_of_ne (.inl hx12.symm) (.inl h21)] at h
    omega
  have hcomm_val : ∀ {a b w₁ w₂ : V} {k : ℕ}, edgeMult σ' a b = k →
      (w₁ = a ∧ w₂ = b) ∨ (w₁ = b ∧ w₂ = a) → edgeMult σ' w₁ w₂ = k := by
    rintro a b w₁ w₂ k h (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact (edgeMult_comm hσ'p w₁ w₂).trans h
  have hcomm_val_σ : ∀ {a b w₁ w₂ : V} {k : ℕ}, edgeMult σ a b = k →
      (w₁ = a ∧ w₂ = b) ∨ (w₁ = b ∧ w₂ = a) → edgeMult σ w₁ w₂ = k := by
    rintro a b w₁ w₂ k h (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact (edgeMult_comm hσ w₁ w₂).trans h
  have hpair_eval : ∀ w₁ w₂ : V, w₁ ≠ w₂ →
      (if 2 ≤ edgeMult σ w₁ w₂ then 1 else 0) =
        (if 2 ≤ edgeMult σ' w₁ w₂ then 1 else 0) + pairInd u v w₁ w₂ +
        (if m₁ = 1 then pairInd x₁.1 y₁.1 w₁ w₂ else 0) +
        (if m₂ = 1 then pairInd x₂.1 y₂.1 w₁ w₂ else 0) ∧
      edgeMult σ w₁ w₂ - 2 =
        (if m₁ = 2 then pairInd x₁.1 y₁.1 w₁ w₂ else 0) +
        (if m₂ = 2 then pairInd x₂.1 y₂.1 w₁ w₂ else 0) := fun w₁ w₂ hw ↦ by
    have hmeq := hmult_eq w₁ w₂
    have hle' := edgeMult_le_two_of_excess_zero hσ'p htc' hw
    by_cases cuv : (w₁ = u ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = u)
    · have hpuv : pairInd u v w₁ w₂ = 1 := by simp [pairInd, cuv]
      have hp1 : pairInd x₁.1 y₁.1 w₁ w₂ = 0 := by
        rcases cuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact pairInd_eq_zero_of_ne (.inl hx1u.symm) (.inl hy1u.symm)
        · exact pairInd_eq_zero_of_ne (.inl hx1v.symm) (.inl hy1v.symm)
      have hp2 : pairInd x₂.1 y₂.1 w₁ w₂ = 0 := by
        rcases cuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact pairInd_eq_zero_of_ne (.inl hx2u'.symm) (.inl hy2u.symm)
        · exact pairInd_eq_zero_of_ne (.inl hx2v.symm) (.inl hy2v'.symm)
      rw [hcomm_val_σ hm_σ_uv cuv, hcomm_val hm_uv cuv, hpuv, hp1, hp2]; simp
    · by_cases c1 : (w₁ = x₁.1 ∧ w₂ = y₁.1) ∨ (w₁ = y₁.1 ∧ w₂ = x₁.1)
      · have hpuv : pairInd u v w₁ w₂ = 0 := by simp [pairInd, cuv]
        have hp1 : pairInd x₁.1 y₁.1 w₁ w₂ = 1 := by simp [pairInd, c1]
        have hp2 : pairInd x₂.1 y₂.1 w₁ w₂ = 0 := by
          rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact pairInd_eq_zero_of_ne (.inl hx12) (.inl h12)
          · exact pairInd_eq_zero_of_ne (.inl h21.symm) (.inl hy12)
        rw [hcomm_val_σ hm_σ_1 c1, hcomm_val (k := m₁) rfl c1, hpuv, hp1, hp2]
        constructor <;> split_ifs <;> omega
      · by_cases c2 : (w₁ = x₂.1 ∧ w₂ = y₂.1) ∨ (w₁ = y₂.1 ∧ w₂ = x₂.1)
        · have hpuv : pairInd u v w₁ w₂ = 0 := by simp [pairInd, cuv]
          have hp1 : pairInd x₁.1 y₁.1 w₁ w₂ = 0 := by simp [pairInd, c1]
          have hp2 : pairInd x₂.1 y₂.1 w₁ w₂ = 1 := by simp [pairInd, c2]
          rw [hcomm_val_σ hm_σ_2 c2, hcomm_val (k := m₂) rfl c2, hpuv, hp1, hp2]
          constructor <;> split_ifs <;> omega
        · have hpuv : pairInd u v w₁ w₂ = 0 := by simp [pairInd, cuv]
          have hp1 : pairInd x₁.1 y₁.1 w₁ w₂ = 0 := by simp [pairInd, c1]
          have hp2 : pairInd x₂.1 y₂.1 w₁ w₂ = 0 := by simp [pairInd, c2]
          rw [hpuv, hp1, hp2] at hmeq ⊢
          have hrem : (edgeMult σ' w₁ w₂ = 1 ∧ edgeMult σ w₁ w₂ = 0) ∨
              edgeMult σ w₁ w₂ = edgeMult σ' w₁ w₂ := by
            by_cases hux1 : (w₁ = u ∧ w₂ = x₁.1) ∨ (w₁ = x₁.1 ∧ w₂ = u)
            · left; have := hcomm_val hm_ux1 hux1
              have : pairInd u x₁.1 w₁ w₂ = 1 := by simp [pairInd, hux1]
              omega
            · by_cases hvy1 : (w₁ = v ∧ w₂ = y₁.1) ∨ (w₁ = y₁.1 ∧ w₂ = v)
              · left; have := hcomm_val hm_vy1 hvy1
                have : pairInd v y₁.1 w₁ w₂ = 1 := by simp [pairInd, hvy1]
                omega
              · by_cases hux2 : (w₁ = u ∧ w₂ = x₂.1) ∨ (w₁ = x₂.1 ∧ w₂ = u)
                · left; have := hcomm_val hm_ux2' hux2
                  have : pairInd u x₂.1 w₁ w₂ = 1 := by simp [pairInd, hux2]
                  omega
                · by_cases hvy2 : (w₁ = v ∧ w₂ = y₂.1) ∨ (w₁ = y₂.1 ∧ w₂ = v)
                  · left; have := hcomm_val hm_vy2' hvy2
                    have : pairInd v y₂.1 w₁ w₂ = 1 := by simp [pairInd, hvy2]
                    omega
                  · right
                    simp only [pairInd, hux1, hvy1, hux2, hvy2, ↓reduceIte] at hmeq; omega
          rcases hrem with ⟨h1, h0⟩ | heq
          · rw [h1, h0]; simp
          · rw [heq]; simp; omega
  have hsum_pairInd : ∀ (a b : V), a ≠ b →
      ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2), pairInd a b q.1 q.2 = 2 := by
    intro a b hab
    have hrewrite : ∀ q : V × V, pairInd a b q.1 q.2 =
        if q = (a, b) ∨ q = (b, a) then 1 else 0 := fun ⟨w₁, w₂⟩ ↦ by
      simp [pairInd, Prod.mk.injEq]
    simp_rw [hrewrite, ← Finset.card_filter]
    have hset : ((Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2).filter
        fun q ↦ q = (a, b) ∨ q = (b, a)) = {(a, b), (b, a)} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ by rcases h with rfl | rfl <;> simp [hab, hab.symm]⟩
    rw [hset, Finset.card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
  have hdm : multiPairCount σ = p + (if m₁ = 1 then 1 else 0) + (if m₂ = 1 then 1 else 0) := by
    have h2m := two_mul_multiPairCount hσ
    have h2m' := two_mul_multiPairCount hσ'p
    have hord_eq : ∀ τ : Equiv.Perm (HalfEdge d), orderedMultiPairCount τ =
        ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
          if 2 ≤ edgeMult τ q.1 q.2 then 1 else 0 := fun τ ↦ by
      rw [orderedMultiPairCount_def, ← Finset.card_filter, Finset.filter_filter]
    rw [hord_eq σ] at h2m; rw [hord_eq σ'] at h2m'
    have hsum : ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
        (if 2 ≤ edgeMult σ q.1 q.2 then 1 else 0) =
        (∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
          if 2 ≤ edgeMult σ' q.1 q.2 then 1 else 0) +
        2 + (if m₁ = 1 then 2 else 0) + (if m₂ = 1 then 2 else 0) := by
      rw [Finset.sum_congr (s₁ := Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2)) rfl
        fun q hq ↦ (hpair_eval q.1 q.2 (Finset.mem_filter.mp hq).2).1,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsum_pairInd u v huv]
      have hs1 : ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
          (if m₁ = 1 then pairInd x₁.1 y₁.1 q.1 q.2 else 0) = if m₁ = 1 then 2 else 0 := by
        split_ifs <;> [exact hsum_pairInd x₁.1 y₁.1 h11; simp]
      have hs2 : ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
          (if m₂ = 1 then pairInd x₂.1 y₂.1 q.1 q.2 else 0) = if m₂ = 1 then 2 else 0 := by
        split_ifs <;> [exact hsum_pairInd x₂.1 y₂.1 h22; simp]
      rw [hs1, hs2]
    by_cases h1 : m₁ = 1 <;> by_cases h2 : m₂ = 1 <;> simp only [h1, h2, ↓reduceIte] at hsum ⊢ <;>
      omega
  have hdt : excessMultiCount σ = (if m₁ = 2 then 1 else 0) + (if m₂ = 2 then 1 else 0) := by
    have h2t := two_mul_excessMultiCount hσ
    rw [orderedExcessMultiCount_def] at h2t
    have hsum : ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2), (edgeMult σ q.1 q.2 - 2) =
        (if m₁ = 2 then 2 else 0) + (if m₂ = 2 then 2 else 0) := by
      rw [Finset.sum_congr (s₁ := Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2)) rfl
        fun q hq ↦ (hpair_eval q.1 q.2 (Finset.mem_filter.mp hq).2).2, Finset.sum_add_distrib]
      have hs1 : ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
          (if m₁ = 2 then pairInd x₁.1 y₁.1 q.1 q.2 else 0) = if m₁ = 2 then 2 else 0 := by
        split_ifs <;> [exact hsum_pairInd x₁.1 y₁.1 h11; simp]
      have hs2 : ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2),
          (if m₂ = 2 then pairInd x₂.1 y₂.1 q.1 q.2 else 0) = if m₂ = 2 then 2 else 0 := by
        split_ifs <;> [exact hsum_pairInd x₂.1 y₂.1 h22; simp]
      rw [hs1, hs2]
    rw [hsum] at h2t
    by_cases h1 : m₁ = 2 <;> by_cases h2 : m₂ = 2 <;> simp only [h1, h2, ↓reduceIte] at h2t ⊢ <;>
      omega
  exact ⟨hσ, hσ_a1, hσ_a2, hσ_x1, hσ_x2, hm_σ_uv, hm_σ_1, hm_σ_2, hm1_le, hm2_le, hloop, hdm, hdt⟩

/-- **Stage 2 switching lower bound (`p → p - 1`, `t = 0`)**: for `1 ≤ p`,
reverse-switching good pairs `((a₁, a₂), (b₁, b₂))` in `C(l, p - 1, 0)` maps injectively into
the six classes `C(l, p, 0)`, `C(l, p + 1, 0)`, `C(l, p + 2, 0)`, `C(l, p, 1)`, `C(l, p + 1, 1)`,
and `C(l, p, 2)`, yielding a two-sided companion to `card_pairingClass_multi_mul_le`. -/
theorem card_pairingClass_multi_mul_ge (d : V → ℕ) (l p : ℕ) (hp : 1 ≤ p) :
    #(pairingClass d l (p - 1) 0) *
        ((degFactorialTwo d) ^ 2 -
          (4 * (2 * l + 4 * (p - 1)) * Finset.univ.sup d * degFactorialTwo d +
            5 * (Finset.univ.sup d) ^ 2 * degFactorialTwo d +
            (Finset.univ.sup d) ^ 3 * degFactorialTwo d)) ≤
      #(pairingClass d l p 0) * (4 * p * (∑ w : V, d w) ^ 2) +
        #(pairingClass d l (p + 1) 0) * (32 * (p + 1) ^ 2 * ∑ w : V, d w) +
        #(pairingClass d l (p + 2) 0) * (64 * (p + 2) ^ 3) +
        #(pairingClass d l p 1) * (48 * p * ∑ w : V, d w) +
        #(pairingClass d l (p + 1) 1) * (288 * (p + 1) ^ 2) +
        #(pairingClass d l p 2) * (576 * p) := by
  set L := ∑ w : V, d w
  let C₀ := pairingClass d l (p - 1) 0
  let Same := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2
  let Rev (σ' : Equiv.Perm (HalfEdge d)) :=
    (Same ×ˢ Same).filter fun r : (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
      ((σ' r.1.1).1 ≠ r.1.1.1 ∧ edgeMult σ' r.1.1.1 (σ' r.1.1).1 = 1) ∧
      ((σ' r.1.2).1 ≠ r.1.2.1 ∧ edgeMult σ' r.1.2.1 (σ' r.1.2).1 = 1) ∧
      ((σ' r.2.1).1 ≠ r.2.1.1 ∧ edgeMult σ' r.2.1.1 (σ' r.2.1).1 = 1) ∧
      ((σ' r.2.2).1 ≠ r.2.2.1 ∧ edgeMult σ' r.2.2.1 (σ' r.2.2).1 = 1) ∧
      r.1.1.1 ≠ r.2.1.1 ∧ edgeMult σ' r.1.1.1 r.2.1.1 = 0 ∧
      (σ' r.1.1).1 ≠ (σ' r.2.1).1 ∧ (σ' r.1.1).1 ≠ (σ' r.2.2).1 ∧
      (σ' r.1.2).1 ≠ (σ' r.2.1).1 ∧ (σ' r.1.2).1 ≠ (σ' r.2.2).1
  let A := C₀.sigma Rev
  have hA_ge : #C₀ * ((degFactorialTwo d) ^ 2 -
        (4 * (2 * l + 4 * (p - 1)) * Finset.univ.sup d * degFactorialTwo d +
          5 * (Finset.univ.sup d) ^ 2 * degFactorialTwo d +
          (Finset.univ.sup d) ^ 3 * degFactorialTwo d)) ≤ #A := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hσ' ↦ card_revDoubleSwitch_ge hσ'
  let Dbl2 (σ : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ q.1).1 = (σ q.2).1 ∧ (σ q.1).1 ≠ q.1.1 ∧
      edgeMult σ q.1.1 (σ q.1).1 = 2
  let Mult (σ : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 ≠ x.1 ∧ 2 ≤ edgeMult σ x.1 (σ x).1
  let Exc (σ : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 ≠ x.1 ∧ 3 ≤ edgeMult σ x.1 (σ x).1
  let U : Finset (HalfEdge d) := Finset.univ
  let S00 := (pairingClass d l p 0).sigma fun σ ↦ Dbl2 σ ×ˢ (U ×ˢ U)
  let S10 := (pairingClass d l (p + 1) 0).sigma fun σ ↦ Dbl2 σ ×ˢ ((Mult σ ×ˢ U) ∪ (U ×ˢ Mult σ))
  let S20 := (pairingClass d l (p + 2) 0).sigma fun σ ↦ Dbl2 σ ×ˢ (Mult σ ×ˢ Mult σ)
  let S01 := (pairingClass d l p 1).sigma fun σ ↦ Dbl2 σ ×ˢ ((Exc σ ×ˢ U) ∪ (U ×ˢ Exc σ))
  let S11 := (pairingClass d l (p + 1) 1).sigma fun σ ↦
    Dbl2 σ ×ˢ ((Exc σ ×ˢ Mult σ) ∪ (Mult σ ×ˢ Exc σ))
  let S02 := (pairingClass d l p 2).sigma fun σ ↦ Dbl2 σ ×ˢ (Exc σ ×ˢ Exc σ)
  have hAS : #A ≤ #(S00 ∪ S10 ∪ S20 ∪ S01 ∪ S11 ∪ S02) := by
    refine Finset.card_le_card_of_injOn
      (fun r ↦ ⟨switchPairing (switchPairing r.1 (r.1 r.2.1.1) r.2.2.1) (r.1 r.2.1.2) r.2.2.2,
        ((r.2.1.1, r.2.1.2), (r.1 r.2.1.1, r.1 r.2.1.2))⟩) ?_ ?_
    · intro ⟨σ', ⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hr
      simp only [A, C₀, Rev, Same, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨hσ'mem, ⟨⟨ha_v, ha_ne⟩, ⟨hb_v, hb_ne⟩⟩,
        ⟨hx1u, hm_ux1⟩, ⟨hx2u, hm_ux2⟩, ⟨hy1v, hm_vy1⟩, ⟨hy2v, hm_vy2⟩,
        huv, hm_uv, h11, h12, h21, h22⟩
      obtain ⟨hσ, hσ_a1, hσ_a2, hσ_x1, hσ_x2, hm_σ_uv, hm_σ_1, hm_σ_2,
        hm1_le, hm2_le, hloop, hdm, hdt⟩ :=
        revDoubleSwitch_counts hp hσ'mem ha_v ha_ne hb_v hb_ne hx1u hm_ux1 hx2u hm_ux2
          hy1v hm_vy1 hy2v hm_vy2 huv hm_uv h11 h12 h21 h22
      set σ := switchPairing (switchPairing σ' (σ' a₁) b₁) (σ' a₂) b₂
      set m₁ := edgeMult σ' (σ' a₁).1 (σ' b₁).1
      set m₂ := edgeMult σ' (σ' a₂).1 (σ' b₂).1
      have ha_dbl : (a₁, a₂) ∈ Dbl2 σ := by
        simp only [Dbl2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ha_v, ha_ne, by rw [hσ_a1, hσ_a2]; exact hb_v,
          by rw [hσ_a1]; exact huv.symm, by rw [hσ_a1]; exact hm_σ_uv⟩
      have hx1_M : m₁ = 1 → σ' a₁ ∈ Mult σ := fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hσ_x1]; exact h11.symm, by rw [hσ_x1]; omega⟩
      have hx2_M : m₂ = 1 → σ' a₂ ∈ Mult σ := fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hσ_x2]; exact h22.symm, by rw [hσ_x2]; omega⟩
      have hx1_E : m₁ = 2 → σ' a₁ ∈ Exc σ := fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hσ_x1]; exact h11.symm, by rw [hσ_x1]; omega⟩
      have hx2_E : m₂ = 2 → σ' a₂ ∈ Exc σ := fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hσ_x2]; exact h22.symm, by rw [hσ_x2]; omega⟩
      refine Finset.mem_coe.mpr ?_
      change (⟨σ, ((a₁, a₂), (σ' a₁, σ' a₂))⟩ :
        Σ _ : Equiv.Perm (HalfEdge d), (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)) ∈ _
      have hcases : (m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2) ∧ (m₂ = 0 ∨ m₂ = 1 ∨ m₂ = 2) := by omega
      rcases hcases with ⟨h1 | h1 | h1, h2 | h2 | h2⟩
      · simp only [Finset.mem_union, S00, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          U, Finset.mem_univ, and_true]; exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
          ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩, ha_dbl⟩
      · simp only [Finset.mem_union, S10, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          U, Finset.mem_univ, true_and]; exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩, ha_dbl, Or.inr (hx2_M h2)⟩
      · simp only [Finset.mem_union, S01, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          U, Finset.mem_univ, true_and]; exact Or.inl <| Or.inl <| Or.inr
          ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩, ha_dbl, Or.inr (hx2_E h2)⟩
      · simp only [Finset.mem_union, S10, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          U, Finset.mem_univ, and_true]; exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩, ha_dbl, Or.inl (hx1_M h1)⟩
      · simp only [Finset.mem_union, S20, Finset.mem_sigma, mem_pairingClass, Finset.mem_product]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩, ha_dbl, hx1_M h1, hx2_M h2⟩
      · simp only [Finset.mem_union, S11, Finset.mem_sigma, mem_pairingClass, Finset.mem_product]
        exact Or.inl <| Or.inr ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩,
          ha_dbl, Or.inr ⟨hx1_M h1, hx2_E h2⟩⟩
      · simp only [Finset.mem_union, S01, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          U, Finset.mem_univ, and_true]; exact Or.inl <| Or.inl <| Or.inr
          ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩, ha_dbl, Or.inl (hx1_E h1)⟩
      · simp only [Finset.mem_union, S11, Finset.mem_sigma, mem_pairingClass, Finset.mem_product]
        exact Or.inl <| Or.inr ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩,
          ha_dbl, Or.inl ⟨hx1_E h1, hx2_M h2⟩⟩
      · simp only [Finset.mem_union, S02, Finset.mem_sigma, mem_pairingClass, Finset.mem_product]
        exact Or.inr ⟨⟨hσ, hloop, by simp [hdm, h1, h2], by simp [hdt, h1, h2]⟩,
          ha_dbl, hx1_E h1, hx2_E h2⟩
    · intro ⟨σ₁, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hr₁ ⟨σ₂, ⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ hr₂ hEq
      have hσeq : switchPairing (switchPairing σ₁ (σ₁ a₁) b₁) (σ₁ a₂) b₂ =
          switchPairing (switchPairing σ₂ (σ₂ a₁') b₁') (σ₂ a₂') b₂' :=
        (Sigma.mk.inj_iff.mp hEq).1
      rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2) with ⟨haeq, hxeq⟩
      rcases Prod.mk.inj haeq with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxeq with ⟨hx1eq, hx2eq⟩
      simp only [A, C₀, Rev, Same, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and] at hr₁ hr₂
      rcases hr₁ with ⟨hσ₁m, ⟨⟨ha_v, ha_ne⟩, ⟨hb1_v, hb1_ne⟩⟩,
        ⟨h1x1, h1m1⟩, ⟨h1x2, h1m2⟩, ⟨h1y1, h1my1⟩, ⟨h1y2, h1my2⟩,
        h1uv, h1muv, h111, h112, h121, h122⟩
      rcases hr₂ with ⟨hσ₂m, ⟨⟨_, _⟩, ⟨hb2_v, hb2_ne⟩⟩,
        ⟨h2x1, h2m1⟩, ⟨h2x2, h2m2⟩, ⟨h2y1, h2my1⟩, ⟨h2y2, h2my2⟩,
        h2uv, h2muv, h211, h212, h221, h222⟩
      have hb_1 := revDoubleSwitch_counts hp hσ₁m ha_v ha_ne hb1_v hb1_ne h1x1 h1m1 h1x2 h1m2
        h1y1 h1my1 h1y2 h1my2 h1uv h1muv h111 h112 h121 h122
      have hb_2 := revDoubleSwitch_counts hp hσ₂m ha_v ha_ne hb2_v hb2_ne h2x1 h2m1 h2x2 h2m2
        h2y1 h2my1 h2y2 h2my2 h2uv h2muv h211 h212 h221 h222
      have hb1eq : b₁ = b₁' := by rw [← hb_1.2.1, ← hb_2.2.1, hσeq]
      have hb2eq : b₂ = b₂' := by rw [← hb_1.2.2.1, ← hb_2.2.2.1, hσeq]
      subst hb1eq; subst hb2eq
      have hσ_eq : σ₁ = σ₂ := by
        have hstep := congrArg (fun τ ↦ switchPairing (switchPairing τ (σ₁ a₂) b₂) (σ₁ a₁) b₁) hσeq
        rw [switchPairing_involution, switchPairing_involution,
          hx1eq, hx2eq, switchPairing_involution, switchPairing_involution] at hstep
        exact hstep
      subst hσ_eq; rfl
  have hS_bound : ∀ {p' t' M : ℕ} {F : Equiv.Perm (HalfEdge d) → Finset (HalfEdge d × HalfEdge d)},
      (∀ σ ∈ pairingClass d l p' t', #(Dbl2 σ) * #(F σ) ≤ M) →
      #((pairingClass d l p' t').sigma fun σ ↦ Dbl2 σ ×ˢ F σ) ≤ #(pairingClass d l p' t') * M := by
    intro p' t' M F hF
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ hσ ↦ by rw [Finset.card_product]; exact hF σ hσ
  have hS00 : #S00 ≤ #(pairingClass d l p 0) * (4 * p * L ^ 2) := hS_bound fun σ hσ ↦ by
    rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, _⟩
    rw [Finset.card_product, Finset.card_univ, card_halfEdge, ← sq]
    exact Nat.mul_le_mul_right _ (hpc ▸ card_dbl2_le hσp)
  have hS10 : #S10 ≤ #(pairingClass d l (p + 1) 0) * (32 * (p + 1) ^ 2 * L) :=
    hS_bound fun σ hσ ↦ by
      rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, htc⟩
      have hM : #(Mult σ) = 4 * (p + 1) := by rw [card_halfEdge_multi_eq hσp, hpc, htc]; omega
      have hu := Finset.card_union_le (Mult σ ×ˢ U) (U ×ˢ Mult σ)
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, card_halfEdge, hM] at hu
      calc #(Dbl2 σ) * #((Mult σ ×ˢ U) ∪ (U ×ˢ Mult σ))
          ≤ (4 * (p + 1)) * (4 * (p + 1) * L + L * (4 * (p + 1))) :=
            Nat.mul_le_mul (hpc ▸ card_dbl2_le hσp) hu
        _ = 32 * (p + 1) ^ 2 * L := by ring
  have hS20 : #S20 ≤ #(pairingClass d l (p + 2) 0) * (64 * (p + 2) ^ 3) := hS_bound fun σ hσ ↦ by
    rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, htc⟩
    have hM : #(Mult σ) = 4 * (p + 2) := by rw [card_halfEdge_multi_eq hσp, hpc, htc]; omega
    rw [Finset.card_product, hM]
    calc #(Dbl2 σ) * (4 * (p + 2) * (4 * (p + 2)))
        ≤ (4 * (p + 2)) * (4 * (p + 2) * (4 * (p + 2))) :=
          Nat.mul_le_mul_right _ (hpc ▸ card_dbl2_le hσp)
      _ = 64 * (p + 2) ^ 3 := by ring
  have hS01 : #S01 ≤ #(pairingClass d l p 1) * (48 * p * L) := hS_bound fun σ hσ ↦ by
    rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, htc⟩
    have hE : #(Exc σ) ≤ 6 := by rw [← mul_one 6, ← htc]; exact card_halfEdge_excess_le hσp
    have hu := Finset.card_union_le (Exc σ ×ˢ U) (U ×ˢ Exc σ)
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, card_halfEdge] at hu
    have hu' : #((Exc σ ×ˢ U) ∪ (U ×ˢ Exc σ)) ≤ 12 * L := by
      have h1 : #(Exc σ) * L ≤ 6 * L := Nat.mul_le_mul_right _ hE
      have h2 : L * #(Exc σ) ≤ L * 6 := Nat.mul_le_mul_left _ hE
      change _ ≤ #(Exc σ) * L + L * #(Exc σ) at hu; linarith
    calc #(Dbl2 σ) * #((Exc σ ×ˢ U) ∪ (U ×ˢ Exc σ))
        ≤ (4 * p) * (12 * L) := Nat.mul_le_mul (hpc ▸ card_dbl2_le hσp) hu'
      _ = 48 * p * L := by ring
  have hS11 : #S11 ≤ #(pairingClass d l (p + 1) 1) * (288 * (p + 1) ^ 2) := hS_bound fun σ hσ ↦ by
    rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, htc⟩
    have hE : #(Exc σ) ≤ 6 := by rw [← mul_one 6, ← htc]; exact card_halfEdge_excess_le hσp
    have hM : #(Mult σ) ≤ 6 * (p + 1) := by rw [card_halfEdge_multi_eq hσp, hpc, htc]; omega
    have hu := Finset.card_union_le (Exc σ ×ˢ Mult σ) (Mult σ ×ˢ Exc σ)
    rw [Finset.card_product, Finset.card_product] at hu
    have hu' : #((Exc σ ×ˢ Mult σ) ∪ (Mult σ ×ˢ Exc σ)) ≤ 72 * (p + 1) := by
      have h1 := Nat.mul_le_mul hE hM; have h2 := Nat.mul_le_mul hM hE; linarith
    calc #(Dbl2 σ) * #((Exc σ ×ˢ Mult σ) ∪ (Mult σ ×ˢ Exc σ))
        ≤ (4 * (p + 1)) * (72 * (p + 1)) := Nat.mul_le_mul (hpc ▸ card_dbl2_le hσp) hu'
      _ = 288 * (p + 1) ^ 2 := by ring
  have hS02 : #S02 ≤ #(pairingClass d l p 2) * (576 * p) := hS_bound fun σ hσ ↦ by
    rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, htc⟩
    have hE : #(Exc σ) ≤ 12 := by have := card_halfEdge_excess_le hσp; rw [htc] at this; omega
    rw [Finset.card_product]
    calc #(Dbl2 σ) * (#(Exc σ) * #(Exc σ))
        ≤ (4 * p) * (12 * 12) := Nat.mul_le_mul (hpc ▸ card_dbl2_le hσp) (Nat.mul_le_mul hE hE)
      _ = 576 * p := by ring
  have hU : #(S00 ∪ S10 ∪ S20 ∪ S01 ∪ S11 ∪ S02) ≤ #S00 + #S10 + #S20 + #S01 + #S11 + #S02 :=
    (Finset.card_union_le _ _).trans <| Nat.add_le_add_right ((Finset.card_union_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right (Finset.card_union_le _ _) _)
          _) _) _
  change #C₀ * _ ≤ _; omega

end Stage2DoubleSwitch

end SimpleGraph
