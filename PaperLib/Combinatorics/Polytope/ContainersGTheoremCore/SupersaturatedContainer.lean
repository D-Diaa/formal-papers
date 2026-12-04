/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SupersaturatedScythe

import Mathlib.Tactic.Positivity

/-!
# Supersaturated Hypergraph Containers and Sparse Random Transference

Builds dense-balanced supersaturation, iterated supersaturated containers, and a log-free sparse
random transference theorem over `TauCeti.UniformHypergraph` on top of the weighted supersaturated
scythe container theorem (`SupersaturatedScythe`), strictly under standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.IsDenseBalancedSupersaturated` and monotonicity API
- `TauCeti.UniformHypergraph.largeFewEdgesProb`, `largeFewEdgesProb_nonneg`,
  `largeFewEdgesProb_mono_delta`
- `TauCeti.UniformHypergraph.exists_iterated_supersaturated_container`
- `TauCeti.UniformHypergraph.largeFewEdgesProb_le_of_div`, `largeFewEdgesProb_le`
- `TauCeti.UniformHypergraph.exists_nontrivial_isDenseBalancedSupersaturated_and_not`
- `TauCeti.UniformHypergraph.exists_nontrivial_largeFewEdgesProb_witness`
-/

open Finset
open scoped BigOperators

namespace PaperLib.UniformHypergraph
open PaperLib TauCeti TauCeti.UniformHypergraph

/-! ### Private multi-round iteration helpers -/

section IterationHelpers

private def stPair {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : Finset V → Finset V → Fin m → Finset V)
    (g : Finset V → (Fin m → Finset V) → Finset V) (I : Finset V) :
    ℕ → Finset V × Finset V
  | 0 => (univ, I)
  | ℓ + 1 =>
    let p := stPair f g I ℓ
    (g p.1 (f p.1 p.2), p.2 \ univ.biUnion (f p.1 p.2))

private def trC {V : Type*} [Fintype V] {m : ℕ}
    (g : Finset V → (Fin m → Finset V) → Finset V)
    (T : ℕ → Fin m → Finset V) : ℕ → Finset V
  | 0 => univ
  | ℓ + 1 => g (trC g T ℓ) (T ℓ)

private lemma trC_eq_stPair_fst {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : Finset V → Finset V → Fin m → Finset V)
    (g : Finset V → (Fin m → Finset V) → Finset V)
    (I : Finset V) (T : ℕ → Fin m → Finset V) :
    ∀ ℓ, (∀ j < ℓ, T j = f (stPair f g I j).1 (stPair f g I j).2) →
      trC g T ℓ = (stPair f g I ℓ).1
  | 0, _ => rfl
  | ℓ + 1, h => by
    rw [trC, stPair, trC_eq_stPair_fst f g I T ℓ fun j hj ↦ h j (by omega), h ℓ (by omega)]

private lemma iterate_stPair_props {V : Type*} [Fintype V] [DecidableEq V] {L m n : ℕ}
    (eLM : Fin L × Fin m ≃ Fin n)
    (fS : Finset V → Finset V → Fin m → Finset V)
    (gS : Finset V → (Fin m → Finset V) → Finset V)
    (Q : Finset V → Prop) (Φsz : ℕ → Finset V → Prop) (B : ℝ) (I : Finset V)
    (hQmono : ∀ {U₁ U₂}, U₁ ⊆ U₂ → Q U₂ → Q U₁) (hΦ0 : Φsz 0 univ)
    (hstep : ∀ ℓ (U J : Finset V), J ⊆ U → J ⊆ I →
      (∀ j, fS U J j ⊆ J) ∧ Pairwise (fun i j ↦ Disjoint (fS U J i) (fS U J j)) ∧
      (∀ j, (#(fS U J j) : ℝ) ≤ B) ∧ J \ univ.biUnion (fS U J) ⊆ gS U (fS U J) ∧
      gS U (fS U J) ⊆ U ∧
      (¬ Q U → Φsz ℓ U → Q (gS U (fS U J)) ∨ Φsz (ℓ + 1) (gS U (fS U J)))) :
    let F (k : Fin n) : Finset V :=
      let p := stPair fS gS I (eLM.symm k).1.1
      fS p.1 p.2 (eLM.symm k).2
    let C : Finset V :=
      trC gS (fun ℓ j ↦ if hℓ : ℓ < L then F (eLM (⟨ℓ, hℓ⟩, j)) else ∅) L
    (∀ k : Fin n, F k ⊆ I) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    (∀ k : Fin n, (#(F k) : ℝ) ≤ B) ∧ I \ univ.biUnion F ⊆ C ∧ (Q C ∨ Φsz L C) := by
  intro F C
  have hinv (ℓ : ℕ) :
      let p := stPair fS gS I ℓ
      p.2 ⊆ p.1 ∧ p.2 ⊆ I ∧
      I \ (range ℓ).biUnion (fun k ↦
        univ.biUnion (fS (stPair fS gS I k).1 (stPair fS gS I k).2)) ⊆ p.2 ∧
      (∀ k < ℓ, Disjoint
        (univ.biUnion (fS (stPair fS gS I k).1 (stPair fS gS I k).2)) p.2) ∧
      (Q p.1 ∨ Φsz ℓ p.1) := by
    induction ℓ with
    | zero =>
      simp only [stPair, range_zero, biUnion_empty, sdiff_empty]
      exact ⟨subset_univ _, Subset.rfl, Subset.rfl, fun _ hk ↦ by omega, Or.inr hΦ0⟩
    | succ ℓ ihℓ =>
      obtain ⟨hJsubU, hJsubI, hIrem, hdisjPrev, hsz⟩ := ihℓ
      obtain ⟨_, _, _, hremStep, hsubStep, hszStep⟩ := hstep ℓ _ _ hJsubU hJsubI
      refine ⟨hremStep, sdiff_subset.trans hJsubI, fun v hv ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · rcases mem_sdiff.mp hv with ⟨hvI, hvNot⟩
        rw [range_add_one, biUnion_insert, mem_union, not_or] at hvNot
        exact mem_sdiff.mpr ⟨hIrem (mem_sdiff.mpr ⟨hvI, hvNot.2⟩), hvNot.1⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (hdisjPrev k hlt).mono_right sdiff_subset
        · exact disjoint_sdiff_self_right
      · by_cases hQ : Q (stPair fS gS I ℓ).1
        · exact Or.inl (hQmono hsubStep hQ)
        · exact hszStep hQ (hsz.resolve_left hQ)
  have hstep_at (ℓ : ℕ) := hstep ℓ _ _ (hinv ℓ).1 (hinv ℓ).2.1
  have hge : C = (stPair fS gS I L).1 :=
    trC_eq_stPair_fst fS gS I _ L fun ℓ hℓ ↦ by ext j v; simp [hℓ, F]
  have hbiU : (range L).biUnion (fun k ↦
        univ.biUnion (fS (stPair fS gS I k).1 (stPair fS gS I k).2)) = univ.biUnion F := by
    ext v; simp only [mem_biUnion, mem_range, mem_univ, true_and, F]
    exact ⟨fun ⟨k, hk, j, hv⟩ ↦ ⟨eLM (⟨k, hk⟩, j), by simpa only [Equiv.symm_apply_apply] using hv⟩,
      fun ⟨k, hv⟩ ↦ ⟨(eLM.symm k).1.1, (eLM.symm k).1.2, (eLM.symm k).2, hv⟩⟩
  have hpair : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
    intro i j hij
    set pi := eLM.symm i; set pj := eLM.symm j
    have hpne : pi ≠ pj := fun h ↦ hij (eLM.symm.injective h)
    by_cases h1 : pi.1 = pj.1
    · change Disjoint (fS _ _ pi.2) (fS _ _ pj.2); rw [h1]
      exact (hstep_at pj.1.1).2.1 (fun h ↦ hpne (Prod.ext h1 h))
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt
      · exact ((hinv pj.1.1).2.2.2.1 pi.1.1 hlt).mono
          (subset_biUnion_of_mem (fS (stPair fS gS I pi.1.1).1 (stPair fS gS I pi.1.1).2)
            (mem_univ pi.2)) ((hstep_at pj.1.1).1 pj.2)
      · exact (((hinv pi.1.1).2.2.2.1 pj.1.1 hlt).mono
          (subset_biUnion_of_mem (fS (stPair fS gS I pj.1.1).1 (stPair fS gS I pj.1.1).2)
            (mem_univ pj.2)) ((hstep_at pi.1.1).1 pi.2)).symm
  exact ⟨fun k ↦ ((hstep_at (eLM.symm k).1.1).1 (eLM.symm k).2).trans
      (hinv (eLM.symm k).1.1).2.1,
    hpair, fun k ↦ (hstep_at (eLM.symm k).1.1).2.2.1 (eLM.symm k).2,
    hge ▸ hbiU ▸ (hinv L).2.2.1.trans (hinv L).1, hge ▸ (hinv L).2.2.2.2⟩

end IterationHelpers

/-! ### Dense-balanced supersaturation and sparse random transference -/

public section

section SupersaturatedTransference

/-- An `r`-uniform hypergraph `H` on `V` is **`(α₀, c₀, K, τ)`-dense-balanced supersaturated**
if every vertex subset `U` with `#U > α₀ * |V|` contains a subhypergraph `H_U ⊆ H.induce U` with
at least `c₀ * #H.edges` edges that is `(K, τ)`-codegree bounded on `V`. -/
def IsDenseBalancedSupersaturated {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (α₀ c₀ K τ : ℝ) : Prop :=
  ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
    ∃ H_U : UniformHypergraph r V,
      H_U.edges ⊆ (H.induce U).edges ∧ c₀ * (#H.edges : ℝ) ≤ (#H_U.edges : ℝ) ∧
      H_U.IsCodegreeBounded K τ

/-- Definitional equality unfolding `IsDenseBalancedSupersaturated H α₀ c₀ K τ`. -/
lemma isDenseBalancedSupersaturated_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (α₀ c₀ K τ : ℝ) :
    IsDenseBalancedSupersaturated H α₀ c₀ K τ =
      ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
        ∃ H_U : UniformHypergraph r V,
          H_U.edges ⊆ (H.induce U).edges ∧ c₀ * (#H.edges : ℝ) ≤ (#H_U.edges : ℝ) ∧
          H_U.IsCodegreeBounded K τ := by rfl

/-- Equivalence characterization of `IsDenseBalancedSupersaturated H α₀ c₀ K τ`. -/
@[grind =] lemma isDenseBalancedSupersaturated_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α₀ c₀ K τ : ℝ} :
    IsDenseBalancedSupersaturated H α₀ c₀ K τ ↔
      ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
        ∃ H_U : UniformHypergraph r V,
          H_U.edges ⊆ (H.induce U).edges ∧ c₀ * (#H.edges : ℝ) ≤ (#H_U.edges : ℝ) ∧
          H_U.IsCodegreeBounded K τ := Iff.rfl

/-- Increasing `τ` preserves `IsDenseBalancedSupersaturated` when `0 ≤ K` and `0 ≤ τ₁`. -/
lemma IsDenseBalancedSupersaturated.mono_tau {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α₀ c₀ K τ₁ τ₂ : ℝ}
    (h : IsDenseBalancedSupersaturated H α₀ c₀ K τ₁)
    (hK : 0 ≤ K) (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    IsDenseBalancedSupersaturated H α₀ c₀ K τ₂ := fun U hU ↦
  let ⟨H_U, hsub, hcard, hbdd⟩ := h U hU
  ⟨H_U, hsub, hcard, hbdd.mono_tau hK hτ₁ hτ⟩

/-- Increasing `K` preserves `IsDenseBalancedSupersaturated` when `0 ≤ τ`. -/
lemma IsDenseBalancedSupersaturated.mono_const {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α₀ c₀ K₁ K₂ τ : ℝ}
    (h : IsDenseBalancedSupersaturated H α₀ c₀ K₁ τ) (hK : K₁ ≤ K₂) (hτ : 0 ≤ τ) :
    IsDenseBalancedSupersaturated H α₀ c₀ K₂ τ := fun U hU ↦
  let ⟨H_U, hsub, hcard, hbdd⟩ := h U hU
  ⟨H_U, hsub, hcard, hbdd.mono_const hK hτ⟩

/-- Decreasing `c₀` preserves `IsDenseBalancedSupersaturated`. -/
lemma IsDenseBalancedSupersaturated.mono_density {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α₀ c₁ c₂ K τ : ℝ}
    (h : IsDenseBalancedSupersaturated H α₀ c₂ K τ) (hc : c₁ ≤ c₂) :
    IsDenseBalancedSupersaturated H α₀ c₁ K τ := fun U hU ↦
  let ⟨H_U, hsub, hcard, hbdd⟩ := h U hU
  ⟨H_U, hsub, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hcard, hbdd⟩

/-- Probability under `p`-Bernoulli vertex sampling `Vp ⊆ univ` that `Vp` contains a vertex subset
`I` of size at least `β * p * |V|` inducing at most `δ * p ^ r * #H.edges` hyperedges of `H`. -/
noncomputable def largeFewEdgesProb {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (p β δ : ℝ) : ℝ :=
  ∑ Vp ∈ (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
      I ⊆ Vp ∧ β * p * (Fintype.card V : ℝ) ≤ (#I : ℝ) ∧
      (#(H.induce I).edges : ℝ) ≤ δ * p ^ r * (#H.edges : ℝ)),
    Finset.bernoulliWeight p (univ : Finset V) Vp

/-- Definitional equality unfolding `largeFewEdgesProb H p β δ`. -/
lemma largeFewEdgesProb_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (p β δ : ℝ) :
    largeFewEdgesProb H p β δ =
      ∑ Vp ∈ (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
          I ⊆ Vp ∧ β * p * (Fintype.card V : ℝ) ≤ (#I : ℝ) ∧
          (#(H.induce I).edges : ℝ) ≤ δ * p ^ r * (#H.edges : ℝ)),
        Finset.bernoulliWeight p (univ : Finset V) Vp := by rfl

/-- `largeFewEdgesProb` is nonnegative for `p ∈ [0, 1]`. -/
lemma largeFewEdgesProb_nonneg {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (β δ : ℝ) :
    0 ≤ largeFewEdgesProb H p β δ :=
  sum_nonneg fun Vp _ ↦ Finset.bernoulliWeight_nonneg hp0 hp1 univ Vp

/-- `largeFewEdgesProb` is monotone in the edge-density threshold `δ` for `p ∈ [0, 1]`. -/
lemma largeFewEdgesProb_mono_delta {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (β : ℝ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    largeFewEdgesProb H p β δ₁ ≤ largeFewEdgesProb H p β δ₂ := by
  rw [largeFewEdgesProb_def, largeFewEdgesProb_def]
  refine sum_le_sum_of_subset_of_nonneg (fun Vp hVp ↦ ?_)
    fun Vp _ _ ↦ Finset.bernoulliWeight_nonneg hp0 hp1 univ Vp
  rcases mem_filter.mp hVp with ⟨hVpU, I, hIVp, hIc, hIe⟩
  exact mem_filter.mpr ⟨hVpU, I, hIVp, hIc,
    hIe.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (pow_nonneg hp0 r)) (Nat.cast_nonneg _))⟩

private lemma card_shrunk_dense {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H_U : UniformHypergraph r V} {U C' : Finset V} {K τ : ℝ}
    (hr : 1 ≤ r) (hK : 0 < K) (hne : H_U.edges.Nonempty)
    (hUsub : ∀ e ∈ H_U.edges, e ⊆ U) (hCsub : C' ⊆ U) (hbdd : H_U.IsCodegreeBounded K τ)
    (hind : (#(H_U.induce C').edges : ℝ) ≤ (1 / 2) * (#H_U.edges : ℝ)) :
    (#C' : ℝ) ≤ (#U : ℝ) - (Fintype.card V : ℝ) / (2 * K) := by
  have hEpos : (0 : ℝ) < (#H_U.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hloss : #H_U.edges - #(H_U.induce C').edges ≤ ∑ v ∈ U \ C', H_U.codegree {v} := by
    have hdiff : #H_U.edges - #(H_U.induce C').edges = #(H_U.edges.filter fun e ↦ ¬ e ⊆ C') := by
      have h1 := card_filter_add_card_filter_not (s := H_U.edges) (fun e ↦ e ⊆ C')
      rw [edges_induce] at *; omega
    rw [hdiff]
    have hsub : (H_U.edges.filter fun e ↦ ¬ e ⊆ C') ⊆
        (U \ C').biUnion fun v ↦ H_U.edges.filter ({v} ⊆ ·) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, hnot⟩; obtain ⟨v, hve, hvC⟩ := not_subset.mp hnot
      exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨hUsub e heH hve, hvC⟩,
        mem_filter.mpr ⟨heH, singleton_subset_iff.mpr hve⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans_eq (by simp [codegree_def]))
  have hloss_r : (#H_U.edges : ℝ) - (#(H_U.induce C').edges : ℝ) ≤
      ∑ v ∈ U \ C', (H_U.codegree {v} : ℝ) := by
    have hle : #(H_U.induce C').edges ≤ #H_U.edges := by rw [edges_induce]; exact card_filter_le _ _
    rw [← Nat.cast_sub hle, ← Nat.cast_sum]; exact_mod_cast hloss
  have hdeg : (∑ v ∈ U \ C', (H_U.codegree {v} : ℝ)) * (Fintype.card V : ℝ) ≤
      (#(U \ C') : ℝ) * (K * (#H_U.edges : ℝ)) := by
    rw [sum_mul]; exact (sum_le_sum fun v _ ↦ by
      simpa using (isCodegreeBounded_iff.mp hbdd) 1 le_rfl hr {v} (card_singleton v)).trans_eq
      (by simp)
  have hdiff_lb : (Fintype.card V : ℝ) / (2 * K) ≤ (#(U \ C') : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] :
      (Fintype.card V : ℝ) * (#H_U.edges : ℝ) ≤
        (#(U \ C') : ℝ) * (2 * K) * (#H_U.edges : ℝ)) hEpos
  have hc : (#(U \ C') : ℝ) + (#C' : ℝ) = (#U : ℝ) := mod_cast card_sdiff_add_card_eq_card hCsub
  linarith

private lemma mul_mul_log_div_le_sq {A x L B : ℝ} (hA : 0 < A) (hx : 0 < x) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hsq : 4 * L ^ 2 * (A * x) ≤ B ^ 2) : L * (x * Real.log (A / x)) ≤ B := by
  have hlog : Real.log (A / x) ≤ 2 * Real.sqrt (A / x) := by
    have h2 : Real.log (A / x) = 2 * Real.log (Real.sqrt (A / x)) := by
      conv_lhs => rw [(Real.sq_sqrt (div_pos hA hx).le).symm]
      rw [Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hA hx))]
  have hxlog : x * Real.log (A / x) ≤ 2 * Real.sqrt (A * x) :=
    (mul_le_mul_of_nonneg_left hlog hx.le).trans_eq <| by
      rw [show x * (2 * Real.sqrt (A / x)) = 2 * Real.sqrt (x ^ 2 * (A / x)) by
        rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le, mul_left_comm]]
      exact congrArg (2 * Real.sqrt ·) (by field_simp [hx.ne'])
  have hsqrt : 2 * L * Real.sqrt (A * x) ≤ B := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * L), ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (by linarith)
  linarith [mul_le_mul_of_nonneg_left hxlog hL]

private lemma sum_biUnion_le_nonneg {ι β : Type*} [DecidableEq β] (s : Finset ι)
    (g : ι → Finset β) {w : β → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion g, w x ≤ ∑ i ∈ s, ∑ x ∈ g i, w x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := w),
      sum_nonneg fun x (_ : x ∈ g a ∩ s.biUnion g) ↦ hw x]

/-- **Iterated supersaturated container theorem**: for `2 ≤ r`, `0 < c₀`, `1 ≤ K`,
every `(α₀, c₀, K, τ)`-dense-balanced supersaturated nonempty `r`-uniform hypergraph admits a
pairwise-disjoint fingerprint tuple `Φ I : Fin M → Finset V` (with `M = ⌈2 * K⌉₊ * (D + 1)`) and
container `Cf (Φ I)` of size at most `α₀ * |V|` covering `I \ univ.biUnion (Φ I)` for every `I`
with at most `δ * τ ^ r * #H.edges` induced edges. -/
theorem exists_iterated_supersaturated_container.{u} {r : ℕ} (hr : 2 ≤ r) {c₀ K : ℝ}
    (hc0 : 0 < c₀) (hK : 1 ≤ K) :
    ∃ (M : ℕ) (C δ : ℝ), 1 ≤ M ∧ 0 < C ∧ 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {α₀ τ : ℝ},
        0 < α₀ → 0 < τ → H.edges.Nonempty →
        IsDenseBalancedSupersaturated H α₀ c₀ K τ →
        ∃ (Φ : Finset V → Fin M → Finset V) (Cf : (Fin M → Finset V) → Finset V),
          ∀ I : Finset V,
            (#(H.induce I).edges : ℝ) ≤ δ * τ ^ r * (#H.edges : ℝ) →
            (∀ j : Fin M, Φ I j ⊆ I) ∧
            Pairwise (fun i j ↦ Disjoint (Φ I i) (Φ I j)) ∧
            (∀ j : Fin M, (#(Φ I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
            I \ univ.biUnion (Φ I) ⊆ Cf (Φ I) ∧
            (#(Cf (Φ I)) : ℝ) ≤ α₀ * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨D, C₀, δ₀, hC₀, hδ₀, hcont⟩ :=
    exists_supersaturated_uniformHypergraph_container.{u} (by omega : 1 ≤ r)
      (by linarith : 0 < K) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let L : ℕ := ⌈2 * K⌉₊
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  let M : ℕ := L * (D + 1)
  refine ⟨M, C₀, δ₀ * c₀, Nat.mul_pos hL1 (Nat.succ_pos D), hC₀, mul_pos hδ₀ hc0,
    fun {V} _ _ H {α₀} {τ} hα0 hτ hne hsup ↦ ?_⟩
  have hstep_ex (U : Finset V) :
      ∃ (fU : Finset V → Fin (D + 1) → Finset V) (gU : (Fin (D + 1) → Finset V) → Finset V),
        α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
          ∀ J : Finset V, J ⊆ U →
            (#(H.induce J).edges : ℝ) ≤ (δ₀ * c₀) * τ ^ r * (#H.edges : ℝ) →
            (∀ j, fU J j ⊆ J) ∧ Pairwise (fun i j ↦ Disjoint (fU J i) (fU J j)) ∧
            (∀ j, (#(fU J j) : ℝ) ≤ C₀ * τ * (Fintype.card V : ℝ)) ∧
            J \ univ.biUnion (fU J) ⊆ gU (fU J) ∧ gU (fU J) ⊆ U ∧
            (#(gU (fU J)) : ℝ) ≤ (#U : ℝ) - (Fintype.card V : ℝ) / (2 * K) := by
    by_cases hU : α₀ * (Fintype.card V : ℝ) < (#U : ℝ)
    · obtain ⟨H_U, hHU_sub, hHU_card, hHU_bdd⟩ := hsup U hU
      have hHU_ne : H_U.edges.Nonempty := by
        rw [← card_pos]
        exact_mod_cast (mul_pos hc0 (Nat.cast_pos.mpr (card_pos.mpr hne))).trans_le hHU_card
      obtain ⟨F_U, C_U, hFC⟩ := hcont H_U hτ hHU_ne hHU_bdd
      refine ⟨F_U, fun T ↦ U ∩ C_U T, fun _ J hJU hJ ↦ ?_⟩
      have hJ_HU : (#(H_U.induce J).edges : ℝ) ≤ δ₀ * τ ^ r * (#H_U.edges : ℝ) := by
        have hsubE : (H_U.induce J).edges ⊆ (H.induce J).edges := fun e he ↦ by
          rw [mem_induce_edges_iff] at he ⊢
          exact ⟨(mem_induce_edges_iff.mp (hHU_sub he.1)).1, he.2⟩
        calc (#(H_U.induce J).edges : ℝ)
            ≤ (#(H.induce J).edges : ℝ) := mod_cast card_le_card hsubE
          _ ≤ (δ₀ * c₀) * τ ^ r * (#H.edges : ℝ) := hJ
          _ = δ₀ * τ ^ r * (c₀ * (#H.edges : ℝ)) := by ring
          _ ≤ δ₀ * τ ^ r * (#H_U.edges : ℝ) := mul_le_mul_of_nonneg_left hHU_card (by positivity)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hFC J hJ_HU
      have hind_inter : (#(H_U.induce (U ∩ C_U (F_U J))).edges : ℝ) ≤ (1 / 2) * (#H_U.edges : ℝ) :=
        (Nat.cast_le.mpr (card_le_card fun e he ↦ by
          rw [mem_induce_edges_iff] at he ⊢; exact ⟨he.1, he.2.trans inter_subset_right⟩)).trans h5
      exact ⟨h1, h2, h3, subset_inter (sdiff_subset.trans hJU) h4, inter_subset_left,
        card_shrunk_dense (by omega) (by linarith) hHU_ne
          (fun e he ↦ (mem_induce_edges_iff.mp (hHU_sub he)).2)
          inter_subset_left hHU_bdd hind_inter⟩
    · exact ⟨fun _ _ ↦ ∅, fun _ ↦ U, fun h ↦ absurd h hU⟩
  let fS (U J : Finset V) : Fin (D + 1) → Finset V :=
    if α₀ * (Fintype.card V : ℝ) < (#U : ℝ) then (hstep_ex U).choose J else fun _ ↦ ∅
  let gS (U : Finset V) (T : Fin (D + 1) → Finset V) : Finset V :=
    if α₀ * (Fintype.card V : ℝ) < (#U : ℝ) then (hstep_ex U).choose_spec.choose T else U
  let eLM : Fin L × Fin (D + 1) ≃ Fin M := finProdFinEquiv
  let Φ (I : Finset V) (k : Fin M) : Finset V :=
    let p := stPair fS gS I (eLM.symm k).1.1
    fS p.1 p.2 (eLM.symm k).2
  let Cf (T : Fin M → Finset V) : Finset V :=
    trC gS (fun ℓ j ↦ if hℓ : ℓ < L then T (eLM (⟨ℓ, hℓ⟩, j)) else ∅) L
  refine ⟨Φ, Cf, fun I hI ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := iterate_stPair_props eLM fS gS
    (fun U ↦ (#U : ℝ) ≤ α₀ * (Fintype.card V : ℝ))
    (fun ℓ U ↦ (#U : ℝ) ≤ (1 - (ℓ : ℝ) / (2 * K)) * (Fintype.card V : ℝ))
    (C₀ * τ * (Fintype.card V : ℝ)) I
    (fun hsubU hle ↦ (Nat.cast_le.mpr (card_le_card hsubU)).trans hle) (by simp)
    (fun ℓ U J hJU hJI ↦ by
      by_cases hU : α₀ * (Fintype.card V : ℝ) < (#U : ℝ)
      · have hJle : (#(H.induce J).edges : ℝ) ≤ (δ₀ * c₀) * τ ^ r * (#H.edges : ℝ) :=
          (Nat.cast_le.mpr (card_le_card fun e he ↦ by
            rw [mem_induce_edges_iff] at he ⊢; exact ⟨he.1, he.2.trans hJI⟩)).trans hI
        obtain ⟨s1, s2, s3, s4, s5, s6⟩ := (hstep_ex U).choose_spec.choose_spec hU J hJU hJle
        simp only [fS, gS, hU, ↓reduceIte]
        refine ⟨s1, s2, s3, s4, s5, fun _ hsz ↦ Or.inr ?_⟩
        push_cast
        have hring : (1 - (ℓ : ℝ) / (2 * K)) * (Fintype.card V : ℝ) -
            (Fintype.card V : ℝ) / (2 * K) =
            (1 - ((ℓ : ℝ) + 1) / (2 * K)) * (Fintype.card V : ℝ) := by
          field_simp [(show (2 * K : ℝ) ≠ 0 by linarith)]; ring
        linarith
      · simp only [fS, gS, hU, ↓reduceIte]
        exact ⟨fun _ ↦ empty_subset _, fun _ _ _ ↦ disjoint_empty_left _,
          fun _ ↦ by rw [card_empty, Nat.cast_zero]; positivity,
          sdiff_subset.trans hJU, Subset.rfl, fun hQ _ ↦ absurd (not_lt.mp hU) hQ⟩)
  refine ⟨h1, h2, h3, h4, h5.elim id fun hle ↦ ?_⟩
  have hnonpos : 1 - (L : ℝ) / (2 * K) ≤ 0 := by
    rw [sub_nonpos, one_le_div (by linarith : (0 : ℝ) < 2 * K)]; exact Nat.le_ceil (2 * K)
  exact (hle.trans (mul_nonpos_of_nonpos_of_nonneg hnonpos (Nat.cast_nonneg _))).trans
    (by positivity)

/-- **Supersaturated sparse random transference (at scaled codegree parameter `p / C`)**:
for `2 ≤ r`, `α₀ > 0`, `c₀ > 0`, `K ≥ 1`, and `γ ∈ (0, 1 - α₀)`, there exist `C, δ > 0` such that
every nonempty `(α₀, c₀, K, p / C)`-dense-balanced supersaturated `r`-uniform hypergraph `H`
satisfies `largeFewEdgesProb H p (α₀ + γ) δ ≤ exp (-(γ ^ 2 / 12) * p * |V|)` for all
`p ∈ (0, 1]`. -/
theorem largeFewEdgesProb_le_of_div.{u} {r : ℕ} (hr : 2 ≤ r) {α₀ c₀ K γ : ℝ}
    (hα0 : 0 < α₀) (hc0 : 0 < c₀) (hK : 1 ≤ K) (hγ0 : 0 < γ) (hγα : γ < 1 - α₀) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {p : ℝ},
        H.edges.Nonempty → 0 < p → p ≤ 1 →
        IsDenseBalancedSupersaturated H α₀ c₀ K (p / C) →
        largeFewEdgesProb H p (α₀ + γ) δ ≤
          Real.exp (-(γ ^ 2 / 12) * p * (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨M, C₀, δ₀, hM1, hC₀, hδ₀, htree⟩ :=
    exists_iterated_supersaturated_container.{u} hr hc0 hK
  let A : ℝ := Real.exp 1 * (2 : ℝ) ^ M
  let C : ℝ := max (2 * C₀) (max (2 * (M : ℝ) * C₀ / γ)
    (2304 * (M : ℝ) ^ 2 * A * C₀ / γ ^ 4))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := δ₀ / C ^ r
  refine ⟨C, δ, hC, div_pos hδ₀ (pow_pos hC r), fun {V} _ _ H {p} hne hp0 hp1 hsup ↦ ?_⟩
  let τ : ℝ := p / C; have hτ0 : 0 < τ := div_pos hp0 hC
  obtain ⟨Φ, Cf, hΦ⟩ := htree H hα0 hτ0 hne hsup
  let rStar := ⌊C₀ * τ * (Fintype.card V : ℝ)⌋₊
  have hCτ_eq : C * τ = p := mul_div_cancel₀ p hC.ne'
  have hMτ : (M : ℝ) * C₀ * τ ≤ (γ / 2) * p := by
    have hmul : γ * ((2 * (M : ℝ) * C₀ / γ) * τ) = 2 * (M : ℝ) * C₀ * τ := by
      field_simp [hγ0.ne']
    have hleC : 2 * (M : ℝ) * C₀ / γ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hleC hτ0.le).trans_eq hCτ_eq) hγ0.le]
  have hMr : ((M * rStar : ℕ) : ℝ) ≤ (γ / 2) * p * (Fintype.card V : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le (a := C₀ * τ * (Fintype.card V : ℝ))
      (by positivity)) (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_right hMτ (Nat.cast_nonneg (Fintype.card V))]
  let D : Finset (Fin M → Finset V) :=
    (Fintype.piFinset fun _ : Fin M ↦ powersetLe (univ : Finset V) rStar).filter
      fun R ↦ IsDisjointIncrementTuple M rStar R ∧ (#(Cf R) : ℝ) ≤ α₀ * (Fintype.card V : ℝ)
  let Mf : (Fin M → Finset V) → Finset (Fin M → Finset V) := fun _ ↦ {fun _ ↦ ∅}
  let cell (R : Fin M → Finset V) : Finset (Finset V) :=
    (univ : Finset V).powerset.filter fun Vp ↦ univ.biUnion R ⊆ Vp ∧
      (α₀ + γ / 2) * p * (Fintype.card V : ℝ) ≤ (#((Cf R \ univ.biUnion R) ∩ Vp) : ℝ)
  have hcov : (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
        I ⊆ Vp ∧ (α₀ + γ) * p * (Fintype.card V : ℝ) ≤ (#I : ℝ) ∧
        (#(H.induce I).edges : ℝ) ≤ δ * p ^ r * (#H.edges : ℝ)) ⊆
      D.biUnion cell := fun Vp hVp ↦ by
    rcases mem_filter.mp hVp with ⟨hVpV, I, hIVp, hIc, hIe⟩
    have hIe' : (#(H.induce I).edges : ℝ) ≤ δ₀ * τ ^ r * (#H.edges : ℝ) := by
      have heq : δ * p ^ r = δ₀ * τ ^ r := by dsimp only [δ, τ]; rw [div_pow]; field_simp [hC.ne']
      rwa [← heq]
    obtain ⟨hΦsub, hΦdisj, hΦcard, hΦcont, hCfcard⟩ := hΦ I hIe'
    have hRcard : ∀ i : Fin M, #(Φ I i) ≤ rStar := fun i ↦ Nat.le_floor (hΦcard i)
    have hR : IsDisjointIncrementTuple M rStar (Φ I) :=
      isDisjointIncrementTuple_iff.mpr ⟨hΦdisj, hRcard⟩
    have hSI : univ.biUnion (Φ I) ⊆ I := biUnion_subset.mpr fun i _ ↦ hΦsub i
    have hSc : (#(univ.biUnion (Φ I)) : ℝ) ≤ (M * rStar : ℕ) := Nat.cast_le.mpr <|
      card_biUnion_le.trans ((sum_le_sum fun i _ ↦ hRcard i).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
    have hsub : I \ univ.biUnion (Φ I) ⊆ (Cf (Φ I) \ univ.biUnion (Φ I)) ∩ Vp :=
      fun _ hx ↦ mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨hΦcont hx, (mem_sdiff.mp hx).2⟩, hIVp (mem_sdiff.mp hx).1⟩
    have hadd : (#(I \ univ.biUnion (Φ I)) : ℝ) + (#(univ.biUnion (Φ I)) : ℝ) = #I :=
      mod_cast card_sdiff_add_card_eq_card hSI
    exact mem_biUnion.mpr ⟨Φ I, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        mem_powersetLe.mpr ⟨subset_univ _, hRcard i⟩, hR, hCfcard⟩,
      mem_filter.mpr ⟨hVpV, hSI.trans hIVp,
        by linarith [Nat.cast_le (α := ℝ).mpr (card_le_card hsub)]⟩⟩
  have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ M := by simpa using pow_le_pow_right₀ (by norm_num) hM1
  have hθu : C₀ * τ ≤ (2 : ℝ) ^ M * p := by
    nlinarith [(mul_le_mul_of_nonneg_right (le_max_left _ _ : 2 * C₀ ≤ C) hτ0.le).trans_eq hCτ_eq]
  have hbw : ∀ Vp : Finset V, 0 ≤ Finset.bernoulliWeight p (univ : Finset V) Vp :=
    Finset.bernoulliWeight_nonneg hp0.le hp1 univ
  rw [largeFewEdgesProb_def]
  have hfilt : ∑ Vp ∈ (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
        I ⊆ Vp ∧ (α₀ + γ) * p * (Fintype.card V : ℝ) ≤ (#I : ℝ) ∧
        (#(H.induce I).edges : ℝ) ≤ δ * p ^ r * (#H.edges : ℝ)),
      Finset.bernoulliWeight p univ Vp ≤
      ∑ R ∈ D, ∑ _μ ∈ Mf R,
        (if (#(Cf R) : ℝ) ≤ α₀ * (Fintype.card V : ℝ) then
          ∑ Vp ∈ cell R, Finset.bernoulliWeight p univ Vp else 0) := by
    refine (sum_le_sum_of_subset_of_nonneg hcov fun Vp _ _ ↦ hbw Vp).trans ?_
    refine (sum_biUnion_le_nonneg D cell hbw).trans (sum_le_sum fun R hR ↦ ?_)
    have hCfr : (#(Cf R) : ℝ) ≤ α₀ * (Fintype.card V : ℝ) := (mem_filter.mp hR).2.2
    simp only [Mf, sum_singleton, hCfr, ↓reduceIte, le_rfl]
  have hsum_le := sum_disjointIncrement_mul_le (D := D) (Mf := Mf)
    (fun _ hR ↦ (mem_filter.mp hR).2.1) (mul_pos hC₀ hτ0) hp0.le hθu (Real.exp_nonneg _)
    (fun _ _ ↦ by simp only [Mf, card_singleton]; exact Nat.one_le_pow _ _ (by omega))
    (f := fun R _ ↦ if (#(Cf R) : ℝ) ≤ α₀ * (Fintype.card V : ℝ) then
      ∑ Vp ∈ cell R, Finset.bernoulliWeight p univ Vp else 0)
    (fun R _ _ _ ↦ by
      split_ifs with hCfR
      · have h := bernoulliWeight_containerCell_le (V := (univ : Finset V))
          (S := univ.biUnion R) (C0 := Cf R) hα0 hγ0 hγα hp0 hp1 (subset_univ _) (subset_univ _)
          (by rw [card_univ]; exact hCfR)
        rw [card_univ] at h; exact h
      · positivity)
  have hxC : C₀ * τ / p = C₀ / C := by dsimp only [τ]; field_simp [hp0.ne', hC.ne']
  have hC3 : 2304 * (M : ℝ) ^ 2 * A * C₀ / γ ^ 4 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hexp : (M : ℝ) * ((C₀ * τ / p) * Real.log (A / (C₀ * τ / p))) ≤ γ ^ 2 / 24 :=
    mul_mul_log_div_le_sq (by positivity) (by positivity) (Nat.cast_nonneg M) (by positivity) <| by
      rw [hxC, show 4 * (M : ℝ) ^ 2 * (A * (C₀ / C)) = 4 * (M : ℝ) ^ 2 * A * C₀ / C by ring,
        div_le_iff₀ hC]
      nlinarith [(div_le_iff₀ (by positivity : 0 < γ ^ 4)).mp hC3]
  have hexp_eq : Real.exp ((M : ℝ) * (C₀ * τ) *
      Real.log (Real.exp 1 * ((2 : ℝ) ^ M * p) / (C₀ * τ)) * (Fintype.card V : ℝ)) *
      Real.exp (-(γ ^ 2 / 8) * p * (Fintype.card V : ℝ)) =
      Real.exp (((M : ℝ) * ((C₀ * τ / p) * Real.log (A / (C₀ * τ / p))) - γ ^ 2 / 8) *
        p * (Fintype.card V : ℝ)) := by
    rw [show Real.exp 1 * ((2 : ℝ) ^ M * p) / (C₀ * τ) = A / (C₀ * τ / p) by
      dsimp only [A]; field_simp [hp0.ne', hC₀.ne', hτ0.ne'], ← Real.exp_add]
    refine congrArg Real.exp ?_; field_simp [hp0.ne']; ring
  exact (hfilt.trans hsum_le).trans <| hexp_eq.le.trans <| Real.exp_le_exp.mpr <| by
    nlinarith [show (0 : ℝ) ≤ p * (Fintype.card V : ℝ) by positivity]

/-- **Supersaturated sparse random transference**: for `2 ≤ r`, `α₀ > 0`, `c₀ > 0`, `K ≥ 1`, and
`γ ∈ (0, 1 - α₀)`, there exist `C, δ > 0` such that every nonempty `(α₀, c₀, K, τ)`-dense-balanced
supersaturated `r`-uniform hypergraph `H` (`0 < τ ≤ 1`) satisfies
`largeFewEdgesProb H p (α₀ + γ) δ ≤ exp (-(γ ^ 2 / 12) * p * |V|)` for all `p ∈ [C * τ, 1]`. -/
theorem largeFewEdgesProb_le.{u} {r : ℕ} (hr : 2 ≤ r) {α₀ c₀ K γ : ℝ}
    (hα0 : 0 < α₀) (hc0 : 0 < c₀) (hK : 1 ≤ K) (hγ0 : 0 < γ) (hγα : γ < 1 - α₀) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ p : ℝ},
        H.edges.Nonempty → 0 < τ → τ ≤ 1 →
        IsDenseBalancedSupersaturated H α₀ c₀ K τ →
        0 < p → p ≤ 1 → C * τ ≤ p →
        largeFewEdgesProb H p (α₀ + γ) δ ≤
          Real.exp (-(γ ^ 2 / 12) * p * (Fintype.card V : ℝ)) := by
  obtain ⟨C, δ, hC, hδ, hmain⟩ := largeFewEdgesProb_le_of_div.{u} hr hα0 hc0 hK hγ0 hγα
  refine ⟨C, δ, hC, hδ, fun {V} _ _ H {τ} {p} hne hτ0 _ hsup hp0 hp1 hCp ↦ ?_⟩
  refine hmain H hne hp0 hp1 (hsup.mono_tau (by linarith) hτ0.le ?_)
  rw [le_div_iff₀ hC]; linarith

end SupersaturatedTransference

/-! ### Non-degenerate positive and negative witnesses on `Fin 3` -/

section Witnesses

/-- Positive and negative non-vacuity witnesses for `IsDenseBalancedSupersaturated` on `Fin 3`:
`complete 2 (Fin 3)` is `(1 / 2, 1 / 3, 6, 1)`-dense-balanced supersaturated, while the
single-edge `2`-uniform hypergraph on `Fin 3` with edge `{0, 1}` is not. -/
theorem exists_nontrivial_isDenseBalancedSupersaturated_and_not :
    let H₁ : UniformHypergraph 2 (Fin 3) :=
      ⟨{{(0 : Fin 3), 1}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩
    IsDenseBalancedSupersaturated (complete 2 (Fin 3)) (1 / 2) (1 / 3) 6 1 ∧
      ¬ IsDenseBalancedSupersaturated H₁ (1 / 2) (1 / 3) 6 1 := by
  intro H₁; refine ⟨fun U hU ↦ ?_, fun h ↦ ?_⟩
  · rw [Fintype.card_fin] at hU
    have hUge : 2 ≤ #U := by
      have : 1 < #U := mod_cast (by linarith : (1 : ℝ) < (#U : ℝ)); omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #U)
    have hmem : ({u, v} : Finset (Fin 3)) ∈ ((complete 2 (Fin 3)).induce U).edges := by
      rw [mem_induce_edges_iff, mem_edges_complete]
      exact ⟨card_pair huv, insert_subset hu (singleton_subset_iff.mpr hv)⟩
    have h1le : (1 : ℝ) ≤ (#((complete 2 (Fin 3)).induce U).edges : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨_, hmem⟩)
    refine ⟨(complete 2 (Fin 3)).induce U, Subset.rfl, ?_, isCodegreeBounded_iff.mpr ?_⟩
    · have hcomp : #(complete 2 (Fin 3)).edges = 3 := by
        rw [card_edges_complete, Fintype.card_fin]; decide
      rw [hcomp]; norm_num; exact ⟨_, hmem⟩
    · intro ℓ h1 h2 T hT
      have hcodeg_le : ((complete 2 (Fin 3)).induce U).codegree T ≤
          (complete 2 (Fin 3)).codegree T := by
        rw [codegree_def, codegree_def]
        exact card_le_card fun e he ↦
          mem_filter.mpr ⟨(mem_induce_edges_iff.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
      rw [Fintype.card_fin]
      rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl
      · have hc : (((complete 2 (Fin 3)).induce U).codegree T : ℝ) ≤ 2 := by
          exact_mod_cast hcodeg_le.trans (by
            rw [codegree_complete (by omega) hT, Fintype.card_fin]; decide)
        norm_num; nlinarith
      · have hc : (((complete 2 (Fin 3)).induce U).codegree T : ℝ) ≤ 1 := by
          exact_mod_cast codegree_le_one_of_card_eq _ hT
        norm_num; nlinarith
  · obtain ⟨H_U, hsub, hcard, _⟩ := h {1, 2} (by rw [Fintype.card_fin]; norm_num)
    have hemp : (H₁.induce {1, 2}).edges = ∅ := by
      ext e; simp only [mem_induce_edges_iff, notMem_empty, iff_false, not_and]
      intro he hsub'; rw [show H₁.edges = {{(0 : Fin 3), 1}} from rfl, mem_singleton] at he
      subst he; have : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := hsub' (mem_insert_self 0 {1})
      revert this; decide
    rw [hemp, subset_empty] at hsub
    rw [hsub, card_empty, show H₁.edges = {{(0 : Fin 3), 1}} from rfl, card_singleton] at hcard
    norm_num at hcard

/-- Non-degenerate separation witness for `largeFewEdgesProb` on `Fin 3`: at `p = 1 / 2`,
`β = 1 / 2`, `δ = 0`, `largeFewEdgesProb (complete 2 (Fin 3)) (1 / 2) (1 / 2) 0` lies strictly
between `0` and `1`. -/
private theorem exists_nontrivial_largeFewEdgesProb_witness :
    0 < largeFewEdgesProb (complete 2 (Fin 3)) (1 / 2) (1 / 2) 0 ∧
      largeFewEdgesProb (complete 2 (Fin 3)) (1 / 2) (1 / 2) 0 < 1 := by
  rw [largeFewEdgesProb_def]
  have hbw_pos : ∀ Vp : Finset (Fin 3),
      0 < Finset.bernoulliWeight (1 / 2) (univ : Finset (Fin 3)) Vp := fun Vp ↦ by
    rw [Finset.bernoulliWeight_def]; positivity
  have hmem0 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈ (univ : Finset (Fin 3)).powerset.filter
      (fun Vp ↦ ∃ I : Finset (Fin 3), I ⊆ Vp ∧
        (1 / 2 : ℝ) * (1 / 2) * (Fintype.card (Fin 3) : ℝ) ≤ (#I : ℝ) ∧
        (#((complete 2 (Fin 3)).induce I).edges : ℝ) ≤
          0 * (1 / 2 : ℝ) ^ 2 * (#(complete 2 (Fin 3)).edges : ℝ)) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), {0}, Subset.rfl, ?_, ?_⟩
    · rw [card_singleton, Fintype.card_fin]; norm_num
    · have hemp : ((complete 2 (Fin 3)).induce {0}).edges = ∅ := by
        ext e; simp only [mem_induce_edges_iff, mem_edges_complete, notMem_empty, iff_false]
        rintro ⟨he2, hsub⟩; have := card_le_card hsub; rw [card_singleton] at this; omega
      rw [hemp, card_empty]; norm_num
  have hnot_emp : (∅ : Finset (Fin 3)) ∉ (univ : Finset (Fin 3)).powerset.filter
      (fun Vp ↦ ∃ I : Finset (Fin 3), I ⊆ Vp ∧
        (1 / 2 : ℝ) * (1 / 2) * (Fintype.card (Fin 3) : ℝ) ≤ (#I : ℝ) ∧
        (#((complete 2 (Fin 3)).induce I).edges : ℝ) ≤
          0 * (1 / 2 : ℝ) ^ 2 * (#(complete 2 (Fin 3)).edges : ℝ)) := by
    intro hmem; rcases (mem_filter.mp hmem).2 with ⟨I, hIemp, hIc, _⟩
    rw [subset_empty.mp hIemp, card_empty, Fintype.card_fin] at hIc; norm_num at hIc
  refine ⟨(hbw_pos {0}).trans_le (single_le_sum (fun Vp _ ↦ (hbw_pos Vp).le) hmem0), ?_⟩
  exact (sum_lt_sum_of_subset (filter_subset _ _) (mem_powerset.mpr (empty_subset _))
    hnot_emp (hbw_pos ∅) fun Vp _ _ ↦ (hbw_pos Vp).le).trans_eq
    (Finset.sum_bernoulliWeight_powerset (1 / 2) univ)

end Witnesses

end

end PaperLib.UniformHypergraph
