module

public import PaperLib.Combinatorics.RainbowConnection.DegreeRegularity

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Degree-Form Regularity Lemma Without Exceptional Set

This module proves the modified degree-form Regularity Lemma for finite graphs of linear minimum
degree (`∀ v, ε * n ≤ G.degree v`): by invoking the two-parameter Komlós–Simonovits degree-form
Regularity Lemma (`SimpleGraph.exists_two_param_degree_regular_partition`) with a refined
regularity/remainder parameter `μ ≪ min(ε, 1/10) ^ 8` and redistributing the exceptional set `V₀`
via fiberwise round-robin across dense partner clusters `g(f(v))`, one obtains an exceptional-free
partition `P'' : Fin k → Finset V` and spanning subgraph `G'' ≤ G` satisfying:

1. `K ≤ k ≤ N`,
2. `(1 - ε) * (n / k) ≤ #(P'' i) ≤ (1 + ε ^ 3) * (n / k)` for every `i : Fin k`,
3. every `P'' i` is independent in `G''`,
4. every pair `(P'' i, P'' j)` is `(ε ^ 3)`-regular in `G''` with density either `0` or at least
   `ε / 16`,
5. every vertex `v ∈ P'' i` has at least `(ε / 2) * #(P'' j)` neighbors in `G''` inside some other
   cluster `P'' j` (`j ≠ i`).

## Main declarations

- `SimpleGraph.modPartnerSet`, `SimpleGraph.modCleanedSubgraph`,
  `SimpleGraph.modPartnerSet_and_dense_cluster`,
  `SimpleGraph.modified_regular_of_redistribution`.
- `SimpleGraph.exists_modified_degree_regular_partition`: modified degree-form Regularity Lemma
  eliminating the exceptional set under minimum degree `≥ ε * n`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section Helpers

private lemma roundRobin_fiber_card_le {V : Type*} {k : ℕ}
    (F : Finset V) {T : Finset (Fin k)} (hT : T.Nonempty) :
    ∃ assign : V → Fin k,
      (∀ v ∈ F, assign v ∈ T) ∧
      (∀ j : Fin k, ((F.filter fun v ↦ assign v = j).card : ℝ) ≤
        (F.card : ℝ) / (T.card : ℝ) + 1) := by
  classical
  let m := T.card
  have hm_pos : 0 < m := hT.card_pos
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let eT : Fin m ≃ T := T.equivFin.symm
  let assign : V → Fin k := fun v ↦
    if hv : v ∈ F then (eT ⟨(eF.symm ⟨v, hv⟩).1 % m, Nat.mod_lt _ hm_pos⟩).1
    else hT.choose
  refine ⟨assign, fun v hv ↦ ?_, fun j ↦ ?_⟩
  · simp only [assign, hv, ↓reduceDIte]
    exact (eT _).2
  · by_cases hj : j ∈ T
    · let r₀ : Fin m := eT.symm ⟨j, hj⟩
      let S := F.filter fun v ↦ assign v = j
      have hcard_nat : S.card ≤ F.card / m + 1 := by
        let qMap : S → Fin (F.card / m + 1) := fun v ↦
          let hvF : v.1 ∈ F := (Finset.mem_filter.mp v.2).1
          let idx := (eF.symm ⟨v.1, hvF⟩).1
          ⟨idx / m, Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (eF.symm ⟨v.1, hvF⟩).2))⟩
        have hinj : Function.Injective qMap := by
          intro v₁ v₂ hq
          have hv₁F : v₁.1 ∈ F := (Finset.mem_filter.mp v₁.2).1
          have hv₂F : v₂.1 ∈ F := (Finset.mem_filter.mp v₂.2).1
          have ha₁ : assign v₁.1 = j := (Finset.mem_filter.mp v₁.2).2
          have ha₂ : assign v₂.1 = j := (Finset.mem_filter.mp v₂.2).2
          simp only [assign, hv₁F, hv₂F, ↓reduceDIte] at ha₁ ha₂
          have hm₁ : (eF.symm ⟨v₁.1, hv₁F⟩).1 % m = r₀.1 := by
            have heqT : eT ⟨(eF.symm ⟨v₁.1, hv₁F⟩).1 % m, _⟩ = ⟨j, hj⟩ := Subtype.ext ha₁
            simpa [r₀] using congrArg Fin.val (eT.symm_apply_apply _ ▸ congrArg eT.symm heqT)
          have hm₂ : (eF.symm ⟨v₂.1, hv₂F⟩).1 % m = r₀.1 := by
            have heqT : eT ⟨(eF.symm ⟨v₂.1, hv₂F⟩).1 % m, _⟩ = ⟨j, hj⟩ := Subtype.ext ha₂
            simpa [r₀] using congrArg Fin.val (eT.symm_apply_apply _ ▸ congrArg eT.symm heqT)
          have hdiv_eq : (eF.symm ⟨v₁.1, hv₁F⟩).1 / m = (eF.symm ⟨v₂.1, hv₂F⟩).1 / m :=
            Fin.mk.inj hq
          have hidx_eq : (eF.symm ⟨v₁.1, hv₁F⟩).1 = (eF.symm ⟨v₂.1, hv₂F⟩).1 := by
            rw [← Nat.div_add_mod (eF.symm ⟨v₁.1, hv₁F⟩).1 m,
              ← Nat.div_add_mod (eF.symm ⟨v₂.1, hv₂F⟩).1 m, hdiv_eq, hm₁, hm₂]
          have hsub_F : (⟨v₁.1, hv₁F⟩ : F) = ⟨v₂.1, hv₂F⟩ :=
            eF.symm.injective (Fin.ext hidx_eq)
          exact Subtype.ext (Subtype.mk.inj hsub_F)
        have hle := Fintype.card_le_of_injective qMap hinj
        simpa [S] using hle
      have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hdiv_le : ((F.card / m : ℕ) : ℝ) ≤ (F.card : ℝ) / m := by
        rw [le_div_iff₀ hm_r]
        exact_mod_cast Nat.div_mul_le_self F.card m
      calc ((F.filter fun v ↦ assign v = j).card : ℝ)
          ≤ ((F.card / m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
        _ = ((F.card / m : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ (F.card : ℝ) / m + 1 := by linarith only [hdiv_le]
    · have hemp : (F.filter fun v ↦ assign v = j) = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
        rcases Finset.mem_filter.mp hv with ⟨hvF, hav⟩
        have hmemT : assign v ∈ T := by simp only [assign, hvF, ↓reduceDIte]; exact (eT _).2
        exact hj (hav ▸ hmemT)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity

private lemma roundRobin_all_fibers {V : Type*} {k : ℕ}
    (V₀ : Finset V) (f : V → Fin k) (g : Fin k → Finset (Fin k))
    {γ_g : ℝ} (hγ_g_pos : 0 < γ_g) (hg_card : ∀ a : Fin k, γ_g ≤ (g a).card) :
    ∃ target : V → Fin k,
      (∀ v ∈ V₀, target v ∈ g (f v)) ∧
      (∀ j : Fin k, ((V₀.filter fun v ↦ target v = j).card : ℝ) ≤
        (V₀.card : ℝ) / γ_g + k) := by
  classical
  have hg_ne : ∀ a : Fin k, (g a).Nonempty := fun a ↦
    Finset.card_pos.mp (Nat.cast_pos.mp (hγ_g_pos.trans_le (hg_card a)))
  let F (a : Fin k) : Finset V := V₀.filter fun v ↦ f v = a
  have hex_a : ∀ a : Fin k, ∃ assign : V → Fin k,
      (∀ v ∈ F a, assign v ∈ g a) ∧
      (∀ j : Fin k, (((F a).filter fun v ↦ assign v = j).card : ℝ) ≤
        ((F a).card : ℝ) / ((g a).card : ℝ) + 1) :=
    fun a ↦ roundRobin_fiber_card_le (F a) (hg_ne a)
  let assignA (a : Fin k) : V → Fin k := Classical.choose (hex_a a)
  have hassign_spec : ∀ a : Fin k,
      (∀ v ∈ F a, assignA a v ∈ g a) ∧
      (∀ j : Fin k, (((F a).filter fun v ↦ assignA a v = j).card : ℝ) ≤
        ((F a).card : ℝ) / ((g a).card : ℝ) + 1) :=
    fun a ↦ Classical.choose_spec (hex_a a)
  let target : V → Fin k := fun v ↦ assignA (f v) v
  refine ⟨target, fun v hv ↦ (hassign_spec (f v)).1 v (Finset.mem_filter.mpr ⟨hv, rfl⟩), fun j ↦ ?_⟩
  have hpart_j : (V₀.filter fun v ↦ target v = j) =
      Finset.univ.biUnion fun a : Fin k ↦ (F a).filter fun v ↦ assignA a v = j := by
    ext v
    simp only [F, target, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hv, ht⟩ ↦ ⟨f v, ⟨hv, rfl⟩, ht⟩, fun ⟨a, ⟨hv, hfv⟩, ht⟩ ↦ ⟨hv, by rwa [hfv]⟩⟩
  have hsum_F : ∑ a : Fin k, ((F a).card : ℝ) = V₀.card := by
    rw [← Nat.cast_sum]
    have hV₀_eq : V₀ = Finset.univ.biUnion F := by
      ext v; simp [F]
    conv_rhs => rw [hV₀_eq, Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ by
      change Disjoint (F a₁) (F a₂)
      exact Finset.disjoint_left.mpr fun v h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
  calc ((V₀.filter fun v ↦ target v = j).card : ℝ)
      ≤ ∑ a : Fin k, (((F a).filter fun v ↦ assignA a v = j).card : ℝ) := by
        rw [hpart_j]
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a : Fin k, (((F a).card : ℝ) / γ_g + 1) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have h1 := (hassign_spec a).2 j
        have h2 : ((F a).card : ℝ) / ((g a).card : ℝ) ≤ ((F a).card : ℝ) / γ_g :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hγ_g_pos (hg_card a)
        linarith only [h1, h2]
    _ = (∑ a : Fin k, ((F a).card : ℝ)) / γ_g + k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = (V₀.card : ℝ) / γ_g + k := by rw [hsum_F]

private lemma regularPair_of_small_extension {V : Type*} [DecidableEq V]
    {G' G'' : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G''.Adj]
    {P_i P_j P''_i P''_j : Finset V} {μ δ ε₃ : ℝ}
    (hSub_i : P_i ⊆ P''_i) (hSub_j : P_j ⊆ P''_j)
    (hInter_eq : ∀ A₀ ⊆ P_i, ∀ B₀ ⊆ P_j, G''.interedges A₀ B₀ = G'.interedges A₀ B₀)
    (hReg : G'.IsRegularPair μ P_i P_j)
    (hδ_pos : 0 ≤ δ) (hε₃_pos : 0 < ε₃)
    (hAdd_i : ((P''_i \ P_i).card : ℝ) ≤ δ * P''_i.card)
    (hAdd_j : ((P''_j \ P_j).card : ℝ) ≤ δ * P''_j.card)
    (hδ'_quarter : δ / ε₃ ≤ 1 / 4)
    (hμ_size : μ ≤ ε₃ / 2)
    (hTotal : 2 * (δ / ε₃) + μ + 2 * δ ≤ ε₃) :
    G''.IsRegularPair ε₃ P''_i P''_j := by
  intro A' hA' B' hB' hAc hBc
  have hPi_card : (1 - δ) * P''_i.card ≤ P_i.card := by
    have hsum : (P''_i \ P_i).card + P_i.card = P''_i.card :=
      Finset.card_sdiff_add_card_eq_card hSub_i
    have hsum_r : ((P''_i \ P_i).card : ℝ) + P_i.card = P''_i.card := by exact_mod_cast hsum
    linarith only [hsum_r, hAdd_i]
  have hPj_card : (1 - δ) * P''_j.card ≤ P_j.card := by
    have hsum : (P''_j \ P_j).card + P_j.card = P''_j.card :=
      Finset.card_sdiff_add_card_eq_card hSub_j
    have hsum_r : ((P''_j \ P_j).card : ℝ) + P_j.card = P''_j.card := by exact_mod_cast hsum
    linarith only [hsum_r, hAdd_j]
  have hFull_diff :
      |(G''.edgeDensity P_i P_j : ℝ) - (G''.edgeDensity P''_i P''_j : ℝ)| ≤ 2 * δ := by
    simpa only [SimpleGraph.edgeDensity] using
      Rel.abs_edgeDensity_sub_edgeDensity_le_two_mul G''.Adj hSub_i hSub_j hδ_pos hPi_card hPj_card
  let A₀ := A' ∩ P_i
  let B₀ := B' ∩ P_j
  let δ' := δ / ε₃
  have hδ'_nn : 0 ≤ δ' := div_nonneg hδ_pos hε₃_pos.le
  have hA₀_card : (1 - δ') * A'.card ≤ A₀.card := by
    have hsdiff_sub : A' \ A₀ ⊆ P''_i \ P_i := fun x hx ↦
      let ⟨hxA', hxnot⟩ := Finset.mem_sdiff.mp hx
      Finset.mem_sdiff.mpr ⟨hA' hxA', fun hxPi ↦ hxnot (Finset.mem_inter.mpr ⟨hxA', hxPi⟩)⟩
    have hsum : (A' \ A₀).card + A₀.card = A'.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    have hsum_r : ((A' \ A₀).card : ℝ) + A₀.card = A'.card := by exact_mod_cast hsum
    have hle1 : ((A' \ A₀).card : ℝ) ≤ (P''_i \ P_i).card :=
      Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)
    have hmul : δ * (ε₃ * P''_i.card) ≤ δ * A'.card := mul_le_mul_of_nonneg_left hAc hδ_pos
    have heq_d : δ' * ε₃ = δ := div_mul_cancel₀ δ hε₃_pos.ne'
    have hle2 : δ * P''_i.card ≤ δ' * A'.card := by nlinarith only [hmul, heq_d, hε₃_pos]
    linarith only [hsum_r, hle1, hAdd_i, hle2]
  have hB₀_card : (1 - δ') * B'.card ≤ B₀.card := by
    have hsdiff_sub : B' \ B₀ ⊆ P''_j \ P_j := fun x hx ↦
      let ⟨hxB', hxnot⟩ := Finset.mem_sdiff.mp hx
      Finset.mem_sdiff.mpr ⟨hB' hxB', fun hxPj ↦ hxnot (Finset.mem_inter.mpr ⟨hxB', hxPj⟩)⟩
    have hsum : (B' \ B₀).card + B₀.card = B'.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    have hsum_r : ((B' \ B₀).card : ℝ) + B₀.card = B'.card := by exact_mod_cast hsum
    have hle1 : ((B' \ B₀).card : ℝ) ≤ (P''_j \ P_j).card :=
      Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)
    have hmul : δ * (ε₃ * P''_j.card) ≤ δ * B'.card := mul_le_mul_of_nonneg_left hBc hδ_pos
    have heq_d : δ' * ε₃ = δ := div_mul_cancel₀ δ hε₃_pos.ne'
    have hle2 : δ * P''_j.card ≤ δ' * B'.card := by nlinarith only [hmul, heq_d, hε₃_pos]
    linarith only [hsum_r, hle1, hAdd_j, hle2]
  have hSub_diff : |(G''.edgeDensity A₀ B₀ : ℝ) - (G''.edgeDensity A' B' : ℝ)| ≤ 2 * δ' := by
    simpa only [SimpleGraph.edgeDensity] using
      Rel.abs_edgeDensity_sub_edgeDensity_le_two_mul G''.Adj
        Finset.inter_subset_left Finset.inter_subset_left hδ'_nn hA₀_card hB₀_card
  have hPi_le : (P_i.card : ℝ) ≤ P''_i.card := Nat.cast_le.mpr (Finset.card_le_card hSub_i)
  have hPj_le : (P_j.card : ℝ) ≤ P''_j.card := Nat.cast_le.mpr (Finset.card_le_card hSub_j)
  have hA₀_ge_μ : μ * P_i.card ≤ A₀.card := by
    have hP''_nn : (0 : ℝ) ≤ P''_i.card := Nat.cast_nonneg _
    nlinarith only [hPi_le, hμ_size, hδ'_quarter, hAc, hA₀_card, hP''_nn, hε₃_pos]
  have hB₀_ge_μ : μ * P_j.card ≤ B₀.card := by
    have hP''_nn : (0 : ℝ) ≤ P''_j.card := Nat.cast_nonneg _
    nlinarith only [hPj_le, hμ_size, hδ'_quarter, hBc, hB₀_card, hP''_nn, hε₃_pos]
  have hMid_diff : |(G'.edgeDensity A₀ B₀ : ℝ) - (G'.edgeDensity P_i P_j : ℝ)| ≤ μ :=
    hReg Finset.inter_subset_right Finset.inter_subset_right hA₀_ge_μ hB₀_ge_μ
  have hEq1 : G''.edgeDensity A₀ B₀ = G'.edgeDensity A₀ B₀ := by
    simp only [SimpleGraph.edgeDensity_def,
      hInter_eq A₀ Finset.inter_subset_right B₀ Finset.inter_subset_right]
  have hEq2 : G''.edgeDensity P_i P_j = G'.edgeDensity P_i P_j := by
    simp only [SimpleGraph.edgeDensity_def, hInter_eq P_i Finset.Subset.rfl P_j Finset.Subset.rfl]
  rw [hEq1] at hSub_diff
  rw [hEq2] at hFull_diff
  have htri1 := abs_add_le ((G''.edgeDensity A' B' : ℝ) - (G'.edgeDensity A₀ B₀ : ℝ))
    ((G'.edgeDensity A₀ B₀ : ℝ) - (G'.edgeDensity P_i P_j : ℝ))
  rw [sub_add_sub_cancel,
    abs_sub_comm (G''.edgeDensity A' B' : ℝ) (G'.edgeDensity A₀ B₀ : ℝ)] at htri1
  have htri2 := abs_add_le ((G''.edgeDensity A' B' : ℝ) - (G'.edgeDensity P_i P_j : ℝ))
    ((G'.edgeDensity P_i P_j : ℝ) - (G''.edgeDensity P''_i P''_j : ℝ))
  rw [sub_add_sub_cancel] at htri2
  dsimp only [δ'] at hSub_diff
  linarith only [htri1, htri2, hSub_diff, hMid_diff, hFull_diff, hTotal]

end Helpers

/-- Dense partner clusters `{j | (G'.interedges (P i) (P j)).Nonempty}` of cluster `i` in `G'`. -/
def modPartnerSet {V : Type*} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {k : ℕ} (P : Fin k → Finset V) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ (G'.interedges (P i) (P j)).Nonempty

/-- Membership in `G'.modPartnerSet P i`. -/
@[simp]
theorem mem_modPartnerSet_iff {V : Type*} (G' : SimpleGraph V)
    [DecidableRel G'.Adj] {k : ℕ} (P : Fin k → Finset V) {i j : Fin k} :
    j ∈ G'.modPartnerSet P i ↔ (G'.interedges (P i) (P j)).Nonempty := by
  simp [modPartnerSet]

/-- Subgraph retaining only `G'`-edges `(u, w)` with `u ∈ P'' i`, `w ∈ P'' j`, and
`j ∈ G'.modPartnerSet P i`. -/
def modCleanedSubgraph {V : Type*} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {k : ℕ} (P P'' : Fin k → Finset V) : SimpleGraph V where
  Adj u w := G'.Adj u w ∧ ∃ i j : Fin k, u ∈ P'' i ∧ w ∈ P'' j ∧ j ∈ G'.modPartnerSet P i
  symm := ⟨fun u w ⟨hadj, i, j, hu, hw, hj⟩ ↦ by
    obtain ⟨⟨x, y⟩, hxy⟩ := (Finset.mem_filter.mp hj).2
    rcases G'.mk_mem_interedges_iff.mp hxy with ⟨hx, hy, hadj_xy⟩
    exact ⟨hadj.symm, j, i, hw, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      ⟨(y, x), G'.mk_mem_interedges_iff.mpr ⟨hy, hx, hadj_xy.symm⟩⟩⟩⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ G'.loopless.irrefl u hadj⟩

/-- Decidable adjacency on `G'.modCleanedSubgraph P P''`. -/
instance instDecidableRelModCleanedSubgraphAdj {V : Type*} [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {k : ℕ} (P P'' : Fin k → Finset V) :
    DecidableRel (G'.modCleanedSubgraph P P'').Adj :=
  inferInstanceAs (DecidableRel fun u w ↦
    G'.Adj u w ∧ ∃ i j : Fin k, u ∈ P'' i ∧ w ∈ P'' j ∧ j ∈ G'.modPartnerSet P i)

/-- Partner-cluster lower bound `#(modPartnerSet i) ≥ (ε / 2) * k` and dense-neighbor cluster
existence `∃ i, (3 / 5) * ε * ℓ < #(G'.neighborFinset v ∩ P i)` for any Komlós–Simonovits output on
a graph of linear minimum degree. -/
theorem modPartnerSet_and_dense_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {k ℓ : ℕ} {ε μ d₀ : ℝ}
    (hε : 0 < ε) (hd₀ : 0 < d₀) (hμ_tiny : μ ≤ ε / 1000)
    (hk_pos : 0 < k) (hℓ_pos : 0 < ℓ) (hn_pos : 0 < Fintype.card V)
    {V₀ : Finset V} {P : Fin k → Finset V}
    (hV₀_le : (V₀.card : ℝ) ≤ μ * Fintype.card V)
    (hP_card : ∀ i : Fin k, (P i).card = ℓ)
    (hV₀_disj : ∀ i : Fin k, Disjoint V₀ (P i))
    (hP_disj : Pairwise fun i j : Fin k ↦ Disjoint (P i) (P j))
    (hcov_V : V₀ ∪ Finset.univ.biUnion P = Finset.univ)
    (hP_indep : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v)
    (hP_reg : ∀ i j : Fin k,
      G'.interedges (P i) (P j) = ∅ ∨ d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ))
    (hG'_min : ∀ v : V, (2 / 3) * ε * Fintype.card V < (G'.degree v : ℝ)) :
    (∀ i : Fin k, i ∉ G'.modPartnerSet P i) ∧
      (∀ i j : Fin k, j ∈ G'.modPartnerSet P i ↔ i ∈ G'.modPartnerSet P j) ∧
      (∀ i j : Fin k, j ∈ G'.modPartnerSet P i ↔ d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ)) ∧
      (∀ i : Fin k, (ε / 2) * k ≤ ((G'.modPartnerSet P i).card : ℝ)) ∧
      (∀ v : V, ∃ i : Fin k, (3 / 5) * ε * ℓ < ((G'.neighborFinset v ∩ P i).card : ℝ)) := by
  let n := Fintype.card V
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hs_add_kl : V₀.card + k * ℓ = n := by
    have hbi_card : (Finset.univ.biUnion P).card = k * ℓ := by
      rw [Finset.card_biUnion fun i _ j _ hij ↦ hP_disj hij]; simp [hP_card]
    have hdisj_u : Disjoint V₀ (Finset.univ.biUnion P) :=
      Finset.disjoint_left.mpr fun x hx₀ hxP ↦
        let ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxP
        Finset.disjoint_left.mp (hV₀_disj i) hx₀ hxi
    have hu := congrArg Finset.card hcov_V
    rwa [Finset.card_union_of_disjoint hdisj_u, hbi_card, Finset.card_univ] at hu
  have hg_irrefl : ∀ i : Fin k, i ∉ G'.modPartnerSet P i := fun i hi ↦ by
    obtain ⟨⟨u, v⟩, huv⟩ := (Finset.mem_filter.mp hi).2
    rcases G'.mk_mem_interedges_iff.mp huv with ⟨hu, hv, hadj⟩
    exact hP_indep i u hu v hv hadj
  have hg_symm : ∀ i j : Fin k, j ∈ G'.modPartnerSet P i ↔ i ∈ G'.modPartnerSet P j := by
    have h1 : ∀ a b : Fin k, b ∈ G'.modPartnerSet P a → a ∈ G'.modPartnerSet P b := by
      intro a b hb
      obtain ⟨⟨u, v⟩, huv⟩ := (Finset.mem_filter.mp hb).2
      rcases G'.mk_mem_interedges_iff.mp huv with ⟨hu, hv, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        ⟨(v, u), G'.mk_mem_interedges_iff.mpr ⟨hv, hu, hadj.symm⟩⟩⟩
    exact fun i j ↦ ⟨h1 i j, h1 j i⟩
  have hg_dens : ∀ i j : Fin k,
      j ∈ G'.modPartnerSet P i ↔ d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ) := fun i j ↦ by
    constructor
    · intro hj
      exact (hP_reg i j).resolve_left (Finset.nonempty_iff_ne_empty.mp (Finset.mem_filter.mp hj).2)
    · intro hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.nonempty_iff_ne_empty.mpr fun he ↦ ?_⟩
      have hd0 := (isRegularPair_of_interedges_empty he zero_le_one).2
      rw [hd0, Rat.cast_zero] at hd; linarith only [hd₀, hd]
  refine ⟨hg_irrefl, hg_symm, hg_dens, fun i ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨u, hui⟩ : (P i).Nonempty := Finset.card_pos.mp (by rw [hP_card i]; exact hℓ_pos)
    have hnot_g_empty : ∀ j : Fin k, j ∉ G'.modPartnerSet P i →
        G'.neighborFinset u ∩ P j = ∅ := fun j hj ↦ by
      ext w; simp only [Finset.notMem_empty, iff_false, Finset.mem_inter, G'.mem_neighborFinset]
      rintro ⟨hadj, hwj⟩
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        ⟨(u, w), G'.mk_mem_interedges_iff.mpr ⟨hui, hwj, hadj⟩⟩⟩)
    have hcov_u : G'.neighborFinset u ⊆
        V₀ ∪ (G'.modPartnerSet P i).biUnion fun j ↦ G'.neighborFinset u ∩ P j := fun w hw ↦ by
      rcases Finset.mem_union.mp (hcov_V.symm ▸ Finset.mem_univ w) with hw₀ | hwP
      · exact Finset.mem_union_left _ hw₀
      · rcases Finset.mem_biUnion.mp hwP with ⟨j, _, hwj⟩
        by_cases hjg : j ∈ G'.modPartnerSet P i
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hjg, Finset.mem_inter.mpr ⟨hw, hwj⟩⟩)
        · have hmem : w ∈ G'.neighborFinset u ∩ P j := Finset.mem_inter.mpr ⟨hw, hwj⟩
          rw [hnot_g_empty j hjg] at hmem; exact (Finset.notMem_empty _ hmem).elim
    have hdeg_u_le : G'.degree u ≤ V₀.card + (G'.modPartnerSet P i).card * ℓ :=
      calc G'.degree u ≤ (V₀ ∪ (G'.modPartnerSet P i).biUnion _).card := Finset.card_le_card hcov_u
        _ ≤ V₀.card + ∑ j ∈ G'.modPartnerSet P i, (G'.neighborFinset u ∩ P j).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
        _ ≤ V₀.card + ∑ j ∈ G'.modPartnerSet P i, (P j).card :=
            Nat.add_le_add_left
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right) _
        _ = V₀.card + (G'.modPartnerSet P i).card * ℓ := by simp [hP_card]
    have hdeg_u_r : (G'.degree u : ℝ) ≤ V₀.card + ((G'.modPartnerSet P i).card : ℝ) * ℓ := by
      exact_mod_cast hdeg_u_le
    have hℓ_le_nk : (ℓ : ℝ) ≤ (n : ℝ) / k := by
      rw [le_div_iff₀ hk_pos_r]; exact_mod_cast (by rw [mul_comm]; omega : ℓ * k ≤ n)
    have hg_mul : ((G'.modPartnerSet P i).card : ℝ) * ℓ ≤
        ((G'.modPartnerSet P i).card : ℝ) * ((n : ℝ) / k) :=
      mul_le_mul_of_nonneg_left hℓ_le_nk (Nat.cast_nonneg _)
    have hgt : (ε / 2) * n < ((G'.modPartnerSet P i).card : ℝ) * ((n : ℝ) / k) := by
      nlinarith only [hG'_min u, hdeg_u_r, hV₀_le, hg_mul, hμ_tiny, hε, hn_pos_r]
    have heq : ((G'.modPartnerSet P i).card : ℝ) * ((n : ℝ) / k) * k =
        ((G'.modPartnerSet P i).card : ℝ) * n := by field_simp [hk_pos_r.ne']
    nlinarith only [hgt, heq, hk_pos_r, hn_pos_r]
  · by_contra hall_not; simp only [not_exists, not_lt] at hall_not
    have hcov_nb : G'.neighborFinset v ⊆
        V₀ ∪ Finset.univ.biUnion fun i ↦ G'.neighborFinset v ∩ P i := fun w hw ↦ by
      rcases Finset.mem_union.mp (hcov_V.symm ▸ Finset.mem_univ w) with hw₀ | hwP
      · exact Finset.mem_union_left _ hw₀
      · rcases Finset.mem_biUnion.mp hwP with ⟨i, _, hwi⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hw, hwi⟩⟩)
    have hdeg_r : (G'.degree v : ℝ) ≤
        V₀.card + ∑ i : Fin k, ((G'.neighborFinset v ∩ P i).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov_nb).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_le : ∑ i : Fin k, ((G'.neighborFinset v ∩ P i).card : ℝ) ≤ (3 / 5) * ε * (k * ℓ) :=
      (Finset.sum_le_sum fun i _ ↦ hall_not i).trans_eq (by simp; ring)
    have hkl_le_n : (k : ℝ) * ℓ ≤ n := by exact_mod_cast (by omega : k * ℓ ≤ n)
    nlinarith only [hG'_min v, hdeg_r, hV₀_le, hsum_le, hkl_le_n, hμ_tiny, hε, hn_pos_r]

private lemma modAdded_and_part_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {k ℓ : ℕ} {ε μ : ℝ}
    (hε : 0 < ε) (hε_lt1 : ε < 1) (hμ_pos : 0 < μ)
    (hμ_le_ε8 : μ ≤ ε ^ 7 * min ε (1 / 10) / 1000)
    (hμ_tiny : μ ≤ ε / 1000)
    (hk_pos : 0 < k) (hn_pos : 0 < Fintype.card V)
    (hk_sq : 1000 * (k : ℝ) ^ 2 ≤ μ * Fintype.card V)
    {V₀ : Finset V} {P : Fin k → Finset V}
    (hV₀_le : (V₀.card : ℝ) ≤ μ * Fintype.card V)
    (hP_card : ∀ i : Fin k, (P i).card = ℓ)
    (hV₀_disj : ∀ i : Fin k, Disjoint V₀ (P i))
    (hs_add_kl : V₀.card + k * ℓ = Fintype.card V)
    {target : V → Fin k}
    (htarget_card : ∀ i : Fin k,
      ((V₀.filter fun v ↦ target v = i).card : ℝ) ≤ (V₀.card : ℝ) / ((ε / 2) * k) + k) :
    let P'' (i : Fin k) : Finset V := P i ∪ V₀.filter fun v ↦ target v = i
    (∀ i : Fin k, (1 - ε) * ((Fintype.card V : ℝ) / k) ≤ ((P'' i).card : ℝ) ∧
      ((P'' i).card : ℝ) ≤ (1 + ε ^ 3) * ((Fintype.card V : ℝ) / k)) ∧
      (∀ i : Fin k, ((P'' i).card : ℝ) ≤ (6 / 5) * ℓ) ∧
      (∀ i : Fin k, ((P'' i \ P i).card : ℝ) ≤ (6 * μ / ε) * (P'' i).card) := by
  intro P''
  let n := Fintype.card V
  let ε₀ := min ε (1 / 10)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le10 : ε₀ ≤ 1 / 10 := min_le_right _ _
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnk_pos : 0 < (n : ℝ) / k := div_pos hn_pos_r hk_pos_r
  let Added (i : Fin k) : Finset V := V₀.filter fun v ↦ target v = i
  have hAdded_disj : ∀ i : Fin k, Disjoint (P i) (Added i) := fun i ↦
    (hV₀_disj i).symm.mono_right (Finset.filter_subset _ _)
  have hk_sq_small : (k : ℝ) ≤ (μ / 1000) * ((n : ℝ) / k) := by
    have hrhs : (μ / 1000) * ((n : ℝ) / k) * k = (μ / 1000) * n := by field_simp [hk_pos_r.ne']
    nlinarith only [hk_sq, hrhs, hk_pos_r]
  have hAdded_le_nk : ∀ i : Fin k, ((Added i).card : ℝ) ≤ (3 * μ / ε) * ((n : ℝ) / k) := fun i ↦ by
    have h2 : (V₀.card : ℝ) / ((ε / 2) * k) ≤ (2 * μ / ε) * ((n : ℝ) / k) := by
      rw [div_le_iff₀ (by positivity)]
      have hrhs : (2 * μ / ε) * ((n : ℝ) / k) * ((ε / 2) * k) = μ * n := by
        field_simp [hε.ne', hk_pos_r.ne']
      rw [hrhs]; exact hV₀_le
    have h3 : (k : ℝ) ≤ (μ / ε) * ((n : ℝ) / k) := by
      have hμ_div : μ / 1000 ≤ μ / ε := by
        rw [div_le_div_iff₀ (by norm_num) hε]; nlinarith only [hμ_pos, hε_lt1]
      exact hk_sq_small.trans (mul_le_mul_of_nonneg_right hμ_div (by positivity))
    calc ((Added i).card : ℝ) ≤ (V₀.card : ℝ) / ((ε / 2) * k) + k := htarget_card i
      _ ≤ (2 * μ / ε) * ((n : ℝ) / k) + (μ / ε) * ((n : ℝ) / k) := add_le_add h2 h3
      _ = (3 * μ / ε) * ((n : ℝ) / k) := by ring
  have hℓ_ge_nk : (1 - μ) * ((n : ℝ) / k) ≤ ℓ := by
    have hsum_r : (V₀.card : ℝ) + (k : ℝ) * ℓ = n := by exact_mod_cast hs_add_kl
    have hlhs : (1 - μ) * ((n : ℝ) / k) * k = (1 - μ) * n := by field_simp [hk_pos_r.ne']
    nlinarith only [hsum_r, hV₀_le, hlhs, hk_pos_r]
  have hℓ_le_nk : (ℓ : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos_r]; exact_mod_cast (by rw [mul_comm]; omega : ℓ * k ≤ n)
  have hμ_lt_half : μ ≤ 1 / 1000 := by linarith only [hμ_tiny, hε_lt1]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hcard_r : ((P'' i).card : ℝ) = (ℓ : ℝ) + (Added i).card := by
      exact_mod_cast (Finset.card_union_of_disjoint (hAdded_disj i)).trans (by rw [hP_card i])
    have hlow : (1 - ε) * ((n : ℝ) / k) ≤ (ℓ : ℝ) := by
      have hμ_ε : μ ≤ ε := by linarith only [hμ_tiny, hε]
      nlinarith only [hℓ_ge_nk, hμ_ε, hnk_pos]
    have hhigh_coeff : 3 * μ / ε ≤ ε ^ 3 := by
      rw [div_le_iff₀ hε]
      have h4 : ε ^ 7 ≤ ε ^ 4 := by
        have h3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε_lt1.le
        have : ε ^ 7 = ε ^ 3 * ε ^ 4 := by ring
        nlinarith only [h3, pow_pos hε 4]
      nlinarith only [hμ_le_ε8, h4, hε₀_le10, pow_pos hε 4, hε₀_pos]
    have hadd_nn : (0 : ℝ) ≤ (Added i).card := Nat.cast_nonneg _
    exact ⟨by linarith only [hcard_r, hlow, hadd_nn],
      by nlinarith only [hcard_r, hℓ_le_nk, hAdded_le_nk i, hhigh_coeff, hnk_pos]⟩
  · have hcard_r : ((P'' i).card : ℝ) = (ℓ : ℝ) + (Added i).card := by
      exact_mod_cast (Finset.card_union_of_disjoint (hAdded_disj i)).trans (by rw [hP_card i])
    have h3μ_small : 3 * μ / ε ≤ 1 / 100 := by rw [div_le_iff₀ hε]; linarith only [hμ_tiny, hε]
    nlinarith only [hcard_r, hAdded_le_nk i, h3μ_small, hℓ_ge_nk, hμ_lt_half, hnk_pos]
  · rw [Finset.union_sdiff_cancel_left (hAdded_disj i)]
    have hnk_le_2ℓ : (n : ℝ) / k ≤ 2 * ℓ := by nlinarith only [hℓ_ge_nk, hμ_lt_half, hnk_pos]
    have hℓ_le_P'' : (ℓ : ℝ) ≤ (P'' i).card := by
      rw [← hP_card i]; exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
    calc ((Added i).card : ℝ)
        ≤ (3 * μ / ε) * ((n : ℝ) / k) := hAdded_le_nk i
      _ ≤ (3 * μ / ε) * (2 * ℓ) := mul_le_mul_of_nonneg_left hnk_le_2ℓ (by positivity)
      _ = (6 * μ / ε) * ℓ := by ring
      _ ≤ (6 * μ / ε) * (P'' i).card := mul_le_mul_of_nonneg_left hℓ_le_P'' (by positivity)

/-- **Modified Regularity Redistribution Theorem**: redistributing `V₀` across `P` via any map
`target : V → Fin k` with `target v ∈ G'.modPartnerSet P (f v)` and balanced fiber sizes yields an
exceptional-free modified degree-regular partition `(P'', G'.modCleanedSubgraph P P'')`. -/
theorem modified_regular_of_redistribution {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G'.Adj]
    {k ℓ : ℕ} {ε μ d₀ : ℝ}
    (hε : 0 < ε) (hε_lt1 : ε < 1) (hμ_pos : 0 < μ)
    (hμ_le : μ ≤ min ε (1 / 10) ^ 8 / 1000)
    (hd₀_ge : (9 / 40) * ε ≤ d₀)
    (hk_pos : 0 < k) (hℓ_pos : 0 < ℓ) (hn_pos : 0 < Fintype.card V)
    (hk_sq : 1000 * (k : ℝ) ^ 2 ≤ μ * Fintype.card V)
    {V₀ : Finset V} {P : Fin k → Finset V}
    (hV₀_le : (V₀.card : ℝ) ≤ μ * Fintype.card V)
    (hP_card : ∀ i : Fin k, (P i).card = ℓ)
    (hV₀_disj : ∀ i : Fin k, Disjoint V₀ (P i))
    (hP_disj : Pairwise fun i j : Fin k ↦ Disjoint (P i) (P j))
    (hcov_V : V₀ ∪ Finset.univ.biUnion P = Finset.univ)
    (hG'_le : G' ≤ G)
    (hP_indep : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v)
    (hP_reg : ∀ i j : Fin k, G'.IsRegularPair μ (P i) (P j) ∧
      (G'.interedges (P i) (P j) = ∅ ∨ d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ)))
    (hG'_min : ∀ v : V, (2 / 3) * ε * Fintype.card V < (G'.degree v : ℝ))
    (f target : V → Fin k)
    (hf_spec : ∀ v : V, (3 / 5) * ε * ℓ < ((G'.neighborFinset v ∩ P (f v)).card : ℝ))
    (htarget_mem : ∀ v ∈ V₀, target v ∈ G'.modPartnerSet P (f v))
    (htarget_card : ∀ i : Fin k,
      ((V₀.filter fun v ↦ target v = i).card : ℝ) ≤ (V₀.card : ℝ) / ((ε / 2) * k) + k) :
    let P'' (i : Fin k) : Finset V := P i ∪ V₀.filter fun v ↦ target v = i
    let G'' : SimpleGraph V := G'.modCleanedSubgraph P P''
    (∀ i : Fin k, (1 - ε) * ((Fintype.card V : ℝ) / k) ≤ ((P'' i).card : ℝ) ∧
      ((P'' i).card : ℝ) ≤ (1 + ε ^ 3) * ((Fintype.card V : ℝ) / k)) ∧
      Pairwise (fun i j ↦ Disjoint (P'' i) (P'' j)) ∧
      Finset.univ.biUnion P'' = Finset.univ ∧
      G'' ≤ G ∧
      (∀ i : Fin k, ∀ u ∈ P'' i, ∀ v ∈ P'' i, ¬ G''.Adj u v) ∧
      (∀ i j : Fin k, G''.IsRegularPair (ε ^ 3) (P'' i) (P'' j) ∧
        (G''.interedges (P'' i) (P'' j) = ∅ ∨ ε / 16 ≤ (G''.edgeDensity (P'' i) (P'' j) : ℝ))) ∧
      (∀ i : Fin k, ∀ v ∈ P'' i, ∃ j : Fin k, j ≠ i ∧
        (ε / 2) * ((P'' j).card : ℝ) ≤ ((G''.neighborFinset v ∩ P'' j).card : ℝ)) := by
  intro P'' G''
  let ε₀ := min ε (1 / 10)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le10 : ε₀ ≤ 1 / 10 := min_le_right _ _
  have hμ_le_ε8 : μ ≤ ε ^ 7 * ε₀ / 1000 := by
    have hpow : ε₀ ^ 7 ≤ ε ^ 7 := pow_le_pow_left₀ hε₀_pos.le hε₀_le_ε 7
    have he8 : ε₀ ^ 8 = ε₀ ^ 7 * ε₀ := by ring
    nlinarith only [hμ_le, he8, hpow, hε₀_pos]
  have hμ_tiny : μ ≤ ε / 1000 := by
    have h7 : ε ^ 7 ≤ ε := by
      have h6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le hε_lt1.le
      have : ε ^ 7 = ε ^ 6 * ε := by ring
      nlinarith only [h6, hε, this]
    nlinarith only [hμ_le_ε8, h7, hε₀_le10, hε, hε₀_pos]
  obtain ⟨hg_irrefl, hg_symm, hg_dens, _, _⟩ := modPartnerSet_and_dense_cluster hε
    (lt_of_lt_of_le (by positivity) hd₀_ge) hμ_tiny hk_pos hℓ_pos hn_pos hV₀_le hP_card
    hV₀_disj hP_disj hcov_V hP_indep (fun i j ↦ (hP_reg i j).2) hG'_min
  have hs_add_kl : V₀.card + k * ℓ = Fintype.card V := by
    have hbi_card : (Finset.univ.biUnion P).card = k * ℓ := by
      rw [Finset.card_biUnion fun i _ j _ hij ↦ hP_disj hij]; simp [hP_card]
    have hdisj_u : Disjoint V₀ (Finset.univ.biUnion P) := Finset.disjoint_left.mpr fun x hx₀ hxP ↦
      let ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxP
      Finset.disjoint_left.mp (hV₀_disj i) hx₀ hxi
    have hu := congrArg Finset.card hcov_V
    rwa [Finset.card_union_of_disjoint hdisj_u, hbi_card, Finset.card_univ] at hu
  obtain ⟨hP''_bounds, hP''_le_six_fifths, hAdd_frac⟩ :=
    modAdded_and_part_bounds hε hε_lt1 hμ_pos hμ_le_ε8 hμ_tiny hk_pos hn_pos hk_sq hV₀_le
      hP_card hV₀_disj hs_add_kl htarget_card
  have hP''_disj : Pairwise (fun i j : Fin k ↦ Disjoint (P'' i) (P'' j)) := fun i j hij ↦ by
    dsimp [P'']
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hP_disj hij, (hV₀_disj i).symm.mono_right (Finset.filter_subset _ _)⟩,
      ⟨(hV₀_disj j).mono_left (Finset.filter_subset _ _), Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hij ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)⟩⟩
  have hP''_cov : Finset.univ.biUnion P'' = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases Finset.mem_union.mp (hcov_V.symm ▸ Finset.mem_univ v) with hv₀ | hvP
    · exact ⟨target v, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv₀, rfl⟩)⟩
    · rcases Finset.mem_biUnion.mp hvP with ⟨i, _, hvi⟩
      exact ⟨i, Finset.mem_union_left _ hvi⟩
  have hG''_inter_P : ∀ i j : Fin k, j ∈ G'.modPartnerSet P i →
      ∀ A₀ ⊆ P i, ∀ B₀ ⊆ P j, G''.interedges A₀ B₀ = G'.interedges A₀ B₀ :=
    fun i j hjg A₀ hA₀ B₀ hB₀ ↦ by
      ext ⟨u, w⟩
      simp only [G''.mk_mem_interedges_iff, G'.mk_mem_interedges_iff]
      exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hu, hw, hadj⟩ ↦
        ⟨hu, hw, hadj, i, j, Finset.mem_union_left _ (hA₀ hu),
          Finset.mem_union_left _ (hB₀ hw), hjg⟩⟩
  refine ⟨hP''_bounds, hP''_disj, hP''_cov, fun _ _ h ↦ hG'_le h.1, ?_, ?_, ?_⟩
  · intro i u hu w hw ⟨_, i', j', hu', hw', hj'⟩
    have hi' : i' = i := by by_contra hne; exact Finset.disjoint_left.mp (hP''_disj hne) hu' hu
    have hj'_eq : j' = i := by by_contra hne; exact Finset.disjoint_left.mp (hP''_disj hne) hw' hw
    rw [hi', hj'_eq] at hj'; exact hg_irrefl i hj'
  · intro i j
    by_cases hjg : j ∈ G'.modPartnerSet P i
    · let δ : ℝ := 6 * μ / ε
      have hδ_pos : 0 ≤ δ := by dsimp [δ]; positivity
      have hδ_bound : δ ≤ (6 / 10000) * ε ^ 6 := by
        dsimp [δ]; rw [div_le_iff₀ hε]
        have h1 : (6 / 10000) * ε ^ 6 * ε = (6 / 10000) * ε ^ 7 := by ring
        nlinarith only [h1, hμ_le_ε8, hε₀_le10, pow_pos hε 7, hε₀_pos]
      have hε3_pos : 0 < ε ^ 3 := pow_pos hε 3
      have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε_lt1.le
      have hδ'_le : δ / ε ^ 3 ≤ (6 / 10000) * ε ^ 3 := by
        rw [div_le_iff₀ hε3_pos]
        linarith only [hδ_bound, show (6 / 10000) * ε ^ 3 * ε ^ 3 = (6 / 10000) * ε ^ 6 by ring]
      have hμ_le_ε3 : μ ≤ (1 / 10000) * ε ^ 3 := by
        have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε_lt1.le
        have h73 : ε ^ 7 ≤ ε ^ 3 := by
          have : ε ^ 7 = ε ^ 4 * ε ^ 3 := by ring
          nlinarith only [h4, hε3_pos, this]
        nlinarith only [hμ_le_ε8, h73, hε₀_le10, hε3_pos, hε₀_pos]
      have hδ_le_ε3 : δ ≤ (6 / 10000) * ε ^ 3 := by
        have h63 : ε ^ 6 ≤ ε ^ 3 := by
          have : ε ^ 6 = ε ^ 3 * ε ^ 3 := by ring
          nlinarith only [hε3_le1, hε3_pos, this]
        nlinarith only [hδ_bound, h63, hε3_pos]
      have hReg_G'' : G''.IsRegularPair (ε ^ 3) (P'' i) (P'' j) :=
        regularPair_of_small_extension Finset.subset_union_left Finset.subset_union_left
          (hG''_inter_P i j hjg) (hP_reg i j).1 hδ_pos hε3_pos (hAdd_frac i) (hAdd_frac j)
          (by nlinarith only [hδ'_le, hε3_le1]) (by linarith only [hμ_le_ε3, hε3_pos])
          (by linarith only [hδ'_le, hμ_le_ε3, hδ_le_ε3, hε3_pos])
      refine ⟨hReg_G'', Or.inr ?_⟩
      have hinter_r : ((G'.interedges (P i) (P j)).card : ℝ) ≤
          (G''.interedges (P'' i) (P'' j)).card := by
        rw [← hG''_inter_P i j hjg (P i) Finset.Subset.rfl (P j) Finset.Subset.rfl]
        exact Nat.cast_le.mpr (Finset.card_le_card
          (G''.interedges_mono Finset.subset_union_left Finset.subset_union_left))
      have hd_G' : d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ) := (hg_dens i j).mp hjg
      have hcard_G' : ((ℓ : ℝ) * ℓ) * (G'.edgeDensity (P i) (P j) : ℝ) =
          ((G'.interedges (P i) (P j)).card : ℝ) := by
        simpa [hP_card i, hP_card j] using G'.card_mul_card_mul_edgeDensity_real (P i) (P j)
      have hcard_G'' := G''.card_mul_card_mul_edgeDensity_real (P'' i) (P'' j)
      have hℓ_r_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_pos
      have hprod_le : ((P'' i).card : ℝ) * (P'' j).card ≤ (36 / 25) * ((ℓ : ℝ) * ℓ) := by
        have := mul_le_mul (hP''_le_six_fifths i) (hP''_le_six_fifths j)
          (Nat.cast_nonneg _) (by positivity)
        linarith only [show ((6 : ℝ) / 5 * ℓ) * (6 / 5 * ℓ) = (36 / 25) * ((ℓ : ℝ) * ℓ) by ring,
          this]
      have hP''_prod_pos : 0 < ((P'' i).card : ℝ) * (P'' j).card := by
        have hi_ge : (ℓ : ℝ) ≤ (P'' i).card := by
          rw [← hP_card i]; exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
        have hj_ge : (ℓ : ℝ) ≤ (P'' j).card := by
          rw [← hP_card j]; exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
        nlinarith only [hi_ge, hj_ge, hℓ_r_pos]
      nlinarith only [hd_G', hd₀_ge, hcard_G', hcard_G'', hinter_r, hprod_le, hP''_prod_pos, hε]
    · have hemp : G''.interedges (P'' i) (P'' j) = ∅ := by
        ext ⟨u, w⟩; simp only [Finset.notMem_empty, iff_false, G''.mk_mem_interedges_iff]
        rintro ⟨hu, hw, _, i', j', hu', hw', hj'⟩
        have hi' : i' = i := by by_contra hne; exact Finset.disjoint_left.mp (hP''_disj hne) hu' hu
        have hj'_eq : j' = j := by
          by_contra hne; exact Finset.disjoint_left.mp (hP''_disj hne) hw' hw
        rw [hi', hj'_eq] at hj'; exact hjg hj'
      exact ⟨(isRegularPair_of_interedges_empty hemp (by positivity)).1, Or.inl hemp⟩
  · intro i v hv
    let j : Fin k := f v
    have hfv_gt := hf_spec v
    have hjg : j ∈ G'.modPartnerSet P i := by
      rcases Finset.mem_union.mp hv with hvPi | hvAdd
      · have hℓ_r_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_pos
        have hnb_pos : 0 < (G'.neighborFinset v ∩ P j).card := by
          exact_mod_cast (by nlinarith only [hfv_gt, hε, hℓ_r_pos] :
            (0 : ℝ) < (G'.neighborFinset v ∩ P j).card)
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hnb_pos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          ⟨(v, w₀), G'.mk_mem_interedges_iff.mpr ⟨hvPi, (Finset.mem_inter.mp hw₀).2,
            (G'.mem_neighborFinset v w₀).mp (Finset.mem_inter.mp hw₀).1⟩⟩⟩
      · rcases Finset.mem_filter.mp hvAdd with ⟨hv₀, ht_eq⟩
        exact (hg_symm i j).mpr (ht_eq ▸ htarget_mem v hv₀)
    have hsub_nb : G'.neighborFinset v ∩ P j ⊆ G''.neighborFinset v ∩ P'' j := fun w hw ↦ by
      rcases Finset.mem_inter.mp hw with ⟨hw_adj, hw_Pj⟩
      exact Finset.mem_inter.mpr ⟨(G''.mem_neighborFinset v w).mpr
        ⟨(G'.mem_neighborFinset v w).mp hw_adj, i, j, hv,
          Finset.mem_union_left _ hw_Pj, hjg⟩, Finset.mem_union_left _ hw_Pj⟩
    have hcard_ge : ((G'.neighborFinset v ∩ P j).card : ℝ) ≤
        (G''.neighborFinset v ∩ P'' j).card := Nat.cast_le.mpr (Finset.card_le_card hsub_nb)
    exact ⟨j, fun h ↦ hg_irrefl i (h ▸ hjg),
      by nlinarith only [hfv_gt, hcard_ge, hP''_le_six_fifths j, hε]⟩

/-- **Modified Degree-Form Regularity Lemma**: for every `0 < ε` and `1 ≤ K`, there exists `N ≥ K`
such that every finite graph `G` on `n > N` vertices with minimum degree `∀ v, ε * n ≤ G.degree v`
admits a partition `P'' : Fin k → Finset V` (`K ≤ k ≤ N`) and a subgraph `G'' ≤ G` with:
1. `(1 - ε) * (n / k) ≤ #(P'' i) ≤ (1 + ε ^ 3) * (n / k)`,
2. each `P'' i` is independent in `G''`,
3. each `(P'' i, P'' j)` is `(ε ^ 3)`-regular in `G''` with density `0` or `≥ ε / 16`,
4. each `v ∈ P'' i` has at least `(ε / 2) * #(P'' j)` `G''`-neighbors in some `P'' j` (`j ≠ i`). -/
theorem exists_modified_degree_regular_partition {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N : ℕ, K ≤ N ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N < Fintype.card V →
        (∀ v : V, ε * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        ∃ (k : ℕ) (P'' : Fin k → Finset V) (G'' : SimpleGraph V),
          ∃ (_ : DecidableRel G''.Adj),
          K ≤ k ∧ k ≤ N ∧
          (∀ i : Fin k, (1 - ε) * ((Fintype.card V : ℝ) / k) ≤ ((P'' i).card : ℝ) ∧
            ((P'' i).card : ℝ) ≤ (1 + ε ^ 3) * ((Fintype.card V : ℝ) / k)) ∧
          Pairwise (fun i j ↦ Disjoint (P'' i) (P'' j)) ∧
          Finset.univ.biUnion P'' = Finset.univ ∧
          G'' ≤ G ∧
          (∀ i : Fin k, ∀ u ∈ P'' i, ∀ v ∈ P'' i, ¬ G''.Adj u v) ∧
          (∀ i j : Fin k, G''.IsRegularPair (ε ^ 3) (P'' i) (P'' j) ∧
            (G''.interedges (P'' i) (P'' j) = ∅ ∨ ε / 16 ≤ (G''.edgeDensity (P'' i) (P'' j) : ℝ))) ∧
          (∀ i : Fin k, ∀ v ∈ P'' i, ∃ j : Fin k, j ≠ i ∧
            (ε / 2) * ((P'' j).card : ℝ) ≤ ((G''.neighborFinset v ∩ P'' j).card : ℝ)) := by
  by_cases hε_ge1 : 1 ≤ ε
  · refine ⟨K, le_rfl, fun {V} _ _ G _ hN_lt hmin_deg ↦ ?_⟩
    exfalso
    have hn_pos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hn_pos
    have hdeg_lt : (G.degree v₀ : ℝ) < Fintype.card V :=
      Nat.cast_lt.mpr (G.degree_lt_card_verts v₀)
    have hn_r : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn_pos
    nlinarith only [hmin_deg v₀, hε_ge1, hn_r, hdeg_lt]
  · have hε_lt1 : ε < 1 := not_le.mp hε_ge1
    let ε₀ : ℝ := min ε (1 / 10)
    have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
    have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
    have hε₀_le10 : ε₀ ≤ 1 / 10 := min_le_right _ _
    let μ : ℝ := ε₀ ^ 8 / 1000
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    have hμ_tiny : μ ≤ ε / 1000 := by
      have hμ8 : μ ≤ ε ^ 7 * ε₀ / 1000 := by
        have hpow : ε₀ ^ 7 ≤ ε ^ 7 := pow_le_pow_left₀ hε₀_pos.le hε₀_le_ε 7
        have he8 : ε₀ ^ 8 = ε₀ ^ 7 * ε₀ := by ring
        dsimp [μ]; nlinarith only [he8, hpow, hε₀_pos]
      have h7 : ε ^ 7 ≤ ε := by
        have h6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le hε_lt1.le
        have he7 : ε ^ 7 = ε ^ 6 * ε := by ring
        nlinarith only [he7, h6, hε]
      nlinarith only [hμ8, h7, hε₀_le10, hε, hε₀_pos]
    obtain ⟨N₀, hK_N₀, hKS⟩ :=
      exists_two_param_degree_regular_partition hμ_pos (d₀ := ε / 4) (γ := ε / 3)
        (by positivity) (by linarith only [hε]) hK
    obtain ⟨C_N, hC_N⟩ := exists_nat_gt ((1000 * (N₀ : ℝ) ^ 2) / μ)
    let N : ℕ := max N₀ C_N
    refine ⟨N, hK_N₀.trans (le_max_left _ _), ?_⟩
    intro V _ _ G _ hN_lt hmin_deg
    classical
    let n : ℕ := Fintype.card V
    obtain ⟨k, ℓ, V₀, P, G', _, hk_K, hk_N₀, hℓ_pos, hV₀_le, hP_card, hV₀_disj, hP_disj,
      hcov_V, hG'_le, _, hP_indep, hP_reg, hG'_deg⟩ :=
      hKS G ((le_max_left N₀ C_N).trans_lt hN_lt)
    have hk_pos : 0 < k := by omega
    have hG'_min : ∀ v : V, (2 / 3) * ε * n < (G'.degree v : ℝ) :=
      fun v ↦ by linarith only [hmin_deg v, hG'_deg v]
    obtain ⟨_, _, _, hg_card_gt, hex_dense⟩ :=
      modPartnerSet_and_dense_cluster hε (by positivity : 0 < ε / 4) hμ_tiny hk_pos hℓ_pos
        (by omega) hV₀_le hP_card hV₀_disj hP_disj hcov_V hP_indep (fun i j ↦ (hP_reg i j).2)
        hG'_min
    let f : V → Fin k := fun v ↦ Classical.choose (hex_dense v)
    obtain ⟨target, htarget_mem, htarget_card⟩ :=
      roundRobin_all_fibers V₀ f (G'.modPartnerSet P) (by positivity : 0 < (ε / 2) * k) hg_card_gt
    have hk_sq : 1000 * (k : ℝ) ^ 2 ≤ μ * n := by
      have hk2_le : (k : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk_N₀) 2
      have h1000 : (1000 * (N₀ : ℝ) ^ 2) / μ < n :=
        hC_N.trans (Nat.cast_lt.mpr ((le_max_right N₀ C_N).trans_lt hN_lt))
      have := (div_lt_iff₀ hμ_pos).mp h1000
      nlinarith only [this, hk2_le]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      modified_regular_of_redistribution hε hε_lt1 hμ_pos le_rfl (by linarith only [hε]) hk_pos
        hℓ_pos (by omega) hk_sq hV₀_le hP_card hV₀_disj hP_disj hcov_V hG'_le hP_indep hP_reg
        hG'_min f target (fun v ↦ Classical.choose_spec (hex_dense v)) htarget_mem htarget_card
    exact ⟨k, fun i ↦ P i ∪ V₀.filter fun v ↦ target v = i,
      G'.modCleanedSubgraph P fun i ↦ P i ∪ V₀.filter fun v ↦ target v = i,
      inferInstance, hk_K, hk_N₀.trans (le_max_left _ _), h1, h2, h3, h4, h5, h6, h7⟩

end SimpleGraph
