/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Amenable.UniformRokhlin.CastleStep
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Dynamics.Minimal

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.GroupTheory.Amenable.Int

/-!
# The Kerr–Szabó Theorem: From Small Boundary Property to Uniform Rokhlin Property

This module formalizes the Kerr–Szabó theorem under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): every free continuous action of a discrete amenable group on a
compact metrizable space with the small boundary property satisfies the uniform Rokhlin property,
and in particular every free minimal topological dynamical system of a countable discrete amenable
group on a compact metrizable space with the small boundary property has the uniform Rokhlin
property. Non-vacuity and hypothesis-sharpness witnesses are also formalized.

## Main results

* `PaperLib.Dynamics.exists_uniformRokhlin_castle_of_hasSmallBoundaryProperty`: Kerr–Szabó
  theorem with nonempty closed bases and Følner symmetric-difference refinements.
* `PaperLib.Dynamics.hasUniformRokhlinProperty_of_hasSmallBoundaryProperty`: SBP implies URP for
  free continuous actions on compact metrizable spaces (including free minimal systems of
  countable discrete amenable groups).
* `PaperLib.Dynamics.hasUniformRokhlinProperty_zmod_two`,
  `PaperLib.Dynamics.hasSmallBoundaryProperty_irrational_rotation`,
  `PaperLib.Dynamics.hasUniformRokhlinProperty_irrational_rotation`,
  `PaperLib.Dynamics.not_hasUniformRokhlinProperty_trivial_punit`,
  `PaperLib.Dynamics.not_hasSmallBoundaryProperty_antipodal_circle`,
  `PaperLib.Dynamics.not_hasUniformRokhlinProperty_antipodal_circle`: non-vacuity and hypothesis
  sharpness witnesses.

## References

* D. Kerr and G. Szabó, *Almost finiteness and the small boundary property*, Communications in
  Mathematical Physics **374** (2020), 1–31, `doi:10.1007/s00220-019-03519-z`.
* D. Kerr, *Dimension, comparison, and almost finiteness*, Journal of the European Mathematical
  Society **22** (2020), 3697–3745, `doi:10.4171/jems/995`.
* E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel Journal of Mathematics
  **115**(1) (2000), 1–24, `doi:10.1007/bf02810577`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology symmDiff

namespace PaperLib.Dynamics

/-! ### 5. The Kerr–Szabó theorem and sharpness witnesses -/

section MainTheorem

private lemma isFolnerInvariant_refinements {G : Type*} [Group G] [DecidableEq G]
    {K : Finset G} {ε : ℝ} (hε : 0 < ε) {S : Finset G}
    (hS : Group.IsFolnerInvariant (insert 1 K) (min ε 1 / (4 * ((K.card : ℝ) + 1))) S) :
    Group.IsFolnerInvariant K ε S ∧
      (∀ g ∈ K, (((g • S) ∆ S).card : ℝ) < ε * (S.card : ℝ)) ∧
      (K.Nonempty → (((K.biUnion fun g ↦ g • S) ∆ S).card : ℝ) < ε * (S.card : ℝ)) := by
  let ε₁ : ℝ := min ε 1 / (4 * ((K.card : ℝ) + 1))
  have hden_ge : (4 : ℝ) ≤ 4 * ((K.card : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (K.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hε₁_le_ε : ε₁ ≤ ε / 4 := by
    dsimp [ε₁]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmin : min ε 1 ≤ ε := min_le_left ε 1
    nlinarith [show (0 : ℝ) ≤ (K.card : ℝ) by positivity]
  have hε₁_lt_ε : ε₁ < ε := hε₁_le_ε.trans_lt (by linarith)
  have hS_K : Group.IsFolnerInvariant K ε S :=
    (hS.of_subset (Finset.subset_insert 1 K)).mono_eps hε₁_lt_ε.le
  have hsdiff_card : ∀ g : G, ((g • S \ S).card : ℝ) = ((S \ g • S).card : ℝ) := fun g ↦ by
    have h1 := Finset.card_sdiff_add_card_inter (g • S) S
    have h2 := Finset.card_sdiff_add_card_inter S (g • S)
    have hcard : (g • S).card = S.card := Finset.card_smul_finset g S
    rw [Finset.inter_comm S (g • S)] at h2
    have h_nat : (g • S \ S).card = (S \ g • S).card := by omega
    exact_mod_cast h_nat
  have hsdiff_lt : ∀ g ∈ K, ((S \ g • S).card : ℝ) < ε₁ * (S.card : ℝ) := fun g hg ↦ by
    have hnc := hS.ncard_sdiff_lt (Finset.mem_insert_self 1 K) (Finset.mem_insert_of_mem hg)
    have heq : ((S : Set G) \ (g • (S : Set G))) = ↑(S \ g • S) := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_smul_set, Finset.mem_sdiff,
        Finset.mem_smul_finset, smul_eq_mul]
    rwa [heq, Set.ncard_coe_finset] at hnc
  have hsymm_g : ∀ g ∈ K, (((g • S) ∆ S).card : ℝ) < ε * (S.card : ℝ) := fun g hg ↦ by
    have hsub : (g • S) ∆ S = (g • S \ S) ∪ (S \ g • S) := Finset.symmDiff_def (g • S) S
    have hle : (((g • S) ∆ S).card : ℝ) ≤ ((g • S \ S).card : ℝ) + ((S \ g • S).card : ℝ) := by
      rw [hsub]
      exact_mod_cast Finset.card_union_le _ _
    have hlt := hsdiff_lt g hg
    have h2ε₁ : 2 * ε₁ < ε := by linarith
    have hS_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.nonempty.card_pos
    nlinarith [hsdiff_card g]
  have hsymm_union : K.Nonempty →
      (((K.biUnion fun g ↦ g • S) ∆ S).card : ℝ) < ε * (S.card : ℝ) := by
    rintro ⟨g₀, hg₀⟩
    have hsub : (K.biUnion fun g ↦ g • S) ∆ S ⊆
        (K.biUnion fun g ↦ g • S \ S) ∪ (S \ g₀ • S) := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_union]
      rcases hx with ⟨hxU, hxS⟩ | ⟨hxS, hxU⟩
      · left
        rcases Finset.mem_biUnion.1 hxU with ⟨g, hg, hxg⟩
        exact Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_sdiff.2 ⟨hxg, hxS⟩⟩
      · right
        refine Finset.mem_sdiff.2 ⟨hxS, fun hmem ↦ hxU ?_⟩
        exact Finset.mem_biUnion.2 ⟨g₀, hg₀, hmem⟩
    have hle1 : (((K.biUnion fun g ↦ g • S) ∆ S).card : ℝ) ≤
        ∑ g ∈ K, ((g • S \ S).card : ℝ) + ((S \ g₀ • S).card : ℝ) := by
      have hcard_le := Finset.card_le_card hsub
      have hunion := Finset.card_union_le (K.biUnion fun g ↦ g • S \ S) (S \ g₀ • S)
      have hbi : (K.biUnion fun g ↦ g • S \ S).card ≤ ∑ g ∈ K, (g • S \ S).card :=
        Finset.card_biUnion_le
      have : ((K.biUnion fun g ↦ g • S) ∆ S).card ≤
          ∑ g ∈ K, (g • S \ S).card + (S \ g₀ • S).card := hcard_le.trans (hunion.trans (by omega))
      exact_mod_cast this
    have hsum_lt : ∑ g ∈ K, ((g • S \ S).card : ℝ) ≤
        ∑ _g ∈ K, ε₁ * (S.card : ℝ) := by
      refine Finset.sum_le_sum fun g hg ↦ ?_
      rw [hsdiff_card g]
      exact (hsdiff_lt g hg).le
    have hsum_const : ∑ _g ∈ K, ε₁ * (S.card : ℝ) = (K.card : ℝ) * (ε₁ * (S.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hlt2 := hsdiff_lt g₀ hg₀
    have hε₁_K : ((K.card : ℝ) + 1) * ε₁ ≤ ε / 4 := by
      dsimp [ε₁]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hmin : min ε 1 ≤ ε := min_le_left ε 1
      nlinarith [show (0 : ℝ) ≤ (K.card : ℝ) by positivity]
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.nonempty.card_pos
    have hlt_tot : ((K.card : ℝ) + 1) * ε₁ * (S.card : ℝ) < ε * (S.card : ℝ) := by
      nlinarith
    linarith [hle1, hsum_lt, hsum_const, hlt2, hlt_tot]
  exact ⟨hS_K, hsymm_g, hsymm_union⟩

/-- **Kerr–Szabó theorem (castle refinement form)**: every free continuous action of a discrete
amenable group on a compact metrizable space with the small boundary property admits, for every
finite `K : Finset G` and `ε > 0`, finitely many nonempty closed bases `B : Fin S → Set X` and
`(K, ε)`-invariant shapes `Γ : Fin S → Finset G` satisfying the Følner symmetric-difference bounds
with pairwise disjoint translates leaving remainder of orbit capacity `< ε`. -/
theorem exists_uniformRokhlin_castle_of_hasSmallBoundaryProperty {G X : Type*} [Group G]
    [DecidableEq G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hsbp : HasSmallBoundaryProperty G X) (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : ℕ) (B : Fin S → Set X) (Γ : Fin S → Finset G),
      (∀ s, IsClosed (B s)) ∧
      (∀ s, (B s).Nonempty) ∧
      (∀ s, Group.IsFolnerInvariant K ε (Γ s)) ∧
      (∀ s, ∀ g ∈ K, (((g • Γ s) ∆ Γ s).card : ℝ) < ε * ((Γ s).card : ℝ)) ∧
      (K.Nonempty → ∀ s, (((K.biUnion fun g ↦ g • Γ s) ∆ Γ s).card : ℝ) < ε * ((Γ s).card : ℝ)) ∧
      (∀ ⦃s₁ s₂ : Fin S⦄ ⦃γ₁ γ₂ : G⦄,
        γ₁ ∈ Γ s₁ → γ₂ ∈ Γ s₂ → (s₁, γ₁) ≠ (s₂, γ₂) →
          Disjoint (γ₁ • B s₁) (γ₂ • B s₂)) ∧
      orbitCapacity G (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ < ε := by
  classical
  by_cases hX : Nonempty X
  · let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    let K₁ : Finset G := insert 1 K
    have h1K₁ : (1 : G) ∈ K₁ := Finset.mem_insert_self 1 K
    let ε₁ : ℝ := min ε 1 / (4 * ((K.card : ℝ) + 1))
    have hε₁_pos : 0 < ε₁ := by positivity
    let η₀ : ℝ := min (ε / 4) (1 / 2)
    have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by norm_num)
    have hη₀_le : η₀ ≤ 1 / 2 := min_le_right _ _
    have hη₀_le_ε : η₀ ≤ ε / 4 := min_le_left _ _
    obtain ⟨θ, hθ_pos, hθ_lt, hstab⟩ :=
      Group.exists_isFolnerInvariant_of_subset_card_ge K₁ hε₁_pos
    let c₀ : ℝ := θ * η₀ ^ 2 / 16
    let δ₀ : ℝ := θ * η₀ ^ 2 / 32
    have hc₀_pos : 0 < c₀ := by positivity
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_lt_c₀ : δ₀ < c₀ := by
      dsimp [c₀, δ₀]
      have hpos : 0 < θ * η₀ ^ 2 := by positivity
      linarith
    have hδ₀_lt_η₀ : δ₀ < η₀ := by
      dsimp [δ₀]
      have h1 : θ * η₀ ≤ 1 / 4 := by nlinarith
      have hpow : θ * η₀ ^ 2 = (θ * η₀) * η₀ := by ring
      nlinarith [hpow, h1, hη₀_pos]
    have h_ind : ∀ k : ℕ, ∃ C : OpenSmallBoundaryCastle G X K₁ ε₁,
        ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
          (k : ℝ) * c₀ ≤ (μ C.support).toReal ∨ 1 - η₀ - δ₀ < (μ C.support).toReal := by
      intro k
      induction k with
      | zero =>
          refine ⟨{
            numTowers := 0
            shape := Fin.elim0
            base := Fin.elim0
            isFolnerInvariant := fun i ↦ i.elim0
            isOpen_base := fun i ↦ i.elim0
            isSmallSet_frontier_base := fun i ↦ i.elim0
            pairwiseDisjoint := fun i ↦ i.elim0 }, fun μ _ _ ↦ Or.inl ?_⟩
          simp [ENNReal.toReal_nonneg]
      | succ k ih =>
          obtain ⟨C_k, hC_k⟩ := ih
          obtain ⟨C_next, hstep⟩ := exists_openSmallBoundaryCastle_step hfree hsbp h1K₁
            hη₀_pos hη₀_le hθ_pos hθ_lt (fun hT hsub hcard ↦ hstab hT hsub hcard) C_k
          refine ⟨C_next, fun μ hprob hinv ↦ ?_⟩
          obtain ⟨h_drop, h_gain⟩ := hstep μ hprob hinv
          by_cases hgt : 1 - η₀ < (μ C_k.support).toReal
          · right
            dsimp only [δ₀]
            linarith
          · rw [not_lt] at hgt
            have hR_ge : η₀ ≤ (μ C_k.supportᶜ).toReal := by
              have hcompl : μ C_k.supportᶜ = 1 - μ C_k.support := by
                rw [measure_compl C_k.isOpen_support.measurableSet (measure_ne_top μ _),
                  measure_univ]
              have hle1 : μ C_k.support ≤ 1 :=
                (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := μ))
              rw [hcompl, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
              linarith
            have hup := h_gain hR_ge
            rcases hC_k μ hprob hinv with hleft | hright
            · left
              push_cast
              dsimp only [c₀] at hleft ⊢
              linarith
            · right
              dsimp only [c₀, δ₀] at hright ⊢
              have hpos : 0 < θ * η₀ ^ 2 := by positivity
              linarith
    let N : ℕ := Nat.ceil (1 / c₀) + 1
    obtain ⟨C_N, hC_N⟩ := h_ind N
    have hN_gt : (1 : ℝ) < (N : ℝ) * c₀ := by
      have h1 : 1 / c₀ ≤ (Nat.ceil (1 / c₀) : ℝ) := Nat.le_ceil _
      have h2 : (1 : ℝ) < ((Nat.ceil (1 / c₀) : ℝ) + 1) * c₀ := by
        have := mul_le_mul_of_nonneg_right h1 hc₀_pos.le
        rw [div_mul_cancel₀ _ hc₀_pos.ne'] at this
        nlinarith [hc₀_pos]
      simpa [N] using h2
    have h_ocap_RN : orbitCapacity G C_N.supportᶜ < ε / 2 := by
      obtain ⟨μ, hprob, hinv, hμ_eq⟩ :=
        MulAction.exists_smulInvariant_measure_toReal_eq_upperBanachDensity (G := G)
          (C_N.isOpen_support.isClosed_compl)
      have hμ_le_one : (μ C_N.support).toReal ≤ 1 := by
        have h := ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (Set.subset_univ C_N.support)).trans_eq (measure_univ (μ := μ)))
        simpa using h
      have h_right : 1 - η₀ - δ₀ < (μ C_N.support).toReal := by
        rcases hC_N μ hprob hinv with hleft | hright
        · exfalso; linarith
        · exact hright
      have h_compl : μ C_N.supportᶜ = 1 - μ C_N.support := by
        rw [measure_compl C_N.isOpen_support.measurableSet (measure_ne_top μ _), measure_univ]
      have hle1 : μ C_N.support ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := μ))
      have h_compl_real : (μ C_N.supportᶜ).toReal = 1 - (μ C_N.support).toReal := by
        rw [h_compl, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
      rw [orbitCapacity_eq_upperBanachDensity, ← hμ_eq, h_compl_real]
      linarith
    let M_tot : ℝ := 1 + ∑ j : Fin C_N.numTowers, ((C_N.shape j).card : ℝ)
    have hM_tot_pos : 0 < M_tot := by
      have : 0 ≤ ∑ j : Fin C_N.numTowers, ((C_N.shape j).card : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    have h_shrink : ∀ j : Fin C_N.numTowers, ∃ B_j : Set X,
        IsClosed B_j ∧ B_j ⊆ C_N.base j ∧
          orbitCapacity G (C_N.base j \ B_j) < ε / (2 * M_tot) := fun j ↦
      exists_isClosed_subset_orbitCapacity_lt (C_N.isOpen_base j) (C_N.isSmallSet_frontier_base j)
        (by positivity)
    choose B_tilde hB_cl hB_sub hB_ocap using h_shrink
    let keep : Finset (Fin C_N.numTowers) := Finset.univ.filter fun j ↦ (B_tilde j).Nonempty
    let e := keep.equivFin
    let S : ℕ := keep.card
    let B : Fin S → Set X := fun s ↦ B_tilde (e.symm s).1
    let Γ : Fin S → Finset G := fun s ↦ C_N.shape (e.symm s).1
    refine ⟨S, B, Γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun s ↦ hB_cl (e.symm s).1
    · exact fun s ↦ (Finset.mem_filter.1 (e.symm s).2).2
    · exact fun s ↦ (isFolnerInvariant_refinements hε (C_N.isFolnerInvariant (e.symm s).1)).1
    · exact fun s ↦ (isFolnerInvariant_refinements hε (C_N.isFolnerInvariant (e.symm s).1)).2.1
    · exact fun hK s ↦
        (isFolnerInvariant_refinements hε (C_N.isFolnerInvariant (e.symm s).1)).2.2 hK
    · intro s₁ s₂ γ₁ γ₂ hγ₁ hγ₂ hne
      have hne' : ((e.symm s₁).1, γ₁) ≠ ((e.symm s₂).1, γ₂) := by
        intro heq
        apply hne
        rcases Prod.ext_iff.1 heq with ⟨hj, rfl⟩
        exact Prod.ext (e.symm.injective (Subtype.ext hj)) rfl
      exact (C_N.pairwiseDisjoint hγ₁ hγ₂ hne').mono
        (Set.smul_set_mono (hB_sub _)) (Set.smul_set_mono (hB_sub _))
    · let errSet : Set X := C_N.supportᶜ ∪
        ⋃ j : Fin C_N.numTowers, ⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j)
      have h_sub_err : (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ ⊆ errSet := by
        intro x hx
        by_cases hxN : x ∈ C_N.support
        · right
          rw [C_N.mem_support_iff] at hxN
          rcases hxN with ⟨j, γ, hγ, y, hyBase, rfl⟩
          refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨γ, hγ, y, ⟨hyBase, ?_⟩, rfl⟩⟩
          intro hyB
          apply hx
          have hj_keep : j ∈ keep := Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨y, hyB⟩⟩
          refine Set.mem_iUnion.2 ⟨e ⟨j, hj_keep⟩, Set.mem_iUnion₂.2 ⟨γ, ?_, y, ?_, rfl⟩⟩
          · simpa [Γ] using hγ
          · simpa [B] using hyB
        · exact Or.inl hxN
      have h_err_ocap : orbitCapacity G errSet < ε := by
        have hu := orbitCapacity_union_le (G := G) C_N.supportᶜ
          (⋃ j : Fin C_N.numTowers, ⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j))
        have hbi1 : orbitCapacity G (⋃ j : Fin C_N.numTowers,
            ⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j)) ≤
            ∑ j : Fin C_N.numTowers,
              orbitCapacity G (⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j)) := by
          simpa using orbitCapacity_biUnion_finset_le (G := G) Finset.univ
            (fun j : Fin C_N.numTowers ↦ ⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j))
        have hbi2 : ∀ j : Fin C_N.numTowers,
            orbitCapacity G (⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j)) ≤
              ((C_N.shape j).card : ℝ) * orbitCapacity G (C_N.base j \ B_tilde j) := fun j ↦ by
          have hle := orbitCapacity_biUnion_finset_le (G := G) (C_N.shape j)
            (fun γ ↦ γ • (C_N.base j \ B_tilde j))
          simp_rw [orbitCapacity_smul_set, Finset.sum_const, nsmul_eq_mul] at hle
          exact hle
        have hsum_le : ∑ j : Fin C_N.numTowers,
            ((C_N.shape j).card : ℝ) * orbitCapacity G (C_N.base j \ B_tilde j) ≤
            ∑ j : Fin C_N.numTowers, ((C_N.shape j).card : ℝ) * (ε / (2 * M_tot)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hB_ocap j).le (Nat.cast_nonneg _)
        have hsum_eq : ∑ j : Fin C_N.numTowers, ((C_N.shape j).card : ℝ) * (ε / (2 * M_tot)) =
            (M_tot - 1) * (ε / (2 * M_tot)) := by
          rw [← Finset.sum_mul]
          dsimp [M_tot]
          ring
        have h_frac : (M_tot - 1) * (ε / (2 * M_tot)) < ε / 2 := by
          have h1 : (M_tot - 1) / M_tot < 1 := by
            rw [div_lt_one hM_tot_pos]
            linarith
          have h2 : (M_tot - 1) * (ε / (2 * M_tot)) = ((M_tot - 1) / M_tot) * (ε / 2) := by
            field_simp
          rw [h2]
          exact mul_lt_of_lt_one_left (by positivity) h1
        have hsum_tot : orbitCapacity G (⋃ j : Fin C_N.numTowers,
            ⋃ γ ∈ C_N.shape j, γ • (C_N.base j \ B_tilde j)) ≤ (M_tot - 1) * (ε / (2 * M_tot)) :=
          (hbi1.trans (Finset.sum_le_sum fun j _ ↦ hbi2 j)).trans (hsum_le.trans_eq hsum_eq)
        linarith [hu, hsum_tot, h_ocap_RN, h_frac]
      exact (orbitCapacity_mono h_sub_err).trans_lt h_err_ocap
  · refine ⟨0, Fin.elim0, Fin.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0,
      fun s ↦ s.elim0, fun _ s ↦ s.elim0, fun s₁ ↦ s₁.elim0, ?_⟩
    have : IsEmpty X := not_nonempty_iff.1 hX
    rw [orbitCapacity_of_isEmpty]
    exact hε

/-- **Kerr–Szabó theorem**: every free continuous action of a discrete amenable group on a compact
metrizable space with the small boundary property satisfies the uniform Rokhlin property. -/
theorem hasUniformRokhlinProperty_of_hasSmallBoundaryProperty {G X : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hsbp : HasSmallBoundaryProperty G X) :
    HasUniformRokhlinProperty G X := by
  classical
  intro K ε hε
  obtain ⟨S, B, Γ, hcl, _, hfol, _, _, hdisj, hocap⟩ :=
    exists_uniformRokhlin_castle_of_hasSmallBoundaryProperty hfree hsbp K hε
  exact ⟨S, B, Γ, hcl, hfol, hdisj, hocap⟩

end MainTheorem

section Witnesses

/-- The irrational rotation action of `Multiplicative ℤ` on `UnitAddCircle` by `n • √2`. -/
@[expose, instance_reducible]
noncomputable def irrationalRotationAction : MulAction (Multiplicative ℤ) UnitAddCircle where
  smul n x := QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℝ) * Real.sqrt 2) + x
  one_smul x := by
    change QuotientAddGroup.mk (((0 : ℤ) : ℝ) * Real.sqrt 2) + x = x
    simp
  mul_smul m n x := by
    change QuotientAddGroup.mk (((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℝ) *
      Real.sqrt 2) + x =
      QuotientAddGroup.mk (((Multiplicative.toAdd m : ℤ) : ℝ) * Real.sqrt 2) +
        (QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℝ) * Real.sqrt 2) + x)
    push_cast
    rw [add_mul, QuotientAddGroup.mk_add, add_assoc]

@[simp]
theorem irrationalRotationAction_smul (n : Multiplicative ℤ) (x : UnitAddCircle) :
    @HSMul.hSMul (Multiplicative ℤ) UnitAddCircle UnitAddCircle
      (@instHSMul _ _ irrationalRotationAction.toSMul) n x =
      QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℝ) * Real.sqrt 2) + x := rfl

private lemma continuousConstSMul_irrationalRotation :
    @ContinuousConstSMul (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction.toSMul := by
  refine @ContinuousConstSMul.mk (Multiplicative ℤ) UnitAddCircle _
    irrationalRotationAction.toSMul fun n ↦ ?_
  change Continuous fun x : UnitAddCircle ↦
    QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℝ) * Real.sqrt 2) + x
  exact (continuous_const (X := UnitAddCircle)).add continuous_id

private lemma free_irrationalRotation :
    ∀ (n : Multiplicative ℤ) (x : UnitAddCircle),
      @HSMul.hSMul (Multiplicative ℤ) UnitAddCircle UnitAddCircle
        (@instHSMul _ _ irrationalRotationAction.toSMul) n x = x → n = 1 := by
  intro n x hnx
  change QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℝ) * Real.sqrt 2) + x = x at hnx
  have h0 : (QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℝ) * Real.sqrt 2) :
      UnitAddCircle) = 0 := add_eq_right.mp hnx
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  rcases h0 with ⟨k, hk⟩
  by_contra hne
  have hneZ : Multiplicative.toAdd n ≠ 0 := fun h ↦ hne (Multiplicative.toAdd.injective h)
  have hsqrt : Real.sqrt 2 = ((k : ℝ) / ((Multiplicative.toAdd n : ℤ) : ℝ)) := by
    rw [eq_div_iff (Int.cast_ne_zero.2 hneZ)]
    simpa [mul_comm] using hk.symm
  exact irrational_sqrt_two.ne_rat ((k : ℚ) / ((Multiplicative.toAdd n : ℤ) : ℚ))
    (by push_cast; exact hsqrt)

private lemma isMinimal_irrationalRotation :
    @MulAction.IsMinimal (Multiplicative ℤ) UnitAddCircle _ _ irrationalRotationAction := by
  let _inst : MulAction (Multiplicative ℤ) UnitAddCircle := irrationalRotationAction
  refine ⟨fun x ↦ ?_⟩
  have hdense : DenseRange (fun n : ℤ ↦ n • (QuotientAddGroup.mk (Real.sqrt 2) : UnitAddCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by simpa [div_one] using irrational_sqrt_two)
  have hshift : DenseRange ((Homeomorph.addRight x) ∘
      fun n : ℤ ↦ n • (QuotientAddGroup.mk (Real.sqrt 2) : UnitAddCircle)) :=
    DenseRange.comp (Homeomorph.addRight x).surjective.denseRange hdense
      (Homeomorph.addRight x).continuous
  refine hshift.mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨Multiplicative.ofAdd n, ?_⟩
  change QuotientAddGroup.mk ((n : ℝ) * Real.sqrt 2) + x =
    n • (QuotientAddGroup.mk (Real.sqrt 2) : UnitAddCircle) + x
  rw [← zsmul_eq_mul]
  exact congrArg (· + x)
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_zsmul n (Real.sqrt 2))

private lemma orbitCapacity_singleton_irrationalRotation (p : UnitAddCircle) :
    @orbitCapacity (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction {p} = 0 := by
  let _inst : MulAction (Multiplicative ℤ) UnitAddCircle := irrationalRotationAction
  refine le_antisymm ?_ (orbitCapacity_nonneg {p})
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let M : ℕ := N + 1
  let F : Finset (Multiplicative ℤ) := (Finset.Ico (0 : ℤ) M).image Multiplicative.ofAdd
  have hFne : F.Nonempty := ⟨Multiplicative.ofAdd 0,
    Finset.mem_image.2 ⟨0, Finset.mem_Ico.2 ⟨le_rfl, by positivity⟩, rfl⟩⟩
  have hFcard : F.card = M := by
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]
    simp [M]
  have h_le_on : orbitCapacity (Multiplicative ℤ) {p} ≤
      MulAction.upperBanachDensityOn (Multiplicative ℤ) {p} F := by
    rw [orbitCapacity_eq_upperBanachDensity]
    exact MulAction.upperBanachDensity_le_upperBanachDensityOn {p} hFne
  have h_on_le : MulAction.upperBanachDensityOn (Multiplicative ℤ) {p} F ≤ 1 / (M : ℝ) := by
    rw [MulAction.upperBanachDensityOn_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rw [MulAction.orbitDensity_def]
    let Sset : Finset (Multiplicative ℤ) := F.filter fun g ↦ g • y ∈ ({p} : Set UnitAddCircle)
    have hsubsing : (Sset : Set (Multiplicative ℤ)).Subsingleton := by
      intro g₁ hg₁ g₂ hg₂
      have h1 : g₁ • y = p := (Finset.mem_filter.1 hg₁).2
      have h2 : g₂ • y = p := (Finset.mem_filter.1 hg₂).2
      have hinv : (g₁⁻¹ * g₂) • y = y := by
        rw [mul_smul, h2, ← h1, inv_smul_smul]
      exact eq_of_inv_mul_eq_one (free_irrationalRotation (g₁⁻¹ * g₂) y hinv)
    have hset_eq : {g : Multiplicative ℤ | g ∈ F ∧ g • y ∈ ({p} : Set UnitAddCircle)} =
        (Sset : Set (Multiplicative ℤ)) := by
      ext g
      simp [Sset]
    have hcard_nat : Sset.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ hsubsing ha hb
    have hcard_le :
        (({g : Multiplicative ℤ | g ∈ F ∧ g • y ∈ ({p} : Set UnitAddCircle)}.ncard :
          ℕ) : ℝ) ≤ 1 := by
      rw [hset_eq, Set.ncard_coe_finset]
      exact_mod_cast hcard_nat
    rw [hFcard]
    exact div_le_div_of_nonneg_right hcard_le (by positivity)
  have hM_lt : (1 : ℝ) / (M : ℝ) ≤ ε := by
    have : (1 : ℝ) / (M : ℝ) = 1 / ((N : ℝ) + 1) := by simp [M]
    rw [this]
    exact hN.le
  exact (h_le_on.trans h_on_le).trans hM_lt

/-- The irrational rotation action `Multiplicative ℤ ↷ UnitAddCircle` satisfies SBP. -/
theorem hasSmallBoundaryProperty_irrational_rotation :
    @HasSmallBoundaryProperty (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction _ := by
  let _inst : MulAction (Multiplicative ℤ) UnitAddCircle := irrationalRotationAction
  rw [hasSmallBoundaryProperty_iff_isOpen]
  intro x U hU hxU
  let q : ℝ → UnitAddCircle := QuotientAddGroup.mk
  have hq_cont : Continuous q := continuous_quotient_mk'
  rcases QuotientAddGroup.mk_surjective x with ⟨r₀, rfl⟩
  have hr₀ : r₀ ∈ q ⁻¹' U := hxU
  have hopen_pre : IsOpen (q ⁻¹' U) := hU.preimage hq_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_pre r₀ hr₀
  let V : Set UnitAddCircle := q '' Set.Ioo (r₀ - δ) (r₀ + δ)
  have hV_open : IsOpen V := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hxV : q r₀ ∈ V := ⟨r₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hVU : V ⊆ U := by
    rintro _ ⟨r, hr, rfl⟩
    refine hδ_sub (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  let K : Set UnitAddCircle := q '' Set.Icc (r₀ - δ) (r₀ + δ)
  have hK_closed : IsClosed K := (isCompact_Icc.image hq_cont).isClosed
  have hV_sub_K : V ⊆ K := Set.image_mono Set.Ioo_subset_Icc_self
  have hfr_sub : frontier V ⊆ ({q (r₀ - δ)} : Set UnitAddCircle) ∪ {q (r₀ + δ)} := by
    intro y hy
    have hy_cl : y ∈ K := (closure_minimal hV_sub_K hK_closed) hy.1
    have hy_not : y ∉ V := fun hyV ↦ hy.2 (by rwa [hV_open.interior_eq])
    rcases hy_cl with ⟨r, hr, rfl⟩
    by_cases hleft : r = r₀ - δ
    · exact Or.inl (by simp [hleft])
    · by_cases hright : r = r₀ + δ
      · exact Or.inr (by simp [hright])
      · exfalso
        exact hy_not ⟨r, ⟨lt_of_le_of_ne hr.1 (Ne.symm hleft), lt_of_le_of_ne hr.2 hright⟩, rfl⟩
  have hfr_small : @IsSmallSet (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction
      (frontier V) := by
    have hsm1 : @IsSmallSet (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction
        {q (r₀ - δ)} := orbitCapacity_singleton_irrationalRotation _
    have hsm2 : @IsSmallSet (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction
        {q (r₀ + δ)} := orbitCapacity_singleton_irrationalRotation _
    exact (hsm1.union hsm2).mono hfr_sub
  exact ⟨V, hV_open, hxV, hVU, hfr_small⟩

/-- **Finite free minimal witness**: `Multiplicative (ZMod 2)` acting on itself by left
multiplication (with discrete topology) is free, minimal, compact metrizable, zero-dimensional
(hence SBP), and satisfies the uniform Rokhlin property. -/
theorem hasUniformRokhlinProperty_zmod_two :
    @HasUniformRokhlinProperty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _
      inferInstance (⊥ : TopologicalSpace (Multiplicative (ZMod 2))) := by
  let _instTop : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _instDisc : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have _instSmul : ContinuousConstSMul (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  exact hasUniformRokhlinProperty_of_hasSmallBoundaryProperty
    (fun g x hgx ↦ by simpa using mul_right_cancel (by simpa [smul_eq_mul] using hgx :
      g * x = 1 * x))
    HasSmallBoundaryProperty.of_zeroDimensionalSpace

/-- **Infinite free minimal witness**: the irrational rotation action `Multiplicative ℤ ↷ S¹`
is free, minimal, compact metrizable, and has SBP, hence satisfies the uniform Rokhlin property
by the Kerr–Szabó theorem. -/
theorem hasUniformRokhlinProperty_irrational_rotation :
    @HasUniformRokhlinProperty (Multiplicative ℤ) UnitAddCircle _ irrationalRotationAction _ := by
  let _inst : MulAction (Multiplicative ℤ) UnitAddCircle := irrationalRotationAction
  have _instCont := continuousConstSMul_irrationalRotation
  have _instMin := isMinimal_irrationalRotation
  exact hasUniformRokhlinProperty_of_hasSmallBoundaryProperty
    free_irrationalRotation hasSmallBoundaryProperty_irrational_rotation

/-- The trivial action of `Multiplicative ℤ` on `PUnit`. -/
@[expose, instance_reducible]
def trivialPUnitAction : MulAction (Multiplicative ℤ) PUnit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Definitional action formula for `trivialPUnitAction`. -/
theorem trivialPUnitAction_smul (n : Multiplicative ℤ) (x : PUnit) :
    @HSMul.hSMul (Multiplicative ℤ) PUnit PUnit
      (@instHSMul _ _ trivialPUnitAction.toSMul) n x = x := rfl

/-- **Sharpness of freeness**: the trivial action of `Multiplicative ℤ` on `PUnit` fails the
uniform Rokhlin property (taking `K = {ofAdd 0, ofAdd 1}` and `ε = 1 / 2`), even though `PUnit` is
minimal, compact metrizable, and satisfies SBP. -/
theorem not_hasUniformRokhlinProperty_trivial_punit :
    ¬ @HasUniformRokhlinProperty (Multiplicative ℤ) PUnit _ trivialPUnitAction _ := by
  let _inst : MulAction (Multiplicative ℤ) PUnit := trivialPUnitAction
  intro hurp
  let K : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}
  obtain ⟨S, B, Γ, _, hfol, hdisj, hocap⟩ := hurp K (show (0 : ℝ) < 1 / 2 by norm_num)
  have hB_empty : ∀ s : Fin S, B s = ∅ := by
    intro s
    have hne : (Γ s).Nonempty := (hfol s).nonempty
    have hcard_ge : 2 ≤ (Γ s).card := by
      by_contra hlt
      have hcard1 : (Γ s).card = 1 := by
        have := hne.card_pos
        omega
      rcases Finset.card_eq_one.1 hcard1 with ⟨γ₀, hγ₀⟩
      have hnc := (hfol s).ncard_sdiff_lt
        (Finset.mem_insert_self (Multiplicative.ofAdd 0) _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (Multiplicative.ofAdd 1)))
      have hdisj_g : (Γ s : Set (Multiplicative ℤ)) \
          ((Multiplicative.ofAdd (1 : ℤ)) • (Γ s : Set (Multiplicative ℤ))) =
          (Γ s : Set (Multiplicative ℤ)) := by
        rw [hγ₀, Finset.coe_singleton, Set.smul_set_singleton, smul_eq_mul,
          Set.sdiff_singleton_eq_self]
        intro hmem
        have h_eq : Multiplicative.ofAdd (1 : ℤ) * γ₀ = γ₀ := hmem
        have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := mul_eq_right.mp h_eq
        have h0 := congrArg Multiplicative.toAdd h1
        simp at h0
      rw [hdisj_g, Set.ncard_coe_finset, hcard1] at hnc
      norm_num at hnc
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < (Γ s).card)
    have hd := hdisj hγ₁ hγ₂ fun heq ↦ hne12 (congrArg Prod.snd heq)
    have hsm : ∀ γ : Multiplicative ℤ, γ • B s = B s := fun γ ↦ by
      ext ⟨⟩
      exact ⟨fun ⟨⟨⟩, h, _⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h, rfl⟩⟩
    rw [hsm γ₁, hsm γ₂, disjoint_self] at hd
    exact hd
  have huniv : (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ = (Set.univ : Set PUnit) := by
    ext x
    simp [hB_empty]
  rw [huniv, orbitCapacity_eq_upperBanachDensity, MulAction.upperBanachDensity_univ] at hocap
  norm_num at hocap

/-- The antipodal `Multiplicative (ZMod 2)` action on `UnitAddCircle` by half-turn translation. -/
@[expose, instance_reducible]
noncomputable def antipodalCircleAction : MulAction (Multiplicative (ZMod 2)) UnitAddCircle where
  smul g x := QuotientAddGroup.mk (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ)) + x
  one_smul x := by
    change QuotientAddGroup.mk (((0 : ZMod 2).val : ℝ) * (1 / 2 : ℝ)) + x = x
    simp
  mul_smul g h x := by
    have hg := (Multiplicative.toAdd g).val_lt
    have hh := (Multiplicative.toAdd h).val_lt
    change QuotientAddGroup.mk (((Multiplicative.toAdd g + Multiplicative.toAdd h).val : ℝ) *
      (1 / 2 : ℝ)) + x =
      QuotientAddGroup.mk (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ)) +
        (QuotientAddGroup.mk (((Multiplicative.toAdd h).val : ℝ) * (1 / 2 : ℝ)) + x)
    have hsub : ((Multiplicative.toAdd g + Multiplicative.toAdd h).val : ℝ) * (1 / 2 : ℝ) -
        (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ) +
          ((Multiplicative.toAdd h).val : ℝ) * (1 / 2 : ℝ)) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [ZMod.val_add]
      have hlt2 : ∀ a b : ℕ, a < 2 → b < 2 →
          ∃ k : ℤ, k • (1 : ℝ) = (((a + b) % 2 : ℕ) : ℝ) * (1 / 2 : ℝ) -
            ((a : ℝ) * (1 / 2 : ℝ) + (b : ℝ) * (1 / 2 : ℝ)) := by
        intro a b ha hb
        interval_cases a <;> interval_cases b
        · exact ⟨0, by norm_num⟩
        · exact ⟨0, by norm_num⟩
        · exact ⟨0, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
      exact AddSubgroup.mem_zmultiples_iff.2 (hlt2 _ _ hg hh)
    rw [← add_assoc, ← QuotientAddGroup.mk_add]
    congr 1
    exact QuotientAddGroup.eq_iff_sub_mem.2 hsub

@[simp]
theorem antipodalCircleAction_smul (g : Multiplicative (ZMod 2)) (x : UnitAddCircle) :
    @HSMul.hSMul (Multiplicative (ZMod 2)) UnitAddCircle UnitAddCircle
      (@instHSMul _ _ antipodalCircleAction.toSMul) g x =
      QuotientAddGroup.mk (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ)) + x := rfl

private lemma free_antipodalCircle :
    ∀ (g : Multiplicative (ZMod 2)) (x : UnitAddCircle),
      @HSMul.hSMul (Multiplicative (ZMod 2)) UnitAddCircle UnitAddCircle
        (@instHSMul _ _ antipodalCircleAction.toSMul) g x = x → g = 1 := by
  intro g x hgx
  have hval : (Multiplicative.toAdd g).val < 2 := (Multiplicative.toAdd g).val_lt
  change QuotientAddGroup.mk (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ)) + x = x at hgx
  have h0 : (QuotientAddGroup.mk (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ)) :
      UnitAddCircle) = 0 := add_eq_right.mp hgx
  have hval0 : (Multiplicative.toAdd g).val = 0 := by
    by_contra hne
    have h1 : (Multiplicative.toAdd g).val = 1 := by omega
    rw [h1, Nat.cast_one, one_mul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have h2 : (2 : ℝ) * (k : ℝ) = 1 := by
      have : (k : ℝ) = 1 / 2 := by simpa using hk
      linarith
    have h2Z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
    omega
  exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hval0)

private lemma connectedSpace_unitAddCircle : ConnectedSpace UnitAddCircle :=
  connectedSpace_iff_univ.2 ⟨Set.univ_nonempty, by
    simpa [Set.image_univ] using
      isPreconnected_univ.image (QuotientAddGroup.mk : ℝ → UnitAddCircle)
        continuous_quotient_mk'.continuousOn⟩

/-- **Sharpness of SBP (SBP fails)**: the free continuous antipodal action
`Multiplicative (ZMod 2) ↷ UnitAddCircle` fails the small boundary property. -/
theorem not_hasSmallBoundaryProperty_antipodal_circle :
    ¬ @HasSmallBoundaryProperty (Multiplicative (ZMod 2)) UnitAddCircle _
      antipodalCircleAction _ := by
  let _inst : MulAction (Multiplicative (ZMod 2)) UnitAddCircle := antipodalCircleAction
  have _instConn := connectedSpace_unitAddCircle
  intro hsbp
  rw [hasSmallBoundaryProperty_iff_isOpen] at hsbp
  let U : Set UnitAddCircle := QuotientAddGroup.mk '' Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ)
  have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h0U : (0 : UnitAddCircle) ∈ U := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h_half_nU : (QuotientAddGroup.mk (1 / 2 : ℝ) : UnitAddCircle) ∉ U := by
    rintro ⟨r, hr, heq⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at heq
    rcases heq with ⟨k, hk⟩
    have hkr : (k : ℝ) = r - 1 / 2 := by simpa using hk
    have hk_lt0 : (k : ℝ) < 0 := by linarith [hr.2]
    have hk_gt_neg1 : (-1 : ℝ) < (k : ℝ) := by linarith [hr.1]
    have hk1 : k < 0 := by exact_mod_cast hk_lt0
    have hk2 : -1 < k := by exact_mod_cast hk_gt_neg1
    omega
  obtain ⟨V, hV_open, h0V, hVU, hfr⟩ := hsbp 0 U hU_open h0U
  have hV_ne_univ : V ≠ Set.univ := fun h ↦ h_half_nU (hVU (h ▸ Set.mem_univ _))
  have hfr_empty : frontier V = ∅ := eq_empty_of_isSmallSet_of_finite hfr
  have hV_clopen : IsClopen V := by
    refine ⟨?_, hV_open⟩
    have hsub : closure V ⊆ V := fun x hx ↦ by
      by_contra hxV
      have hx_int : x ∉ interior V := fun hi ↦ hxV (interior_subset hi)
      have hx_fr : x ∈ frontier V := ⟨hx, hx_int⟩
      rw [hfr_empty] at hx_fr
      exact hx_fr
    exact isClosed_of_closure_subset hsub
  rcases isClopen_iff.1 hV_clopen with h0 | huniv
  · exact (Set.nonempty_iff_ne_empty.1 ⟨0, h0V⟩) h0
  · exact hV_ne_univ huniv

/-- **Sharpness of SBP (URP fails)**: the free continuous antipodal action
`Multiplicative (ZMod 2) ↷ UnitAddCircle` fails the uniform Rokhlin property at `K = Finset.univ`
and `ε = 1 / 4`. -/
theorem not_hasUniformRokhlinProperty_antipodal_circle :
    ¬ @HasUniformRokhlinProperty (Multiplicative (ZMod 2)) UnitAddCircle _
      antipodalCircleAction _ := by
  let _inst : MulAction (Multiplicative (ZMod 2)) UnitAddCircle := antipodalCircleAction
  have _instConn := connectedSpace_unitAddCircle
  intro hurp
  obtain ⟨S, B, Γ, hcl, hfol, hdisj, hocap⟩ :=
    hurp (Finset.univ : Finset (Multiplicative (ZMod 2))) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hR_empty : (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ = ∅ := by
    by_contra hne
    have hne' := Set.nonempty_iff_ne_empty.2 hne
    have h1 := one_div_card_le_orbitCapacity_of_finite (G := Multiplicative (ZMod 2)) hne'
    have hcard : (Nat.card (Multiplicative (ZMod 2)) : ℝ) = 2 := by simp
    rw [hcard] at h1
    linarith
  have hcov : (⋃ s, ⋃ γ ∈ Γ s, γ • B s) = Set.univ := by
    simpa using congrArg compl hR_empty
  have h_ex_ne : ∃ s₀ : Fin S, (B s₀).Nonempty := by
    by_contra hnone
    push Not at hnone
    have : (⋃ s, ⋃ γ ∈ Γ s, γ • B s) = ∅ := by simp [hnone]
    rw [this] at hcov
    exact Set.empty_ne_univ hcov
  obtain ⟨s₀, hs₀⟩ := h_ex_ne
  have hΓ_univ : ∀ s : Fin S, Γ s = Finset.univ := by
    intro s
    refine Finset.eq_univ_iff_forall.2 fun g ↦ ?_
    obtain ⟨x, hx⟩ := (hfol s).nonempty
    let k : Multiplicative (ZMod 2) := g * x⁻¹
    have h1 : (1 : Multiplicative (ZMod 2)) ∈ Finset.univ := Finset.mem_univ _
    have hnc := (hfol s).ncard_sdiff_lt h1 (Finset.mem_univ k⁻¹)
    have hcard_le : (Γ s).card ≤ 2 := by
      simpa using Finset.card_le_univ (Γ s)
    have hnc_lt : (((Γ s : Set (Multiplicative (ZMod 2))) \
        (k⁻¹ • (Γ s : Set (Multiplicative (ZMod 2))))).ncard : ℝ) < 1 := by
      have : ((Γ s).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
      linarith
    have hnc_zero : ((Γ s : Set (Multiplicative (ZMod 2))) \
        (k⁻¹ • (Γ s : Set (Multiplicative (ZMod 2))))).ncard = 0 := by
      have h_nat_lt : ((Γ s : Set (Multiplicative (ZMod 2))) \
          (k⁻¹ • (Γ s : Set (Multiplicative (ZMod 2))))).ncard < 1 := by
        exact_mod_cast hnc_lt
      omega
    have heq_set : (Γ s : Set (Multiplicative (ZMod 2))) \
        (k⁻¹ • (Γ s : Set (Multiplicative (ZMod 2)))) = ∅ :=
      (Set.ncard_eq_zero (Γ s).finite_toSet.sdiff).1 hnc_zero
    have hsub : (Γ s : Set (Multiplicative (ZMod 2))) ⊆
        k⁻¹ • (Γ s : Set (Multiplicative (ZMod 2))) := Set.sdiff_eq_empty.1 heq_set
    rcases Set.mem_smul_set.1 (hsub hx) with ⟨y, hy, hyx⟩
    have hy_eq : y = g := by
      calc
        y = k • (k⁻¹ • y) := (smul_inv_smul k y).symm
        _ = k • x := by rw [hyx]
        _ = g := by simp [k, smul_eq_mul]
    simpa [hy_eq] using hy
  have _instSmul : ContinuousConstSMul (Multiplicative (ZMod 2)) UnitAddCircle := by
    refine ⟨fun g ↦ ?_⟩
    change Continuous fun x : UnitAddCircle ↦
      QuotientAddGroup.mk (((Multiplicative.toAdd g).val : ℝ) * (1 / 2 : ℝ)) + x
    exact (continuous_const (X := UnitAddCircle)).add continuous_id
  let F₁ : Set UnitAddCircle := B s₀
  let P : Finset (Fin S × Multiplicative (ZMod 2)) :=
    Finset.univ.filter fun p ↦ p ≠ (s₀, 1)
  let F₂ : Set UnitAddCircle := ⋃ p ∈ P, p.2 • B p.1
  have hF1_closed : IsClosed F₁ := hcl s₀
  have hF2_closed : IsClosed F₂ :=
    P.finite_toSet.isClosed_biUnion fun p _ ↦ (hcl p.1).smul p.2
  have hF1_ne : F₁.Nonempty := hs₀
  have hF2_ne : F₂.Nonempty := by
    let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    have hg₁_ne : g₁ ≠ 1 := by
      intro h
      have hval := congrArg (fun z : Multiplicative (ZMod 2) ↦ (Multiplicative.toAdd z).val) h
      simp [g₁] at hval
    have hp_mem : (s₀, g₁) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hg₁_ne]⟩
    rcases hs₀ with ⟨y₀, hy₀⟩
    exact ⟨g₁ • y₀, Set.mem_iUnion₂.2 ⟨(s₀, g₁), hp_mem, y₀, hy₀, rfl⟩⟩
  have hdisj_F : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases Set.mem_iUnion₂.1 hx2 with ⟨p, hp, hx_p⟩
    have hp_ne : (s₀, (1 : Multiplicative (ZMod 2))) ≠ p := (Finset.mem_filter.1 hp).2.symm
    have hd := hdisj (hΓ_univ s₀ ▸ Finset.mem_univ (1 : Multiplicative (ZMod 2)))
      (hΓ_univ p.1 ▸ Finset.mem_univ p.2) hp_ne
    rw [one_smul] at hd
    exact Set.disjoint_left.1 hd hx1 hx_p
  have hunion_F : Set.univ ⊆ F₁ ∪ F₂ := by
    intro x _
    have hx_cov : x ∈ ⋃ s, ⋃ γ ∈ Γ s, γ • B s := hcov.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.1 hx_cov with ⟨s, hs⟩
    rcases Set.mem_iUnion₂.1 hs with ⟨γ, _, hx_sγ⟩
    by_cases heq : (s, γ) = (s₀, 1)
    · have hs_eq : s = s₀ := congrArg Prod.fst heq
      have hγ_eq : γ = 1 := congrArg Prod.snd heq
      exact Or.inl (by simpa [F₁, hs_eq, hγ_eq, one_smul] using hx_sγ)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨(s, γ), Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩,
        hx_sγ⟩)
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).1 isPreconnected_univ
      F₁ F₂ hF1_closed hF2_closed hunion_F hdisj_F with
      hsub1 | hsub2
  · rcases hF2_ne with ⟨x, hx2⟩
    exact Set.disjoint_left.1 hdisj_F (hsub1 (Set.mem_univ x)) hx2
  · rcases hF1_ne with ⟨x, hx1⟩
    exact Set.disjoint_left.1 hdisj_F hx1 (hsub2 (Set.mem_univ x))

end Witnesses

end PaperLib.Dynamics
