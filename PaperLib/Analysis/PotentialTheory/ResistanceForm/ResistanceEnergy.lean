/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.HarmonicStructure
public import PaperLib.Analysis.Variational.VariationalBracketing
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Topology.Compactness.Compact

/-!
# Open-Domain Resistance Energies and Decoupled Cell Bracketing

Open-domain resistance energies via cell partitions, finite-codimension vertex-vanishing subspaces,
decoupled cell direct sums, recursive Dirichlet--Neumann bracketing (for both `N` and `N⁺` with
explicit kernel accounting), and a coupled 3-vertex path graph counterexample proving sharpness of
kernel accounting.

## Main declarations

* `PaperLib.Analysis.wordCylinder`, `PaperLib.Analysis.IsPrefixFree`,
  `PaperLib.Analysis.IsFiniteCellPartition`, `PaperLib.Analysis.IsCountableCellPartition`,
  `PaperLib.Analysis.openCellEnergy`,
  `PaperLib.Analysis.sum_cellEnergy_eq_of_isFiniteCellPartition`,
  `PaperLib.Analysis.openCellEnergy_eq_of_refinement`,
  `PaperLib.Analysis.openCellEnergy_eq_of_isCountableCellPartition`: symbolic cell partitions and
  partition-independence of open-domain resistance energy.
* `PaperLib.Analysis.vanishingSubspace`, `PaperLib.Analysis.finite_quotient_vanishingSubspace`,
  `PaperLib.Analysis.finrank_quotient_vanishingSubspace_le`,
  `PaperLib.Analysis.finrank_quotient_vanishingSubspace_prod_le`,
  `PaperLib.Analysis.isClosed_vanishingSubspace`,
  `PaperLib.Analysis.variationalEigenCount_vanishingSubspace_le`,
  `PaperLib.Analysis.variationalEigenCount_le_vanishingSubspace_add_card`,
  `PaperLib.Analysis.posVariationalEigenCount_vanishingSubspace_le`,
  `PaperLib.Analysis.posVariationalEigenCount_le_vanishingSubspace_add_card`: vertex-vanishing
  subspaces, finite-codimension bounds, and variational bracketing.
* `PaperLib.Analysis.variationalEigenCount_congr_norm`, `PaperLib.Analysis.decoupledForm`,
  `PaperLib.Analysis.decoupledMap`, `PaperLib.Analysis.variationalEigenCount_decoupled`,
  `PaperLib.Analysis.variationalEigenCount_decoupled_homogeneous`,
  `PaperLib.Analysis.posVariationalEigenCount_decoupled`,
  `PaperLib.Analysis.posVariationalEigenCount_decoupled_homogeneous`,
  `PaperLib.Analysis.finrank_ker_decoupledForm`,
  `PaperLib.Analysis.dirichlet_recursive_bracketing`,
  `PaperLib.Analysis.neumann_recursive_bracketing`,
  `PaperLib.Analysis.neumann_recursive_bracketing_of_jump`,
  `PaperLib.Analysis.posVariationalEigenCount_neumann_recursive_bracketing`,
  `PaperLib.Analysis.posVariationalEigenCount_neumann_recursive_bound`: decoupled cell direct sums
  and open-domain Dirichlet--Neumann recursive bracketing.
* `PaperLib.Analysis.pathThreeGraphForm`, `PaperLib.Analysis.pathThreeMassMap`,
  `PaperLib.Analysis.pathThreeDecoupleEmbed`,
  `PaperLib.Analysis.pathThreeGraphForm_eq_decoupled`,
  `PaperLib.Analysis.norm_pathThreeMassMap_eq_decoupled`,
  `PaperLib.Analysis.isFiniteCellPartition_finTwo_one`,
  `PaperLib.Analysis.not_isPrefixFree_finTwo`: concrete counterexample and partition witnesses.
-/

public section

noncomputable section

open Filter Module Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.Analysis

/-! ### Symbolic cell partitions and open-domain energy invariance -/

section OpenDomainEnergy

variable {Sigma X : Type*}

/-- The symbolic cylinder `{ω : ℕ → Sigma | [ω]_{|w|} = w}` determined by a finite word `w`. -/
def wordCylinder (w : Dynamics.Word Sigma) : Set (ℕ → Sigma) :=
  {ω : ℕ → Sigma | Dynamics.seqRestrict ω w.length = w}

lemma wordCylinder_def (w : Dynamics.Word Sigma) :
    wordCylinder w = {ω : ℕ → Sigma | Dynamics.seqRestrict ω w.length = w} := by rfl

@[simp, grind =]
lemma mem_wordCylinder_iff {w : Dynamics.Word Sigma} {ω : ℕ → Sigma} :
    ω ∈ wordCylinder w ↔ Dynamics.seqRestrict ω w.length = w := Iff.rfl

lemma seqAppendWord_mem_wordCylinder (w : Dynamics.Word Sigma) (ω : ℕ → Sigma) :
    Dynamics.seqAppendWord w ω ∈ wordCylinder w := Dynamics.seqRestrict_seqAppendWord w ω

lemma wordCylinder_nonempty [Nonempty Sigma] (w : Dynamics.Word Sigma) :
    (wordCylinder w).Nonempty :=
  ⟨Dynamics.seqAppendWord w (fun _ ↦ Classical.arbitrary Sigma),
    seqAppendWord_mem_wordCylinder w _⟩

lemma wordCylinder_subset_of_isPrefix {w₁ w₂ : Dynamics.Word Sigma} (h : w₁ <+: w₂) :
    wordCylinder w₂ ⊆ wordCylinder w₁ := fun ω hω ↦ by
  rcases h with ⟨t, rfl⟩
  have htrunc := Dynamics.wordTruncate_seqRestrict (ω := ω)
    (show w₁.length ≤ (w₁ ++ t).length by simp)
  rw [mem_wordCylinder_iff.mp hω, Dynamics.wordTruncate_def, List.take_left] at htrunc
  exact htrunc.symm

lemma isPrefix_or_isPrefix_of_inter_nonempty {w₁ w₂ : Dynamics.Word Sigma}
    (h : (wordCylinder w₁ ∩ wordCylinder w₂).Nonempty) : w₁ <+: w₂ ∨ w₂ <+: w₁ := by
  rcases h with ⟨ω, h₁, h₂⟩
  have htake {a b : Dynamics.Word Sigma} (ha : ω ∈ wordCylinder a) (hb : ω ∈ wordCylinder b)
      (hle : a.length ≤ b.length) : a <+: b := by
    have ht := Dynamics.wordTruncate_seqRestrict (ω := ω) hle
    rw [mem_wordCylinder_iff.mp ha, mem_wordCylinder_iff.mp hb, Dynamics.wordTruncate_def] at ht
    exact ht ▸ List.take_prefix a.length b
  exact (le_total w₁.length w₂.length).imp (htake h₁ h₂) (htake h₂ h₁)

/-- A set `Λ` of finite words is **prefix-free** if no word in `Λ` is a strict prefix of another. -/
def IsPrefixFree (Λ : Set (Dynamics.Word Sigma)) : Prop :=
  ∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, w₁ <+: w₂ → w₁ = w₂

lemma isPrefixFree_def (Λ : Set (Dynamics.Word Sigma)) :
    IsPrefixFree Λ = ∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, w₁ <+: w₂ → w₁ = w₂ := by rfl

@[grind =]
lemma isPrefixFree_iff {Λ : Set (Dynamics.Word Sigma)} :
    IsPrefixFree Λ ↔ ∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, w₁ <+: w₂ → w₁ = w₂ := Iff.rfl

/-- A finite set `Λ` of words forms a **finite cell partition** of `w₀` if every word in `Λ`
extends `w₀` and every infinite sequence starting with `w₀` lies in `wordCylinder w` for a unique
`w ∈ Λ`. -/
def IsFiniteCellPartition (w₀ : Dynamics.Word Sigma) (Λ : Finset (Dynamics.Word Sigma)) : Prop :=
  (∀ w ∈ Λ, w₀ <+: w) ∧
    ∀ ω : ℕ → Sigma, ∃! w, w ∈ Λ ∧ Dynamics.seqAppendWord w₀ ω ∈ wordCylinder w

lemma isFiniteCellPartition_def (w₀ : Dynamics.Word Sigma) (Λ : Finset (Dynamics.Word Sigma)) :
    IsFiniteCellPartition w₀ Λ = ((∀ w ∈ Λ, w₀ <+: w) ∧
      ∀ ω : ℕ → Sigma, ∃! w, w ∈ Λ ∧ Dynamics.seqAppendWord w₀ ω ∈ wordCylinder w) := by rfl

@[grind =]
lemma isFiniteCellPartition_iff {w₀ : Dynamics.Word Sigma} {Λ : Finset (Dynamics.Word Sigma)} :
    IsFiniteCellPartition w₀ Λ ↔ (∀ w ∈ Λ, w₀ <+: w) ∧
      ∀ ω : ℕ → Sigma, ∃! w, w ∈ Λ ∧ Dynamics.seqAppendWord w₀ ω ∈ wordCylinder w := Iff.rfl

lemma isFiniteCellPartition_singleton (w₀ : Dynamics.Word Sigma) :
    IsFiniteCellPartition w₀ {w₀} :=
  ⟨fun _ hw ↦ (Finset.mem_singleton.mp hw) ▸ List.prefix_rfl,
    fun ω ↦ ⟨w₀, ⟨Finset.mem_singleton_self _, seqAppendWord_mem_wordCylinder w₀ ω⟩,
      fun _ h ↦ Finset.mem_singleton.mp h.1⟩⟩

/-- **Finite cell-partition invariance**: for a self-similar resistance form `(ℰ, ℱ)`, summing
cell energies over any finite cell partition `Λ` of `w₀` recovers the cell energy on `w₀`. -/
theorem sum_cellEnergy_eq_of_isFiniteCellPartition [Fintype Sigma] [Nonempty Sigma]
    {F : Sigma → X → X} {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {w₀ : Dynamics.Word Sigma}
    {Λ : Finset (Dynamics.Word Sigma)} (hpart : IsFiniteCellPartition w₀ Λ)
    {u v : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) :
    ∑ w ∈ Λ, (Dynamics.wordProd r w)⁻¹ *
        ℰ (u ∘ Dynamics.wordMap F w) (v ∘ Dynamics.wordMap F w) =
      (Dynamics.wordProd r w₀)⁻¹ *
        ℰ (u ∘ Dynamics.wordMap F w₀) (v ∘ Dynamics.wordMap F w₀) := by
  let M : ℕ := max w₀.length (Λ.sup List.length)
  have hM0 : w₀.length ≤ M := le_max_left _ _
  have hMw (w : Dynamics.Word Sigma) (hw : w ∈ Λ) : w.length ≤ M :=
    (Finset.le_sup (f := List.length) hw).trans (le_max_right _ _)
  have hdrop_eq {a b : Dynamics.Word Sigma} (hab : a <+: b) : a ++ b.drop a.length = b := by
    rcases hab with ⟨s, rfl⟩; rw [List.drop_left]
  let cell (w : Dynamics.Word Sigma) : ℝ :=
    (Dynamics.wordProd r w)⁻¹ * ℰ (u ∘ Dynamics.wordMap F w) (v ∘ Dynamics.wordMap F w)
  have hsub (w : Dynamics.Word Sigma) :
      cell w = ∑ t ∈ Dynamics.wordsOfLengthFinset Sigma (M - w.length), cell (w ++ t) := by
    simp only [cell]
    rw [h.energy_eq_sum_wordsOfLengthFinset (M - w.length) (h.comp_wordMap_mem w hu)
      (h.comp_wordMap_mem w hv), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Dynamics.wordProd_append, Dynamics.wordMap_append, Function.comp_assoc, mul_inv]
    ring
  change ∑ w ∈ Λ, cell w = cell w₀
  rw [hsub w₀, Finset.sum_congr rfl fun w _ ↦ hsub w,
    Finset.sum_sigma' Λ (fun w ↦ Dynamics.wordsOfLengthFinset Sigma (M - w.length))
      (fun w t ↦ cell (w ++ t))]
  refine Finset.sum_bij (fun p _ ↦ (p.1 ++ p.2).drop w₀.length) ?_ ?_ ?_ ?_
  · rintro ⟨w, t⟩ hp
    rw [Finset.mem_sigma, Dynamics.mem_wordsOfLengthFinset_iff] at hp
    rw [Dynamics.mem_wordsOfLengthFinset_iff, List.length_drop, List.length_append]
    dsimp only at hp ⊢; have := hMw w hp.1; omega
  · rintro ⟨w₁, t₁⟩ hp₁ ⟨w₂, t₂⟩ hp₂ hdrop
    rw [Finset.mem_sigma] at hp₁ hp₂
    have hpre₁ := (hpart.1 w₁ hp₁.1).trans (List.prefix_append w₁ t₁)
    have hfull : w₁ ++ t₁ = w₂ ++ t₂ := by
      rw [← hdrop_eq hpre₁, hdrop, hdrop_eq ((hpart.1 w₂ hp₂.1).trans (List.prefix_append w₂ t₂))]
    let ω₀ : ℕ → Sigma := fun _ ↦ Classical.arbitrary Sigma
    let tail : Dynamics.Word Sigma := (w₁ ++ t₁).drop w₀.length
    have happ : Dynamics.seqAppendWord w₀ (Dynamics.seqAppendWord tail ω₀) =
        Dynamics.seqAppendWord (w₁ ++ t₁) ω₀ := by
      rw [← Dynamics.seqAppendWord_append, hdrop_eq hpre₁]
    have hmem₁ : Dynamics.seqAppendWord w₀ (Dynamics.seqAppendWord tail ω₀) ∈ wordCylinder w₁ :=
      happ ▸ wordCylinder_subset_of_isPrefix (List.prefix_append w₁ t₁)
        (seqAppendWord_mem_wordCylinder (w₁ ++ t₁) ω₀)
    have hmem₂ : Dynamics.seqAppendWord w₀ (Dynamics.seqAppendWord tail ω₀) ∈ wordCylinder w₂ :=
      (happ.trans (congrArg (fun z ↦ Dynamics.seqAppendWord z ω₀) hfull)) ▸
        wordCylinder_subset_of_isPrefix (List.prefix_append w₂ t₂)
          (seqAppendWord_mem_wordCylinder (w₂ ++ t₂) ω₀)
    obtain ⟨w, -, hw_uniq⟩ := hpart.2 (Dynamics.seqAppendWord tail ω₀)
    have hw_eq : w₁ = w₂ := (hw_uniq w₁ ⟨hp₁.1, hmem₁⟩).trans (hw_uniq w₂ ⟨hp₂.1, hmem₂⟩).symm
    subst hw_eq; exact _root_.Sigma.ext rfl (heq_of_eq (List.append_cancel_left hfull))
  · intro s hs
    rw [Dynamics.mem_wordsOfLengthFinset_iff] at hs
    let ω₀ : ℕ → Sigma := fun _ ↦ Classical.arbitrary Sigma
    obtain ⟨w, ⟨hwΛ, hwm⟩, -⟩ := hpart.2 (Dynamics.seqAppendWord s ω₀)
    have hlen_w : w.length ≤ (w₀ ++ s).length := by
      rw [List.length_append, hs]; have := hMw w hwΛ; omega
    have hpre_ws : w <+: w₀ ++ s := by
      have ht := Dynamics.wordTruncate_seqRestrict (ω := Dynamics.seqAppendWord (w₀ ++ s) ω₀) hlen_w
      rw [Dynamics.seqRestrict_seqAppendWord, Dynamics.seqAppendWord_append,
        mem_wordCylinder_iff.mp hwm, Dynamics.wordTruncate_def] at ht
      exact ht ▸ List.take_prefix w.length (w₀ ++ s)
    rcases hpre_ws with ⟨t, ht⟩
    refine ⟨⟨w, t⟩, Finset.mem_sigma.mpr ⟨hwΛ, Dynamics.mem_wordsOfLengthFinset_iff.mpr ?_⟩,
      by rw [ht, List.drop_left]⟩
    have hlen := congr_arg List.length ht
    rw [List.length_append, List.length_append, hs] at hlen
    dsimp only; have := hMw w hwΛ; omega
  · rintro ⟨w, t⟩ hp
    rw [Finset.mem_sigma] at hp
    rw [hdrop_eq ((hpart.1 w hp.1).trans (List.prefix_append w t))]

/-- A set `Λ` of finite words is a **countable cell partition** of `U ⊆ ℕ → Sigma` if `Λ` is
prefix-free and its cylinders cover `U`. -/
def IsCountableCellPartition (Λ : Set (Dynamics.Word Sigma)) (U : Set (ℕ → Sigma)) : Prop :=
  IsPrefixFree Λ ∧ (⋃ w ∈ Λ, wordCylinder w) = U

lemma isCountableCellPartition_def (Λ : Set (Dynamics.Word Sigma)) (U : Set (ℕ → Sigma)) :
    IsCountableCellPartition Λ U = (IsPrefixFree Λ ∧ (⋃ w ∈ Λ, wordCylinder w) = U) := by rfl

@[simp, grind =]
lemma isCountableCellPartition_iff {Λ : Set (Dynamics.Word Sigma)} {U : Set (ℕ → Sigma)} :
    IsCountableCellPartition Λ U ↔ IsPrefixFree Λ ∧ (⋃ w ∈ Λ, wordCylinder w) = U := Iff.rfl

/-- Extended-real **open-domain cell energy** `∑'_{w ∈ Λ} r_w⁻¹ ℰ[u ∘ F_w]`. -/
def openCellEnergy (F : Sigma → X → X) (r : Sigma → ℝ) (ℰ : (X → ℝ) → (X → ℝ) → ℝ)
    (Λ : Set (Dynamics.Word Sigma)) (u : X → ℝ) : ℝ≥0∞ :=
  ∑' w : Λ, ENNReal.ofReal
    ((Dynamics.wordProd r w.1)⁻¹ * ℰ (u ∘ Dynamics.wordMap F w.1) (u ∘ Dynamics.wordMap F w.1))

lemma openCellEnergy_def (F : Sigma → X → X) (r : Sigma → ℝ) (ℰ : (X → ℝ) → (X → ℝ) → ℝ)
    (Λ : Set (Dynamics.Word Sigma)) (u : X → ℝ) :
    openCellEnergy F r ℰ Λ u =
      ∑' w : Λ, ENNReal.ofReal ((Dynamics.wordProd r w.1)⁻¹ *
        ℰ (u ∘ Dynamics.wordMap F w.1) (u ∘ Dynamics.wordMap F w.1)) := by rfl

/-- **Refinement invariance of `openCellEnergy`**: replacing each cell `w ∈ Λ₁` by a finite cell
partition `P w` leaves `openCellEnergy` unchanged. -/
theorem openCellEnergy_eq_of_refinement [Fintype Sigma] [Nonempty Sigma]
    {F : Sigma → X → X} {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {Λ₁ Λ₂ : Set (Dynamics.Word Sigma)}
    (hpf₁ : IsPrefixFree Λ₁) (P : Λ₁ → Finset (Dynamics.Word Sigma))
    (hP_part : ∀ w : Λ₁, IsFiniteCellPartition w.1 (P w))
    (hP_cov : Λ₂ = ⋃ w : Λ₁, (P w : Set (Dynamics.Word Sigma)))
    {u : X → ℝ} (hu : u ∈ ℱ) :
    openCellEnergy F r ℰ Λ₁ u = openCellEnergy F r ℰ Λ₂ u := by
  have hdisj (w₁ w₂ : Λ₁) (v : Dynamics.Word Sigma)
      (hv₁ : v ∈ P w₁) (hv₂ : v ∈ P w₂) : w₁ = w₂ := by
    have hne : (wordCylinder w₁.1 ∩ wordCylinder w₂.1).Nonempty :=
      (wordCylinder_nonempty v).mono (subset_inter
        (wordCylinder_subset_of_isPrefix ((hP_part w₁).1 v hv₁))
        (wordCylinder_subset_of_isPrefix ((hP_part w₂).1 v hv₂)))
    rcases isPrefix_or_isPrefix_of_inter_nonempty hne with h12 | h21
    · exact Subtype.ext (hpf₁ w₁.1 w₁.2 w₂.1 w₂.2 h12)
    · exact Subtype.ext (hpf₁ w₂.1 w₂.2 w₁.1 w₁.2 h21).symm
  let e : (Σ w : Λ₁, P w) ≃ Λ₂ := Equiv.ofBijective
    (fun p ↦ ⟨p.2.1, hP_cov ▸ mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩)
    ⟨fun ⟨w₁, ⟨v₁, hv₁⟩⟩ ⟨w₂, ⟨v₂, hv₂⟩⟩ hEq ↦ by
      have hv : v₁ = v₂ := congr_arg Subtype.val hEq
      subst hv; have hw := hdisj w₁ w₂ v₁ hv₁ hv₂; subst hw; rfl,
     fun ⟨v, hv⟩ ↦ by
      rcases mem_iUnion.mp (hP_cov ▸ hv) with ⟨w, hvw⟩; exact ⟨⟨w, ⟨v, hvw⟩⟩, rfl⟩⟩
  rw [openCellEnergy_def, openCellEnergy_def, ← e.tsum_eq, tsum_sigma']
  refine tsum_congr fun w ↦ ?_
  rw [tsum_fintype]
  have hnn : ∀ v ∈ P w, 0 ≤ (Dynamics.wordProd r v)⁻¹ *
      ℰ (u ∘ Dynamics.wordMap F v) (u ∘ Dynamics.wordMap F v) := fun v _ ↦
    mul_nonneg (inv_nonneg.mpr (Dynamics.wordProd_pos h.scale_pos v).le)
      (h.nonneg (h.comp_wordMap_mem v hu))
  rw [← sum_cellEnergy_eq_of_isFiniteCellPartition h (hP_part w) hu hu,
    ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_coe_sort (P w)]
  rfl

private lemma seqRestrict_getElem (ω : ℕ → Sigma) :
    ∀ (n i : ℕ) (hi : i < n), (Dynamics.seqRestrict ω n)[i]'(by simp [hi]) = ω i
  | 0, _, hi => by omega
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, hi => by
    simpa [Dynamics.seqRestrict_succ, Dynamics.seqShift_apply] using
      seqRestrict_getElem (Dynamics.seqShift ω) n i (Nat.succ_lt_succ_iff.mp hi)

private lemma isOpen_and_isCompact_wordCylinder [Finite Sigma] [TopologicalSpace Sigma]
    [DiscreteTopology Sigma] (w : Dynamics.Word Sigma) :
    IsOpen (wordCylinder w) ∧ IsCompact (wordCylinder w) := by
  have heq : wordCylinder w =
      ⋂ k : Fin w.length, (fun ω : ℕ → Sigma ↦ ω k.1) ⁻¹' {w[k.1]} := by
    ext ω
    simp only [mem_wordCylinder_iff, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h k ↦ by have hg := seqRestrict_getElem ω w.length k.1 k.2; rw [← hg]; simp [h],
      fun h ↦ List.ext_getElem (by simp) fun i _ hi₂ ↦ by
        rw [seqRestrict_getElem ω w.length i hi₂, h ⟨i, hi₂⟩]⟩
  rw [heq]
  exact ⟨isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1),
    (isClosed_iInter fun k : Fin w.length ↦
      (isClosed_discrete ({w[k.1]} : Set Sigma)).preimage (continuous_apply k.1)).isCompact⟩

private lemma finite_refinement_of_cover [Finite Sigma] [Nonempty Sigma]
    [TopologicalSpace Sigma] [DiscreteTopology Sigma]
    {Λ : Set (Dynamics.Word Sigma)} (hpf : IsPrefixFree Λ)
    {w : Dynamics.Word Sigma} (hcov : wordCylinder w ⊆ ⋃ v ∈ Λ, wordCylinder v)
    (hpre : ∀ v ∈ Λ, w <+: v) : Λ.Finite := by
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    (isOpen_and_isCompact_wordCylinder w).2.elim_finite_subcover_image
      (fun v _ ↦ (isOpen_and_isCompact_wordCylinder v).1) hcov
  refine hF_fin.subset fun v hv ↦ ?_
  obtain ⟨ω, hω⟩ := wordCylinder_nonempty v
  obtain ⟨v', hv'F, hωv'⟩ :=
    mem_iUnion₂.mp (hF_cov (wordCylinder_subset_of_isPrefix (hpre v hv) hω))
  rcases isPrefix_or_isPrefix_of_inter_nonempty ⟨ω, hω, hωv'⟩ with h12 | h21
  · exact hpf v hv v' (hF_sub hv'F) h12 ▸ hv'F
  · exact hpf v' (hF_sub hv'F) v hv h21 ▸ hv'F

/-- **Countable partition independence of `openCellEnergy`**: any two countable cell partitions of
the same symbolic open set yield the exact same `openCellEnergy`. -/
theorem openCellEnergy_eq_of_isCountableCellPartition [Fintype Sigma] [Nonempty Sigma]
    {F : Sigma → X → X} {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {Λ₁ Λ₂ : Set (Dynamics.Word Sigma)}
    {U : Set (ℕ → Sigma)} (h₁ : IsCountableCellPartition Λ₁ U)
    (h₂ : IsCountableCellPartition Λ₂ U) {u : X → ℝ} (hu : u ∈ ℱ) :
    openCellEnergy F r ℰ Λ₁ u = openCellEnergy F r ℰ Λ₂ u := by
  classical
  have hstep : ∀ {A B : Set (Dynamics.Word Sigma)},
      IsCountableCellPartition A U → IsCountableCellPartition B U →
      openCellEnergy F r ℰ A u = openCellEnergy F r ℰ
        {w | (w ∈ A ∧ ∃ v ∈ B, v <+: w) ∨ (w ∈ B ∧ ∃ v ∈ A, v <+: w)} u := by
    intro A B hA hB
    let R : Set (Dynamics.Word Sigma) :=
      {w | (w ∈ A ∧ ∃ v ∈ B, v <+: w) ∨ (w ∈ B ∧ ∃ v ∈ A, v <+: w)}
    have hAB_eq {a x y : Dynamics.Word Sigma} (ha : a ∈ A) (hxA : x ∈ A) (hax : a <+: x)
        (hb : ∃ b ∈ B, b <+: x) (hyB : y ∈ B) (hay : a <+: y) : x = y := by
      rcases hb with ⟨b, hbB, hbx⟩
      have hax' : a = x := hA.1 a ha x hxA hax
      have hby : b = y := hB.1 b hbB y hyB (hbx.trans (hax' ▸ hay))
      exact hax'.symm.trans (List.IsPrefix.eq_of_length (hby ▸ (hax' ▸ hbx))
        (le_antisymm (hby ▸ (hax' ▸ hbx)).length_le hay.length_le)).symm
    have hfib_fin (a : A) : ({v ∈ R | a.1 <+: v}).Finite := by
      by_cases hup : ∃ b ∈ B, b <+: a.1
      · refine (Set.finite_singleton a.1).subset fun v ⟨hvR, hav⟩ ↦ mem_singleton_iff.mpr ?_
        rcases hvR with ⟨hvA, -⟩ | ⟨hvB, -⟩
        · exact (hA.1 a.1 a.2 v hvA hav).symm
        · exact (hAB_eq a.2 a.2 List.prefix_rfl hup hvB hav).symm
      · refine @finite_refinement_of_cover Sigma inferInstance inferInstance
          (⊥ : TopologicalSpace Sigma) (@DiscreteTopology.mk Sigma ⊥ rfl)
          {v ∈ R | a.1 <+: v} ?_ a.1 ?_ (fun _ hv ↦ hv.2)
        · have hBmem : ∀ v ∈ {v ∈ R | a.1 <+: v}, v ∈ B := fun v ⟨hvR, hav⟩ ↦
            hvR.elim (fun ⟨hvA, b, hbB, hbv⟩ ↦
              (hup ⟨b, hbB, (hA.1 a.1 a.2 v hvA hav) ▸ hbv⟩).elim) And.left
          exact fun v₁ hv₁ v₂ hv₂ h12 ↦ hB.1 v₁ (hBmem v₁ hv₁) v₂ (hBmem v₂ hv₂) h12
        · intro ω hωa
          obtain ⟨b, hbB, hωb⟩ :=
            mem_iUnion₂.mp (hB.2.symm ▸ (hA.2 ▸ mem_iUnion₂.mpr ⟨a.1, a.2, hωa⟩))
          rcases isPrefix_or_isPrefix_of_inter_nonempty ⟨ω, hωa, hωb⟩ with hab | hba
          · exact mem_iUnion₂.mpr ⟨b, ⟨Or.inr ⟨hbB, a.1, a.2, hab⟩, hab⟩, hωb⟩
          · exact (hup ⟨b, hbB, hba⟩).elim
    let P : A → Finset (Dynamics.Word Sigma) := fun a ↦ (hfib_fin a).toFinset
    have hP_part (a : A) : IsFiniteCellPartition a.1 (P a) := by
      refine ⟨fun v hv ↦ ((hfib_fin a).mem_toFinset.mp hv).2, fun ω ↦ ?_⟩
      let τ := Dynamics.seqAppendWord a.1 ω
      have hτa : τ ∈ wordCylinder a.1 := seqAppendWord_mem_wordCylinder a.1 ω
      obtain ⟨b, hbB, hτb⟩ :=
        mem_iUnion₂.mp (hB.2.symm ▸ (hA.2 ▸ mem_iUnion₂.mpr ⟨a.1, a.2, hτa⟩))
      have huniq : ∀ v₁ v₂, (v₁ ∈ P a ∧ τ ∈ wordCylinder v₁) →
          (v₂ ∈ P a ∧ τ ∈ wordCylinder v₂) → v₁ = v₂ := by
        intro v₁ v₂ ⟨hv₁, hτ₁⟩ ⟨hv₂, hτ₂⟩
        have hv₁' := (hfib_fin a).mem_toFinset.mp hv₁
        have hv₂' := (hfib_fin a).mem_toFinset.mp hv₂
        rcases hv₁'.1 with ⟨h1A, hb₁⟩ | ⟨h1B, -⟩
        · rcases hv₂'.1 with ⟨h2A, -⟩ | ⟨h2B, -⟩
          · exact (hA.1 a.1 a.2 v₁ h1A hv₁'.2).symm.trans (hA.1 a.1 a.2 v₂ h2A hv₂'.2)
          · exact hAB_eq a.2 h1A hv₁'.2 hb₁ h2B hv₂'.2
        · rcases hv₂'.1 with ⟨h2A, hb₂⟩ | ⟨h2B, -⟩
          · exact (hAB_eq a.2 h2A hv₂'.2 hb₂ h1B hv₁'.2).symm
          · rcases isPrefix_or_isPrefix_of_inter_nonempty ⟨τ, hτ₁, hτ₂⟩ with h12 | h21
            · exact hB.1 v₁ h1B v₂ h2B h12
            · exact (hB.1 v₂ h2B v₁ h1B h21).symm
      rcases isPrefix_or_isPrefix_of_inter_nonempty ⟨τ, hτa, hτb⟩ with hab | hba
      · refine ⟨b, ⟨(hfib_fin a).mem_toFinset.mpr ⟨Or.inr ⟨hbB, a.1, a.2, hab⟩, hab⟩, hτb⟩,
          fun v hv ↦ huniq v b hv
            ⟨(hfib_fin a).mem_toFinset.mpr ⟨Or.inr ⟨hbB, a.1, a.2, hab⟩, hab⟩, hτb⟩⟩
      · refine ⟨a.1, ⟨(hfib_fin a).mem_toFinset.mpr ⟨Or.inl ⟨a.2, b, hbB, hba⟩, List.prefix_rfl⟩,
          hτa⟩, fun v hv ↦ huniq v a.1 hv
            ⟨(hfib_fin a).mem_toFinset.mpr ⟨Or.inl ⟨a.2, b, hbB, hba⟩, List.prefix_rfl⟩, hτa⟩⟩
    have hP_cov : R = ⋃ a : A, (P a : Set (Dynamics.Word Sigma)) := by
      ext v
      simp only [mem_iUnion, Finset.mem_coe, P, (hfib_fin _).mem_toFinset, mem_ofPred_eq]
      exact ⟨fun hv ↦ hv.elim (fun ⟨hvA, b, hbB, hbv⟩ ↦
          ⟨⟨v, hvA⟩, Or.inl ⟨hvA, b, hbB, hbv⟩, List.prefix_rfl⟩)
          (fun ⟨hvB, a, haA, hav⟩ ↦ ⟨⟨a, haA⟩, Or.inr ⟨hvB, a, haA, hav⟩, hav⟩),
        fun ⟨_, hvR, _⟩ ↦ hvR⟩
    exact openCellEnergy_eq_of_refinement h hA.1 P hP_part hP_cov hu
  have hsymm : {w | (w ∈ Λ₁ ∧ ∃ v ∈ Λ₂, v <+: w) ∨ (w ∈ Λ₂ ∧ ∃ v ∈ Λ₁, v <+: w)} =
      {w | (w ∈ Λ₂ ∧ ∃ v ∈ Λ₁, v <+: w) ∨ (w ∈ Λ₁ ∧ ∃ v ∈ Λ₂, v <+: w)} := by
    ext w; exact or_comm
  rw [hstep h₁ h₂, hsymm, ← hstep h₂ h₁]

end OpenDomainEnergy

/-! ### Vertex-vanishing subspaces and finite-codimension bounds -/

section VertexVanishing

variable {V H I : Type*}

/-- The **vertex-vanishing subspace** `ker eval ≤ V` of functions vanishing at a set of points via
a linear evaluation map `eval : V →ₗ[ℝ] (I → ℝ)`. -/
def vanishingSubspace [AddCommGroup V] [Module ℝ V] (eval : V →ₗ[ℝ] (I → ℝ)) : Submodule ℝ V :=
  LinearMap.ker eval

lemma vanishingSubspace_def [AddCommGroup V] [Module ℝ V] (eval : V →ₗ[ℝ] (I → ℝ)) :
    vanishingSubspace eval = LinearMap.ker eval := by rfl

@[grind =]
lemma mem_vanishingSubspace_iff [AddCommGroup V] [Module ℝ V] {eval : V →ₗ[ℝ] (I → ℝ)} {u : V} :
    u ∈ vanishingSubspace eval ↔ ∀ i : I, eval u i = 0 := by
  simp only [vanishingSubspace, LinearMap.mem_ker, funext_iff, Pi.zero_apply]

/-- For a finite index set `I`, the quotient `V ⧸ vanishingSubspace eval` is finite-dimensional. -/
theorem finite_quotient_vanishingSubspace [AddCommGroup V] [Module ℝ V] [Finite I]
    (eval : V →ₗ[ℝ] (I → ℝ)) : Module.Finite ℝ (V ⧸ vanishingSubspace eval) :=
  Module.Finite.equiv eval.quotKerEquivRange.symm

/-- Codimension bound `finrank ℝ (V ⧸ vanishingSubspace eval) ≤ Fintype.card I`. -/
theorem finrank_quotient_vanishingSubspace_le [AddCommGroup V] [Module ℝ V] [Fintype I]
    (eval : V →ₗ[ℝ] (I → ℝ)) :
    Module.finrank ℝ (V ⧸ vanishingSubspace eval) ≤ Fintype.card I := by
  calc Module.finrank ℝ (V ⧸ vanishingSubspace eval)
      = Module.finrank ℝ (LinearMap.range eval) := eval.quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank ℝ (I → ℝ) := Submodule.finrank_le _
    _ = Fintype.card I := by simp

/-- Level-1 vertex codimension bound `finrank ℝ (V ⧸ vanishingSubspace eval) ≤ #Σ * #V₀`. -/
theorem finrank_quotient_vanishingSubspace_prod_le {Sigma V₀ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Sigma] [Fintype V₀] (eval : V →ₗ[ℝ] (Sigma × V₀ → ℝ)) :
    Module.finrank ℝ (V ⧸ vanishingSubspace eval) ≤ Fintype.card Sigma * Fintype.card V₀ := by
  simpa only [Fintype.card_prod] using finrank_quotient_vanishingSubspace_le eval

/-- If the evaluation map `eval : V →L[ℝ] (I → ℝ)` is continuous, `vanishingSubspace` is closed. -/
theorem isClosed_vanishingSubspace [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (eval : V →L[ℝ] (I → ℝ)) : IsClosed (vanishingSubspace eval.toLinearMap : Set V) := by
  have heq : (vanishingSubspace eval.toLinearMap : Set V) = eval ⁻¹' {0} := by
    ext u; simp [vanishingSubspace, LinearMap.mem_ker]
  rw [heq]
  exact isClosed_singleton.preimage eval.continuous

section VertexVanishingBracketing

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
  (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
  (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)

include hcoerc hsymm hnonneg hJ

/-- Lower bracketing: restricting `(E, J)` to `vanishingSubspace eval` does not increase
`variationalEigenCount`. -/
theorem variationalEigenCount_vanishingSubspace_le (eval : V →ₗ[ℝ] (I → ℝ)) (x : ℝ) :
    variationalEigenCount x
        (E.bilinearComp (vanishingSubspace eval).subtypeL (vanishingSubspace eval).subtypeL)
        (J.comp (vanishingSubspace eval).subtypeL) ≤
      variationalEigenCount x E J :=
  variationalEigenCount_restrict_le hcoerc hsymm hnonneg hJ (vanishingSubspace eval) x

/-- Upper bracketing: restricting `(E, J)` to `vanishingSubspace eval` drops
`variationalEigenCount` by at most `Fintype.card I`. -/
theorem variationalEigenCount_le_vanishingSubspace_add_card [Fintype I]
    (eval : V →L[ℝ] (I → ℝ)) (x : ℝ) :
    variationalEigenCount x E J ≤
      variationalEigenCount x
          (E.bilinearComp (vanishingSubspace eval.toLinearMap).subtypeL
            (vanishingSubspace eval.toLinearMap).subtypeL)
          (J.comp (vanishingSubspace eval.toLinearMap).subtypeL) +
        Fintype.card I := by
  let W := vanishingSubspace eval.toLinearMap
  have : CompleteSpace W := (isClosed_vanishingSubspace eval).completeSpace_coe
  have hbdd := bddAbove_variationalEigenCount_set (hcoerc.restrict W)
    (fun a b ↦ hsymm a.1 b.1) (fun a ↦ hnonneg a.1) (hJ.comp_clm W.subtypeL) x
  simpa only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] using
    variationalEigenCount_le_restrict_add_finrank_of_ker_le W eval.toLinearMap le_rfl hbdd

/-- Strictly positive counting lower bracketing on `vanishingSubspace eval` with explicit kernel
dimension accounting. -/
theorem posVariationalEigenCount_vanishingSubspace_le (eval : V →L[ℝ] (I → ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    posVariationalEigenCount x
          (E.bilinearComp (vanishingSubspace eval.toLinearMap).subtypeL
            (vanishingSubspace eval.toLinearMap).subtypeL)
          (J.comp (vanishingSubspace eval.toLinearMap).subtypeL) +
        Module.finrank ℝ (LinearMap.ker (E.bilinearComp
          (vanishingSubspace eval.toLinearMap).subtypeL
          (vanishingSubspace eval.toLinearMap).subtypeL :
          vanishingSubspace eval.toLinearMap →ₗ[ℝ]
            vanishingSubspace eval.toLinearMap →L[ℝ] ℝ)) ≤
      posVariationalEigenCount x E J +
        Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) :=
  posVariationalEigenCount_restrict_add_finrank_ker_le hcoerc hsymm hnonneg hJ
    (vanishingSubspace eval.toLinearMap) (isClosed_vanishingSubspace eval) hx

/-- Strictly positive counting upper bracketing on `vanishingSubspace eval` with explicit kernel
dimension accounting. -/
theorem posVariationalEigenCount_le_vanishingSubspace_add_card [Fintype I]
    (eval : V →L[ℝ] (I → ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    posVariationalEigenCount x E J +
        Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) ≤
      posVariationalEigenCount x
          (E.bilinearComp (vanishingSubspace eval.toLinearMap).subtypeL
            (vanishingSubspace eval.toLinearMap).subtypeL)
          (J.comp (vanishingSubspace eval.toLinearMap).subtypeL) +
        Module.finrank ℝ (LinearMap.ker (E.bilinearComp
          (vanishingSubspace eval.toLinearMap).subtypeL
          (vanishingSubspace eval.toLinearMap).subtypeL :
          vanishingSubspace eval.toLinearMap →ₗ[ℝ]
            vanishingSubspace eval.toLinearMap →L[ℝ] ℝ)) +
        Fintype.card I := by
  have : Module.Finite ℝ (V ⧸ vanishingSubspace eval.toLinearMap) :=
    finite_quotient_vanishingSubspace eval.toLinearMap
  exact (posVariationalEigenCount_add_finrank_ker_le_restrict hcoerc hsymm hnonneg hJ
    (vanishingSubspace eval.toLinearMap) (isClosed_vanishingSubspace eval) hx).trans
    (Nat.add_le_add_left (finrank_quotient_vanishingSubspace_le eval.toLinearMap) _)

end VertexVanishingBracketing

end VertexVanishing

/-! ### Decoupled cell direct sums and open-domain recursive bracketing -/

section DecoupledBracketing

/-- Congruence of `variationalEigenCount` under pointwise quadratic-form and norm equality. -/
theorem variationalEigenCount_congr_norm {V H₁ H₂ : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {E₁ E₂ : V →L[ℝ] V →L[ℝ] ℝ} {J₁ : V →L[ℝ] H₁} {J₂ : V →L[ℝ] H₂}
    (hE : ∀ u : V, E₁ u u = E₂ u u) (hJ : ∀ u : V, ‖J₁ u‖ = ‖J₂ u‖) (x : ℝ) :
    variationalEigenCount x E₁ J₁ = variationalEigenCount x E₂ J₂ := by
  simp only [variationalEigenCount_def, hE, hJ]

/-- Congruence of `variationalEigenCount` along a linear equivalence preserving `E u u` and
`‖J u‖`. -/
theorem variationalEigenCount_equiv_norm {V₁ V₂ H₁ H₂ : Type*} [SeminormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [SeminormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [SeminormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] {E₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {E₂ : V₂ →L[ℝ] V₂ →L[ℝ] ℝ}
    {J₁ : V₁ →L[ℝ] H₁} {J₂ : V₂ →L[ℝ] H₂} (e : V₁ ≃ₗ[ℝ] V₂)
    (hE : ∀ u : V₁, E₁ u u = E₂ (e u) (e u)) (hJ : ∀ u : V₁, ‖J₁ u‖ = ‖J₂ (e u)‖) (x : ℝ) :
    variationalEigenCount x E₁ J₁ = variationalEigenCount x E₂ J₂ := by
  have hset : {d : ℕ | ∃ W : Submodule ℝ V₁, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
        ∀ u ∈ W, E₁ u u ≤ x * ‖J₁ u‖ ^ 2} =
      {d : ℕ | ∃ W : Submodule ℝ V₂, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
        ∀ u ∈ W, E₂ u u ≤ x * ‖J₂ u‖ ^ 2} := by
    ext d
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨W, _, rfl, hW⟩
      refine ⟨W.map e.toLinearMap, Module.Finite.map W e.toLinearMap,
        (Submodule.equivMapOfInjective e.toLinearMap e.injective W).finrank_eq.symm, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      simpa only [LinearEquiv.coe_coe, ← hE u, ← hJ u] using hW u hu
    · rintro ⟨W, _, rfl, hW⟩
      refine ⟨W.map e.symm.toLinearMap, Module.Finite.map W e.symm.toLinearMap,
        (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective W).finrank_eq.symm, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      simpa only [LinearEquiv.coe_coe, hE, hJ, e.apply_symm_apply] using hW w hw
  rw [variationalEigenCount_def, variationalEigenCount_def, hset]

private lemma isFormShiftCoercive_inv_smul_sqrt_smul {V H : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J)
    (hnonneg : ∀ u : V, 0 ≤ E u u) {r μ₀ : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀) :
    IsFormShiftCoercive (r⁻¹ • E) (Real.sqrt μ₀ • J) := by
  rw [isFormShiftCoercive_def] at hcoerc ⊢
  obtain ⟨α, hα, hle⟩ := hcoerc
  refine ⟨α * min r⁻¹ μ₀, mul_pos hα (lt_min (inv_pos.mpr hr) hμ₀), fun u ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt hμ₀.le]
  have h1 : min r⁻¹ μ₀ * E u u ≤ r⁻¹ * E u u :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hnonneg u)
  have h2 : min r⁻¹ μ₀ * ‖J u‖ ^ 2 ≤ μ₀ * ‖J u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h3 : min r⁻¹ μ₀ * (α * ‖u‖ ^ 2) ≤ min r⁻¹ μ₀ * (E u u + ‖J u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hle u) (le_min (inv_pos.mpr hr).le hμ₀.le)
  linarith

private lemma isFormShiftCoercive_directSumForm {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {E : ∀ i, V i →L[ℝ] V i →L[ℝ] ℝ} {J : ∀ i, V i →L[ℝ] H i}
    (hcoerc : ∀ i, IsFormShiftCoercive (E i) (J i)) :
    IsFormShiftCoercive (directSumForm E) (directSumMap J) := by
  simp only [isFormShiftCoercive_def] at hcoerc ⊢
  choose α hα hle using hcoerc
  let S : Finset ℝ := insert 1 (Finset.univ.image α)
  let c : ℝ := S.min' ⟨1, Finset.mem_insert_self 1 _⟩
  have hc_pos : 0 < c := (Finset.lt_min'_iff S _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact one_pos
    · rcases Finset.mem_image.mp hy' with ⟨i, -, rfl⟩; exact hα i
  refine ⟨c, hc_pos, fun u ↦ ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, directSumForm_apply, norm_directSumMap_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc_le : c ≤ α i := Finset.min'_le S (α i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem α (Finset.mem_univ i)))
  exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans (hle i (u i))

private lemma isCompactOperator_directSumMap {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {J : ∀ i, V i →L[ℝ] H i} (hJ : ∀ i, IsCompactOperator (J i)) :
    IsCompactOperator (directSumMap J) := by
  classical
  let _ := Fintype.ofFinite ι
  let single (i : ι) : PiLp 2 V →L[ℝ] PiLp 2 H :=
    ((PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.single ℝ H i).comp ((J i).comp (PiLp.proj (𝕜 := ℝ) 2 V i)))
  have hsum : directSumMap J = ∑ i : ι, single i := by
    ext u j
    change PiLp.proj (𝕜 := ℝ) 2 H j (directSumMap J u) =
      PiLp.proj (𝕜 := ℝ) 2 H j ((∑ i : ι, single i) u)
    rw [FunLike.coe_sum, Finset.sum_apply, map_sum,
      Finset.sum_eq_single j
        (fun i _ hij ↦ by change Pi.single i (J i (u i)) j = 0; exact Pi.single_eq_of_ne hij.symm _)
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp [single, directSumMap_apply]
  rw [hsum]
  refine Finset.sum_induction single (fun f ↦ IsCompactOperator f)
    (fun _ _ hf hg ↦ hf.add hg) isCompactOperator_zero fun i _ ↦ ?_
  have h1 : IsCompactOperator ((J i).comp (PiLp.proj (𝕜 := ℝ) 2 V i)) :=
    (hJ i).comp_clm (PiLp.proj (𝕜 := ℝ) 2 V i)
  have h2 : IsCompactOperator ((ContinuousLinearMap.single ℝ H i).comp
      ((J i).comp (PiLp.proj (𝕜 := ℝ) 2 V i))) :=
    h1.clm_comp (ContinuousLinearMap.single ℝ H i)
  exact h2.clm_comp (PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap

private lemma isCompactOperator_codRestrict_rangeClosure {V H : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) :
    IsCompactOperator (J.codRestrict (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure
      fun v ↦ Submodule.le_topologicalClosure _ ⟨v, rfl⟩) := by
  let S := (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure
  have hcomp : IsCompactOperator (S.orthogonalProjectionOnto.comp J) :=
    hJ.clm_comp S.orthogonalProjectionOnto
  have heq : S.orthogonalProjectionOnto.comp J =
      J.codRestrict S (fun v ↦ Submodule.le_topologicalClosure _ ⟨v, rfl⟩) := by
    ext v
    have hv : J v ∈ S := Submodule.le_topologicalClosure _ ⟨v, rfl⟩
    change (S.orthogonalProjectionOnto (J v) : H) = J v
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨J v, hv⟩)
  rwa [heq] at hcomp

private def prodForm {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [SeminormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (E₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ) (E₂ : V₂ →L[ℝ] V₂ →L[ℝ] ℝ) :
    WithLp 2 (V₁ × V₂) →L[ℝ] WithLp 2 (V₁ × V₂) →L[ℝ] ℝ :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).toContinuousLinearMap
  E₁.bilinearComp ((ContinuousLinearMap.fst ℝ V₁ V₂).comp e)
      ((ContinuousLinearMap.fst ℝ V₁ V₂).comp e) +
    E₂.bilinearComp ((ContinuousLinearMap.snd ℝ V₁ V₂).comp e)
      ((ContinuousLinearMap.snd ℝ V₁ V₂).comp e)

private def prodMap {V₁ H₁ V₂ H₂ : Type*}
    [TopologicalSpace V₁] [AddCommGroup V₁] [Module ℝ V₁]
    [TopologicalSpace H₁] [AddCommGroup H₁] [Module ℝ H₁]
    [TopologicalSpace V₂] [AddCommGroup V₂] [Module ℝ V₂]
    [TopologicalSpace H₂] [AddCommGroup H₂] [Module ℝ H₂]
    (J₁ : V₁ →L[ℝ] H₁) (J₂ : V₂ →L[ℝ] H₂) :
    WithLp 2 (V₁ × V₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap).comp
    ((J₁.prodMap J₂).comp (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).toContinuousLinearMap)

private lemma isFormShiftCoercive_prodForm {V₁ H₁ V₂ H₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {E₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {J₁ : V₁ →L[ℝ] H₁} (h₁ : IsFormShiftCoercive E₁ J₁)
    {E₂ : V₂ →L[ℝ] V₂ →L[ℝ] ℝ} {J₂ : V₂ →L[ℝ] H₂} (h₂ : IsFormShiftCoercive E₂ J₂) :
    IsFormShiftCoercive (prodForm E₁ E₂) (prodMap J₁ J₂) := by
  rw [isFormShiftCoercive_def] at h₁ h₂ ⊢
  obtain ⟨α₁, hα₁, hle₁⟩ := h₁
  obtain ⟨α₂, hα₂, hle₂⟩ := h₂
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, fun w ↦ ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) (sq_nonneg _)).trans
    (hle₁ (WithLp.ofLp w).1)
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) (sq_nonneg _)).trans
    (hle₂ (WithLp.ofLp w).2)
  change min α₁ α₂ * (‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2) ≤
    (E₁ (WithLp.ofLp w).1 (WithLp.ofLp w).1 + E₂ (WithLp.ofLp w).2 (WithLp.ofLp w).2) +
      (‖J₁ (WithLp.ofLp w).1‖ ^ 2 + ‖J₂ (WithLp.ofLp w).2‖ ^ 2)
  linarith

private lemma isCompactOperator_prodMap {V₁ H₁ V₂ H₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {J₁ : V₁ →L[ℝ] H₁} {J₂ : V₂ →L[ℝ] H₂}
    (hJ₁ : IsCompactOperator J₁) (hJ₂ : IsCompactOperator J₂) :
    IsCompactOperator (prodMap J₁ J₂) := by
  let eV := (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).toContinuousLinearMap
  let eH := (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap
  let i₁ := eH.comp (ContinuousLinearMap.inl ℝ H₁ H₂)
  let i₂ := eH.comp (ContinuousLinearMap.inr ℝ H₁ H₂)
  let p₁ := (ContinuousLinearMap.fst ℝ V₁ V₂).comp eV
  let p₂ := (ContinuousLinearMap.snd ℝ V₁ V₂).comp eV
  have hdec : prodMap J₁ J₂ = i₁.comp (J₁.comp p₁) + i₂.comp (J₂.comp p₂) := by
    apply ContinuousLinearMap.ext; intro w
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).injective
    apply Prod.ext <;> simp [prodMap, eV, eH, i₁, i₂, p₁, p₂]
  rw [hdec]
  have h1 : IsCompactOperator (J₁.comp p₁) := hJ₁.comp_clm p₁
  have h2 : IsCompactOperator (J₂.comp p₂) := hJ₂.comp_clm p₂
  exact (h1.clm_comp i₁).add (h2.clm_comp i₂)

private theorem variationalEigenCount_prod {V₁ H₁ V₂ H₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {E₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {J₁ : V₁ →L[ℝ] H₁}
    (hcoerc₁ : IsFormShiftCoercive E₁ J₁) (hsymm₁ : ∀ a b : V₁, E₁ a b = E₁ b a)
    (hnonneg₁ : ∀ a : V₁, 0 ≤ E₁ a a) (hJ₁ : IsCompactOperator J₁)
    {E₂ : V₂ →L[ℝ] V₂ →L[ℝ] ℝ} {J₂ : V₂ →L[ℝ] H₂}
    (hcoerc₂ : IsFormShiftCoercive E₂ J₂) (hsymm₂ : ∀ a b : V₂, E₂ a b = E₂ b a)
    (hnonneg₂ : ∀ a : V₂, 0 ≤ E₂ a a) (hJ₂ : IsCompactOperator J₂) (x : ℝ) :
    variationalEigenCount x (prodForm E₁ E₂) (prodMap J₁ J₂) =
      variationalEigenCount x E₁ J₁ + variationalEigenCount x E₂ J₂ := by
  classical
  obtain ⟨s₁, b₁, lam₁, u₁, hb₁, -, -, hJ₁u, heig₁, hnorth₁, hcount₁⟩ :=
    exists_hilbertBasis_variationalEigenvalues hcoerc₁ hsymm₁ hnonneg₁ hJ₁
  obtain ⟨s₂, b₂, lam₂, u₂, hb₂, -, -, hJ₂u, heig₂, hnorth₂, hcount₂⟩ :=
    exists_hilbertBasis_variationalEigenvalues hcoerc₂ hsymm₂ hnonneg₂ hJ₂
  let R₁ := (LinearMap.range (J₁ : V₁ →ₗ[ℝ] H₁)).topologicalClosure
  let R₂ := (LinearMap.range (J₂ : V₂ →ₗ[ℝ] H₂)).topologicalClosure
  let J₁' : V₁ →L[ℝ] R₁ := J₁.codRestrict R₁ fun v ↦ Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  let J₂' : V₂ →L[ℝ] R₂ := J₂.codRestrict R₂ fun v ↦ Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  have hnorm_eq (w : WithLp 2 (V₁ × V₂)) : ‖prodMap J₁ J₂ w‖ = ‖prodMap J₁' J₂' w‖ := by
    have hsq : ‖prodMap J₁ J₂ w‖ ^ 2 = ‖prodMap J₁' J₂' w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl
    nlinarith [norm_nonneg (prodMap J₁ J₂ w), norm_nonneg (prodMap J₁' J₂' w)]
  have hcoerc_p' : IsFormShiftCoercive (prodForm E₁ E₂) (prodMap J₁' J₂') :=
    (isFormShiftCoercive_def _ _).mpr <|
      let ⟨α, hα, hle⟩ := (isFormShiftCoercive_def _ _).mp
        (isFormShiftCoercive_prodForm hcoerc₁ hcoerc₂)
      ⟨α, hα, fun w ↦ by simpa only [hnorm_eq w] using hle w⟩
  let b_vec : s₁ ⊕ s₂ → WithLp 2 (R₁ × R₂)
    | Sum.inl i => WithLp.toLp 2 (b₁ i, 0)
    | Sum.inr j => WithLp.toLp 2 (0, b₂ j)
  let u_vec : s₁ ⊕ s₂ → WithLp 2 (V₁ × V₂)
    | Sum.inl i => WithLp.toLp 2 (u₁ i, 0)
    | Sum.inr j => WithLp.toLp 2 (0, u₂ j)
  have hb_orth : Orthonormal ℝ b_vec := by
    rw [orthonormal_iff_ite]; rintro (i₁ | j₁) (i₂ | j₂)
    · simpa [b_vec, Sum.inl.injEq] using orthonormal_iff_ite.mp b₁.orthonormal i₁ i₂
    · simp [b_vec]
    · simp [b_vec]
    · simpa [b_vec, Sum.inr.injEq] using orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂
  have hspan : (Submodule.span ℝ (Set.range b_vec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    have h1 : (WithLp.ofLp y).1 = 0 := b₁.repr.injective (by
      ext i; rw [b₁.repr_apply_apply, map_zero]
      simpa [b_vec] using Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (Sum.inl i))) hy)
    have h2 : (WithLp.ofLp y).2 = 0 := b₂.repr.injective (by
      ext j; rw [b₂.repr_apply_apply, map_zero]
      simpa [b_vec] using Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (Sum.inr j))) hy)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ R₁ R₂).injective (Prod.ext h1 h2)
  let b : HilbertBasis (s₁ ⊕ s₂) ℝ (WithLp 2 (R₁ × R₂)) :=
    HilbertBasis.mkOfOrthogonalEqBot hb_orth hspan
  have hJ_u (k : s₁ ⊕ s₂) : prodMap J₁' J₂' (u_vec k) = b k := by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ R₁ R₂).injective
    cases k with
    | inl i =>
      exact Prod.ext (Subtype.ext (by simpa [prodMap, J₁', u_vec, b_vec, hb₁] using hJ₁u i))
        (map_zero J₂')
    | inr j =>
      exact Prod.ext (map_zero J₁')
        (Subtype.ext (by simpa [prodMap, J₂', u_vec, b_vec, hb₂] using hJ₂u j))
  have heig (k : s₁ ⊕ s₂) (w : WithLp 2 (V₁ × V₂)) :
      prodForm E₁ E₂ (u_vec k) w = Sum.elim lam₁ lam₂ k * ⟪prodMap J₁' J₂' (u_vec k),
        prodMap J₁' J₂' w⟫_ℝ := by
    cases k with
    | inl i =>
      change E₁ (u₁ i) (WithLp.ofLp w).1 + E₂ 0 (WithLp.ofLp w).2 =
        lam₁ i * (⟪J₁ (u₁ i), J₁ (WithLp.ofLp w).1⟫_ℝ + ⟪J₂ 0, J₂ (WithLp.ofLp w).2⟫_ℝ)
      simp [heig₁ i]
    | inr j =>
      change E₁ 0 (WithLp.ofLp w).1 + E₂ (u₂ j) (WithLp.ofLp w).2 =
        lam₂ j * (⟪J₁ 0, J₁ (WithLp.ofLp w).1⟫_ℝ + ⟪J₂ (u₂ j), J₂ (WithLp.ofLp w).2⟫_ℝ)
      simp [heig₂ j]
  rw [variationalEigenCount_congr_norm (fun _ ↦ rfl) hnorm_eq x,
    variationalEigenCount_eq_ncard_of_eigenbasis hcoerc_p'
      (fun a b ↦ by
        change E₁ (WithLp.ofLp a).1 (WithLp.ofLp b).1 + E₂ (WithLp.ofLp a).2 (WithLp.ofLp b).2 =
          E₁ (WithLp.ofLp b).1 (WithLp.ofLp a).1 + E₂ (WithLp.ofLp b).2 (WithLp.ofLp a).2
        rw [hsymm₁, hsymm₂])
      (fun a ↦ add_nonneg (hnonneg₁ _) (hnonneg₂ _))
      (isCompactOperator_prodMap (isCompactOperator_codRestrict_rangeClosure hJ₁)
        (isCompactOperator_codRestrict_rangeClosure hJ₂)) b hJ_u heig x,
    hcount₁ x, hcount₂ x]
  have hset : {k : s₁ ⊕ s₂ | Sum.elim lam₁ lam₂ k ≤ x} =
      (Sum.inl '' {i : s₁ | lam₁ i ≤ x}) ∪ (Sum.inr '' {j : s₂ | lam₂ j ≤ x}) := by
    ext (i | j) <;> simp
  rw [hset, Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩; cases h)
    ((hnorth₁.finite_le x).image _) ((hnorth₂.finite_le x).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

variable {E_edges E_int : Type*} [Fintype E_edges] [Fintype E_int]
  {V_e : E_edges → Type*} [∀ e, NormedAddCommGroup (V_e e)] [∀ e, InnerProductSpace ℝ (V_e e)]
  {H_e : E_edges → Type*} [∀ e, NormedAddCommGroup (H_e e)] [∀ e, InnerProductSpace ℝ (H_e e)]
  {V_k : E_int → Type*} [∀ k, NormedAddCommGroup (V_k k)] [∀ k, InnerProductSpace ℝ (V_k k)]
  {H_k : E_int → Type*} [∀ k, NormedAddCommGroup (H_k k)] [∀ k, InnerProductSpace ℝ (H_k k)]

/-- The **decoupled cell bilinear form** on `WithLp 2 (PiLp 2 V_e × PiLp 2 V_k)`:
`∑_e r_e⁻¹ E_e(u_e, v_e) + ∑_k r_k⁻¹ E_k(u_k, v_k)`. -/
def decoupledForm (r_e : E_edges → ℝ) (E_e : ∀ e, V_e e →L[ℝ] V_e e →L[ℝ] ℝ)
    (r_k : E_int → ℝ) (E_k : ∀ k, V_k k →L[ℝ] V_k k →L[ℝ] ℝ) :
    WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →L[ℝ] WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →L[ℝ] ℝ :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 V_e) (PiLp 2 V_k)).toContinuousLinearMap
  let p₁ := (ContinuousLinearMap.fst ℝ (PiLp 2 V_e) (PiLp 2 V_k)).comp e
  let p₂ := (ContinuousLinearMap.snd ℝ (PiLp 2 V_e) (PiLp 2 V_k)).comp e
  (directSumForm (fun e ↦ (r_e e)⁻¹ • E_e e)).bilinearComp p₁ p₁ +
    (directSumForm (fun k ↦ (r_k k)⁻¹ • E_k k)).bilinearComp p₂ p₂

@[simp, grind =]
lemma decoupledForm_apply (r_e : E_edges → ℝ) (E_e : ∀ e, V_e e →L[ℝ] V_e e →L[ℝ] ℝ)
    (r_k : E_int → ℝ) (E_k : ∀ k, V_k k →L[ℝ] V_k k →L[ℝ] ℝ)
    (u v : WithLp 2 (PiLp 2 V_e × PiLp 2 V_k)) :
    decoupledForm r_e E_e r_k E_k u v =
      (∑ e : E_edges, (r_e e)⁻¹ * E_e e ((WithLp.ofLp u).1 e) ((WithLp.ofLp v).1 e)) +
        ∑ k : E_int, (r_k k)⁻¹ * E_k k ((WithLp.ofLp u).2 k) ((WithLp.ofLp v).2 k) := by
  simp only [decoupledForm, add_apply, ContinuousLinearMap.bilinearComp_apply, directSumForm_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_apply]
  rfl

omit [Fintype E_edges] [Fintype E_int] in
/-- The **decoupled cell `L²` embedding** on
`WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →L[ℝ] WithLp 2 (PiLp 2 H_e × PiLp 2 H_k)`, acting by
`√(μ_e) • J_e` on boundary cells and `√(μ_k) • J_k` on interior cells. -/
def decoupledMap (μ_e : E_edges → ℝ) (J_e : ∀ e, V_e e →L[ℝ] H_e e)
    (μ_k : E_int → ℝ) (J_k : ∀ k, V_k k →L[ℝ] H_k k) :
    WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →L[ℝ] WithLp 2 (PiLp 2 H_e × PiLp 2 H_k) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 H_e) (PiLp 2 H_k)).symm.toContinuousLinearMap
    ).comp (((directSumMap (fun e ↦ Real.sqrt (μ_e e) • J_e e)).prodMap
      (directSumMap (fun k ↦ Real.sqrt (μ_k k) • J_k k))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 V_e) (PiLp 2 V_k)).toContinuousLinearMap)

omit [Fintype E_edges] [Fintype E_int] in
lemma decoupledMap_def (μ_e : E_edges → ℝ) (J_e : ∀ e, V_e e →L[ℝ] H_e e)
    (μ_k : E_int → ℝ) (J_k : ∀ k, V_k k →L[ℝ] H_k k) :
    decoupledMap μ_e J_e μ_k J_k =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 H_e) (PiLp 2 H_k)).symm.toContinuousLinearMap
        ).comp (((directSumMap (fun e ↦ Real.sqrt (μ_e e) • J_e e)).prodMap
          (directSumMap (fun k ↦ Real.sqrt (μ_k k) • J_k k))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ
            (PiLp 2 V_e) (PiLp 2 V_k)).toContinuousLinearMap) := by
  rfl

omit [Fintype E_edges] [Fintype E_int] in
lemma decoupledMap_apply (μ_e : E_edges → ℝ) (J_e : ∀ e, V_e e →L[ℝ] H_e e)
    (μ_k : E_int → ℝ) (J_k : ∀ k, V_k k →L[ℝ] H_k k)
    (u : WithLp 2 (PiLp 2 V_e × PiLp 2 V_k)) :
    WithLp.ofLp (decoupledMap μ_e J_e μ_k J_k u) =
      (directSumMap (fun e ↦ Real.sqrt (μ_e e) • J_e e) (WithLp.ofLp u).1,
        directSumMap (fun k ↦ Real.sqrt (μ_k k) • J_k k) (WithLp.ofLp u).2) := by
  rfl

lemma norm_decoupledMap_sq {μ_e : E_edges → ℝ} (hμe : ∀ e, 0 ≤ μ_e e)
    (J_e : ∀ e, V_e e →L[ℝ] H_e e) {μ_k : E_int → ℝ} (hμk : ∀ k, 0 ≤ μ_k k)
    (J_k : ∀ k, V_k k →L[ℝ] H_k k) (u : WithLp 2 (PiLp 2 V_e × PiLp 2 V_k)) :
    ‖decoupledMap μ_e J_e μ_k J_k u‖ ^ 2 =
      (∑ e : E_edges, μ_e e * ‖J_e e ((WithLp.ofLp u).1 e)‖ ^ 2) +
        ∑ k : E_int, μ_k k * ‖J_k k ((WithLp.ofLp u).2 k)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖directSumMap (fun e ↦ Real.sqrt (μ_e e) • J_e e) (WithLp.ofLp u).1‖ ^ 2 +
      ‖directSumMap (fun k ↦ Real.sqrt (μ_k k) • J_k k) (WithLp.ofLp u).2‖ ^ 2 = _
  rw [norm_directSumMap_sq, norm_directSumMap_sq]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦ by simp [norm_smul, mul_pow, Real.sq_sqrt (hμe e)]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [norm_smul, mul_pow, Real.sq_sqrt (hμk k)]

/-- Shift-coercivity of the decoupled cell pair `(decoupledForm, decoupledMap)`. -/
theorem isFormShiftCoercive_decoupledForm
    {r_e μ_e : E_edges → ℝ} (hre : ∀ e, 0 < r_e e) (hμe : ∀ e, 0 < μ_e e)
    {E_e : ∀ e, V_e e →L[ℝ] V_e e →L[ℝ] ℝ} {J_e : ∀ e, V_e e →L[ℝ] H_e e}
    (hcoerc_e : ∀ e, IsFormShiftCoercive (E_e e) (J_e e))
    (hnonneg_e : ∀ e (u : V_e e), 0 ≤ E_e e u u)
    {r_k μ_k : E_int → ℝ} (hrk : ∀ k, 0 < r_k k) (hμk : ∀ k, 0 < μ_k k)
    {E_k : ∀ k, V_k k →L[ℝ] V_k k →L[ℝ] ℝ} {J_k : ∀ k, V_k k →L[ℝ] H_k k}
    (hcoerc_k : ∀ k, IsFormShiftCoercive (E_k k) (J_k k))
    (hnonneg_k : ∀ k (u : V_k k), 0 ≤ E_k k u u) :
    IsFormShiftCoercive (decoupledForm r_e E_e r_k E_k) (decoupledMap μ_e J_e μ_k J_k) :=
  isFormShiftCoercive_prodForm
    (isFormShiftCoercive_directSumForm fun e ↦
      isFormShiftCoercive_inv_smul_sqrt_smul (hcoerc_e e) (hnonneg_e e) (hre e) (hμe e))
    (isFormShiftCoercive_directSumForm fun k ↦
      isFormShiftCoercive_inv_smul_sqrt_smul (hcoerc_k k) (hnonneg_k k) (hrk k) (hμk k))

omit [Fintype E_edges] [Fintype E_int] in
/-- Compactness of `decoupledMap` when every component embedding is compact. -/
theorem isCompactOperator_decoupledMap [Finite E_edges] [Finite E_int]
    {μ_e : E_edges → ℝ} {J_e : ∀ e, V_e e →L[ℝ] H_e e}
    (hJe : ∀ e, IsCompactOperator (J_e e)) {μ_k : E_int → ℝ} {J_k : ∀ k, V_k k →L[ℝ] H_k k}
    (hJk : ∀ k, IsCompactOperator (J_k k)) :
    IsCompactOperator (decoupledMap μ_e J_e μ_k J_k) := by
  let _ := Fintype.ofFinite E_edges
  let _ := Fintype.ofFinite E_int
  exact isCompactOperator_prodMap
    (isCompactOperator_directSumMap fun e ↦ (hJe e).smul _)
    (isCompactOperator_directSumMap fun k ↦ (hJk k).smul _)

section DecoupledCounting

variable [∀ e, CompleteSpace (V_e e)] [∀ e, CompleteSpace (H_e e)]
  [∀ k, CompleteSpace (V_k k)] [∀ k, CompleteSpace (H_k k)]
  {r_e μ_e : E_edges → ℝ} {E_e : ∀ e, V_e e →L[ℝ] V_e e →L[ℝ] ℝ} {J_e : ∀ e, V_e e →L[ℝ] H_e e}
  {r_k μ_k : E_int → ℝ} {E_k : ∀ k, V_k k →L[ℝ] V_k k →L[ℝ] ℝ} {J_k : ∀ k, V_k k →L[ℝ] H_k k}
  (hre : ∀ e, 0 < r_e e) (hμe : ∀ e, 0 < μ_e e)
  (hcoerc_e : ∀ e, IsFormShiftCoercive (E_e e) (J_e e))
  (hsymm_e : ∀ e (a b : V_e e), E_e e a b = E_e e b a)
  (hnonneg_e : ∀ e (a : V_e e), 0 ≤ E_e e a a) (hJe : ∀ e, IsCompactOperator (J_e e))
  (hrk : ∀ k, 0 < r_k k) (hμk : ∀ k, 0 < μ_k k)
  (hcoerc_k : ∀ k, IsFormShiftCoercive (E_k k) (J_k k))
  (hsymm_k : ∀ k (a b : V_k k), E_k k a b = E_k k b a)
  (hnonneg_k : ∀ k (a : V_k k), 0 ≤ E_k k a a) (hJk : ∀ k, IsCompactOperator (J_k k))

include hre hμe hcoerc_e hsymm_e hnonneg_e hJe hrk hμk hcoerc_k hsymm_k hnonneg_k hJk

/-- **Decoupled cell counting identity (general weights)**: exact additivity and rescaling of
`variationalEigenCount` across boundary and interior cells. -/
theorem variationalEigenCount_decoupled (x : ℝ) :
    variationalEigenCount x (decoupledForm r_e E_e r_k E_k) (decoupledMap μ_e J_e μ_k J_k) =
      (∑ e : E_edges, variationalEigenCount (r_e e * μ_e e * x) (E_e e) (J_e e)) +
        ∑ k : E_int, variationalEigenCount (r_k k * μ_k k * x) (E_k k) (J_k k) := by
  have hce : ∀ e, IsFormShiftCoercive ((r_e e)⁻¹ • E_e e) (Real.sqrt (μ_e e) • J_e e) :=
    fun e ↦ isFormShiftCoercive_inv_smul_sqrt_smul (hcoerc_e e) (hnonneg_e e) (hre e) (hμe e)
  have hck : ∀ k, IsFormShiftCoercive ((r_k k)⁻¹ • E_k k) (Real.sqrt (μ_k k) • J_k k) :=
    fun k ↦ isFormShiftCoercive_inv_smul_sqrt_smul (hcoerc_k k) (hnonneg_k k) (hrk k) (hμk k)
  rw [show variationalEigenCount x (decoupledForm r_e E_e r_k E_k) (decoupledMap μ_e J_e μ_k J_k) =
      variationalEigenCount x
        (prodForm (directSumForm fun e ↦ (r_e e)⁻¹ • E_e e)
          (directSumForm fun k ↦ (r_k k)⁻¹ • E_k k))
        (prodMap (directSumMap fun e ↦ Real.sqrt (μ_e e) • J_e e)
          (directSumMap fun k ↦ Real.sqrt (μ_k k) • J_k k)) from rfl,
    variationalEigenCount_prod (isFormShiftCoercive_directSumForm hce)
      (fun a b ↦ by simp only [directSumForm_apply, smul_apply, smul_eq_mul, hsymm_e])
      (fun a ↦ by
        rw [directSumForm_apply]
        exact Finset.sum_nonneg fun e _ ↦
          mul_nonneg (inv_nonneg.mpr (hre e).le) (hnonneg_e e (a e)))
      (isCompactOperator_directSumMap fun e ↦ (hJe e).smul _)
      (isFormShiftCoercive_directSumForm hck)
      (fun a b ↦ by simp only [directSumForm_apply, smul_apply, smul_eq_mul, hsymm_k])
      (fun a ↦ by
        rw [directSumForm_apply]
        exact Finset.sum_nonneg fun k _ ↦
          mul_nonneg (inv_nonneg.mpr (hrk k).le) (hnonneg_k k (a k)))
      (isCompactOperator_directSumMap fun k ↦ (hJk k).smul _) x,
    variationalEigenCount_directSum _ _ hce (fun e a b ↦ by simp [hsymm_e e a b])
      (fun e a ↦ mul_nonneg (inv_nonneg.mpr (hre e).le) (hnonneg_e e a))
      (fun e ↦ (hJe e).smul _) x,
    variationalEigenCount_directSum _ _ hck (fun k a b ↦ by simp [hsymm_k k a b])
      (fun k a ↦ mul_nonneg (inv_nonneg.mpr (hrk k).le) (hnonneg_k k a))
      (fun k ↦ (hJk k).smul _) x]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦
      variationalEigenCount_inv_smul_sqrt_smul (hre e) (hμe e) x (E_e e) (J_e e)
  · exact Finset.sum_congr rfl fun k _ ↦
      variationalEigenCount_inv_smul_sqrt_smul (hrk k) (hμk k) x (E_k k) (J_k k)

/-- **Homogeneous decoupled cell counting identity**: when `r_e μ_e = γ²` and `r_k μ_k = γ²`,
the decoupled counting function splits cleanly at cutoff `γ² x`. -/
theorem variationalEigenCount_decoupled_homogeneous {γ : ℝ}
    (hγe : ∀ e, r_e e * μ_e e = γ ^ 2) (hγk : ∀ k, r_k k * μ_k k = γ ^ 2) (x : ℝ) :
    variationalEigenCount x (decoupledForm r_e E_e r_k E_k) (decoupledMap μ_e J_e μ_k J_k) =
      (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
        ∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) := by
  rw [variationalEigenCount_decoupled hre hμe hcoerc_e hsymm_e hnonneg_e hJe
    hrk hμk hcoerc_k hsymm_k hnonneg_k hJk x]
  simp only [hγe, hγk]

/-- **Strictly positive decoupled cell counting identity (general weights)**. -/
theorem posVariationalEigenCount_decoupled (x : ℝ) :
    posVariationalEigenCount x (decoupledForm r_e E_e r_k E_k) (decoupledMap μ_e J_e μ_k J_k) =
      (∑ e : E_edges, posVariationalEigenCount (r_e e * μ_e e * x) (E_e e) (J_e e)) +
        ∑ k : E_int, posVariationalEigenCount (r_k k * μ_k k * x) (E_k k) (J_k k) := by
  rw [posVariationalEigenCount_def,
    variationalEigenCount_decoupled hre hμe hcoerc_e hsymm_e hnonneg_e hJe
      hrk hμk hcoerc_k hsymm_k hnonneg_k hJk x,
    variationalEigenCount_decoupled hre hμe hcoerc_e hsymm_e hnonneg_e hJe
      hrk hμk hcoerc_k hsymm_k hnonneg_k hJk 0]
  simp only [mul_zero]
  rcases le_or_gt x 0 with hx | hx
  · have he (e : E_edges) := variationalEigenCount_mono
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos (hre e) (hμe e)).le hx)
      (bddAbove_variationalEigenCount_set (hcoerc_e e) (hsymm_e e) (hnonneg_e e) (hJe e) 0)
    have hk (k : E_int) := variationalEigenCount_mono
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos (hrk k) (hμk k)).le hx)
      (bddAbove_variationalEigenCount_set (hcoerc_k k) (hsymm_k k) (hnonneg_k k) (hJk k) 0)
    rw [Nat.sub_eq_zero_of_le (Nat.add_le_add (Finset.sum_le_sum (s := Finset.univ) fun e _ ↦ he e)
        (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hk k)),
      Finset.sum_eq_zero fun e _ ↦ by
        rw [posVariationalEigenCount_def, Nat.sub_eq_zero_of_le (he e)],
      Finset.sum_eq_zero fun k _ ↦ by
        rw [posVariationalEigenCount_def, Nat.sub_eq_zero_of_le (hk k)], add_zero]
  · have he (e : E_edges) := variationalEigenCount_mono
      (mul_pos (mul_pos (hre e) (hμe e)) hx).le (bddAbove_variationalEigenCount_set
        (hcoerc_e e) (hsymm_e e) (hnonneg_e e) (hJe e) (r_e e * μ_e e * x))
    have hk (k : E_int) := variationalEigenCount_mono
      (mul_pos (mul_pos (hrk k) (hμk k)) hx).le (bddAbove_variationalEigenCount_set
        (hcoerc_k k) (hsymm_k k) (hnonneg_k k) (hJk k) (r_k k * μ_k k * x))
    have h1 : (∑ e : E_edges, posVariationalEigenCount (r_e e * μ_e e * x) (E_e e) (J_e e)) +
        ∑ e : E_edges, variationalEigenCount 0 (E_e e) (J_e e) =
        ∑ e : E_edges, variationalEigenCount (r_e e * μ_e e * x) (E_e e) (J_e e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [posVariationalEigenCount_def, Nat.sub_add_cancel (he e)]
    have h2 : (∑ k : E_int, posVariationalEigenCount (r_k k * μ_k k * x) (E_k k) (J_k k)) +
        ∑ k : E_int, variationalEigenCount 0 (E_k k) (J_k k) =
        ∑ k : E_int, variationalEigenCount (r_k k * μ_k k * x) (E_k k) (J_k k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [posVariationalEigenCount_def, Nat.sub_add_cancel (hk k)]
    omega

/-- **Homogeneous strictly positive decoupled cell counting identity**. -/
theorem posVariationalEigenCount_decoupled_homogeneous {γ : ℝ}
    (hγe : ∀ e, r_e e * μ_e e = γ ^ 2) (hγk : ∀ k, r_k k * μ_k k = γ ^ 2) (x : ℝ) :
    posVariationalEigenCount x (decoupledForm r_e E_e r_k E_k) (decoupledMap μ_e J_e μ_k J_k) =
      (∑ e : E_edges, posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
        ∑ k : E_int, posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) := by
  rw [posVariationalEigenCount_decoupled hre hμe hcoerc_e hsymm_e hnonneg_e hJe
    hrk hμk hcoerc_k hsymm_k hnonneg_k hJk x]
  simp only [hγe, hγk]

/-- Kernel dimension additivity for `decoupledForm`. -/
theorem finrank_ker_decoupledForm :
    Module.finrank ℝ (LinearMap.ker (decoupledForm r_e E_e r_k E_k :
        WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →ₗ[ℝ]
          WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →L[ℝ] ℝ)) =
      (∑ e : E_edges, Module.finrank ℝ (LinearMap.ker (E_e e : V_e e →ₗ[ℝ] V_e e →L[ℝ] ℝ))) +
        ∑ k : E_int, Module.finrank ℝ (LinearMap.ker (E_k k : V_k k →ₗ[ℝ] V_k k →L[ℝ] ℝ)) := by
  have hcoerc :=
    isFormShiftCoercive_decoupledForm hre hμe hcoerc_e hnonneg_e hrk hμk hcoerc_k hnonneg_k
  have hsymm : ∀ a b, decoupledForm r_e E_e r_k E_k a b = decoupledForm r_e E_e r_k E_k b a :=
    fun a b ↦ by simp only [decoupledForm_apply, hsymm_e, hsymm_k]
  have hnn : ∀ a, 0 ≤ decoupledForm r_e E_e r_k E_k a a := fun a ↦ by
    rw [decoupledForm_apply]
    exact add_nonneg
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (inv_nonneg.mpr (hre e).le) (hnonneg_e e _))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (hrk k).le) (hnonneg_k k _))
  have h0 := (variationalEigenCount_zero_eq_finrank_ker hcoerc hsymm hnn
    (isCompactOperator_decoupledMap (μ_e := μ_e) (μ_k := μ_k) hJe hJk)).2
  have hdec := variationalEigenCount_decoupled hre hμe hcoerc_e hsymm_e hnonneg_e hJe
    hrk hμk hcoerc_k hsymm_k hnonneg_k hJk 0
  rw [h0] at hdec; simp only [mul_zero] at hdec; rw [hdec]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦
      (variationalEigenCount_zero_eq_finrank_ker (hcoerc_e e) (hsymm_e e) (hnonneg_e e) (hJe e)).2
  · exact Finset.sum_congr rfl fun k _ ↦
      (variationalEigenCount_zero_eq_finrank_ker (hcoerc_k k) (hsymm_k k) (hnonneg_k k) (hJk k)).2

/-- **Dirichlet recursive bracketing**: if a finite-codimension subspace `W' ≤ W₀` (`codim ≤ M`)
is identified with the decoupled direct sum over closed finite-codimension subspaces
`W_e e ≤ V_e e` (`codim ≤ Q`) and interior cells `V_k k`, then `N(x; E₀, J₀)` and
`∑_e N(γ² x; E_e, J_e) + ∑_k N(γ² x; E_k, J_k)` bracket each other within `M` and
`(#E_edges) * Q`. -/
theorem dirichlet_recursive_bracketing
    {W₀ H₀ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {E₀ : W₀ →L[ℝ] W₀ →L[ℝ] ℝ} {J₀ : W₀ →L[ℝ] H₀}
    (hcoerc₀ : IsFormShiftCoercive E₀ J₀) (hsymm₀ : ∀ a b : W₀, E₀ a b = E₀ b a)
    (hnonneg₀ : ∀ a : W₀, 0 ≤ E₀ a a) (hJ₀ : IsCompactOperator J₀)
    (W' : Submodule ℝ W₀) (hW'closed : IsClosed (W' : Set W₀)) [Module.Finite ℝ (W₀ ⧸ W')]
    {M Q : ℕ} (hM : Module.finrank ℝ (W₀ ⧸ W') ≤ M) {γ : ℝ}
    (hγe : ∀ e, r_e e * μ_e e = γ ^ 2) (hγk : ∀ k, r_k k * μ_k k = γ ^ 2)
    (W_e : ∀ e, Submodule ℝ (V_e e)) (hWe_closed : ∀ e, IsClosed (W_e e : Set (V_e e)))
    [∀ e, Module.Finite ℝ (V_e e ⧸ W_e e)] (hQ : ∀ e, Module.finrank ℝ (V_e e ⧸ W_e e) ≤ Q)
    (e_iso : W' ≃ₗ[ℝ] WithLp 2 (PiLp 2 (fun e ↦ (W_e e : Type _)) × PiLp 2 V_k))
    (he_E : ∀ u : W', E₀ u.1 u.1 =
      decoupledForm r_e (fun e ↦ (E_e e).bilinearComp (W_e e).subtypeL (W_e e).subtypeL)
        r_k E_k (e_iso u) (e_iso u))
    (he_J : ∀ u : W', ‖J₀ u.1‖ =
      ‖decoupledMap μ_e (fun e ↦ (J_e e).comp (W_e e).subtypeL) μ_k J_k (e_iso u)‖)
    (x : ℝ) :
    variationalEigenCount x E₀ J₀ ≤
        (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) + M ∧
      (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) ≤
        variationalEigenCount x E₀ J₀ + Fintype.card E_edges * Q := by
  have : CompleteSpace W' := hW'closed.completeSpace_coe
  have : ∀ e, CompleteSpace (W_e e) := fun e ↦ (hWe_closed e).completeSpace_coe
  let nW (e : E_edges) := variationalEigenCount (γ ^ 2 * x)
    ((E_e e).bilinearComp (W_e e).subtypeL (W_e e).subtypeL) ((J_e e).comp (W_e e).subtypeL)
  have hW'_eq : variationalEigenCount x
      (E₀.bilinearComp W'.subtypeL W'.subtypeL) (J₀.comp W'.subtypeL) =
      (∑ e : E_edges, nW e) + ∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) := by
    rw [variationalEigenCount_equiv_norm e_iso he_E he_J x]
    exact variationalEigenCount_decoupled_homogeneous hre hμe
      (fun e ↦ (hcoerc_e e).restrict (W_e e)) (fun e a b ↦ hsymm_e e a.1 b.1)
      (fun e a ↦ hnonneg_e e a.1) (fun e ↦ (hJe e).comp_clm _)
      hrk hμk hcoerc_k hsymm_k hnonneg_k hJk hγe hγk x
  have h1 := (variationalEigenCount_le_restrict_add_finrank W'
    (bddAbove_variationalEigenCount_set (hcoerc₀.restrict W') (fun a b ↦ hsymm₀ a.1 b.1)
      (fun a ↦ hnonneg₀ a.1) (hJ₀.comp_clm W'.subtypeL) x)).trans (Nat.add_le_add_left hM _)
  have h2 := variationalEigenCount_restrict_le hcoerc₀ hsymm₀ hnonneg₀ hJ₀ W' x
  have hsum_le : ∑ e : E_edges, nW e ≤
      ∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e) :=
    Finset.sum_le_sum fun e _ ↦
      variationalEigenCount_restrict_le (hcoerc_e e) (hsymm_e e) (hnonneg_e e) (hJe e) (W_e e) _
  have hsum_ge : ∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e) ≤
      (∑ e : E_edges, nW e) + Fintype.card E_edges * Q := by
    calc ∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)
        ≤ ∑ e : E_edges, (nW e + Q) := Finset.sum_le_sum fun e _ ↦
          (variationalEigenCount_le_restrict_add_finrank (W_e e)
            (bddAbove_variationalEigenCount_set ((hcoerc_e e).restrict (W_e e))
              (fun a b ↦ hsymm_e e a.1 b.1) (fun a ↦ hnonneg_e e a.1) ((hJe e).comp_clm _)
              (γ ^ 2 * x))).trans (Nat.add_le_add_left (hQ e) _)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact ⟨by omega, by omega⟩

section NeumannBracketing

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {γ : ℝ}
  (hγe : ∀ e, r_e e * μ_e e = γ ^ 2) (hγk : ∀ k, r_k k * μ_k k = γ ^ 2)
  (ι : V →L[ℝ] WithLp 2 (PiLp 2 V_e × PiLp 2 V_k)) (hι_inj : Function.Injective ι)
  (hι_E : ∀ u : V, E u u = decoupledForm r_e E_e r_k E_k (ι u) (ι u))
  (hι_J : ∀ u : V, ‖J u‖ = ‖decoupledMap μ_e J_e μ_k J_k (ι u)‖)

include hγe hγk hι_inj hι_E hι_J

/-- **Neumann recursive bracketing**: if `(V, E, J)` embeds into the decoupled cell space via an
injective `ι` preserving `E` and `‖J ·‖` with codimension `≤ M`, then
`N(x; E, J) ≤ ∑_e N(γ² x; E_e, J_e) + ∑_k N(γ² x; E_k, J_k) ≤ N(x; E, J) + M`. -/
theorem neumann_recursive_bracketing
    [Module.Finite ℝ (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap)]
    {M : ℕ}
    (hM : Module.finrank ℝ
      (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap) ≤ M) (x : ℝ) :
    variationalEigenCount x E J ≤
        (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) ∧
      (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) ≤
        variationalEigenCount x E J + M := by
  let E_dec := decoupledForm r_e E_e r_k E_k
  let J_dec := decoupledMap μ_e J_e μ_k J_k
  have hdec_eq := variationalEigenCount_decoupled_homogeneous hre hμe hcoerc_e hsymm_e
    hnonneg_e hJe hrk hμk hcoerc_k hsymm_k hnonneg_k hJk hγe hγk x
  have hbdd_dec := bddAbove_variationalEigenCount_set
    (isFormShiftCoercive_decoupledForm hre hμe hcoerc_e hnonneg_e hrk hμk hcoerc_k hnonneg_k)
    (fun a b ↦ by simp only [decoupledForm_apply, hsymm_e, hsymm_k])
    (fun a ↦ by
      rw [decoupledForm_apply]
      exact add_nonneg
        (Finset.sum_nonneg fun e _ ↦ mul_nonneg (inv_nonneg.mpr (hre e).le) (hnonneg_e e _))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (hrk k).le) (hnonneg_k k _)))
    (isCompactOperator_decoupledMap (μ_e := μ_e) (μ_k := μ_k) hJe hJk) x
  let e_ran : V ≃ₗ[ℝ] LinearMap.range ι.toLinearMap := LinearEquiv.ofInjective ι.toLinearMap hι_inj
  have hran_eq : variationalEigenCount x E J =
      variationalEigenCount x
        (E_dec.bilinearComp (LinearMap.range ι.toLinearMap).subtypeL
          (LinearMap.range ι.toLinearMap).subtypeL)
        (J_dec.comp (LinearMap.range ι.toLinearMap).subtypeL) :=
    variationalEigenCount_equiv_norm e_ran
      (fun u ↦ by simpa [e_ran, E_dec] using hι_E u)
      (fun u ↦ by simpa [e_ran, J_dec] using hι_J u) x
  have hbdd_ran := bddAbove_variationalEigenCount_set_comp
    (ι := (LinearMap.range ι.toLinearMap).subtypeL) Subtype.val_injective hbdd_dec
  rw [← hdec_eq, hran_eq]
  exact ⟨variationalEigenCount_comp_le (ι := (LinearMap.range ι.toLinearMap).subtypeL)
      Subtype.val_injective hbdd_dec,
    (variationalEigenCount_le_restrict_add_finrank (LinearMap.range ι.toLinearMap) hbdd_ran).trans
      (Nat.add_le_add_left hM _)⟩

/-- **Neumann recursive bracketing via a junction-jump map**: when `range ι` contains `ker jump`
for a linear jump map into `Junc → ℝ`, the codimension bound `≤ Fintype.card Junc` follows. -/
theorem neumann_recursive_bracketing_of_jump {Junc : Type*} [Fintype Junc]
    (jump : WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) →ₗ[ℝ] (Junc → ℝ))
    (hker_le : LinearMap.ker jump ≤ LinearMap.range ι.toLinearMap) (x : ℝ) :
    variationalEigenCount x E J ≤
        (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) ∧
      (∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) ≤
        variationalEigenCount x E J + Fintype.card Junc := by
  have : Module.Finite ℝ (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.ker jump) :=
    finite_quotient_vanishingSubspace jump
  have : Module.Finite ℝ (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap) :=
    Module.Finite.of_surjective (Submodule.factor hker_le) (Submodule.factor_surjective hker_le)
  have hM : Module.finrank ℝ
      (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap) ≤ Fintype.card Junc :=
    (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hker_le)).trans
      (finrank_quotient_vanishingSubspace_le jump)
  exact neumann_recursive_bracketing hre hμe hcoerc_e hsymm_e hnonneg_e hJe
    hrk hμk hcoerc_k hsymm_k hnonneg_k hJk hγe hγk ι hι_inj hι_E hι_J hM x

/-- **Strictly positive Neumann recursive bracketing with exact kernel accounting**. -/
theorem posVariationalEigenCount_neumann_recursive_bracketing [CompleteSpace V] [CompleteSpace H]
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    [Module.Finite ℝ (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap)]
    {M : ℕ}
    (hM : Module.finrank ℝ
      (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap) ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    let K_all := Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ))
    let K_dec :=
      (∑ e : E_edges, Module.finrank ℝ (LinearMap.ker (E_e e : V_e e →ₗ[ℝ] V_e e →L[ℝ] ℝ))) +
        ∑ k : E_int, Module.finrank ℝ (LinearMap.ker (E_k k : V_k k →ₗ[ℝ] V_k k →L[ℝ] ℝ))
    posVariationalEigenCount x E J + K_all ≤
        (∑ e : E_edges, posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) + K_dec ∧
      (∑ e : E_edges, posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
          (∑ k : E_int, posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) + K_dec ≤
        posVariationalEigenCount x E J + K_all + M := by
  intro K_all K_dec
  have hbr := neumann_recursive_bracketing hre hμe hcoerc_e hsymm_e hnonneg_e hJe
    hrk hμk hcoerc_k hsymm_k hnonneg_k hJk hγe hγk ι hι_inj hι_E hι_J hM x
  have hgx : 0 ≤ γ ^ 2 * x := mul_nonneg (sq_nonneg γ) hx
  have h1 := posVariationalEigenCount_add_finrank_ker hcoerc hsymm hnonneg hJ hx
  have he : (∑ e : E_edges, posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e)) +
      (∑ e : E_edges, Module.finrank ℝ (LinearMap.ker (E_e e : V_e e →ₗ[ℝ] V_e e →L[ℝ] ℝ))) =
      ∑ e : E_edges, variationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦
      posVariationalEigenCount_add_finrank_ker (hcoerc_e e) (hsymm_e e) (hnonneg_e e) (hJe e) hgx
  have hk : (∑ k : E_int, posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k)) +
      (∑ k : E_int, Module.finrank ℝ (LinearMap.ker (E_k k : V_k k →ₗ[ℝ] V_k k →L[ℝ] ℝ))) =
      ∑ k : E_int, variationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      posVariationalEigenCount_add_finrank_ker (hcoerc_k k) (hsymm_k k) (hnonneg_k k) (hJk k) hgx
  simp only [K_all, K_dec]; omega

/-- **Uniform $O(1)$ recursive bound for `posVariationalEigenCount` (`ρ_+`)** under Neumann
decoupling, absorbing kernel-dimension differences into the additive constant. -/
theorem posVariationalEigenCount_neumann_recursive_bound [CompleteSpace V] [CompleteSpace H]
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    [Module.Finite ℝ (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap)]
    {M : ℕ}
    (hM : Module.finrank ℝ
      (WithLp 2 (PiLp 2 V_e × PiLp 2 V_k) ⧸ LinearMap.range ι.toLinearMap) ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    |(posVariationalEigenCount x E J : ℝ) -
        ((∑ e : E_edges, (posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e) : ℝ)) +
          ∑ k : E_int, (posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) : ℝ))| ≤
      (M : ℝ) + (Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) : ℝ) +
        (∑ e : E_edges,
          (Module.finrank ℝ (LinearMap.ker (E_e e : V_e e →ₗ[ℝ] V_e e →L[ℝ] ℝ)) : ℝ)) +
        ∑ k : E_int,
          (Module.finrank ℝ (LinearMap.ker (E_k k : V_k k →ₗ[ℝ] V_k k →L[ℝ] ℝ)) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := posVariationalEigenCount_neumann_recursive_bracketing hre hμe hcoerc_e
    hsymm_e hnonneg_e hJe hrk hμk hcoerc_k hsymm_k hnonneg_k hJk hγe hγk ι hι_inj hι_E hι_J
    hcoerc hsymm hnonneg hJ hM hx
  set k₀ : ℕ := Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ))
  set ke : E_edges → ℕ :=
    fun e ↦ Module.finrank ℝ (LinearMap.ker (E_e e : V_e e →ₗ[ℝ] V_e e →L[ℝ] ℝ))
  set kk : E_int → ℕ :=
    fun k ↦ Module.finrank ℝ (LinearMap.ker (E_k k : V_k k →ₗ[ℝ] V_k k →L[ℝ] ℝ))
  have hlo' : (posVariationalEigenCount x E J : ℝ) + (k₀ : ℝ) ≤
      (∑ e : E_edges, (posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e) : ℝ)) +
        (∑ k : E_int, (posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) : ℝ)) +
        ((∑ e : E_edges, (ke e : ℝ)) + ∑ k : E_int, (kk k : ℝ)) := by exact_mod_cast hlo
  have hhi' : (∑ e : E_edges, (posVariationalEigenCount (γ ^ 2 * x) (E_e e) (J_e e) : ℝ)) +
      (∑ k : E_int, (posVariationalEigenCount (γ ^ 2 * x) (E_k k) (J_k k) : ℝ)) +
      ((∑ e : E_edges, (ke e : ℝ)) + ∑ k : E_int, (kk k : ℝ)) ≤
      (posVariationalEigenCount x E J : ℝ) + (k₀ : ℝ) + (M : ℝ) := by exact_mod_cast hhi
  have hnn_e : (0 : ℝ) ≤ ∑ e : E_edges, (ke e : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hnn_k : (0 : ℝ) ≤ ∑ k : E_int, (kk k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact abs_sub_le_iff.mpr
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) k₀, hnn_e, hnn_k],
     by linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) k₀, hnn_e, hnn_k]⟩

end NeumannBracketing

end DecoupledCounting

end DecoupledBracketing

/-! ### Concrete coupled 3-vertex path graph counterexample and partition witnesses -/

section CoupledPathCounterexample

/-- Coupled 3-vertex path graph energy on `EuclideanSpace ℝ (Fin 3)`:
`E(u, v) = (u 0 - u 1)(v 0 - v 1) + (u 1 - u 2)(v 1 - v 2)`. -/
def pathThreeGraphForm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  let d₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  let d₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp d₀ d₀ +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp d₁ d₁

@[simp, grind =]
lemma pathThreeGraphForm_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    pathThreeGraphForm u v = (u 0 - u 1) * (v 0 - v 1) + (u 1 - u 2) * (v 1 - v 2) := by
  simp [pathThreeGraphForm]; ring

/-- Mass-weighted `L²` embedding `u ↦ (u 0, √2 * u 1, u 2)` on `EuclideanSpace ℝ (Fin 3)`,
matching the exact sum of the two decoupled 2-point `L²` norms. -/
def pathThreeMassMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      (if i = 1 then Real.sqrt 2 else 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i)

@[simp, grind =]
lemma pathThreeMassMap_apply (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    pathThreeMassMap u i = (if i = 1 then Real.sqrt 2 else 1) * u i := by rfl

/-- Decoupling embedding `u ↦ ((u 0, u 1), (u 1, u 2))` from the coupled 3-vertex path graph into
two copies of the 2-point graph. -/
def pathThreeDecoupleEmbed :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun c : Fin 2 ↦
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun j : Fin 2 ↦
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) ⟨c.1 + j.1, by omega⟩))

lemma pathThreeDecoupleEmbed_apply (u : EuclideanSpace ℝ (Fin 3)) (c j : Fin 2) :
    pathThreeDecoupleEmbed u c j = u ⟨c.1 + j.1, by omega⟩ := by rfl

/-- Exact energy isometric coupling between `pathThreeGraphForm` and two copies of
`twoPointGraphForm`. -/
theorem pathThreeGraphForm_eq_decoupled (u v : EuclideanSpace ℝ (Fin 3)) :
    pathThreeGraphForm u v =
      directSumForm (fun _ : Fin 2 ↦ twoPointGraphForm)
        (pathThreeDecoupleEmbed u) (pathThreeDecoupleEmbed v) := by
  rw [pathThreeGraphForm_apply, directSumForm_apply, Fin.sum_univ_two]
  simp [twoPointGraphForm_apply, pathThreeDecoupleEmbed_apply]

/-- Exact `L²`-norm isometric coupling between `pathThreeMassMap` and two copies of `id`. -/
theorem norm_pathThreeMassMap_eq_decoupled (u : EuclideanSpace ℝ (Fin 3)) :
    ‖pathThreeMassMap u‖ =
      ‖directSumMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (pathThreeDecoupleEmbed u)‖ := by
  have hsq : ‖pathThreeMassMap u‖ ^ 2 =
      ‖directSumMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (pathThreeDecoupleEmbed u)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, norm_directSumMap_sq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [ContinuousLinearMap.id_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      pathThreeMassMap_apply, pathThreeDecoupleEmbed_apply, Real.norm_eq_abs, sq_abs]
    norm_num [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  nlinarith [norm_nonneg (pathThreeMassMap u),
    norm_nonneg (directSumMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (pathThreeDecoupleEmbed u))]

private lemma pathThree_eigenbasis_count (x : ℝ) :
    variationalEigenCount x pathThreeGraphForm pathThreeMassMap =
      {i : Fin 3 | (if i = 0 then (0 : ℝ) else if i = 1 then 1 else 2) ≤ x}.ncard := by
  let s2 : ℝ := Real.sqrt 2
  have hcoerc : IsFormShiftCoercive pathThreeGraphForm pathThreeMassMap := by
    rw [isFormShiftCoercive_def]
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [one_mul, pathThreeGraphForm_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [pathThreeMassMap_apply, Real.norm_eq_abs, sq_abs]
    norm_num [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 1)]
  let uvec : Fin 3 → EuclideanSpace ℝ (Fin 3)
    | 0 => WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ))
    | 1 => WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then s2⁻¹ else if j = 1 then 0 else -s2⁻¹)
    | 2 => WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 1 then (-1 / 2 : ℝ) else 1 / 2)
  let bvec : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ pathThreeMassMap (uvec i)
  have hb_orth : Orthonormal ℝ bvec := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      (rw [PiLp.inner_apply, Fin.sum_univ_three]
       simp only [bvec, uvec, s2, pathThreeMassMap_apply, RCLike.inner_apply, conj_trivial,
         Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
       have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
       have hi : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by rw [← mul_inv, hs]
       nlinarith)
  let b : HilbertBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (OrthonormalBasis.mkOfOrthogonalEqBot hb_orth (by
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range bvec)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
        rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin]
      rw [Submodule.eq_top_of_finrank_eq hdim, Submodule.top_orthogonal_eq_bot])).toHilbertBasis
  have heig (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
      pathThreeGraphForm (uvec i) v = (if i = 0 then (0 : ℝ) else if i = 1 then 1 else 2) *
        ⟪pathThreeMassMap (uvec i), pathThreeMassMap v⟫_ℝ := by
    fin_cases i
    · simp only [uvec, pathThreeGraphForm_apply, PiLp.inner_apply, Fin.sum_univ_three,
        pathThreeMassMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue, Fin.zero_eta,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [uvec, s2, pathThreeGraphForm_apply, PiLp.inner_apply, Fin.sum_univ_three,
        pathThreeMassMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [uvec, pathThreeGraphForm_apply, PiLp.inner_apply, Fin.sum_univ_three,
        pathThreeMassMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte]
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination v 1 * hs
  exact variationalEigenCount_eq_ncard_of_eigenbasis hcoerc
    (fun a b ↦ by simp only [pathThreeGraphForm_apply]; ring)
    (fun a ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (isCompactOperator_of_locallyCompactSpace_dom _) b (fun i ↦ by simp [b, bvec]) heig x

/-- **Sharpness counterexample for unshifted `posVariationalEigenCount` (`ρ_+`) Neumann
decoupling**: the coupled 3-vertex path graph has `ker` dim `1` and positive eigenvalues `{1, 2}`
(`N⁺(1) = 1`), while the isometrically decoupled pair of 2-point graphs has `ker` dim `2` and
positive eigenvalues `{2, 2}` (`N⁺(1) + N⁺(1) = 0 < 1`). -/
private theorem posVariationalEigenCount_decoupled_lt_coupled_witness :
    posVariationalEigenCount 1
        (directSumForm (fun _ : Fin 2 ↦ twoPointGraphForm))
        (directSumMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) <
      posVariationalEigenCount 1 pathThreeGraphForm pathThreeMassMap := by
  have hdec : posVariationalEigenCount 1
      (directSumForm (fun _ : Fin 2 ↦ twoPointGraphForm))
      (directSumMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [posVariationalEigenCount_directSum _ _ (fun _ ↦ isFormShiftCoercive_twoPointGraphForm)
      (fun _ a b ↦ by simp only [twoPointGraphForm_apply]; ring)
      (fun _ a ↦ by simp only [twoPointGraphForm_apply]; exact mul_self_nonneg _)
      (fun _ ↦ isCompactOperator_of_locallyCompactSpace_dom _) 1,
      Fin.sum_univ_two, posVariationalEigenCount_def,
      variationalEigenCount_twoPointGraphForm_one, variationalEigenCount_twoPointGraphForm_zero]
  have h0 : variationalEigenCount 0 pathThreeGraphForm pathThreeMassMap = 1 := by
    rw [pathThree_eigenbasis_count]
    have hset : {i : Fin 3 | (if i = 0 then (0 : ℝ) else if i = 1 then 1 else 2) ≤ 0} = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [hset, Set.ncard_singleton]
  have h1 : variationalEigenCount 1 pathThreeGraphForm pathThreeMassMap = 2 := by
    rw [pathThree_eigenbasis_count]
    have hset : {i : Fin 3 | (if i = 0 then (0 : ℝ) else if i = 1 then 1 else 2) ≤ 1} = {0, 1} := by
      ext i; fin_cases i <;> norm_num
    rw [hset, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [hdec, posVariationalEigenCount_def, h1, h0]; norm_num

/-- Positive witness for `IsFiniteCellPartition` on `Fin 2`. -/
theorem isFiniteCellPartition_finTwo_one :
    IsFiniteCellPartition ([] : Dynamics.Word (Fin 2))
      ({[0], [1]} : Finset (Dynamics.Word (Fin 2))) := by
  refine ⟨fun _ _ ↦ List.nil_prefix, fun ω ↦ ⟨[ω 0], ⟨?_, by simp [wordCylinder]⟩, ?_⟩⟩
  · rcases Fin.exists_fin_two.mp ⟨ω 0, rfl⟩ with h | h <;> simp [h]
  · intro w ⟨hw, hω⟩
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · simpa [wordCylinder] using (mem_wordCylinder_iff.mp hω).symm
    · rw [Finset.mem_singleton.mp hw1] at hω ⊢
      simpa [wordCylinder] using (mem_wordCylinder_iff.mp hω).symm

/-- Negative witness for `IsPrefixFree` on `Fin 2`: `{[], [0]}` is not prefix-free. -/
theorem not_isPrefixFree_finTwo :
    ¬ IsPrefixFree ({[], [0]} : Set (Dynamics.Word (Fin 2))) := fun h ↦ by
  have heq := h [] (by simp) [0] (by simp) List.nil_prefix; simp at heq

end CoupledPathCounterexample

end PaperLib.Analysis

end
