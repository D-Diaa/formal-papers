module

public import PaperLib.ModelTheory.MultiSorted.CompleteType
public import PaperLib.ModelTheory.MultiSorted.FlatStep

import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.RobinsonConsistency

/-!
# Indexed Multi-Sorted Craig Interpolation and Complete-Type Consistency

This module extends binary multi-sorted Robinson joint consistency and Craig interpolation from
`PaperLib.ModelTheory.MultiSorted.RobinsonConsistency` to finite and arbitrary indexed families
of sublanguages `Lᵢ : ι → L.Sublanguage` whose pairwise intersections lie in a common sublanguage
`L₀` (`Lᵢ i ⊓ Lᵢ j ≤ L₀` for `i ≠ j`), handling multi-sorted empty sort carriers via function
inhabitedness axioms, and deduces joint consistency for indexed families of theories agreeing on a
common `L₀`-model.

## Main declarations

- `FirstOrder.MSLanguage.Sublanguage.craig_interpolation_finset`: finite-family multi-sorted Craig
  interpolation over pairwise intersections `Lᵢ i ⊓ Lᵢ j ≤ L₀` with sort supports `Sᵢ`.
- `FirstOrder.MSLanguage.Sublanguage.craig_interpolation_iSup`: arbitrary indexed-family
  multi-sorted Craig interpolation over `⨆ i, Lᵢ i`.
- `FirstOrder.MSLanguage.Sublanguage.consistent_iUnion_completeTypes`: joint satisfiability of an
  indexed union of `Sᵢ i`-flat `Lᵢ i`-theories whose models are `S₀`-flat elementarily equivalent
  on `L₀` to a common `L₀`-structure `M₀`.
-/

section IndexedCraigInterpolation

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private lemma biSup_inf_le {ι : Type*} (G : Finset ι) (L₁ L₀ : L.Sublanguage)
    (Lᵢ : ι → L.Sublanguage) (h : ∀ j ∈ G, L₁ ⊓ Lᵢ j ≤ L₀) :
    L₁ ⊓ (⨆ j : ↥G, Lᵢ j.1) ≤ L₀ := by
  rw [Sublanguage.le_iff]
  refine ⟨fun k σ s fn hfn ↦ ?_, fun k σ R hR ↦ ?_⟩
  · obtain ⟨⟨j, hjG⟩, hfn_j⟩ := (Sublanguage.mem_iSup_functions_iff _).mp hfn.2
    exact (Sublanguage.le_iff.mp (h j hjG)).1 k σ s ⟨hfn.1, hfn_j⟩
  · obtain ⟨⟨j, hjG⟩, hR_j⟩ := (Sublanguage.mem_iSup_relations_iff _).mp hR.2
    exact (Sublanguage.le_iff.mp (h j hjG)).2 k σ ⟨hR.1, hR_j⟩

private lemma sortSupport_iSup_subset {ι : Type*} (Lᵢ : ι → L.Sublanguage)
    (Sᵢ : ι → Set S) (hSᵢ : ∀ i, (Lᵢ i).sortSupport ⊆ Sᵢ i) :
    (⨆ i, Lᵢ i).sortSupport ⊆ ⋃ i, Sᵢ i := by
  rw [Sublanguage.sortSupport_def, ← isSupportedOn_iff_sortSupport_subset]
  refine isSupportedOn_iff.mpr ⟨fun k σ r ⟨⟨fn, hfn⟩⟩ ↦ ?_, fun k σ ⟨⟨R, hR⟩⟩ i ↦ ?_⟩
  · obtain ⟨j, hfn_j⟩ := (Sublanguage.mem_iSup_functions_iff Lᵢ).mp hfn
    have hj_supp : (Lᵢ j).toLanguage.IsSupportedOn (Sᵢ j) :=
      isSupportedOn_iff_sortSupport_subset.mpr (by rw [← Sublanguage.sortSupport_def]; exact hSᵢ j)
    have hj := (isSupportedOn_iff.mp hj_supp).1 k σ r ⟨⟨fn, hfn_j⟩⟩
    exact ⟨mem_iUnion.mpr ⟨j, hj.1⟩, fun i ↦ mem_iUnion.mpr ⟨j, hj.2 i⟩⟩
  · obtain ⟨j, hR_j⟩ := (Sublanguage.mem_iSup_relations_iff Lᵢ).mp hR
    have hj_supp : (Lᵢ j).toLanguage.IsSupportedOn (Sᵢ j) :=
      isSupportedOn_iff_sortSupport_subset.mpr (by rw [← Sublanguage.sortSupport_def]; exact hSᵢ j)
    exact mem_iUnion.mpr ⟨j, (isSupportedOn_iff.mp hj_supp).2 k σ ⟨⟨R, hR_j⟩⟩ i⟩

private lemma realize_inclusion_reduct {L_small L_mid L_big : L.Sublanguage}
    (h₁ : L_small ≤ L_mid) (h₂ : L_mid ≤ L_big)
    (M : S → Type (max u v w)) [str : L_big.toLanguage.MSStructure M]
    (χ : L_small.toLanguage.MSSentence) :
    @MSSentence.Realize S L_mid.toLanguage M (Sublanguage.reduct h₂ str)
      ((Sublanguage.inclusion h₁).onSentence χ) ↔
    M ⊨ (Sublanguage.inclusion (h₁.trans h₂)).onSentence χ := by
  let _ : L_small.toLanguage.MSStructure M := Sublanguage.reduct (h₁.trans h₂) str
  have _ : (Sublanguage.inclusion (h₁.trans h₂)).IsExpansionOn M :=
    ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hmid : @MSSentence.Realize S L_mid.toLanguage M (Sublanguage.reduct h₂ str)
      ((Sublanguage.inclusion h₁).onSentence χ) ↔
      @MSSentence.Realize S L_small.toLanguage M (Sublanguage.reduct (h₁.trans h₂) str) χ := by
    let _ := Sublanguage.reduct h₂ str
    have _ : (Sublanguage.inclusion h₁).IsExpansionOn M := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Sublanguage.inclusion h₁).realize_onSentence χ
  exact hmid.trans ((Sublanguage.inclusion (h₁.trans h₂)).realize_onSentence χ).symm

/-- Binary head-separation step on `insert a G`: extracts an `S₀`-flat `L₀`-interpolant `θ_a`
entailed by `φ a` in `Lᵢ a` and refuted by every model of `{φ j | j ∈ G}` in `⨆ j : ↥G, Lᵢ j.1`. -/
private lemma exists_head_interpolant_of_insert_unsat {ι : Type*} [DecidableEq ι]
    {a g₀ : ι} {G : Finset ι} (haG : a ∉ G) (hg₀ : g₀ ∈ G)
    {L₀ : L.Sublanguage} {Lᵢ : ι → L.Sublanguage}
    {S₀ : Set S} {Sᵢ : ι → Set S}
    (hL₀_le : ∀ i ∈ insert a G, L₀ ≤ Lᵢ i)
    (hinter : ∀ i ∈ insert a G, ∀ j ∈ insert a G, i ≠ j → Lᵢ i ⊓ Lᵢ j ≤ L₀)
    (hSᵢ : ∀ i ∈ insert a G, (Lᵢ i).sortSupport ⊆ Sᵢ i)
    (hS_inter : ∀ i ∈ insert a G, ∀ j ∈ insert a G, i ≠ j → Sᵢ i ∩ Sᵢ j ⊆ S₀)
    {φ : ∀ i, (Lᵢ i).toLanguage.MSSentence}
    (hφ : ∀ i ∈ insert a G, (φ i).IsFlatFormula (Sᵢ i))
    (hunsat : ¬ MSTheory.IsSatisfiable
      ({χ : (⨆ j : ↥(insert a G), Lᵢ j.1).toLanguage.MSSentence |
        ∃ j : ↥(insert a G),
          (Sublanguage.inclusion (le_iSup (fun k : ↥(insert a G) ↦ Lᵢ k.1) j)).onSentence
            (φ j.1) = χ} : (⨆ j : ↥(insert a G), Lᵢ j.1).toLanguage.MSTheory)) :
    ∃ θ_a : L₀.toLanguage.MSSentence,
      θ_a.IsFlatFormula S₀ ∧
      (({φ a} : (Lᵢ a).toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion (hL₀_le a (Finset.mem_insert_self a G))).onSentence θ_a) ∧
      ∀ (M₂ : S → Type (max u v w)) [(⨆ j : ↥G, Lᵢ j.1).toLanguage.MSStructure M₂],
        (∀ j : ↥G, M₂ ⊨ (Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) j)).onSentence
          (φ j.1)) →
        ¬ M₂ ⊨ (Sublanguage.inclusion
          ((hL₀_le g₀ (Finset.mem_insert_of_mem hg₀)).trans
            (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨g₀, hg₀⟩))).onSentence θ_a := by
  classical
  have ha_mem : a ∈ insert a G := Finset.mem_insert_self a G
  have hG_mem : ∀ j ∈ G, j ∈ insert a G := fun j hj ↦ Finset.mem_insert_of_mem hj
  let L₁ := Lᵢ a
  let L₂ := ⨆ j : ↥G, Lᵢ j.1
  let S₁ := Sᵢ a
  let S₂ := ⋃ j : ↥G, Sᵢ j.1
  have hL₀_L₁ : L₀ ≤ L₁ := hL₀_le a ha_mem
  have hL₀_L₂ : L₀ ≤ L₂ := le_trans (hL₀_le g₀ (hG_mem g₀ hg₀))
    (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨g₀, hg₀⟩)
  have hL₁₂_eq : L₁ ⊓ L₂ = L₀ := le_antisymm
    (biSup_inf_le G L₁ L₀ Lᵢ fun j hjG ↦
      hinter a ha_mem j (hG_mem j hjG) (fun h ↦ haG (h ▸ hjG)))
    (le_inf hL₀_L₁ hL₀_L₂)
  have hS₁₂_sub : S₁ ∩ S₂ ⊆ S₀ := by
    rintro s ⟨hs₁, hs₂⟩
    rcases mem_iUnion.mp hs₂ with ⟨⟨j, hjG⟩, hs_j⟩
    exact hS_inter a ha_mem j (hG_mem j hjG) (fun h ↦ haG (h ▸ hjG)) ⟨hs₁, hs_j⟩
  have hS₂_supp : L₂.sortSupport ⊆ S₂ :=
    sortSupport_iSup_subset (fun j : ↥G ↦ Lᵢ j.1) (fun j : ↥G ↦ Sᵢ j.1)
      (fun j ↦ hSᵢ j.1 (hG_mem j.1 j.2))
  let ψ_G : L₂.toLanguage.MSSentence :=
    MSBoundedFormula.listInf (G.attach.toList.map fun j ↦
      (Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) j)).onSentence (φ j.1))
  have hψ_G_flat : ψ_G.IsFlatFormula S₂ := by
    refine MSBoundedFormula.IsFlatFormula.listInf fun χ hχ ↦ ?_
    rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩
    exact (((Sublanguage.inclusion _).isFlatFormula_onBoundedFormula_iff _).mpr
      (hφ j.1 (hG_mem j.1 j.2))).mono (subset_iUnion (fun k : ↥G ↦ Sᵢ k.1) j)
  have hins_le_sup : (⨆ j : ↥(insert a G), Lᵢ j.1) ≤ L₁ ⊔ L₂ := by
    refine iSup_le fun ⟨i, hi⟩ ↦ ?_
    rcases Finset.mem_insert.mp hi with rfl | hiG
    · exact le_sup_left
    · exact le_trans (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨i, hiG⟩) le_sup_right
  have hunsat₁₂ : ¬ MSTheory.IsSatisfiable
      ({(Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left).onSentence (φ a),
        (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right).onSentence ψ_G} :
        (L₁ ⊔ L₂).toLanguage.MSTheory) := by
    rintro ⟨M, strM, hM⟩
    let _ := strM
    apply hunsat
    refine ⟨M, Sublanguage.reduct hins_le_sup strM, ?_⟩
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rw [realize_inclusion_reduct _ hins_le_sup M (φ i)]
    rcases Finset.mem_insert.mp hi with rfl | hiG
    · exact hM _ (mem_insert _ _)
    · have hM₂ := hM _ (mem_insert_of_mem _ (mem_singleton _))
      let _ := Sublanguage.reduct (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right strM
      have _ : (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂)
          le_sup_right).IsExpansionOn M := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      have hψ_real := ((Sublanguage.inclusion le_sup_right).realize_onSentence ψ_G).mp hM₂
      change MSBoundedFormula.Realize ψ_G (fun _ ↦ Empty.elim) BVar.elimNil at hψ_real
      rw [MSBoundedFormula.realize_listInf] at hψ_real
      have hj_real := hψ_real _ (List.mem_map.mpr
        ⟨⟨i, hiG⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      exact (realize_inclusion_reduct (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨i, hiG⟩)
        le_sup_right M (φ i)).mp hj_real
  obtain ⟨θ_a', hθ_a'_flat, hφa_θ, hψG_neg⟩ :=
    Sublanguage.craig_interpolation_inconsistent (hSᵢ a ha_mem) hS₂_supp
      (hφ a ha_mem) hψ_G_flat hunsat₁₂
  let θ_a : L₀.toLanguage.MSSentence := (Sublanguage.inclusion hL₁₂_eq.le).onSentence θ_a'
  have hθ_a_flat : θ_a.IsFlatFormula S₀ :=
    (((Sublanguage.inclusion hL₁₂_eq.le).isFlatFormula_onBoundedFormula_iff _).mpr
      hθ_a'_flat).mono hS₁₂_sub
  refine ⟨θ_a, hθ_a_flat, ?_, fun M₂ str₂ hM₂_all hM₂_θa ↦ ?_⟩
  · have hcomp_a : (Sublanguage.inclusion hL₀_L₁).onSentence θ_a =
        (Sublanguage.inclusion inf_le_left).onSentence θ_a' := by
      change (Sublanguage.inclusion hL₀_L₁).onBoundedFormula
        ((Sublanguage.inclusion hL₁₂_eq.le).onBoundedFormula θ_a') = _
      rw [← LHom.comp_onBoundedFormula]; rfl
    rwa [hcomp_a]
  · have hM₂_ψG : M₂ ⊨ ψ_G := by
      change MSBoundedFormula.Realize ψ_G (fun _ ↦ Empty.elim) BVar.elimNil
      rw [MSBoundedFormula.realize_listInf]
      intro χ hχ; rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩; exact hM₂_all j
    have hM₂_negθ : M₂ ⊨ (Sublanguage.inclusion inf_le_right).onSentence (∼θ_a') :=
      MSTheory.modelsBoundedFormula_sentence_iff.mp hψG_neg M₂ fun χ hχ ↦ by
        rcases mem_singleton_iff.mp hχ with rfl; exact hM₂_ψG
    have hcomp_θ : (Sublanguage.inclusion hL₀_L₂).onSentence θ_a =
        (Sublanguage.inclusion inf_le_right).onSentence θ_a' := by
      change (Sublanguage.inclusion hL₀_L₂).onBoundedFormula
        ((Sublanguage.inclusion hL₁₂_eq.le).onBoundedFormula θ_a') = _
      rw [← LHom.comp_onBoundedFormula]; rfl
    rw [hcomp_θ] at hM₂_θa
    let _ := Sublanguage.reduct (L₁ := L₁ ⊓ L₂) (L₂ := L₂) inf_le_right str₂
    have _ : (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) (L₂ := L₂)
        inf_le_right).IsExpansionOn M₂ := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    rw [(Sublanguage.inclusion inf_le_right).realize_onSentence] at hM₂_θa hM₂_negθ
    exact hM₂_negθ hM₂_θa

private lemma craig_interpolation_insert_step {ι : Type*} [DecidableEq ι]
    {a g₀ : ι} {G : Finset ι} (haG : a ∉ G) (hg₀ : g₀ ∈ G)
    {L₀ : L.Sublanguage} {Lᵢ : ι → L.Sublanguage}
    {S₀ : Set S} {Sᵢ : ι → Set S}
    (hL₀_le : ∀ i ∈ insert a G, L₀ ≤ Lᵢ i)
    (hinter : ∀ i ∈ insert a G, ∀ j ∈ insert a G, i ≠ j → Lᵢ i ⊓ Lᵢ j ≤ L₀)
    (hSᵢ : ∀ i ∈ insert a G, (Lᵢ i).sortSupport ⊆ Sᵢ i)
    (hS₀_le : ∀ i ∈ insert a G, S₀ ⊆ Sᵢ i)
    (hS_inter : ∀ i ∈ insert a G, ∀ j ∈ insert a G, i ≠ j → Sᵢ i ∩ Sᵢ j ⊆ S₀)
    {φ : ∀ i, (Lᵢ i).toLanguage.MSSentence}
    (hφ : ∀ i ∈ insert a G, (φ i).IsFlatFormula (Sᵢ i))
    (hunsat : ¬ MSTheory.IsSatisfiable
      ({χ : (⨆ j : ↥(insert a G), Lᵢ j.1).toLanguage.MSSentence |
        ∃ j : ↥(insert a G),
          (Sublanguage.inclusion (le_iSup (fun k : ↥(insert a G) ↦ Lᵢ k.1) j)).onSentence
            (φ j.1) = χ} : (⨆ j : ↥(insert a G), Lᵢ j.1).toLanguage.MSTheory))
    (ih : ∀ {φ' : ∀ i, (Lᵢ i).toLanguage.MSSentence},
      (∀ j ∈ G, (φ' j).IsFlatFormula (Sᵢ j)) →
      ¬ MSTheory.IsSatisfiable
        ({χ : (⨆ j : ↥G, Lᵢ j.1).toLanguage.MSSentence |
          ∃ j : ↥G, (Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) j)).onSentence
            (φ' j.1) = χ} : (⨆ j : ↥G, Lᵢ j.1).toLanguage.MSTheory) →
      ∃ θ : ι → L₀.toLanguage.MSSentence,
        (∀ j ∈ G, (θ j).IsFlatFormula S₀) ∧
        (∀ (j : ι) (hj : j ∈ G), ({φ' j} : (Lᵢ j).toLanguage.MSTheory) ⊨ᵇ
          (Sublanguage.inclusion (hL₀_le j (Finset.mem_insert_of_mem hj))).onSentence (θ j)) ∧
        ¬ MSTheory.IsSatisfiable
          ({χ : L₀.toLanguage.MSSentence | ∃ j ∈ G, θ j = χ} : L₀.toLanguage.MSTheory)) :
    ∃ θ : ι → L₀.toLanguage.MSSentence,
      (∀ i ∈ insert a G, (θ i).IsFlatFormula S₀) ∧
      (∀ (i : ι) (hi : i ∈ insert a G), ({φ i} : (Lᵢ i).toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion (hL₀_le i hi)).onSentence (θ i)) ∧
      ¬ MSTheory.IsSatisfiable
        ({χ : L₀.toLanguage.MSSentence | ∃ i ∈ insert a G, θ i = χ} : L₀.toLanguage.MSTheory) := by
  classical
  have ha_mem : a ∈ insert a G := Finset.mem_insert_self a G
  have hG_mem : ∀ j ∈ G, j ∈ insert a G := fun j hj ↦ Finset.mem_insert_of_mem hj
  obtain ⟨θ_a, hθ_a_flat, hφa_θ, hG_refute⟩ :=
    exists_head_interpolant_of_insert_unsat haG hg₀ hL₀_le hinter hSᵢ hS_inter hφ hunsat
  let φ' : ∀ i, (Lᵢ i).toLanguage.MSSentence := fun i ↦
    if hi : i = g₀ then
      φ i ⊓ (Sublanguage.inclusion (hL₀_le i (hG_mem i (hi ▸ hg₀)))).onSentence θ_a
    else φ i
  have hφ'_flat : ∀ j ∈ G, (φ' j).IsFlatFormula (Sᵢ j) := fun j hjG ↦ by
    dsimp only [φ']; split_ifs with hj
    · exact (hφ j (hG_mem j hjG)).inf
        ((((Sublanguage.inclusion _).isFlatFormula_onBoundedFormula_iff _).mpr hθ_a_flat).mono
          (hS₀_le j (hG_mem j hjG)))
    · exact hφ j (hG_mem j hjG)
  have hunsat_G : ¬ MSTheory.IsSatisfiable
      ({χ : (⨆ j : ↥G, Lᵢ j.1).toLanguage.MSSentence |
        ∃ j : ↥G, (Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) j)).onSentence
          (φ' j.1) = χ} : (⨆ j : ↥G, Lᵢ j.1).toLanguage.MSTheory) := by
    rintro ⟨M₂, str₂, hM₂⟩
    let _ := str₂
    have hM₂_all : ∀ j : ↥G, M₂ ⊨
        (Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) j)).onSentence (φ j.1) := fun j ↦ by
      have hj_mem := hM₂ _ ⟨j, rfl⟩
      dsimp only [φ'] at hj_mem; split_ifs at hj_mem with hj_eq
      · let hom_j := Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) j)
        let _ := hom_j.reduct M₂
        have _ : hom_j.IsExpansionOn M₂ := LHom.isExpansionOn_reduct _ M₂
        have hj_inf := (hom_j.realize_onSentence _).mp hj_mem
        change MSBoundedFormula.Realize (φ j.1 ⊓ _) (fun _ ↦ Empty.elim) BVar.elimNil at hj_inf
        rw [MSBoundedFormula.realize_inf] at hj_inf
        exact (hom_j.realize_onSentence (φ j.1)).mpr hj_inf.1
      · exact hj_mem
    have hg₀_real := hM₂ _ ⟨⟨g₀, hg₀⟩, rfl⟩
    dsimp only [φ'] at hg₀_real; rw [dite_eq_left_of_eq_true (eq_true rfl)] at hg₀_real
    let hom_g₀ := Sublanguage.inclusion (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨g₀, hg₀⟩)
    have hg₀_θa : @MSSentence.Realize S (Lᵢ g₀).toLanguage M₂
        (Sublanguage.reduct (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨g₀, hg₀⟩) str₂)
        ((Sublanguage.inclusion (hL₀_le g₀ (hG_mem g₀ hg₀))).onSentence θ_a) := by
      let _ := hom_g₀.reduct M₂
      have _ : hom_g₀.IsExpansionOn M₂ := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      have hg₀_inf := (hom_g₀.realize_onSentence _).mp hg₀_real
      change MSBoundedFormula.Realize (_ ⊓ _) (fun _ ↦ Empty.elim) BVar.elimNil at hg₀_inf
      rw [MSBoundedFormula.realize_inf] at hg₀_inf
      exact hg₀_inf.2
    exact hG_refute M₂ hM₂_all ((realize_inclusion_reduct (hL₀_le g₀ (hG_mem g₀ hg₀))
      (le_iSup (fun k : ↥G ↦ Lᵢ k.1) ⟨g₀, hg₀⟩) M₂ θ_a).mp hg₀_θa)
  obtain ⟨θ_G, hθ_G_flat, hθ_G_ent, hθ_G_unsat⟩ := ih hφ'_flat hunsat_G
  let θ : ι → L₀.toLanguage.MSSentence := fun i ↦
    if i = a then θ_a else if i = g₀ then θ_a.imp (θ_G g₀) else θ_G i
  refine ⟨θ, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · dsimp only [θ]
    rcases Finset.mem_insert.mp hi with rfl | hiG
    · simp [hθ_a_flat]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' : i = a ↦ haG (h' ▸ hiG))]
      split_ifs with hig₀
      · exact hθ_a_flat.imp (hθ_G_flat g₀ hg₀)
      · exact hθ_G_flat i hiG
  · dsimp only [θ]
    rcases Finset.mem_insert.mp hi with rfl | hiG
    · simp only [↓reduceIte]; exact hφa_θ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' : i = a ↦ haG (h' ▸ hiG))]
      by_cases hig₀ : i = g₀
      · subst hig₀; simp only [↓reduceIte]
        rw [MSTheory.modelsBoundedFormula_sentence_iff]
        intro M_g str_g hM_g
        let _ := (Sublanguage.inclusion (hL₀_le i hi)).reduct M_g
        have _ : (Sublanguage.inclusion (hL₀_le i hi)).IsExpansionOn M_g :=
          LHom.isExpansionOn_reduct _ M_g
        rw [(Sublanguage.inclusion (hL₀_le i hi)).realize_onSentence]
        intro hθa_Mg
        have hφ'_Mg : M_g ⊨ φ' i := by
          dsimp only [φ']; rw [dite_eq_left_of_eq_true (eq_true rfl)]
          change MSBoundedFormula.Realize (_ ⊓ _) (fun _ ↦ Empty.elim) BVar.elimNil
          rw [MSBoundedFormula.realize_inf]
          exact ⟨hM_g _ (mem_singleton _),
            ((Sublanguage.inclusion _).realize_onSentence θ_a).mpr hθa_Mg⟩
        exact ((Sublanguage.inclusion _).realize_onSentence (θ_G i)).mp
          (MSTheory.modelsBoundedFormula_sentence_iff.mp (hθ_G_ent i hiG) M_g fun χ hχ ↦ by
            rcases mem_singleton_iff.mp hχ with rfl; exact hφ'_Mg)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hig₀]
        have hent_i := hθ_G_ent i hiG
        have hφ'_eq : φ' i = φ i := dite_eq_right_of_eq_false (eq_false hig₀)
        rwa [hφ'_eq] at hent_i
  · rintro ⟨M₀, str₀, hM₀⟩
    apply hθ_G_unsat
    refine ⟨M₀, str₀, ?_⟩
    rintro _ ⟨j, hjG, rfl⟩
    let _ := str₀
    have hja : j ≠ a := fun h ↦ haG (h ▸ hjG)
    by_cases hjg₀ : j = g₀
    · subst hjg₀
      have h_a : M₀ ⊨ θ a := hM₀ _ ⟨a, ha_mem, rfl⟩
      have h_g : M₀ ⊨ θ j := hM₀ _ ⟨j, hG_mem j hjG, rfl⟩
      dsimp only [θ] at h_a h_g; simp only [↓reduceIte] at h_a
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hja,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h_g
      exact h_g h_a
    · have h_j : M₀ ⊨ θ j := hM₀ _ ⟨j, hG_mem j hjG, rfl⟩
      dsimp only [θ] at h_j
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hja,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjg₀] at h_j

/-- **Finite-Family Multi-Sorted Craig Interpolation Theorem**: let `F : Finset ι` be a finite
index set, `Lᵢ : ι → L.Sublanguage` a family of sublanguages with `L₀ ≤ Lᵢ i` and pairwise
intersection `Lᵢ i ⊓ Lᵢ j ≤ L₀` for distinct `i, j ∈ F`, and `Sᵢ : ι → Set S` sort supports with
`(Lᵢ i).sortSupport ⊆ Sᵢ i`, `S₀ ⊆ Sᵢ i`, and `Sᵢ i ∩ Sᵢ j ⊆ S₀` for distinct `i, j ∈ F`. If the
family of `Sᵢ i`-flat sentences `φ i : (Lᵢ i).toLanguage.MSSentence` (`i ∈ F`) is jointly
unsatisfiable in `(⨆ j : ↥F, Lᵢ j.1).toLanguage`, then there exist `S₀`-flat sentences
`θ : ι → L₀.toLanguage.MSSentence` such that `φ i` entails `θ i` in `Lᵢ i` for each `i ∈ F`, and
`{θ i | i ∈ F}` is unsatisfiable in `L₀.toLanguage`. -/
public theorem Sublanguage.craig_interpolation_finset {ι : Type*}
    (F : Finset ι) {L₀ : L.Sublanguage} {Lᵢ : ι → L.Sublanguage}
    {S₀ : Set S} {Sᵢ : ι → Set S}
    (hL₀_le : ∀ i ∈ F, L₀ ≤ Lᵢ i)
    (hinter : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Lᵢ i ⊓ Lᵢ j ≤ L₀)
    (hSᵢ : ∀ i ∈ F, (Lᵢ i).sortSupport ⊆ Sᵢ i)
    (hS₀_le : ∀ i ∈ F, S₀ ⊆ Sᵢ i)
    (hS_inter : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Sᵢ i ∩ Sᵢ j ⊆ S₀)
    {φ : ∀ i, (Lᵢ i).toLanguage.MSSentence}
    (hφ : ∀ i ∈ F, (φ i).IsFlatFormula (Sᵢ i))
    (hunsat : ¬ MSTheory.IsSatisfiable
      ({χ : (⨆ j : ↥F, Lᵢ j.1).toLanguage.MSSentence |
        ∃ j : ↥F, (Sublanguage.inclusion (le_iSup (fun k : ↥F ↦ Lᵢ k.1) j)).onSentence
          (φ j.1) = χ} : (⨆ j : ↥F, Lᵢ j.1).toLanguage.MSTheory)) :
    ∃ θ : ι → L₀.toLanguage.MSSentence,
      (∀ i ∈ F, (θ i).IsFlatFormula S₀) ∧
      (∀ (i : ι) (hi : i ∈ F), ({φ i} : (Lᵢ i).toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion (hL₀_le i hi)).onSentence (θ i)) ∧
      ¬ MSTheory.IsSatisfiable
        ({χ : L₀.toLanguage.MSSentence | ∃ i ∈ F, θ i = χ} : L₀.toLanguage.MSTheory) := by
  classical
  revert φ
  induction F using Finset.induction with
  | empty =>
    intro φ _ hunsat
    exfalso
    apply hunsat
    refine ⟨fun _ ↦ PUnit, { funMap := fun _ _ ↦ PUnit.unit, relMap := fun _ ↦ ∅ }, ?_⟩
    rintro _ ⟨j, _⟩
    exact absurd j.2 (Finset.notMem_empty _)
  | @insert a G haG ih =>
    intro φ hφ hunsat
    by_cases hG_emp : G = ∅
    · subst hG_emp
      refine ⟨fun _ ↦ ⊥, fun _ _ ↦ .falsum, fun i hi ↦ ?_, ?_⟩
      · have hia : i = a := Finset.mem_singleton.mp hi
        subst hia
        rw [MSTheory.modelsBoundedFormula_sentence_iff]
        intro M strM hM
        exfalso
        apply hunsat
        have hsup_le : (⨆ j : ↥(insert i (∅ : Finset ι)), Lᵢ j.1) ≤ Lᵢ i :=
          iSup_le fun ⟨j, hj⟩ ↦ by
            rcases Finset.mem_singleton.mp hj with rfl
            exact le_rfl
        refine ⟨M, Sublanguage.reduct hsup_le strM, ?_⟩
        rintro _ ⟨j, rfl⟩
        let _ := strM
        rw [realize_inclusion_reduct _ hsup_le M (φ j.1)]
        rcases j with ⟨j, hj⟩
        rcases Finset.mem_singleton.mp hj with rfl
        have hid : (Sublanguage.inclusion ((le_iSup (fun k : ↥(insert j (∅ : Finset ι)) ↦ Lᵢ k.1)
            ⟨j, hj⟩).trans hsup_le)).onSentence (φ j) = φ j :=
          LHom.id_onBoundedFormula (L := (Lᵢ j).toLanguage) (φ j)
        rw [hid]
        exact hM _ (mem_singleton _)
      · rintro ⟨M₀, str₀, hM₀⟩
        exact hM₀ ⊥ ⟨a, Finset.mem_singleton_self a, rfl⟩
    · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hG_emp
      exact craig_interpolation_insert_step haG hg₀ hL₀_le hinter hSᵢ hS₀_le hS_inter hφ hunsat
        (ih (fun j hj ↦ hL₀_le j (Finset.mem_insert_of_mem hj))
          (fun i hi j hj ↦ hinter i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hSᵢ j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hS₀_le j (Finset.mem_insert_of_mem hj))
          (fun i hi j hj ↦ hS_inter i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj)))

private def sortNonemptySent (L' : MSLanguage.{u, v, w} S) (r : S) : L'.MSSentence :=
  (MSBoundedFormula.equal (.var (Sum.inr .zero)) (.var (Sum.inr .zero)) :
    L'.MSBoundedFormula (fun _ ↦ Empty) [r]).ex r

private lemma realize_sortNonemptySent_iff (L' : MSLanguage.{u, v, w} S)
    {M : S → Type (max u v w)} [L'.MSStructure M] (r : S) :
    M ⊨ sortNonemptySent L' r ↔ Nonempty (M r) := by
  change MSBoundedFormula.Realize (MSBoundedFormula.ex r _) (fun _ ↦ Empty.elim) BVar.elimNil ↔ _
  rw [MSBoundedFormula.realize_ex]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, rfl⟩⟩

private def funInhAx (L' : MSLanguage.{u, v, w} S) {k : ℕ} (σ : Fin k → S) (s : S) :
    L'.MSSentence :=
  (MSBoundedFormula.listInf ((List.finRange k).map fun a ↦ sortNonemptySent L' (σ a))).imp
    (sortNonemptySent L' s)

private lemma realize_funInhAx_iff (L' : MSLanguage.{u, v, w} S)
    {M : S → Type (max u v w)} [L'.MSStructure M] {k : ℕ} (σ : Fin k → S) (s : S) :
    M ⊨ funInhAx L' σ s ↔ ((∀ a : Fin k, Nonempty (M (σ a))) → Nonempty (M s)) := by
  change (MSBoundedFormula.Realize (MSBoundedFormula.listInf _) (fun _ ↦ Empty.elim) BVar.elimNil →
      M ⊨ sortNonemptySent L' s) ↔ _
  rw [MSBoundedFormula.realize_listInf, realize_sortNonemptySent_iff L' s]
  refine imp_congr ⟨fun h a ↦ ?_, fun h χ hχ ↦ ?_⟩ Iff.rfl
  · exact (realize_sortNonemptySent_iff L' (σ a)).mp
      (h _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
  · rcases List.mem_map.mp hχ with ⟨a, _, rfl⟩
    exact (realize_sortNonemptySent_iff L' (σ a)).mpr (h a)

/-- Expanding a model `M` of `G_F₀ ∪ Ax_inh` from a finite sublanguage join `L_F₀` to the full
supremum `⨆ i, Lᵢ i` by using `funInhAx` to interpret outside function symbols. -/
private lemma isSatisfiable_of_funInhAx_model {ι : Type*} [DecidableEq ι]
    {Lᵢ : ι → L.Sublanguage}
    {G₀ : Finset (⨆ i, Lᵢ i).toLanguage.MSSentence}
    (idx : ↥G₀ → ι)
    (sent : ∀ χ : ↥G₀, (Lᵢ (idx χ)).toLanguage.MSSentence)
    (hsent_eq : ∀ χ : ↥G₀,
      (Sublanguage.inclusion (le_iSup Lᵢ (idx χ))).onSentence (sent χ) = χ.1)
    (hG₀_unsat : ¬ MSTheory.IsSatisfiable (G₀ : (⨆ i, Lᵢ i).toLanguage.MSTheory)) :
    let F₀ : Finset ι := G₀.attach.image idx
    let L_F₀ := ⨆ j : ↥F₀, Lᵢ j.1
    let sent_F₀ : ↥G₀ → L_F₀.toLanguage.MSSentence := fun χ ↦
      (Sublanguage.inclusion (le_iSup (fun j : ↥F₀ ↦ Lᵢ j.1)
        ⟨idx χ, Finset.mem_image_of_mem idx (Finset.mem_attach _ χ)⟩)).onSentence (sent χ)
    ¬ MSTheory.IsSatisfiable
      (range sent_F₀ ∪
        { α | ∃ (m : ι) (k : ℕ) (σ : Fin k → S) (s : S),
            Nonempty ((Lᵢ m).toLanguage.Functions k σ s) ∧
              funInhAx L_F₀.toLanguage σ s = α }) := by
  classical
  let L_sup := ⨆ i, Lᵢ i
  intro F₀ L_F₀ sent_F₀ ⟨M, strF₀, hM⟩
  have hF₀_le_sup : L_F₀ ≤ L_sup := iSup_le fun j ↦ le_iSup Lᵢ j.1
  apply hG₀_unsat
  have hinh_M : ∀ {k : ℕ} {σ : Fin k → S} {s : S}
      (fn : L_sup.toLanguage.Functions k σ s) (xs : ∀ a, M (σ a)), Nonempty (M s) := by
    intro k σ s fn xs
    obtain ⟨m, hfn_m⟩ := (Sublanguage.mem_iSup_functions_iff Lᵢ).mp fn.2
    let _ := strF₀
    have hax : M ⊨ funInhAx L_F₀.toLanguage σ s :=
      hM _ (Or.inr ⟨m, k, σ, s, ⟨⟨fn.1, hfn_m⟩⟩, rfl⟩)
    exact (realize_funInhAx_iff L_F₀.toLanguage σ s).mp hax fun a ↦ ⟨xs a⟩
  let strSup : L_sup.toLanguage.MSStructure M :=
    { funMap := fun {k σ s} fn xs ↦
        if h₀ : fn.1 ∈ L_F₀.functions k σ s then strF₀.funMap ⟨fn.1, h₀⟩ xs
        else Classical.choice (hinh_M fn xs)
      relMap := fun {k σ} R ↦
        if h₀ : R.1 ∈ L_F₀.relations k σ then strF₀.relMap ⟨R.1, h₀⟩ else ∅ }
  have _ : @LHom.IsExpansionOn S L_F₀.toLanguage L_sup.toLanguage
      (Sublanguage.inclusion hF₀_le_sup) M strF₀ strSup :=
    @LHom.IsExpansionOn.mk S L_F₀.toLanguage L_sup.toLanguage
      (Sublanguage.inclusion hF₀_le_sup) M strF₀ strSup
      (fun ⟨_, hf₀⟩ _ ↦ dite_eq_left_of_eq_true (eq_true hf₀))
      (fun ⟨_, hr₀⟩ ↦ dite_eq_left_of_eq_true (eq_true hr₀))
  refine ⟨M, strSup, fun χ₀ hχ₀ ↦ ?_⟩
  let _ := strF₀; let _ := strSup
  have hχ₀_eq : (Sublanguage.inclusion (le_iSup Lᵢ (idx ⟨χ₀, hχ₀⟩))).onSentence
      (sent ⟨χ₀, hχ₀⟩) = χ₀ := hsent_eq ⟨χ₀, hχ₀⟩
  rw [← hχ₀_eq]
  have hcomp : (Sublanguage.inclusion (le_iSup Lᵢ (idx ⟨χ₀, hχ₀⟩))).onSentence (sent ⟨χ₀, hχ₀⟩) =
      (Sublanguage.inclusion hF₀_le_sup).onSentence (sent_F₀ ⟨χ₀, hχ₀⟩) := by
    change _ = (Sublanguage.inclusion hF₀_le_sup).onBoundedFormula
      ((Sublanguage.inclusion _).onBoundedFormula _)
    rw [← LHom.comp_onBoundedFormula]; rfl
  rw [hcomp, (Sublanguage.inclusion hF₀_le_sup).realize_onSentence]
  exact hM _ (Or.inl ⟨⟨χ₀, hχ₀⟩, rfl⟩)

/-- **Indexed-Family Multi-Sorted Craig Interpolation Theorem**: let `Lᵢ : ι → L.Sublanguage` be an
arbitrary indexed family of sublanguages containing `L₀` (`∀ i, L₀ ≤ Lᵢ i`) with pairwise
intersection contained in `L₀` (`∀ i j, i ≠ j → Lᵢ i ⊓ Lᵢ j ≤ L₀`), and `Sᵢ : ι → Set S` sort
supports with `(Lᵢ i).sortSupport ⊆ Sᵢ i`, `S₀ ⊆ Sᵢ i`, and `Sᵢ i ∩ Sᵢ j ⊆ S₀` for `i ≠ j`. Let
`Tᵢ : ∀ i, (Lᵢ i).toLanguage.MSTheory` be `Sᵢ i`-flat theories whose union in `(⨆ i, Lᵢ i)` is
unsatisfiable. Then there exist a finite index set `F : Finset ι` and `S₀`-flat sentences
`θ : ι → L₀.toLanguage.MSSentence` such that `Tᵢ i ⊨ᵇ (inclusion (hL₀_le i)).onSentence (θ i)` for
every `i ∈ F`, and `{θ i | i ∈ F}` is unsatisfiable in `L₀.toLanguage`. -/
public theorem Sublanguage.craig_interpolation_iSup {ι : Type*}
    {L₀ : L.Sublanguage} {Lᵢ : ι → L.Sublanguage}
    {S₀ : Set S} {Sᵢ : ι → Set S}
    (hL₀_le : ∀ i, L₀ ≤ Lᵢ i)
    (hinter : ∀ i j, i ≠ j → Lᵢ i ⊓ Lᵢ j ≤ L₀)
    (hSᵢ : ∀ i, (Lᵢ i).sortSupport ⊆ Sᵢ i)
    (hS₀_le : ∀ i, S₀ ⊆ Sᵢ i)
    (hS_inter : ∀ i j, i ≠ j → Sᵢ i ∩ Sᵢ j ⊆ S₀)
    {Tᵢ : ∀ i, (Lᵢ i).toLanguage.MSTheory}
    (hTᵢ_flat : ∀ i, ∀ φ ∈ Tᵢ i, φ.IsFlatFormula (Sᵢ i))
    (hunsat : ¬ MSTheory.IsSatisfiable
      (⋃ i, (Sublanguage.inclusion (le_iSup Lᵢ i)).onTheory (Tᵢ i))) :
    ∃ (F : Finset ι) (θ : ι → L₀.toLanguage.MSSentence),
      (∀ i ∈ F, (θ i).IsFlatFormula S₀) ∧
      (∀ i ∈ F, Tᵢ i ⊨ᵇ (Sublanguage.inclusion (hL₀_le i)).onSentence (θ i)) ∧
      ¬ MSTheory.IsSatisfiable
        ({χ : L₀.toLanguage.MSSentence | ∃ i ∈ F, θ i = χ} : L₀.toLanguage.MSTheory) := by
  classical
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable, MSTheory.isFinitelySatisfiable_iff]
    at hunsat
  push Not at hunsat
  obtain ⟨G₀, hG₀_sub, hG₀_unsat⟩ := hunsat
  have hmem : ∀ χ : ↥G₀, ∃ i : ι, ∃ ψ ∈ Tᵢ i,
      (Sublanguage.inclusion (le_iSup Lᵢ i)).onSentence ψ = χ.1 := fun χ ↦ by
    rcases mem_iUnion.mp (hG₀_sub χ.2) with ⟨i, ψ, hψ, h_eq⟩; exact ⟨i, ψ, hψ, h_eq⟩
  choose idx sent hsent_in hsent_eq using hmem
  let F₀ : Finset ι := G₀.attach.image idx
  let L_F₀ := ⨆ j : ↥F₀, Lᵢ j.1
  let sent_F₀ (χ : ↥G₀) : L_F₀.toLanguage.MSSentence :=
    (Sublanguage.inclusion (le_iSup (fun j : ↥F₀ ↦ Lᵢ j.1)
      ⟨idx χ, Finset.mem_image_of_mem idx (Finset.mem_attach _ χ)⟩)).onSentence (sent χ)
  let Ax_inh : L_F₀.toLanguage.MSTheory :=
    { α | ∃ (m : ι) (k : ℕ) (σ : Fin k → S) (s : S),
        Nonempty ((Lᵢ m).toLanguage.Functions k σ s) ∧ funInhAx L_F₀.toLanguage σ s = α }
  have hGAx_unsat : ¬ MSTheory.IsSatisfiable (range sent_F₀ ∪ Ax_inh) :=
    isSatisfiable_of_funInhAx_model idx sent hsent_eq hG₀_unsat
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable, MSTheory.isFinitelySatisfiable_iff]
    at hGAx_unsat
  push Not at hGAx_unsat
  obtain ⟨H₀, hH₀_sub, hH₀_unsat⟩ := hGAx_unsat
  let H_ax : Finset L_F₀.toLanguage.MSSentence := H₀.filter fun α ↦ α ∈ Ax_inh
  choose m_ax _ _ _ hfn_ax hax_eq using fun α : ↥H_ax ↦ (Finset.mem_filter.mp α.2).2
  let F : Finset ι := F₀ ∪ H_ax.attach.image m_ax
  have hF₀_sub_F : F₀ ⊆ F := Finset.subset_union_left
  let L_F := ⨆ j : ↥F, Lᵢ j.1
  have hLF₀_le_LF : L_F₀ ≤ L_F :=
    iSup_le fun j ↦ le_iSup (fun k : ↥F ↦ Lᵢ k.1) ⟨j.1, hF₀_sub_F j.2⟩
  let φ (i : ι) : (Lᵢ i).toLanguage.MSSentence :=
    MSBoundedFormula.listInf ((G₀.attach.toList.filterMap fun χ ↦
      if h : idx χ = i then some (h ▸ sent χ) else none))
  have hφ_flat : ∀ i ∈ F, (φ i).IsFlatFormula (Sᵢ i) := fun i _ ↦
    MSBoundedFormula.IsFlatFormula.listInf fun ψ hψ ↦ by
      rcases List.mem_filterMap.mp hψ with ⟨χ, _, hopt⟩
      split_ifs at hopt with h_eq; subst h_eq; injection hopt with h_psi
      exact h_psi ▸ hTᵢ_flat (idx χ) (sent χ) (hsent_in χ)
  have hTᵢ_ent_φ : ∀ i, Tᵢ i ⊨ᵇ φ i := fun i ↦ by
    rw [MSTheory.modelsBoundedFormula_sentence_iff]
    intro M strM hM
    change MSBoundedFormula.Realize (φ i) (fun _ ↦ Empty.elim) BVar.elimNil
    rw [MSBoundedFormula.realize_listInf]
    intro ψ hψ
    rcases List.mem_filterMap.mp hψ with ⟨χ, _, hopt⟩
    split_ifs at hopt with h_eq; subst h_eq; injection hopt with h_psi
    exact h_psi ▸ hM _ (hsent_in χ)
  have hunsat_F : ¬ MSTheory.IsSatisfiable
      ({χ : L_F.toLanguage.MSSentence |
        ∃ j : ↥F, (Sublanguage.inclusion (le_iSup (fun k : ↥F ↦ Lᵢ k.1) j)).onSentence
          (φ j.1) = χ} : L_F.toLanguage.MSTheory) := by
    rintro ⟨M, strF, hMF⟩
    apply hH₀_unsat
    refine ⟨M, Sublanguage.reduct hLF₀_le_LF strF, fun β hβ ↦ ?_⟩
    rcases hH₀_sub hβ with ⟨χ, rfl⟩ | hβ_ax
    · have hiF₀ : idx χ ∈ F₀ := Finset.mem_image_of_mem idx (Finset.mem_attach _ χ)
      have hiF : idx χ ∈ F := hF₀_sub_F hiF₀
      let _ := strF
      have hM_φi := hMF _ ⟨⟨idx χ, hiF⟩, rfl⟩
      let _ := Sublanguage.reduct (le_iSup (fun k : ↥F ↦ Lᵢ k.1) ⟨idx χ, hiF⟩) strF
      have _ : (Sublanguage.inclusion
          (le_iSup (fun k : ↥F ↦ Lᵢ k.1) ⟨idx χ, hiF⟩)).IsExpansionOn M :=
        ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      have h_φi_red := ((Sublanguage.inclusion _).realize_onSentence (φ (idx χ))).mp hM_φi
      change MSBoundedFormula.Realize (φ (idx χ)) (fun _ ↦ Empty.elim) BVar.elimNil at h_φi_red
      rw [MSBoundedFormula.realize_listInf] at h_φi_red
      have h_sent_red := h_φi_red (sent χ) (List.mem_filterMap.mpr
        ⟨χ, Finset.mem_toList.mpr (Finset.mem_attach _ χ), dite_eq_left_of_eq_true (eq_true rfl)⟩)
      exact (realize_inclusion_reduct
        (le_iSup (fun j : ↥F₀ ↦ Lᵢ j.1) ⟨idx χ, hiF₀⟩) hLF₀_le_LF M (sent χ)).mpr
        (((Sublanguage.inclusion (le_iSup (fun k : ↥F ↦ Lᵢ k.1) ⟨idx χ, hiF⟩)).realize_onSentence
          (sent χ)).mpr h_sent_red)
    · let α : ↥H_ax := ⟨β, Finset.mem_filter.mpr ⟨hβ, hβ_ax⟩⟩
      have hmF : m_ax α ∈ F := Finset.mem_union_right _
        (Finset.mem_image_of_mem m_ax (Finset.mem_attach _ α))
      obtain ⟨fn_m⟩ := hfn_ax α
      let fn_F :=
        (Sublanguage.inclusion (le_iSup (fun k : ↥F ↦ Lᵢ k.1) ⟨m_ax α, hmF⟩)).onFunction fn_m
      let _ := Sublanguage.reduct hLF₀_le_LF strF
      have hβ_eq : funInhAx L_F₀.toLanguage _ _ = β := hax_eq α
      rw [← hβ_eq, realize_funInhAx_iff L_F₀.toLanguage]
      exact fun hargs ↦ ⟨strF.funMap fn_F fun a ↦ Classical.choice (hargs a)⟩
  obtain ⟨θ, hθ_flat, hθ_ent, hθ_unsat⟩ := Sublanguage.craig_interpolation_finset F
    (fun i _ ↦ hL₀_le i) (fun i _ j _ ↦ hinter i j) (fun i _ ↦ hSᵢ i)
    (fun i _ ↦ hS₀_le i) (fun i _ j _ ↦ hS_inter i j) hφ_flat hunsat_F
  refine ⟨F, θ, hθ_flat, fun i hiF ↦ ?_, hθ_unsat⟩
  rw [MSTheory.modelsBoundedFormula_sentence_iff]
  intro M strM hM
  have hM_φ := MSTheory.modelsBoundedFormula_sentence_iff.mp (hTᵢ_ent_φ i) M hM
  exact MSTheory.modelsBoundedFormula_sentence_iff.mp (hθ_ent i hiF) M fun χ hχ ↦ by
    rcases mem_singleton_iff.mp hχ with rfl; exact hM_φ

/-- **Indexed-Family Multi-Sorted Joint Consistency Theorem**: let `Lᵢ : ι → L.Sublanguage` satisfy
`L₀ ≤ Lᵢ i` and `Lᵢ i ⊓ Lᵢ j ≤ L₀` for `i ≠ j`, and let `Sᵢ : ι → Set S` satisfy
`(Lᵢ i).sortSupport ⊆ Sᵢ i`, `S₀ ⊆ Sᵢ i`, and `Sᵢ i ∩ Sᵢ j ⊆ S₀` for `i ≠ j`. Let
`Tᵢ : ∀ i, (Lᵢ i).toLanguage.MSTheory` be `Sᵢ i`-flat theories, and assume there is a common
`L₀.toLanguage`-structure `M₀` such that each `Tᵢ i` admits a model whose `L₀`-reduct is
`S₀`-flat elementarily equivalent to `M₀`. Then `⋃ i, (inclusion (le_iSup Lᵢ i)).onTheory (Tᵢ i)`
is satisfiable in `(⨆ i, Lᵢ i)`. -/
public theorem Sublanguage.consistent_iUnion_completeTypes {ι : Type*}
    {L₀ : L.Sublanguage} {Lᵢ : ι → L.Sublanguage}
    {S₀ : Set S} {Sᵢ : ι → Set S}
    (hL₀_le : ∀ i, L₀ ≤ Lᵢ i)
    (hinter : ∀ i j, i ≠ j → Lᵢ i ⊓ Lᵢ j ≤ L₀)
    (hSᵢ : ∀ i, (Lᵢ i).sortSupport ⊆ Sᵢ i)
    (hS₀_le : ∀ i, S₀ ⊆ Sᵢ i)
    (hS_inter : ∀ i j, i ≠ j → Sᵢ i ∩ Sᵢ j ⊆ S₀)
    {Tᵢ : ∀ i, (Lᵢ i).toLanguage.MSTheory}
    (hTᵢ_flat : ∀ i, ∀ φ ∈ Tᵢ i, φ.IsFlatFormula (Sᵢ i))
    (M₀ : S → Type (max u v w)) [str₀ : L₀.toLanguage.MSStructure M₀]
    (hcompat : ∀ i, ∃ (Mᵢ : S → Type (max u v w)) (strᵢ : (Lᵢ i).toLanguage.MSStructure Mᵢ),
      @MSTheory.Models S (Lᵢ i).toLanguage Mᵢ strᵢ (Tᵢ i) ∧
      @FlatEquivalent S L₀.toLanguage S₀ Mᵢ M₀
        (@LHom.reduct S _ _ (Sublanguage.inclusion (hL₀_le i)) Mᵢ strᵢ) str₀) :
    MSTheory.IsSatisfiable
      (⋃ i, (Sublanguage.inclusion (le_iSup Lᵢ i)).onTheory (Tᵢ i)) := by
  by_contra hunsat
  obtain ⟨F, θ, hθ_flat, hθ_ent, hθ_unsat⟩ := Sublanguage.craig_interpolation_iSup
    hL₀_le hinter hSᵢ hS₀_le hS_inter hTᵢ_flat hunsat
  apply hθ_unsat
  refine ⟨M₀, str₀, ?_⟩
  rintro _ ⟨i, hiF, rfl⟩
  obtain ⟨Mᵢ, strᵢ, hMᵢ_T, heqᵢ⟩ := hcompat i
  let _ := strᵢ
  have hMᵢ_θ : Mᵢ ⊨ (Sublanguage.inclusion (hL₀_le i)).onSentence (θ i) :=
    MSTheory.modelsBoundedFormula_sentence_iff.mp (hθ_ent i hiF) Mᵢ hMᵢ_T
  let redᵢ₀ := @LHom.reduct S _ _ (Sublanguage.inclusion (hL₀_le i)) Mᵢ strᵢ
  let _ := redᵢ₀
  have _ : (Sublanguage.inclusion (hL₀_le i)).IsExpansionOn Mᵢ := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  exact ((@flatEquivalent_iff S L₀.toLanguage S₀ Mᵢ M₀ redᵢ₀ str₀).mp heqᵢ
    (θ i) (hθ_flat i hiF)).mp
    (((Sublanguage.inclusion (hL₀_le i)).realize_onSentence (θ i)).mp hMᵢ_θ)

end FirstOrder.MSLanguage

end IndexedCraigInterpolation
