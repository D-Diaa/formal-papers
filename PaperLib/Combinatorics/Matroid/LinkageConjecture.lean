/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Linkage

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# McGuinness's Skew Circuit Circumference Conjecture and Sharpness Witnesses

This module formalizes Sean McGuinness's open Skew Circuit Circumference Conjecture as a
canonical proposition under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
proves its universe-polymorphic equivalence across arbitrary ambient universes `Type u`,
establishes the unconditional `k = 0` case (`α = 0`), and provides concrete finite sharpness and
contraction witnesses on `U_{2,3} ⊕ U_{2,3}` and `U_{2,3}`.

## Main definitions

- `PaperLib.Matroid.SkewCircuitCircumferenceConjecture`: Sean McGuinness's open conjecture
  asserting that for every `k : ℕ` there is a linkage threshold `α : ℕ` such that every pair of
  skew `α`-linked circuits `C₁, C₂` in a finite matroid `M` satisfies
  `C₁.ncard + C₂.ncard + k ≤ 2 * circumference M`.

## Main results

- `PaperLib.Matroid.skewCircuitCircumferenceConjecture_def`: definitional unfolding of
  `SkewCircuitCircumferenceConjecture`.
- `PaperLib.Matroid.skewCircuitCircumferenceConjecture_iff_univ`: equivalence between
  `SkewCircuitCircumferenceConjecture` (quantified over `V : Type`) and its universe-polymorphic
  lifting over `V : Type u`.
- `PaperLib.Matroid.isCircuit_ncard_add_ncard_le_two_mul_circumference`: unconditional bound
  `C₁.ncard + C₂.ncard ≤ 2 * circumference M` for any two circuits of a finite matroid.
- `PaperLib.Matroid.skewCircuitCircumferenceConjecture_zero`: unconditional `k = 0` case of the
  conjecture with `α = 0`.
- `PaperLib.Matroid.exists_disjointSum_unifOn_skew_circuits_sharp`: sharpness witness on `Fin 6`
  given by the disjoint sum `unifOn {0, 1, 2} 2 ⊕ unifOn {3, 4, 5} 2`, showing `IsSkew`,
  `IsLinked M 0 C₁ C₂`, `linkage M C₁ C₂ = 0`, `¬ IsLinked M 1 C₁ C₂`, `circumference M = 3`,
  and `C₁.ncard + C₂.ncard = 2 * circumference M`.
- `PaperLib.Matroid.unif_two_three_linkage_contraction_required`: witness on `unif 2 3` with
  `X = {0}` and `Y = {2}` showing `localConn M X Y = 0`, `linkage M X Y = 1`, deletion of `1`
  drops both to `0`, and contraction of `1` raises both to `1` and is the unique minor on `X ∪ Y`
  attaining `linkage M X Y`.

## References

- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Ch. 8 (recording Sean
  McGuinness's skew circuit circumference conjecture), ISBN 978-0-19-856694-6,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- W. T. Tutte, *Menger's theorem for matroids*, J. Res. Nat. Bur. Standards Sect. B **69B**
  (1965), 49–53, doi:10.6028/jres.069b.002 (Tutte's linking theorem background).
- W. T. Tutte, *Connectivity in matroids*, Canad. J. Math. **18** (1966), 1301–1324,
  doi:10.4153/cjm-1966-129-2.
- N. Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  J. Combin. Theory Ser. B **52** (1991), 153–190, doi:10.1016/0095-8956(91)90061-n.
- J. F. Geelen, B. Gerards, and G. Whittle, *Tangles, tree-decompositions and grids in matroids*,
  J. Combin. Theory Ser. B **99** (2009), 657–667, doi:10.1016/j.jctb.2007.10.008.
- K. Truemper, *Matroid Decomposition*, Academic Press, 1992, doi:10.1016/c2013-0-11622-4.
-/

public section

open Set

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. McGuinness's Skew Circuit Circumference Conjecture -/

section Conjecture

/-- **Sean McGuinness's Skew Circuit Circumference Conjecture**: for every `k : ℕ`, there exists a
linkage threshold `α : ℕ` such that in every finite matroid `M` on `V : Type`, any two skew
`α`-linked circuits `C₁` and `C₂` satisfy `C₁.ncard + C₂.ncard + k ≤ 2 * circumference M`. -/
@[expose] def SkewCircuitCircumferenceConjecture : Prop :=
  ∀ k : ℕ, ∃ α : ℕ, ∀ (V : Type) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
    M.IsCircuit C₁ → M.IsCircuit C₂ → IsSkew M C₁ C₂ → IsLinked M α C₁ C₂ →
      C₁.ncard + C₂.ncard + k ≤ 2 * circumference M

/-- Unfolded definition of `PaperLib.Matroid.SkewCircuitCircumferenceConjecture`. -/
lemma skewCircuitCircumferenceConjecture_def :
    SkewCircuitCircumferenceConjecture =
      (∀ k : ℕ, ∃ α : ℕ, ∀ (V : Type) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
        M.IsCircuit C₁ → M.IsCircuit C₂ → IsSkew M C₁ C₂ → IsLinked M α C₁ C₂ →
          C₁.ncard + C₂.ncard + k ≤ 2 * circumference M) :=
  rfl

private lemma conjecture_transport {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {C₁ C₂ : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂)
    (hskew : IsSkew M C₁ C₂) {a k : ℕ} (hlink : IsLinked M a C₁ C₂)
    (hbound : ∀ {D₁ D₂ : Set β}, N.IsCircuit D₁ → N.IsCircuit D₂ → IsSkew N D₁ D₂ →
      IsLinked N a D₁ D₂ → D₁.ncard + D₂.ncard + k ≤ 2 * circumference N) :
    C₁.ncard + C₂.ncard + k ≤ 2 * circumference M := by
  have h₁ : N.IsCircuit (e.image C₁) := (e.isCircuit_image_iff hC₁.subset_ground).mpr hC₁
  have h₂ : N.IsCircuit (e.image C₂) := (e.isCircuit_image_iff hC₂.subset_ground).mpr hC₂
  have hsk : IsSkew N (e.image C₁) (e.image C₂) :=
    (Iso.isSkew_image_iff e hC₁.subset_ground hC₂.subset_ground).mpr hskew
  have hlk : IsLinked N a (e.image C₁) (e.image C₂) :=
    (Iso.isLinked_image_iff e hC₁.subset_ground hC₂.subset_ground).mpr hlink
  have hb := hbound h₁ h₂ hsk hlk
  rw [e.ncard_image hC₁.subset_ground, e.ncard_image hC₂.subset_ground,
    ← Iso.circumference_eq e] at hb
  exact hb

/-- `SkewCircuitCircumferenceConjecture` is equivalent to its lifting to any ambient universe
`Type u`, by transporting finite matroids along type equivalences `V ≃ Fin n` and
`V ≃ ULift.{u} V`. -/
theorem skewCircuitCircumferenceConjecture_iff_univ.{u} :
    SkewCircuitCircumferenceConjecture ↔
      ∀ k : ℕ, ∃ α : ℕ, ∀ (V : Type u) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
        M.IsCircuit C₁ → M.IsCircuit C₂ → IsSkew M C₁ C₂ → IsLinked M α C₁ C₂ →
          C₁.ncard + C₂.ncard + k ≤ 2 * circumference M := by
  constructor
  · intro h k
    obtain ⟨α, hα⟩ := h k
    refine ⟨α, fun V _ M C₁ C₂ hC₁ hC₂ hskew hlink ↦ ?_⟩
    obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin V
    let e : M.Iso (M.mapEquiv φ) := Iso.ofEquiv rfl
    exact conjecture_transport e hC₁ hC₂ hskew hlink fun h₁ h₂ hsk hlk ↦
      hα (Fin n) (M.mapEquiv φ) h₁ h₂ hsk hlk
  · intro h k
    obtain ⟨α, hα⟩ := h k
    refine ⟨α, fun V _ M C₁ C₂ hC₁ hC₂ hskew hlink ↦ ?_⟩
    let φ : V ≃ ULift.{u} V := Equiv.ulift.symm
    let e : M.Iso (M.mapEquiv φ) := Iso.ofEquiv rfl
    exact conjecture_transport e hC₁ hC₂ hskew hlink fun h₁ h₂ hsk hlk ↦
      hα (ULift.{u} V) (M.mapEquiv φ) h₁ h₂ hsk hlk

end Conjecture

/-! ### 2. Unconditional Circumference Bound and the `k = 0` Case -/

section BaseCase

/-- In any finite matroid, the sum of cardinalities of any two circuits is at most twice the
circumference. -/
theorem isCircuit_ncard_add_ncard_le_two_mul_circumference {V : Type*} {M : Matroid V}
    [M.Finite] {C₁ C₂ : Set V} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) :
    C₁.ncard + C₂.ncard ≤ 2 * circumference M := by
  have h₁ := IsCircuit.ncard_le_circumference hC₁
  have h₂ := IsCircuit.ncard_le_circumference hC₂
  omega

/-- Unconditional `k = 0` case of `SkewCircuitCircumferenceConjecture` with threshold `α = 0`. -/
theorem skewCircuitCircumferenceConjecture_zero :
    ∃ α : ℕ, ∀ (V : Type*) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
      M.IsCircuit C₁ → M.IsCircuit C₂ → IsSkew M C₁ C₂ → IsLinked M α C₁ C₂ →
        C₁.ncard + C₂.ncard + 0 ≤ 2 * circumference M :=
  ⟨0, fun _ _ _ _ _ hC₁ hC₂ _ _ ↦ by
    simpa only [Nat.add_zero] using
      isCircuit_ncard_add_ncard_le_two_mul_circumference hC₁ hC₂⟩

end BaseCase

/-! ### 3. Sharpness and Contraction Witnesses -/

section Witnesses

private lemma disjointSum_isCircuit_iff {α : Type*} {M N : Matroid α}
    (h : Disjoint M.E N.E) {C : Set α} :
    (M.disjointSum N h).IsCircuit C ↔ M.IsCircuit C ∨ N.IsCircuit C := by
  have hleft : ∀ {M₁ M₂ : Matroid α} (hdj : Disjoint M₁.E M₂.E) {C₀ : Set α},
      M₁.IsCircuit C₀ → (M₁.disjointSum M₂ hdj).IsCircuit C₀ := by
    intro M₁ M₂ hdj C₀ hC₀
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, hC₀.subset_ground.trans (by
      rw [disjointSum_ground_eq]; exact subset_union_left)⟩, fun e he ↦ ?_⟩
    · rw [disjointSum_indep_iff, inter_eq_self_of_subset_left hC₀.subset_ground] at hind
      exact hC₀.not_indep hind.1
    · rw [disjointSum_indep_iff]
      have hsub : C₀ \ {e} ⊆ M₁.E := sdiff_subset.trans hC₀.subset_ground
      refine ⟨?_, ?_, hsub.trans subset_union_left⟩
      · rw [inter_eq_self_of_subset_left hsub]
        exact hC₀.sdiff_singleton_indep he
      · rw [(hdj.mono_left hsub).inter_eq]
        exact M₂.empty_indep
  constructor
  · intro hC
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep] at hC
    have hCE : C ⊆ M.E ∪ N.E := by
      simpa only [disjointSum_ground_eq] using hC.1.subset_ground
    have hnot : ¬ (M.Indep (C ∩ M.E) ∧ N.Indep (C ∩ N.E)) := by
      intro ⟨hM, hN⟩
      exact hC.1.not_indep (disjointSum_indep_iff.mpr ⟨hM, hN, hCE⟩)
    rw [not_and_or] at hnot
    rcases hnot with hMnot | hNnot
    · have hdep : M.Dep (C ∩ M.E) := ⟨hMnot, inter_subset_right⟩
      obtain ⟨C', hC'sub, hC'⟩ := hdep.exists_isCircuit_subset
      have hC'sum : (M.disjointSum N h).IsCircuit C' := hleft h hC'
      have hCsum : (M.disjointSum N h).IsCircuit C :=
        isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr hC
      have hEq := hC'sum.eq_of_subset_isCircuit hCsum (hC'sub.trans inter_subset_left)
      exact Or.inl (hEq ▸ hC')
    · have hdep : N.Dep (C ∩ N.E) := ⟨hNnot, inter_subset_right⟩
      obtain ⟨C', hC'sub, hC'⟩ := hdep.exists_isCircuit_subset
      have hC'sum : (M.disjointSum N h).IsCircuit C' := by
        rw [disjointSum_comm]
        exact hleft h.symm hC'
      have hCsum : (M.disjointSum N h).IsCircuit C :=
        isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr hC
      have hEq := hC'sum.eq_of_subset_isCircuit hCsum (hC'sub.trans inter_subset_left)
      exact Or.inr (hEq ▸ hC')
  · rintro (hC | hC)
    · exact hleft h hC
    · rw [disjointSum_comm]
      exact hleft h.symm hC

private lemma eq_deleteElem_or_contractElem_of_isMinor {α : Type*} {M N : Matroid α} {e : α}
    (hNM : N ≤m M) (he : e ∈ M.E) (hE : N.E = M.E \ {e}) :
    N = M ＼ {e} ∨ N = M ／ {e} := by
  obtain ⟨C, D, hC, hD, hdj, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  have hCD_sub : C ∪ D ⊆ M.E := union_subset hC hD
  have hCD_eq : C ∪ D = {e} := by
    have hground : (M ／ C ＼ D).E = M.E \ (C ∪ D) := by
      rw [delete_ground, contract_ground, sdiff_sdiff]
    rw [hground] at hE
    have h1 := congr_arg (M.E \ ·) hE
    simpa [sdiff_sdiff_cancel_left hCD_sub, sdiff_sdiff_cancel_left (singleton_subset_iff.mpr he)]
      using h1
  by_cases heC : e ∈ C
  · right
    have hCeq : C = {e} :=
      Subset.antisymm (hCD_eq ▸ subset_union_left) (singleton_subset_iff.mpr heC)
    have hDeq : D = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxD ↦
      hdj.notMem_of_mem_left (hCeq ▸ ((hCD_eq ▸ subset_union_right) hxD)) hxD
    rw [hCeq, hDeq, delete_empty]
  · left
    have hCeq : C = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxC ↦
      heC ((mem_singleton_iff.mp ((hCD_eq ▸ subset_union_left) hxC)) ▸ hxC)
    have hDeq : D = {e} := by rwa [hCeq, empty_union] at hCD_eq
    rw [hCeq, hDeq, contract_empty]

/-- Sharpness witness for `k = 0` and `α = 0` on `Fin 6`: taking the disjoint sum
`M := (unifOn {0, 1, 2} 2).disjointSum (unifOn {3, 4, 5} 2) _`, the circuits `C₁ = {0, 1, 2}`
and `C₂ = {3, 4, 5}` are skew, `0`-linked with `linkage M C₁ C₂ = 0` (hence not `1`-linked),
and satisfy `circumference M = 3` and `C₁.ncard + C₂.ncard = 2 * circumference M`. -/
theorem exists_disjointSum_unifOn_skew_circuits_sharp :
    ∃ (M : Matroid (Fin 6)) (C₁ C₂ : Set (Fin 6)),
      M.IsCircuit C₁ ∧ M.IsCircuit C₂ ∧ IsSkew M C₁ C₂ ∧
        IsLinked M 0 C₁ C₂ ∧ linkage M C₁ C₂ = 0 ∧ ¬ IsLinked M 1 C₁ C₂ ∧
        circumference M = 3 ∧ C₁.ncard + C₂.ncard = 2 * circumference M := by
  let C₁ : Set (Fin 6) := {0, 1, 2}
  let C₂ : Set (Fin 6) := {3, 4, 5}
  let M₁ : Matroid (Fin 6) := unifOn C₁ 2
  let M₂ : Matroid (Fin 6) := unifOn C₂ 2
  have hdj : Disjoint M₁.E M₂.E := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    fin_cases x <;> simp [M₁, M₂, C₁, C₂] at hx₁ hx₂
  let M : Matroid (Fin 6) := M₁.disjointSum M₂ hdj
  have hC₁fin : C₁.Finite := Set.toFinite C₁
  have hC₂fin : C₂.Finite := Set.toFinite C₂
  have hC₁card : C₁.ncard = 3 := by
    rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  have hC₂card : C₂.ncard = 3 := by
    rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  have hC₁enc : C₁.encard = ((2 : ℕ) : ℕ∞) + 1 := by
    rw [← hC₁fin.cast_ncard_eq, hC₁card]; rfl
  have hC₂enc : C₂.encard = ((2 : ℕ) : ℕ∞) + 1 := by
    rw [← hC₂fin.cast_ncard_eq, hC₂card]; rfl
  have hM₁C₁ : M₁.IsCircuit C₁ := unifOn_isCircuit_iff.mpr ⟨Subset.rfl, hC₁enc⟩
  have hM₂C₂ : M₂.IsCircuit C₂ := unifOn_isCircuit_iff.mpr ⟨Subset.rfl, hC₂enc⟩
  have hMC₁ : M.IsCircuit C₁ := (disjointSum_isCircuit_iff hdj).mpr (Or.inl hM₁C₁)
  have hMC₂ : M.IsCircuit C₂ := (disjointSum_isCircuit_iff hdj).mpr (Or.inr hM₂C₂)
  have hC₁E : C₁ ⊆ M.E := hMC₁.subset_ground
  have hC₂E : C₂ ⊆ M.E := hMC₂.subset_ground
  have hdjC : Disjoint C₁ C₂ := hdj
  have hrkC₁ : M.rk C₁ = 2 := by
    rw [disjointSum_rk hdj (M₁.isRkFinite_set C₁) (M₂.isRkFinite_set C₁),
      unifOn_rk_eq hC₁fin, unifOn_rk_eq hC₂fin, inter_self, hdjC.inter_eq,
      ncard_empty, hC₁card]
    decide
  have hrkC₂ : M.rk C₂ = 2 := by
    rw [disjointSum_rk hdj (M₁.isRkFinite_set C₂) (M₂.isRkFinite_set C₂),
      unifOn_rk_eq hC₁fin, unifOn_rk_eq hC₂fin, hdjC.symm.inter_eq, inter_self,
      ncard_empty, hC₂card]
    decide
  have hrkU : M.rk (C₁ ∪ C₂) = 4 := by
    have hI₁ : (C₁ ∪ C₂) ∩ C₁ = C₁ := by
      ext x; simp only [mem_inter_iff, mem_union]; exact ⟨And.right, fun h ↦ ⟨Or.inl h, h⟩⟩
    have hI₂ : (C₁ ∪ C₂) ∩ C₂ = C₂ := by
      ext x; simp only [mem_inter_iff, mem_union]; exact ⟨And.right, fun h ↦ ⟨Or.inr h, h⟩⟩
    rw [disjointSum_rk hdj (M₁.isRkFinite_set _) (M₂.isRkFinite_set _),
      unifOn_rk_eq hC₁fin, unifOn_rk_eq hC₂fin, hI₁, hI₂, hC₁card, hC₂card]
    decide
  have hskew : IsSkew M C₁ C₂ := by
    rw [isSkew_iff_localConn_eq_zero, localConn_def, hrkC₁, hrkC₂, hrkU]
  have hlink0 : IsLinked M 0 C₁ C₂ :=
    isLinked_iff.mpr ⟨hC₁E, hC₂E, hdjC, Nat.zero_le _⟩
  have hlinkage : linkage M C₁ C₂ = 0 := by
    have hsep : M.IsSeparator M₁.E := disjointSum_isSeparator_left M₁ M₂ hdj
    have hle : linkage M C₁ C₂ ≤ M.tutteConn C₁ :=
      linkage_le_tutteConn Subset.rfl (subset_sdiff.mpr ⟨hC₁E, hdjC⟩)
    rw [show C₁ = M₁.E from rfl, hsep.tutteConn_eq_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hnot1 : ¬ IsLinked M 1 C₁ C₂ := by
    intro h
    have hle := (isLinked_iff.mp h).2.2.2
    omega
  have hcirc : circumference M = 3 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le' fun m ⟨C, hC, hm⟩ ↦ ?_
      rcases (disjointSum_isCircuit_iff hdj).mp hC with hC' | hC'
      · obtain ⟨_, hCenc⟩ := unifOn_isCircuit_iff.mp hC'
        have hcast : (m : ℕ∞) = ((3 : ℕ) : ℕ∞) := by rw [← hm, hCenc]; rfl
        exact (Nat.cast_inj.mp hcast).le
      · obtain ⟨_, hCenc⟩ := unifOn_isCircuit_iff.mp hC'
        have hcast : (m : ℕ∞) = ((3 : ℕ) : ℕ∞) := by rw [← hm, hCenc]; rfl
        exact (Nat.cast_inj.mp hcast).le
    · rw [← hC₁card]
      exact IsCircuit.ncard_le_circumference hMC₁
  refine ⟨M, C₁, C₂, hMC₁, hMC₂, hskew, hlink0, hlinkage, hnot1, hcirc, ?_⟩
  omega

/-- Concrete witness on `unif 2 3` with `X = {0}` and `Y = {2}` showing that Tutte's linking
theorem strictly requires contraction: `localConn M X Y = 0` and `linkage M X Y = 1`, deleting `1`
gives `localConn = 0` and `linkage = 0`, whereas contracting `1` raises both to `1` and is the
unique minor on `X ∪ Y` attaining `linkage M X Y`. -/
theorem unif_two_three_linkage_contraction_required :
    localConn (unif 2 3) ({0} : Set (Fin 3)) {2} = 0 ∧
      linkage (unif 2 3) ({0} : Set (Fin 3)) {2} = 1 ∧
      localConn ((unif 2 3) ＼ {1}) ({0} : Set (Fin 3)) {2} = 0 ∧
      linkage ((unif 2 3) ＼ {1}) ({0} : Set (Fin 3)) {2} = 0 ∧
      localConn ((unif 2 3) ／ {1}) ({0} : Set (Fin 3)) {2} = 1 ∧
      linkage ((unif 2 3) ／ {1}) ({0} : Set (Fin 3)) {2} = 1 ∧
      ∀ N : Matroid (Fin 3), N ≤m unif 2 3 →
        N.E = ({0} : Set (Fin 3)) ∪ {2} →
        localConn N ({0} : Set (Fin 3)) {2} = linkage (unif 2 3) ({0} : Set (Fin 3)) {2} →
        N = (unif 2 3) ／ {1} := by
  let M : Matroid (Fin 3) := unif 2 3
  let X : Set (Fin 3) := {0}
  let Y : Set (Fin 3) := {2}
  have hXcard : X.ncard = 1 := ncard_singleton 0
  have hYcard : Y.ncard = 1 := ncard_singleton 2
  have hXYcard : (X ∪ Y).ncard = 2 := by
    change ({0, 2} : Set (Fin 3)).ncard = 2
    exact ncard_pair (by decide)
  have hlocM : localConn M X Y = 0 := by
    rw [localConn_def, unif_rk_eq, unif_rk_eq, unif_rk_eq, hXcard, hYcard, hXYcard]
    decide
  have hlinkM : linkage M X Y = 1 := by
    refine le_antisymm ?_ ?_
    · have hle : linkage M X Y ≤ M.tutteConn X :=
        linkage_le_tutteConn Subset.rfl (subset_sdiff.mpr ⟨subset_univ X, by
          rw [disjoint_left]; intro a ha haY
          simp only [X, Y, mem_singleton_iff] at ha haY
          subst ha; exact absurd haY (by decide)⟩)
      have hc : (M.E \ X).ncard = 2 := by
        rw [unif_ground, ncard_sdiff (subset_univ X) (Set.toFinite _), ncard_univ,
          Nat.card_fin, hXcard]
      rw [M.tutteConn_def, unif_rk_eq, unif_rk_eq, unif_rank_eq, hXcard, hc] at hle
      exact hle
    · rw [le_linkage_iff (subset_univ X) (by
        rw [disjoint_left]; intro a ha haY
        simp only [X, Y, mem_singleton_iff] at ha haY
        subst ha; exact absurd haY (by decide))]
      intro A hXA hAY
      have h0A : (0 : Fin 3) ∈ A := hXA rfl
      have h2A : (2 : Fin 3) ∉ A := fun h2 ↦ (hAY h2).2 rfl
      have hA_ne : A.ncard ≥ 1 := by
        rw [← hXcard]; exact ncard_le_ncard hXA (Set.toFinite A)
      have hAc_ne : (M.E \ A).ncard ≥ 1 := by
        have h2c : Y ⊆ M.E \ A := fun a ha ↦ ⟨mem_univ a, fun haA ↦ by
          rw [mem_singleton_iff.mp ha] at haA; exact h2A haA⟩
        rw [← hYcard]; exact ncard_le_ncard h2c (Set.toFinite _)
      have hsum : A.ncard + (M.E \ A).ncard = 3 := by
        rw [unif_ground, ← ncard_union_eq disjoint_sdiff_right (Set.toFinite A) (Set.toFinite _),
          union_sdiff_cancel (subset_univ A), ncard_univ, Nat.card_fin]
      rw [M.tutteConn_def, unif_rk_eq, unif_rk_eq, unif_rank_eq]
      omega
  have h1X : (1 : Fin 3) ∉ X := by simp [X]
  have h1Y : (1 : Fin 3) ∉ Y := by simp [Y, Fin.ext_iff]
  have hXs : X \ {1} = X := (disjoint_singleton_right.mpr h1X).sdiff_eq_left
  have hYs : Y \ {1} = Y := (disjoint_singleton_right.mpr h1Y).sdiff_eq_left
  have hXYs : (X ∪ Y) \ {1} = X ∪ Y :=
    (disjoint_singleton_right.mpr fun (h : (1 : Fin 3) ∈ X ∪ Y) ↦ h.elim h1X h1Y).sdiff_eq_left
  have hloc_del : localConn (M ＼ {1}) X Y = 0 := by
    rw [localConn_def, delete_rk_eq, delete_rk_eq, delete_rk_eq, hXs, hYs, hXYs,
      unif_rk_eq, unif_rk_eq, unif_rk_eq, hXcard, hYcard, hXYcard]
    decide
  have hlink_del : linkage (M ＼ {1}) X Y = 0 := by
    have hXE : X ⊆ (M ＼ {1}).E := by
      rw [delete_ground, unif_ground]
      exact subset_sdiff.mpr ⟨subset_univ X, disjoint_singleton_right.mpr h1X⟩
    have hEY : X ⊆ (M ＼ {1}).E \ Y := by
      refine subset_sdiff.mpr ⟨hXE, ?_⟩
      rw [disjoint_left]; intro a ha haY
      simp only [X, Y, mem_singleton_iff] at ha haY
      subst ha; exact absurd haY (by decide)
    have hle := linkage_le_tutteConn (M := M ＼ {1}) Subset.rfl hEY
    have hrank_del : (M ＼ {1}).rank = 2 := by
      rw [deleteElem_rank_eq_of_not_isColoop (fun hc ↦ by
        have hC : M.IsCircuit ({0, 1, 2} : Set (Fin 3)) :=
          unif_isCircuit_iff.mpr (by
            have hfin : ({0, 1, 2} : Set (Fin 3)).Finite := Set.toFinite _
            rw [← hfin.cast_ncard_eq, ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
            rfl)
        exact hc.notMem_isCircuit hC (by simp)), unif_rank_eq]
      decide
    have hcomp_del : ((M ＼ {1}).E \ X) \ {1} = Y := by
      ext x; fin_cases x <;> simp [M, X, Y, Fin.ext_iff]
    rw [tutteConn_def, delete_rk_eq, delete_rk_eq, hXs, hcomp_del, hrank_del,
      unif_rk_eq, unif_rk_eq, hXcard, hYcard] at hle
    exact Nat.eq_zero_of_le_zero hle
  have h1nl : M.IsNonloop 1 := by
    rw [← indep_singleton, unif_indep_iff, encard_singleton]
    exact Nat.cast_le.mpr (by decide)
  have hrk1 : M.rk {1} = 1 := by rw [h1nl.indep.rk_eq_ncard, ncard_singleton]
  have h01card : (X ∪ {1}).ncard = 2 := by
    change ({0, 1} : Set (Fin 3)).ncard = 2; exact ncard_pair (by decide)
  have h21card : (Y ∪ {1}).ncard = 2 := by
    change ({2, 1} : Set (Fin 3)).ncard = 2; exact ncard_pair (by decide)
  have h012card : ((X ∪ Y) ∪ {1}).ncard = 3 := by
    have hun : (X ∪ Y) ∪ {1} = (univ : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [X, Y]
    rw [hun, ncard_univ, Nat.card_fin]
  have hrk_conX : (M ／ {1}).rk X = 1 := by
    have h := M.contract_rk_add_rk_eq {1} X
    rw [hrk1, unif_rk_eq, h01card] at h
    omega
  have hrk_conY : (M ／ {1}).rk Y = 1 := by
    have h := M.contract_rk_add_rk_eq {1} Y
    rw [hrk1, unif_rk_eq, h21card] at h
    omega
  have hrk_conXY : (M ／ {1}).rk (X ∪ Y) = 1 := by
    have h := M.contract_rk_add_rk_eq {1} (X ∪ Y)
    rw [hrk1, unif_rk_eq, h012card] at h
    omega
  have hloc_con : localConn (M ／ {1}) X Y = 1 := by
    rw [localConn_def, hrk_conX, hrk_conY, hrk_conXY]
  have hlink_con : linkage (M ／ {1}) X Y = 1 := by
    have hcon_fin : (M ／ {1}).Finite := inferInstance
    have hXE : X ⊆ (M ／ {1}).E := by
      rw [contract_ground, unif_ground]
      exact subset_sdiff.mpr ⟨subset_univ X, disjoint_singleton_right.mpr h1X⟩
    have hdjXY : Disjoint X Y := by
      rw [disjoint_left]; intro a ha haY
      simp only [X, Y, mem_singleton_iff] at ha haY
      subst ha; exact absurd haY (by decide)
    have hcomp : (M ／ {1}).E \ X = Y := by
      ext x; fin_cases x <;> simp [M, X, Y, Fin.ext_iff]
    have hEY : (M ／ {1}).E \ Y = X := by
      ext x; fin_cases x <;> simp [M, X, Y, Fin.ext_iff]
    refine le_antisymm ?_ ?_
    · have hle := linkage_le_tutteConn (M := M ／ {1}) Subset.rfl hEY.symm.subset
      rw [← localConn_compl_eq_tutteConn hXE, hcomp, hloc_con] at hle
      exact hle
    · rw [le_linkage_iff hXE hdjXY]
      intro A hXA hAY
      rw [hEY] at hAY
      rw [Subset.antisymm hAY hXA, ← localConn_compl_eq_tutteConn hXE, hcomp, hloc_con]
  refine ⟨hlocM, hlinkM, hloc_del, hlink_del, hloc_con, hlink_con, fun N hNM hNE hNloc ↦ ?_⟩
  have hNE' : N.E = M.E \ {1} := by
    rw [hNE]
    ext x; fin_cases x <;> simp [M]
  rcases eq_deleteElem_or_contractElem_of_isMinor hNM (mem_univ 1) hNE' with rfl | rfl
  · change localConn (M ＼ {1}) X Y = linkage M X Y at hNloc
    rw [hloc_del, hlinkM] at hNloc
    exact absurd hNloc (by decide)
  · rfl

end Witnesses

end PaperLib.Matroid
