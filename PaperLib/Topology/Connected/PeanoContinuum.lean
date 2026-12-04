/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Connected.TopologicalArc
public import Mathlib.Topology.Connected.PathConnected

import PaperLib.Topology.Path.ArcConnected
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Cut-Point Separation and Peano Arc-Connectivity

This module establishes three foundational results of continuum theory on `Mathlib` and
`PaperLib` carriers:

1. **Connected unions with separated complements (Nadler Prop. 6.3)**: if `S` is connected,
   `C ⊆ S` is connected, and `S \ C = A ∪ B` with `A` and `B` separated
   (`PaperLib.Topology.AreSeparated`), then `C ∪ A` and `C ∪ B` are connected (and subcontinua
   when `S` and `C` are continua in a Hausdorff space).
2. **Existence of non-cut points (Nadler Theorems 6.6 and 6.17)**: if `K` is a Hausdorff
   continuum and `K \ {p} = A ∪ B` with `A` nonempty and `A, B` separated, then `A` contains a
   non-cut point of `K`; consequently every nondegenerate Hausdorff continuum has at least two
   distinct non-cut points.
3. **Mazurkiewicz–Moore–Menger theorem**: every open connected subset of a Peano continuum
   (compact, connected, locally connected, second-countable Hausdorff space) is path-connected
   and arcwise connected.

## Main declarations

- `PaperLib.Topology.AreSeparated`,
  `PaperLib.Topology.IsConnected.subset_or_subset_of_areSeparated`,
  `PaperLib.Topology.areSeparated_of_disjoint_isOpen_union`.
- `PaperLib.Topology.IsConnected.union_of_areSeparated_compl`,
  `PaperLib.Topology.IsConnected.union_of_areSeparated_compl_right`,
  `PaperLib.Topology.IsContinuum.union_of_areSeparated_compl`,
  `PaperLib.Topology.IsContinuum.union_of_areSeparated_compl_right`.
- `PaperLib.Topology.IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union`,
  `PaperLib.Topology.IsContinuum.exists_ne_and_not_isCutPoint`,
  `PaperLib.Topology.IsContinuum.exists_two_not_isCutPoint`,
  `PaperLib.Topology.exists_two_not_isCutPoint`.
- `PaperLib.Topology.isPathConnected_of_isOpen_isConnected_of_locallyConnectedSpace`,
  `PaperLib.Topology.exists_isArcBetween_of_isOpen_isConnected_of_locallyConnectedSpace`.

## References

- S. B. Nadler, Jr., *Continuum Theory: An Introduction*, Monographs and Textbooks in Pure and
  Applied Mathematics, Vol. 158, Marcel Dekker, 1992, Proposition 6.3, Theorems 6.6, 6.17, and
  8.23.
- R. L. Moore, *Foundations of Point Set Theory*, Amer. Math. Soc. Colloq. Publ., Vol. 13,
  American Mathematical Society, 1932.
-/

public section

open Set Topology Filter
open _root_.TopologicalSpace (IsContinuum isContinuum_iff isContinuum_univ IsArcBetween)

namespace PaperLib.Topology

section SeparatedComplement

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets `A, B ⊆ X` are *separated* if neither intersects the closure of the other:
`Disjoint (closure A) B ∧ Disjoint A (closure B)`. -/
@[expose] def AreSeparated (A B : Set X) : Prop :=
  Disjoint (closure A) B ∧ Disjoint A (closure B)

/-- Definitional unfolding of `PaperLib.Topology.AreSeparated`. -/
lemma areSeparated_def (A B : Set X) :
    AreSeparated A B = (Disjoint (closure A) B ∧ Disjoint A (closure B)) := rfl

/-- Equivalence characterization of `PaperLib.Topology.AreSeparated`. -/
@[grind =]
lemma areSeparated_iff {A B : Set X} :
    AreSeparated A B ↔ Disjoint (closure A) B ∧ Disjoint A (closure B) := Iff.rfl

/-- Separated sets are disjoint. -/
lemma AreSeparated.disjoint {A B : Set X} (h : AreSeparated A B) : Disjoint A B :=
  h.1.mono_left subset_closure

/-- Symmetry of the separation relation `PaperLib.Topology.AreSeparated`. -/
lemma AreSeparated.symm {A B : Set X} (h : AreSeparated A B) : AreSeparated B A :=
  ⟨h.2.symm, h.1.symm⟩

private lemma isContinuum_singleton_set (x : X) : IsContinuum ({x} : Set X) :=
  isContinuum_iff.mpr ⟨singleton_nonempty x, isCompact_singleton, isConnected_singleton⟩

/-- A connected set contained in the union of two separated sets lies entirely in one of them. -/
lemma IsConnected.subset_or_subset_of_areSeparated {C A₁ A₂ : Set X}
    (hC : IsConnected C) (hsep : AreSeparated A₁ A₂) (hsub : C ⊆ A₁ ∪ A₂) :
    C ⊆ A₁ ∨ C ⊆ A₂ := by
  let U : Set X := (closure A₂)ᶜ
  let V : Set X := (closure A₁)ᶜ
  have hUo : IsOpen U := isClosed_closure.isOpen_compl
  have hVo : IsOpen V := isClosed_closure.isOpen_compl
  have hC_UV : C ⊆ U ∪ V := by
    intro z hzC
    rcases hsub hzC with hz1 | hz2
    · exact Or.inl fun hz_cl2 ↦ Set.disjoint_left.mp hsep.2 hz1 hz_cl2
    · exact Or.inr fun hz_cl1 ↦ Set.disjoint_left.mp hsep.1 hz_cl1 hz2
  by_cases hCU : (C ∩ U).Nonempty
  · by_cases hCV : (C ∩ V).Nonempty
    · exfalso
      obtain ⟨z, hzC, hzU, hzV⟩ := hC.isPreconnected U V hUo hVo hC_UV hCU hCV
      rcases hsub hzC with hz1 | hz2
      · exact hzV (subset_closure hz1)
      · exact hzU (subset_closure hz2)
    · left
      rw [not_nonempty_iff_eq_empty] at hCV
      intro z hzC
      rcases hsub hzC with hz1 | hz2
      · exact hz1
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hCV z
          ⟨hzC, fun hz_cl1 ↦ Set.disjoint_left.mp hsep.1 hz_cl1 hz2⟩)
  · right
    rw [not_nonempty_iff_eq_empty] at hCU
    intro z hzC
    rcases hsub hzC with hz1 | hz2
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hCU z
        ⟨hzC, fun hz_cl2 ↦ Set.disjoint_left.mp hsep.2 hz1 hz_cl2⟩)
    · exact hz2

/-- Two subsets covering a set `S` as disjoint relatively open subsets of `S` are separated in
the ambient space `X`. -/
lemma areSeparated_of_disjoint_isOpen_union {S A B U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) (hA : A = S ∩ U) (hB : B = S ∩ V) (hdisj : Disjoint A B) :
    AreSeparated A B := by
  refine ⟨Set.disjoint_left.mpr fun x hx_clA hxB ↦ ?_, Set.disjoint_left.mpr fun x hxA hx_clB ↦ ?_⟩
  · have hxV : x ∈ V := (hB ▸ hxB).2
    obtain ⟨y, hyV, hyA⟩ := mem_closure_iff.mp hx_clA V hVo hxV
    exact Set.disjoint_left.mp hdisj hyA (hB ▸ ⟨(hA ▸ hyA).1, hyV⟩)
  · have hxU : x ∈ U := (hA ▸ hxA).2
    obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.mp hx_clB U hUo hxU
    exact Set.disjoint_left.mp hdisj (hA ▸ ⟨(hB ▸ hyB).1, hyU⟩) hyB

/-- **Nadler Proposition 6.3 (connectedness)**: if `S` is connected, `C ⊆ S` is connected, and
`S \ C = A ∪ B` where `A` and `B` are separated in `X`, then `C ∪ A` is connected. -/
theorem IsConnected.union_of_areSeparated_compl {S C A B : Set X}
    (hS : IsConnected S) (hC : IsConnected C) (hCS : C ⊆ S)
    (hsdiff : S \ C = A ∪ B) (hsep : AreSeparated A B) :
    IsConnected (C ∪ A) := by
  refine ⟨hC.nonempty.mono subset_union_left, ?_⟩
  intro U V hUo hVo hsub hneU hneV
  have hCA_sub : C ∪ A ⊆ S := union_subset hCS fun x hxA ↦ (hsdiff ▸ Or.inl hxA : x ∈ S \ C).1
  by_contra hdisj_CA
  rw [not_nonempty_iff_eq_empty] at hdisj_CA
  have hC_sub_UV : C ⊆ U ∪ V := subset_union_left.trans hsub
  have hC_disj : Disjoint (C ∩ U) (C ∩ V) := Set.disjoint_left.mpr fun x ⟨hxC, hxU⟩ ⟨_, hxV⟩ ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj_CA x ⟨Or.inl hxC, hxU, hxV⟩
  have hCU_or_CV : C ⊆ U ∨ C ⊆ V := by
    by_cases hCU_ne : (C ∩ U).Nonempty
    · left
      intro x hxC
      rcases hC_sub_UV hxC with hxU | hxV
      · exact hxU
      · exfalso
        obtain ⟨y, hyC, hyU, hyV⟩ := hC.isPreconnected U V hUo hVo hC_sub_UV hCU_ne ⟨x, hxC, hxV⟩
        exact Set.disjoint_left.mp hC_disj ⟨hyC, hyU⟩ ⟨hyC, hyV⟩
    · right
      rw [not_nonempty_iff_eq_empty] at hCU_ne
      intro x hxC
      rcases hC_sub_UV hxC with hxU | hxV
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hCU_ne x ⟨hxC, hxU⟩)
      · exact hxV
  rcases hCU_or_CV with hCU_only | hCV_only
  · let U' : Set X := U ∪ (closure A)ᶜ
    let V' : Set X := V ∩ (closure B)ᶜ
    have hUo' : IsOpen U' := hUo.union isClosed_closure.isOpen_compl
    have hVo' : IsOpen V' := hVo.inter isClosed_closure.isOpen_compl
    have hS_sub : S ⊆ U' ∪ V' := by
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl (hCU_only hxC))
      · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
        · rcases hsub (Or.inr hxA) with hxU | hxV
          · exact Or.inl (Or.inl hxU)
          · exact Or.inr ⟨hxV, fun hx_clB ↦ Set.disjoint_left.mp hsep.2 hxA hx_clB⟩
        · exact Or.inl (Or.inr fun hx_clA ↦ Set.disjoint_left.mp hsep.1 hx_clA hxB)
    have hSU' : (S ∩ U').Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hC.nonempty
      exact ⟨c₀, hCS hc₀, Or.inl (hCU_only hc₀)⟩
    have hSV' : (S ∩ V').Nonempty := by
      obtain ⟨a₀, ha₀CA, ha₀V⟩ := hneV
      have ha₀A : a₀ ∈ A := by
        rcases ha₀CA with ha₀C | ha₀A
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj_CA a₀
            ⟨Or.inl ha₀C, hCU_only ha₀C, ha₀V⟩)
        · exact ha₀A
      exact ⟨a₀, hCA_sub ha₀CA, ha₀V, fun ha₀_clB ↦ Set.disjoint_left.mp hsep.2 ha₀A ha₀_clB⟩
    obtain ⟨z, hzS, hzU', hzV'⟩ := hS.isPreconnected U' V' hUo' hVo' hS_sub hSU' hSV'
    rcases hzV' with ⟨hzV, hznB⟩
    have hz_notB : z ∉ B := fun hzB ↦ hznB (subset_closure hzB)
    have hzCA : z ∈ C ∪ A := by
      by_cases hzC : z ∈ C
      · exact Or.inl hzC
      · rcases (hsdiff ▸ ⟨hzS, hzC⟩ : z ∈ A ∪ B) with hzA | hzB
        · exact Or.inr hzA
        · exact False.elim (hz_notB hzB)
    rcases hzU' with hzU | hznA
    · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨hzCA, hzU, hzV⟩
    · rcases hzCA with hzC | hzA
      · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨Or.inl hzC, hCU_only hzC, hzV⟩
      · exact hznA (subset_closure hzA)
  · let U' : Set X := U ∩ (closure B)ᶜ
    let V' : Set X := V ∪ (closure A)ᶜ
    have hUo' : IsOpen U' := hUo.inter isClosed_closure.isOpen_compl
    have hVo' : IsOpen V' := hVo.union isClosed_closure.isOpen_compl
    have hS_sub : S ⊆ U' ∪ V' := by
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Or.inr (Or.inl (hCV_only hxC))
      · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
        · rcases hsub (Or.inr hxA) with hxU | hxV
          · exact Or.inl ⟨hxU, fun hx_clB ↦ Set.disjoint_left.mp hsep.2 hxA hx_clB⟩
          · exact Or.inr (Or.inl hxV)
        · exact Or.inr (Or.inr fun hx_clA ↦ Set.disjoint_left.mp hsep.1 hx_clA hxB)
    have hSU' : (S ∩ U').Nonempty := by
      obtain ⟨a₀, ha₀CA, ha₀U⟩ := hneU
      have ha₀A : a₀ ∈ A := by
        rcases ha₀CA with ha₀C | ha₀A
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj_CA a₀
            ⟨Or.inl ha₀C, ha₀U, hCV_only ha₀C⟩)
        · exact ha₀A
      exact ⟨a₀, hCA_sub ha₀CA, ha₀U, fun ha₀_clB ↦ Set.disjoint_left.mp hsep.2 ha₀A ha₀_clB⟩
    have hSV' : (S ∩ V').Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hC.nonempty
      exact ⟨c₀, hCS hc₀, Or.inl (hCV_only hc₀)⟩
    obtain ⟨z, hzS, hzU', hzV'⟩ := hS.isPreconnected U' V' hUo' hVo' hS_sub hSU' hSV'
    rcases hzU' with ⟨hzU, hznB⟩
    have hz_notB : z ∉ B := fun hzB ↦ hznB (subset_closure hzB)
    have hzCA : z ∈ C ∪ A := by
      by_cases hzC : z ∈ C
      · exact Or.inl hzC
      · rcases (hsdiff ▸ ⟨hzS, hzC⟩ : z ∈ A ∪ B) with hzA | hzB
        · exact Or.inr hzA
        · exact False.elim (hz_notB hzB)
    rcases hzV' with hzV | hznA
    · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨hzCA, hzU, hzV⟩
    · rcases hzCA with hzC | hzA
      · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨Or.inl hzC, hzU, hCV_only hzC⟩
      · exact hznA (subset_closure hzA)

/-- Symmetric form of Nadler Proposition 6.3 for the second separated piece `B`. -/
theorem IsConnected.union_of_areSeparated_compl_right {S C A B : Set X}
    (hS : IsConnected S) (hC : IsConnected C) (hCS : C ⊆ S)
    (hsdiff : S \ C = A ∪ B) (hsep : AreSeparated A B) :
    IsConnected (C ∪ B) :=
  IsConnected.union_of_areSeparated_compl hS hC hCS (hsdiff.trans (union_comm A B)) hsep.symm

/-- **Nadler Proposition 6.3 (subcontinua)**: in a Hausdorff space, if `S` is a continuum, `C ⊆ S`
is a subcontinuum, and `S \ C = A ∪ B` with `A` and `B` separated, then `C ∪ A` is a
subcontinuum of `S`. -/
theorem IsContinuum.union_of_areSeparated_compl [T2Space X] {S C A B : Set X}
    (hS : IsContinuum S) (hC : IsContinuum C) (hCS : C ⊆ S)
    (hsdiff : S \ C = A ∪ B) (hsep : AreSeparated A B) :
    IsContinuum (C ∪ A) := by
  have hconn : IsConnected (C ∪ A) :=
    IsConnected.union_of_areSeparated_compl hS.isConnected hC.isConnected hCS hsdiff hsep
  have hCA_eq : C ∪ A = S ∩ (C ∪ closure A) := by
    ext x
    simp only [mem_union, mem_inter_iff]
    constructor
    · rintro (hxC | hxA)
      · exact ⟨hCS hxC, Or.inl hxC⟩
      · exact ⟨(hsdiff ▸ Or.inl hxA : x ∈ S \ C).1, Or.inr (subset_closure hxA)⟩
    · rintro ⟨hxS, hxC | hx_clA⟩
      · exact Or.inl hxC
      · by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
          · exact Or.inr hxA
          · exact False.elim (Set.disjoint_left.mp hsep.1 hx_clA hxB)
  have hcl : IsClosed (C ∪ A) := by
    rw [hCA_eq]
    exact hS.isCompact.isClosed.inter (hC.isCompact.isClosed.union isClosed_closure)
  exact isContinuum_iff.mpr
    ⟨hconn.nonempty, hS.isCompact.of_isClosed_subset hcl (hCA_eq ▸ inter_subset_left), hconn⟩

/-- Symmetric form of Nadler Proposition 6.3 (subcontinua) for the second separated piece `B`. -/
theorem IsContinuum.union_of_areSeparated_compl_right [T2Space X] {S C A B : Set X}
    (hS : IsContinuum S) (hC : IsContinuum C) (hCS : C ⊆ S)
    (hsdiff : S \ C = A ∪ B) (hsep : AreSeparated A B) :
    IsContinuum (C ∪ B) :=
  IsContinuum.union_of_areSeparated_compl hS hC hCS (hsdiff.trans (union_comm A B)) hsep.symm

/-- Extract a separation of `S` from `¬ IsPreconnected S`. -/
private lemma exists_areSeparated_of_not_isPreconnected {S : Set X} (hnot : ¬ IsPreconnected S) :
    ∃ A B : Set X, S = A ∪ B ∧ AreSeparated A B ∧ A.Nonempty ∧ B.Nonempty := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot
  push Not at hnot
  obtain ⟨F₁, F₂, hF₁c, hF₂c, hsub_F, hdisj_F, hnot1, hnot2⟩ := hnot
  obtain ⟨x₂, hx₂S, hx₂n1⟩ := not_subset.mp hnot1
  obtain ⟨x₁, hx₁S, hx₁n2⟩ := not_subset.mp hnot2
  refine ⟨S ∩ F₁, S ∩ F₂, ?_, ?_,
    ⟨x₁, hx₁S, (hsub_F hx₁S).resolve_right hx₁n2⟩,
    ⟨x₂, hx₂S, (hsub_F hx₂S).resolve_left hx₂n1⟩⟩
  · ext z; simp only [mem_union, mem_inter_iff]
    exact ⟨fun hz ↦ (hsub_F hz).elim (fun h1 ↦ Or.inl ⟨hz, h1⟩) (fun h2 ↦ Or.inr ⟨hz, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  · refine ⟨Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_, Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
    · have hzF₁ : z ∈ F₁ := hF₁c.closure_subset_iff.mpr inter_subset_right hz1
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_F z ⟨hz2.1, hzF₁, hz2.2⟩
    · have hzF₂ : z ∈ F₂ := hF₂c.closure_subset_iff.mpr inter_subset_right hz2
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_F z ⟨hz1.1, hz1.2, hzF₂⟩

/-- Helper for Nadler Theorem 6.6: any cut-point `x ∈ A` yields a separation `K \ {x} = U₁ ∪ U₂`
with `U₁ ⊆ A \ {x}` nonempty and `B ∪ {p} ⊆ U₂`. -/
private lemma exists_cut_separation_away {K A B : Set X} {p x : X}
    (hK : IsContinuum K) (hpK : p ∈ K) (hsdiff : K \ {p} = A ∪ B)
    (hsep : AreSeparated A B) (hxA : x ∈ A) (hcut : K.IsCutPoint x) :
    ∃ U₁ U₂ : Set X,
      K \ {x} = U₁ ∪ U₂ ∧ AreSeparated U₁ U₂ ∧ U₁.Nonempty ∧ U₁ ⊆ A \ {x} ∧ B ∪ {p} ⊆ U₂ := by
  have hxp : x ≠ p := fun hxp ↦ (hsdiff ▸ Or.inl hxA : x ∈ K \ {p}).2 hxp
  rw [Set.isCutPoint_iff] at hcut
  obtain ⟨_, _, hnot_pre⟩ := hcut
  obtain ⟨A₁, A₂, hsdiff_x, hsep_A, hne₁, hne₂⟩ :=
    exists_areSeparated_of_not_isPreconnected hnot_pre
  have hBp_conn : IsConnected (B ∪ {p}) := by
    have h := IsConnected.union_of_areSeparated_compl_right hK.isConnected isConnected_singleton
      (singleton_subset_iff.mpr hpK) hsdiff hsep
    rwa [union_comm] at h
  have hBp_sub : B ∪ {p} ⊆ K \ {x} := by
    rintro z (hzB | rfl)
    · refine ⟨(hsdiff ▸ Or.inr hzB : z ∈ K \ {p}).1, fun hzx ↦ ?_⟩
      exact Set.disjoint_left.mp hsep.disjoint (hzx ▸ hxA) hzB
    · exact ⟨hpK, hxp.symm⟩
  have hBp_or : B ∪ {p} ⊆ A₁ ∨ B ∪ {p} ⊆ A₂ :=
    IsConnected.subset_or_subset_of_areSeparated hBp_conn hsep_A (hsdiff_x ▸ hBp_sub)
  have hU_sub_A : ∀ {U₁ U₂ : Set X}, K \ {x} = U₁ ∪ U₂ → AreSeparated U₁ U₂ →
      B ∪ {p} ⊆ U₂ → U₁ ⊆ A \ {x} := by
    intro U₁ U₂ hU hsepU hBp z hzU₁
    have hzx : z ∈ K \ {x} := hU ▸ Or.inl hzU₁
    have hznBp : z ∉ B ∪ {p} := fun hzBp ↦
      Set.disjoint_left.mp hsepU.disjoint hzU₁ (hBp hzBp)
    have hzp : z ≠ p := fun hzp ↦ hznBp (Or.inr hzp)
    rcases (hsdiff ▸ ⟨hzx.1, hzp⟩ : z ∈ A ∪ B) with hzA | hzB
    · exact ⟨hzA, hzx.2⟩
    · exact False.elim (hznBp (Or.inl hzB))
  rcases hBp_or with hBp_A1 | hBp_A2
  · exact ⟨A₂, A₁, hsdiff_x.trans (union_comm A₁ A₂), hsep_A.symm, hne₂,
      hU_sub_A (hsdiff_x.trans (union_comm A₁ A₂)) hsep_A.symm hBp_A1, hBp_A1⟩
  · exact ⟨A₁, A₂, hsdiff_x, hsep_A, hne₁, hU_sub_A hsdiff_x hsep_A hBp_A2, hBp_A2⟩

end SeparatedComplement

section NonCutPoints

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Nadler Theorem 6.6**: if `K` is a Hausdorff continuum, `p ∈ K`, and `K \ {p} = A ∪ B` where
`A` and `B` are nonempty and separated in `X`, then `A` contains a non-cut point of `K` (i.e., a
point `x ∈ A` such that `K \ {x}` is connected). -/
theorem IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union {K A B : Set X} {p : X}
    (hK : IsContinuum K) (hpK : p ∈ K) (hsdiff : K \ {p} = A ∪ B)
    (hA_ne : A.Nonempty) (hsep : AreSeparated A B) :
    ∃ x ∈ A, ¬ K.IsCutPoint x := by
  by_contra hall_cut
  push Not at hall_cut
  -- Choose one canonical separation `K \ {x} = U x ∪ V x` for each `x ∈ A`.
  let hchoice : ∀ x : A, ∃ U₁ U₂ : Set X,
      K \ {x.1} = U₁ ∪ U₂ ∧ AreSeparated U₁ U₂ ∧ U₁.Nonempty ∧ U₁ ⊆ A \ {x.1} ∧ B ∪ {p} ⊆ U₂ :=
    fun x ↦ exists_cut_separation_away hK hpK hsdiff hsep x.2 (hall_cut x.1 x.2)
  let U : A → Set X := fun x ↦ (hchoice x).choose
  let V : A → Set X := fun x ↦ (hchoice x).choose_spec.choose
  have hUV : ∀ x : A,
      K \ {x.1} = U x ∪ V x ∧ AreSeparated (U x) (V x) ∧ (U x).Nonempty ∧
      U x ⊆ A \ {x.1} ∧ B ∪ {p} ⊆ V x :=
    fun x ↦ (hchoice x).choose_spec.choose_spec
  let M : A → Set X := fun x ↦ {x.1} ∪ U x
  have hM_props : ∀ x : A, x.1 ∈ M x ∧ IsClosed (M x) ∧ M x ⊆ A := by
    intro x
    obtain ⟨hU, hsepU, _, hU_sub, _⟩ := hUV x
    have hxK : x.1 ∈ K := (hsdiff ▸ Or.inl x.2 : x.1 ∈ K \ {p}).1
    refine ⟨Or.inl rfl, ?_,
      union_subset (singleton_subset_iff.mpr x.2) (hU_sub.trans sdiff_subset)⟩
    exact (IsContinuum.union_of_areSeparated_compl hK (isContinuum_singleton_set x.1)
      (singleton_subset_iff.mpr hxK) hU hsepU).isCompact.isClosed
  let Lt : A → A → Prop := fun y x ↦ y.1 ∈ U x
  have hLt_M_sub : ∀ {y x : A}, Lt y x → M y ⊆ M x := by
    intro y x hyU
    obtain ⟨hUx, hsepUx, _, hUx_sub, hBpx⟩ := hUV x
    obtain ⟨hUy, hsepUy, _, _, _⟩ := hUV y
    have hxK : x.1 ∈ K := (hsdiff ▸ Or.inl x.2 : x.1 ∈ K \ {p}).1
    have hyx : y.1 ≠ x.1 := (hUx_sub hyU).2
    have hVx_conn : IsConnected (V x ∪ {x.1}) := by
      have h := IsConnected.union_of_areSeparated_compl_right hK.isConnected isConnected_singleton
        (singleton_subset_iff.mpr hxK) hUx hsepUx
      rwa [union_comm] at h
    have hVx_sub_Ky : V x ∪ {x.1} ⊆ K \ {y.1} := by
      rintro w (hwV | rfl)
      · refine ⟨(hUx ▸ Or.inr hwV : w ∈ K \ {x.1}).1, fun hwy ↦ ?_⟩
        exact Set.disjoint_left.mp hsepUx.disjoint (hwy ▸ hyU) hwV
      · exact ⟨hxK, hyx.symm⟩
    have hVx_sub_Vy : V x ∪ {x.1} ⊆ V y := by
      rcases IsConnected.subset_or_subset_of_areSeparated hVx_conn hsepUy
        (hUy ▸ hVx_sub_Ky) with h1 | h2
      · exfalso
        have hp_Uy : p ∈ U y := h1 (Or.inl (hBpx (Or.inr rfl)))
        exact Set.disjoint_left.mp hsepUy.disjoint hp_Uy ((hUV y).2.2.2.2 (Or.inr rfl))
      · exact h2
    have hMy_sub_Ux : M y ⊆ U x := by
      rintro z (rfl | hzUy)
      · exact hyU
      · have hzKy : z ∈ K \ {y.1} := hUy ▸ Or.inl hzUy
        have hznVy : z ∉ V y := fun hzVy ↦ Set.disjoint_left.mp hsepUy.disjoint hzUy hzVy
        have hznVx : z ∉ V x ∪ {x.1} := fun hz ↦ hznVy (hVx_sub_Vy hz)
        have hzx : z ≠ x.1 := fun hzx ↦ hznVx (Or.inr hzx)
        have hzKx : z ∈ K \ {x.1} := ⟨hzKy.1, hzx⟩
        rw [hUx] at hzKx
        exact hzKx.resolve_right fun hzVx ↦ hznVx (Or.inl hzVx)
    exact hMy_sub_Ux.trans subset_union_right
  have hLt_irrefl : ∀ x : A, ¬ Lt x x := fun x hx ↦ ((hUV x).2.2.2.1 hx).2 rfl
  have hLt_trans : ∀ {a b d : A}, Lt a b → Lt b d → Lt a d := by
    intro a b d hab hbd
    have ha_in : a.1 ∈ M d := hLt_M_sub hbd (hLt_M_sub hab (hM_props a).1)
    have had : a.1 ≠ d.1 := by
      rintro had_eq
      have had' : a = d := Subtype.ext had_eq
      subst had'
      have hb_in : b.1 ∈ M a := hLt_M_sub hbd (hM_props b).1
      rcases hb_in with hba | hbUa
      · exact hLt_irrefl a (Subtype.ext hba ▸ hbd)
      · -- `b.1 ∈ U a` and `a.1 ∈ U b`: `M a ⊆ U b` (from `Lt a b`), contradicting `a.1 ∈ M a`!
        have ha_Ub : a.1 ∈ U b := by
          have h := hLt_M_sub hab (hM_props a).1
          rcases h with hab_eq | haUb
          · exact False.elim (hLt_irrefl b (Subtype.ext hab_eq.symm ▸ hab))
          · exact haUb
        obtain ⟨hUb, hsepUb, _, _, _⟩ := hUV b
        have hbK : b.1 ∈ K := (hsdiff ▸ Or.inl b.2 : b.1 ∈ K \ {p}).1
        have hVb_conn : IsConnected (V b ∪ {b.1}) := by
          have h := IsConnected.union_of_areSeparated_compl_right hK.isConnected
            isConnected_singleton (singleton_subset_iff.mpr hbK) hUb hsepUb
          rwa [union_comm] at h
        have hVb_sub_Ka : V b ∪ {b.1} ⊆ K \ {a.1} := by
          rintro w (hwV | rfl)
          · refine ⟨(hUb ▸ Or.inr hwV : w ∈ K \ {b.1}).1, fun hwa ↦ ?_⟩
            exact Set.disjoint_left.mp hsepUb.disjoint (hwa ▸ ha_Ub) hwV
          · exact ⟨hbK, fun hba ↦ hLt_irrefl b (Subtype.ext hba ▸ hab)⟩
        have hb_Va : b.1 ∈ V a := by
          rcases IsConnected.subset_or_subset_of_areSeparated hVb_conn (hUV a).2.1
            ((hUV a).1 ▸ hVb_sub_Ka) with h1 | h2
          · exfalso
            exact Set.disjoint_left.mp (hUV a).2.1.disjoint
              (h1 (Or.inl ((hUV b).2.2.2.2 (Or.inr rfl)))) ((hUV a).2.2.2.2 (Or.inr rfl))
          · exact h2 (Or.inr rfl)
        exact Set.disjoint_left.mp (hUV a).2.1.disjoint hbd hb_Va
    exact ha_in.resolve_left had
  let instPO : PartialOrder A :=
    { le := fun a b ↦ b = a ∨ Lt b a
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        rintro a b d (rfl | hba) hbd
        · exact hbd
        · rcases hbd with rfl | hdb
          · exact Or.inr hba
          · exact Or.inr (hLt_trans hdb hba)
      le_antisymm := by
        rintro a b (rfl | hba) hbc
        · rfl
        · rcases hbc with rfl | hab
          · rfl
          · exact False.elim (hLt_irrefl a (hLt_trans hab hba)) }
  obtain ⟨a₀, ha₀A⟩ := hA_ne
  have : Nonempty A := ⟨⟨a₀, ha₀A⟩⟩
  obtain ⟨z₀, hz₀_max⟩ := @zorn_le_nonempty A instPO.toPreorder ‹Nonempty A›
    (fun C hchain hC_ne ↦ by
    have : Nonempty C := hC_ne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun elem : C ↦ M elem.1) := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      by_cases hab : a = b
      · subst hab; exact ⟨⟨a, ha⟩, Subset.rfl, Subset.rfl⟩
      · rcases hchain ha hb hab with (hba | hba) | (hab' | hab')
        · exact absurd hba.symm hab
        · exact ⟨⟨b, hb⟩, hLt_M_sub hba, Subset.rfl⟩
        · exact absurd hab' hab
        · exact ⟨⟨a, ha⟩, Subset.rfl, hLt_M_sub hab'⟩
    obtain ⟨z, hz_iInter⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun elem : C ↦ M elem.1) hdir
      (fun elem ↦ ⟨elem.1.1, (hM_props elem.1).1⟩)
      (fun elem ↦ hK.isCompact.of_isClosed_subset (hM_props elem.1).2.1
        ((hM_props elem.1).2.2.trans fun w hwA ↦
          (hsdiff ▸ Or.inl hwA : w ∈ K \ {p}).1))
      (fun elem ↦ (hM_props elem.1).2.1)
    by_cases hex_eq : ∃ x ∈ C, x.1 = z
    · obtain ⟨x, hxC, rfl⟩ := hex_eq
      refine ⟨x, fun y hyC ↦ ?_⟩
      by_cases hyx : y = x
      · exact Or.inl hyx.symm
      · rcases hchain hxC hyC (Ne.symm hyx) with (hyx' | hlt_yx) | (hxy' | hlt_xy)
        · exact absurd hyx' hyx
        · exfalso
          have hx_in_My : x.1 ∈ M y := mem_iInter.mp hz_iInter ⟨y, hyC⟩
          rcases hx_in_My with hxy | hxUy
          · exact hyx (Subtype.ext (mem_singleton_iff.mp hxy).symm)
          · exact hLt_irrefl x (hLt_trans hxUy hlt_yx)
        · exact absurd hxy'.symm hyx
        · exact Or.inr hlt_xy
    · push Not at hex_eq
      obtain ⟨elem₀, helem₀⟩ := hC_ne
      have hzA : z ∈ A := (hM_props elem₀).2.2 (mem_iInter.mp hz_iInter ⟨elem₀, helem₀⟩)
      refine ⟨⟨z, hzA⟩, fun x hxC ↦ Or.inr ?_⟩
      have hz_in : z ∈ M x := mem_iInter.mp hz_iInter ⟨x, hxC⟩
      exact hz_in.resolve_left (Ne.symm (hex_eq x hxC))
  )
  obtain ⟨y, hyU⟩ := (hUV z₀).2.2.1
  have hyA : y ∈ A := ((hUV z₀).2.2.2.1 hyU).1
  have hy_ge : instPO.le z₀ ⟨y, hyA⟩ := Or.inr hyU
  have hy_eq : (⟨y, hyA⟩ : A) = z₀ := instPO.le_antisymm _ _ (hz₀_max hy_ge) hy_ge
  exact ((hUV z₀).2.2.2.1 hyU).2 (congrArg Subtype.val hy_eq)

/-- **Nadler Theorem 6.17 (distinct non-cut point)**: in a Hausdorff space, for any nondegenerate
continuum `K` and any point `p ∈ K`, there exists a non-cut point `x ∈ K` with `x ≠ p`. -/
theorem IsContinuum.exists_ne_and_not_isCutPoint {K : Set X} (hK : IsContinuum K)
    (hnt : K.Nontrivial) {p : X} (hpK : p ∈ K) :
    ∃ x ∈ K, x ≠ p ∧ ¬ K.IsCutPoint x := by
  by_cases hcut_p : K.IsCutPoint p
  · rw [Set.isCutPoint_iff] at hcut_p
    obtain ⟨_, _, hnot_pre⟩ := hcut_p
    obtain ⟨A, B, hsdiff, hsep, hne₁, _⟩ :=
      exists_areSeparated_of_not_isPreconnected hnot_pre
    obtain ⟨x, hxA, hnot_cut⟩ :=
      IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union hK hpK hsdiff hne₁ hsep
    have hxKp : x ∈ K \ {p} := hsdiff ▸ Or.inl hxA
    exact ⟨x, hxKp.1, hxKp.2, hnot_cut⟩
  · obtain ⟨a, haK, b, hbK, hab⟩ := hnt
    obtain ⟨q, hqK, hqp⟩ : ∃ q ∈ K, q ≠ p := by
      by_cases hap : a = p
      · exact ⟨b, hbK, hap ▸ hab.symm⟩
      · exact ⟨a, haK, hap⟩
    by_cases hcut_q : K.IsCutPoint q
    · rw [Set.isCutPoint_iff] at hcut_q
      obtain ⟨_, _, hnot_pre⟩ := hcut_q
      obtain ⟨A₁, A₂, hsdiff_q, hsep_q, hne₁, hne₂⟩ :=
        exists_areSeparated_of_not_isPreconnected hnot_pre
      rcases (hsdiff_q ▸ ⟨hpK, hqp.symm⟩ : p ∈ A₁ ∪ A₂) with hpA₁ | hpA₂
      · obtain ⟨x, hxA₂, hnot_cut⟩ :=
          IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union hK
            hqK (hsdiff_q.trans (union_comm A₁ A₂)) hne₂ hsep_q.symm
        have hxKq : x ∈ K \ {q} := hsdiff_q ▸ Or.inr hxA₂
        refine ⟨x, hxKq.1, fun hxp ↦ ?_, hnot_cut⟩
        exact Set.disjoint_left.mp hsep_q.disjoint (hxp ▸ hpA₁) hxA₂
      · obtain ⟨x, hxA₁, hnot_cut⟩ :=
          IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union hK hqK hsdiff_q hne₁ hsep_q
        have hxKq : x ∈ K \ {q} := hsdiff_q ▸ Or.inl hxA₁
        refine ⟨x, hxKq.1, fun hxp ↦ ?_, hnot_cut⟩
        exact Set.disjoint_left.mp hsep_q.disjoint hxA₁ (hxp ▸ hpA₂)
    · exact ⟨q, hqK, hqp, hcut_q⟩

/-- **Nadler Theorem 6.17 (two non-cut points)**: every nondegenerate Hausdorff continuum
contains at least two distinct non-cut points. -/
theorem IsContinuum.exists_two_not_isCutPoint {K : Set X} (hK : IsContinuum K)
    (hnt : K.Nontrivial) :
    ∃ x y : X, x ∈ K ∧ y ∈ K ∧ x ≠ y ∧ ¬ K.IsCutPoint x ∧ ¬ K.IsCutPoint y := by
  obtain ⟨p, hpK⟩ := hK.nonempty
  obtain ⟨x, hxK, _, hx_not⟩ := IsContinuum.exists_ne_and_not_isCutPoint hK hnt hpK
  obtain ⟨y, hyK, hyx, hy_not⟩ := IsContinuum.exists_ne_and_not_isCutPoint hK hnt hxK
  exact ⟨x, y, hxK, hyK, hyx.symm, hx_not, hy_not⟩

end NonCutPoints

/-- Space-level form of Nadler Theorem 6.17: every nondegenerate compact connected Hausdorff space
has at least two distinct non-cut points (points whose complement is connected). -/
theorem exists_two_not_isCutPoint (X : Type*) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [Nontrivial X] :
    ∃ x y : X, x ≠ y ∧ IsConnected ({x}ᶜ : Set X) ∧ IsConnected ({y}ᶜ : Set X) := by
  have hK : IsContinuum (univ : Set X) := isContinuum_univ
  obtain ⟨x, y, _, _, hxy, hx_not, hy_not⟩ :=
    IsContinuum.exists_two_not_isCutPoint hK Set.nontrivial_univ
  have hx_conn : IsConnected ({x}ᶜ : Set X) := by
    rw [Set.isCutPoint_iff, ← compl_eq_univ_sdiff, not_and_or, not_and_or, not_not] at hx_not
    rcases hx_not with h | h | hpre
    · exact False.elim (h (mem_univ x))
    · exact False.elim (h isConnected_univ)
    · obtain ⟨z, hzx⟩ := exists_ne x
      exact ⟨⟨z, hzx⟩, hpre⟩
  have hy_conn : IsConnected ({y}ᶜ : Set X) := by
    rw [Set.isCutPoint_iff, ← compl_eq_univ_sdiff, not_and_or, not_and_or, not_not] at hy_not
    rcases hy_not with h | h | hpre
    · exact False.elim (h (mem_univ y))
    · exact False.elim (h isConnected_univ)
    · obtain ⟨z, hzy⟩ := exists_ne y
      exact ⟨⟨z, hzy⟩, hpre⟩
  exact ⟨x, y, hxy, hx_conn, hy_conn⟩

section PeanoArcConnectivity

/-- Small open connected neighborhood inside an open set in a locally connected metric space. -/
private lemma exists_isOpen_isConnected_small {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hUo : IsOpen U) {z : X} (hzU : z ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ z ∈ V ∧ closure V ⊆ U ∧ Metric.diam V < ε := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo z hzU
  let δ : ℝ := min (r / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by linarith)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le_ε : δ ≤ ε / 3 := min_le_right _ _
  obtain ⟨V, hV_sub, hVo, hzV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance z
      (Metric.ball z δ) (Metric.ball_mem_nhds z hδ_pos)
  refine ⟨V, hVo, hVc, hzV, ?_, ?_⟩
  · exact (closure_mono (hV_sub.trans Metric.ball_subset_closedBall)).trans
      ((Metric.isClosed_closedBall.closure_subset_iff.mpr Subset.rfl).trans
        ((Metric.closedBall_subset_ball hδ_lt_r).trans hr_sub))
  · have hdiam_le : Metric.diam V ≤ 2 * δ := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun u huV v hvV ↦ ?_
      have hu : dist u z < δ := Metric.mem_ball.mp (hV_sub huV)
      have hv : dist v z < δ := Metric.mem_ball.mp (hV_sub hvV)
      calc dist u v ≤ dist u z + dist z v := dist_triangle u z v
        _ = dist u z + dist v z := by rw [dist_comm z v]
        _ ≤ δ + δ := add_le_add hu.le hv.le
        _ = 2 * δ := by ring
    linarith

/-- Finite chain of small open connected sets joining any two points in an open connected set. -/
private lemma exists_chain_isOpen_isConnected {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U) {x y : X} (hxU : x ∈ U) (hyU : y ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (V : Fin (n + 1) → Set X),
      1 ≤ n ∧
      (∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧ closure (V i) ⊆ U ∧ Metric.diam (V i) < ε) ∧
      x ∈ V 0 ∧ y ∈ V (Fin.last n) ∧
      ∀ i : Fin n, (V i.castSucc ∩ V i.succ).Nonempty := by
  let S : Set X := {z ∈ U | ∃ (n : ℕ) (V : Fin (n + 1) → Set X),
    (∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧ closure (V i) ⊆ U ∧ Metric.diam (V i) < ε) ∧
    x ∈ V 0 ∧ z ∈ V (Fin.last n) ∧ ∀ i : Fin n, (V i.castSucc ∩ V i.succ).Nonempty}
  have hxS : x ∈ S := by
    obtain ⟨V₀, hVo, hVc, hxV₀, hcl, hdiam⟩ := exists_isOpen_isConnected_small hUo hxU hε
    exact ⟨hxU, 0, fun _ ↦ V₀, fun _ ↦ ⟨hVo, hVc, hcl, hdiam⟩, hxV₀, hxV₀, fun i ↦ Fin.elim0 i⟩
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨_, n, V, hV, hxV, hzV, hadj⟩
    refine Filter.mem_of_superset ((hV (Fin.last n)).1.mem_nhds hzV) fun w hwV ↦ ?_
    exact ⟨(hV (Fin.last n)).2.2.1 (subset_closure hwV), n, V, hV, hxV, hwV, hadj⟩
  have hUSo : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hznS⟩
    obtain ⟨W, hWo, hWc, hzW, hclW, hdiamW⟩ := exists_isOpen_isConnected_small hUo hzU hε
    refine Filter.mem_of_superset (hWo.mem_nhds hzW) fun w hwW ↦
      ⟨hclW (subset_closure hwW), fun hwS ↦ ?_⟩
    obtain ⟨_, n, V, hV, hxV, hwV, hadj⟩ := hwS
    let V' : Fin (n + 2) → Set X := Fin.snoc V W
    refine hznS ⟨hzU, n + 1, V', ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [V', Fin.snoc_last]; exact ⟨hWo, hWc, hclW, hdiamW⟩
      · intro j; simp only [V', Fin.snoc_castSucc]; exact hV j
    · change x ∈ V' (Fin.castSucc 0)
      simp only [V', Fin.snoc_castSucc]; exact hxV
    · simp only [V', Fin.snoc_last]; exact hzW
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [hlast]
        simp only [V', Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨w, hwV, hwW⟩
      · intro j
        have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
        rw [hsucc]
        simp only [V', Fin.snoc_castSucc]
        exact hadj j
  have hyS : y ∈ S := by
    by_contra hynS
    have hsub : U ⊆ S ∪ (U \ S) := fun w hwU ↦ by
      by_cases hwS : w ∈ S
      · exact Or.inl hwS
      · exact Or.inr ⟨hwU, hwS⟩
    obtain ⟨z, _, hzS, _, hznS⟩ := hUc.isPreconnected S (U \ S) hSo hUSo hsub
      ⟨x, hxU, hxS⟩ ⟨y, hyU, hyU, hynS⟩
    exact hznS hzS
  obtain ⟨_, n, V, hV, hxV, hyV, hadj⟩ := hyS
  by_cases hn : 1 ≤ n
  · exact ⟨n, V, hn, hV, hxV, hyV, hadj⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨1, fun _ ↦ V 0, le_rfl, fun _ ↦ hV 0, hxV, hyV, fun _ ↦ ⟨x, hxV, hxV⟩⟩

/-- Nested closed-interval chain of open connected sets for the Mazurkiewicz–Moore–Menger
construction. -/
private structure ChainLevel (X : Type*) [MetricSpace X] (U : Set X) (x y : X) (k : ℕ) where
  m : ℕ
  V : Fin (m + 1) → Set X
  a : Fin (m + 1) → ℝ
  b : Fin (m + 1) → ℝ
  hV : ∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧
    closure (V i) ⊆ U ∧ Metric.diam (V i) < (1 / 2 : ℝ) ^ k
  hx : x ∈ V 0
  hy : y ∈ V (Fin.last m)
  hadj : ∀ i : Fin m, (V i.castSucc ∩ V i.succ).Nonempty
  ha0 : a 0 = 0
  hb_last : b (Fin.last m) = 1
  hab : ∀ i, a i < b i
  hstep : ∀ i : Fin m, b i.castSucc = a i.succ
  hmesh : ∀ i, b i - a i ≤ (1 / 2 : ℝ) ^ k

private structure SubChain (X : Type*) [MetricSpace X] (U : Set X) (x y : X) (k : ℕ)
    (t₀ t₁ : ℝ) where
  len : ℕ
  hlen : 0 < len
  V : Fin len → Set X
  a : Fin len → ℝ
  b : Fin len → ℝ
  hV : ∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧
    closure (V i) ⊆ U ∧ Metric.diam (V i) < (1 / 2 : ℝ) ^ k
  hx : x ∈ V ⟨0, hlen⟩
  hy : y ∈ V ⟨len - 1, by omega⟩
  hadj : ∀ (i : ℕ) (hi : i + 1 < len), (V ⟨i, by omega⟩ ∩ V ⟨i + 1, hi⟩).Nonempty
  ha0 : a ⟨0, hlen⟩ = t₀
  hb_last : b ⟨len - 1, by omega⟩ = t₁
  hab : ∀ i, a i < b i
  hstep : ∀ (i : ℕ) (hi : i + 1 < len), b ⟨i, by omega⟩ = a ⟨i + 1, hi⟩
  hmesh : ∀ i, b i - a i ≤ (1 / 2 : ℝ) ^ k

private def SubChain.concat {X : Type*} [MetricSpace X] {U : Set X} {x y z : X} {k : ℕ}
    {t₀ t₁ t₂ : ℝ} (C₁ : SubChain X U x y k t₀ t₁) (C₂ : SubChain X U y z k t₁ t₂) :
    SubChain X U x z k t₀ t₂ where
  len := C₁.len + C₂.len
  hlen := Nat.add_pos_left C₁.hlen C₂.len
  V := Fin.append C₁.V C₂.V
  a := Fin.append C₁.a C₂.a
  b := Fin.append C₁.b C₂.b
  hV := fun i ↦ by
    by_cases hi : i.1 < C₁.len
    · have hi' : i = Fin.castAdd C₂.len ⟨i.1, hi⟩ := rfl
      rw [hi', Fin.append_left]
      exact C₁.hV ⟨i.1, hi⟩
    · have hi' : i = Fin.natAdd C₁.len ⟨i.1 - C₁.len, by have := i.2; omega⟩ := by
        ext; simp; omega
      rw [hi', Fin.append_right]
      exact C₂.hV ⟨i.1 - C₁.len, by have := i.2; omega⟩
  hx := by
    have h0 : (⟨0, Nat.add_pos_left C₁.hlen C₂.len⟩ : Fin (C₁.len + C₂.len)) =
        Fin.castAdd C₂.len ⟨0, C₁.hlen⟩ := rfl
    rw [h0, Fin.append_left]
    exact C₁.hx
  hy := by
    have h1len := C₁.hlen
    have h2len := C₂.hlen
    have hl : (⟨C₁.len + C₂.len - 1, by omega⟩ : Fin (C₁.len + C₂.len)) =
        Fin.natAdd C₁.len ⟨C₂.len - 1, by omega⟩ := by
      ext; simp; omega
    rw [hl, Fin.append_right]
    exact C₂.hy
  hadj := fun i hi ↦ by
    have h1len := C₁.hlen
    have h2len := C₂.hlen
    by_cases hi₁ : i + 1 < C₁.len
    · have h1 : (⟨i, by omega⟩ : Fin (C₁.len + C₂.len)) =
          Fin.castAdd C₂.len ⟨i, by omega⟩ := rfl
      have h2 : (⟨i + 1, hi⟩ : Fin (C₁.len + C₂.len)) =
          Fin.castAdd C₂.len ⟨i + 1, hi₁⟩ := rfl
      rw [h1, h2, Fin.append_left, Fin.append_left]
      exact C₁.hadj i hi₁
    · by_cases heq : i + 1 = C₁.len
      · have h1 : (⟨i, by omega⟩ : Fin (C₁.len + C₂.len)) =
            Fin.castAdd C₂.len ⟨C₁.len - 1, by omega⟩ := by ext; simp; omega
        have h2 : (⟨i + 1, hi⟩ : Fin (C₁.len + C₂.len)) =
            Fin.natAdd C₁.len ⟨0, h2len⟩ := by ext; simp; omega
        rw [h1, h2, Fin.append_left, Fin.append_right]
        exact ⟨y, C₁.hy, C₂.hx⟩
      · have h1 : (⟨i, by omega⟩ : Fin (C₁.len + C₂.len)) =
            Fin.natAdd C₁.len ⟨i - C₁.len, by omega⟩ := by ext; simp; omega
        have h2 : (⟨i + 1, hi⟩ : Fin (C₁.len + C₂.len)) =
            Fin.natAdd C₁.len ⟨i - C₁.len + 1, by omega⟩ := by ext; simp; omega
        rw [h1, h2, Fin.append_right, Fin.append_right]
        exact C₂.hadj (i - C₁.len) (by omega)
  ha0 := by
    have h0 : (⟨0, Nat.add_pos_left C₁.hlen C₂.len⟩ : Fin (C₁.len + C₂.len)) =
        Fin.castAdd C₂.len ⟨0, C₁.hlen⟩ := rfl
    rw [h0, Fin.append_left]
    exact C₁.ha0
  hb_last := by
    have h1len := C₁.hlen
    have h2len := C₂.hlen
    have hl : (⟨C₁.len + C₂.len - 1, by omega⟩ : Fin (C₁.len + C₂.len)) =
        Fin.natAdd C₁.len ⟨C₂.len - 1, by omega⟩ := by
      ext; simp; omega
    rw [hl, Fin.append_right]
    exact C₂.hb_last
  hab := fun i ↦ by
    by_cases hi : i.1 < C₁.len
    · have hi' : i = Fin.castAdd C₂.len ⟨i.1, hi⟩ := rfl
      rw [hi', Fin.append_left, Fin.append_left]
      exact C₁.hab ⟨i.1, hi⟩
    · have hi' : i = Fin.natAdd C₁.len ⟨i.1 - C₁.len, by have := i.2; omega⟩ := by
        ext; simp; omega
      rw [hi', Fin.append_right, Fin.append_right]
      exact C₂.hab ⟨i.1 - C₁.len, by have := i.2; omega⟩
  hstep := fun i hi ↦ by
    have h1len := C₁.hlen
    have h2len := C₂.hlen
    by_cases hi₁ : i + 1 < C₁.len
    · have h1 : (⟨i, by omega⟩ : Fin (C₁.len + C₂.len)) =
          Fin.castAdd C₂.len ⟨i, by omega⟩ := rfl
      have h2 : (⟨i + 1, hi⟩ : Fin (C₁.len + C₂.len)) =
          Fin.castAdd C₂.len ⟨i + 1, hi₁⟩ := rfl
      rw [h1, h2, Fin.append_left, Fin.append_left]
      exact C₁.hstep i hi₁
    · by_cases heq : i + 1 = C₁.len
      · have h1 : (⟨i, by omega⟩ : Fin (C₁.len + C₂.len)) =
            Fin.castAdd C₂.len ⟨C₁.len - 1, by omega⟩ := by ext; simp; omega
        have h2 : (⟨i + 1, hi⟩ : Fin (C₁.len + C₂.len)) =
            Fin.natAdd C₁.len ⟨0, h2len⟩ := by ext; simp; omega
        rw [h1, h2, Fin.append_left, Fin.append_right]
        exact C₁.hb_last.trans C₂.ha0.symm
      · have h1 : (⟨i, by omega⟩ : Fin (C₁.len + C₂.len)) =
            Fin.natAdd C₁.len ⟨i - C₁.len, by omega⟩ := by ext; simp; omega
        have h2 : (⟨i + 1, hi⟩ : Fin (C₁.len + C₂.len)) =
            Fin.natAdd C₁.len ⟨i - C₁.len + 1, by omega⟩ := by ext; simp; omega
        rw [h1, h2, Fin.append_right, Fin.append_right]
        exact C₂.hstep (i - C₁.len) (by omega)
  hmesh := fun i ↦ by
    by_cases hi : i.1 < C₁.len
    · have hi' : i = Fin.castAdd C₂.len ⟨i.1, hi⟩ := rfl
      rw [hi', Fin.append_left, Fin.append_left]
      exact C₁.hmesh ⟨i.1, hi⟩
    · have hi' : i = Fin.natAdd C₁.len ⟨i.1 - C₁.len, by have := i.2; omega⟩ := by
        ext; simp; omega
      rw [hi', Fin.append_right, Fin.append_right]
      exact C₂.hmesh ⟨i.1 - C₁.len, by have := i.2; omega⟩

private lemma exists_subChain {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W) {x y : X} (hxW : x ∈ W) (hyW : y ∈ W)
    {k : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hlen : t₁ - t₀ ≤ (1 / 2 : ℝ) ^ k) :
    Nonempty (SubChain X W x y (k + 1) t₀ t₁) := by
  have hε : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨n, V, hn1, hV, hxV, hyV, hadj⟩ := exists_chain_isOpen_isConnected hWo hWc hxW hyW hε
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let step : ℝ := (t₁ - t₀) / (n + 1 : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr ht) hn_pos
  refine ⟨{
    len := n + 1
    hlen := Nat.succ_pos n
    V := V
    a := fun i ↦ t₀ + (i.1 : ℝ) * step
    b := fun i ↦ t₀ + ((i.1 + 1 : ℕ) : ℝ) * step
    hV := hV
    hx := hxV
    hy := hyV
    hadj := fun i hi ↦ hadj ⟨i, by omega⟩
    ha0 := by simp
    hb_last := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, step]
      rw [mul_div_cancel₀ _ hn_pos.ne']
      ring
    hab := fun i ↦ by
      have : (i.1 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i.1
      nlinarith
    hstep := fun i _ ↦ by simp
    hmesh := fun i ↦ by
      have hdiff : t₀ + ((i.1 + 1 : ℕ) : ℝ) * step - (t₀ + (i.1 : ℝ) * step) = step := by
        push_cast; ring
      rw [hdiff]
      have hn2 : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hn1 1
      calc step = (t₁ - t₀) / (n + 1 : ℝ) := rfl
        _ ≤ ((1 / 2 : ℝ) ^ k) / 2 := div_le_div₀ (by positivity) hlen zero_lt_two hn2
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  }⟩

private lemma SubChain.a0_le {X : Type*} [MetricSpace X] {U : Set X} {x y : X} {k : ℕ}
    {t₀ t₁ : ℝ} (C : SubChain X U x y k t₀ t₁) (i : Fin C.len) :
    t₀ ≤ C.a i := by
  calc t₀ = C.a ⟨0, C.hlen⟩ := C.ha0.symm
    _ ≤ C.a i := by
      rcases i with ⟨i, hi⟩
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have h1 : C.a ⟨0, C.hlen⟩ ≤ C.a ⟨i, by omega⟩ := ih (by omega)
        have h2 : C.a ⟨i, by omega⟩ ≤ C.b ⟨i, by omega⟩ := (C.hab _).le
        have h3 : C.b ⟨i, by omega⟩ = C.a ⟨i + 1, hi⟩ := C.hstep i hi
        linarith

private lemma SubChain.b_le_t₁ {X : Type*} [MetricSpace X] {U : Set X} {x y : X} {k : ℕ}
    {t₀ t₁ : ℝ} (C : SubChain X U x y k t₀ t₁) (i : Fin C.len) :
    C.b i ≤ t₁ := by
  have hclen := C.hlen
  suffices h : ∀ d : ℕ, (hd : i.1 + d < C.len) → C.b i ≤ C.b ⟨i.1 + d, hd⟩ by
    have h' := h (C.len - 1 - i.1) (by omega)
    have heq : (⟨i.1 + (C.len - 1 - i.1), by omega⟩ : Fin C.len) =
        ⟨C.len - 1, by omega⟩ :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_sub_one_of_lt i.2))
    calc C.b i ≤ C.b ⟨i.1 + (C.len - 1 - i.1), by omega⟩ := h'
      _ = C.b ⟨C.len - 1, by omega⟩ := by rw [heq]
      _ = t₁ := C.hb_last
  intro d
  induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro hd
    have h1 : C.b i ≤ C.b ⟨i.1 + d, by omega⟩ := ih (by omega)
    have h2 : C.b ⟨i.1 + d, by omega⟩ = C.a ⟨i.1 + d + 1, hd⟩ :=
      C.hstep (i.1 + d) hd
    have h3 : C.a ⟨i.1 + d + 1, hd⟩ ≤ C.b ⟨i.1 + d + 1, hd⟩ := (C.hab _).le
    have h4 : C.b ⟨i.1 + d + 1, hd⟩ = C.b ⟨i.1 + (d + 1), hd⟩ :=
      congrArg C.b (Fin.ext (Nat.add_assoc i.1 d 1))
    linarith

private lemma SubChain.Icc_subset {X : Type*} [MetricSpace X] {U : Set X} {x y : X} {k : ℕ}
    {t₀ t₁ : ℝ} (C : SubChain X U x y k t₀ t₁) (i : Fin C.len) :
    Icc (C.a i) (C.b i) ⊆ Icc t₀ t₁ :=
  fun _ ht ↦ ⟨(C.a0_le i).trans ht.1, ht.2.trans (C.b_le_t₁ i)⟩

private lemma exists_refineChainLevel {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U : Set X} {x y : X} {k : ℕ} (L : ChainLevel X U x y k) :
    ∃ L' : ChainLevel X U x y (k + 1),
      ∀ i : Fin (L'.m + 1), ∃ j : Fin (L.m + 1),
        closure (L'.V i) ⊆ L.V j ∧ Icc (L'.a i) (L'.b i) ⊆ Icc (L.a j) (L.b j) := by
  let p : Fin (L.m + 2) → X := fun idx ↦
    if h0 : idx.1 = 0 then x
    else if hlast : idx.1 = L.m + 1 then y
    else (L.hadj ⟨idx.1 - 1, by omega⟩).choose
  have hp_left : ∀ j : Fin (L.m + 1), p j.castSucc ∈ L.V j := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp only [p, Fin.val_castSucc, Fin.val_zero, ↓reduceDIte]
      exact L.hx
    · simp only [p, Fin.val_castSucc, hj0, ↓reduceDIte, show j.1 ≠ L.m + 1 by omega]
      have hsucc : (⟨j.1 - 1, by omega⟩ : Fin L.m).succ = j := by ext; simp; omega
      convert (L.hadj ⟨j.1 - 1, by omega⟩).choose_spec.2 using 2
      exact hsucc.symm
  have hp_right : ∀ j : Fin (L.m + 1), p j.succ ∈ L.V j := by
    intro j
    by_cases hjlast : j.1 = L.m
    · simp only [p, Fin.val_succ, hjlast, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte]
      have hfl : j = Fin.last L.m := Fin.ext hjlast
      rw [hfl]; exact L.hy
    · simp only [p, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        show j.1 + 1 ≠ L.m + 1 by omega, Nat.add_sub_cancel]
      exact (L.hadj ⟨j.1, by omega⟩).choose_spec.1
  have hprefix : ∀ r : Fin (L.m + 1),
      ∃ C : SubChain X U x (p r.succ) (k + 1) 0 (L.b r),
        ∀ i : Fin C.len, ∃ j : Fin (L.m + 1),
          closure (C.V i) ⊆ L.V j ∧ Icc (C.a i) (C.b i) ⊆ Icc (L.a j) (L.b j) := by
    intro r
    rcases r with ⟨r, hr⟩
    induction r with
    | zero =>
      obtain ⟨C₀⟩ := exists_subChain (L.hV 0).1 (L.hV 0).2.1 (hp_left 0) (hp_right 0)
        (L.ha0 ▸ L.hab 0) (by simpa [L.ha0] using L.hmesh 0)
      refine ⟨{
        len := C₀.len
        hlen := C₀.hlen
        V := C₀.V
        a := C₀.a
        b := C₀.b
        hV := fun i ↦ let h := C₀.hV i
          ⟨h.1, h.2.1, h.2.2.1.trans (subset_closure.trans (L.hV 0).2.2.1), h.2.2.2⟩
        hx := C₀.hx
        hy := C₀.hy
        hadj := C₀.hadj
        ha0 := C₀.ha0
        hb_last := C₀.hb_last
        hab := C₀.hab
        hstep := C₀.hstep
        hmesh := C₀.hmesh
      }, fun i ↦ ⟨0, (C₀.hV i).2.2.1, by rw [L.ha0]; exact C₀.Icc_subset i⟩⟩
    | succ r ih =>
      let rPrev : Fin (L.m + 1) := ⟨r, by omega⟩
      let rCurr : Fin (L.m + 1) := ⟨r + 1, hr⟩
      obtain ⟨C₁, hC₁⟩ := ih (by omega)
      have hcast : rPrev.succ = rCurr.castSucc := by ext; rfl
      have hp_l' : p rPrev.succ ∈ L.V rCurr := Eq.mp (by rw [hcast]) (hp_left rCurr)
      obtain ⟨C₂⟩ := exists_subChain (L.hV rCurr).1 (L.hV rCurr).2.1
        hp_l' (hp_right rCurr) (L.hab rCurr) (L.hmesh rCurr)
      let C₂' : SubChain X U (p rPrev.succ) (p rCurr.succ) (k + 1) (L.b rPrev) (L.b rCurr) :=
        { len := C₂.len
          hlen := C₂.hlen
          V := C₂.V
          a := C₂.a
          b := C₂.b
          hV := fun i ↦ let h := C₂.hV i
            ⟨h.1, h.2.1, h.2.2.1.trans (subset_closure.trans (L.hV rCurr).2.2.1), h.2.2.2⟩
          hx := C₂.hx
          hy := C₂.hy
          hadj := C₂.hadj
          ha0 := C₂.ha0.trans (L.hstep ⟨r, by omega⟩).symm
          hb_last := C₂.hb_last
          hab := C₂.hab
          hstep := C₂.hstep
          hmesh := C₂.hmesh }
      refine ⟨C₁.concat C₂', fun i ↦ ?_⟩
      dsimp [SubChain.concat] at i ⊢
      have h2len := C₂'.hlen
      have hi_lt : i.1 < C₁.len + C₂'.len := i.2
      by_cases hi : i.1 < C₁.len
      · let i₁ : Fin C₁.len := ⟨i.1, hi⟩
        have hi_eq : i = Fin.castAdd C₂'.len i₁ := rfl
        rw [hi_eq, Fin.append_left, Fin.append_left, Fin.append_left]
        exact hC₁ i₁
      · let i₂ : Fin C₂'.len := ⟨i.1 - C₁.len, by omega⟩
        have hi_eq : i = Fin.natAdd C₁.len i₂ := by ext; simp [i₂]; omega
        rw [hi_eq, Fin.append_right, Fin.append_right, Fin.append_right]
        exact ⟨rCurr, (C₂.hV i₂).2.2.1, C₂.Icc_subset i₂⟩
  obtain ⟨Cfin, hCfin⟩ := hprefix (Fin.last L.m)
  have hy_eq : p (Fin.last L.m).succ = y := by
    simp only [p, Fin.val_succ, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte]
  have hm_eq : Cfin.len - 1 + 1 = Cfin.len := Nat.sub_add_cancel Cfin.hlen
  have hclen := Cfin.hlen
  let L' : ChainLevel X U x y (k + 1) :=
    { m := Cfin.len - 1
      V := fun i ↦ Cfin.V ⟨i.1, by omega⟩
      a := fun i ↦ Cfin.a ⟨i.1, by omega⟩
      b := fun i ↦ Cfin.b ⟨i.1, by omega⟩
      hV := fun i ↦ Cfin.hV ⟨i.1, by omega⟩
      hx := Cfin.hx
      hy := Set.mem_of_eq_of_mem hy_eq.symm Cfin.hy
      hadj := fun i ↦ Cfin.hadj i.1 (by omega)
      ha0 := Cfin.ha0
      hb_last := Cfin.hb_last.trans L.hb_last
      hab := fun i ↦ Cfin.hab ⟨i.1, by omega⟩
      hstep := fun i ↦ Cfin.hstep i.1 (by omega)
      hmesh := fun i ↦ Cfin.hmesh ⟨i.1, by omega⟩ }
  refine ⟨L', fun i ↦ ?_⟩
  dsimp [L'] at i
  exact hCfin ⟨i.1, by omega⟩

/-- **Mazurkiewicz–Moore–Menger theorem (path-connectedness)**: every open connected subset `U` of
a compact, connected, locally connected, second-countable Hausdorff space `X` is path-connected. -/
theorem isPathConnected_of_isOpen_isConnected_of_locallyConnectedSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U) :
    IsPathConnected U := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨x, hxU⟩ := hUc.nonempty
  refine ⟨x, hxU, fun y hyU ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact JoinedIn.refl hxU
  obtain ⟨n₀, V₀, _, hV₀, hx₀, hy₀, hadj₀⟩ :=
    exists_chain_isOpen_isConnected hUo hUc hxU hyU zero_lt_one
  have hn₀_pos : (0 : ℝ) < (n₀ + 1 : ℝ) := by positivity
  let L₀ : ChainLevel X U x y 0 :=
    { m := n₀
      V := V₀
      a := fun i ↦ (i.1 : ℝ) / (n₀ + 1 : ℝ)
      b := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) / (n₀ + 1 : ℝ)
      hV := fun i ↦ by simpa using hV₀ i
      hx := hx₀
      hy := hy₀
      hadj := hadj₀
      ha0 := by simp
      hb_last := by simp [div_self hn₀_pos.ne']
      hab := fun i ↦ by
        refine div_lt_div_of_pos_right ?_ hn₀_pos
        exact_mod_cast Nat.lt_succ_self i.1
      hstep := fun i ↦ by simp
      hmesh := fun i ↦ by
        rw [← sub_div]
        have hnum : (((i.1 + 1 : ℕ) : ℝ) - (i.1 : ℝ)) = 1 := by push_cast; ring
        rw [hnum, pow_zero]
        exact div_le_one_of_le₀ (by linarith) hn₀_pos.le }
  let step : (k : ℕ) → (prev : ChainLevel X U x y k) →
      {L' : ChainLevel X U x y (k + 1) //
        ∀ i : Fin (L'.m + 1), ∃ j : Fin (prev.m + 1),
          closure (L'.V i) ⊆ prev.V j ∧
          Icc (L'.a i) (L'.b i) ⊆ Icc (prev.a j) (prev.b j)} :=
    fun _ prev ↦ ⟨(exists_refineChainLevel prev).choose, (exists_refineChainLevel prev).choose_spec⟩
  let Lk : ∀ k : ℕ, ChainLevel X U x y k :=
    Nat.rec L₀ fun k prev ↦ (step k prev).1
  let F : ℕ → unitInterval → Set X := fun k t ↦
    ⋃ (i : Fin ((Lk k).m + 1)) (_ : (t : ℝ) ∈ Icc ((Lk k).a i) ((Lk k).b i)),
      closure ((Lk k).V i)
  have hF_cov : ∀ (k : ℕ) (t : unitInterval),
      ∃ i : Fin ((Lk k).m + 1), (t : ℝ) ∈ Icc ((Lk k).a i) ((Lk k).b i) := by
    intro k t
    suffices h : ∀ r : ℕ, (hr : r ≤ (Lk k).m) → (t : ℝ) ≤ (Lk k).b ⟨r, by omega⟩ →
        ∃ i : Fin ((Lk k).m + 1), (t : ℝ) ∈ Icc ((Lk k).a i) ((Lk k).b i) by
      exact h (Lk k).m le_rfl ((Lk k).hb_last ▸ t.2.2)
    intro r
    induction r with
    | zero =>
      intro _ ht0
      exact ⟨0, (Lk k).ha0 ▸ t.2.1, ht0⟩
    | succ r ih =>
      intro hr htr
      by_cases hprev : (t : ℝ) ≤ (Lk k).b ⟨r, by omega⟩
      · exact ih (by omega) hprev
      · push Not at hprev
        refine ⟨⟨r + 1, Nat.lt_succ_of_le hr⟩, ?_, htr⟩
        have hs := (Lk k).hstep ⟨r, by omega⟩
        exact hs ▸ hprev.le
  have hF_ne : ∀ k t, (F k t).Nonempty := by
    intro k t
    obtain ⟨i, hti⟩ := hF_cov k t
    obtain ⟨z, hz⟩ := ((Lk k).hV i).2.1.nonempty
    exact ⟨z, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hti, subset_closure hz⟩⟩⟩
  have hF_closed : ∀ k t, IsClosed (F k t) := fun k t ↦
    isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hF_mono : ∀ k t, F (k + 1) t ⊆ F k t := by
    intro k t z hz
    rw [mem_iUnion] at hz
    obtain ⟨i, hz⟩ := hz
    rw [mem_iUnion] at hz
    obtain ⟨hti, hzV⟩ := hz
    obtain ⟨j, hVj, hIccj⟩ := (step k (Lk k)).2 i
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hIccj hti, subset_closure (hVj hzV)⟩⟩
  have hF_diam : ∀ k t, Metric.diam (F k t) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k t
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
    rw [mem_iUnion] at hu hv
    obtain ⟨i₁, hu⟩ := hu; rw [mem_iUnion] at hu; obtain ⟨hti₁, huV⟩ := hu
    obtain ⟨i₂, hv⟩ := hv; rw [mem_iUnion] at hv; obtain ⟨hti₂, hvV⟩ := hv
    have hdiam_i : ∀ i : Fin ((Lk k).m + 1), Metric.diam (closure ((Lk k).V i)) ≤ (1 / 2 : ℝ) ^ k :=
      fun i ↦ by rw [Metric.diam_closure]; exact ((Lk k).hV i).2.2.2.le
    have hclose : i₁.1 ≤ i₂.1 + 1 ∧ i₂.1 ≤ i₁.1 + 1 := by
      have horder : ∀ {p q : Fin ((Lk k).m + 1)}, p.1 + 1 < q.1 → (Lk k).b p < (Lk k).a q := by
        intro p q hpq
        suffices h : ∀ d : ℕ, (hd : p.1 + 1 + d ≤ (Lk k).m) →
            (Lk k).b p ≤ (Lk k).a ⟨p.1 + 1 + d, by omega⟩ by
          let d := q.1 - (p.1 + 2)
          have hd_eq : p.1 + 1 + d + 1 = q.1 := by omega
          have h1 := h d (by omega)
          have h2 : (Lk k).a ⟨p.1 + 1 + d, by omega⟩ < (Lk k).b ⟨p.1 + 1 + d, by omega⟩ :=
            (Lk k).hab _
          have h3 : (Lk k).b ⟨p.1 + 1 + d, by omega⟩ = (Lk k).a q :=
            ((Lk k).hstep ⟨p.1 + 1 + d, by omega⟩).trans (congrArg (Lk k).a (Fin.ext hd_eq))
          linarith
        intro d
        induction d with
        | zero => intro _; exact ((Lk k).hstep ⟨p.1, by omega⟩).le
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : (Lk k).a ⟨p.1 + 1 + d, by omega⟩ ≤ (Lk k).b ⟨p.1 + 1 + d, by omega⟩ :=
            ((Lk k).hab _).le
          have h3 : (Lk k).b ⟨p.1 + 1 + d, by omega⟩ =
              (Lk k).a ⟨p.1 + 1 + d + 1, by omega⟩ := (Lk k).hstep ⟨p.1 + 1 + d, by omega⟩
          have h4 : (Lk k).a ⟨p.1 + 1 + d + 1, by omega⟩ =
              (Lk k).a ⟨p.1 + 1 + (d + 1), by omega⟩ :=
            congrArg (Lk k).a (Fin.ext (Nat.add_assoc (p.1 + 1) d 1))
          linarith
      constructor
      · by_contra hgt; push Not at hgt
        have := horder (p := i₂) (q := i₁) hgt
        linarith [hti₂.2, hti₁.1]
      · by_contra hgt; push Not at hgt
        have := horder (p := i₁) (q := i₂) hgt
        linarith [hti₁.2, hti₂.1]
    by_cases heq : i₁ = i₂
    · subst heq
      calc dist u v ≤ Metric.diam (closure ((Lk k).V i₁)) := Metric.dist_le_diam_of_mem
            (isClosed_closure.isCompact.isBounded) huV hvV
        _ ≤ (1 / 2 : ℝ) ^ k := hdiam_i i₁
        _ ≤ 2 * (1 / 2 : ℝ) ^ k := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
    · have hinter_ne : (closure ((Lk k).V i₁) ∩ closure ((Lk k).V i₂)).Nonempty := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
        · have hi₂_eq : i₂ = (⟨i₁.1, by omega⟩ : Fin (Lk k).m).succ := by ext; simp; omega
          have hi₁_eq : i₁ = (⟨i₁.1, by omega⟩ : Fin (Lk k).m).castSucc := by ext; rfl
          obtain ⟨w, hw1, hw2⟩ := (Lk k).hadj ⟨i₁.1, by omega⟩
          exact ⟨w, hi₁_eq ▸ subset_closure hw1, hi₂_eq ▸ subset_closure hw2⟩
        · have hi₁_eq : i₁ = (⟨i₂.1, by omega⟩ : Fin (Lk k).m).succ := by ext; simp; omega
          have hi₂_eq : i₂ = (⟨i₂.1, by omega⟩ : Fin (Lk k).m).castSucc := by ext; rfl
          obtain ⟨w, hw2, hw1⟩ := (Lk k).hadj ⟨i₂.1, by omega⟩
          exact ⟨w, hi₁_eq ▸ subset_closure hw1, hi₂_eq ▸ subset_closure hw2⟩
      obtain ⟨w, hw1, hw2⟩ := hinter_ne
      have hbnd : ∀ i : Fin ((Lk k).m + 1), Bornology.IsBounded (closure ((Lk k).V i)) := fun _ ↦
        isClosed_closure.isCompact.isBounded
      calc dist u v ≤ dist u w + dist w v := dist_triangle u w v
        _ ≤ Metric.diam (closure ((Lk k).V i₁)) + Metric.diam (closure ((Lk k).V i₂)) :=
            add_le_add (Metric.dist_le_diam_of_mem (hbnd i₁) huV hw1)
              (Metric.dist_le_diam_of_mem (hbnd i₂) hw2 hvV)
        _ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := add_le_add (hdiam_i i₁) (hdiam_i i₂)
        _ = 2 * (1 / 2 : ℝ) ^ k := by ring
  have hF_iInter : ∀ t : unitInterval, (⋂ k : ℕ, F k t).Nonempty := fun t ↦
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k ↦ F k t) (fun k ↦ hF_mono k t) (fun k ↦ hF_ne k t)
      ((hF_closed 0 t).isCompact) (fun k ↦ hF_closed k t)
  let γX : unitInterval → X := fun t ↦ (hF_iInter t).choose
  have hγX_mem : ∀ k t, γX t ∈ F k t := fun k t ↦ mem_iInter.mp (hF_iInter t).choose_spec k
  have hγX_U : ∀ t : unitInterval, γX t ∈ U := by
    intro t
    have h0 := hγX_mem 0 t
    rw [mem_iUnion] at h0; obtain ⟨i, h0⟩ := h0
    rw [mem_iUnion] at h0; obtain ⟨_, hiV⟩ := h0
    exact ((Lk 0).hV i).2.2.1 hiV
  have hγX_cont : Continuous γX := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let bad : Set unitInterval :=
      ⋃ (i : Fin ((Lk k).m + 1)) (_ : (t₀ : ℝ) ∉ Icc ((Lk k).a i) ((Lk k).b i)),
        Subtype.val ⁻¹' Icc ((Lk k).a i) ((Lk k).b i)
    have hbad_closed : IsClosed bad :=
      isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦
        isClosed_Icc.preimage continuous_subtype_val
    have ht₀_not_bad : t₀ ∉ bad := by
      simp only [bad, mem_iUnion, mem_preimage, not_exists]
      intro i hi ht₀_in; exact hi ht₀_in
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hbad_closed.isOpen_compl t₀ ht₀_not_bad
    refine ⟨δ, hδ_pos, fun t ht_dist ↦ ?_⟩
    have ht_not_bad : t ∉ bad := hδ_ball (Metric.mem_ball.mpr ht_dist)
    obtain ⟨i, hti⟩ := hF_cov k t
    have ht₀i : (t₀ : ℝ) ∈ Icc ((Lk k).a i) ((Lk k).b i) := by
      by_contra ht₀_not
      exact ht_not_bad (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨ht₀_not, hti⟩⟩)
    have hbnd : Bornology.IsBounded (F k t) := (hF_closed k t).isCompact.isBounded
    have hw_mem : ∃ w, w ∈ F k t ∧ w ∈ F k t₀ := by
      obtain ⟨w, hw⟩ := ((Lk k).hV i).2.1.nonempty
      exact ⟨w, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hti, subset_closure hw⟩⟩,
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨ht₀i, subset_closure hw⟩⟩⟩
    obtain ⟨w, hwt, hwt₀⟩ := hw_mem
    have hbnd₀ : Bornology.IsBounded (F k t₀) := (hF_closed k t₀).isCompact.isBounded
    calc dist (γX t) (γX t₀) ≤ dist (γX t) w + dist w (γX t₀) := dist_triangle _ _ _
      _ ≤ Metric.diam (F k t) + Metric.diam (F k t₀) :=
          add_le_add (Metric.dist_le_diam_of_mem hbnd (hγX_mem k t) hwt)
            (Metric.dist_le_diam_of_mem hbnd₀ hwt₀ (hγX_mem k t₀))
      _ ≤ 2 * (1 / 2 : ℝ) ^ k + 2 * (1 / 2 : ℝ) ^ k :=
          add_le_add (hF_diam k t) (hF_diam k t₀)
      _ < ε := by linarith
  have hγX_zero : γX 0 = x := by
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hx_mem : x ∈ F k 0 := mem_iUnion.mpr ⟨0, mem_iUnion.mpr
      ⟨⟨by rw [Set.Icc.coe_zero, (Lk k).ha0],
        by rw [Set.Icc.coe_zero, ← (Lk k).ha0]; exact ((Lk k).hab 0).le⟩,
        subset_closure (Lk k).hx⟩⟩
    have hbnd : Bornology.IsBounded (F k 0) := (hF_closed k 0).isCompact.isBounded
    calc dist (γX 0) x ≤ Metric.diam (F k 0) :=
          Metric.dist_le_diam_of_mem hbnd (hγX_mem k 0) hx_mem
      _ ≤ 2 * (1 / 2 : ℝ) ^ k := hF_diam k 0
      _ ≤ 0 + ε := by linarith
  have hγX_one : γX 1 = y := by
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hy_mem : y ∈ F k 1 := mem_iUnion.mpr ⟨Fin.last (Lk k).m, mem_iUnion.mpr
      ⟨⟨by rw [Set.Icc.coe_one, ← (Lk k).hb_last]; exact ((Lk k).hab _).le,
        by rw [Set.Icc.coe_one, (Lk k).hb_last]⟩,
        subset_closure (Lk k).hy⟩⟩
    have hbnd : Bornology.IsBounded (F k 1) := (hF_closed k 1).isCompact.isBounded
    calc dist (γX 1) y ≤ Metric.diam (F k 1) :=
          Metric.dist_le_diam_of_mem hbnd (hγX_mem k 1) hy_mem
      _ ≤ 2 * (1 / 2 : ℝ) ^ k := hF_diam k 1
      _ ≤ 0 + ε := by linarith
  exact ⟨⟨⟨fun t ↦ γX t, hγX_cont⟩, hγX_zero, hγX_one⟩, hγX_U⟩

/-- **Mazurkiewicz–Moore–Menger theorem (arcwise connectedness)**: any two distinct points `x ≠ y`
in an open connected subset `U` of a compact, connected, locally connected, second-countable
Hausdorff space `X` can be joined by an arc `A ⊆ U`. -/
theorem exists_isArcBetween_of_isOpen_isConnected_of_locallyConnectedSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U)
    {x y : X} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) :
    ∃ A ⊆ U, IsArcBetween A x y := by
  obtain ⟨z₀, hz₀U, hjoin⟩ :=
    isPathConnected_of_isOpen_isConnected_of_locallyConnectedSpace hUo hUc
  obtain ⟨γ, hγU⟩ := (hjoin hxU).symm.trans (hjoin hyU)
  obtain ⟨α, hinj, hrng⟩ := Path.exists_injective_of_ne hxy γ
  refine ⟨range α, hrng.trans ?_, α, (α.continuous.isClosedEmbedding hinj).isEmbedding, rfl,
    α.source, α.target⟩
  rintro _ ⟨t, rfl⟩
  exact hγU t

end PeanoArcConnectivity

end PaperLib.Topology

end

