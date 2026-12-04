/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.OrientedMatroid.CovectorAxioms

/-!
# Inverse Cryptomorphism from Covector Complexes to Signed-Circuit Oriented Matroids

This module constructs the signed-circuit oriented matroid
`PaperLib.CovectorComplex.toSignedMatroid` associated to any finite oriented matroid
`L : CovectorComplex E` via its minimal nonzero covectors, and proves the round-trip inverse
cryptomorphism identities with `OrientedMatroid.SignedMatroid.toCovectorComplex`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CovectorComplex.IsMinimalCovector`: minimal nonzero covectors of a covector complex.
- `PaperLib.CovectorComplex.toCocircuitSignedMatroid`,
  `PaperLib.CovectorComplex.toSignedMatroid`: the cocircuit and primal signed-circuit oriented
  matroids induced by a finite covector-complex oriented matroid.

## Main results

- `PaperLib.CovectorComplex.isMinimalCovector_iff`,
  `PaperLib.CovectorComplex.IsMinimalCovector.neg`: characterization and sign-reversal invariance
  of minimal nonzero covectors.
- `PaperLib.CovectorComplex.exists_isMinimalCovector_le`,
  `PaperLib.CovectorComplex.conformal_decomp`: conformal minimal-covector existence and conformal
  decomposition in finite oriented matroids.
- `PaperLib.CovectorComplex.toCocircuitSignedMatroid_ground`,
  `PaperLib.CovectorComplex.toCocircuitSignedMatroid_isCircuit_iff`,
  `PaperLib.CovectorComplex.toSignedMatroid_ground`,
  `PaperLib.CovectorComplex.toSignedMatroid_isCocircuit_iff`: ground-set, circuit, and cocircuit
  identifications.
- `PaperLib.CovectorComplex.toSignedMatroid_toCovectorComplex`,
  `PaperLib.OrientedMatroid.SignedMatroid.toCovectorComplex_toSignedMatroid`: both round-trip
  inverse cryptomorphism identities.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, and G. M. Ziegler, *Oriented Matroids*,
  2nd ed., Encyclopedia of Mathematics and its Applications **46**, Cambridge University Press,
  1999, Chapter 3 (Section 3.7).
* H.-J. Bandelt, V. Chepoi, and K. Knauer, *COMs: Complexes of oriented matroids*, J. Combin.
  Theory Ser. A **156** (2018), 195–237.
* J. Folkman and J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B **25** (1978),
  199–236.
* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 9780198566946.

## Tags

oriented matroid, covector complex, signed circuit, conformal decomposition, cryptomorphism
-/

public section

namespace PaperLib

open PaperLib.CovectorComplex (comp comp_apply_of_ne_zero comp_apply_of_zero mem_covectors_iff
  mem_separator mem_support separator separator_subset_support_left
  separator_subset_support_right support support_neg)
open _root_.OrientedMatroid (SignedMatroid SignedSet)

namespace CovectorComplex

section InverseCryptomorphism

variable {E : Type*}

/-- A sign vector `D : E → SignType` is a **minimal nonzero covector** of `L : CovectorComplex E`
if `D ∈ L`, `D ≠ 0`, and no nonzero covector of `L` has strictly smaller support. -/
def IsMinimalCovector (L : PaperLib.CovectorComplex E) (D : E → SignType) : Prop :=
  D ∈ L ∧ D ≠ 0 ∧ ∀ X ∈ L, X ≠ 0 → support X ⊆ support D → support X = support D

/-- Definitional unfolding of `PaperLib.CovectorComplex.IsMinimalCovector`. -/
theorem isMinimalCovector_def (L : PaperLib.CovectorComplex E) (D : E → SignType) :
    IsMinimalCovector L D =
      (D ∈ L ∧ D ≠ 0 ∧ ∀ X ∈ L, X ≠ 0 → support X ⊆ support D → support X = support D) := by
  rw [IsMinimalCovector]

/-- Characterization of minimal nonzero covectors of `L`. -/
theorem isMinimalCovector_iff {L : PaperLib.CovectorComplex E} {D : E → SignType} :
    IsMinimalCovector L D ↔
      D ∈ L ∧ D ≠ 0 ∧ ∀ X ∈ L, X ≠ 0 → support X ⊆ support D → support X = support D := by
  rw [isMinimalCovector_def]

/-- Negation preserves minimal nonzero covectors in any oriented matroid `L`. -/
theorem IsMinimalCovector.neg {L : PaperLib.CovectorComplex E} (hL : L.IsOrientedMatroid)
    {D : E → SignType} (hD : IsMinimalCovector L D) : IsMinimalCovector L (-D) := by
  rw [isMinimalCovector_iff] at hD ⊢
  exact ⟨hL.neg_mem hD.1, fun h ↦ hD.2.1 (by simpa using congrArg Neg.neg h),
    fun X hX hX0 h ↦ by
      simpa [support_neg] using hD.2.2 X hX hX0 (by simpa [support_neg] using h)⟩

private lemma eq_of_support_subset_of_sep_empty {X Y : E → SignType}
    (hsub : support Y ⊆ support X) (hsep : separator X Y = ∅) :
    ∀ g, Y g ≠ 0 → Y g = X g :=
  fun g hgY ↦ by_contra fun hne ↦ Set.notMem_empty g (hsep ▸
    ⟨(by decide : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → b ≠ a → a = -b) _ _ (hsub hgY) hgY hne,
      hsub hgY⟩)

private lemma exists_sep_empty_preserving [Finite E] (L : PaperLib.CovectorComplex E)
    (P : (E → SignType) → Prop) {X U₀ : E → SignType} (hX : X ∈ L) (hU₀L : U₀ ∈ L)
    (hP₀ : P U₀) (hstep : ∀ U ∈ L, P U → ∀ k ∈ separator X U, ∀ W ∈ L,
      W k = 0 → (∀ f ∉ separator X U, W f = comp X U f) → P W) :
    ∃ U ∈ L, P U ∧ separator X U = ∅ := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨U, hUm, hUmin⟩ := (Finset.univ.filter fun W ↦ W ∈ L ∧ P W).exists_min_image
    (fun W ↦ (separator X W).ncard) ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ U₀, hU₀L, hP₀⟩⟩
  obtain ⟨hUL, hPU⟩ := (Finset.mem_filter.mp hUm).2
  refine ⟨U, hUL, hPU, by_contra fun hne ↦ ?_⟩
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨W, hWL, hWf, hWout⟩ := L.strongElimination X hX U hUL f hf
  have hWs : separator X W ⊆ separator X U \ {f} := fun g hg ↦ ⟨by_contra fun h ↦ hg.2 <| by
      have h1 := hWout g h
      rw [comp_apply_of_ne_zero U hg.2, hg.1] at h1
      rw [hg.1, SignType.self_eq_neg_iff.mp h1, neg_zero],
    fun h ↦ hg.2 (by rw [hg.1, Set.mem_singleton_iff.mp h, hWf, neg_zero])⟩
  have hlt : (separator X W).ncard < (separator X U).ncard :=
    (Set.ncard_le_ncard hWs (Set.toFinite _)).trans_lt <| by
      have := Set.ncard_sdiff_singleton_add_one hf (Set.toFinite (separator X U)); omega
  exact absurd (hUmin W (Finset.mem_filter.mpr
    ⟨Finset.mem_univ W, hWL, hstep U hUL hPU f hf W hWL hWf hWout⟩)) (not_le_of_gt hlt)

private lemma support_ssubset_of_strongElim {X U W : E → SignType} {f : E}
    (hf : f ∈ separator X U) (hUsub : support U ⊆ support X) (hWf : W f = 0)
    (hWout : ∀ g ∉ separator X U, W g = comp X U g) : support W ⊂ support X := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun g hgW ↦ ?_,
    fun hEq ↦ (hEq ▸ separator_subset_support_left X U hf) hWf⟩
  by_cases hgS : g ∈ separator X U
  · exact separator_subset_support_left X U hgS
  · rw [mem_support, hWout g hgS] at hgW
    exact if hXg : X g = 0 then hUsub (by rwa [comp_apply_of_zero U hXg] at hgW) else hXg

private lemma exists_conformal_smaller_of_ssubset {L : PaperLib.CovectorComplex E} [Finite E]
    {X Z : E → SignType} (hX : X ∈ L) (hZ : Z ∈ L) (hZ0 : Z ≠ 0)
    (hss : support Z ⊂ support X) :
    ∃ Y ∈ L, Y ≠ 0 ∧ support Y ⊂ support X ∧ ∀ g, Y g ≠ 0 → Y g = X g := by
  obtain ⟨Y, hYL, ⟨hY0, hYss⟩, hsep⟩ := exists_sep_empty_preserving L
    (fun W ↦ W ≠ 0 ∧ support W ⊂ support X) hX hZ ⟨hZ0, hss⟩
    fun U _ ⟨_, hUss⟩ f hf W _ hWf hWout ↦
      let ⟨g₀, hg₀X, hg₀U⟩ := Set.exists_of_ssubset hUss
      have hWg₀ := (hWout g₀ fun h ↦ hg₀U (separator_subset_support_right X U h)).trans
        (comp_apply_of_ne_zero U hg₀X)
      ⟨fun h ↦ hg₀X (by rw [← hWg₀, h, Pi.zero_apply]),
        support_ssubset_of_strongElim hf hUss.subset hWf hWout⟩
  exact ⟨Y, hYL, hY0, hYss, eq_of_support_subset_of_sep_empty hYss.subset hsep⟩

/-- Every nonzero covector `X` in an oriented matroid `L : CovectorComplex E` (`[Finite E]`) lies
above a minimal nonzero covector `D` (`D ≤ X`) containing any prescribed `e ∈ support X`. -/
theorem exists_isMinimalCovector_le {L : PaperLib.CovectorComplex E} [Finite E]
    (hL : L.IsOrientedMatroid) {X : E → SignType} (hX : X ∈ L) {e : E} (he : X e ≠ 0) :
    ∃ D : E → SignType, IsMinimalCovector L D ∧ D e = X e ∧ ∀ g, D g ≠ 0 → D g = X g := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  -- Step 1: Choose `Y ∈ L` below `X` with `Y e = X e` minimizing `|support Y|`.
  let S := Finset.univ.filter fun Y : E → SignType ↦ Y ∈ L ∧ Y e = X e ∧ ∀ g, Y g ≠ 0 → Y g = X g
  obtain ⟨Y, hYm, hYmin⟩ := S.exists_min_image (fun Y ↦ (support Y).ncard)
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX, rfl, fun _ _ ↦ rfl⟩⟩
  obtain ⟨hYL, hYe, hYle⟩ := (Finset.mem_filter.mp hYm).2
  refine ⟨Y, isMinimalCovector_iff.mpr ⟨hYL, fun h ↦ he (by rw [← hYe, h, Pi.zero_apply]),
    fun Z hZ hZ0 hZsub ↦ by_contra fun hne ↦ ?_⟩, hYe, hYle⟩
  -- Step 2: From `support Z ⊂ support Y`, produce a strictly smaller conformal `W₀ ≤ Y`.
  obtain ⟨W₀, hW₀L, hW₀0, hW₀ss, hW₀le⟩ :=
    exists_conformal_smaller_of_ssubset hYL hZ hZ0 (Set.ssubset_iff_subset_ne.mpr ⟨hZsub, hne⟩)
  by_cases heW₀ : W₀ e ≠ 0
  · exact absurd (hYmin W₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ W₀, hW₀L,
      (hW₀le e heW₀).trans hYe, fun g hg ↦ (hW₀le g hg).trans
        (hYle g fun h0 ↦ hg (by have h := hW₀le g hg; rwa [h0] at h))⟩))
      (not_le_of_gt (Set.ncard_lt_ncard hW₀ss (Set.toFinite _)))
  · -- Step 3: When `W₀ e = 0`, eliminate `Y` against `-W₀` and iterate against `Y` to keep `e`.
    obtain ⟨f, hfW₀⟩ := Function.ne_iff.mp hW₀0
    have hfsep : f ∈ separator Y (-W₀) := ⟨by simp [hW₀le f hfW₀], hW₀le f hfW₀ ▸ hfW₀⟩
    obtain ⟨U₀, hU₀L, hU₀f, hU₀out⟩ :=
      L.strongElimination Y hYL (-W₀) (hL.neg_mem hW₀L) f hfsep
    have heU₀ : U₀ e = X e := by
      rw [hU₀out e fun h ↦ h.2 (by simp [h.1, not_not.mp heW₀]),
        comp_apply_of_ne_zero (-W₀) (hYe.symm ▸ he), hYe]
    obtain ⟨U, hUL, ⟨hUe, hUss⟩, hUsep⟩ := exists_sep_empty_preserving L
      (fun W ↦ W e = X e ∧ support W ⊂ support Y) hYL hU₀L
      ⟨heU₀, support_ssubset_of_strongElim hfsep
        (by simpa [support_neg] using hW₀ss.subset) hU₀f hU₀out⟩
      fun V _ ⟨hVe, hVss⟩ k hk W _ hWk hWout ↦ ⟨by
        have he_not : e ∉ separator Y V := fun h ↦ he <|
          SignType.self_eq_neg_iff.mp (hYe.symm.trans (h.1.trans (congrArg Neg.neg hVe)))
        rw [hWout e he_not, comp_apply_of_ne_zero V (hYe.symm ▸ he), hYe],
        support_ssubset_of_strongElim hk hVss.subset hWk hWout⟩
    have hUYle := eq_of_support_subset_of_sep_empty hUss.subset hUsep
    exact absurd (hYmin U (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hUL, hUe, fun g hg ↦
        (hUYle g hg).trans (hYle g (hUYle g hg ▸ hg))⟩))
      (not_le_of_gt (Set.ncard_lt_ncard hUss (Set.toFinite _)))

/-- **Conformal Decomposition** in any finite oriented matroid `L : CovectorComplex E`: every
nonzero covector `X ∈ L` decomposes as `X = comp D X'` for a minimal nonzero covector `D`
conformal with `X` and a covector `X' ∈ L` of strictly smaller support. -/
theorem conformal_decomp {L : PaperLib.CovectorComplex E} [Finite E] (hL : L.IsOrientedMatroid)
    {X : E → SignType} (hX : X ∈ L) (hX0 : X ≠ 0) :
    ∃ D : E → SignType, IsMinimalCovector L D ∧ ∃ X' ∈ L,
      (∀ g, D g ≠ 0 → D g = X g) ∧ support X' ⊂ support X ∧ X = comp D X' := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hX0
  obtain ⟨D, hD, hDe, hDle⟩ := exists_isMinimalCovector_le hL hX he
  have hsep : separator X (-D) = support D := by
    ext g; simp only [mem_separator, Pi.neg_apply, neg_neg, mem_support]
    exact ⟨fun ⟨h1, h2⟩ hD0 ↦ h2 (h1.trans hD0), fun hg ↦ ⟨(hDle g hg).symm, hDle g hg ▸ hg⟩⟩
  have hesep : e ∈ separator X (-D) := hsep ▸ by rw [mem_support, hDe]; exact he
  obtain ⟨X', hX', hX'e, hX'out⟩ := L.strongElimination X hX (-D) (hL.neg_mem hD.1) e hesep
  refine ⟨D, hD, X', hX', hDle, support_ssubset_of_strongElim hesep
    (by rw [support_neg]; exact fun g (hg : D g ≠ 0) ↦ (hDle g hg ▸ hg : X g ≠ 0))
    hX'e hX'out, funext fun g ↦ ?_⟩
  by_cases hgD : D g = 0
  · rw [comp_apply_of_zero X' hgD, hX'out g fun h ↦ (hsep ▸ h) hgD]
    by_cases hXg : X g = 0 <;> simp [hXg, hgD]
  · rw [comp_apply_of_ne_zero X' hgD, hDle g hgD]

private lemma strongElim_zero_imp_opp {A B Z : E → SignType}
    (hZ0 : Z = 0) (hZout : ∀ g ∉ separator A B, Z g = comp A B g) : A = -B := funext fun g ↦ by
  by_cases hgS : g ∈ separator A B
  · exact hgS.1
  · have hg0 := hZout g hgS; rw [hZ0, Pi.zero_apply] at hg0
    by_cases h1g : A g = 0
    · rw [comp_apply_of_zero B h1g] at hg0; rw [Pi.neg_apply, ← hg0, h1g, neg_zero]
    · rw [comp_apply_of_ne_zero B h1g] at hg0; exact (h1g hg0.symm).elim

private lemma elim_mem_of_le_strongElim {D₁ D₂ : SignedSet E}
    {D₃ Z : E → SignType} {e g : E} (hZe : Z e = 0)
    (hZout : ∀ f ∉ separator D₁.toSignFun D₂.toSignFun, Z f = comp D₁.toSignFun D₂.toSignFun f)
    (hD₃le : ∀ x, D₃ x ≠ 0 → D₃ x = Z x) {s : SignType} (hs : s ≠ 0) (hg : D₃ g = s) :
    (D₁.toSignFun g = s ∨ D₂.toSignFun g = s) ∧ g ≠ e := by
  have hgZ : Z g = s := (hD₃le g (by rw [hg]; exact hs)).symm.trans hg
  refine ⟨?_, fun hge ↦ hs (by rw [← hgZ, hge, hZe])⟩
  by_cases hgS : g ∈ separator D₁.toSignFun D₂.toSignFun
  · exact (by decide : ∀ a b c : SignType, a = -b → a ≠ 0 → c ≠ 0 → a = c ∨ b = c)
      _ _ _ hgS.1 hgS.2 hs
  · rw [hZout g hgS] at hgZ; by_cases h1g : D₁.toSignFun g = 0
    · rw [comp_apply_of_zero _ h1g] at hgZ; exact Or.inr hgZ
    · rw [comp_apply_of_ne_zero _ h1g] at hgZ; exact Or.inl hgZ

/-- The **cocircuit signed matroid** `PaperLib.CovectorComplex.toCocircuitSignedMatroid L hL` of a
finite oriented matroid `L : CovectorComplex E`, whose signed circuits are the minimal nonzero
covectors of `L`. -/
def toCocircuitSignedMatroid (L : PaperLib.CovectorComplex E) [Finite E]
    (hL : L.IsOrientedMatroid) : SignedMatroid E where
  E := Set.univ
  finite_ground := Set.finite_univ
  IsCircuit D := IsMinimalCovector L D.toSignFun
  subset_ground _ _ := Set.subset_univ _
  not_isCircuit_empty h := h.2.1 SignedSet.toSignFun_empty
  isCircuit_neg D hD := by rw [SignedSet.toSignFun_neg]; exact hD.neg hL
  eq_or_eq_neg_of_subset D₁ D₂ h₁ h₂ hsub := by
    have hsupp : support D₁.toSignFun = support D₂.toSignFun := h₂.2.2 D₁.toSignFun h₁.1 h₁.2.1
      (by simpa [SignedSet.support_toSignFun] using hsub)
    by_cases hneg : D₁ = -D₂
    · exact Or.inr hneg
    · have hneg' : D₁.toSignFun ≠ -D₂.toSignFun := fun h ↦
        hneg (SignedSet.toSignFun_injective (h.trans (D₂.toSignFun_neg).symm))
      obtain ⟨e, he⟩ : ∃ e ∈ support D₁.toSignFun, D₁.toSignFun e = D₂.toSignFun e := by
        by_contra! hall; apply hneg'; ext g; by_cases hg : g ∈ support D₁.toSignFun
        · exact (by decide : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a ≠ b → a = -b)
            _ _ hg (show g ∈ support D₂.toSignFun from hsupp ▸ hg) (hall g hg)
        · rw [Pi.neg_apply, not_not.mp hg, not_not.mp (fun h ↦ hg (hsupp ▸ h)), neg_zero]
      have hesep : e ∈ separator D₁.toSignFun (-D₂.toSignFun) := ⟨by simp [he.2], he.1⟩
      obtain ⟨W, hW, hWe, hWout⟩ :=
        L.strongElimination D₁.toSignFun h₁.1 (-D₂.toSignFun) (hL.neg_mem h₂.1) e hesep
      have hWsub := support_ssubset_of_strongElim hesep (by rw [support_neg, ← hsupp]) hWe hWout
      have hW0 : W = 0 := by_contra fun hWne ↦ hWsub.ne (h₁.2.2 W hW hWne hWsub.subset)
      exact Or.inl <| SignedSet.toSignFun_injective <| by
        simpa using strongElim_zero_imp_opp hW0 hWout
  circuit_elim D₁ D₂ e h₁ h₂ hne he₁ he₂ := by
    have hesep : e ∈ separator D₁.toSignFun D₂.toSignFun :=
      ⟨by rw [D₁.toSignFun_apply_of_mem_pos he₁, D₂.toSignFun_apply_of_mem_neg he₂]; rfl,
        by rw [D₁.toSignFun_apply_of_mem_pos he₁]; decide⟩
    obtain ⟨Z, hZ, hZe, hZout⟩ :=
      L.strongElimination D₁.toSignFun h₁.1 D₂.toSignFun h₂.1 e hesep
    have hZ0 : Z ≠ 0 := fun h0 ↦ hne <| SignedSet.toSignFun_injective
      ((strongElim_zero_imp_opp h0 hZout).trans D₂.toSignFun_neg.symm)
    obtain ⟨f, hfZ⟩ := Function.ne_iff.mp hZ0
    obtain ⟨D₃, hD₃, _, hD₃le⟩ := exists_isMinimalCovector_le hL hZ hfZ
    refine ⟨SignedSet.ofSignFun D₃, by simpa using hD₃, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · have hm := elim_mem_of_le_strongElim hZe hZout hD₃le (by decide)
        (SignedSet.mem_ofSignFun_pos_iff.mp hg)
      exact ⟨hm.1.imp (fun h ↦ D₁.toSignFun_eq_one_iff.mp h)
        (fun h ↦ D₂.toSignFun_eq_one_iff.mp h), hm.2⟩
    · have hm := elim_mem_of_le_strongElim hZe hZout hD₃le (by decide)
        (SignedSet.mem_ofSignFun_neg_iff.mp hg)
      exact ⟨hm.1.imp (fun h ↦ D₁.toSignFun_eq_neg_one_iff.mp h)
        (fun h ↦ D₂.toSignFun_eq_neg_one_iff.mp h), hm.2⟩

/-- Definitional unfolding of `PaperLib.CovectorComplex.toCocircuitSignedMatroid`. -/
theorem toCocircuitSignedMatroid_def (L : PaperLib.CovectorComplex E) [Finite E]
    (hL : L.IsOrientedMatroid) : (toCocircuitSignedMatroid L hL).E = Set.univ ∧
      ∀ D, (toCocircuitSignedMatroid L hL).IsCircuit D ↔ IsMinimalCovector L D.toSignFun := by
  rw [toCocircuitSignedMatroid]; exact ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- Ground set of `PaperLib.CovectorComplex.toCocircuitSignedMatroid`. -/
@[simp, grind =]
theorem toCocircuitSignedMatroid_ground (L : PaperLib.CovectorComplex E) [Finite E]
    (hL : L.IsOrientedMatroid) : (toCocircuitSignedMatroid L hL).E = Set.univ :=
  (toCocircuitSignedMatroid_def L hL).1

/-- Signed circuits of `PaperLib.CovectorComplex.toCocircuitSignedMatroid` are minimal nonzero
covectors. -/
@[simp, grind =]
theorem toCocircuitSignedMatroid_isCircuit_iff (L : PaperLib.CovectorComplex E)
    [Finite E] (hL : L.IsOrientedMatroid) (D : SignedSet E) :
    (toCocircuitSignedMatroid L hL).IsCircuit D ↔ IsMinimalCovector L D.toSignFun :=
  (toCocircuitSignedMatroid_def L hL).2 D

/-- The **signed-circuit oriented matroid** `PaperLib.CovectorComplex.toSignedMatroid L hL`
associated to a finite oriented matroid `L : CovectorComplex E`, defined as the dual of
`PaperLib.CovectorComplex.toCocircuitSignedMatroid L hL`. -/
def toSignedMatroid (L : PaperLib.CovectorComplex E) [Finite E] (hL : L.IsOrientedMatroid) :
    SignedMatroid E :=
  (toCocircuitSignedMatroid L hL).dual

/-- Definitional unfolding of `PaperLib.CovectorComplex.toSignedMatroid`. -/
theorem toSignedMatroid_def (L : PaperLib.CovectorComplex E) [Finite E] (hL : L.IsOrientedMatroid) :
    toSignedMatroid L hL = (toCocircuitSignedMatroid L hL).dual := by
  rw [toSignedMatroid]

/-- Ground set of `PaperLib.CovectorComplex.toSignedMatroid`. -/
@[simp, grind =]
theorem toSignedMatroid_ground (L : PaperLib.CovectorComplex E) [Finite E]
    (hL : L.IsOrientedMatroid) : (toSignedMatroid L hL).E = Set.univ := by
  rw [toSignedMatroid_def]; simp

/-- Signed cocircuits of `PaperLib.CovectorComplex.toSignedMatroid` are minimal nonzero covectors.
-/
@[simp, grind =]
theorem toSignedMatroid_isCocircuit_iff (L : PaperLib.CovectorComplex E) [Finite E]
    (hL : L.IsOrientedMatroid) (D : SignedSet E) :
    (toSignedMatroid L hL).IsCocircuit D ↔ IsMinimalCovector L D.toSignFun := by
  rw [toSignedMatroid_def, SignedMatroid.dual_isCocircuit_iff,
    toCocircuitSignedMatroid_isCircuit_iff]

/-- Round-trip cryptomorphism (covector complex → signed matroid → covector complex):
`(toSignedMatroid L hL).toCovectorComplex = L`. -/
theorem toSignedMatroid_toCovectorComplex (L : PaperLib.CovectorComplex E) [Finite E]
    (hL : L.IsOrientedMatroid) : (toSignedMatroid L hL).toCovectorComplex = L := by
  ext X; rw [mem_covectors_iff, mem_covectors_iff]
  have hf : ∀ (n : ℕ) (Y : E → SignType), (support Y).ncard = n →
      (Y ∈ (toSignedMatroid L hL).toCovectorComplex ↔ Y ∈ L) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hn; by_cases hY0 : Y = 0
      · subst hY0; exact iff_of_true (toSignedMatroid L hL).isOrientedMatroid_toCovectorComplex hL
      · constructor
        · intro hY; obtain ⟨D, hD, Y', hY', _, _, hss, rfl⟩ :=
            (toSignedMatroid L hL).conformal_decomp_toCovectorComplex hY hY0
          exact L.comp_mem ((toSignedMatroid_isCocircuit_iff L hL D).mp hD).1
            ((ih _ (hn ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) Y' rfl).mp hY')
        · intro hY; obtain ⟨D, hD, Y', hY', _, hss, rfl⟩ := conformal_decomp hL hY hY0
          have hDc : (toSignedMatroid L hL).IsCocircuit (SignedSet.ofSignFun D) :=
            (toSignedMatroid_isCocircuit_iff L hL _).mpr (by simpa using hD)
          exact (toSignedMatroid L hL).toCovectorComplex.comp_mem
            (by simpa using hDc.toSignFun_mem_toCovectorComplex)
            ((ih _ (hn ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) Y' rfl).mpr hY')
  exact hf (support X).ncard X rfl

end InverseCryptomorphism

end CovectorComplex

namespace OrientedMatroid.SignedMatroid

section CryptomorphismRoundTrip

private lemma support_subset_of_conformal_le {E : Type*} {D₀ : SignedSet E}
    {X D : E → SignType} (hDp : D₀.pos ⊆ {g | X g = 1}) (hDn : D₀.neg ⊆ {g | X g = -1})
    (hsub : support X ⊆ support D) :
    D₀.support ⊆ support D := fun _ hg ↦ hsub <| hg.elim
  (fun h ↦ by rw [mem_support, hDp h]; decide)
  (fun h ↦ by rw [mem_support, hDn h]; decide)

private lemma isMinimalCovector_toCovectorComplex_iff {E : Type*}
    (M : _root_.OrientedMatroid.SignedMatroid E) (D : SignedSet E) :
    CovectorComplex.IsMinimalCovector M.toCovectorComplex D.toSignFun ↔ M.IsCocircuit D := by
  rw [CovectorComplex.isMinimalCovector_iff]
  refine ⟨fun ⟨hD, hD0, hmin⟩ ↦ ?_, fun hD ↦ ⟨hD.toSignFun_mem_toCovectorComplex,
      mt SignedSet.toSignFun_eq_zero_iff_empty.mp (fun h ↦ M.not_isCocircuit_empty (h ▸ hD)),
      fun X hX hX0 hsub ↦ ?_⟩⟩
  · -- Step 1: Extract a conformal cocircuit `D₀ ≤ D` and match supports by minimality.
    obtain ⟨e, he⟩ := Function.ne_iff.mp hD0
    obtain ⟨D₀, hD₀, _, hDp, hDn⟩ :=
      M.exists_isCocircuit_conformal_of_mem_toCovectorComplex hD he
    have hD₀_sub : support D₀.toSignFun ⊆ support D.toSignFun :=
      (SignedSet.support_toSignFun D₀).symm ▸
        support_subset_of_conformal_le hDp hDn Set.Subset.rfl
    have hsupp_eq : D₀.support = D.support := by
      simpa only [SignedSet.support_toSignFun] using hmin D₀.toSignFun
        hD₀.toSignFun_mem_toCovectorComplex
        (fun h ↦ M.not_isCocircuit_empty ((SignedSet.toSignFun_eq_zero_iff_empty.mp h) ▸ hD₀))
        hD₀_sub
    have hEq : D₀ = D := SignedSet.toSignFun_injective <| funext fun g ↦ by
      by_cases hp : g ∈ D₀.pos
      · rw [D₀.toSignFun_apply_of_mem_pos hp, hDp hp]
      · by_cases hn : g ∈ D₀.neg
        · rw [D₀.toSignFun_apply_of_mem_neg hn, hDn hn]
        · have hg0 : g ∉ D₀.support := fun h ↦ h.elim hp hn
          rw [D₀.toSignFun_apply_of_notMem_support hg0,
            D.toSignFun_apply_of_notMem_support (hsupp_eq ▸ hg0)]
    exact hEq ▸ hD₀
  · -- Step 2: Any nonzero `X ≤ D.toSignFun` contains a cocircuit `D₀`, forcing equal support.
    obtain ⟨e, he⟩ := Function.ne_iff.mp hX0
    obtain ⟨D₀, hD₀, _, hDp, hDn⟩ :=
      M.exists_isCocircuit_conformal_of_mem_toCovectorComplex hX he
    have hD₀_sub : D₀.support ⊆ D.support :=
      SignedSet.support_toSignFun D ▸ support_subset_of_conformal_le hDp hDn hsub
    have hD₀_unor := Matroid.isCocircuit_def.mp
      (_root_.OrientedMatroid.SignedMatroid.isCocircuit_iff.mp hD₀).1
    have hD_unor := Matroid.isCocircuit_def.mp
      (_root_.OrientedMatroid.SignedMatroid.isCocircuit_iff.mp hD).1
    have hsupp_eq : D₀.support = D.support := hD₀_unor.eq_of_subset_isCircuit hD_unor hD₀_sub
    refine Set.Subset.antisymm hsub ?_
    rw [SignedSet.support_toSignFun, ← hsupp_eq]
    exact support_subset_of_conformal_le hDp hDn Set.Subset.rfl

/-- Round-trip cryptomorphism (signed matroid → covector complex → signed matroid):
when `M.E = Set.univ` and `[Finite E]`,
`PaperLib.CovectorComplex.toSignedMatroid M.toCovectorComplex` recovers `M`. -/
theorem toCovectorComplex_toSignedMatroid {E : Type*} [Finite E]
    (M : _root_.OrientedMatroid.SignedMatroid E) (hME : M.E = Set.univ) :
    CovectorComplex.toSignedMatroid M.toCovectorComplex M.isOrientedMatroid_toCovectorComplex =
      M := by
  conv_rhs => rw [← M.dual_dual]
  rw [CovectorComplex.toSignedMatroid_def]; congr 1; ext C
  · simp [hME]
  · simp only [CovectorComplex.toCocircuitSignedMatroid_isCircuit_iff,
      _root_.OrientedMatroid.SignedMatroid.dual_isCircuit_iff]
    exact isMinimalCovector_toCovectorComplex_iff M C

-- Non-vacuity witness on the rank-2 uniform signed-circuit oriented matroid `U_{2,3}`:
-- round-trip recovery of both the signed matroid and its covector complex.
example :
    let M := _root_.OrientedMatroid.uniformTwoThreeSignedMatroid
    CovectorComplex.toSignedMatroid M.toCovectorComplex M.isOrientedMatroid_toCovectorComplex =
      M ∧
    (CovectorComplex.toSignedMatroid M.toCovectorComplex
      M.isOrientedMatroid_toCovectorComplex).toCovectorComplex = M.toCovectorComplex := by
  let M := _root_.OrientedMatroid.uniformTwoThreeSignedMatroid
  refine ⟨toCovectorComplex_toSignedMatroid M rfl, ?_⟩
  exact CovectorComplex.toSignedMatroid_toCovectorComplex
    M.toCovectorComplex M.isOrientedMatroid_toCovectorComplex

end CryptomorphismRoundTrip

end OrientedMatroid.SignedMatroid

end PaperLib
