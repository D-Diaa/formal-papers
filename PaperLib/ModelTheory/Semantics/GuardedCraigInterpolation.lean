module

public import PaperLib.ModelTheory.GuardedFragment.Interpolation

import PaperLib.ModelTheory.Semantics.GuardedSublanguage
import PaperLib.ModelTheory.Saturation.GuardedExtension
import PaperLib.ModelTheory.Semantics.GuardedAmalgamation
import PaperLib.ModelTheory.Saturation.CountablyIncomplete
import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
import Mathlib.ModelTheory.Ultraproducts

/-!
# Weak Craig Interpolation for the Guarded Fragment

This module proves the Hoogland–Marx weak Craig interpolation theorem for the equality-free
Guarded Fragment ($\mathrm{GF}$) over arbitrary first-order languages and infinite variable types
under standard Lean axioms.

## Main results

- `PaperLib.ModelTheory.GuardedFragment.hooglandMarx_weakCraigInterpolation`: every valid
  implication $\varphi \models_{\mathrm{GF}} \neg \psi$ between well-guarded, self-guarded
  $\mathrm{GF}$ formulas over an infinite variable type admits a weak Craig interpolant $\chi$
  whose free variables lie in $\varphi.\mathrm{freeVars} \cap \psi.\mathrm{freeVars}$ and whose
  relational symbols lie in
  $(\varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}) \cup \varphi.\mathrm{guardVocab}
  \cup \psi.\mathrm{guardVocab}$.

## References

- E. Hoogland and M. Marx, *Interpolation and definability in guarded fragments*, Studia Logica
  70 (2002), 373–409.
- H. Andréka, I. Németi, and J. van Benthem, *Modal languages and bounded fragments of predicate
  logic*, Journal of Philosophical Logic 27 (1998), 217–274.
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of
  Mathematics 73, North-Holland, 1990.
-/

public section

namespace PaperLib.ModelTheory.GuardedFragment

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Atomic Unmatched-Symbol Base Cases -/

section AtomicBase

private lemma weakCraig_of_rel_left_notMem {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) {ψNeg : GFFormula L Var}
    (hNot : (⟨n, R⟩ : Σ k, L.Relations k) ∉ ψNeg.relVocab)
    (hImp : (GFFormula.rel R ts).Entails (.not ψNeg)) :
    GFFormula.IsWeakCraigInterpolant (GFFormula.rel R ts) (.not ψNeg) .top := by
  classical
  refine ⟨GFFormula.wellGuarded_top, ?_, ?_, by simp, by simp⟩
  · rw [GFFormula.entails_def]
    intro _ _ _ _ _
    trivial
  · rw [GFFormula.entails_def]
    intro M S _ g _
    rw [GFFormula.realize_not]
    intro hψ
    let S' : L.Structure M := {
      funMap := S.funMap
      RelMap := fun {k} Q d ↦
        if (⟨k, Q⟩ : Σ m, L.Relations m) = ⟨n, R⟩ then True else S.RelMap Q d
    }
    have hψ' : @GFFormula.Realize L Var M S' g ψNeg := by
      refine (@GFFormula.realize_comp_iff_of_surjective L Var M M S' S id
        Function.surjective_id ψNeg (fun {k} Q d hQ ↦ ?_) g).mpr hψ
      have hne : (⟨k, Q⟩ : Σ m, L.Relations m) ≠ ⟨n, R⟩ := fun hEq ↦ hNot (hEq ▸ hQ)
      change (if (⟨k, Q⟩ : Σ m, L.Relations m) = ⟨n, R⟩ then True else S.RelMap Q d) ↔
        S.RelMap Q d
      simp only [hne, ↓reduceIte]
    have hφ' : @GFFormula.Realize L Var M S' g (.rel R ts) := by
      change (if (⟨n, R⟩ : Σ m, L.Relations m) = ⟨n, R⟩ then True else _)
      simp
    exact ((@hImp M S' inferInstance g hφ') : ¬ @GFFormula.Realize L Var M S' g ψNeg) hψ'

private lemma weakCraig_of_rel_right_notMem {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {φ : GFFormula L Var} {n : ℕ} (S : L.Relations n) (us : Fin n → Var)
    (hNot : (⟨n, S⟩ : Σ k, L.Relations k) ∉ φ.relVocab)
    (hImp : φ.Entails (.not (GFFormula.rel S us))) :
    GFFormula.IsWeakCraigInterpolant φ (.not (GFFormula.rel S us)) GFFormula.bot := by
  classical
  refine ⟨GFFormula.wellGuarded_bot, ?_, ?_, by simp, by simp⟩
  · rw [GFFormula.entails_def]
    intro M St _ g hφ
    exfalso
    let S' : L.Structure M := {
      funMap := St.funMap
      RelMap := fun {k} Q d ↦
        if (⟨k, Q⟩ : Σ m, L.Relations m) = ⟨n, S⟩ then True else St.RelMap Q d
    }
    have hφ' : @GFFormula.Realize L Var M S' g φ := by
      refine (@GFFormula.realize_comp_iff_of_surjective L Var M M S' St id
        Function.surjective_id φ (fun {k} Q d hQ ↦ ?_) g).mpr hφ
      have hne : (⟨k, Q⟩ : Σ m, L.Relations m) ≠ ⟨n, S⟩ := fun hEq ↦ hNot (hEq ▸ hQ)
      change (if (⟨k, Q⟩ : Σ m, L.Relations m) = ⟨n, S⟩ then True else St.RelMap Q d) ↔
        St.RelMap Q d
      simp only [hne, ↓reduceIte]
    have hψ' : @GFFormula.Realize L Var M S' g (.rel S us) := by
      change (if (⟨n, S⟩ : Σ m, L.Relations m) = ⟨n, S⟩ then True else _)
      simp
    exact ((@hImp M S' inferInstance g hφ') :
      ¬ @GFFormula.Realize L Var M S' g (.rel S us)) hψ'
  · rw [GFFormula.entails_def]
    intro _ _ _ g hbot
    exact False.elim (GFFormula.realize_bot g hbot)

end AtomicBase

/-! ### Variable Collection and Normalization -/

section VarNormalization

private def gfAllVars {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] :
    GFFormula L Var → Finset Var
  | .top => ∅
  | .rel _ ts => Finset.univ.image ts
  | .not δ => gfAllVars δ
  | .and δ₁ δ₂ => gfAllVars δ₁ ∪ gfAllVars δ₂
  | .existsGuarded Y G δ => Y ∪ G.vars ∪ gfAllVars δ

private lemma freeVars_subset_gfAllVars {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (δ : GFFormula L Var) : δ.freeVars ⊆ gfAllVars δ := by
  induction δ with
  | top | rel _ _ => exact Finset.Subset.refl _
  | not δ ih => exact ih
  | and δ₁ δ₂ ih₁ ih₂ =>
    simp only [GFFormula.freeVars_and, gfAllVars]
    exact Finset.union_subset_union ih₁ ih₂
  | existsGuarded Y G δ ih =>
    intro z hz
    simp only [GFFormula.freeVars_existsGuarded, Finset.mem_sdiff, Finset.mem_union] at hz
    simp only [gfAllVars, Finset.mem_union]
    rcases hz.1 with hG | hδ
    · exact Or.inl (Or.inr hG)
    · exact Or.inr (ih hδ)

private lemma gfFormulaRename_comp_id_on {L : Language.{u, v}} {Var : Type w} {Var' : Type*}
    [DecidableEq Var] [DecidableEq Var'] {V : Finset Var} (κ : Var → Var') (ι : Var' → Var)
    (hInv : ∀ v ∈ V, ι (κ v) = v) {δ : GFFormula L Var} (hδ : gfAllVars δ ⊆ V) :
    gfFormulaRename ι (gfFormulaRename κ δ) = δ := by
  induction δ with
  | top => simp only [gfFormulaRename_top]
  | rel R ts =>
    simp only [gfFormulaRename_rel]
    congr 1
    ext i
    exact hInv (ts i) (hδ (Finset.mem_image_of_mem ts (Finset.mem_univ i)))
  | not δ ih =>
    simp only [gfFormulaRename_not]
    exact congrArg GFFormula.not (ih hδ)
  | and δ₁ δ₂ ih₁ ih₂ =>
    simp only [gfFormulaRename_and]
    simp only [gfAllVars, Finset.union_subset_iff] at hδ
    exact congrArg₂ GFFormula.and (ih₁ hδ.1) (ih₂ hδ.2)
  | existsGuarded Y G δ ih =>
    simp only [gfFormulaRename_existsGuarded]
    simp only [gfAllVars, Finset.union_subset_iff] at hδ
    have hY : (Y.image κ).image ι = Y := by
      rw [Finset.image_image]
      refine Finset.image_congr (fun y hy ↦ hInv y (hδ.1.1 hy)) |>.trans Finset.image_id
    have hG : gfGuardRename ι (gfGuardRename κ G) = G := by
      cases G with
      | mk n R ts =>
        simp only [gfGuardRename_mk]
        congr 1
        ext i
        exact hInv (ts i) (hδ.1.2 (GFGuard.ts_mem_vars ⟨n, R, ts⟩ i))
    rw [hY, hG, ih hδ.2]

private lemma exists_var_normalization {Var : Type w} [Infinite Var]
    (C V_all : Finset Var) (hC : C ⊆ V_all) :
    ∃ (ι : Fin C.card ⊕ ℕ → Var) (κ : Var → Fin C.card ⊕ ℕ),
      Function.Injective ι ∧
      (∀ v ∈ V_all, ι (κ v) = v) ∧
      (∀ v, (∃ i : Fin C.card, κ v = Sum.inl i) ↔ v ∈ C) ∧
      (∀ i : Fin C.card, ι (Sum.inl i) ∈ C) := by
  classical
  let V_rest : Finset Var := V_all \ C
  let eC : ↥C ≃ Fin C.card := C.equivFin
  let eR : ↥V_rest ≃ Fin V_rest.card := V_rest.equivFin
  let tail : ℕ ↪ ↥(V_all : Set Var)ᶜ :=
    Set.Infinite.natEmbedding _ V_all.finite_toSet.infinite_compl
  let ι : Fin C.card ⊕ ℕ → Var := fun z ↦
    match z with
    | Sum.inl i => (eC.symm i).1
    | Sum.inr n =>
      if hn : n < V_rest.card then (eR.symm ⟨n, hn⟩).1 else (tail (n - V_rest.card)).1
  let κ : Var → Fin C.card ⊕ ℕ := fun v ↦
    if hvC : v ∈ C then Sum.inl (eC ⟨v, hvC⟩)
    else if hvR : v ∈ V_rest then Sum.inr (eR ⟨v, hvR⟩).1
    else Sum.inr 0
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ hEq
    cases z₁ with
    | inl i₁ =>
      cases z₂ with
      | inl i₂ =>
        have hSub : eC.symm i₁ = eC.symm i₂ := Subtype.ext hEq
        exact congrArg Sum.inl (eC.symm.injective hSub)
      | inr n₂ =>
        have hMemC : (eC.symm i₁).1 ∈ C := (eC.symm i₁).2
        dsimp only [ι] at hEq
        by_cases hn₂ : n₂ < V_rest.card
        · simp only [hn₂, ↓reduceDIte] at hEq
          have hMemR : (eR.symm ⟨n₂, hn₂⟩).1 ∈ V_rest := (eR.symm ⟨n₂, hn₂⟩).2
          exact False.elim ((Finset.mem_sdiff.mp (hEq ▸ hMemR)).2 hMemC)
        · simp only [hn₂, ↓reduceDIte] at hEq
          have hNotV : (tail (n₂ - V_rest.card)).1 ∉ V_all := (tail (n₂ - V_rest.card)).2
          exact False.elim (hNotV (hC (hEq ▸ hMemC)))
    | inr n₁ =>
      cases z₂ with
      | inl i₂ =>
        have hMemC : (eC.symm i₂).1 ∈ C := (eC.symm i₂).2
        dsimp only [ι] at hEq
        by_cases hn₁ : n₁ < V_rest.card
        · simp only [hn₁, ↓reduceDIte] at hEq
          have hMemR : (eR.symm ⟨n₁, hn₁⟩).1 ∈ V_rest := (eR.symm ⟨n₁, hn₁⟩).2
          exact False.elim ((Finset.mem_sdiff.mp (hEq ▸ hMemR)).2 hMemC)
        · simp only [hn₁, ↓reduceDIte] at hEq
          have hNotV : (tail (n₁ - V_rest.card)).1 ∉ V_all := (tail (n₁ - V_rest.card)).2
          exact False.elim (hNotV (hC (hEq ▸ hMemC)))
      | inr n₂ =>
        dsimp only [ι] at hEq
        by_cases hn₁ : n₁ < V_rest.card <;> by_cases hn₂ : n₂ < V_rest.card
        · simp only [hn₁, hn₂, ↓reduceDIte] at hEq
          have hSub : (⟨n₁, hn₁⟩ : Fin V_rest.card) = ⟨n₂, hn₂⟩ :=
            eR.symm.injective (Subtype.ext hEq)
          exact congrArg Sum.inr (congrArg Fin.val hSub)
        · simp only [hn₁, hn₂, ↓reduceDIte] at hEq
          have hMemV : (eR.symm ⟨n₁, hn₁⟩).1 ∈ V_all :=
            (Finset.mem_sdiff.mp (eR.symm ⟨n₁, hn₁⟩).2).1
          have hNotV : (tail (n₂ - V_rest.card)).1 ∉ V_all := (tail (n₂ - V_rest.card)).2
          exact False.elim (hNotV (hEq ▸ hMemV))
        · simp only [hn₁, hn₂, ↓reduceDIte] at hEq
          have hMemV : (eR.symm ⟨n₂, hn₂⟩).1 ∈ V_all :=
            (Finset.mem_sdiff.mp (eR.symm ⟨n₂, hn₂⟩).2).1
          have hNotV : (tail (n₁ - V_rest.card)).1 ∉ V_all := (tail (n₁ - V_rest.card)).2
          exact False.elim (hNotV (hEq ▸ hMemV))
        · simp only [hn₁, hn₂, ↓reduceDIte] at hEq
          have hTail : tail (n₁ - V_rest.card) = tail (n₂ - V_rest.card) := Subtype.ext hEq
          have hSub := tail.injective hTail
          exact congrArg Sum.inr (by omega)
  have hInv : ∀ v ∈ V_all, ι (κ v) = v := by
    intro v hv
    by_cases hvC : v ∈ C
    · simp only [κ, hvC, ↓reduceDIte, ι]
      exact congrArg Subtype.val (eC.symm_apply_apply ⟨v, hvC⟩)
    · have hvR : v ∈ V_rest := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
      simp only [κ, hvC, ↓reduceDIte, hvR, ι]
      have hlt : (eR ⟨v, hvR⟩).1 < V_rest.card := (eR ⟨v, hvR⟩).2
      simp only [hlt, ↓reduceDIte]
      have hFin : (⟨(eR ⟨v, hvR⟩).1, hlt⟩ : Fin V_rest.card) = eR ⟨v, hvR⟩ := rfl
      rw [hFin]
      exact congrArg Subtype.val (eR.symm_apply_apply ⟨v, hvR⟩)
  have hKappaInl : ∀ v, (∃ i : Fin C.card, κ v = Sum.inl i) ↔ v ∈ C := by
    intro v
    constructor
    · rintro ⟨i, hi⟩
      by_contra hvC
      by_cases hvR : v ∈ V_rest
      · simp only [κ, hvC, ↓reduceDIte, hvR] at hi
        exact Sum.inl_ne_inr hi.symm
      · simp only [κ, hvC, ↓reduceDIte, hvR] at hi
        exact Sum.inl_ne_inr hi.symm
    · intro hvC
      exact ⟨eC ⟨v, hvC⟩, by simp only [κ, hvC, ↓reduceDIte]⟩
  exact ⟨ι, κ, hι_inj, hInv, hKappaInl, fun i ↦ (eC.symm i).2⟩

end VarNormalization

/-! ### Left Compactness Interpolant Lifting -/

section LeftLift

private lemma lift_left_interpolant {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {φ ψNeg : GFFormula L Var} {l : List (Σ n, L.Relations n)}
    {ι : Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ → Var} (hι : Function.Injective ι)
    (hι_C : ∀ i : Fin (φ.freeVars ∩ ψNeg.freeVars).card,
      ι (Sum.inl i) ∈ φ.freeVars ∩ ψNeg.freeVars)
    {φ₀ ψNeg₀ : GFFormula (RelListLang l) (Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ)}
    (hφ_eq : gfFormulaRename ι (φ₀.mapRel (relListInclusion l)) = φ)
    (hψ_eq : gfFormulaRename ι (ψNeg₀.mapRel (relListInclusion l)) = ψNeg)
    (Sigma₀ : Set (Σ n, (RelListLang l).Relations n))
    (hSigma₀ : ∀ r ∈ Sigma₀, (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈
      (φ.relVocab ∩ ψNeg.relVocab) ∪ φ.guardVocab ∪ ψNeg.guardVocab)
    {χ₀ : GFFormula (RelListLang l) (Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ)}
    (hχ₀_WG : χ₀.WellGuarded) (hχ₀_Voc : χ₀.relVocab ⊆ Sigma₀)
    (hFree : (χ₀.freeVars : Set (Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ)) ⊆
      Sum.inl '' Set.univ)
    (hUnsat₁ : ¬ ({gfToSentenceWithConsts φ₀, (gfClosedToSentence χ₀ hFree).not} :
      (RelListLang l)[[Fin (φ.freeVars ∩ ψNeg.freeVars).card]].Theory).IsSatisfiable)
    (hUnsat₂ : ¬ ({gfClosedToSentence χ₀ hFree, gfToSentenceWithConsts ψNeg₀} :
      (RelListLang l)[[Fin (φ.freeVars ∩ ψNeg.freeVars).card]].Theory).IsSatisfiable) :
    GFFormula.IsWeakCraigInterpolant φ (.not ψNeg)
      (gfFormulaRename ι (χ₀.mapRel (relListInclusion l))) := by
  let χ := gfFormulaRename ι (χ₀.mapRel (relListInclusion l))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact gfFormulaRename_wellGuarded ι ((GFFormula.wellGuarded_mapRel _ _).mpr hχ₀_WG)
  · rw [GFFormula.entails_def]
    intro M S _ g hφ
    let _ : (RelListLang l).Structure M := gfRelReductStructure (relListInclusion l)
    have hφ_map : (φ₀.mapRel (relListInclusion l)).Realize (g ∘ ι) := by
      rw [← realize_gfFormulaRename_iff hι g]
      rwa [hφ_eq]
    have hφ₀_real : φ₀.Realize (g ∘ ι) :=
      (realize_mapRel_gfRelReductStructure_iff (relListInclusion l) (g ∘ ι) φ₀).mpr hφ_map
    have hχ₀_real : χ₀.Realize (g ∘ ι) :=
      entails_of_not_isSatisfiable_gfToSentenceWithConsts_not_gfClosed hUnsat₁ (g ∘ ι) hφ₀_real
    have hχ_map : (χ₀.mapRel (relListInclusion l)).Realize (g ∘ ι) :=
      (realize_mapRel_gfRelReductStructure_iff (relListInclusion l) (g ∘ ι) χ₀).mp hχ₀_real
    exact (realize_gfFormulaRename_iff hι g _).mpr hχ_map
  · rw [GFFormula.entails_def]
    intro M S _ g hχ
    rw [GFFormula.realize_not]
    intro hψ
    let _ : (RelListLang l).Structure M := gfRelReductStructure (relListInclusion l)
    have hχ_map : (χ₀.mapRel (relListInclusion l)).Realize (g ∘ ι) :=
      (realize_gfFormulaRename_iff hι g _).mp hχ
    have hχ₀_real : χ₀.Realize (g ∘ ι) :=
      (realize_mapRel_gfRelReductStructure_iff (relListInclusion l) (g ∘ ι) χ₀).mpr hχ_map
    have hψ_map : (ψNeg₀.mapRel (relListInclusion l)).Realize (g ∘ ι) := by
      rw [← realize_gfFormulaRename_iff hι g]
      rwa [hψ_eq]
    have hψ₀_real : ψNeg₀.Realize (g ∘ ι) :=
      (realize_mapRel_gfRelReductStructure_iff (relListInclusion l) (g ∘ ι) ψNeg₀).mpr hψ_map
    exact not_realize_of_not_isSatisfiable_gfClosed_gfToSentenceWithConsts
      hUnsat₂ (g ∘ ι) hχ₀_real hψ₀_real
  · intro v hv
    have hv₁ := gfFormulaRename_freeVars ι (χ₀.mapRel (relListInclusion l)) hv
    rw [GFFormula.freeVars_mapRel] at hv₁
    rcases Finset.mem_image.mp hv₁ with ⟨z, hz, rfl⟩
    rcases hFree hz with ⟨i, _, rfl⟩
    simpa only [GFFormula.freeVars_not] using hι_C i
  · intro x hx
    rw [gfFormulaRename_relVocab, relVocab_mapRel] at hx
    rcases hx with ⟨r, hr, rfl⟩
    simpa only [GFFormula.relVocab_not, GFFormula.guardVocab_not] using hSigma₀ r (hχ₀_Voc hr)

end LeftLift

/-! ### Ultrapower Bisimilarity and Guarded Amalgamation Contradiction -/

section RightAmalgam

private lemma gfBisimilarTuple_of_closed_agree {L₀ : Language.{0, 0}} {c : ℕ} {M₁ M₂ : Type}
    [L₀.Structure M₁] [L₀.Structure M₂] (Sigma₀ : Set (Σ n, L₀.Relations n))
    {g₁ : Fin c ⊕ ℕ → M₁} {g₂ : Fin c ⊕ ℕ → M₂}
    (hAgree : ∀ (χ : GFFormula L₀ (Fin c ⊕ ℕ)), χ.WellGuarded → χ.relVocab ⊆ Sigma₀ →
      (χ.freeVars : Set (Fin c ⊕ ℕ)) ⊆ Sum.inl '' Set.univ → (χ.Realize g₁ ↔ χ.Realize g₂))
    (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    (hα₀ : ∀ k : Fin c, α₀ k.1 = g₁ (Sum.inl k))
    (hβ₀ : ∀ k : Fin c, β₀ k.1 = g₂ (Sum.inl k)) :
    GFBisimilarTuple Sigma₀ (Finset.range c) α₀ β₀ := by
  rw [gfBisimilarTuple_iff]
  intro θ d₁ d₂ hWG hVoc hFree
  let p_toC : ℕ ⊕ ℕ → Fin c ⊕ ℕ := fun z ↦
    match z with
    | Sum.inl k => if hk : k < c then Sum.inl ⟨k, hk⟩ else Sum.inr (2 * k)
    | Sum.inr k => Sum.inr (2 * k + 1)
  have hp_inj : Function.Injective p_toC := by
    intro z₁ z₂ hEq
    cases z₁ with
    | inl k₁ =>
      cases z₂ with
      | inl k₂ =>
        dsimp only [p_toC] at hEq
        by_cases hk₁ : k₁ < c <;> by_cases hk₂ : k₂ < c
        · simp only [hk₁, hk₂, ↓reduceDIte] at hEq
          exact congrArg Sum.inl (congrArg Fin.val (Sum.inl.inj hEq))
        · simp only [hk₁, hk₂, ↓reduceDIte] at hEq
          exact False.elim (Sum.inl_ne_inr hEq)
        · simp only [hk₁, hk₂, ↓reduceDIte] at hEq
          exact False.elim (Sum.inl_ne_inr hEq.symm)
        · simp only [hk₁, hk₂, ↓reduceDIte] at hEq
          have hMul := Sum.inr.inj hEq
          exact congrArg Sum.inl (by omega)
      | inr k₂ =>
        dsimp only [p_toC] at hEq
        by_cases hk₁ : k₁ < c
        · simp only [hk₁, ↓reduceDIte] at hEq
          exact False.elim (Sum.inl_ne_inr hEq)
        · simp only [hk₁, ↓reduceDIte] at hEq
          have hMul := Sum.inr.inj hEq
          omega
    | inr k₁ =>
      cases z₂ with
      | inl k₂ =>
        dsimp only [p_toC] at hEq
        by_cases hk₂ : k₂ < c
        · simp only [hk₂, ↓reduceDIte] at hEq
          exact False.elim (Sum.inl_ne_inr hEq.symm)
        · simp only [hk₂, ↓reduceDIte] at hEq
          have hMul := Sum.inr.inj hEq
          omega
      | inr k₂ =>
        have hMul := Sum.inr.inj hEq
        exact congrArg Sum.inr (by omega)
  let θ' : GFFormula L₀ (Fin c ⊕ ℕ) := gfFormulaRename p_toC θ
  have hθ'_WG : θ'.WellGuarded := gfFormulaRename_wellGuarded p_toC hWG
  have hθ'_Voc : θ'.relVocab ⊆ Sigma₀ := by simpa [θ'] using hVoc
  have hθ'_Free : (θ'.freeVars : Set (Fin c ⊕ ℕ)) ⊆ Sum.inl '' Set.univ := by
    intro w hw
    have hw₁ := gfFormulaRename_freeVars p_toC θ hw
    rcases Finset.mem_image.mp hw₁ with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp (hFree hz) with ⟨k, hk, rfl⟩
    have hkc : k < c := Finset.mem_range.mp hk
    exact ⟨⟨k, hkc⟩, Set.mem_univ _, by simp only [p_toC, hkc, ↓reduceDIte]⟩
  have hEqM := hAgree θ' hθ'_WG hθ'_Voc hθ'_Free
  have hRen₁ : θ'.Realize g₁ ↔ θ.Realize (g₁ ∘ p_toC) :=
    realize_gfFormulaRename_iff hp_inj g₁ θ
  have hRen₂ : θ'.Realize g₂ ↔ θ.Realize (g₂ ∘ p_toC) :=
    realize_gfFormulaRename_iff hp_inj g₂ θ
  have hCon₁ : θ.Realize (Sum.elim α₀ d₁) ↔ θ.Realize (g₁ ∘ p_toC) := by
    refine GFFormula.realize_congr fun z hz ↦ ?_
    rcases Finset.mem_image.mp (hFree hz) with ⟨k, hk, rfl⟩
    have hkc : k < c := Finset.mem_range.mp hk
    simp only [Sum.elim_inl, Function.comp_apply, p_toC, hkc, ↓reduceDIte]
    exact hα₀ ⟨k, hkc⟩
  have hCon₂ : θ.Realize (Sum.elim β₀ d₂) ↔ θ.Realize (g₂ ∘ p_toC) := by
    refine GFFormula.realize_congr fun z hz ↦ ?_
    rcases Finset.mem_image.mp (hFree hz) with ⟨k, hk, rfl⟩
    have hkc : k < c := Finset.mem_range.mp hk
    simp only [Sum.elim_inl, Function.comp_apply, p_toC, hkc, ↓reduceDIte]
    exact hβ₀ ⟨k, hkc⟩
  exact hCon₁.trans (hRen₁.symm.trans (hEqM.trans (hRen₂.trans hCon₂.symm)))

private lemma witness_selfGuarded_guard {L₀ : Language.{0, 0}} {c : ℕ} {M : Type} [L₀.Structure M]
    (Sigma₀ : Set (Σ n, L₀.Relations n)) {ξ : GFFormula L₀ (Fin c ⊕ ℕ)}
    (hWG : ξ.WellGuarded) (hSelf : ξ.IsSelfGuarded) (hGuard : ξ.guardVocab ⊆ Sigma₀)
    (hRelTop : ∀ {n : ℕ} (R : L₀.Relations n) (ts : Fin n → Fin c ⊕ ℕ),
      ξ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀)
    (hY_noInl : ∀ Y G γ, ξ = .existsGuarded Y G γ → ∀ k : Fin c, Sum.inl k ∉ Y)
    {g : Fin c ⊕ ℕ → M} (hReal : ξ.Realize g) :
    ∃ (Y : Finset (Fin c ⊕ ℕ)) (G : GFGuard L₀ (Fin c ⊕ ℕ)) (g' : Fin c ⊕ ℕ → M),
      ⟨G.n, G.R⟩ ∈ Sigma₀ ∧ ξ.freeVars = G.vars \ Y ∧ (∀ k : Fin c, Sum.inl k ∉ Y) ∧
      (∀ z ∉ Y, g' z = g z) ∧ G.Realize g' := by
  cases ξ with
  | top | not _ | and _ _ => exact False.elim hSelf
  | rel R ts =>
    refine ⟨∅, ⟨_, R, ts⟩, g, hRelTop R ts rfl, ?_, fun _ ↦ Finset.notMem_empty _,
      fun _ _ ↦ rfl, hReal⟩
    simp only [GFFormula.freeVars_rel, GFGuard.vars_def, Finset.sdiff_empty]
  | existsGuarded Y G γ =>
    rw [GFFormula.wellGuarded_existsGuarded] at hWG
    rw [GFFormula.realize_existsGuarded] at hReal
    rcases hReal with ⟨g', hg', hG, _⟩
    have hGR : (⟨G.n, G.R⟩ : Σ k, L₀.Relations k) ∈ Sigma₀ :=
      hGuard (Set.mem_union_left _ (Set.mem_singleton _))
    have hFree : (GFFormula.existsGuarded Y G γ).freeVars = G.vars \ Y := by
      rw [GFFormula.freeVars_existsGuarded, Finset.union_eq_left.mpr hWG.1]
    exact ⟨Y, G, g', hGR, hFree, hY_noInl Y G γ rfl, hg', hG⟩

private def guardRetainedSlots {L₀ : Language.{0, 0}} {c : ℕ}
    (G : GFGuard L₀ (Fin c ⊕ ℕ)) : Finset ℕ :=
  (Finset.range c).filter (fun k ↦ ∃ hk : k < c, Sum.inl ⟨k, hk⟩ ∈ G.vars)

private def guardFreshVars {L₀ : Language.{0, 0}} {c : ℕ}
    (G : GFGuard L₀ (Fin c ⊕ ℕ)) : Finset (Fin c ⊕ ℕ) :=
  G.vars.filter (fun z ↦ ∀ k : Fin c, z ≠ Sum.inl k)

private noncomputable def guardSlotMap {L₀ : Language.{0, 0}} {c : ℕ}
    (G : GFGuard L₀ (Fin c ⊕ ℕ)) (base : ℕ) : Fin c ⊕ ℕ → ℕ
  | Sum.inl k => k.1
  | Sum.inr r =>
    if hz : Sum.inr r ∈ guardFreshVars G then
      base + ((guardFreshVars G).equivFin ⟨Sum.inr r, hz⟩).1
    else 0

private lemma guardRetainedSlots_subset {L₀ : Language.{0, 0}} {c : ℕ}
    (G : GFGuard L₀ (Fin c ⊕ ℕ)) : guardRetainedSlots G ⊆ Finset.range c :=
  Finset.filter_subset _ _

private lemma guardSlotMap_vars_eq {L₀ : Language.{0, 0}} {c : ℕ}
    (G : GFGuard L₀ (Fin c ⊕ ℕ)) (base : ℕ) :
    (GFGuard.mk G.n G.R (guardSlotMap G base ∘ G.ts)).vars =
      guardRetainedSlots G ∪
        (Finset.univ : Finset (Fin (guardFreshVars G).card)).image (fun j ↦ base + j.1) := by
  ext m
  simp only [GFGuard.mem_vars, Function.comp_apply, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    cases hts : G.ts i with
    | inl k =>
      left
      simp only [guardSlotMap, guardRetainedSlots, Finset.mem_filter, Finset.mem_range]
      refine ⟨k.2, k.2, ?_⟩
      simpa only [hts] using G.ts_mem_vars i
    | inr r =>
      right
      have hz : Sum.inr r ∈ guardFreshVars G := by
        simp only [guardFreshVars, Finset.mem_filter]
        exact ⟨hts ▸ G.ts_mem_vars i, fun _ ↦ Sum.inr_ne_inl⟩
      refine ⟨(guardFreshVars G).equivFin ⟨Sum.inr r, hz⟩, ?_⟩
      simp only [guardSlotMap, hz, ↓reduceDIte]
  · rintro (hm | ⟨j, rfl⟩)
    · simp only [guardRetainedSlots, Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨_, hkc, hMem⟩
      rcases GFGuard.mem_vars.mp hMem with ⟨i, hi⟩
      exact ⟨i, by simp only [hi, guardSlotMap]⟩
    · have hjMem := ((guardFreshVars G).equivFin.symm j).2
      simp only [guardFreshVars, Finset.mem_filter] at hjMem
      cases hEq : ((guardFreshVars G).equivFin.symm j).1 with
      | inl k => exact False.elim (hjMem.2 k hEq)
      | inr r =>
        have hMemG : Sum.inr r ∈ G.vars := hEq ▸ hjMem.1
        rcases GFGuard.mem_vars.mp hMemG with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        have hz : Sum.inr r ∈ guardFreshVars G :=
          Finset.mem_filter.mpr ⟨hMemG, fun _ ↦ Sum.inr_ne_inl⟩
        have hSub : (⟨Sum.inr r, hz⟩ : ↥(guardFreshVars G)) = (guardFreshVars G).equivFin.symm j :=
          Subtype.ext hEq.symm
        simp only [hi, guardSlotMap, hz, ↓reduceDIte, hSub, Equiv.apply_symm_apply]

private lemma mem_guardRetainedSlots_of_inl {L₀ : Language.{0, 0}} {c : ℕ}
    {G : GFGuard L₀ (Fin c ⊕ ℕ)} {k : Fin c} (hk : Sum.inl k ∈ G.vars) :
    k.1 ∈ guardRetainedSlots G := by
  simp only [guardRetainedSlots, Finset.mem_filter, Finset.mem_range]
  exact ⟨k.2, k.2, hk⟩

private lemma guardSlotMap_mem_vars {L₀ : Language.{0, 0}} {c : ℕ}
    {G : GFGuard L₀ (Fin c ⊕ ℕ)} (base : ℕ) {z : Fin c ⊕ ℕ} (hz : z ∈ G.vars) :
    guardSlotMap G base z ∈
      guardRetainedSlots G ∪
        (Finset.univ : Finset (Fin (guardFreshVars G).card)).image (fun j ↦ base + j.1) := by
  rw [← guardSlotMap_vars_eq G base, GFGuard.mem_vars]
  rcases GFGuard.mem_vars.mp hz with ⟨i, hi⟩
  exact ⟨i, congrArg (guardSlotMap G base) hi⟩

private lemma stepLeft_of_selfGuarded {L₀ : Language.{0, 0}} {c : ℕ} {M₁ M₂ : Type}
    [L₀.Structure M₁] [L₀.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ : Set (Σ n, L₀.Relations n)) (hsat₂ : L₀.IsOmegaSaturated M₂)
    {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (wRoot : ValidNode (Finset.range c) α₀ β₀ (GFBisimilarTuple Sigma₀))
    (hwRootSlots : nodeSlots (Finset.range c) wRoot.1 = Finset.range c)
    (hwRootLeft : nodeLeft α₀ wRoot.1 = α₀)
    {ξ : GFFormula L₀ (Fin c ⊕ ℕ)} (hWG : ξ.WellGuarded) (hSelf : ξ.IsSelfGuarded)
    (hGuard : ξ.guardVocab ⊆ Sigma₀)
    (hRelTop : ∀ {n : ℕ} (R : L₀.Relations n) (ts : Fin n → Fin c ⊕ ℕ),
      ξ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀)
    (hY_noInl : ∀ Y G γ, ξ = .existsGuarded Y G γ → ∀ k : Fin c, Sum.inl k ∉ Y)
    {g₁ : Fin c ⊕ ℕ → M₁} (hReal : ξ.Realize g₁) (hα₀ : ∀ k : Fin c, α₀ k.1 = g₁ (Sum.inl k)) :
    ∃ (w₁ : ValidNode (Finset.range c) α₀ β₀ (GFBisimilarTuple Sigma₀)) (slot₁ : Fin c ⊕ ℕ → ℕ),
      (∀ z ∈ ξ.freeVars, slot₁ z ∈ nodeSlots (Finset.range c) w₁.1) ∧
      (∀ k : Fin c, Sum.inl k ∈ ξ.freeVars →
        embedSlot (Finset.range c) w₁.1 (slot₁ (Sum.inl k)) =
          embedSlot (Finset.range c) wRoot.1 k.1) ∧
      (∀ z ∈ ξ.freeVars, projLeft (Finset.range c) α₀
        (embedSlot (Finset.range c) w₁.1 (slot₁ z)) = g₁ z) := by
  classical
  obtain ⟨Y, G, g₁', hGR, hFreeEq, hY_inl, hg₁'_out, hG⟩ :=
    witness_selfGuarded_guard Sigma₀ hWG hSelf hGuard hRelTop hY_noInl hReal
  let K := guardRetainedSlots G
  let F := guardFreshVars G
  let base := nodeBase (Finset.range c) wRoot.1
  let slot := guardSlotMap G base
  let Gnat : GFGuard L₀ ℕ := ⟨G.n, G.R, slot ∘ G.ts⟩
  have hK : K ⊆ nodeSlots (Finset.range c) wRoot.1 := by
    rw [hwRootSlots]
    exact guardRetainedSlots_subset G
  have hGvars : Gnat.vars =
      K ∪ (Finset.univ : Finset (Fin F.card)).image (fun j ↦ base + j.1) :=
    guardSlotMap_vars_eq G base
  let eF : ↥F ≃ Fin F.card := F.equivFin
  let α₂ : ℕ → M₁ := fun k ↦
    if hk₁ : k < base then nodeLeft α₀ wRoot.1 k
    else if hk₂ : k < base + F.card then g₁' (eF.symm ⟨k - base, by omega⟩).1
    else Classical.arbitrary M₁
  have hAgreeK : ∀ k ∈ K, α₂ k = nodeLeft α₀ wRoot.1 k := fun k hk ↦ by
    have hlt : k < base := lt_nodeBase (hK hk)
    simp only [α₂, hlt, ↓reduceDIte]
  have hα₂_slot : ∀ z ∈ G.vars, α₂ (slot z) = g₁' z := by
    intro z hzG
    cases z with
    | inl k =>
      have hkK : k.1 ∈ K := mem_guardRetainedSlots_of_inl hzG
      have hlt : k.1 < base := lt_nodeBase (hK hkK)
      simp only [slot, guardSlotMap, α₂, hlt, ↓reduceDIte, hwRootLeft, hα₀ k]
      exact (hg₁'_out (Sum.inl k) (hY_inl k)).symm
    | inr r =>
      have hzF : Sum.inr r ∈ F :=
        Finset.mem_filter.mpr ⟨hzG, fun _ ↦ Sum.inr_ne_inl⟩
      have hidx := (eF ⟨Sum.inr r, hzF⟩).2
      have hslot_eq : slot (Sum.inr r) = base + (eF ⟨Sum.inr r, hzF⟩).1 := by
        dsimp only [slot, guardSlotMap]
        split_ifs with h
        · rfl
        · exact False.elim (h hzF)
      have hnlt : ¬ base + (eF ⟨Sum.inr r, hzF⟩).1 < base := by omega
      have hlt₂ : base + (eF ⟨Sum.inr r, hzF⟩).1 < base + F.card := by omega
      rw [hslot_eq]
      dsimp only [α₂]
      split_ifs
      have hfin : (⟨base + (eF ⟨Sum.inr r, hzF⟩).1 - base, by omega⟩ : Fin F.card) =
          eF ⟨Sum.inr r, hzF⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hfin, eF.symm_apply_apply]
  have hGnat : Gnat.Realize α₂ := by
    have hcomp : α₂ ∘ (slot ∘ G.ts) = g₁' ∘ G.ts :=
      funext fun i ↦ hα₂_slot (G.ts i) (G.ts_mem_vars i)
    rw [GFGuard.realize_def] at hG ⊢
    simpa only [Gnat, hcomp] using hG
  let hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, GFBisimilarTuple Sigma₀ S α₁ β₁ →
      ∀ {K' : Finset ℕ}, K' ⊆ S → ∀ {m base' : ℕ}, (∀ k ∈ K', k < base') →
      ∀ {G' : GFGuard L₀ ℕ}, ⟨G'.n, G'.R⟩ ∈ Sigma₀ →
        G'.vars = K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1) →
        ∀ {α' : ℕ → M₁}, (∀ k ∈ K', α' k = α₁ k) → G'.Realize α' →
        ∃ β' : ℕ → M₂, (∀ k ∈ K', β' k = β₁ k) ∧
          GFBisimilarTuple Sigma₀
            (K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1)) α' β' := by
    intro S α₁ β₁ hB K' hK' m base' hbase G' hGR' hGv α' hAg hG'
    exact GFBisimilarTuple.exists_extension_of_isOmegaSaturated
      hsat₂ hB hK' hbase hGR' hGv hAg hG'
  let w₁ := wRoot.stepLeft Sigma₀ hZig hK hGR hGvars hAgreeK hGnat
  refine ⟨w₁, slot, ?_, ?_, ?_⟩
  · intro z hz
    have hzG : z ∈ G.vars := (hFreeEq ▸ hz |> Finset.mem_sdiff.mp).1
    rw [wRoot.nodeSlots_stepLeft Sigma₀ hZig hK hGR hGvars hAgreeK hGnat]
    exact guardSlotMap_mem_vars base hzG
  · intro k hk
    have hkG : Sum.inl k ∈ G.vars := (hFreeEq ▸ hk |> Finset.mem_sdiff.mp).1
    have hkK : k.1 ∈ K := mem_guardRetainedSlots_of_inl hkG
    simpa only [slot, guardSlotMap] using
      wRoot.embedSlot_stepLeft_of_mem Sigma₀ hZig hK hGR hGvars hAgreeK hGnat hkK
  · intro z hz
    have hzSdiff := Finset.mem_sdiff.mp (hFreeEq ▸ hz)
    have hslotMem : slot z ∈ nodeSlots (Finset.range c) w₁.1 := by
      rw [wRoot.nodeSlots_stepLeft Sigma₀ hZig hK hGR hGvars hAgreeK hGnat]
      exact guardSlotMap_mem_vars base hzSdiff.1
    rw [wRoot.projLeft_embedSlot_stepLeft Sigma₀ hZig hK hGR hGvars hAgreeK hGnat hslotMem]
    exact (hα₂_slot z hzSdiff.1).trans (hg₁'_out z hzSdiff.2)

private lemma stepRight_of_selfGuarded {L₀ : Language.{0, 0}} {c : ℕ} {M₁ M₂ : Type}
    [L₀.Structure M₁] [L₀.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ : Set (Σ n, L₀.Relations n)) (hsat₁ : L₀.IsOmegaSaturated M₁)
    {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (wRoot : ValidNode (Finset.range c) α₀ β₀ (GFBisimilarTuple Sigma₀))
    (hwRootSlots : nodeSlots (Finset.range c) wRoot.1 = Finset.range c)
    (hwRootRight : nodeRight β₀ wRoot.1 = β₀)
    {ξ : GFFormula L₀ (Fin c ⊕ ℕ)} (hWG : ξ.WellGuarded) (hSelf : ξ.IsSelfGuarded)
    (hGuard : ξ.guardVocab ⊆ Sigma₀)
    (hRelTop : ∀ {n : ℕ} (R : L₀.Relations n) (ts : Fin n → Fin c ⊕ ℕ),
      ξ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀)
    (hY_noInl : ∀ Y G γ, ξ = .existsGuarded Y G γ → ∀ k : Fin c, Sum.inl k ∉ Y)
    {g₂ : Fin c ⊕ ℕ → M₂} (hReal : ξ.Realize g₂) (hβ₀ : ∀ k : Fin c, β₀ k.1 = g₂ (Sum.inl k)) :
    ∃ (w₂ : ValidNode (Finset.range c) α₀ β₀ (GFBisimilarTuple Sigma₀)) (slot₂ : Fin c ⊕ ℕ → ℕ),
      (∀ z ∈ ξ.freeVars, slot₂ z ∈ nodeSlots (Finset.range c) w₂.1) ∧
      (∀ k : Fin c, Sum.inl k ∈ ξ.freeVars →
        embedSlot (Finset.range c) w₂.1 (slot₂ (Sum.inl k)) =
          embedSlot (Finset.range c) wRoot.1 k.1) ∧
      (∀ z ∈ ξ.freeVars, projRight (Finset.range c) β₀
        (embedSlot (Finset.range c) w₂.1 (slot₂ z)) = g₂ z) := by
  classical
  obtain ⟨Y, G, g₂', hGR, hFreeEq, hY_inl, hg₂'_out, hG⟩ :=
    witness_selfGuarded_guard Sigma₀ hWG hSelf hGuard hRelTop hY_noInl hReal
  let K := guardRetainedSlots G
  let F := guardFreshVars G
  let base := nodeBase (Finset.range c) wRoot.1
  let slot := guardSlotMap G base
  let Gnat : GFGuard L₀ ℕ := ⟨G.n, G.R, slot ∘ G.ts⟩
  have hK : K ⊆ nodeSlots (Finset.range c) wRoot.1 := by
    rw [hwRootSlots]
    exact guardRetainedSlots_subset G
  have hGvars : Gnat.vars =
      K ∪ (Finset.univ : Finset (Fin F.card)).image (fun j ↦ base + j.1) :=
    guardSlotMap_vars_eq G base
  let eF : ↥F ≃ Fin F.card := F.equivFin
  let β₂ : ℕ → M₂ := fun k ↦
    if hk₁ : k < base then nodeRight β₀ wRoot.1 k
    else if hk₂ : k < base + F.card then g₂' (eF.symm ⟨k - base, by omega⟩).1
    else Classical.arbitrary M₂
  have hAgreeK : ∀ k ∈ K, β₂ k = nodeRight β₀ wRoot.1 k := fun k hk ↦ by
    have hlt : k < base := lt_nodeBase (hK hk)
    simp only [β₂, hlt, ↓reduceDIte]
  have hβ₂_slot : ∀ z ∈ G.vars, β₂ (slot z) = g₂' z := by
    intro z hzG
    cases z with
    | inl k =>
      have hkK : k.1 ∈ K := mem_guardRetainedSlots_of_inl hzG
      have hlt : k.1 < base := lt_nodeBase (hK hkK)
      simp only [slot, guardSlotMap, β₂, hlt, ↓reduceDIte, hwRootRight, hβ₀ k]
      exact (hg₂'_out (Sum.inl k) (hY_inl k)).symm
    | inr r =>
      have hzF : Sum.inr r ∈ F :=
        Finset.mem_filter.mpr ⟨hzG, fun _ ↦ Sum.inr_ne_inl⟩
      have hidx := (eF ⟨Sum.inr r, hzF⟩).2
      have hslot_eq : slot (Sum.inr r) = base + (eF ⟨Sum.inr r, hzF⟩).1 := by
        dsimp only [slot, guardSlotMap]
        split_ifs with h
        · rfl
        · exact False.elim (h hzF)
      have hnlt : ¬ base + (eF ⟨Sum.inr r, hzF⟩).1 < base := by omega
      have hlt₂ : base + (eF ⟨Sum.inr r, hzF⟩).1 < base + F.card := by omega
      rw [hslot_eq]
      dsimp only [β₂]
      split_ifs
      have hfin : (⟨base + (eF ⟨Sum.inr r, hzF⟩).1 - base, by omega⟩ : Fin F.card) =
          eF ⟨Sum.inr r, hzF⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hfin, eF.symm_apply_apply]
  have hGnat : Gnat.Realize β₂ := by
    have hcomp : β₂ ∘ (slot ∘ G.ts) = g₂' ∘ G.ts :=
      funext fun i ↦ hβ₂_slot (G.ts i) (G.ts_mem_vars i)
    rw [GFGuard.realize_def] at hG ⊢
    simpa only [Gnat, hcomp] using hG
  let hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, GFBisimilarTuple Sigma₀ S α₁ β₁ →
      ∀ {K' : Finset ℕ}, K' ⊆ S → ∀ {m base' : ℕ}, (∀ k ∈ K', k < base') →
      ∀ {G' : GFGuard L₀ ℕ}, ⟨G'.n, G'.R⟩ ∈ Sigma₀ →
        G'.vars = K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1) →
        ∀ {β' : ℕ → M₂}, (∀ k ∈ K', β' k = β₁ k) → G'.Realize β' →
        ∃ α' : ℕ → M₁, (∀ k ∈ K', α' k = α₁ k) ∧
          GFBisimilarTuple Sigma₀
            (K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1)) α' β' := by
    intro S α₁ β₁ hB K' hK' m base' hbase G' hGR' hGv β' hAg hG'
    obtain ⟨α', hα', hB'⟩ := GFBisimilarTuple.exists_extension_of_isOmegaSaturated
      hsat₁ hB.symm hK' hbase hGR' hGv hAg hG'
    exact ⟨α', hα', hB'.symm⟩
  let w₂ := wRoot.stepRight Sigma₀ hZag hK hGR hGvars hAgreeK hGnat
  refine ⟨w₂, slot, ?_, ?_, ?_⟩
  · intro z hz
    have hzG : z ∈ G.vars := (hFreeEq ▸ hz |> Finset.mem_sdiff.mp).1
    rw [wRoot.nodeSlots_stepRight Sigma₀ hZag hK hGR hGvars hAgreeK hGnat]
    exact guardSlotMap_mem_vars base hzG
  · intro k hk
    have hkG : Sum.inl k ∈ G.vars := (hFreeEq ▸ hk |> Finset.mem_sdiff.mp).1
    have hkK : k.1 ∈ K := mem_guardRetainedSlots_of_inl hkG
    simpa only [slot, guardSlotMap] using
      wRoot.embedSlot_stepRight_of_mem Sigma₀ hZag hK hGR hGvars hAgreeK hGnat hkK
  · intro z hz
    have hzSdiff := Finset.mem_sdiff.mp (hFreeEq ▸ hz)
    have hslotMem : slot z ∈ nodeSlots (Finset.range c) w₂.1 := by
      rw [wRoot.nodeSlots_stepRight Sigma₀ hZag hK hGR hGvars hAgreeK hGnat]
      exact guardSlotMap_mem_vars base hzSdiff.1
    rw [wRoot.projRight_embedSlot_stepRight Sigma₀ hZag hK hGR hGvars hAgreeK hGnat hslotMem]
    exact (hβ₂_slot z hzSdiff.1).trans (hg₂'_out z hzSdiff.2)

private lemma falsify_of_agreeing_models {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {φ ψNeg : GFFormula L Var} {l : List (Σ n, L.Relations n)} (hl : l.Nodup)
    {ι : Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ → Var} (hι : Function.Injective ι)
    {φ₀ ψNeg₀ : GFFormula (RelListLang l) (Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ)}
    (hφ_eq : gfFormulaRename ι (φ₀.mapRel (relListInclusion l)) = φ)
    (hψ_eq : gfFormulaRename ι (ψNeg₀.mapRel (relListInclusion l)) = ψNeg)
    (hφ₀_WG : φ₀.WellGuarded) (hψ₀_WG : ψNeg₀.WellGuarded)
    (hφ₀_Self : φ₀.IsSelfGuarded) (hψ₀_Self : ψNeg₀.IsSelfGuarded)
    (Sigma₀ : Set (Σ n, (RelListLang l).Relations n))
    (hφ₀_Guard : φ₀.guardVocab ⊆ Sigma₀) (hψ₀_Guard : ψNeg₀.guardVocab ⊆ Sigma₀)
    (hφ₀_RelTop : ∀ {n : ℕ} (R : (RelListLang l).Relations n)
      (ts : Fin n → Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ),
      φ₀ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀)
    (hψ₀_RelTop : ∀ {n : ℕ} (R : (RelListLang l).Relations n)
      (ts : Fin n → Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ),
      ψNeg₀ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀)
    (hY₁_noInl : ∀ Y G γ, φ₀ = .existsGuarded Y G γ →
      ∀ k : Fin (φ.freeVars ∩ ψNeg.freeVars).card, Sum.inl k ∉ Y)
    (hY₂_noInl : ∀ Y G γ, ψNeg₀ = .existsGuarded Y G γ →
      ∀ k : Fin (φ.freeVars ∩ ψNeg.freeVars).card, Sum.inl k ∉ Y)
    (hFreeInter : ∀ z ∈ φ₀.freeVars, z ∈ ψNeg₀.freeVars →
      ∃ k : Fin (φ.freeVars ∩ ψNeg.freeVars).card, z = Sum.inl k)
    (hDisj : Disjoint (φ₀.relVocab \ Sigma₀) (ψNeg₀.relVocab \ Sigma₀))
    {M₁ M₂ : Type} [(RelListLang l).Structure M₁] [(RelListLang l).Structure M₂]
    [Nonempty M₁] [Nonempty M₂]
    {g₁ : Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ → M₁}
    {g₂ : Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ → M₂}
    (hφM₁ : φ₀.Realize g₁) (hψM₂ : ψNeg₀.Realize g₂)
    (hAgreeM : ∀ (χ : GFFormula (RelListLang l)
        (Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ)),
      χ.WellGuarded → χ.relVocab ⊆ Sigma₀ →
      (χ.freeVars : Set (Fin (φ.freeVars ∩ ψNeg.freeVars).card ⊕ ℕ)) ⊆ Sum.inl '' Set.univ →
      (χ.Realize g₁ ↔ χ.Realize g₂))
    (hImp : φ.Entails (.not ψNeg)) : False := by
  classical
  let c := (φ.freeVars ∩ ψNeg.freeVars).card
  let L₀ := RelListLang l
  let Δ₁ := φ₀.relVocab \ Sigma₀
  let Δ₂ := ψNeg₀.relVocab \ Sigma₀
  obtain ⟨U, hIncU⟩ := Ultrafilter.exists_isCountablyIncomplete_nat
  let M₁Star := Ultrapower U M₁
  let M₂Star := Ultrapower U M₂
  have _ : Nonempty M₁Star := (Ultrapower.nonempty_iff M₁ U).mpr inferInstance
  have _ : Nonempty M₂Star := (Ultrapower.nonempty_iff M₂ U).mpr inferInstance
  have _ : Countable L₀.Symbols := countable_symbols_relListLang l
  have hsat₁ : L₀.IsOmegaSaturated M₁Star :=
    Ultrafilter.isOmegaSaturated_ultrapower_of_isCountablyIncomplete hIncU M₁
  have hsat₂ : L₀.IsOmegaSaturated M₂Star :=
    Ultrafilter.isOmegaSaturated_ultrapower_of_isCountablyIncomplete hIncU M₂
  let g₁Star : Fin c ⊕ ℕ → M₁Star := Ultrapower.const U ∘ g₁
  let g₂Star : Fin c ⊕ ℕ → M₂Star := Ultrapower.const U ∘ g₂
  have hTransfer₁ : ∀ ξ : GFFormula L₀ (Fin c ⊕ ℕ), ξ.Realize g₁Star ↔ ξ.Realize g₁ := by
    intro ξ
    rw [← realize_gfToFormula g₁Star ξ, ← realize_gfToFormula g₁ ξ]
    exact Ultrapower.formula_realize_const U (gfToFormula ξ) g₁
  have hTransfer₂ : ∀ ξ : GFFormula L₀ (Fin c ⊕ ℕ), ξ.Realize g₂Star ↔ ξ.Realize g₂ := by
    intro ξ
    rw [← realize_gfToFormula g₂Star ξ, ← realize_gfToFormula g₂ ξ]
    exact Ultrapower.formula_realize_const U (gfToFormula ξ) g₂
  have hφM₁Star : φ₀.Realize g₁Star := (hTransfer₁ φ₀).mpr hφM₁
  have hψM₂Star : ψNeg₀.Realize g₂Star := (hTransfer₂ ψNeg₀).mpr hψM₂
  have hAgreeStar : ∀ (χ : GFFormula L₀ (Fin c ⊕ ℕ)), χ.WellGuarded → χ.relVocab ⊆ Sigma₀ →
      (χ.freeVars : Set (Fin c ⊕ ℕ)) ⊆ Sum.inl '' Set.univ →
      (χ.Realize g₁Star ↔ χ.Realize g₂Star) := fun χ h1 h2 h3 ↦
    (hTransfer₁ χ).trans ((hAgreeM χ h1 h2 h3).trans (hTransfer₂ χ).symm)
  let S₀ : Finset ℕ := Finset.range c
  let α₀ : ℕ → M₁Star := fun k ↦
    if hk : k < c then g₁Star (Sum.inl ⟨k, hk⟩) else Classical.arbitrary M₁Star
  let β₀ : ℕ → M₂Star := fun k ↦
    if hk : k < c then g₂Star (Sum.inl ⟨k, hk⟩) else Classical.arbitrary M₂Star
  have hα₀ : ∀ k : Fin c, α₀ k.1 = g₁Star (Sum.inl k) := fun k ↦ by
    simp only [α₀, k.2, ↓reduceDIte]
  have hβ₀ : ∀ k : Fin c, β₀ k.1 = g₂Star (Sum.inl k) := fun k ↦ by
    simp only [β₀, k.2, ↓reduceDIte]
  have hBisim₀ : GFBisimilarTuple Sigma₀ S₀ α₀ β₀ :=
    gfBisimilarTuple_of_closed_agree Sigma₀ hAgreeStar α₀ β₀ hα₀ hβ₀
  let wRoot : ValidNode S₀ α₀ β₀ (GFBisimilarTuple Sigma₀) := rootNode hBisim₀
  obtain ⟨w₁, slot₁, hSlot₁, hEmbed₁, hProj₁⟩ :=
    stepLeft_of_selfGuarded Sigma₀ hsat₂ wRoot (nodeSlots_rootNode hBisim₀)
      (nodeLeft_rootNode hBisim₀) hφ₀_WG hφ₀_Self hφ₀_Guard hφ₀_RelTop hY₁_noInl hφM₁Star hα₀
  obtain ⟨w₂, slot₂, hSlot₂, hEmbed₂, hProj₂⟩ :=
    stepRight_of_selfGuarded Sigma₀ hsat₁ wRoot (nodeSlots_rootNode hBisim₀)
      (nodeRight_rootNode hBisim₀) hψ₀_WG hψ₀_Self hψ₀_Guard hψ₀_RelTop hY₂_noInl hψM₂Star hβ₀
  let N := AmalgamTreeCarrier M₁Star M₂Star
  let S_am : L₀.Structure N := amalgamStructure L₀ Sigma₀ Δ₁ (GFBisimilarTuple Sigma₀) S₀ α₀ β₀
  let g_am : Fin c ⊕ ℕ → N := fun z ↦
    match z with
    | Sum.inl k => embedSlot S₀ wRoot.1 k.1
    | Sum.inr r =>
      if Sum.inr r ∈ φ₀.freeVars then embedSlot S₀ w₁.1 (slot₁ (Sum.inr r))
      else if Sum.inr r ∈ ψNeg₀.freeVars then embedSlot S₀ w₂.1 (slot₂ (Sum.inr r))
      else none
  have hCov₁ : ∀ z ∈ φ₀.freeVars, ∃ k ∈ nodeSlots S₀ w₁.1, embedSlot S₀ w₁.1 k = g_am z := by
    intro z hz
    refine ⟨slot₁ z, hSlot₁ z hz, ?_⟩
    cases z with
    | inl k => exact hEmbed₁ k hz
    | inr r => simp only [g_am, hz, ↓reduceIte]
  have hProjAm₁ : AgreeOn φ₀.freeVars (projLeft S₀ α₀ ∘ g_am) g₁Star := by
    intro z hz
    dsimp only [Function.comp_apply, g_am]
    cases z with
    | inl k => dsimp only; rw [← hEmbed₁ k hz]; exact hProj₁ (Sum.inl k) hz
    | inr r => simp only [hz, ↓reduceIte]; exact hProj₁ (Sum.inr r) hz
  have hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁Star} {β₁ : ℕ → M₂Star},
      GFBisimilarTuple Sigma₀ S α₁ β₁ →
      ∀ {K' : Finset ℕ}, K' ⊆ S → ∀ {m base' : ℕ}, (∀ k ∈ K', k < base') →
      ∀ {G' : GFGuard L₀ ℕ}, ⟨G'.n, G'.R⟩ ∈ Sigma₀ →
        G'.vars = K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1) →
        ∀ {α' : ℕ → M₁Star}, (∀ k ∈ K', α' k = α₁ k) → G'.Realize α' →
        ∃ β' : ℕ → M₂Star, (∀ k ∈ K', β' k = β₁ k) ∧
          GFBisimilarTuple Sigma₀
            (K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1)) α' β' := by
    intro S α₁ β₁ hB K' hK' m base' hbase G' hGR' hGv α' hAg hG'
    exact GFBisimilarTuple.exists_extension_of_isOmegaSaturated
      hsat₂ hB hK' hbase hGR' hGv hAg hG'
  have hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁Star} {β₁ : ℕ → M₂Star},
      GFBisimilarTuple Sigma₀ S α₁ β₁ →
      ∀ {K' : Finset ℕ}, K' ⊆ S → ∀ {m base' : ℕ}, (∀ k ∈ K', k < base') →
      ∀ {G' : GFGuard L₀ ℕ}, ⟨G'.n, G'.R⟩ ∈ Sigma₀ →
        G'.vars = K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1) →
        ∀ {β' : ℕ → M₂Star}, (∀ k ∈ K', β' k = β₁ k) → G'.Realize β' →
        ∃ α' : ℕ → M₁Star, (∀ k ∈ K', α' k = α₁ k) ∧
          GFBisimilarTuple Sigma₀
            (K' ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base' + j.1)) α' β' := by
    intro S α₁ β₁ hB K' hK' m base' hbase G' hGR' hGv β' hAg hG'
    obtain ⟨α', hα', hB'⟩ := GFBisimilarTuple.exists_extension_of_isOmegaSaturated
      hsat₁ hB.symm hK' hbase hGR' hGv hAg hG'
    exact ⟨α', hα', hB'.symm⟩
  have hφ₀_Rel : φ₀.relVocab ⊆ Sigma₀ ∪ Δ₁ := fun r hr ↦ by
    by_cases h : r ∈ Sigma₀
    · exact Or.inl h
    · exact Or.inr ⟨hr, h⟩
  have hψ₀_Rel : ψNeg₀.relVocab ⊆ Sigma₀ ∪ Δ₂ := fun r hr ↦ by
    by_cases h : r ∈ Sigma₀
    · exact Or.inl h
    · exact Or.inr ⟨hr, h⟩
  have hAmφ : @GFFormula.Realize L₀ (Fin c ⊕ ℕ) N S_am g_am φ₀ := by
    rw [@amalgam_realize_left_iff L₀ M₁Star M₂Star _ _ _ _ Sigma₀ Δ₁
      (GFBisimilarTuple Sigma₀) hZig S₀ α₀ β₀ (Fin c ⊕ ℕ) _ φ₀
      hφ₀_WG hφ₀_Guard hφ₀_Rel w₁ g_am hCov₁]
    exact (GFFormula.realize_congr hProjAm₁).mpr hφM₁Star
  have hNotMemφ : ∀ r : ℕ, Sum.inr r ∈ ψNeg₀.freeVars → Sum.inr r ∉ φ₀.freeVars := by
    intro r hr hφr
    rcases hFreeInter (Sum.inr r) hφr hr with ⟨_, hEq⟩
    exact Sum.inr_ne_inl hEq
  have hCov₂ : ∀ z ∈ ψNeg₀.freeVars, ∃ k ∈ nodeSlots S₀ w₂.1, embedSlot S₀ w₂.1 k = g_am z := by
    intro z hz
    refine ⟨slot₂ z, hSlot₂ z hz, ?_⟩
    cases z with
    | inl k => exact hEmbed₂ k hz
    | inr r => simp only [g_am, hNotMemφ r hz, ↓reduceIte, hz]
  have hProjAm₂ : AgreeOn ψNeg₀.freeVars (projRight S₀ β₀ ∘ g_am) g₂Star := by
    intro z hz
    dsimp only [Function.comp_apply, g_am]
    cases z with
    | inl k => dsimp only; rw [← hEmbed₂ k hz]; exact hProj₂ (Sum.inl k) hz
    | inr r => simp only [hNotMemφ r hz, ↓reduceIte, hz]; exact hProj₂ (Sum.inr r) hz
  have hAtom : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁Star} {β₁ : ℕ → M₂Star},
      GFBisimilarTuple Sigma₀ S α₁ β₁ → ∀ {n : ℕ} (R : L₀.Relations n) (ts : Fin n → ℕ),
        ⟨n, R⟩ ∈ Sigma₀ → (∀ i : Fin n, ts i ∈ S) →
        (Structure.RelMap R (α₁ ∘ ts) ↔ Structure.RelMap R (β₁ ∘ ts)) := by
    intro S α₁ β₁ hB n R ts hR hts
    exact hB.relMap_iff hR ts hts
  have hAmψ : @GFFormula.Realize L₀ (Fin c ⊕ ℕ) N S_am g_am ψNeg₀ := by
    rw [@amalgam_realize_right_iff L₀ M₁Star M₂Star _ _ _ _ Sigma₀ Δ₁ Δ₂ hDisj
      (GFBisimilarTuple Sigma₀) hAtom hZag S₀ α₀ β₀ (Fin c ⊕ ℕ) _ ψNeg₀
      hψ₀_WG hψ₀_Guard hψ₀_Rel w₂ g_am hCov₂]
    exact (GFFormula.realize_congr hProjAm₂).mpr hψM₂Star
  let S_exp : L.Structure N := @expandRelListStructure L l N S_am inferInstance
  let N_up := ULift.{w} N
  let S_up : L.Structure N_up := {
    funMap := fun _ _ ↦ ULift.up (Classical.arbitrary N)
    RelMap := fun R d ↦ @Structure.RelMap L N S_exp _ R (ULift.down ∘ d)
  }
  have _ : Nonempty N_up := ⟨ULift.up (Classical.arbitrary N)⟩
  let g_up : Fin c ⊕ ℕ → N_up := ULift.up ∘ g_am
  let g_fin : Var → N_up := fun v ↦
    if hv : ∃ z, ι z = v then g_up (Classical.choose hv) else ULift.up (Classical.arbitrary N)
  have hg_comp : g_fin ∘ ι = g_up := funext fun z ↦ by
    have hz : ∃ z', ι z' = ι z := ⟨z, rfl⟩
    simp only [Function.comp_apply, g_fin, hz, ↓reduceDIte]
    exact congrArg g_up (hι (Classical.choose_spec hz))
  have hLift : ∀ {δ : GFFormula L Var} {δ₀ : GFFormula L₀ (Fin c ⊕ ℕ)},
      gfFormulaRename ι (δ₀.mapRel (relListInclusion l)) = δ →
      @GFFormula.Realize L₀ (Fin c ⊕ ℕ) N S_am g_am δ₀ →
      @GFFormula.Realize L Var N_up S_up g_fin δ := by
    intro δ δ₀ hEq hδ₀
    have h1 : @GFFormula.Realize L (Fin c ⊕ ℕ) N S_exp g_am
        (δ₀.mapRel (relListInclusion l)) :=
      (@realize_expandRelListStructure_iff L (Fin c ⊕ ℕ) N l hl S_am inferInstance
        g_am δ₀).mpr hδ₀
    have h2 : @GFFormula.Realize L (Fin c ⊕ ℕ) N_up S_up g_up
        (δ₀.mapRel (relListInclusion l)) :=
      (@GFFormula.realize_comp_iff_of_surjective L (Fin c ⊕ ℕ) N_up N S_up S_exp
        ULift.down (fun x ↦ ⟨ULift.up x, rfl⟩)
        (δ₀.mapRel (relListInclusion l)) (fun R d _ ↦ Iff.rfl) g_up).mpr h1
    have h3 : @GFFormula.Realize L Var N_up S_up g_fin
        (gfFormulaRename ι (δ₀.mapRel (relListInclusion l))) := by
      rw [@realize_gfFormulaRename_iff L (Fin c ⊕ ℕ) Var N_up _ S_up ι hι g_fin]
      rwa [hg_comp]
    rwa [hEq] at h3
  exact ((@hImp N_up S_up inferInstance g_fin (hLift hφ_eq hAmφ)) :
    ¬ @GFFormula.Realize L Var N_up S_up g_fin ψNeg) (hLift hψ_eq hAmψ)

end RightAmalgam

/-! ### Hoogland–Marx Weak Craig Interpolation Theorem -/

/-- **Hoogland–Marx Weak Craig Interpolation Theorem for the Guarded Fragment**: every valid
implication $\varphi \models_{\mathrm{GF}} \neg \psi$ between well-guarded, self-guarded
$\mathrm{GF}$ formulas over an infinite variable type admits a weak Craig interpolant $\chi$
satisfying `GFFormula.IsWeakCraigInterpolant φ (.not ψ) χ`. -/
theorem hooglandMarx_weakCraigInterpolation
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] [Infinite Var]
    {φ ψNeg : GFFormula L Var}
    (hφWG : φ.WellGuarded) (hψWG : ψNeg.WellGuarded)
    (hφSelf : φ.IsSelfGuarded) (hψSelf : ψNeg.IsSelfGuarded)
    (hImp : φ.Entails (.not ψNeg)) :
    ∃ χ : GFFormula L Var, GFFormula.IsWeakCraigInterpolant φ (.not ψNeg) χ := by
  classical
  by_cases hLeft : ∃ (n : ℕ) (R : L.Relations n) (ts : Fin n → Var),
      φ = .rel R ts ∧ (⟨n, R⟩ : Σ k, L.Relations k) ∉ ψNeg.relVocab
  · rcases hLeft with ⟨n, R, ts, rfl, hNot⟩
    exact ⟨.top, weakCraig_of_rel_left_notMem R ts hNot hImp⟩
  by_cases hRight : ∃ (n : ℕ) (S : L.Relations n) (us : Fin n → Var),
      ψNeg = .rel S us ∧ (⟨n, S⟩ : Σ k, L.Relations k) ∉ φ.relVocab
  · rcases hRight with ⟨n, S, us, rfl, hNot⟩
    exact ⟨GFFormula.bot, weakCraig_of_rel_right_notMem S us hNot hImp⟩
  let C : Finset Var := φ.freeVars ∩ ψNeg.freeVars
  let V_all : Finset Var := gfAllVars φ ∪ gfAllVars ψNeg
  have hC_sub : C ⊆ V_all :=
    Finset.inter_subset_left.trans ((freeVars_subset_gfAllVars φ).trans Finset.subset_union_left)
  obtain ⟨ι, κ, hι_inj, hInv, hKappaInl, hι_C⟩ := exists_var_normalization C V_all hC_sub
  let φ_ren := gfFormulaRename κ φ
  let ψ_ren := gfFormulaRename κ ψNeg
  have hφ_ren_eq : gfFormulaRename ι φ_ren = φ :=
    gfFormulaRename_comp_id_on κ ι hInv Finset.subset_union_left
  have hψ_ren_eq : gfFormulaRename ι ψ_ren = ψNeg :=
    gfFormulaRename_comp_id_on κ ι hInv Finset.subset_union_right
  let l : List (Σ n, L.Relations n) := (gfFormulaRelList φ_ren ++ gfFormulaRelList ψ_ren).dedup
  have hl : l.Nodup := List.nodup_dedup _
  have hφ_mem : ∀ x ∈ φ_ren.relVocab, x ∈ l := fun x hx ↦
    List.mem_dedup.mpr (List.mem_append_left _ ((mem_gfFormulaRelList_iff φ_ren x).mpr hx))
  have hψ_mem : ∀ x ∈ ψ_ren.relVocab, x ∈ l := fun x hx ↦
    List.mem_dedup.mpr (List.mem_append_right _ ((mem_gfFormulaRelList_iff ψ_ren x).mpr hx))
  let φ₀ := restrictGFFormula l φ_ren hφ_mem
  let ψNeg₀ := restrictGFFormula l ψ_ren hψ_mem
  have hφ_eq : gfFormulaRename ι (φ₀.mapRel (relListInclusion l)) = φ := by
    rw [mapRel_relListInclusion_restrictGFFormula, hφ_ren_eq]
  have hψ_eq : gfFormulaRename ι (ψNeg₀.mapRel (relListInclusion l)) = ψNeg := by
    rw [mapRel_relListInclusion_restrictGFFormula, hψ_ren_eq]
  have hφ₀_WG : φ₀.WellGuarded :=
    (wellGuarded_restrictGFFormula l φ_ren hφ_mem).mpr (gfFormulaRename_wellGuarded κ hφWG)
  have hψ₀_WG : ψNeg₀.WellGuarded :=
    (wellGuarded_restrictGFFormula l ψ_ren hψ_mem).mpr (gfFormulaRename_wellGuarded κ hψWG)
  have hφ₀_Self : φ₀.IsSelfGuarded := by
    rw [isSelfGuarded_restrictGFFormula, gfFormulaRename_isSelfGuarded]
    exact hφSelf
  have hψ₀_Self : ψNeg₀.IsSelfGuarded := by
    rw [isSelfGuarded_restrictGFFormula, gfFormulaRename_isSelfGuarded]
    exact hψSelf
  let Sigma₀ : Set (Σ n, (RelListLang l).Relations n) :=
    { r | (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈
      (φ.relVocab ∩ ψNeg.relVocab) ∪ φ.guardVocab ∪ ψNeg.guardVocab }
  have hSigma₀ : ∀ r ∈ Sigma₀, (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈
      (φ.relVocab ∩ ψNeg.relVocab) ∪ φ.guardVocab ∪ ψNeg.guardVocab := fun _ hr ↦ hr
  rcases exists_weak_interpolant_or_agreeing_models Sigma₀ (φ₀ := φ₀) (ψNeg₀ := ψNeg₀) with
    ⟨χ₀, hχ₀_WG, hχ₀_Voc, hFree, hUnsat₁, hUnsat₂⟩ |
    ⟨M₁, M₂, _, _, _, _, g₁, g₂, hφM₁, hψM₂, hAgreeM⟩
  · exact ⟨_, lift_left_interpolant hι_inj hι_C hφ_eq hψ_eq Sigma₀ hSigma₀
      hχ₀_WG hχ₀_Voc hFree hUnsat₁ hUnsat₂⟩
  · exfalso
    have hφ₀_Guard : φ₀.guardVocab ⊆ Sigma₀ := by
      intro r hr
      have him : (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈ φ.guardVocab := by
        rw [← gfFormulaRename_guardVocab κ φ, ← guardVocab_restrictGFFormula l φ_ren hφ_mem]
        exact ⟨r, hr, rfl⟩
      exact Or.inl (Or.inr him)
    have hψ₀_Guard : ψNeg₀.guardVocab ⊆ Sigma₀ := by
      intro r hr
      have him : (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈ ψNeg.guardVocab := by
        rw [← gfFormulaRename_guardVocab κ ψNeg, ← guardVocab_restrictGFFormula l ψ_ren hψ_mem]
        exact ⟨r, hr, rfl⟩
      exact Or.inr him
    have hφ₀_RelTop : ∀ {n : ℕ} (R : (RelListLang l).Relations n) (ts : Fin n → Fin C.card ⊕ ℕ),
        φ₀ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀ := by
      intro n R ts hRel
      have hφRel : φ = .rel (relListInclusion l R) (ι ∘ ts) := by
        rw [← hφ_eq, hRel, GFFormula.mapRel_rel, gfFormulaRename_rel]
      have hMemΨ : (⟨n, relListInclusion l R⟩ : Σ k, L.Relations k) ∈ ψNeg.relVocab := by
        by_contra hNot
        exact hLeft ⟨n, relListInclusion l R, ι ∘ ts, hφRel, hNot⟩
      have hMemΦ : (⟨n, relListInclusion l R⟩ : Σ k, L.Relations k) ∈ φ.relVocab := by
        rw [hφRel, GFFormula.relVocab_rel]
        exact Set.mem_singleton _
      exact Or.inl (Or.inl ⟨hMemΦ, hMemΨ⟩)
    have hψ₀_RelTop : ∀ {n : ℕ} (R : (RelListLang l).Relations n) (ts : Fin n → Fin C.card ⊕ ℕ),
        ψNeg₀ = .rel R ts → ⟨n, R⟩ ∈ Sigma₀ := by
      intro n R ts hRel
      have hψRel : ψNeg = .rel (relListInclusion l R) (ι ∘ ts) := by
        rw [← hψ_eq, hRel, GFFormula.mapRel_rel, gfFormulaRename_rel]
      have hMemΦ : (⟨n, relListInclusion l R⟩ : Σ k, L.Relations k) ∈ φ.relVocab := by
        by_contra hNot
        exact hRight ⟨n, relListInclusion l R, ι ∘ ts, hψRel, hNot⟩
      have hMemΨ : (⟨n, relListInclusion l R⟩ : Σ k, L.Relations k) ∈ ψNeg.relVocab := by
        rw [hψRel, GFFormula.relVocab_rel]
        exact Set.mem_singleton _
      exact Or.inl (Or.inl ⟨hMemΦ, hMemΨ⟩)
    have hY₁_noInl : ∀ Y G γ, φ₀ = .existsGuarded Y G γ → ∀ k : Fin C.card, Sum.inl k ∉ Y := by
      intro Y G γ hEx k hkY
      have hEq : φ = .existsGuarded (Y.image ι)
          (gfGuardRename ι ⟨G.n, relListInclusion l G.R, G.ts⟩)
          (gfFormulaRename ι (γ.mapRel (relListInclusion l))) := by
        rw [← hφ_eq, hEx, GFFormula.mapRel_existsGuarded, gfFormulaRename_existsGuarded]
      have hvFree : ι (Sum.inl k) ∈ φ.freeVars := Finset.inter_subset_left (hι_C k)
      rw [hEq, GFFormula.freeVars_existsGuarded, Finset.mem_sdiff] at hvFree
      exact hvFree.2 (Finset.mem_image_of_mem ι hkY)
    have hY₂_noInl : ∀ Y G γ, ψNeg₀ = .existsGuarded Y G γ → ∀ k : Fin C.card, Sum.inl k ∉ Y := by
      intro Y G γ hEx k hkY
      have hEq : ψNeg = .existsGuarded (Y.image ι)
          (gfGuardRename ι ⟨G.n, relListInclusion l G.R, G.ts⟩)
          (gfFormulaRename ι (γ.mapRel (relListInclusion l))) := by
        rw [← hψ_eq, hEx, GFFormula.mapRel_existsGuarded, gfFormulaRename_existsGuarded]
      have hvFree : ι (Sum.inl k) ∈ ψNeg.freeVars := Finset.inter_subset_right (hι_C k)
      rw [hEq, GFFormula.freeVars_existsGuarded, Finset.mem_sdiff] at hvFree
      exact hvFree.2 (Finset.mem_image_of_mem ι hkY)
    have hFreeInter : ∀ z ∈ φ₀.freeVars, z ∈ ψNeg₀.freeVars → ∃ k : Fin C.card, z = Sum.inl k := by
      intro z hzφ hzψ
      rw [freeVars_restrictGFFormula] at hzφ hzψ
      rcases Finset.mem_image.mp (gfFormulaRename_freeVars κ φ hzφ) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (gfFormulaRename_freeVars κ ψNeg hzψ) with ⟨y, hy, hyEq⟩
      have hxV : x ∈ V_all := Finset.mem_union_left _ (freeVars_subset_gfAllVars φ hx)
      have hyV : y ∈ V_all := Finset.mem_union_right _ (freeVars_subset_gfAllVars ψNeg hy)
      have hxy : x = y := by
        calc
          x = ι (κ x) := (hInv x hxV).symm
          _ = ι (κ y) := congrArg ι hyEq.symm
          _ = y := hInv y hyV
      have hxC : x ∈ C := Finset.mem_inter.mpr ⟨hx, hxy ▸ hy⟩
      rcases (hKappaInl x).mpr hxC with ⟨k, hk⟩
      exact ⟨k, hk⟩
    have hDisj : Disjoint (φ₀.relVocab \ Sigma₀) (ψNeg₀.relVocab \ Sigma₀) := by
      rw [Set.disjoint_left]
      rintro r ⟨hrφ, hrNot⟩ ⟨hrψ, _⟩
      have himφ : (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈ φ.relVocab := by
        rw [← gfFormulaRename_relVocab κ φ, ← relVocab_restrictGFFormula l φ_ren hφ_mem]
        exact ⟨r, hrφ, rfl⟩
      have himψ : (⟨r.1, relListInclusion l r.2⟩ : Σ n, L.Relations n) ∈ ψNeg.relVocab := by
        rw [← gfFormulaRename_relVocab κ ψNeg, ← relVocab_restrictGFFormula l ψ_ren hψ_mem]
        exact ⟨r, hrψ, rfl⟩
      exact hrNot (Or.inl (Or.inl ⟨himφ, himψ⟩))
    exact falsify_of_agreeing_models hl hι_inj hφ_eq hψ_eq hφ₀_WG hψ₀_WG hφ₀_Self hψ₀_Self
      Sigma₀ hφ₀_Guard hψ₀_Guard hφ₀_RelTop hψ₀_RelTop hY₁_noInl hY₂_noInl hFreeInter hDisj
      hφM₁ hψM₂ hAgreeM hImp

end PaperLib.ModelTheory.GuardedFragment
