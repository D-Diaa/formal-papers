/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Classification.DistalTheory

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Data.Finset.Sort

/-!
# Distal Indiscernible Compactness Criterion and Distality Implies NIP

This module proves the finite-cut compactness criterion for non-distality and deduces that every
distal first-order theory is `NIP` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.ModelTheory.NIP.not_isDistal_of_finiteCut`: finite-cut indiscernibility witnesses over
  finite formula sets certify `¬ T.IsDistal` by compactness on `(ULift ℚ ⊕ₗ Unit) ⊕ₗ ULift ℚ`.
- `PaperLib.ModelTheory.NIP.isNIP_of_isDistal`: every distal first-order theory `T` is `NIP`,
  proved via the finite two-color hypergraph Ramsey theorem and the finite-cut compactness
  criterion.

## References

- Pierre Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic **164** (2013),
  no. 3, 294–318.
- Pierre Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University
  Press, 2015.
- Frank P. Ramsey, *On a problem of formal logic*, Proc. London Math. Soc. (2) **30** (1930),
  264–286.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace PaperLib.ModelTheory.NIP

/-! ### 1. Finite Indiscernible Extraction via Hypergraph Ramsey -/

section FiniteRamsey

private theorem orderEmbOfFin_image_strictMono {N r : ℕ} {f : Fin r → Fin N} (hf : StrictMono f)
    (hcard : (Finset.univ.image f).card = r) :
    ((Finset.univ.image f).orderEmbOfFin hcard : Fin r → Fin N) = f :=
  ((Finset.orderEmbOfFin _ hcard).strictMono.range_inj_of_wellFoundedLT hf).mp
    (by rw [Finset.range_orderEmbOfFin]; ext y; simp)

private theorem exists_ramsey_indiscernible_list :
    ∀ (rs : List ℕ) (m : ℕ), ∃ N : ℕ,
      ∀ {α : Type*} (P : ∀ i : Fin rs.length, (Fin (rs.get i) → α) → Prop) (a : Fin N → α),
        ∃ h : Fin m → Fin N, StrictMono h ∧
          ∀ (i : Fin rs.length) (f g : Fin (rs.get i) → Fin m),
            StrictMono f → StrictMono g → (P i (a ∘ h ∘ f) ↔ P i (a ∘ h ∘ g))
  | [], m => ⟨m, fun _ _ ↦ ⟨id, strictMono_id, fun i ↦ i.elim0⟩⟩
  | r :: rs, m => by
    classical
    obtain ⟨N₁, hN₁⟩ := exists_ramsey_indiscernible_list rs m
    obtain ⟨N₂, hN₂⟩ := Finset.exists_isHypergraphRamsey₂ r N₁ N₁
    refine ⟨N₂, fun P a ↦ ?_⟩
    let c : {e : Finset (Fin N₂) // e.card = r} → Fin 2 := fun e ↦
      if decide (P 0 (a ∘ e.1.orderEmbOfFin e.2)) then 0 else 1
    obtain ⟨H, col, hHc, hHcol⟩ : ∃ (H : Finset (Fin N₂)) (col : Bool),
        H.card = N₁ ∧ ∀ (s : Finset (Fin N₂)) (hs : s.card = r),
          s ⊆ H → decide (P 0 (a ∘ s.orderEmbOfFin hs)) = col := by
      rcases Finset.isHypergraphRamsey₂_iff.mp hN₂ c with ⟨H, hHc, hH0⟩ | ⟨H, hHc, hH1⟩
      · refine ⟨H, true, hHc, fun s hs hsH ↦ ?_⟩
        have hc := Finset.isUniformMono_iff.mp hH0 s hs hsH
        dsimp only [c] at hc
        split_ifs at hc with hdec
        · exact hdec
        · simp at hc
      · refine ⟨H, false, hHc, fun s hs hsH ↦ ?_⟩
        have hc := Finset.isUniformMono_iff.mp hH1 s hs hsH
        dsimp only [c] at hc
        split_ifs at hc with hdec
        · simp at hc
        · exact Bool.eq_false_iff.mpr hdec
    let e : Fin N₁ ↪o Fin N₂ := H.orderEmbOfFin hHc
    obtain ⟨h', hh'mono, hh'ind⟩ := hN₁ (fun i ↦ P i.succ) (a ∘ e)
    refine ⟨e ∘ h', e.strictMono.comp hh'mono, fun i ↦
      Fin.cases ?_ (fun j f g hf hg ↦ hh'ind j f g hf hg) i⟩
    intro f g hf hg
    have hval : ∀ k : Fin r → Fin m, StrictMono k → decide (P 0 (a ∘ (e ∘ h') ∘ k)) = col := by
      intro k hk
      have hcomp := (e.strictMono.comp hh'mono).comp hk
      have hsH : Finset.univ.image ((e ∘ h') ∘ k) ⊆ H := by
        rintro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact Finset.orderEmbOfFin_mem H hHc (h' (k u))
      have hsc : (Finset.univ.image ((e ∘ h') ∘ k)).card = r := by
        rw [Finset.card_image_of_injective _ hcomp.injective, Finset.card_univ, Fintype.card_fin]
      have hcs := hHcol _ hsc hsH
      rwa [orderEmbOfFin_image_strictMono hcomp hsc] at hcs
    simpa only [decide_eq_decide] using (hval f hf).trans (hval g hg).symm

end FiniteRamsey

/-! ### 2. Compactness Criterion for Non-Distality -/

section CompactnessCriterion

private def constSubst {L : Language.{u, v}} {C α : Type*} (φ : L.Formula α) (f : α → C) :
    L[[C]].Sentence :=
  ((L.lhomWithConstants C).onFormula φ).subst (fun x ↦ Constants.term (L.con (f x)))

private theorem realize_constSubst {L : Language.{u, v}} {C α : Type*}
    {M : Type*} [L.Structure M] [Language.Structure (L[[C]]) M]
    [(L.lhomWithConstants C).IsExpansionOn M]
    (φ : L.Formula α) (f : α → C) :
    M ⊨ constSubst φ f ↔ φ.Realize (fun x ↦ ((L.con (f x) : L[[C]].Constants) : M)) := by
  simp only [Sentence.Realize, constSubst, Formula.Realize, BoundedFormula.realize_subst,
    Term.realize_constants]
  exact LHom.realize_onFormula (L.lhomWithConstants C) φ

private def memRatPair {I : Type*} (S₁ S₂ : Finset I) (j : (I ⊕ₗ Unit) ⊕ₗ I) : Prop :=
  match ofLex j with
  | Sum.inl y => match ofLex y with | Sum.inl a => a ∈ S₁ | Sum.inr () => True
  | Sum.inr b => b ∈ S₂

private def memRatSum {I : Type*} (S₁ S₂ : Finset I) (i : I ⊕ₗ I) : Prop :=
  match ofLex i with | Sum.inl a => a ∈ S₁ | Sum.inr b => b ∈ S₂

private def finMapFromRatSet {I : Type*} [LinearOrder I] (S₁ S₂ : Finset I) :
    ((I ⊕ₗ Unit) ⊕ₗ I) → Fin (2 * (S₁.card + S₂.card) + 1) := fun j ↦
  let k := S₁.card + S₂.card
  match ofLex j with
  | Sum.inl y => match ofLex y with
    | Sum.inl i₁ => if h : i₁ ∈ S₁ then
        ⟨((S₁.orderIsoOfFin rfl).symm ⟨i₁, h⟩).1, by
          have := ((S₁.orderIsoOfFin rfl).symm ⟨i₁, h⟩).2; omega⟩
      else ⟨0, by omega⟩
    | Sum.inr () => ⟨k, by omega⟩
  | Sum.inr i₂ => if h : i₂ ∈ S₂ then
      ⟨k + 1 + ((S₂.orderIsoOfFin rfl).symm ⟨i₂, h⟩).1, by
        have := ((S₂.orderIsoOfFin rfl).symm ⟨i₂, h⟩).2; omega⟩
    else ⟨0, by omega⟩

private theorem finMapFromRatSet_strictMono {I : Type*} [LinearOrder I] (S₁ S₂ : Finset I)
    {j₁ j₂ : (I ⊕ₗ Unit) ⊕ₗ I} (hj : j₁ < j₂)
    (h₁ : memRatPair S₁ S₂ j₁) (h₂ : memRatPair S₁ S₂ j₂) :
    finMapFromRatSet S₁ S₂ j₁ < finMapFromRatSet S₁ S₂ j₂ := by
  dsimp only [finMapFromRatSet]
  rcases h1 : ofLex j₁ with y₁ | i₁ <;> rcases h2 : ofLex j₂ with y₂ | i₂ <;>
    rw [Sum.Lex.lt_def, h1, h2] at hj
  · rcases hy1 : ofLex y₁ with a₁ | ⟨⟩ <;> rcases hy2 : ofLex y₂ with a₂ | ⟨⟩
    · simp only [memRatPair, h1, hy1] at h₁
      simp only [memRatPair, h2, hy2] at h₂
      cases hj with | inl h =>
        rw [Sum.Lex.lt_def, hy1, hy2] at h
        cases h with | inl hlt =>
          simp only [hy1, hy2, h₁, h₂, ↓reduceDIte, Fin.mk_lt_mk]
          exact (S₁.orderIsoOfFin rfl).symm.strictMono (show (⟨a₁, h₁⟩ : S₁) < ⟨a₂, h₂⟩ from hlt)
    · simp only [memRatPair, h1, hy1] at h₁
      simp only [hy1, hy2, h₁, ↓reduceDIte, Fin.mk_lt_mk]
      have := ((S₁.orderIsoOfFin rfl).symm ⟨a₁, h₁⟩).2
      omega
    · cases hj with | inl h => rw [Sum.Lex.lt_def, hy1, hy2] at h; cases h
    · cases hj with | inl h => rw [Sum.Lex.lt_def, hy1, hy2] at h; cases h with | inr h => cases h
  · simp only [memRatPair, h2] at h₂
    rcases hy1 : ofLex y₁ with a₁ | ⟨⟩
    · simp only [memRatPair, h1, hy1] at h₁
      simp only [hy1, h₁, h₂, ↓reduceDIte, Fin.mk_lt_mk]
      have := ((S₁.orderIsoOfFin rfl).symm ⟨a₁, h₁⟩).2
      omega
    · simp only [hy1, h₂, ↓reduceDIte, Fin.mk_lt_mk]
      omega
  · cases hj
  · simp only [memRatPair, h1] at h₁
    simp only [memRatPair, h2] at h₂
    cases hj with | inr hlt =>
      simp only [h₁, h₂, ↓reduceDIte, Fin.mk_lt_mk]
      exact Nat.add_lt_add_left
        ((S₂.orderIsoOfFin rfl).symm.strictMono (show (⟨i₁, h₁⟩ : S₂) < ⟨i₂, h₂⟩ from hlt)) _

private theorem finMapFromRatSet_distalCutEmbed_ne_cut {I : Type*} [LinearOrder I]
    (S₁ S₂ : Finset I) (i : I ⊕ₗ I) (hi : memRatSum S₁ S₂ i) :
    finMapFromRatSet S₁ S₂ (distalCutEmbed i) ≠ ⟨S₁.card + S₂.card, by omega⟩ := by
  rcases hx : ofLex i with a | b <;> simp only [memRatSum, hx] at hi
  · rw [show distalCutEmbed i = toLex (Sum.inl (toLex (Sum.inl a))) by
      rw [distalCutEmbed_def, hx] ]
    simp only [finMapFromRatSet, ofLex_toLex, hi, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have := ((S₁.orderIsoOfFin rfl).symm ⟨a, hi⟩).2
    omega
  · rw [show distalCutEmbed i = toLex (Sum.inr b) by rw [distalCutEmbed_def, hx] ]
    simp only [finMapFromRatSet, ofLex_toLex, hi, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega

private def cutPoint {I : Type*} : (I ⊕ₗ Unit) ⊕ₗ I :=
  toLex (Sum.inl (toLex (Sum.inr ())))

private abbrev cutConstSet (m n : ℕ) (I : Type*) : Type _ :=
  (((I ⊕ₗ Unit) ⊕ₗ I) × Fin m) ⊕ Fin n

private def cutEmptyIndiscSentences {L : Language.{u, v}} {m n : ℕ} {I : Type*} [LinearOrder I] :
    Set L[[cutConstSet m n I]].Sentence :=
  { σ | ∃ (r : ℕ) (ψ : L.Formula (Fin r × Fin m)) (f g : Fin r → (I ⊕ₗ Unit) ⊕ₗ I),
      StrictMono f ∧ StrictMono g ∧
      σ = (constSubst ψ (fun q ↦ Sum.inl (f q.1, q.2)) ⇔
        constSubst ψ (fun q ↦ Sum.inl (g q.1, q.2))) }

private def cutAvoidIndiscSentences {L : Language.{u, v}} {m n : ℕ} {I : Type*} [LinearOrder I] :
    Set L[[cutConstSet m n I]].Sentence :=
  { σ | ∃ (r : ℕ) (ψ : L.Formula (Fin n ⊕ (Fin r × Fin m))) (f g : Fin r → I ⊕ₗ I),
      StrictMono f ∧ StrictMono g ∧
      σ = (constSubst ψ (Sum.elim Sum.inr (fun q ↦ Sum.inl (distalCutEmbed (f q.1), q.2))) ⇔
        constSubst ψ (Sum.elim Sum.inr (fun q ↦ Sum.inl (distalCutEmbed (g q.1), q.2)))) }

private def cutSepSentences {L : Language.{u, v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    (I : Type*) : Set L[[cutConstSet m n I]].Sentence :=
  { σ | ∃ i : I ⊕ₗ I,
      σ = ∼ (constSubst φ (Sum.elim (fun u ↦ Sum.inl (cutPoint, u)) Sum.inr) ⇔
        constSubst φ (Sum.elim (fun u ↦ Sum.inl (distalCutEmbed i, u)) Sum.inr)) }

private def cutTheory {L : Language.{u, v}} (T : L.Theory) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (I : Type*) [LinearOrder I] :
    L[[cutConstSet m n I]].Theory :=
  ((L.lhomWithConstants (cutConstSet m n I)).onTheory T ∪ cutEmptyIndiscSentences) ∪
    (cutAvoidIndiscSentences ∪ cutSepSentences φ I)

private theorem isSatisfiable_cutTheory {L : Language.{u, v}} {T : L.Theory} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n))
    (hfin : ∀ (k : ℕ) (Δ₁ : Finset (Σ r : ℕ, L.Formula (Fin r × Fin m)))
      (Δ₂ : Finset (Σ r : ℕ, L.Formula (Fin n ⊕ (Fin r × Fin m)))),
      ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M), M ⊨ T ∧
        ∃ (e : Fin (2 * k + 1) → Fin m → M) (b : Fin n → M),
          (∀ p ∈ Δ₁, ∀ f g : Fin p.1 → Fin (2 * k + 1), StrictMono f → StrictMono g →
            (p.2.Realize (fun q ↦ e (f q.1) q.2) ↔ p.2.Realize (fun q ↦ e (g q.1) q.2))) ∧
          (∀ p ∈ Δ₂, ∀ f g : Fin p.1 → Fin (2 * k + 1), StrictMono f → StrictMono g →
            (∀ u, f u ≠ ⟨k, by omega⟩) → (∀ u, g u ≠ ⟨k, by omega⟩) →
            (p.2.Realize (Sum.elim b (fun q ↦ e (f q.1) q.2)) ↔
              p.2.Realize (Sum.elim b (fun q ↦ e (g q.1) q.2)))) ∧
          (∀ i : Fin (2 * k + 1), i ≠ ⟨k, by omega⟩ →
            ¬ (φ.Realize (Sum.elim (e ⟨k, by omega⟩) b) ↔ φ.Realize (Sum.elim (e i) b)))) :
    (cutTheory T φ (ULift.{max u v} ℚ)).IsSatisfiable := by
  classical
  let I := ULift.{max u v} ℚ
  let J := (I ⊕ₗ Unit) ⊕ₗ I
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro Γ₀ hΓ₀
  let jOf (side : Bool) : J → Finset I := fun j ↦
    match side, ofLex j with
    | false, Sum.inl y => match ofLex y with | Sum.inl a => {a} | Sum.inr () => ∅
    | true, Sum.inr b => {b}
    | _, _ => ∅
  let sOf (side : Bool) : L[[cutConstSet m n I]].Sentence → Finset I := fun σ ↦
    (if h : σ ∈ (cutEmptyIndiscSentences (L := L) (m := m) (n := n) (I := I)) then
        Finset.univ.biUnion (fun u ↦
          jOf side (h.choose_spec.choose_spec.choose u) ∪
            jOf side (h.choose_spec.choose_spec.choose_spec.choose u)) else ∅) ∪
    (if h : σ ∈ (cutAvoidIndiscSentences (L := L) (m := m) (n := n) (I := I)) then
        Finset.univ.biUnion (fun u ↦
          jOf side (distalCutEmbed (h.choose_spec.choose_spec.choose u)) ∪
            jOf side (distalCutEmbed (h.choose_spec.choose_spec.choose_spec.choose u))) else ∅) ∪
    (if h : σ ∈ cutSepSentences φ I then jOf side (distalCutEmbed h.choose) else ∅)
  let S₁ := Γ₀.biUnion (sOf false)
  let S₂ := Γ₀.biUnion (sOf true)
  let Δ₁ : Finset (Σ r : ℕ, L.Formula (Fin r × Fin m)) :=
    Γ₀.biUnion fun σ ↦
      if h : σ ∈ (cutEmptyIndiscSentences (L := L) (m := m) (n := n) (I := I)) then
        {⟨h.choose, h.choose_spec.choose⟩} else ∅
  let Δ₂ : Finset (Σ r : ℕ, L.Formula (Fin n ⊕ (Fin r × Fin m))) :=
    Γ₀.biUnion fun σ ↦
      if h : σ ∈ (cutAvoidIndiscSentences (L := L) (m := m) (n := n) (I := I)) then
        {⟨h.choose, h.choose_spec.choose⟩} else ∅
  obtain ⟨M, _, _, hMT, e, b, hΔ₁, hΔ₂, hcut⟩ := hfin (S₁.card + S₂.card) Δ₁ Δ₂
  let π := finMapFromRatSet S₁ S₂
  let _ : (Language.constantsOn (cutConstSet m n I)).Structure M :=
    constantsOn.structure (Sum.elim (fun p ↦ e (π p.1) p.2) b)
  let _ : L[[cutConstSet m n I]].Structure M := L.withConstantsStructure (cutConstSet m n I)
  have _ : (L.lhomWithConstants (cutConstSet m n I)).IsExpansionOn M := inferInstance
  have hmem : ∀ j : J, jOf false j ⊆ S₁ → jOf true j ⊆ S₂ → memRatPair S₁ S₂ j := by
    intro j hL hR
    rcases hj : ofLex j with y | a
    · rcases hy : ofLex y with a | ⟨⟩
      · simp only [memRatPair, hj, hy]; exact hL (by simp [jOf, hj, hy])
      · simp only [memRatPair, hj, hy]
    · simp only [memRatPair, hj]; exact hR (by simp [jOf, hj])
  have hmemSum : ∀ i : I ⊕ₗ I,
      jOf false (distalCutEmbed i) ⊆ S₁ → jOf true (distalCutEmbed i) ⊆ S₂ →
      memRatSum S₁ S₂ i := fun i hL hR ↦ by
    unfold memRatSum
    rcases hi : ofLex i with a | a
    · exact hL (by simp [jOf, distalCutEmbed_def, hi])
    · exact hR (by simp [jOf, distalCutEmbed_def, hi])
  have hmem_de : ∀ i, memRatSum S₁ S₂ i → memRatPair S₁ S₂ (distalCutEmbed i) := fun i hi ↦ by
    unfold memRatPair
    rcases hix : ofLex i with a | a <;>
      simp only [memRatSum, hix] at hi <;> simp [distalCutEmbed_def, hix, hi]
  have hMΓ₀ : M ⊨ (Γ₀ : L[[cutConstSet m n I]].Theory) :=
      (Theory.model_iff (Γ₀ : L[[cutConstSet m n I]].Theory)).mpr fun σ hσ ↦ by
    rcases hΓ₀ hσ with (hT | hP₁) | (hP₂ | hP₃)
    · rcases hT with ⟨τ, hτ, rfl⟩
      rw [LHom.realize_onSentence (M := M)]
      exact (Theory.model_iff T).mp hMT τ hτ
    · let r := hP₁.choose
      let ψ := hP₁.choose_spec.choose
      let f := hP₁.choose_spec.choose_spec.choose
      let g := hP₁.choose_spec.choose_spec.choose_spec.choose
      obtain ⟨hf, hg, hσeq⟩ := hP₁.choose_spec.choose_spec.choose_spec.choose_spec
      rw [hσeq]
      simp only [Sentence.realize_iff, realize_constSubst]
      have hψ : ⟨r, ψ⟩ ∈ Δ₁ := Finset.mem_biUnion.mpr ⟨σ, hσ, by simp [hP₁, r, ψ]⟩
      have hsub : ∀ side u, jOf side (f u) ⊆ Γ₀.biUnion (sOf side) ∧
          jOf side (g u) ⊆ Γ₀.biUnion (sOf side) := fun side u ↦
        ⟨fun x hx ↦ Finset.mem_biUnion.mpr ⟨σ, hσ, by
            simp only [sOf, hP₁, ↓reduceDIte, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_univ, true_and]; exact Or.inl (Or.inl ⟨u, Or.inl hx⟩)⟩,
         fun x hx ↦ Finset.mem_biUnion.mpr ⟨σ, hσ, by
            simp only [sOf, hP₁, ↓reduceDIte, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_univ, true_and]; exact Or.inl (Or.inl ⟨u, Or.inr hx⟩)⟩⟩
      exact hΔ₁ ⟨r, ψ⟩ hψ (π ∘ f) (π ∘ g)
        (fun u v huv ↦ finMapFromRatSet_strictMono S₁ S₂ (hf huv)
          (hmem _ (hsub false u).1 (hsub true u).1)
          (hmem _ (hsub false v).1 (hsub true v).1))
        (fun u v huv ↦ finMapFromRatSet_strictMono S₁ S₂ (hg huv)
          (hmem _ (hsub false u).2 (hsub true u).2)
          (hmem _ (hsub false v).2 (hsub true v).2))
    · let r := hP₂.choose
      let ψ := hP₂.choose_spec.choose
      let f := hP₂.choose_spec.choose_spec.choose
      let g := hP₂.choose_spec.choose_spec.choose_spec.choose
      obtain ⟨hf, hg, hσeq⟩ := hP₂.choose_spec.choose_spec.choose_spec.choose_spec
      rw [hσeq]
      simp only [Sentence.realize_iff, realize_constSubst]
      have hψ : ⟨r, ψ⟩ ∈ Δ₂ := Finset.mem_biUnion.mpr ⟨σ, hσ, by simp [hP₂, r, ψ]⟩
      have hsub : ∀ side u, jOf side (distalCutEmbed (f u)) ⊆ Γ₀.biUnion (sOf side) ∧
          jOf side (distalCutEmbed (g u)) ⊆ Γ₀.biUnion (sOf side) := fun side u ↦
        ⟨fun x hx ↦ Finset.mem_biUnion.mpr ⟨σ, hσ, by
            simp only [sOf, hP₂, ↓reduceDIte, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨u, Or.inl hx⟩)⟩,
         fun x hx ↦ Finset.mem_biUnion.mpr ⟨σ, hσ, by
            simp only [sOf, hP₂, ↓reduceDIte, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨u, Or.inr hx⟩)⟩⟩
      have hmf : ∀ u, memRatSum S₁ S₂ (f u) := fun u ↦ hmemSum _ (hsub false u).1 (hsub true u).1
      have hmg : ∀ u, memRatSum S₁ S₂ (g u) := fun u ↦ hmemSum _ (hsub false u).2 (hsub true u).2
      convert hΔ₂ ⟨r, ψ⟩ hψ (π ∘ distalCutEmbed ∘ f) (π ∘ distalCutEmbed ∘ g)
        (fun u v huv ↦ finMapFromRatSet_strictMono S₁ S₂ (strictMono_distalCutEmbed (hf huv))
          (hmem_de _ (hmf u)) (hmem_de _ (hmf v)))
        (fun u v huv ↦ finMapFromRatSet_strictMono S₁ S₂ (strictMono_distalCutEmbed (hg huv))
          (hmem_de _ (hmg u)) (hmem_de _ (hmg v)))
        (fun u ↦ finMapFromRatSet_distalCutEmbed_ne_cut S₁ S₂ (f u) (hmf u))
        (fun u ↦ finMapFromRatSet_distalCutEmbed_ne_cut S₁ S₂ (g u) (hmg u)) using 2 <;>
        (ext x; rcases x with _ | _ <;> rfl)
    · let i := hP₃.choose
      have hP₃' : σ ∈ cutSepSentences φ I := hP₃
      rw [hP₃.choose_spec]
      simp only [Sentence.realize_not, Sentence.realize_iff, realize_constSubst]
      have hi : memRatSum S₁ S₂ i := hmemSum i
        (fun x hx ↦ Finset.mem_biUnion.mpr ⟨σ, hσ, by
          simp only [sOf, hP₃', ↓reduceDIte, Finset.mem_union]; exact Or.inr hx⟩)
        (fun x hx ↦ Finset.mem_biUnion.mpr ⟨σ, hσ, by
          simp only [sOf, hP₃', ↓reduceDIte, Finset.mem_union]; exact Or.inr hx⟩)
      have hres := hcut (π (distalCutEmbed i)) (finMapFromRatSet_distalCutEmbed_ne_cut S₁ S₂ i hi)
      intro h
      apply hres
      convert h using 2 <;> (ext x; rcases x with _ | _ <;> rfl)
  exact Theory.Model.isSatisfiable (M := M)

/-- **Finite-Cut Compactness Criterion for Non-Distality**: if for every `k` and finite sets of
formulas `Δ₁`, `Δ₂` there is a nonempty model `M ⊨ T` with a `(2 * k + 1)`-tuple sequence `e`
and parameter `b` such that `e` is `Δ₁`-indiscernible, `e` without index `k` is
`Δ₂`-indiscernible over `b`, and `φ(e k, b)` differs from `φ(e i, b)` for all `i ≠ k`, then
`T` is not distal. -/
theorem not_isDistal_of_finiteCut
    {L : Language.{u, v}} {T : L.Theory} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n))
    (hfin : ∀ (k : ℕ) (Δ₁ : Finset (Σ r : ℕ, L.Formula (Fin r × Fin m)))
      (Δ₂ : Finset (Σ r : ℕ, L.Formula (Fin n ⊕ (Fin r × Fin m)))),
      ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M), M ⊨ T ∧
        ∃ (e : Fin (2 * k + 1) → Fin m → M) (b : Fin n → M),
          (∀ p ∈ Δ₁, ∀ f g : Fin p.1 → Fin (2 * k + 1), StrictMono f → StrictMono g →
            (p.2.Realize (fun q ↦ e (f q.1) q.2) ↔ p.2.Realize (fun q ↦ e (g q.1) q.2))) ∧
          (∀ p ∈ Δ₂, ∀ f g : Fin p.1 → Fin (2 * k + 1), StrictMono f → StrictMono g →
            (∀ u, f u ≠ ⟨k, by omega⟩) → (∀ u, g u ≠ ⟨k, by omega⟩) →
            (p.2.Realize (Sum.elim b (fun q ↦ e (f q.1) q.2)) ↔
              p.2.Realize (Sum.elim b (fun q ↦ e (g q.1) q.2)))) ∧
          (∀ i : Fin (2 * k + 1), i ≠ ⟨k, by omega⟩ →
            ¬ (φ.Realize (Sum.elim (e ⟨k, by omega⟩) b) ↔ φ.Realize (Sum.elim (e i) b)))) :
    ¬ T.IsDistal := by
  classical
  let I := ULift.{max u v} ℚ
  have _ : NoMaxOrder I := ⟨fun ⟨q⟩ ↦ let ⟨r, h⟩ := exists_gt q; ⟨⟨r⟩, h⟩⟩
  have _ : NoMinOrder I := ⟨fun ⟨q⟩ ↦ let ⟨r, h⟩ := exists_lt q; ⟨⟨r⟩, h⟩⟩
  -- Step 1: By compactness, obtain a model `N ⊨ cutTheory T φ I`.
  have hΓsat := isSatisfiable_cutTheory φ hfin
  intro hdist
  obtain ⟨N⟩ := hΓsat
  have hNΓ_mem : ∀ σ ∈ cutTheory T φ I, (N : Type (max u v)) ⊨ σ :=
    (Theory.model_iff (cutTheory T φ I)).mp inferInstance
  let _ : L.Structure N := (L.lhomWithConstants (cutConstSet m n I)).reduct N
  have _ : (L.lhomWithConstants (cutConstSet m n I)).IsExpansionOn N :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants (cutConstSet m n I)) N
  have hNT : (N : Type (max u v)) ⊨ T := (Theory.model_iff T).mpr fun τ hτ ↦ by
    rw [← LHom.realize_onSentence (M := N) (L.lhomWithConstants (cutConstSet m n I))]
    exact hNΓ_mem _ (Or.inl (Or.inl ⟨τ, hτ, rfl⟩))
  let a : ((I ⊕ₗ Unit) ⊕ₗ I) → Fin m → N :=
    fun j u ↦ ((L.con (Sum.inl (j, u)) : L[[cutConstSet m n I]].Constants) : N)
  let b : Fin n → N := fun u ↦ ((L.con (Sum.inr u) : L[[cutConstSet m n I]].Constants) : N)
  let A : Set N := Set.range b
  -- Step 2: Verify `∅`-indiscernibility of `a` and `A`-indiscernibility of `a ∘ distalCutEmbed`.
  have ha_empty : L.IsIndiscernibleSeq (∅ : Set N) a := by
    intro r f g hf hg ψ
    let ψ₀ : L.Formula ((∅ : Set N) ⊕ (Fin r × Fin m)) := BoundedFormula.constantsVarsEquiv ψ
    let δ : L.Formula (Fin r × Fin m) := ψ₀.relabel (Sum.elim (fun x ↦ False.elim x.2) id)
    have hδ : ∀ h : Fin r → (I ⊕ₗ Unit) ⊕ₗ I,
        ψ.Realize (fun q ↦ a (h q.1) q.2) ↔ δ.Realize (fun q ↦ a (h q.1) q.2) := fun h ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.realize_relabel]
      exact iff_of_eq (congrArg (BoundedFormula.Realize ψ₀ · default) (by
        ext x
        rcases x with ⟨_, hx⟩ | q
        · exact False.elim hx
        · rfl))
    rw [hδ f, hδ g]
    simpa only [Sentence.realize_iff, realize_constSubst] using
      hNΓ_mem _ (Or.inl (Or.inr ⟨r, δ, f, g, hf, hg, rfl⟩))
  have ha_A : L.IsIndiscernibleSeq A (a ∘ distalCutEmbed) := by
    intro r f g hf hg ψ
    let ψ₀ : L.Formula (↥A ⊕ (Fin r × Fin m)) := BoundedFormula.constantsVarsEquiv ψ
    let δ : L.Formula (Fin n ⊕ (Fin r × Fin m)) :=
      ψ₀.relabel (Sum.elim (fun x : ↥A ↦ Sum.inl x.2.choose) Sum.inr)
    have hδ : ∀ h : Fin r → I ⊕ₗ I,
        ψ.Realize (fun q ↦ (a ∘ distalCutEmbed) (h q.1) q.2) ↔
          δ.Realize (Sum.elim b (fun q ↦ a (distalCutEmbed (h q.1)) q.2)) := fun h ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.realize_relabel]
      exact iff_of_eq (congrArg (BoundedFormula.Realize ψ₀ · default) (by
        ext x
        rcases x with x | q
        · exact x.2.choose_spec.symm
        · rfl))
    rw [hδ f, hδ g]
    have hsat := hNΓ_mem _ (Or.inr (Or.inl ⟨r, δ, f, g, hf, hg, rfl⟩))
    simp only [Sentence.realize_iff, realize_constSubst] at hsat
    convert hsat using 2 <;> (ext x; rcases x with _ | _ <;> rfl)
  -- Step 3: Distality forces `a cutPoint` and `a (distalCutEmbed i₀)` to share their `A`-type,
  -- contradicting the separation sentence in `cutSepSentences φ I`.
  let i₀ : I ⊕ₗ I := toLex (Sum.inl ⟨0⟩)
  have hsame := ((Theory.isDistal_iff.mp hdist) N hNT m I I A a ha_empty ha_A).sameTupleTypeOver
    cutPoint (distalCutEmbed i₀)
  let φ_A : L[[A]].Formula (Fin m) := ((L.lhomWithConstants A).onFormula φ).subst
    (Sum.elim (fun u : Fin m ↦ Term.var u)
      (fun j : Fin n ↦ Constants.term (L.con (⟨b j, Set.mem_range_self j⟩ : A))))
  have hφ_A : ∀ j : (I ⊕ₗ Unit) ⊕ₗ I, φ_A.Realize (a j) ↔ φ.Realize (Sum.elim (a j) b) :=
    fun j ↦ by
      simp only [φ_A, Formula.Realize, BoundedFormula.realize_subst]
      rw [show (fun x ↦ Term.realize (a j) _) = Sum.elim (a j) b by
        ext x; rcases x with _ | _ <;> simp [Term.realize_constants] ]
      exact LHom.realize_onFormula (L.lhomWithConstants A) φ
  have hneq := hNΓ_mem _ (Or.inr (Or.inr ⟨i₀, rfl⟩))
  simp only [Sentence.realize_not, Sentence.realize_iff, realize_constSubst] at hneq
  apply hneq
  convert (hφ_A cutPoint).symm.trans ((hsame φ_A).trans (hφ_A (distalCutEmbed i₀))) using 2 <;>
    (ext x; rcases x with _ | _ <;> rfl)

end CompactnessCriterion

/-! ### 3. Every Distal Theory is NIP -/

section DistalImpliesNIP

/-- Every distal first-order theory is `NIP`. -/
theorem isNIP_of_isDistal {L : Language.{u, v}} {T : L.Theory} (hdist : T.IsDistal) : T.IsNIP := by
  classical
  by_contra hnot
  rw [Theory.isNIP_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨m, n, φ, hnotnip⟩
  rw [Theory.isNIPFormula_iff, not_not] at hnotnip
  refine not_isDistal_of_finiteCut.{u, v, max u v} φ (fun k Δ₁ Δ₂ ↦ ?_) hdist
  -- Step 1: Obtain Ramsey thresholds `R₂` (for `Δ₂`) and `R₁` (for `Δ₁`) and shatter size `R₁`.
  let L₁ := Δ₁.toList
  let L₂ := Δ₂.toList
  obtain ⟨R₂, hR₂⟩ := exists_ramsey_indiscernible_list (L₂.map Sigma.fst) (2 * k + 1)
  obtain ⟨R₁, hR₁⟩ := exists_ramsey_indiscernible_list (L₁.map Sigma.fst) (2 * R₂)
  obtain ⟨M, sM, hMne, hMT, S, hScard, hS⟩ := hnotnip R₁
  -- Step 2: Extract a `Δ₁`-indiscernible sequence `s` of length `2 * R₂` and pick `b` cutting out
  -- the even indices; then extract a `Δ₂`-indiscernible odd subsequence of length `2 * k + 1`.
  let enum : Fin R₁ ≃ S := (S.equivFinOfCardEq hScard).symm
  let a : Fin R₁ → Fin m → M := fun t ↦ (enum t).1
  have ha_inj : Function.Injective a := fun t₁ t₂ h ↦ enum.injective (Subtype.ext h)
  have hL₁_len : (L₁.map Sigma.fst).length = L₁.length := List.length_map _
  obtain ⟨h₁, hh₁_mono, hh₁_ind⟩ := hR₁ (α := Fin m → M)
    (fun i xs ↦ (L₁.get ⟨i.1, by rw [← hL₁_len]; exact i.2⟩).2.Realize
      (fun q ↦ xs ⟨q.1.1, by simp⟩ q.2)) a
  let s : Fin (2 * R₂) → Fin m → M := a ∘ h₁
  have hs_inj : Function.Injective s := ha_inj.comp hh₁_mono.injective
  let U : Set (Fin m → M) := { x ∈ (S : Set (Fin m → M)) | ∃ t : Fin (2 * R₂), s t = x ∧ Even t.1 }
  obtain ⟨b, hb⟩ := (Formula.shatters_iff.mp hS) U (fun _ hx ↦ hx.1)
  have hφ_even : ∀ t : Fin (2 * R₂), φ.Realize (Sum.elim (s t) b) ↔ Even t.1 := fun t ↦ by
    have hst : s t ∈ (S : Set (Fin m → M)) := (enum (h₁ t)).2
    have hmem : s t ∈ (S : Set (Fin m → M)) ∩ φ.fiber M b ↔ s t ∈ U := by rw [hb]
    simp only [Set.mem_inter_iff, Formula.mem_fiber_iff, hst, true_and, U,
      Set.mem_ofPred_eq] at hmem
    rw [hmem]
    exact ⟨fun ⟨t', ht', hev⟩ ↦ (hs_inj ht') ▸ hev, fun hev ↦ ⟨t, rfl, hev⟩⟩
  let oddSeq : Fin R₂ → Fin m → M := fun j ↦ s ⟨2 * j.1 + 1, by omega⟩
  have hL₂_len : (L₂.map Sigma.fst).length = L₂.length := List.length_map _
  obtain ⟨h₂, hh₂_mono, hh₂_ind⟩ := hR₂ (α := Fin m → M)
    (fun i xs ↦ (L₂.get ⟨i.1, by rw [← hL₂_len]; exact i.2⟩).2.Realize
      (Sum.elim b (fun q ↦ xs ⟨q.1.1, by simp⟩ q.2))) oddSeq
  -- Step 3: Replace only index `k` by its immediate even predecessor `2 * h₂ k` inside `s`.
  let idx : Fin (2 * k + 1) → Fin (2 * R₂) := fun i ↦
    if i.1 = k then ⟨2 * (h₂ i).1, by have := (h₂ i).2; omega⟩
    else ⟨2 * (h₂ i).1 + 1, by have := (h₂ i).2; omega⟩
  have hidx_mono : StrictMono idx := fun i₁ i₂ hi ↦ by
    have hlt : (h₂ i₁).1 < (h₂ i₂).1 := hh₂_mono hi
    dsimp only [idx]
    split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
  let e : Fin (2 * k + 1) → Fin m → M := s ∘ idx
  refine ⟨M, sM, hMne, hMT, e, b, ?_, ?_, ?_⟩
  · intro p hp f g hf hg
    obtain ⟨idxL, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hp)
    let i : Fin (L₁.map Sigma.fst).length := ⟨idxL.1, by rw [hL₁_len]; exact idxL.2⟩
    have hget : (L₁.map Sigma.fst).get i = (L₁.get idxL).1 := by simp [i]
    let f' : Fin ((L₁.map Sigma.fst).get i) → Fin (2 * R₂) := fun u ↦ idx (f ⟨u.1, hget ▸ u.2⟩)
    let g' : Fin ((L₁.map Sigma.fst).get i) → Fin (2 * R₂) := fun u ↦ idx (g ⟨u.1, hget ▸ u.2⟩)
    convert hh₁_ind i f' g' (fun _ _ h ↦ hidx_mono (hf (Fin.mk_lt_mk.mpr h)))
      (fun _ _ h ↦ hidx_mono (hg (Fin.mk_lt_mk.mpr h))) using 2 <;> rfl
  · intro p hp f g hf hg hnf hng
    obtain ⟨idxL, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hp)
    let i : Fin (L₂.map Sigma.fst).length := ⟨idxL.1, by rw [hL₂_len]; exact idxL.2⟩
    have hget : (L₂.map Sigma.fst).get i = (L₂.get idxL).1 := by simp [i]
    let f' : Fin ((L₂.map Sigma.fst).get i) → Fin (2 * k + 1) := fun u ↦ f ⟨u.1, hget ▸ u.2⟩
    let g' : Fin ((L₂.map Sigma.fst).get i) → Fin (2 * k + 1) := fun u ↦ g ⟨u.1, hget ▸ u.2⟩
    have he_ne : ∀ u : Fin (2 * k + 1), u ≠ ⟨k, by omega⟩ → e u = (oddSeq ∘ h₂) u := fun u hu ↦ by
      have huv : u.1 ≠ k := fun h ↦ hu (Fin.ext h)
      simp only [e, Function.comp_apply, idx, huv, ↓reduceIte, oddSeq]
    have hrf : (fun q : Fin (L₂.get idxL).1 × Fin m ↦ e (f q.1) q.2) =
        fun q ↦ (oddSeq ∘ h₂) (f' ⟨q.1.1, hget.symm ▸ q.1.2⟩) q.2 := by
      ext ⟨u, v⟩
      exact congrFun (he_ne (f u) (hnf u)) v
    have hrg : (fun q : Fin (L₂.get idxL).1 × Fin m ↦ e (g q.1) q.2) =
        fun q ↦ (oddSeq ∘ h₂) (g' ⟨q.1.1, hget.symm ▸ q.1.2⟩) q.2 := by
      ext ⟨u, v⟩
      exact congrFun (he_ne (g u) (hng u)) v
    rw [hrf, hrg]
    exact hh₂_ind i f' g' (fun _ _ h ↦ hf (Fin.mk_lt_mk.mpr h))
      (fun _ _ h ↦ hg (Fin.mk_lt_mk.mpr h))
  · intro i hi
    have hik : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    have h1 : φ.Realize (Sum.elim (e ⟨k, by omega⟩) b) := by
      change φ.Realize (Sum.elim (s (idx ⟨k, by omega⟩)) b)
      rw [hφ_even]
      simp [idx]
    have h2 : ¬ φ.Realize (Sum.elim (e i) b) := by
      change ¬ φ.Realize (Sum.elim (s (idx i)) b)
      rw [hφ_even]
      simp only [idx, hik, ↓reduceIte]
      exact Nat.not_even_iff_odd.mpr ⟨(h₂ i).1, rfl⟩
    exact fun h ↦ h2 (h.mp h1)

-- Non-degenerate sanity check: `DLO` is `NIP` via `isDistal_dlo`.
example : Language.order.dlo.IsNIP :=
  isNIP_of_isDistal isDistal_dlo

end DistalImpliesNIP

end PaperLib.ModelTheory.NIP
