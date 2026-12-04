/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Complement
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation

import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Model Completeness, O-Minimality, Polynomial Boundedness, and Rational Exponents

Completes the Rolin–Speissegger–Wilkie theorem for `Real.restrictedQuasianalyticFamily C`,
building on complement closure (`Quasianalytic.Complement`), empty-interior dimension drop
(`Quasianalytic.FiberCutting`), and 1D monomial factoring (`Quasianalytic.Factoring`):

1. **Model completeness (`isModelComplete_of_hasExistentialDefinableElimination`)**: any
   `FunctionFamily` on `ℝ` with `HasExistentialDefinableElimination F` has a model-complete
   complete theory `(realExpansionTheory F).IsModelComplete`, via Robinson's test
   (`FirstOrder.Language.Theory.isModelComplete_tfae`).
2. **First-order o-minimality (`isOMinimal_restrictedQuasianalytic`)**: every `ℝ`-definable
   unary set is existentially definable, hence its compactification is a finite union of
   connected open-cube images; uncompactifying yields a finite union of connected subsets of `ℝ`,
   each a finite union of points and open intervals/rays.
3. **1D Puiseux curve extraction (`exists_puiseux_curve_of_eventuallyDefinable`)**: the
   compactified graph of any eventually definable unary function has empty interior in `ℝ²`, so
   empty-interior dimension drop produces a 1D quasianalytic curve `(A(τ), B(τ))` approaching
   `A(0) = 1/2` from `(0, 1)`, with `1/2 - A(τ) = τ^p * uA(τ)` (`p ≥ 1`, `uA(0) > 0`).
4. **Polynomial boundedness and rational exponents**: applying 1D monomial factoring to
   `1/2 ± B` and `B` along the curve yields `IsPolynomiallyBounded` and
   `definableExponents = Set.range (Rat.cast : ℚ → ℝ)`.

## Main declarations

* `Real.isModelComplete_of_hasExistentialDefinableElimination`: model completeness from
  existential definable-set elimination.
* `Real.IsQuasianalyticClass.isModelComplete_restrictedQuasianalytic`: model completeness of
  `realExpansionTheory (restrictedQuasianalyticFamily C)`.
* `Real.IsQuasianalyticClass.isOMinimal_restrictedQuasianalytic`: first-order o-minimality of
  `realExpansion (restrictedQuasianalyticFamily C)` on `ℝ`.
* `Real.IsQuasianalyticClass.isPolynomiallyBounded_restrictedQuasianalytic`: polynomial
  boundedness of the induced geometric o-minimal structure.
* `Real.IsQuasianalyticClass.definableExponents_restrictedQuasianalytic`: rational exponent field
  `Set.range (Rat.cast : ℚ → ℝ)` of the induced geometric o-minimal structure.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language

/-! ### 1. Model completeness from existential definable-set elimination -/

private def exN {L : Language} {α : Type*} {n : ℕ} :
    ∀ {m : ℕ}, L.BoundedFormula α (n + m) → L.BoundedFormula α n
  | 0, φ => φ
  | _ + 1, φ => exN φ.ex

private lemma isExistential_exN {L : Language} {α : Type*} {n : ℕ} :
    ∀ {m : ℕ} {φ : L.BoundedFormula α (n + m)}, φ.IsExistential → (exN φ).IsExistential
  | 0, _, hφ => hφ
  | m + 1, _, hφ => isExistential_exN (m := m) hφ.ex

private lemma realize_exN {L : Language} {M : Type*} [L.Structure M] {α : Type*} {n : ℕ} :
    ∀ {m : ℕ} (φ : L.BoundedFormula α (n + m)) (v : α → M) (xs : Fin n → M),
      (exN φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (Fin.append xs ys)
  | 0, φ, v, xs => by
    simp only [exN]
    have h0 : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys ↦ funext (Fin.append_left xs ys)
    simp only [h0, exists_const]
  | m + 1, φ, v, xs => by
    simp only [exN]
    rw [realize_exN (m := m) φ.ex v xs]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, a, h⟩
      refine ⟨Fin.snoc ys a, ?_⟩
      have heq : Fin.append xs (Fin.snoc ys a) = Fin.snoc (Fin.append xs ys) a := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h1 : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext (by simp [Nat.add_eq])
          rw [h1, Fin.append_right, Fin.snoc_last, ← h1, Fin.snoc_last]
        · refine Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) j
          · have h1 : (Fin.castAdd m a').castSucc = Fin.castAdd (m + 1) a' := Fin.ext rfl
            rw [h1, Fin.append_left, ← h1, Fin.snoc_castSucc, Fin.append_left]
          · have h1 : (Fin.natAdd n b').castSucc = Fin.natAdd n b'.castSucc := Fin.ext rfl
            rw [h1, Fin.append_right, Fin.snoc_castSucc, ← h1, Fin.snoc_castSucc,
              Fin.append_right]
      rwa [heq]
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ys (Fin.last m), ?_⟩
      have heq : Fin.snoc (Fin.append xs (Fin.init ys)) (ys (Fin.last m)) = Fin.append xs ys := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h1 : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext (by simp [Nat.add_eq])
          rw [Fin.snoc_last, h1, Fin.append_right]
        · refine Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) j
          · have h1 : (Fin.castAdd m a').castSucc = Fin.castAdd (m + 1) a' := Fin.ext rfl
            rw [Fin.snoc_castSucc, Fin.append_left, h1, Fin.append_left]
          · have h1 : (Fin.natAdd n b').castSucc = Fin.natAdd n b'.castSucc := Fin.ext rfl
            rw [Fin.snoc_castSucc, Fin.append_right, h1, Fin.append_right, Fin.init_def]
      rwa [heq]

private lemma isExistential_mapFreeVar' {L : Language} {α β : Type*} (g : α → β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) : (φ.mapFreeVar g).IsExistential := by
  induction hφ with
  | of_isQF hq => exact (hq.mapFreeVar g).isExistential
  | ex _ ih => exact ih.ex

private lemma realize_iff_alls {L : Language} {M : Type*} [L.Structure M]
    {k n : ℕ} (θ ψ : L.BoundedFormula (Fin k) n) :
    M ⊨ (BoundedFormula.unshiftFormula
      ((θ.iff ψ).toFormula.relabel (Sum.inr ∘ finSumFinEquiv))).alls ↔
      ∀ (v : Fin k → M) (xs : Fin n → M), (θ.iff ψ).Realize v xs := by
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_unshiftFormula, Formula.realize_relabel]
  constructor
  · intro h v xs
    have h1 := h (Fin.append v xs)
    have harg : Sum.elim (default : Empty → M) (Fin.append v xs) ∘
        (Sum.inr ∘ finSumFinEquiv) = Sum.elim v xs := by
      ext (i | j)
      · simp [finSumFinEquiv_apply_left, Fin.append_left]
      · simp [finSumFinEquiv_apply_right, Fin.append_right]
    rw [harg, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr] at h1
    exact h1
  · intro h z
    have harg : Sum.elim (default : Empty → M) z ∘ (Sum.inr ∘ finSumFinEquiv) =
        Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k) := by
      ext (i | j)
      · simp [finSumFinEquiv_apply_left]
      · simp [finSumFinEquiv_apply_right]
    rw [harg, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact h (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)

private lemma theory_iff_completeTheory_of_realize {L : Language} {R : Type*} [L.Structure R]
    {k n : ℕ} {θ ψ : L.BoundedFormula (Fin k) n}
    (hR : ∀ (v : Fin k → R) (xs : Fin n → R), θ.Realize v xs ↔ ψ.Realize v xs) :
    θ ⇔[L.completeTheory R] ψ := by
  let σ : L.Sentence := (BoundedFormula.unshiftFormula
    ((θ.iff ψ).toFormula.relabel (Sum.inr ∘ finSumFinEquiv))).alls
  have hσ_mem : σ ∈ L.completeTheory R :=
    mem_completeTheory.mpr ((realize_iff_alls θ ψ).mpr fun v xs ↦ by
      simp [BoundedFormula.realize_iff, hR v xs])
  intro M v xs
  have hM : M ⊨ σ := Theory.realize_sentence_of_mem (L.completeTheory R) hσ_mem
  exact (realize_iff_alls θ ψ).mp hM v xs

/-- **Model completeness from existential elimination**: for any family `F : Real.FunctionFamily`,
existential definable-set elimination (`HasExistentialDefinableElimination F`) implies that
`realExpansionTheory F` is model-complete. -/
theorem isModelComplete_of_hasExistentialDefinableElimination {F : FunctionFamily}
    (hElim : HasExistentialDefinableElimination F) :
    (realExpansionTheory F).IsModelComplete := by
  classical
  have hFin : ∀ (k n : ℕ) (θ : (realExpansion F).BoundedFormula (Fin k) n),
      ∃ ψ : (realExpansion F).BoundedFormula (Fin k) n,
        ψ.IsExistential ∧ (θ ⇔[realExpansionTheory F] ψ) := by
    intro k n θ
    let S : Set (Fin (k + n) → ℝ) :=
      {z | θ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
    have hS_def : (Set.univ : Set ℝ).Definable (realExpansion F) S := by
      let φ₁ : (realExpansion F).Formula (Fin (k + n)) :=
        θ.toFormula.relabel finSumFinEquiv
      have hS_eq : S = {z | φ₁.Realize z} := by
        ext z
        simp only [S, φ₁, Set.mem_ofPred_eq, Formula.realize_relabel]
        have harg : z ∘ finSumFinEquiv =
            Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k) := by
          ext (i | j)
          · simp [finSumFinEquiv_apply_left]
          · simp [finSumFinEquiv_apply_right]
        rw [harg, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact (Set.empty_definable_iff.mpr ⟨φ₁, hS_eq⟩).mono (Set.empty_subset _)
    obtain ⟨m, A, hA_qf, hS_eq⟩ := hElim (k + n) S hS_def
    obtain ⟨χ₀, hχ₀_qf, hA_eq⟩ := Set.empty_isQFDefinable_iff.mp
      ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hA_qf)
    let g : Fin ((k + n) + m) → Fin k ⊕ Fin (n + m) :=
      Fin.addCases
        (Fin.addCases Sum.inl (fun j ↦ Sum.inr (Fin.castAdd m j)))
        (fun r ↦ Sum.inr (Fin.natAdd n r))
    let χ : (realExpansion F).BoundedFormula (Fin k) (n + m) :=
      (BoundedFormula.relabel g χ₀).castLE (Nat.add_zero (n + m)).le
    have hχ_qf : χ.IsQF := (hχ₀_qf.relabel g).castLE
    let ψ : (realExpansion F).BoundedFormula (Fin k) n := exN χ
    refine ⟨ψ, isExistential_exN hχ_qf.isExistential, ?_⟩
    rw [realExpansionTheory_def]
    refine theory_iff_completeTheory_of_realize fun v xs ↦ ?_
    have hmem : Fin.append v xs ∈ S ↔ θ.Realize v xs := by
      change θ.Realize (Fin.append v xs ∘ Fin.castAdd n) (Fin.append v xs ∘ Fin.natAdd k) ↔ _
      rw [show Fin.append v xs ∘ Fin.castAdd n = v from funext (Fin.append_left v xs),
        show Fin.append v xs ∘ Fin.natAdd k = xs from funext (Fin.append_right v xs)]
    rw [← hmem, hS_eq, Set.mem_ofPred_eq]
    rw [realize_exN]
    refine exists_congr fun ys ↦ ?_
    have hA_mem :
        Fin.append (Fin.append v xs) ys ∈ A ↔ χ₀.Realize (Fin.append (Fin.append v xs) ys) := by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hA_eq (Fin.append (Fin.append v xs) ys)
    rw [hA_mem]
    dsimp only [χ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero (n + m)), BoundedFormula.realize_relabel,
      Formula.Realize]
    have harg : Sum.elim v ((Fin.append xs ys ∘ Fin.cast (Nat.add_zero (n + m))) ∘ Fin.castAdd 0) ∘
        g = Fin.append (Fin.append v xs) ys := by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) idx
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [g, Fin.append_left]
        · simp [g, Fin.append_left, Fin.append_right]
      · simp [g, Fin.append_right]
    rw [harg]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  refine ((Theory.isModelComplete_tfae (realExpansionTheory F)).out 3 1).mp fun α n φ ↦ ?_
  let s : Finset α := φ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  obtain ⟨ψ₀, hψ₀, hIff⟩ := hFin s.card n (φ.restrictFreeVar e)
  let g : Fin s.card → α := fun i ↦ (e.symm i).1
  refine ⟨ψ₀.mapFreeVar g, isExistential_mapFreeVar' g hψ₀, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_mapFreeVar]
  exact (BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])).symm.trans
    (hIff.realize_bd_iff (M := M) (v := v ∘ g) (xs := xs))

/-! ### 2. Connected subsets of `ℝ` and first-order o-minimality -/

private lemma isFiniteUnionOfPointsAndIntervals_of_isPreconnected {S : Set ℝ}
    (hS : IsPreconnected S) : S.IsFiniteUnionOfPointsAndIntervals := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Set.IsFiniteUnionOfPointsAndIntervals.empty
  let I : Set ℝ := {x | (∃ a ∈ S, a < x) ∧ (∃ b ∈ S, x < b)}
  have hI_sub : I ⊆ S := by
    rintro x ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩
    exact hS.ordConnected.out ha hb ⟨hax.le, hxb.le⟩
  have hP_fin : (S \ I).Finite := by
    have hsub : S \ I ⊆ {x | x ∈ S ∧ ∀ y ∈ S, x ≤ y} ∪ {x | x ∈ S ∧ ∀ y ∈ S, y ≤ x} := by
      rintro x ⟨hxS, hxI⟩
      by_cases hlo : ∃ a ∈ S, a < x
      · right
        refine ⟨hxS, fun y hy ↦ by_contra fun hlt ↦ hxI ⟨hlo, y, hy, not_le.mp hlt⟩⟩
      · left
        refine ⟨hxS, fun y hy ↦ by_contra fun hlt ↦ hlo ⟨y, hy, not_le.mp hlt⟩⟩
    have hmin_sub : ({x | x ∈ S ∧ ∀ y ∈ S, x ≤ y} : Set ℝ).Subsingleton := fun x hx y hy ↦
      le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    have hmax_sub : ({x | x ∈ S ∧ ∀ y ∈ S, y ≤ x} : Set ℝ).Subsingleton := fun x hx y hy ↦
      le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    exact (hmin_sub.finite.union hmax_sub.finite).subset hsub
  have hI_int : I.IsOpenIntervalOrRay := by
    by_cases hlo : BddBelow S <;> by_cases hhi : BddAbove S
    · have heq : I = Set.Ioo (sInf S) (sSup S) := by
        ext x; simp only [I, Set.mem_ofPred_eq, Set.mem_Ioo, csInf_lt_iff hlo hne,
          lt_csSup_iff hhi hne]
      rw [heq]; exact Set.IsOpenIntervalOrRay.Ioo _ _
    · have heq : I = Set.Ioi (sInf S) := by
        ext x; simp only [I, Set.mem_ofPred_eq, Set.mem_Ioi, csInf_lt_iff hlo hne,
          and_iff_left_iff_imp]
        intro _
        rw [not_bddAbove_iff] at hhi
        exact hhi x
      rw [heq]; exact Set.IsOpenIntervalOrRay.Ioi _
    · have heq : I = Set.Iio (sSup S) := by
        ext x; simp only [I, Set.mem_ofPred_eq, Set.mem_Iio, lt_csSup_iff hhi hne,
          and_iff_right_iff_imp]
        intro _
        rw [not_bddBelow_iff] at hlo
        exact hlo x
      rw [heq]; exact Set.IsOpenIntervalOrRay.Iio _
    · have heq : I = Set.univ := by
        ext x; simp only [I, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [not_bddBelow_iff] at hlo; rw [not_bddAbove_iff] at hhi
        exact ⟨hlo x, hhi x⟩
      rw [heq]; exact Set.IsOpenIntervalOrRay.univ
  have hSeq : S = (S \ I) ∪ ⋃₀ {I} := by
    rw [Set.sUnion_singleton, Set.sdiff_union_of_subset hI_sub]
  exact Set.isFiniteUnionOfPointsAndIntervals_iff.mpr
    ⟨S \ I, {I}, hP_fin, Set.finite_singleton I, fun _ h ↦ h.symm ▸ hI_int, hSeq⟩

private lemma continuousOn_uncompactify :
    ContinuousOn uncompactify (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  have hfun : uncompactify = fun u ↦ 2 * u / (1 - 2 * |u|) := funext uncompactify_def
  rw [hfun]
  refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
    (continuous_const.sub (continuous_const.mul continuous_abs)).continuousOn fun u hu ↦ ?_
  have habs : |u| < 1 / 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  linarith

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-- **Model completeness** of `realExpansionTheory (restrictedQuasianalyticFamily C)`. -/
theorem isModelComplete_restrictedQuasianalytic (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) :
    (realExpansionTheory (restrictedQuasianalyticFamily C)).IsModelComplete :=
  isModelComplete_of_hasExistentialDefinableElimination
    (hC.hasExistentialDefinableElimination_restrictedQuasianalytic hdiv)

/-- **First-order o-minimality** of `realExpansion (restrictedQuasianalyticFamily C)` on `ℝ`. -/
theorem isOMinimal_restrictedQuasianalytic (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) :
    (realExpansion (restrictedQuasianalyticFamily C)).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  let S : Set (Fin 1 → ℝ) := {v : Fin 1 → ℝ | v 0 ∈ s}
  have hS_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) S :=
    hC.hasExistentialDefinableElimination_restrictedQuasianalytic hdiv 1 S hs
  obtain ⟨R, k, ψ, hψ_map, hS_eq⟩ :=
    (hC.isExistentialDefinableIn_iff_isQAParametrizable hdiv).mp hS_ex
  have hs_eq : s = ⋃ r : Fin R, (fun w ↦ uncompactify (ψ r w 0)) '' openUnitCube (k r) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro ht
      have hmem : compactifyPi ![t] ∈ compactifyPi '' S := ⟨![t], ht, rfl⟩
      rw [hS_eq] at hmem
      obtain ⟨r, w, hw, hψw⟩ := Set.mem_iUnion.mp hmem
      refine ⟨r, w, hw, ?_⟩
      have h0 := congrFun hψw 0
      simp only [compactifyPi_apply, Matrix.cons_val_zero] at h0
      rw [h0, uncompactify_compactify]
    · rintro ⟨r, w, hw, rfl⟩
      have hmem : ψ r w ∈ compactifyPi '' S := hS_eq ▸ Set.mem_iUnion.mpr ⟨r, w, hw, rfl⟩
      obtain ⟨v, hvS, hv_eq⟩ := hmem
      have h0 := congrFun hv_eq 0
      simp only [compactifyPi_apply] at h0
      rw [← h0, uncompactify_compactify]
      exact hvS
  rw [hs_eq]
  have hpiece : ∀ r : Fin R, ((fun w ↦ uncompactify (ψ r w 0)) ''
      openUnitCube (k r)).IsFiniteUnionOfPointsAndIntervals := by
    intro r
    have hsub_half : ∀ w ∈ openUnitCube (k r), ψ r w 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      intro w hw
      have hmem : ψ r w ∈ compactifyPi '' S := hS_eq ▸ Set.mem_iUnion.mpr ⟨r, w, hw, rfl⟩
      obtain ⟨v, _, hv⟩ := hmem
      have h0 := congrFun hv 0
      rw [← h0, compactifyPi_apply]
      exact compactify_mem_Ioo (v 0)
    have hcont : ContinuousOn (fun w ↦ uncompactify (ψ r w 0)) (openUnitCube (k r)) :=
      continuousOn_uncompactify.comp
        ((hC.continuousOn_unitCube ((hψ_map r).1 0)).mono (openUnitCube_subset_unitCube (k r)))
        hsub_half
    exact isFiniteUnionOfPointsAndIntervals_of_isPreconnected
      ((isConnected_openUnitCube (k r)).isPreconnected.image _ hcont)
  have hfin_union : ∀ (T : Finset (Fin R)), (⋃ r ∈ T, (fun w ↦ uncompactify (ψ r w 0)) ''
      openUnitCube (k r)).IsFiniteUnionOfPointsAndIntervals := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simpa using (Set.IsFiniteUnionOfPointsAndIntervals.empty :
        (∅ : Set ℝ).IsFiniteUnionOfPointsAndIntervals)
    | insert a t _ ih =>
      rw [show (⋃ r ∈ insert a t, (fun w ↦ uncompactify (ψ r w 0)) '' openUnitCube (k r)) =
          ((fun w ↦ uncompactify (ψ a w 0)) '' openUnitCube (k a)) ∪
            ⋃ r ∈ t, (fun w ↦ uncompactify (ψ r w 0)) '' openUnitCube (k r) from by
        ext x; simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨r, hr, hx⟩ ↦ hr.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨r, h, hx⟩),
          fun h ↦ h.elim (fun hx ↦ ⟨a, Or.inl rfl, hx⟩) (fun ⟨r, hr, hx⟩ ↦ ⟨r, Or.inr hr, hx⟩)⟩]
      exact Set.isSetAlgebra_isFiniteUnionOfPointsAndIntervals.union_mem (hpiece a) ih
  simpa using hfin_union Finset.univ

/-! ### 3. 1D Puiseux curve extraction for eventually definable unary functions -/

private lemma vec1_mem_unitCube {τ : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 1) :
    (![τ] : Fin 1 → ℝ) ∈ Real.unitCube 1 :=
  Real.mem_unitCube_iff.mpr fun i ↦ by fin_cases i; simpa using ⟨h1, h2⟩

private lemma exists_puiseux_curve_of_eventuallyDefinable (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C)
    (hOmin : (realExpansion (restrictedQuasianalyticFamily C)).IsOMinimal ℝ)
    {f : ℝ → ℝ}
    (hf : (toOMinimalStructureOfRealExpansion hOmin).IsEventuallyDefinableFun f) :
    ∃ (a₀ : ℝ) (A B : (Fin 1 → ℝ) → ℝ) (p : ℕ) (uA : (Fin 1 → ℝ) → ℝ),
      1 ≤ a₀ ∧ A ∈ C 1 ∧ B ∈ C 1 ∧ 0 < p ∧ uA ∈ C 1 ∧ 0 < uA 0 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 - A ![τ] = τ ^ p * uA ![τ]) ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        A ![τ] ∈ Set.Ioo (compactify a₀) (1 / 2) ∧
        B ![τ] ∈ Set.Ioo (-1 / 2) (1 / 2) ∧
        f (uncompactify (A ![τ])) = uncompactify (B ![τ])) := by
  classical
  obtain ⟨a, ha_fun⟩ := hf
  let a₀ : ℝ := max a 1
  have ha₀_ge1 : 1 ≤ a₀ := le_max_right a 1
  have ha₀_gea : a ≤ a₀ := le_max_left a 1
  let G : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | a₀ < z 0 ∧ z 1 = f (z 0)}
  have hG_def :
      (Set.univ : Set ℝ).Definable (realExpansion (restrictedQuasianalyticFamily C)) G := by
    rw [OMinimalStructure.isDefinableFun_iff, toOMinimalStructureOfRealExpansion_isDefinable_iff]
      at ha_fun
    have hray : (Set.univ : Set ℝ).Definable (realExpansion (restrictedQuasianalyticFamily C))
        {z : Fin 2 → ℝ | a₀ < z 0} :=
      (IsExistentialDefinableIn.of_isQFDefinableIn
        (IsQFDefinableIn.ltLocus (IsTermFun.const a₀) (IsTermFun.proj 0))).definable_univ
    have hEq : G = {z : Fin 2 → ℝ | a₀ < z 0} ∩
        {z : Fin 2 → ℝ | Fin.init z ∈ {x : Fin 1 → ℝ | a < x 0} ∧
          z (Fin.last 1) = f (Fin.init z 0)} := by
      ext z
      simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.init_def, Fin.castSucc_zero,
        Fin.last]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_lt ha₀_gea h0, h1⟩, fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩⟩
    rw [hEq]
    exact hray.inter ha_fun
  have hG_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) G :=
    hC.hasExistentialDefinableElimination_restrictedQuasianalytic hdiv 2 G hG_def
  let T : Set (Fin 2 → ℝ) := compactifyPi '' G
  have hT_param : IsQAParametrizable C T :=
    (hC.isExistentialDefinableIn_iff_isQAParametrizable hdiv).mp hG_ex
  have hT_int : interior T = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    let u' : Fin 2 → ℝ := Function.update u 1 (u 1 + ε / 2)
    have hu'_ball : u' ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro i
      fin_cases i
      · simp [u', hε_pos]
      · change dist (u' 1) (u 1) < ε
        simp only [u', Function.update_self, Real.dist_eq, add_sub_cancel_left]
        rw [abs_of_pos (half_pos hε_pos)]; linarith
    have huT : u ∈ T := interior_subset hu
    have hu'T : u' ∈ T := interior_subset (hball hu'_ball)
    obtain ⟨z, hzG, hzu⟩ := huT
    obtain ⟨z', hz'G, hz'u'⟩ := hu'T
    have hz0 : z 0 = z' 0 := by
      apply compactify_injective
      have h0 : u 0 = u' 0 := by simp [u']
      rw [← compactifyPi_apply, hzu, h0, ← hz'u', compactifyPi_apply]
    have hz1 : z 1 = z' 1 := by rw [hzG.2, hz'G.2, hz0]
    have hu1 : u 1 = u' 1 := by
      rw [← hzu, ← hz'u', compactifyPi_apply, compactifyPi_apply, hz1]
    simp only [u', Function.update_self] at hu1
    linarith
  have hT_lowdim : ∃ (R : ℕ) (d : Fin R → ℕ) (η : ∀ r : Fin R, (Fin (d r) → ℝ) → Fin 2 → ℝ),
      (∀ r, d r < 2) ∧ (∀ r, IsQuasianalyticMap C (η r)) ∧
      T = ⋃ r : Fin R, η r '' openUnitCube (d r) := by
    obtain ⟨R₀, k₀, ψ₀, hψ₀_map, hT_eq₀⟩ := hT_param
    have hdrop : ∀ r₀ : Fin R₀,
        ∃ (R₁ : ℕ) (d₁ : Fin R₁ → ℕ) (η₁ : ∀ j : Fin R₁, (Fin (d₁ j) → ℝ) → Fin 2 → ℝ),
          (∀ j, d₁ j < 2) ∧ (∀ j, IsQuasianalyticMap C (η₁ j)) ∧
          ψ₀ r₀ '' openUnitCube (k₀ r₀) = ⋃ j : Fin R₁, η₁ j '' openUnitCube (d₁ j) := by
      intro r₀
      have hint0 : interior (ψ₀ r₀ '' openUnitCube (k₀ r₀)) = ∅ := by
        refine Set.subset_empty_iff.mp ((interior_mono ?_).trans hT_int.subset)
        rw [hT_eq₀]; exact Set.subset_iUnion (fun i ↦ ψ₀ i '' openUnitCube (k₀ i)) r₀
      exact hC.exists_lt_dim_parametrization_of_emptyInterior hdiv (by norm_num : 0 < 2)
        (k₀ r₀) (ψ₀ r₀) (hψ₀_map r₀) hint0
    choose R₁ d₁ η₁ hd₁_lt hη₁_map hψ₀_eq using hdrop
    let ι := Σ r₀ : Fin R₀, Fin (R₁ r₀)
    let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, fun r ↦ d₁ (eι r).1 (eι r).2, fun r ↦ η₁ (eι r).1 (eι r).2,
      fun r ↦ hd₁_lt (eι r).1 (eι r).2, fun r ↦ hη₁_map (eι r).1 (eι r).2, ?_⟩
    rw [hT_eq₀]
    ext u
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r₀, hu⟩
      rw [hψ₀_eq r₀] at hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
      obtain ⟨r, hr⟩ := eι.surjective ⟨r₀, j⟩
      exact ⟨r, by rw [hr]; exact hj⟩
    · rintro ⟨r, hu⟩
      exact ⟨(eι r).1, by rw [hψ₀_eq (eι r).1]; exact Set.mem_iUnion.mpr ⟨(eι r).2, hu⟩⟩
  obtain ⟨R, d, η, hd_lt, hη_map, hT_eq⟩ := hT_lowdim
  -- Some piece r must approach 1/2 along coordinate 0 arbitrarily closely.
  have hex_r : ∃ r : Fin R, ∀ c < (1 / 2 : ℝ), ∃ w ∈ openUnitCube (d r), c < η r w 0 := by
    by_contra hall; push Not at hall
    choose c hc_lt hc_bd using hall
    let cmax : ℝ := Finset.univ.sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Unit ⊕ Fin R)).Nonempty)
      (Sum.elim (fun _ ↦ compactify a₀) c)
    have hcmax_lt : cmax < 1 / 2 := by
      dsimp only [cmax]
      rw [Finset.sup'_lt_iff]
      rintro (⟨⟩ | r) _
      · exact (compactify_mem_Ioo a₀).2
      · exact hc_lt r
    have hcmax_ge : compactify a₀ ≤ cmax :=
      Finset.le_sup' (Sum.elim (fun _ ↦ compactify a₀) c) (Finset.mem_univ (Sum.inl ()))
    let u₀ : ℝ := (cmax + 1 / 2) / 2
    have hu₀_Ioo : u₀ ∈ Set.Ioo (compactify a₀) (1 / 2) :=
      ⟨by dsimp only [u₀]; linarith, by dsimp only [u₀]; linarith⟩
    have hu₀_half : u₀ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨lt_trans (compactify_mem_Ioo a₀).1 hu₀_Ioo.1, hu₀_Ioo.2⟩
    let t₀ : ℝ := uncompactify u₀
    have ht₀_gt : a₀ < t₀ := by
      by_contra hle
      have hcmp : compactify t₀ ≤ compactify a₀ := compactify_strictMono.monotone (not_lt.mp hle)
      rw [compactify_uncompactify hu₀_half] at hcmp
      linarith [hu₀_Ioo.1]
    have hmemT : compactifyPi ![t₀, f t₀] ∈ T := ⟨![t₀, f t₀], ⟨ht₀_gt, rfl⟩, rfl⟩
    rw [hT_eq] at hmemT
    obtain ⟨r, w, hw, hηw⟩ := Set.mem_iUnion.mp hmemT
    have h0 : η r w 0 = u₀ := by
      have := congrFun hηw 0
      simpa [compactifyPi_apply, t₀, compactify_uncompactify hu₀_half] using this
    have hle_cr : η r w 0 ≤ c r := hc_bd r w hw
    have hcr_le : c r ≤ cmax :=
      Finset.le_sup' (Sum.elim (fun _ ↦ compactify a₀) c) (Finset.mem_univ (Sum.inr r))
    dsimp only [u₀] at h0
    linarith
  obtain ⟨r, hr_sup⟩ := hex_r
  -- Piece r cannot have d r = 0 (a single point cannot approach 1/2 arbitrarily closely).
  have hdr_ne0 : d r ≠ 0 := by
    intro hd0
    have h0_mem : (0 : Fin (d r) → ℝ) ∈ openUnitCube (d r) :=
      mem_openUnitCube_iff.mpr fun _ ↦ by norm_num
    have hmemT : η r 0 ∈ T := hT_eq ▸ Set.mem_iUnion.mpr ⟨r, 0, h0_mem, rfl⟩
    obtain ⟨z, _, hz⟩ := hmemT
    have hlt : η r 0 0 < 1 / 2 := by
      have := congrFun hz 0
      rw [← this, compactifyPi_apply]
      exact (compactify_mem_Ioo (z 0)).2
    obtain ⟨w, _, hgt⟩ := hr_sup (η r 0 0) hlt
    have hw0 : w = 0 := funext fun i ↦ (hd0 ▸ i).elim0
    rw [hw0] at hgt
    exact lt_irrefl _ hgt
  have hdr_eq1 : d r = 1 := by have := hd_lt r; omega
  let α : (Fin 1 → ℝ) → ℝ := fun w ↦ η r (w ∘ Fin.cast hdr_eq1) 0
  let β : (Fin 1 → ℝ) → ℝ := fun w ↦ η r (w ∘ Fin.cast hdr_eq1) 1
  have hcast_qa : IsQuasianalyticMap C (fun w : Fin 1 → ℝ ↦ w ∘ Fin.cast hdr_eq1) :=
    IsQuasianalyticMap.coord hC _
  have hα_mem : α ∈ C 1 := hC.comp ((hη_map r).1 0) hcast_qa.1 hcast_qa.2
  have hβ_mem : β ∈ C 1 := hC.comp ((hη_map r).1 1) hcast_qa.1 hcast_qa.2
  have hαβ_prop : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      α ![s] ∈ Set.Ioo (compactify a₀) (1 / 2) ∧
      β ![s] ∈ Set.Ioo (-1 / 2) (1 / 2) ∧
      f (uncompactify (α ![s])) = uncompactify (β ![s]) := by
    intro s hs
    have hw : (![s] : Fin 1 → ℝ) ∘ Fin.cast hdr_eq1 ∈ openUnitCube (d r) :=
      mem_openUnitCube_iff.mpr fun i ↦ by simpa using hs
    have hmemT : η r ((![s] : Fin 1 → ℝ) ∘ Fin.cast hdr_eq1) ∈ T :=
      hT_eq ▸ Set.mem_iUnion.mpr ⟨r, _, hw, rfl⟩
    obtain ⟨z, ⟨hz0, hz1⟩, hzeq⟩ := hmemT
    have h0 : α ![s] = compactify (z 0) := by
      simpa [α, compactifyPi_apply] using (congrFun hzeq 0).symm
    have h1 : β ![s] = compactify (z 1) := by
      simpa [β, compactifyPi_apply] using (congrFun hzeq 1).symm
    refine ⟨⟨by rw [h0]; exact compactify_strictMono hz0,
        by rw [h0]; exact (compactify_mem_Ioo (z 0)).2⟩,
      by rw [h1]; exact compactify_mem_Ioo (z 1), ?_⟩
    rw [h0, h1, uncompactify_compactify, uncompactify_compactify, hz1]
  -- Extract a limit point s₀ ∈ [-1, 1] with α ![s₀] = 1/2.
  have hseq : ∀ n : ℕ, ∃ s ∈ Set.Ioo (-1 : ℝ) 1, 1 / 2 - 1 / ((n : ℝ) + 1) < α ![s] := by
    intro n
    have hlt : 1 / 2 - 1 / ((n : ℝ) + 1) < 1 / 2 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨w, hw, hgt⟩ := hr_sup _ hlt
    let s : ℝ := (w ∘ Fin.cast hdr_eq1.symm) 0
    have hs : s ∈ Set.Ioo (-1 : ℝ) 1 := mem_openUnitCube_iff.mp hw (Fin.cast hdr_eq1.symm 0)
    have hweq : (![s] : Fin 1 → ℝ) ∘ Fin.cast hdr_eq1 = w := funext fun i ↦ by
      have hi : Fin.cast hdr_eq1 i = 0 := Subsingleton.elim _ _
      have hi' : Fin.cast hdr_eq1.symm 0 = i := by rw [← hi]; exact Fin.ext rfl
      simp only [Function.comp_apply, hi, Matrix.cons_val_zero, s, hi']
    exact ⟨s, hs, by simpa [α, hweq] using hgt⟩
  choose sseq hsseq_Ioo hsseq_gt using hseq
  have hsseq_Icc : ∀ n, sseq n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
    ⟨(hsseq_Ioo n).1.le, (hsseq_Ioo n).2.le⟩
  obtain ⟨s₀, hs₀_Icc, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hsseq_Icc
  have hα_cont_Icc : ContinuousOn (fun s : ℝ ↦ α ![s]) (Set.Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn α (Real.unitCube 1) := hC.continuousOn_unitCube hα_mem
    have h2 : Continuous (fun s : ℝ ↦ (![s] : Fin 1 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i; exact continuous_id
    exact h1.comp h2.continuousOn fun s hs ↦ Real.mem_unitCube_iff.mpr fun i ↦ by
      fin_cases i; exact hs
  have hα_lim1 : Filter.Tendsto (fun n ↦ α ![sseq (φ n)]) Filter.atTop (nhds (α ![s₀])) :=
    (hα_cont_Icc.continuousWithinAt hs₀_Icc).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Filter.Eventually.of_forall fun n ↦ hsseq_Icc (φ n)))
  have hα_lim2 : Filter.Tendsto (fun n ↦ α ![sseq (φ n)]) Filter.atTop (nhds (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ 1 / 2 - 1 / ((φ n : ℝ) + 1))
      (h := fun _ ↦ (1 / 2 : ℝ)) ?_ tendsto_const_nhds
      (fun n ↦ (hsseq_gt (φ n)).le) (fun n ↦ (hαβ_prop (sseq (φ n)) (hsseq_Ioo (φ n))).1.2.le)
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub hinv
  have hα_s₀ : α ![s₀] = 1 / 2 := tendsto_nhds_unique hα_lim1 hα_lim2
  have hs₀_bdry : s₀ = -1 ∨ s₀ = 1 := by
    by_contra hne
    push Not at hne
    have hs₀_Ioo : s₀ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs₀_Icc.1 (Ne.symm hne.1), lt_of_le_of_ne hs₀_Icc.2 hne.2⟩
    exact (ne_of_lt (hαβ_prop s₀ hs₀_Ioo).1.2) hα_s₀
  -- Translate and scale at s₀ so τ ∈ (0, 1) enters (-1, 1) from s₀!
  have hs₀_cube : (![s₀] : Fin 1 → ℝ) ∈ Real.unitCube 1 :=
    Real.mem_unitCube_iff.mpr fun i ↦ by fin_cases i; exact hs₀_Icc
  obtain ⟨ε, hε_pos, hε_le, hts⟩ :=
    hC.exists_common_translate_scale (f := ![α, β])
      (fun j ↦ by fin_cases j <;> assumption) hs₀_cube
  have hα_ts : (fun x : Fin 1 → ℝ ↦ α (fun i ↦ (![s₀] : Fin 1 → ℝ) i + ε * x i)) ∈ C 1 := hts 0
  have hβ_ts : (fun x : Fin 1 → ℝ ↦ β (fun i ↦ (![s₀] : Fin 1 → ℝ) i + ε * x i)) ∈ C 1 := hts 1
  -- Pick sign σ = +1 if s₀ = -1, σ = -1 if s₀ = 1, so s₀ + σ * ε * τ ∈ (-1, 1) for τ ∈ (0, 1).
  let σ : ℝ := if s₀ = -1 then 1 else -1
  have hσ_qa : IsQuasianalyticMap C (fun x : Fin 1 → ℝ ↦ fun i ↦ σ * x i) := by
    refine ⟨fun i ↦ hC.mul (hC.const 1 σ) (hC.proj i), fun x hx ↦
      Real.mem_unitCube_iff.mpr fun i ↦ ?_⟩
    have hi := Real.mem_unitCube_iff.mp hx i
    dsimp only [σ]
    split_ifs <;> constructor <;> linarith
  let A : (Fin 1 → ℝ) → ℝ := fun x ↦ α ![s₀ + σ * ε * x 0]
  let B : (Fin 1 → ℝ) → ℝ := fun x ↦ β ![s₀ + σ * ε * x 0]
  have hA_mem : A ∈ C 1 := by
    have hcomp := hC.comp hα_ts hσ_qa.1 hσ_qa.2
    convert hcomp using 1
    ext x; dsimp only [A]; congr 1; ext i; fin_cases i; simp; ring
  have hB_mem : B ∈ C 1 := by
    have hcomp := hC.comp hβ_ts hσ_qa.1 hσ_qa.2
    convert hcomp using 1
    ext x; dsimp only [B]; congr 1; ext i; fin_cases i; simp; ring
  have hAB_Ioo : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      A ![τ] ∈ Set.Ioo (compactify a₀) (1 / 2) ∧
      B ![τ] ∈ Set.Ioo (-1 / 2) (1 / 2) ∧
      f (uncompactify (A ![τ])) = uncompactify (B ![τ]) := by
    intro τ hτ
    have hs_in : s₀ + σ * ε * τ ∈ Set.Ioo (-1 : ℝ) 1 := by
      rcases hs₀_bdry with rfl | rfl
      · simp only [σ, ↓reduceIte, one_mul]
        have h1 : 0 < ε * τ := mul_pos hε_pos hτ.1
        have h2 : ε * τ < 1 := by nlinarith [hτ.2]
        constructor <;> linarith
      · have hne1 : (1 : ℝ) ≠ -1 := by norm_num
        simp only [σ, hne1, ↓reduceIte, neg_mul, one_mul]
        have h1 : 0 < ε * τ := mul_pos hε_pos hτ.1
        have h2 : ε * τ < 1 := by nlinarith [hτ.2]
        constructor <;> linarith
    simpa [A, B] using hαβ_prop (s₀ + σ * ε * τ) hs_in
  -- Factor 1/2 - A(τ) = τ^p * uA(τ) at τ = 0 via exists_pow_mul_unit_one!
  let gA : (Fin 1 → ℝ) → ℝ := fun x ↦ 1 / 2 - A x
  have hgA_mem : gA ∈ C 1 := hC.sub (hC.const 1 (1 / 2)) hA_mem
  have hgA_ne : ∃ x ∈ Real.unitCube 1, gA x ≠ 0 := by
    refine ⟨![1 / 2], Real.mem_unitCube_iff.mpr fun i ↦ by fin_cases i; norm_num, ?_⟩
    have h1 := (hAB_Ioo (1 / 2) (by norm_num)).1.2
    dsimp only [gA]; linarith
  obtain ⟨p, uA, huA_mem, huA_ne0, hgA_fac⟩ := hC.exists_pow_mul_unit_one hdiv hgA_mem hgA_ne
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    have hfac0 := hgA_fac 0 (IsQuasianalyticClass.zero_mem_unitCube 1)
    rw [hp0, pow_zero, one_mul] at hfac0
    have hgA0 : gA 0 = 0 := by
      change 1 / 2 - α ![s₀ + σ * ε * (0 : Fin 1 → ℝ) 0] = 0
      simp [hα_s₀]
    exact huA_ne0 (hfac0.symm.trans hgA0)
  have huA_pos : 0 < uA 0 := by
    rcases lt_or_gt_of_ne huA_ne0 with hneg | hpos
    · exfalso
      have hcont : ContinuousOn (fun τ : ℝ ↦ uA ![τ]) (Set.Icc (0 : ℝ) 1) := by
        have h1 : ContinuousOn uA (Real.unitCube 1) := hC.continuousOn_unitCube huA_mem
        have h2 : Continuous (fun τ : ℝ ↦ (![τ] : Fin 1 → ℝ)) :=
          continuous_pi fun i ↦ by fin_cases i; exact continuous_id
        exact h1.comp h2.continuousOn fun τ hτ ↦ vec1_mem_unitCube (by linarith [hτ.1]) hτ.2
      have h0eq : (![(0 : ℝ)] : Fin 1 → ℝ) = 0 := funext fun i ↦ by fin_cases i; rfl
      have hlim : Filter.Tendsto (fun τ : ℝ ↦ uA ![τ])
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds (uA 0)) := by
        simpa [h0eq] using (hcont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)).tendsto
      have hev : {τ : ℝ | uA ![τ] < 0} ∈ nhdsWithin 0 (Set.Icc 0 1) :=
        hlim.eventually (Iio_mem_nhds hneg)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
      let τ := min (δ / 2) (1 / 2)
      have hτ_pos : 0 < τ := lt_min (half_pos hδ_pos) (by norm_num)
      have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hτ_neg : uA ![τ] < 0 := hδ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos),
        ⟨hτ_pos.le, hτ_lt1.le⟩⟩
      have hfac := hgA_fac ![τ] (vec1_mem_unitCube (by linarith) hτ_lt1.le)
      have hgA_pos : 0 < gA ![τ] := sub_pos.mpr (hAB_Ioo τ ⟨hτ_pos, hτ_lt1⟩).1.2
      have hmul_neg : τ ^ p * uA ![τ] < 0 := mul_neg_of_pos_of_neg (pow_pos hτ_pos p) hτ_neg
      simp only [Matrix.cons_val_zero] at hfac
      linarith
    · exact hpos
  refine ⟨a₀, A, B, p, uA, ha₀_ge1, hA_mem, hB_mem, hp_pos, huA_mem, huA_pos,
    fun τ hτ ↦ ?_, hAB_Ioo⟩
  have hfac := hgA_fac ![τ] (vec1_mem_unitCube (by linarith [hτ.1]) hτ.2)
  simpa [gA] using hfac

/-! ### 4. Polynomial boundedness and rational exponent field -/

private lemma exists_pos_lower_bound_on_Icc (hC : IsQuasianalyticClass C) {u : (Fin 1 → ℝ) → ℝ}
    (hu : u ∈ C 1) (hu0 : 0 < u 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ τ ∈ Set.Icc (0 : ℝ) δ, u 0 / 2 ≤ u ![τ] ∧ u ![τ] ≤ 2 * u 0 := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ u ![τ]) (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn u (Real.unitCube 1) := hC.continuousOn_unitCube hu
    have h2 : Continuous (fun τ : ℝ ↦ (![τ] : Fin 1 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i; exact continuous_id
    exact h1.comp h2.continuousOn fun τ hτ ↦ vec1_mem_unitCube (by linarith [hτ.1]) hτ.2
  have h0eq : (![(0 : ℝ)] : Fin 1 → ℝ) = 0 := funext fun i ↦ by fin_cases i; rfl
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ u ![τ]) (nhdsWithin 0 (Set.Icc 0 1)) (nhds (u 0)) := by
    simpa [h0eq] using (hcont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)).tendsto
  have hev : {τ : ℝ | u ![τ] ∈ Set.Ioo (u 0 / 2) (2 * u 0)} ∈ nhdsWithin 0 (Set.Icc 0 1) :=
    hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ := min (δ₀ / 2) 1
  refine ⟨δ, lt_min (half_pos hδ₀_pos) zero_lt_one, min_le_right _ _, fun τ hτ ↦ ?_⟩
  have hmem := hδ₀ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    exact lt_of_le_of_lt hτ.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)),
    ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩⟩
  exact ⟨hmem.1.le, hmem.2.le⟩

private lemma exists_pow_mul_pos_unit_one (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {g : (Fin 1 → ℝ) → ℝ} (hg : g ∈ C 1)
    (hg_pos : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, 0 < g ![τ]) :
    ∃ (q : ℕ) (u : (Fin 1 → ℝ) → ℝ), u ∈ C 1 ∧ 0 < u 0 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, g ![τ] = τ ^ q * u ![τ] := by
  have hg_ne : ∃ x ∈ Real.unitCube 1, g x ≠ 0 :=
    ⟨![1 / 2], Real.mem_unitCube_iff.mpr fun i ↦ by fin_cases i; norm_num,
      ne_of_gt (hg_pos (1 / 2) (by norm_num))⟩
  obtain ⟨q, u, hu_mem, hu_ne0, hfac⟩ := hC.exists_pow_mul_unit_one hdiv hg hg_ne
  have hu0_pos : 0 < u 0 := by
    rcases lt_or_gt_of_ne hu_ne0 with hneg | hpos
    · exfalso
      obtain ⟨δ, hδ_pos, hδ_le, hbd⟩ := exists_pos_lower_bound_on_Icc hC (hC.neg hu_mem)
        (by simpa using neg_pos.mpr hneg)
      let τ := δ / 2
      have hτ_pos : 0 < τ := half_pos hδ_pos
      have hτ_lt1 : τ < 1 := lt_of_lt_of_le (half_lt_self hδ_pos) hδ_le
      have hu_neg : u ![τ] < 0 := by
        have h1 := (hbd τ ⟨hτ_pos.le, (half_lt_self hδ_pos).le⟩).1
        linarith
      have hfg := hfac ![τ] (vec1_mem_unitCube (by linarith) hτ_lt1.le)
      have hg_p := hg_pos τ ⟨hτ_pos, hτ_lt1⟩
      have hm := mul_neg_of_pos_of_neg (pow_pos hτ_pos q) hu_neg
      simp only [Matrix.cons_val_zero] at hfg
      linarith
    · exact hpos
  refine ⟨q, u, hu_mem, hu0_pos, fun τ hτ ↦ ?_⟩
  simpa using hfac ![τ] (vec1_mem_unitCube (by linarith [hτ.1]) hτ.2)

/-- **Polynomial boundedness** of the geometric o-minimal structure induced by
`realExpansion (restrictedQuasianalyticFamily C)`. -/
theorem isPolynomiallyBounded_restrictedQuasianalytic (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C)
    (hOmin : (realExpansion (restrictedQuasianalyticFamily C)).IsOMinimal ℝ) :
    (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded := by
  intro f hf
  obtain ⟨a₀, A, B, p, uA, ha₀_ge1, hA_mem, hB_mem, hp_pos, huA_mem, huA0, hA_fac, hAB⟩ :=
    hC.exists_puiseux_curve_of_eventuallyDefinable hdiv hOmin hf
  obtain ⟨q₁, u₁, hu₁_mem, hu₁0, hB1_fac⟩ :=
    hC.exists_pow_mul_pos_unit_one hdiv (hC.sub (hC.const 1 (1 / 2)) hB_mem)
      fun τ hτ ↦ sub_pos.mpr (hAB τ hτ).2.1.2
  obtain ⟨q₂, u₂, hu₂_mem, hu₂0, hB2_fac⟩ :=
    hC.exists_pow_mul_pos_unit_one hdiv (hC.add (hC.const 1 (1 / 2)) hB_mem)
      fun τ hτ ↦ by linarith [(hAB τ hτ).2.1.1]
  obtain ⟨δA, hδA_pos, hδA_le, hbdA⟩ := exists_pos_lower_bound_on_Icc hC huA_mem huA0
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hbd₁⟩ := exists_pos_lower_bound_on_Icc hC hu₁_mem hu₁0
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hbd₂⟩ := exists_pos_lower_bound_on_Icc hC hu₂_mem hu₂0
  let δ := min (min δA (min δ₁ δ₂)) (1 / 2)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδA_pos (lt_min hδ₁_pos hδ₂_pos)) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_leA : δ ≤ δA := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le1 : δ ≤ δ₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le2 : δ ≤ δ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let q := max q₁ q₂
  let c₀ : ℝ := compactify a₀ / (2 * uA 0)
  have hca₀_pos : 0 < compactify a₀ := by
    rw [compactify_def]; positivity
  have hc₀_pos : 0 < c₀ := div_pos hca₀_pos (by linarith)
  let c₃ : ℝ := min (u₁ 0) (u₂ 0)
  have hc₃_pos : 0 < c₃ := lt_min hu₁0 hu₂0
  let K : ℝ := (1 / c₃) / (c₀ ^ q)
  have hK_pos : 0 < K := div_pos (one_div_pos.mpr hc₃_pos) (pow_pos hc₀_pos q)
  let T₀ : ℝ := max (max (uncompactify (A ![δ])) 1) K
  refine ⟨q + 1, Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩⟩
  have ht_ge1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht_geK : K ≤ t := (le_max_right _ _).trans ht
  have ht_geA : uncompactify (A ![δ]) ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  -- Find τ ∈ (0, δ] with A ![τ] = compactify t via Intermediate Value Theorem on [0, δ].
  have hA_cont : ContinuousOn (fun τ : ℝ ↦ A ![τ]) (Set.Icc 0 δ) := by
    have h1 : ContinuousOn A (Real.unitCube 1) := hC.continuousOn_unitCube hA_mem
    have h2 : Continuous (fun τ : ℝ ↦ (![τ] : Fin 1 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i; exact continuous_id
    exact h1.comp h2.continuousOn fun τ hτ ↦
      vec1_mem_unitCube (by linarith [hτ.1]) (hτ.2.trans hδ_lt1.le)
  have hA0 : A ![0] = 1 / 2 := by
    have h0 := hA_fac 0 (Set.left_mem_Icc.mpr zero_le_one)
    rw [zero_pow (Nat.ne_of_gt hp_pos), zero_mul] at h0
    linarith
  have hAδ_le : A ![δ] ≤ compactify t := by
    have hAδ_half : A ![δ] ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨lt_trans (compactify_mem_Ioo a₀).1 (hAB δ ⟨hδ_pos, hδ_lt1⟩).1.1,
        (hAB δ ⟨hδ_pos, hδ_lt1⟩).1.2⟩
    have hmono := compactify_strictMono.monotone ht_geA
    rwa [compactify_uncompactify hAδ_half] at hmono
  have hct_lt : compactify t < 1 / 2 := (compactify_mem_Ioo t).2
  have hmem_Icc : compactify t ∈ Set.Icc (A ![δ]) (A ![0]) := ⟨hAδ_le, hA0 ▸ hct_lt.le⟩
  obtain ⟨τ, hτ_Icc, hAτ_eq⟩ := intermediate_value_Icc' hδ_pos.le hA_cont hmem_Icc
  dsimp only at hAτ_eq
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_Icc.1 fun h0 ↦ by
    rw [← h0, hA0] at hAτ_eq; exact ne_of_lt hct_lt hAτ_eq.symm
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt hτ_Icc.2 hδ_lt1
  have hAB_τ := hAB τ ⟨hτ_pos, hτ_lt1⟩
  have ht_eq : uncompactify (A ![τ]) = t := by rw [hAτ_eq, uncompactify_compactify]
  have hft_eq : f t = uncompactify (B ![τ]) := by rw [← ht_eq, hAB_τ.2.2]
  -- Lower bound t ≥ c₀ * τ^(-p):
  have hAτ_pos : 0 < A ![τ] := lt_trans hca₀_pos hAB_τ.1.1
  have h12A : 1 / 2 - A ![τ] = τ ^ p * uA ![τ] := hA_fac τ ⟨hτ_pos.le, hτ_lt1.le⟩
  have hdenA : 1 - 2 * |A ![τ]| = 2 * (τ ^ p * uA ![τ]) := by
    rw [abs_of_pos hAτ_pos]; linarith
  have ht_lb : c₀ ≤ t * τ ^ p := by
    have htu : t = 2 * A ![τ] / (2 * (τ ^ p * uA ![τ])) := by
      rw [← ht_eq, uncompactify_def, hdenA]
    have huA_hi : uA ![τ] ≤ 2 * uA 0 := (hbdA τ ⟨hτ_pos.le, hτ_Icc.2.trans hδ_leA⟩).2
    have huA_lo : 0 < uA ![τ] := lt_of_lt_of_le (half_pos huA0)
      (hbdA τ ⟨hτ_pos.le, hτ_Icc.2.trans hδ_leA⟩).1
    have hτp_pos : 0 < τ ^ p := pow_pos hτ_pos p
    have ht_eq2 : t * τ ^ p = A ![τ] / uA ![τ] := by
      rw [htu]; field_simp [ne_of_gt hτp_pos, ne_of_gt huA_lo]
    rw [ht_eq2]
    exact div_le_div₀ hAτ_pos.le hAB_τ.1.1.le huA_lo huA_hi
  -- Upper bound |f t| ≤ (1 / c₃) * τ^(-q):
  have hdenB_lb : c₃ * τ ^ q ≤ 1 - 2 * |B ![τ]| := by
    have h1 : 1 / 2 - B ![τ] = τ ^ q₁ * u₁ ![τ] := hB1_fac τ ⟨hτ_pos.le, hτ_lt1.le⟩
    have h2 : 1 / 2 + B ![τ] = τ ^ q₂ * u₂ ![τ] := hB2_fac τ ⟨hτ_pos.le, hτ_lt1.le⟩
    have hu1_lo : u₁ 0 / 2 ≤ u₁ ![τ] := (hbd₁ τ ⟨hτ_pos.le, hτ_Icc.2.trans hδ_le1⟩).1
    have hu2_lo : u₂ 0 / 2 ≤ u₂ ![τ] := (hbd₂ τ ⟨hτ_pos.le, hτ_Icc.2.trans hδ_le2⟩).1
    have hpow1 : τ ^ q ≤ τ ^ q₁ := pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le (le_max_left q₁ q₂)
    have hpow2 : τ ^ q ≤ τ ^ q₂ := pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le (le_max_right q₁ q₂)
    have hmin_eq : 1 - 2 * |B ![τ]| = 2 * min (1 / 2 - B ![τ]) (1 / 2 + B ![τ]) := by
      rcases le_or_gt 0 (B ![τ]) with hb | hb
      · rw [abs_of_nonneg hb, min_eq_left (by linarith)]; ring
      · rw [abs_of_neg hb, min_eq_right (by linarith)]; ring
    rw [hmin_eq, h1, h2, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min ?_ ?_
    · have hle1 : c₃ ≤ u₁ 0 := min_le_left _ _
      have hstep1 : c₃ * τ ^ q ≤ u₁ 0 * τ ^ q₁ :=
        mul_le_mul hle1 hpow1 (pow_nonneg hτ_pos.le q) hu₁0.le
      have hstep2 : u₁ 0 * τ ^ q₁ ≤ 2 * (τ ^ q₁ * u₁ ![τ]) := by
        nlinarith [pow_nonneg hτ_pos.le q₁]
      exact hstep1.trans hstep2
    · have hle2 : c₃ ≤ u₂ 0 := min_le_right _ _
      have hstep1 : c₃ * τ ^ q ≤ u₂ 0 * τ ^ q₂ :=
        mul_le_mul hle2 hpow2 (pow_nonneg hτ_pos.le q) hu₂0.le
      have hstep2 : u₂ 0 * τ ^ q₂ ≤ 2 * (τ ^ q₂ * u₂ ![τ]) := by
        nlinarith [pow_nonneg hτ_pos.le q₂]
      exact hstep1.trans hstep2
  have hft_ub : |f t| * (c₃ * τ ^ q) ≤ 1 := by
    rw [hft_eq, uncompactify_def, abs_div]
    have hdenB_pos : 0 < 1 - 2 * |B ![τ]| :=
      lt_of_lt_of_le (mul_pos hc₃_pos (pow_pos hτ_pos q)) hdenB_lb
    rw [abs_of_pos hdenB_pos]
    have hnum_le : |2 * B ![τ]| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |B ![τ]| < 1 / 2 := abs_lt.mpr ⟨by linarith [hAB_τ.2.1.1], hAB_τ.2.1.2⟩
      linarith
    calc |2 * B ![τ]| / (1 - 2 * |B ![τ]|) * (c₃ * τ ^ q)
        ≤ |2 * B ![τ]| / (1 - 2 * |B ![τ]|) * (1 - 2 * |B ![τ]|) :=
          mul_le_mul_of_nonneg_left hdenB_lb (div_nonneg (abs_nonneg _) hdenB_pos.le)
      _ = |2 * B ![τ]| := div_mul_cancel₀ _ (ne_of_gt hdenB_pos)
      _ ≤ 1 := hnum_le
  -- Combine c₀ ≤ t * τ^p (with p ≥ 1, τ < 1 so τ^p ≤ τ) and |f t| * c₃ * τ^q ≤ 1:
  have hτp_le_τ : τ ^ p ≤ τ := by
    simpa [pow_one] using pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le hp_pos
  have hc₀_le_tτ : c₀ ≤ t * τ :=
    ht_lb.trans (mul_le_mul_of_nonneg_left hτp_le_τ (by linarith))
  have hc₀q_le : c₀ ^ q ≤ (t * τ) ^ q := pow_le_pow_left₀ hc₀_pos.le hc₀_le_tτ q
  rw [mul_pow] at hc₀q_le
  have hτq_pos : 0 < τ ^ q := pow_pos hτ_pos q
  have h1 : |f t| ≤ K * t ^ q := by
    have h2 : |f t| ≤ 1 / (c₃ * τ ^ q) := (le_div_iff₀ (mul_pos hc₃_pos hτq_pos)).mpr hft_ub
    have h3 : c₀ ^ q / t ^ q ≤ τ ^ q := (div_le_iff₀ (pow_pos (by linarith) q)).mpr
      (by linarith [hc₀q_le])
    calc |f t|
        ≤ 1 / (c₃ * τ ^ q) := h2
      _ ≤ 1 / (c₃ * (c₀ ^ q / t ^ q)) := by
          gcongr
      _ = K * t ^ q := by
          dsimp only [K]
          field_simp [ne_of_gt hc₃_pos, ne_of_gt (pow_pos hc₀_pos q),
            ne_of_gt (pow_pos (by linarith : (0 : ℝ) < t) q)]
  calc |f t| ≤ K * t ^ q := h1
    _ ≤ t * t ^ q := mul_le_mul_of_nonneg_right ht_geK (pow_nonneg (by linarith) q)
    _ = t ^ (q + 1) := by rw [pow_succ']

/-- **Rational exponent field**: the definable exponents of the geometric o-minimal structure
induced by `realExpansion (restrictedQuasianalyticFamily C)` are precisely `ℚ`. -/
theorem definableExponents_restrictedQuasianalytic (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C)
    (hOmin : (realExpansion (restrictedQuasianalyticFamily C)).IsOMinimal ℝ) :
    (toOMinimalStructureOfRealExpansion hOmin).definableExponents =
      Set.range (Rat.cast : ℚ → ℝ) := by
  apply Set.Subset.antisymm
  · intro r hr
    obtain ⟨a₀, A, B, p, uA, ha₀_ge1, hA_mem, hB_mem, hp_pos, huA_mem, huA0, hA_fac, hAB⟩ :=
      hC.exists_puiseux_curve_of_eventuallyDefinable hdiv hOmin
        (OMinimalStructure.mem_definableExponents_iff.mp hr)
    have hB_pos : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, 0 < B ![τ] := by
      intro τ hτ
      have hABτ := hAB τ hτ
      have ht_pos : 0 < uncompactify (A ![τ]) := by
        have hAτ_pos : 0 < A ![τ] := lt_trans (by rw [compactify_def]; positivity) hABτ.1.1
        rw [uncompactify_def, abs_of_pos hAτ_pos]
        exact div_pos (by linarith) (by linarith [hABτ.1.2])
      have huB_pos : 0 < uncompactify (B ![τ]) := by
        rw [← hABτ.2.2]; exact Real.rpow_pos_of_pos ht_pos r
      rw [uncompactify_def] at huB_pos
      have hden_pos : 0 < 1 - 2 * |B ![τ]| := by
        have : |B ![τ]| < 1 / 2 := abs_lt.mpr ⟨by linarith [hABτ.2.1.1], hABτ.2.1.2⟩
        linarith
      have hnum_pos : 0 < 2 * B ![τ] := (div_pos_iff_of_pos_right hden_pos).mp huB_pos
      linarith
    obtain ⟨q₀, u₀, hu₀_mem, hu₀0, hB0_fac⟩ :=
      hC.exists_pow_mul_pos_unit_one hdiv hB_mem hB_pos
    obtain ⟨q₁, u₁, hu₁_mem, hu₁0, hB1_fac⟩ :=
      hC.exists_pow_mul_pos_unit_one hdiv (hC.sub (hC.const 1 (1 / 2)) hB_mem)
        fun τ hτ ↦ sub_pos.mpr (hAB τ hτ).2.1.2
    -- For all τ ∈ (0, 1): τ^((q₁ - q₀) - p * r) = (u₀(τ)/u₁(τ)) / (A(τ)/uA(τ))^r.
    let α : ℝ := (q₁ : ℝ) - (q₀ : ℝ) - (p : ℝ) * r
    let Rfun : ℝ → ℝ := fun τ ↦ (u₀ ![τ] / u₁ ![τ]) / ((A ![τ] / uA ![τ]) ^ r)
    have hEq_Ioo : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ^ α = Rfun τ := by
      intro τ hτ
      have hABτ := hAB τ hτ
      have hA_eq := hA_fac τ ⟨hτ.1.le, hτ.2.le⟩
      have hB0_eq := hB0_fac τ ⟨hτ.1.le, hτ.2.le⟩
      have hB1_eq := hB1_fac τ ⟨hτ.1.le, hτ.2.le⟩
      have hA_pos : 0 < A ![τ] := lt_trans (by rw [compactify_def]; positivity) hABτ.1.1
      have hB_p : 0 < B ![τ] := hB_pos τ hτ
      have huA_p : 0 < uA ![τ] := by
        have h1 : 0 < τ ^ p * uA ![τ] := by linarith [hA_eq, hABτ.1.2]
        exact (mul_pos_iff_of_pos_left (pow_pos hτ.1 p)).mp h1
      have hu0_p : 0 < u₀ ![τ] := by
        have h1 : 0 < τ ^ q₀ * u₀ ![τ] := by linarith [hB0_eq]
        exact (mul_pos_iff_of_pos_left (pow_pos hτ.1 q₀)).mp h1
      have hu1_p : 0 < u₁ ![τ] := by
        have h1 : 0 < τ ^ q₁ * u₁ ![τ] := by linarith [hB1_eq, hABτ.2.1.2]
        exact (mul_pos_iff_of_pos_left (pow_pos hτ.1 q₁)).mp h1
      have huA_uncomp : uncompactify (A ![τ]) = τ ^ (-(p : ℝ)) * (A ![τ] / uA ![τ]) := by
        rw [uncompactify_def, abs_of_pos hA_pos,
          show 1 - 2 * A ![τ] = 2 * (τ ^ p * uA ![τ]) by linarith,
          Real.rpow_neg hτ.1.le, Real.rpow_natCast]
        field_simp [ne_of_gt (pow_pos hτ.1 p), ne_of_gt huA_p]
      have huB_uncomp : uncompactify (B ![τ]) =
          τ ^ ((q₀ : ℝ) - (q₁ : ℝ)) * (u₀ ![τ] / u₁ ![τ]) := by
        rw [uncompactify_def, abs_of_pos hB_p,
          show 1 - 2 * B ![τ] = 2 * (τ ^ q₁ * u₁ ![τ]) by linarith, hB0_eq,
          Real.rpow_sub hτ.1, Real.rpow_natCast, Real.rpow_natCast]
        field_simp [ne_of_gt (pow_pos hτ.1 q₁), ne_of_gt hu1_p]
      have hmain := hABτ.2.2
      rw [huA_uncomp, huB_uncomp, Real.mul_rpow (Real.rpow_nonneg hτ.1.le _)
        (div_nonneg hA_pos.le huA_p.le), ← Real.rpow_mul hτ.1.le] at hmain
      have hAr_pos : 0 < (A ![τ] / uA ![τ]) ^ r := Real.rpow_pos_of_pos (div_pos hA_pos huA_p) r
      have hq01_pos : 0 < τ ^ ((q₀ : ℝ) - (q₁ : ℝ)) := Real.rpow_pos_of_pos hτ.1 _
      have hα_split : τ ^ α = τ ^ (-(p : ℝ) * r) / τ ^ ((q₀ : ℝ) - (q₁ : ℝ)) := by
        rw [← Real.rpow_sub hτ.1]; congr 1; dsimp only [α]; ring
      rw [hα_split]
      dsimp only [Rfun]
      rw [div_eq_div_iff (ne_of_gt hq01_pos) (ne_of_gt hAr_pos)]
      linarith
    -- Rfun τ → L > 0 as τ → 0+ inside (0, 1).
    let L : ℝ := (u₀ 0 / u₁ 0) / (((1 / 2 : ℝ) / uA 0) ^ r)
    have hL_pos : 0 < L :=
      div_pos (div_pos hu₀0 hu₁0) (Real.rpow_pos_of_pos (div_pos (by norm_num) huA0) r)
    have hcont_c : ∀ {g : (Fin 1 → ℝ) → ℝ}, g ∈ C 1 →
        Filter.Tendsto (fun τ : ℝ ↦ g ![τ]) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g 0)) := by
      intro g hg
      have h1 : ContinuousOn g (Real.unitCube 1) := hC.continuousOn_unitCube hg
      have h2 : Continuous (fun τ : ℝ ↦ (![τ] : Fin 1 → ℝ)) :=
        continuous_pi fun i ↦ by fin_cases i; exact continuous_id
      have h3 : ContinuousOn (fun τ : ℝ ↦ g ![τ]) (Set.Icc 0 1) :=
        h1.comp h2.continuousOn fun τ hτ ↦ vec1_mem_unitCube (by linarith [hτ.1]) hτ.2
      have h0eq : (![(0 : ℝ)] : Fin 1 → ℝ) = 0 := funext fun i ↦ by fin_cases i; rfl
      have h4 := (h3.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)).tendsto
      rw [h0eq] at h4
      exact h4.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have hA0 : A 0 = 1 / 2 := by
      have h0 := hA_fac 0 (Set.left_mem_Icc.mpr zero_le_one)
      rw [zero_pow (Nat.ne_of_gt hp_pos), zero_mul] at h0
      have h0eq : (![(0 : ℝ)] : Fin 1 → ℝ) = 0 := funext fun i ↦ by fin_cases i; rfl
      rw [h0eq] at h0
      linarith
    have hR_lim : Filter.Tendsto Rfun (nhdsWithin 0 (Set.Ioo 0 1)) (nhds L) := by
      have hnum : Filter.Tendsto (fun τ : ℝ ↦ u₀ ![τ] / u₁ ![τ])
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (u₀ 0 / u₁ 0)) :=
        (hcont_c hu₀_mem).div (hcont_c hu₁_mem) (ne_of_gt hu₁0)
      have hbase : Filter.Tendsto (fun τ : ℝ ↦ A ![τ] / uA ![τ])
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((1 / 2 : ℝ) / uA 0)) := by
        have h := (hcont_c hA_mem).div (hcont_c huA_mem) (ne_of_gt huA0)
        rw [hA0] at h
        exact h
      have hden : Filter.Tendsto (fun τ : ℝ ↦ (A ![τ] / uA ![τ]) ^ r)
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (((1 / 2 : ℝ) / uA 0) ^ r)) :=
        (Real.continuousAt_rpow_const _ r
          (Or.inl (ne_of_gt (div_pos (by norm_num) huA0)))).tendsto.comp hbase
      exact hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos (div_pos (by norm_num) huA0) r))
    have hpow_lim : Filter.Tendsto (fun τ : ℝ ↦ τ ^ α) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds L) :=
      hR_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ (hEq_Ioo τ hτ).symm)
    -- Therefore α = 0 (positive α gives limit 0, negative α gives limit 0 after inverting).
    have hα_zero : α = 0 := by
      have hne_bot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num)]; norm_num)
      rcases lt_trichotomy α 0 with hneg | hzero | hpos
      · exfalso
        have hpos' : 0 < -α := neg_pos.mpr hneg
        have hlim0 : Filter.Tendsto (fun τ : ℝ ↦ τ ^ (-α))
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
          have hc := ((Real.continuous_rpow_const hpos'.le).continuousAt (x := (0 : ℝ))).tendsto
          rw [Real.zero_rpow (ne_of_gt hpos')] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have hlimL : Filter.Tendsto (fun τ : ℝ ↦ τ ^ (-α))
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds L⁻¹) :=
          (hpow_lim.inv₀ (ne_of_gt hL_pos)).congr'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦
              (Real.rpow_neg hτ.1.le α).symm)
        exact ne_of_gt (inv_pos.mpr hL_pos) (tendsto_nhds_unique hlimL hlim0)
      · exact hzero
      · exfalso
        have hlim0 : Filter.Tendsto (fun τ : ℝ ↦ τ ^ α)
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
          have hc := ((Real.continuous_rpow_const hpos.le).continuousAt (x := (0 : ℝ))).tendsto
          rw [Real.zero_rpow (ne_of_gt hpos)] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        exact ne_of_gt hL_pos (tendsto_nhds_unique hpow_lim hlim0)
    refine ⟨((q₁ : ℚ) - (q₀ : ℚ)) / (p : ℚ), ?_⟩
    push_cast
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [div_eq_iff hp_ne]
    dsimp only [α] at hα_zero
    linarith
  · rintro _ ⟨q, rfl⟩
    exact OMinimalStructure.ratCast_mem_definableExponents _ q

end IsQuasianalyticClass

end Real
