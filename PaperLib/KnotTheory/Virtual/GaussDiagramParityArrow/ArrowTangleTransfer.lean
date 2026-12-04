/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowTangleDecomp

import Mathlib.GroupTheory.Perm.Basic

/-!
# Arrow Polynomial Definition and Finite-Boundary Tangle Transfer

This module defines the normalized Dye--Kauffman--Miyazawa arrow polynomial `arrowPoly` on
`1`-component closed-circle Gauss diagrams under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), proves invariance under strictly increasing reparametrization
and admissible cyclic basepoint shifts, and establishes finite-boundary tangle transfer and
well-formed insertion helpers for Reidemeister move reductions.

## Main definitions

* `PaperLib.KnotTheory.Virtual.arrowPoly`: normalized Dye--Kauffman--Miyazawa arrow polynomial
  `⟨D⟩_A` on `1`-component closed-circle Gauss diagrams.
* `PaperLib.KnotTheory.Virtual.findRetLocal`, `PaperLib.KnotTheory.Virtual.retTarget`,
  `PaperLib.KnotTheory.Virtual.retSum`: computable bounded-search boundary return evaluators.
* `PaperLib.KnotTheory.Virtual.listNodupBool`: computable boolean distinctness checker on lists.
* `PaperLib.KnotTheory.Virtual.scale3`: gap-preserving `3 * p + 2` coordinate scaling.
* `PaperLib.KnotTheory.Virtual.aBool`: boolean Kauffman smoothing weight `A` / `A⁻¹`.

## Main results

* `PaperLib.KnotTheory.Virtual.arrowPoly_empty`,
  `PaperLib.KnotTheory.Virtual.arrowPoly_reparamDiagram`,
  `PaperLib.KnotTheory.Virtual.arrowPoly_cyclicBasepointShift`: normalization on `∅` and
  invariance under reparametrization and cyclic basepoint shifts.
* `PaperLib.KnotTheory.Virtual.nodup_of_listNodupBool`: soundness of `listNodupBool`.
* `PaperLib.KnotTheory.Virtual.closedPart_congr_equiv`,
  `PaperLib.KnotTheory.Virtual.retBdry_bdryWeight_of_equiv`,
  `PaperLib.KnotTheory.Virtual.closedPart_eq_one_of_bdry_range`,
  `PaperLib.KnotTheory.Virtual.closedPart_eq_arrowLoopVal_of_cycle`: finite-boundary half-tangle
  equivariance, transfer, and closed-loop evaluation criteria.
* `PaperLib.KnotTheory.Virtual.isWellFormed_insert_disjoint`,
  `PaperLib.KnotTheory.Virtual.isWellFormed_insert_isolated`,
  `PaperLib.KnotTheory.Virtual.isWellFormed_insert_omega2`,
  `PaperLib.KnotTheory.Virtual.isWellFormed_omega3_side_one`,
  `PaperLib.KnotTheory.Virtual.sum_union_factor`: well-formedness preservation and state-sum
  factorization.

## References

* H. A. Dye and L. H. Kauffman, *Virtual crossing number and the arrow polynomial*, J. Knot Theory
  Ramifications **18** (2009), no. 10, 1335–1356.
* Y. Miyazawa, *A multi-variable polynomial invariant for virtual knots and links*, J. Knot Theory
  Ramifications **17** (2008), no. 11, 1311–1326.
* L. H. Kauffman, *Virtual knot theory*, European J. Combin. **20** (1999), 663–690,
  doi:10.1006/eujc.1999.0314.
* L. H. Kauffman, *State models and the Jones polynomial*, Topology **26** (1987), no. 3, 395–407.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, Ch. 1, 3, ISBN 978-0-387-98254-0.

## Tags

virtual knot, Gauss diagram, arrow polynomial, tangle transfer, Kauffman bracket
-/

public section

namespace PaperLib.KnotTheory.Virtual

open _root_.KnotTheory _root_.KnotTheory.Virtual

/-! ### Part 1: Arrow Polynomial Definition and Reparametrization / Shift Invariance -/

/-- Normalized Dye--Kauffman--Miyazawa arrow polynomial `⟨D⟩_A ∈ (ℤ[A, A⁻¹])[K₁, K₂, ...]` of a
`1`-component closed-circle Gauss diagram `D` (`0` when `D` is not well-formed). -/
noncomputable def arrowPoly (D : GaussDiagram 1) : ArrowPolyRing :=
  if hD : D.IsWellFormed then
    MvPolynomial.C (negThreePow (diagramWrithe D)) * ∑ σ : D → Bool, arrowStateTerm hD σ
  else 0

/-- Definitional formula for `arrowPoly D`. -/
lemma arrowPoly_def (D : GaussDiagram 1) :
    arrowPoly D =
      if hD : D.IsWellFormed then
        MvPolynomial.C (negThreePow (diagramWrithe D)) * ∑ σ : D → Bool, arrowStateTerm hD σ
      else 0 := by
  rfl

/-- Unfolding `arrowPoly D` when `D` is well-formed. -/
lemma arrowPoly_of_isWellFormed {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    arrowPoly D =
      MvPolynomial.C (negThreePow (diagramWrithe D)) * ∑ σ : D → Bool, arrowStateTerm hD σ := by
  simp only [arrowPoly, hD, ↓reduceDIte]

/-- `arrowPoly D = 0` when `D` is not well-formed. -/
lemma arrowPoly_of_not_isWellFormed {D : GaussDiagram 1} (hD : ¬D.IsWellFormed) :
    arrowPoly D = 0 := by
  simp only [arrowPoly, hD, ↓reduceDIte]

/-- The arrow polynomial of the empty diagram `∅` is `1`. -/
@[simp]
theorem arrowPoly_empty : arrowPoly ∅ = 1 := by
  rw [arrowPoly_of_isWellFormed GaussDiagram.isWellFormed_empty, diagramWrithe_empty,
    negThreePow_zero, map_one, one_mul]
  let σ₀ : (∅ : GaussDiagram 1) → Bool := fun a ↦ (Finset.notMem_empty _ a.2).elim
  have huniq : ∀ σ : (∅ : GaussDiagram 1) → Bool, σ = σ₀ := fun σ ↦ by
    funext a; exact (Finset.notMem_empty _ a.2).elim
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ σ₀) fun σ _ hne ↦ (hne (huniq σ)).elim]
  rw [arrowStateTerm_def]
  have hprod : (∏ a : (∅ : GaussDiagram 1), if σ₀ a then arrowA else arrowAInv) = 1 :=
    Fintype.prod_empty _
  rw [hprod, map_one, one_mul]
  exact loopTerm_empty _ _ _

/-- Invariance of `arrowPoly` under strictly increasing reparametrization. -/
theorem arrowPoly_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    (D : GaussDiagram 1) :
    arrowPoly (reparamDiagram f D) = arrowPoly D := by
  by_cases hD : D.IsWellFormed
  · have hD' : (reparamDiagram f D).IsWellFormed :=
      (isWellFormed_reparamDiagram_iff (fun i ↦ (hf i).injective) D).mpr hD
    rw [arrowPoly_of_isWellFormed hD', arrowPoly_of_isWellFormed hD,
      diagramWrithe_reparamDiagram hf D]
    congr 1
    let eσ : (reparamDiagram f D → Bool) ≃ (D → Bool) :=
      Equiv.arrowCongr (reparamMemEquiv hf D).symm (Equiv.refl Bool)
    exact Fintype.sum_equiv eσ _ _ fun σ' ↦ arrowStateTerm_reparamDiagram hf hD hD' σ'
  · have hD' : ¬(reparamDiagram f D).IsWellFormed := fun h ↦
      hD ((isWellFormed_reparamDiagram_iff (fun i ↦ (hf i).injective) D).mp h)
    rw [arrowPoly_of_not_isWellFormed hD', arrowPoly_of_not_isWellFormed hD]

private lemma cyclicShiftCoord_injOn {pMin pMax x y : ℕ} (hx : x < pMax) (hy : y < pMax)
    (heq : cyclicShiftCoord (0 : Fin 1) pMin pMax 0 x =
      cyclicShiftCoord (0 : Fin 1) pMin pMax 0 y) : x = y := by
  simp only [cyclicShiftCoord_def, true_and] at heq
  split_ifs at heq <;> omega

private lemma isWellFormed_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (hsh : AdmitsCyclicShift 0 pMin pMax D) :
    (cyclicBasepointShift 0 pMin pMax D).IsWellFormed := by
  rw [cyclicBasepointShift_def, reparamDiagram_def, GaussDiagram.isWellFormed_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have ha_b := hsh.2.2 a ha
    have h1 := (ha_b.1 (Subsingleton.elim _ _)).2; have h2 := (ha_b.2 (Subsingleton.elim _ _)).2
    rw [GaussArrow.isNonDegenerate_iff]
    intro heq
    have hp := cyclicShiftCoord_injOn h1 h2 <| by
      have htail := congrArg Prod.snd heq
      simpa [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
        Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0] using htail
    exact (GaussArrow.isNonDegenerate_iff a).mp (hsh.1.isNonDegenerate ha)
      (Prod.ext (Subsingleton.elim _ _) hp)
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    have ha_b := hsh.2.2 a ha; have hb_b := hsh.2.2 b hb
    have ha1 := (ha_b.1 (Subsingleton.elim _ _)).2; have ha2 := (ha_b.2 (Subsingleton.elim _ _)).2
    have hb1 := (hb_b.1 (Subsingleton.elim _ _)).2; have hb2 := (hb_b.2 (Subsingleton.elim _ _)).2
    have hd := hsh.1.2 a ha b hb hab
    rw [GaussArrow.disjointEndpoints_iff] at hd ⊢
    simp only [GaussArrow.tailEndpoint_reparam, GaussArrow.headEndpoint_reparam,
      Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
      Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0, ne_eq, Prod.mk.injEq,
      true_and] at hd ⊢
    refine ⟨fun heq ↦ hd.1 (Prod.ext (Subsingleton.elim _ _) (cyclicShiftCoord_injOn ha1 hb1 heq)),
      fun heq ↦ hd.2.1 (Prod.ext (Subsingleton.elim _ _) (cyclicShiftCoord_injOn ha1 hb2 heq)),
      fun heq ↦ hd.2.2.1 (Prod.ext (Subsingleton.elim _ _) (cyclicShiftCoord_injOn ha2 hb1 heq)),
      fun heq ↦ hd.2.2.2 (Prod.ext (Subsingleton.elim _ _) (cyclicShiftCoord_injOn ha2 hb2 heq))⟩

/-- Invariance of `arrowPoly` under an admissible cyclic basepoint shift. -/
theorem arrowPoly_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (hsh : AdmitsCyclicShift 0 pMin pMax D) :
    arrowPoly (cyclicBasepointShift 0 pMin pMax D) = arrowPoly D := by
  have hD' := isWellFormed_cyclicBasepointShift hsh
  rw [arrowPoly_of_isWellFormed hD', arrowPoly_of_isWellFormed hsh.1]
  have hw : diagramWrithe (cyclicBasepointShift 0 pMin pMax D) = diagramWrithe D := by
    rw [diagramWrithe_def, diagramWrithe_def, cyclicBasepointShift_def, reparamDiagram_def]
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun a _ ↦ by
        rw [GaussArrow.signInt_def, GaussArrow.signInt_def, GaussArrow.isPositive_reparam]
    · intro a ha b hb hab
      have h1 := hsh.2.2 a ha; have h2 := hsh.2.2 b hb
      have ha1 := (h1.1 (Subsingleton.elim _ _)).2; have ha2 := (h1.2 (Subsingleton.elim _ _)).2
      have hb1 := (h2.1 (Subsingleton.elim _ _)).2; have hb2 := (h2.2 (Subsingleton.elim _ _)).2
      have ht := congrArg GaussArrow.tailPos hab
      have hh := congrArg GaussArrow.headPos hab
      simp only [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
        Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
        Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0] at ht hh
      have hpos : a.isPositive = b.isPositive := by
        have hp := congrArg GaussArrow.isPositive hab
        simpa [GaussArrow.isPositive_reparam] using hp
      exact GaussArrow.ext (Subsingleton.elim _ _)
        (cyclicShiftCoord_injOn ha1 hb1 ht)
        (Subsingleton.elim _ _)
        (cyclicShiftCoord_injOn ha2 hb2 hh) hpos
  rw [hw]
  congr 1
  let eσ : (cyclicBasepointShift 0 pMin pMax D → Bool) ≃ (D → Bool) :=
    Equiv.arrowCongr (cyclicShiftMemEquiv hsh).symm (Equiv.refl Bool)
  exact Fintype.sum_equiv eσ _ _ fun σ' ↦ arrowStateTerm_cyclicBasepointShift hsh hD' σ'

/-! ### Part 2: Finite-Boundary Tangle Transfer and Computable Evaluators -/

section TangleTransfer

/-- Congruence of `closedPart` under an equivalence of interior vertex sets. -/
lemma closedPart_congr_equiv {V₁ V₂ B : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype B] [DecidableEq B] (e : V₁ ≃ V₂)
    {α₁ : Equiv.Perm (V₁ ⊕ B)} {β₁ : Equiv.Perm V₁} {w₁ : V₁ → ℤ}
    {α₂ : Equiv.Perm (V₂ ⊕ B)} {β₂ : Equiv.Perm V₂} {w₂ : V₂ → ℤ}
    (hα : ∀ z, Equiv.sumCongr e (Equiv.refl B) (α₁ z) = α₂ (Equiv.sumCongr e (Equiv.refl B) z))
    (hβ : ∀ v, e (β₁ v) = β₂ (e v)) (hw : ∀ v, w₂ (e v) = w₁ v) :
    closedPart α₁ β₁ w₁ = closedPart α₂ β₂ w₂ := by
  classical
  -- Step 1: Extend `e` by `id_B` and conjugate `α₁ * β₁'` to `α₂ * β₂'`.
  let eB : (V₁ ⊕ B) ≃ (V₂ ⊕ B) := Equiv.sumCongr e (Equiv.refl B)
  let β₁' := Equiv.sumCongr β₁ (1 : Equiv.Perm B)
  let β₂' := Equiv.sumCongr β₂ (1 : Equiv.Perm B)
  have hβ' : ∀ z, eB (β₁' z) = β₂' (eB z) := by
    rintro (v | b) <;> simp [eB, β₁', β₂', hβ]
  have hmul : ∀ z, eB ((α₁ * β₁') z) = (α₂ * β₂') (eB z) := fun z ↦ by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hα, hβ']
  -- Step 2: Transport permutation orbits and connected components along `eB`.
  have horb : ∀ z, permOrbit (α₂ * β₂') (eB z) = (permOrbit (α₁ * β₁') z).image eB := by
    intro z
    have hpow : ∀ n : ℕ, eB (((α₁ * β₁') ^ n) z) = ((α₂ * β₂') ^ n) (eB z) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hmul, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
    ext u
    simp only [permOrbit_def, Fintype.card_congr eB, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨((α₁ * β₁') ^ n) z, ⟨n, hn, rfl⟩, hpow n⟩
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, (hpow n).symm⟩
  have hcomp : ∀ z, compSet α₂ β₂' (eB z) = (compSet α₁ β₁' z).image eB := by
    intro z
    rw [compSet_def, compSet_def, horb, Finset.image_union, Finset.image_image,
      Finset.image_image]
    congr 1
    exact Finset.image_congr fun u _ ↦ (hβ' u).symm
  -- Step 3: Biject interior components via `Finset.image eB`.
  have hints : intComps α₂ β₂ = (intComps α₁ β₁).image (Finset.image eB) := by
    rw [intComps_def, intComps_def, loopComps_def, loopComps_def]
    ext K
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hno⟩
      refine ⟨compSet α₁ β₁' (eB.symm u), ⟨⟨eB.symm u, rfl⟩, fun b hb ↦ ?_⟩, ?_⟩
      · have hmem : Sum.inr b ∈ compSet α₂ β₂' u := by
          rw [← eB.apply_symm_apply u, hcomp]
          exact Finset.mem_image.mpr ⟨Sum.inr b, hb, rfl⟩
        exact hno b hmem
      · rw [← hcomp, eB.apply_symm_apply]
    · rintro ⟨_, ⟨⟨z, rfl⟩, hno⟩, rfl⟩
      refine ⟨⟨eB z, ?_⟩, fun b hb ↦ ?_⟩
      · dsimp only [β₁', β₂'] at hcomp; exact hcomp z
      · rw [Finset.mem_image] at hb
        rcases hb with ⟨u, hu, heq⟩
        have hu' : u = Sum.inr b := eB.injective heq
        exact hno b (hu' ▸ hu)
  -- Step 4: Match absolute cusp weights on corresponding interior components and conclude.
  have hinj : Function.Injective (Finset.image eB) := Finset.image_injective eB.injective
  have hcusp : ∀ K ∈ intComps α₁ β₁,
      loopCuspAbs α₂ β₂' (Sum.elim w₂ 0) (K.image eB) =
        loopCuspAbs α₁ β₁' (Sum.elim w₁ 0) K := by
    intro K hK
    rw [intComps_def, loopComps_def, Finset.mem_filter, Finset.mem_image] at hK
    rcases hK.1 with ⟨z, _, rfl⟩
    rw [loopCuspAbs_def, loopCuspAbs_def, Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ ↦ ?_
    simp only [Function.comp_apply]
    rw [horb u, Finset.sum_image (fun a _ b _ h ↦ eB.injective h)]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases y with v | b <;> simp [eB, hw]
  rw [closedPart_def, closedPart_def, hints, Finset.card_image_of_injective _ hinj,
    Finset.prod_image (fun A _ B _ h ↦ hinj h)]
  congr 1
  exact Finset.prod_congr rfl fun K hK ↦ by rw [hcusp K hK]

/-- Computable bounded search for the first boundary return time and exit endpoint of `step`. -/
@[expose] def findRetLocal {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) :
    ℕ → ℕ → V ⊕ B → ℕ × B
  | 0, k, _ => (k, b₀)
  | m + 1, k, z =>
    match step z with
    | Sum.inr b' => (k, b')
    | Sum.inl v => findRetLocal b₀ step m (k + 1) (Sum.inl v)

/-- Computable boundary target of `step` from boundary vertex `b` within `8` steps. -/
@[expose] def retTarget {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (b : B) : B :=
  (findRetLocal b₀ step 8 1 (Sum.inr b)).2

/-- Definitional formula for `retTarget`. -/
lemma retTarget_def {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (b : B) :
    retTarget b₀ step b = (findRetLocal b₀ step 8 1 (Sum.inr b)).2 := by rfl

/-- Computable boundary weight sum of `step` from boundary vertex `b` within `8` steps. -/
@[expose] def retSum {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (w : V → ℤ) (b : B) : ℤ :=
  let k := (findRetLocal b₀ step 8 1 (Sum.inr b)).1
  (((List.range (k - 1)).map (· + 1)).map fun j ↦
    match step^[j] (Sum.inr b) with | Sum.inl v => w v | Sum.inr _ => 0).sum

/-- Definitional formula for `retSum`. -/
lemma retSum_def {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (w : V → ℤ) (b : B) :
    retSum b₀ step w b =
      let k := (findRetLocal b₀ step 8 1 (Sum.inr b)).1
      (((List.range (k - 1)).map (· + 1)).map fun j ↦
        match step^[j] (Sum.inr b) with | Sum.inl v => w v | Sum.inr _ => 0).sum := by rfl

/-- Computable `Bool`-valued `Nodup` checker for finite lists. -/
@[expose] def listNodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any fun y ↦ x == y) && listNodupBool xs

/-- Soundness of `listNodupBool`: `listNodupBool l = true` implies `l.Nodup`. -/
lemma nodup_of_listNodupBool {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (h : listNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, ih h.2⟩

/-- Transfer of `retBdry` and `bdryWeight` across an equivalence `V₁ ≃ V₂` and computable
`step₂`. -/
lemma retBdry_bdryWeight_of_equiv {V₁ V₂ B : Type*} [Fintype V₁] [Fintype V₂] [Fintype B]
    (e : V₁ ≃ V₂) {α₁ : Equiv.Perm (V₁ ⊕ B)} {β₁ : Equiv.Perm V₁} {w₁ : V₁ → ℤ}
    (hα₁ : ∀ z, α₁ (α₁ z) = z) (hβ₁ : ∀ v, β₁ (β₁ v) = v)
    {α₂ : Equiv.Perm (V₂ ⊕ B)} {β₂ : Equiv.Perm V₂} {w₂ : V₂ → ℤ}
    (hα₂ : ∀ z, α₂ (α₂ z) = z) (hβ₂ : ∀ v, β₂ (β₂ v) = v)
    (hα : ∀ z, Equiv.sumCongr e (Equiv.refl B) (α₁ z) = α₂ (Equiv.sumCongr e (Equiv.refl B) z))
    (hβ : ∀ v, e (β₁ v) = β₂ (e v)) (hw : ∀ v, w₂ (e v) = w₁ v)
    (step₂ : V₂ ⊕ B → V₂ ⊕ B) (hstep₂ : ∀ z, retStep α₂ β₂ z = step₂ z) (b₀ : B)
    (hspec_all : ∀ b : B,
      let res := findRetLocal b₀ step₂ 8 1 (Sum.inr b)
      1 ≤ res.1 ∧
      (((List.range (res.1 - 1)).map (· + 1)).all
        fun j ↦ (step₂^[j] (Sum.inr b)).isLeft) = true ∧
      step₂^[res.1] (Sum.inr b) = Sum.inr res.2) :
    retBdry α₁ β₁ hα₁ hβ₁ = retBdry α₂ β₂ hα₂ hβ₂ ∧
      bdryWeight α₁ β₁ w₁ = bdryWeight α₂ β₂ w₂ ∧
      (∀ b : B, retBdry α₂ β₂ hα₂ hβ₂ b = retTarget b₀ step₂ b) ∧
      (∀ b : B, bdryWeight α₂ β₂ w₂ b = retSum b₀ step₂ w₂ b) := by
  -- Step 1: Conjugate `step₂` across `eB` to identify `retStep α₁ β₁` and its iterates.
  let eB : (V₁ ⊕ B) ≃ (V₂ ⊕ B) := Equiv.sumCongr e (Equiv.refl B)
  let step₁ : V₁ ⊕ B → V₁ ⊕ B := fun z ↦ eB.symm (step₂ (eB z))
  have hstep₁ : ∀ z, retStep α₁ β₁ z = step₁ z := fun z ↦ by
    rw [retStep_def]
    dsimp only [step₁]
    rw [← hstep₂, retStep_def]
    apply eB.injective
    rw [eB.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hα]
    congr 1
    rcases z with v | x <;> simp [eB, hβ]
  have hit : ∀ (j : ℕ) (z : V₁ ⊕ B), step₁^[j] z = eB.symm (step₂^[j] (eB z)) := fun j ↦ by
    induction j with
    | zero => intro z; simp [eB]
    | succ j ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [step₁]; rw [eB.apply_symm_apply]
  -- Step 2: Transfer bounded return specifications and boundary sums pointwise for every `b : B`.
  have heB_inr : ∀ b : B, eB (Sum.inr b) = Sum.inr b := fun _ ↦ rfl
  have hpt : ∀ b : B,
      retBdry α₁ β₁ hα₁ hβ₁ b = retTarget b₀ step₂ b ∧
      bdryWeight α₁ β₁ w₁ b = retSum b₀ step₂ w₂ b ∧
      retBdry α₂ β₂ hα₂ hβ₂ b = retTarget b₀ step₂ b ∧
      bdryWeight α₂ β₂ w₂ b = retSum b₀ step₂ w₂ b := by
    intro b
    obtain ⟨hk1, hlt, hspec⟩ := hspec_all b
    have hlt₁ :
        (((List.range ((findRetLocal b₀ step₂ 8 1 (Sum.inr b)).1 - 1)).map (· + 1)).all
          fun j ↦ (step₁^[j] (Sum.inr b)).isLeft) = true := by
      rw [List.all_eq_true] at hlt ⊢
      intro j hj
      rw [hit j (Sum.inr b), heB_inr b]
      have he := hlt j hj
      cases hs : step₂^[j] (Sum.inr b) with
      | inl v => simp [eB]
      | inr x => rw [hs] at he; cases he
    have hspec₁ : step₁^[(findRetLocal b₀ step₂ 8 1 (Sum.inr b)).1] (Sum.inr b) =
        Sum.inr (findRetLocal b₀ step₂ 8 1 (Sum.inr b)).2 := by
      rw [hit _ (Sum.inr b), heB_inr b, hspec]; rfl
    have hr₁ := retBdry_bdryWeight_of_spec hα₁ hβ₁ w₁ hstep₁ b _ hk1 hlt₁ hspec₁
    have hr₂ := retBdry_bdryWeight_of_spec hα₂ hβ₂ w₂ hstep₂ b _ hk1 hlt hspec
    have hsum :
        (((List.range ((findRetLocal b₀ step₂ 8 1 (Sum.inr b)).1 - 1)).map (· + 1)).map fun j ↦
          match step₁^[j] (Sum.inr b) with | Sum.inl v => w₁ v | Sum.inr _ => 0).sum =
        (((List.range ((findRetLocal b₀ step₂ 8 1 (Sum.inr b)).1 - 1)).map (· + 1)).map fun j ↦
          match step₂^[j] (Sum.inr b) with | Sum.inl v => w₂ v | Sum.inr _ => 0).sum := by
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      rw [hit j (Sum.inr b), heB_inr b]
      cases hs : step₂^[j] (Sum.inr b) with
      | inl v =>
        dsimp only [eB]
        simp only [Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply, Sum.map_inl]
        rw [← hw (e.symm v), e.apply_symm_apply]
      | inr x => simp [eB]
    exact ⟨hr₁.1, hr₁.2.trans hsum, hr₂.1, hr₂.2⟩
  -- Step 3: Conclude equality of `retBdry`, `bdryWeight`, and the computable evaluators.
  refine ⟨Equiv.ext fun b ↦ ?_, funext fun b ↦ ?_, fun b ↦ (hpt b).2.2.1,
    fun b ↦ (hpt b).2.2.2⟩
  · exact (hpt b).1.trans (hpt b).2.2.1.symm
  · exact (hpt b).2.1.trans (hpt b).2.2.2.symm

private lemma perm_pow_eq_iterate {α : Type*} (φ : Equiv.Perm α) (f : α → α)
    (hf : ∀ x, φ x = f x) : ∀ (n : ℕ) (x : α), (φ ^ n) x = f^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, perm_pow_eq_iterate φ f hf n x, hf,
      Function.iterate_succ_apply']

/-- `closedPart = 1` when every interior vertex exits to the boundary within `bound` steps. -/
lemma closedPart_eq_one_of_bdry_range {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V} (w : V → ℤ)
    (step : V ⊕ B → V ⊕ B) (hstep : ∀ z, retStep α β z = step z) (bound : ℕ)
    (hb : ∀ v : V, ∃ j ∈ List.range bound, (step^[j] (Sum.inl v)).isRight = true) :
    closedPart α β w = 1 := by
  refine closedPart_eq_one_of_forall_bdry α β w fun v ↦ ?_
  obtain ⟨j, _, hj⟩ := hb v
  have hpow : ((retStep α β) ^ j) (Sum.inl v) = step^[j] (Sum.inl v) :=
    perm_pow_eq_iterate (retStep α β) step hstep j (Sum.inl v)
  cases hcur : step^[j] (Sum.inl v) with
  | inl _ => rw [hcur] at hj; cases hj
  | inr b => exact ⟨j, b, hpow.trans hcur⟩

/-- `closedPart = d` when there is a single interior cycle of zero total cusp weight. -/
lemma closedPart_eq_arrowLoopVal_of_cycle {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V} {w : V → ℤ}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v)
    (hw : ∀ z, Sum.elim w (0 : B → ℤ) (α z) = -Sum.elim w (0 : B → ℤ) z)
    (step : V ⊕ B → V ⊕ B) (hstep : ∀ z, retStep α β z = step z)
    (v₀ : V) (c : ℕ) (hc : 1 ≤ c)
    (hcyc : step^[c] (Sum.inl v₀) = Sum.inl v₀)
    (hall_inl : (((List.range c).map fun j ↦ step^[j] (Sum.inl v₀)).all fun z ↦ z.isLeft) = true)
    (hnodup : ((List.range c).map fun j ↦ step^[j] (Sum.inl v₀)).Nodup)
    (hw_sum : (((List.range c).map fun j ↦ step^[j] (Sum.inl v₀)).map
      (Sum.elim w (0 : B → ℤ))).sum = 0)
    (hreach : ∀ v : V,
      Sum.inl v ∈ (List.range c).map (fun j ↦ step^[j] (Sum.inl v₀)) ∨
      Sum.inl (β v) ∈ (List.range c).map (fun j ↦ step^[j] (Sum.inl v₀)) ∨
      ∃ j ∈ List.range 8, (step^[j] (Sum.inl v)).isRight = true) :
    closedPart α β w = MvPolynomial.C arrowLoopVal := by
  classical
  -- Step 1: Identify `retStep α β` iterates with `step` iterates and reduce the orbit modulo `c`.
  let β' := Equiv.sumCongr β (1 : Equiv.Perm B)
  have hβ' : ∀ z, β' (β' z) = z := by rintro (v | b) <;> simp [β', hβ]
  let φ := α * β'
  have hφ_eq : φ = retStep α β := by rw [retStep_def]
  have hpow : ∀ (n : ℕ) (z : V ⊕ B), (φ ^ n) z = step^[n] z :=
    perm_pow_eq_iterate φ step fun z ↦ by rw [hφ_eq, hstep]
  have hmul_cyc : ∀ q : ℕ, step^[c * q] (Sum.inl v₀) = Sum.inl v₀ := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hcyc]
  have hmod_cyc : ∀ n : ℕ, step^[n] (Sum.inl v₀) = step^[n % c] (Sum.inl v₀) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n c, add_comm, Function.iterate_add_apply, hmul_cyc]
  let orbList : List (V ⊕ B) := (List.range c).map fun j ↦ step^[j] (Sum.inl v₀)
  have horb_eq : permOrbit φ (Sum.inl v₀) = orbList.toFinset := by
    ext u
    rw [mem_permOrbit_iff, List.mem_toFinset]
    constructor
    · rintro ⟨n, rfl⟩
      rw [hpow, hmod_cyc]
      exact List.mem_map.mpr ⟨n % c, List.mem_range.mpr (Nat.mod_lt n hc), rfl⟩
    · intro hu
      rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
      exact ⟨j, hpow j _⟩
  -- Step 2: Show the component `K₀` generated by `v₀` contains no boundary vertices.
  let K₀ := compSet α β' (Sum.inl v₀)
  have hK0_no : ∀ b : B, Sum.inr b ∉ K₀ := by
    intro b hb
    dsimp only [K₀] at hb
    rw [compSet_def, Finset.mem_union, Finset.mem_image, horb_eq, List.mem_toFinset] at hb
    rw [List.all_eq_true] at hall_inl
    rcases hb with hb | ⟨y, hy, hyb⟩
    · exact absurd (hall_inl _ hb) (by simp)
    · have hy_eq : y = Sum.inr b := β'.injective (hyb.trans rfl)
      rw [hy_eq, List.mem_toFinset] at hy
      exact absurd (hall_inl _ hy) (by simp)
  -- Step 3: Prove `K₀` is the unique interior component via `hreach`.
  have hints_eq : intComps α β = {K₀} := by
    rw [intComps_def, loopComps_def]
    ext K
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨z, rfl⟩, hno⟩
      cases z with
      | inr b => exact (hno b (mem_compSet_self α β' (Sum.inr b))).elim
      | inl v =>
        rcases hreach v with hv | hbv | ⟨j, _, hj⟩
        · have hv_mem : Sum.inl v ∈ K₀ := by
            dsimp only [K₀]
            rw [compSet_def, Finset.mem_union, horb_eq, List.mem_toFinset]
            exact Or.inl hv
          exact compSet_eq_of_mem hα hβ' hv_mem
        · have hbv_mem : β' (Sum.inl v) ∈ K₀ := by
            dsimp only [K₀]
            rw [compSet_def, Finset.mem_union, horb_eq, List.mem_toFinset]
            exact Or.inl hbv
          rw [← compSet_beta hα hβ' (Sum.inl v)]
          exact compSet_eq_of_mem hα hβ' hbv_mem
        · cases hcur : step^[j] (Sum.inl v) with
          | inl _ => rw [hcur] at hj; cases hj
          | inr b =>
            have hmem : Sum.inr b ∈ compSet α β' (Sum.inl v) := by
              rw [compSet_def, Finset.mem_union]
              left
              rw [← hcur, ← hpow j (Sum.inl v)]
              exact mem_permOrbit_pow φ (Sum.inl v) j
            exact (hno b hmem).elim
    · rintro rfl
      exact ⟨⟨Sum.inl v₀, rfl⟩, hK0_no⟩
  -- Step 4: Evaluate the cusp weight of `K₀` to `0` and conclude `closedPart = arrowLoopVal`.
  have hcusp : loopCuspAbs α β' (Sum.elim w 0) K₀ = 0 := by
    rw [loopCuspAbs_compSet hα hβ' hw (Sum.inl v₀), horb_eq,
      List.sum_toFinset _ hnodup]
    change Int.natAbs (orbList.map (Sum.elim w (0 : B → ℤ))).sum = 0
    rw [hw_sum]
    rfl
  rw [closedPart_def, hints_eq, Finset.card_singleton, pow_one, Finset.prod_singleton, hcusp,
    Nat.zero_div, arrowVar_zero, mul_one]

/-! ### Part 3: Scaling, Laurent Algebra Helpers, and Well-Formedness Utilities -/

/-- `3 * p + 2` reparametrization leaving gap positions around every crossing endpoint. -/
def scale3 : Fin 1 → ℕ → ℕ := fun _ p ↦ 3 * p + 2

/-- Definitional formula for `scale3`. -/
lemma scale3_def : scale3 = fun _ p ↦ 3 * p + 2 := by rfl

/-- Coordinate application formula `scale3 i p = 3 * p + 2`. -/
lemma scale3_apply (i : Fin 1) (p : ℕ) : scale3 i p = 3 * p + 2 := by rfl

/-- `scale3 i` is strictly monotone on `ℕ`. -/
lemma strictMono_scale3 (i : Fin 1) : StrictMono (scale3 i) := by
  intro x y hxy; simp only [scale3_apply]; omega

/-- Kauffman smoothing weight `A` when `b = true` and `A⁻¹` when `b = false`. -/
noncomputable def aBool (b : Bool) : LaurentPolynomial ℤ :=
  if b then arrowA else arrowAInv

/-- Definitional formula for `aBool`. -/
lemma aBool_def (b : Bool) : aBool b = if b then arrowA else arrowAInv := by rfl

/-- `aBool true = arrowA`. -/
@[simp]
lemma aBool_true : aBool true = arrowA := by simp [aBool]

/-- `aBool false = arrowAInv`. -/
@[simp]
lemma aBool_false : aBool false = arrowAInv := by simp [aBool]

/-- Product of opposite Kauffman smoothing weights equals `1`. -/
lemma aBool_mul_not (b : Bool) : aBool b * aBool (!b) = 1 := by
  cases b
  · rw [Bool.not_false, aBool_false, aBool_true, mul_comm, arrowA_mul_arrowAInv]
  · rw [Bool.not_true, aBool_true, aBool_false, arrowA_mul_arrowAInv]

/-- Loop factor identity `d = -(A² + A⁻²)`. -/
lemma arrowLoopVal_eq_sq : arrowLoopVal = -(arrowA ^ 2 + arrowAInv ^ 2) := by
  rw [arrowLoopVal_def, arrowA_def, arrowAInv_def, sq, sq, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add]
  rfl

/-- Normalization identity `(-A³)⁻¹ = -A⁻³`. -/
lemma negThreePow_one : negThreePow 1 = -(arrowAInv ^ 3) := by
  rw [negThreePow_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), neg_smul, one_smul,
    arrowAInv_def, pow_three, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  rfl

/-- Normalization identity `(-A³)¹ = -A³`. -/
lemma negThreePow_neg_one : negThreePow (-1) = -(arrowA ^ 3) := by
  rw [negThreePow_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), neg_smul, one_smul,
    arrowA_def, pow_three, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  rfl

/-- Inserting a non-degenerate arrow disjoint from all arrows in `D` preserves well-formedness. -/
lemma isWellFormed_insert_disjoint {a : GaussArrow 1} {D : GaussDiagram 1}
    (hD : D.IsWellFormed) (hnd : a.IsNonDegenerate) (hd : ∀ b ∈ D, a.DisjointEndpoints b) :
    (insert a D).IsWellFormed := by
  rw [GaussDiagram.isWellFormed_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [hnd, hD.isNonDegenerate hx']
  · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hd y hy'
    · exact (hd x hx').symm
    · exact hD.2 x hx' y hy' hxy

/-- Endpoint disjointness for `1`-component arrows from four coordinate inequalities. -/
lemma disjointEndpoints_mk_one {a b : GaussArrow 1} (ht : a.tailPos ≠ b.tailPos)
    (h1 : a.tailPos ≠ b.headPos) (h2 : a.headPos ≠ b.tailPos) (h3 : a.headPos ≠ b.headPos) :
    a.DisjointEndpoints b := by
  rw [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
    GaussArrow.headEndpoint_def, GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def]
  simp only [ne_eq, Prod.mk.injEq, not_and]
  exact ⟨fun _ ↦ ht, fun _ ↦ h1, fun _ ↦ h2, fun _ ↦ h3⟩

/-- Inserting an isolated arrow into a well-formed diagram `D` preserves well-formedness. -/
lemma isWellFormed_insert_isolated {a : GaussArrow 1} {D : GaussDiagram 1}
    (hD : D.IsWellFormed) (h₁ : IsIsolatedArrow a D) :
    (insert a D).IsWellFormed := by
  rcases h₁ with ⟨_, _, hne, hav⟩
  refine isWellFormed_insert_disjoint hD
    ((GaussArrow.isNonDegenerate_iff a).mpr fun hp ↦ hne (congrArg Prod.snd hp))
    fun b hb ↦ ?_
  obtain ⟨ht, hh⟩ := hav b hb
  have hta := ht (Subsingleton.elim _ _); have hha := hh (Subsingleton.elim _ _)
  exact disjointEndpoints_mk_one (by omega) (by omega) (by omega) (by omega)

/-- Inserting a Reidemeister II bigon pair into a well-formed diagram `D` preserves
well-formedness. -/
lemma isWellFormed_insert_omega2 {aPos aNeg : GaussArrow 1} {D : GaussDiagram 1}
    (hD : D.IsWellFormed) (h₂ : IsOmega2Pair aPos aNeg D) :
    (insert aPos (insert aNeg D)).IsWellFormed := by
  rcases h₂ with ⟨_, _, _, _, _, _, _, _, hds_fn, hav⟩
  have hds := hds_fn (Subsingleton.elim _ _)
  rcases hds with ⟨_, _, _⟩
  have hndP : aPos.IsNonDegenerate := (GaussArrow.isNonDegenerate_iff aPos).mpr fun hp ↦ by
    simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Prod.mk.injEq] at hp
    omega
  have hndN : aNeg.IsNonDegenerate := (GaussArrow.isNonDegenerate_iff aNeg).mpr fun hp ↦ by
    simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Prod.mk.injEq] at hp
    omega
  have hbg (b : GaussArrow 1) (hb : b ∈ D) :
      aPos.DisjointEndpoints b ∧ aNeg.DisjointEndpoints b := by
    obtain ⟨ht, hh⟩ := hav b hb
    have htp := ht.1 (Subsingleton.elim _ _); have htn := ht.2 (Subsingleton.elim _ _)
    have hhp := hh.1 (Subsingleton.elim _ _); have hhn := hh.2 (Subsingleton.elim _ _)
    exact ⟨disjointEndpoints_mk_one (by omega) (by omega) (by omega) (by omega),
      disjointEndpoints_mk_one (by omega) (by omega) (by omega) (by omega)⟩
  refine isWellFormed_insert_disjoint (isWellFormed_insert_disjoint hD hndN
    fun b hb ↦ (hbg b hb).2) hndP fun b hb ↦ ?_
  rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact disjointEndpoints_mk_one (by omega) (by omega) (by omega) (by omega)
  · exact (hbg b hb').1

private lemma disjointSegments_ne_one {a b c d x y : ℕ} (h : DisjointSegments a b c d)
    (hx : x = a ∨ x = b) (hy : y = c ∨ y = d) : x ≠ y := by
  have hx_le : min a b ≤ x ∧ x ≤ max a b := by
    rcases hx with rfl | rfl <;> [exact ⟨min_le_left _ _, le_max_left _ _⟩;
      exact ⟨min_le_right _ _, le_max_right _ _⟩]
  have hy_le : min c d ≤ y ∧ y ≤ max c d := by
    rcases hy with rfl | rfl <;> [exact ⟨min_le_left _ _, le_max_left _ _⟩;
      exact ⟨min_le_right _ _, le_max_right _ _⟩]
  rcases h.2.2 with hlt | hlt <;> omega

private lemma avoidsSegment_ne_one {b : GaussArrow 1} {p q x : ℕ} (h : AvoidsSegment b 0 p q)
    (hx : x = p ∨ x = q) : x ≠ b.tailPos ∧ x ≠ b.headPos := by
  have hx_le : min p q ≤ x ∧ x ≤ max p q := by
    rcases hx with rfl | rfl <;> [exact ⟨min_le_left _ _, le_max_left _ _⟩;
      exact ⟨min_le_right _ _, le_max_right _ _⟩]
  have ht := h.1 (Subsingleton.elim _ _); have hh := h.2 (Subsingleton.elim _ _)
  exact ⟨by rcases ht with ht | ht <;> omega, by rcases hh with hh | hh <;> omega⟩

/-- Inserting the three crossings of an `Ω₃` triangle side into well-formed `D₀` preserves
well-formedness. -/
lemma isWellFormed_omega3_side_one {D₀ : GaussDiagram 1}
    {p₁ q₁ p₂ q₂ p₃ q₃ u₁ u₂ v₂ v₃ w₁ w₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃)
    (hav : ∀ b ∈ D₀, AvoidsSegment b 0 p₁ q₁ ∧ AvoidsSegment b 0 p₂ q₂ ∧ AvoidsSegment b 0 p₃ q₃)
    (hD₀ : D₀.IsWellFormed)
    (hp1 : (u₁ = p₁ ∧ w₁ = q₁) ∨ (u₁ = q₁ ∧ w₁ = p₁))
    (hp2 : (u₂ = p₂ ∧ v₂ = q₂) ∨ (u₂ = q₂ ∧ v₂ = p₂))
    (hp3 : (v₃ = p₃ ∧ w₃ = q₃) ∨ (v₃ = q₃ ∧ w₃ = p₃)) :
    (insert ⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ (insert ⟨0, v₂, 0, v₃, s₂₃⟩
      (insert ⟨0, w₁, 0, w₃, s₁₃⟩ D₀))).IsWellFormed := by
  -- Step 1: Identify each inserted endpoint with its triangle segment and check non-degeneracy.
  have hu₁_s1 : u₁ = p₁ ∨ u₁ = q₁ := by rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hw₁_s1 : w₁ = p₁ ∨ w₁ = q₁ := by rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hu₂_s2 : u₂ = p₂ ∨ u₂ = q₂ := by rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hv₂_s2 : v₂ = p₂ ∨ v₂ = q₂ := by rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hv₃_s3 : v₃ = p₃ ∨ v₃ = q₃ := by rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hw₃_s3 : w₃ = p₃ ∨ w₃ = q₃ := by rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hu₁w₁ : u₁ ≠ w₁ := by
    rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12.1; exact h12.1.symm]
  have hu₂v₂ : u₂ ≠ v₂ := by
    rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12.2.1; exact h12.2.1.symm]
  have hv₃w₃ : v₃ ≠ w₃ := by
    rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h23.2.1; exact h23.2.1.symm]
  have hnd (x y : ℕ) (sx : Bool) (hxy : x ≠ y) :
      (⟨(0 : Fin 1), x, 0, y, sx⟩ : GaussArrow 1).IsNonDegenerate :=
    (GaussArrow.isNonDegenerate_iff _).mpr fun h ↦ hxy (congrArg Prod.snd h)
  -- Step 2: Establish pairwise endpoint disjointness among the three triangle crossings.
  have h12_13 : (⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ : GaussArrow 1).DisjointEndpoints
      ⟨0, w₁, 0, w₃, s₁₃⟩ :=
    disjointEndpoints_mk_one hu₁w₁ (disjointSegments_ne_one h13 hu₁_s1 hw₃_s3)
      (disjointSegments_ne_one h12.symm hu₂_s2 hw₁_s1) (disjointSegments_ne_one h23 hu₂_s2 hw₃_s3)
  have h12_23 : (⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ : GaussArrow 1).DisjointEndpoints
      ⟨0, v₂, 0, v₃, s₂₃⟩ :=
    disjointEndpoints_mk_one (disjointSegments_ne_one h12 hu₁_s1 hv₂_s2)
      (disjointSegments_ne_one h13 hu₁_s1 hv₃_s3) hu₂v₂ (disjointSegments_ne_one h23 hu₂_s2 hv₃_s3)
  have h23_13 : (⟨(0 : Fin 1), v₂, 0, v₃, s₂₃⟩ : GaussArrow 1).DisjointEndpoints
      ⟨0, w₁, 0, w₃, s₁₃⟩ :=
    disjointEndpoints_mk_one (disjointSegments_ne_one h12.symm hv₂_s2 hw₁_s1)
      (disjointSegments_ne_one h23 hv₂_s2 hw₃_s3)
      (disjointSegments_ne_one h13.symm hv₃_s3 hw₁_s1) hv₃w₃
  -- Step 3: Verify endpoint disjointness against all background crossings in `D₀` and insert.
  have hbg₁₃ : ∀ b ∈ D₀, (⟨(0 : Fin 1), w₁, 0, w₃, s₁₃⟩ : GaussArrow 1).DisjointEndpoints b :=
    fun b hb ↦ by
      have ha := avoidsSegment_ne_one (hav b hb).1 hw₁_s1
      have hc := avoidsSegment_ne_one (hav b hb).2.2 hw₃_s3
      exact disjointEndpoints_mk_one ha.1 ha.2 hc.1 hc.2
  have hbg₂₃ : ∀ b ∈ D₀, (⟨(0 : Fin 1), v₂, 0, v₃, s₂₃⟩ : GaussArrow 1).DisjointEndpoints b :=
    fun b hb ↦ by
      have ha := avoidsSegment_ne_one (hav b hb).2.1 hv₂_s2
      have hc := avoidsSegment_ne_one (hav b hb).2.2 hv₃_s3
      exact disjointEndpoints_mk_one ha.1 ha.2 hc.1 hc.2
  have hbg₁₂ : ∀ b ∈ D₀, (⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ : GaussArrow 1).DisjointEndpoints b :=
    fun b hb ↦ by
      have ha := avoidsSegment_ne_one (hav b hb).1 hu₁_s1
      have hc := avoidsSegment_ne_one (hav b hb).2.1 hu₂_s2
      exact disjointEndpoints_mk_one ha.1 ha.2 hc.1 hc.2
  refine isWellFormed_insert_disjoint (isWellFormed_insert_disjoint
    (isWellFormed_insert_disjoint hD₀ (hnd _ _ _ (disjointSegments_ne_one h13 hw₁_s1 hw₃_s3))
      hbg₁₃)
    (hnd _ _ _ (disjointSegments_ne_one h23 hv₂_s2 hv₃_s3)) fun b hb ↦ ?_)
    (hnd _ _ _ (disjointSegments_ne_one h12 hu₁_s1 hu₂_s2)) fun b hb ↦ ?_
  · rcases Finset.mem_insert.mp hb with rfl | hb'; exacts [h23_13, hbg₂₃ b hb']
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact h12_23
    · rcases Finset.mem_insert.mp hb' with rfl | hb''; exacts [h12_13, hbg₁₂ b hb'']

/-- Split a state sum over `↥(Lset ∪ D₀) → Bool` into exterior and local state sums. -/
lemma sum_union_factor {Lset D₀ : GaussDiagram 1} (hdisj : Disjoint Lset D₀)
    (f : (↥(Lset ∪ D₀) → Bool) → ArrowPolyRing) :
    (∑ σ : ↥(Lset ∪ D₀) → Bool, f σ) =
      ∑ σ₀ : D₀ → Bool, ∑ σ_L : Lset → Bool,
        f (fun x ↦ if hx : x.1 ∈ Lset then σ_L ⟨x.1, hx⟩
          else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) := by
  let e : ↥(Lset ∪ D₀) ≃ ↥Lset ⊕ ↥D₀ :=
    { toFun := fun x ↦ if hx : x.1 ∈ Lset then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      invFun := Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left D₀ a.2⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_right Lset b.2⟩)
      left_inv := fun x ↦ by by_cases hx : x.1 ∈ Lset <;> simp [hx]
      right_inv := by
        rintro (a | b)
        · simp [a.2]
        · have hb : b.1 ∉ Lset := Finset.disjoint_right.mp hdisj b.2
          simp [hb] }
  let eσ : (↥(Lset ∪ D₀) → Bool) ≃ (↥D₀ → Bool) × (↥Lset → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow ↥Lset ↥D₀ Bool).trans (Equiv.prodComm _ _))
  rw [Fintype.sum_equiv eσ _ (fun p ↦ f (eσ.symm p)) fun σ ↦ by simp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ Finset.sum_congr rfl fun σ_L _ ↦ ?_
  congr 1
  funext x
  dsimp only [eσ, e, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
  by_cases hx : x.1 ∈ Lset <;> simp [hx]

end TangleTransfer

end PaperLib.KnotTheory.Virtual
