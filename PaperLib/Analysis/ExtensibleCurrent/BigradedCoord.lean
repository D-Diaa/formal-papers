/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.Basic
public import PaperLib.Analysis.ExtensibleCurrent.BigradedForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Euclidean Bigraded Form Coordinates and Bigraded Complex Currents

This module builds the Euclidean coordinate bridge between coordinate-free bigraded alternating
forms (`PaperLib.Analysis.ExtensibleCurrent.BigradedForm`) and the coordinate Dolbeault complex
(`PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm`), together with coordinate-free
and coordinate bigraded current operators on `Distribution.CurrentDim`.

## Main declarations

* **Euclidean coordinate `(p, q)`-forms**: `Complex.dzCLM`, `Complex.dbarzCLM`,
  `Complex.bidegreeBasisForm`, `Complex.bidegreeCoord`,
  `Complex.bidegreeProjCLM_bidegreeBasisForm`, `Complex.isPureBidegreeForm_bidegreeBasisForm`,
  `Complex.bidegreeCoord_bidegreeBasisForm`, `Complex.bidegreeProjCLM_eq_sum_bidegreeCoord`,
  `Complex.sum_bidegreeCoord_smul_bidegreeBasisForm`, `Complex.bidegreeCoord_testFormDbarCLM`,
  `Complex.smulBidegreeBasisFormCLM`, `Complex.exists_isPureBidegreeForm_fin_two`,
  `Complex.exists_not_isPureBidegreeForm_fin_two`.
* **Coordinate-free bigraded currents**: `Distribution.currentBidegreeProjCLM`,
  `Distribution.IsCurrentBidim`, `Distribution.sum_currentBidegreeProjCLM`,
  `Distribution.currentDelCLM`, `Distribution.currentDbarCLM`,
  `Distribution.currentDelCLM_add_currentDbarCLM`, `Distribution.currentDelCLM_currentDelCLM`,
  `Distribution.currentDbarCLM_currentDbarCLM`, `Distribution.currentDelCLM_dbar_add_dbar_del`,
  `Distribution.currentConjMap`, `Distribution.IsCurrentBidegree`.
* **Coordinate currents and distributional `∂̄`**: `TestFunction.conjWirtingerDerivCLM`,
  `Distribution.distConjWirtingerDeriv`, `Distribution.currentBidegreeCoordCLM`,
  `Distribution.currentOfBidegreeCoords`,
  `Distribution.isExtensibleCurrent_iff_forall_bidegreeCoord`,
  `Distribution.currentBidegreeCoordCLM_currentDbarCLM`,
  `Distribution.currentDbarCLM_apply_eq_sum_dbar`.
-/

public section

open ComplexConjugate Finset TopologicalSpace
open scoped Distributions

private lemma testFunction_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} (s : Finset ι) (f : ι → 𝓓(Ω, F))
    (z : E) : (∑ i ∈ s, f i : 𝓓(Ω, F)) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f a z + (∑ i ∈ s, f i : 𝓓(Ω, F)) z = _
    rw [ih]

namespace Complex

/-! ### Euclidean Coordinate `1`-Forms and `(p, q)`-Bidegree Basis -/

section EuclideanBidegreeBasis

/-- The holomorphic coordinate `1`-form `dz_i` on `EuclideanSpace ℂ (Fin n)`, as a continuous
`ℝ`-linear functional `EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ`. -/
noncomputable def dzCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
  (EuclideanSpace.proj i).restrictScalars ℝ

theorem dzCLM_def (n : ℕ) (i : Fin n) :
    dzCLM n i = (EuclideanSpace.proj i).restrictScalars ℝ := by rfl

@[simp, grind =]
theorem dzCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    dzCLM n i v = v.ofLp i := by rfl

theorem dzCLM_smul {n : ℕ} (i : Fin n) (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    dzCLM n i (c • v) = c * dzCLM n i v := by simp [dzCLM_apply]

theorem dzCLM_single {n : ℕ} (i j : Fin n) (c : ℂ) :
    dzCLM n i (EuclideanSpace.single j c) = if i = j then c else 0 := by
  simp [dzCLM_apply, PiLp.single_apply]

/-- The antiholomorphic coordinate `1`-form `d\bar{z}_i` on `EuclideanSpace ℂ (Fin n)`, as a
continuous `ℝ`-linear functional `EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ`. -/
noncomputable def dbarzCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj i).restrictScalars ℝ)

theorem dbarzCLM_def (n : ℕ) (i : Fin n) :
    dbarzCLM n i =
      Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj i).restrictScalars ℝ) := by
  rfl

@[simp, grind =]
theorem dbarzCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    dbarzCLM n i v = conj (v.ofLp i) := by rfl

theorem dbarzCLM_smul {n : ℕ} (i : Fin n) (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    dbarzCLM n i (c • v) = conj c * dbarzCLM n i v := by simp [dbarzCLM_apply]

theorem dbarzCLM_single {n : ℕ} (i j : Fin n) (c : ℂ) :
    dbarzCLM n i (EuclideanSpace.single j c) = if i = j then conj c else 0 := by
  simp [dbarzCLM_apply, PiLp.single_apply]; split_ifs <;> simp

private def firstSlots (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun r : Fin (p + q) ↦ r.val < p

private lemma mem_firstSlots {p q : ℕ} {r : Fin (p + q)} :
    r ∈ firstSlots p q ↔ r.val < p := by simp [firstSlots]

private lemma card_firstSlots (p q : ℕ) : (firstSlots p q).card = p := by
  have hmap : (Finset.univ : Finset (Fin p)).map (Fin.castAddEmb q) = firstSlots p q := by
    ext r
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castAddEmb_apply, true_and, mem_firstSlots]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hr ↦ ⟨⟨r.val, hr⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private noncomputable def bidegreeOneForm {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (r : Fin (p + q)) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
  Fin.addCases (motive := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ)
    (fun a ↦ dzCLM n (I a)) (fun b ↦ dbarzCLM n (J b)) r

private lemma bidegreeOneForm_castAdd {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (a : Fin p) : bidegreeOneForm I J (Fin.castAdd q a) = dzCLM n (I a) := by
  simp [bidegreeOneForm]

private lemma bidegreeOneForm_natAdd {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (b : Fin q) : bidegreeOneForm I J (Fin.natAdd p b) = dbarzCLM n (J b) := by
  simp [bidegreeOneForm]

private lemma norm_bidegreeOneForm_le {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (r : Fin (p + q)) (v : EuclideanSpace ℂ (Fin n)) : ‖bidegreeOneForm I J r v‖ ≤ ‖v‖ := by
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
  · simpa [bidegreeOneForm_castAdd, dzCLM_apply] using PiLp.norm_apply_le v (I a)
  · simpa [bidegreeOneForm_natAdd, dbarzCLM_apply] using PiLp.norm_apply_le v (J b)

private lemma bidegreeOneForm_smul {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (r : Fin (p + q)) (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    bidegreeOneForm I J r (c • v) =
      (if r ∈ firstSlots p q then c else star c) * bidegreeOneForm I J r v := by
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
  · have hmem : Fin.castAdd q a ∈ firstSlots p q := mem_firstSlots.mpr a.isLt
    simp [bidegreeOneForm_castAdd, hmem]
  · have hmem : Fin.natAdd p b ∉ firstSlots p q := by rw [mem_firstSlots]; simp
    simp [bidegreeOneForm_natAdd, hmem]

private noncomputable def bidegreeBasisVec {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    Fin (p + q) → EuclideanSpace ℂ (Fin n) :=
  Fin.addCases (fun a ↦ EuclideanSpace.single (I a) (1 : ℂ))
    (fun b ↦ EuclideanSpace.single (J b) (1 : ℂ))

private lemma bidegreeBasisVec_castAdd {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (a : Fin p) : bidegreeBasisVec I J (Fin.castAdd q a) = EuclideanSpace.single (I a) (1 : ℂ) := by
  simp [bidegreeBasisVec]

private lemma bidegreeBasisVec_natAdd {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (b : Fin q) : bidegreeBasisVec I J (Fin.natAdd p b) = EuclideanSpace.single (J b) (1 : ℂ) := by
  simp [bidegreeBasisVec]

/-- The standard Euclidean `(p, q)`-basis alternating form
`dz_{I_0} ∧ ⋯ ∧ dz_{I_{p-1}} ∧ d\bar{z}_{J_0} ∧ ⋯ ∧ d\bar{z}_{J_{q-1}}` on
`EuclideanSpace ℂ (Fin n)`, normalized as the determinant of the `(p + q) × (p + q)` evaluation
matrix. -/
noncomputable def bidegreeBasisForm {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ :=
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] (Fin (p + q) → ℂ) :=
    (ContinuousLinearMap.pi (bidegreeOneForm I J)).toLinearMap
  let M0 : AlternatingMap ℂ (Fin (p + q) → ℂ) ℂ (Fin (p + q)) := Matrix.detRowAlternating
  let A : AlternatingMap ℝ (EuclideanSpace ℂ (Fin n)) ℂ (Fin (p + q)) :=
    { toMultilinearMap := (M0.toMultilinearMap.restrictScalars ℝ).compLinearMap (fun _ ↦ L)
      map_eq_zero_of_eq' := fun v _ _ hv hij ↦
        M0.map_eq_zero_of_eq (fun s ↦ L (v s)) (congrArg L hv) hij }
  A.mkContinuous ((p + q).factorial : ℝ) fun v ↦ by
    change ‖(Matrix.of fun s r ↦ bidegreeOneForm I J r (v s)).det‖ ≤ _
    rw [Matrix.det_apply]
    calc
      ‖∑ σ : Equiv.Perm (Fin (p + q)),
          Equiv.Perm.sign σ • ∏ r : Fin (p + q), bidegreeOneForm I J r (v (σ r))‖
        ≤ ∑ σ : Equiv.Perm (Fin (p + q)),
            ‖Equiv.Perm.sign σ • ∏ r : Fin (p + q), bidegreeOneForm I J r (v (σ r))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin (p + q)), ∏ r : Fin (p + q), ‖v r‖ := by
          gcongr with σ
          rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
          calc
            ∏ r : Fin (p + q), ‖bidegreeOneForm I J r (v (σ r))‖
              ≤ ∏ r : Fin (p + q), ‖v (σ r)‖ := by
                gcongr with r; exact norm_bidegreeOneForm_le I J r (v (σ r))
            _ = ∏ r : Fin (p + q), ‖v r‖ := Fintype.prod_equiv σ _ _ fun _ ↦ rfl
      _ = ((p + q).factorial : ℝ) * ∏ r : Fin (p + q), ‖v r‖ := by simp [Fintype.card_perm]

theorem bidegreeBasisForm_def {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (v : Fin (p + q) → EuclideanSpace ℂ (Fin n)) :
    bidegreeBasisForm I J v =
      (Matrix.of fun s r ↦
        (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ)
          (fun a ↦ dzCLM n (I a)) (fun b ↦ dbarzCLM n (J b)) r) (v s)).det := by rfl

/-- Evaluation of `Complex.bidegreeBasisForm` as an alternating sum over permutations. -/
theorem bidegreeBasisForm_apply_eq_sum {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (v : Fin (p + q) → EuclideanSpace ℂ (Fin n)) :
    bidegreeBasisForm I J v =
      ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℂ) *
        ∏ r : Fin (p + q),
          (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ)
            (fun a ↦ dzCLM n (I a)) (fun b ↦ dbarzCLM n (J b)) r) (v (σ r)) := by
  rw [bidegreeBasisForm_def, Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl

private lemma slotBidegreeProjCLM_bidegreeBasisForm {n p q : ℕ} (S : Finset (Fin (p + q)))
    (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) (v : Fin (p + q) → EuclideanSpace ℂ (Fin n)) :
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) S (bidegreeBasisForm I J) v =
      ∑ σ : Equiv.Perm (Fin (p + q)),
        if (firstSlots p q).map σ.toEmbedding = S then
          (Equiv.Perm.sign σ : ℂ) * ∏ r : Fin (p + q), bidegreeOneForm I J r (v (σ r))
        else 0 := by
  rw [slotBidegreeProjCLM_apply]
  simp_rw [bidegreeBasisForm_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum]
  have hterm :
      (2 : ℂ)⁻¹ ^ (p + q) * ∑ ε : Fin (p + q) → Bool,
          (∏ s : Fin (p + q), if ε s then (if s ∈ S then -Complex.I else Complex.I) else 1) *
            ((Equiv.Perm.sign σ : ℂ) *
              ∏ r : Fin (p + q),
                bidegreeOneForm I J r (if ε (σ r) then Complex.I • v (σ r) else v (σ r))) =
        (Equiv.Perm.sign σ : ℂ) *
          ((2 : ℂ)⁻¹ ^ (p + q) * ∑ ε : Fin (p + q) → Bool,
            ∏ s : Fin (p + q),
              (if ε s then (if s ∈ S then -Complex.I else Complex.I) else 1) *
                bidegreeOneForm I J (σ⁻¹ s) (if ε s then Complex.I • v s else v s)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hprod :
        (∏ r : Fin (p + q),
            bidegreeOneForm I J r (if ε (σ r) then Complex.I • v (σ r) else v (σ r))) =
          ∏ s : Fin (p + q),
            bidegreeOneForm I J (σ⁻¹ s) (if ε s then Complex.I • v s else v s) :=
      Fintype.prod_equiv σ _ _ fun r ↦ by simp
    rw [hprod, Finset.prod_mul_distrib]; ring
  change (2 : ℂ)⁻¹ ^ (p + q) * ∑ ε : Fin (p + q) → Bool,
      (∏ s : Fin (p + q), if ε s then (if s ∈ S then -Complex.I else Complex.I) else 1) *
        ((Equiv.Perm.sign σ : ℂ) *
          ∏ r : Fin (p + q),
            bidegreeOneForm I J r (if ε (σ r) then Complex.I • v (σ r) else v (σ r))) = _
  rw [hterm, ← Fintype.prod_sum (fun (s : Fin (p + q)) (b : Bool) ↦
    (if b then (if s ∈ S then -Complex.I else Complex.I) else 1) *
      bidegreeOneForm I J (σ⁻¹ s) (if b then Complex.I • v s else v s))]
  have hslot : ∀ s : Fin (p + q),
      (∑ b : Bool,
        (if b then (if s ∈ S then -Complex.I else Complex.I) else 1) *
          bidegreeOneForm I J (σ⁻¹ s) (if b then Complex.I • v s else v s)) =
        if (s ∈ S ↔ σ⁻¹ s ∈ firstSlots p q) then
          2 * bidegreeOneForm I J (σ⁻¹ s) (v s)
        else 0 := fun s ↦ by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, bidegreeOneForm_smul]
    by_cases h1 : s ∈ S <;> by_cases h2 : σ⁻¹ s ∈ firstSlots p q
    · simp only [h1, h2, iff_self, ↓reduceIte]
      linear_combination -(bidegreeOneForm I J (σ⁻¹ s) (v s)) * Complex.I_sq
    · simp only [h1, h2, iff_false, not_true_eq_false, ↓reduceIte, Complex.star_def,
        Complex.conj_I]
      linear_combination (bidegreeOneForm I J (σ⁻¹ s) (v s)) * Complex.I_sq
    · simp only [h1, h2, false_iff, not_true_eq_false, ↓reduceIte]
      linear_combination (bidegreeOneForm I J (σ⁻¹ s) (v s)) * Complex.I_sq
    · simp only [h1, h2, iff_self, ↓reduceIte, Complex.star_def, Complex.conj_I]
      linear_combination -(bidegreeOneForm I J (σ⁻¹ s) (v s)) * Complex.I_sq
  simp_rw [hslot]
  by_cases hmap : (firstSlots p q).map σ.toEmbedding = S
  · simp only [hmap, ↓reduceIte]
    have hiff : ∀ s : Fin (p + q), s ∈ S ↔ σ⁻¹ s ∈ firstSlots p q := fun s ↦ by
      rw [← hmap, Finset.mem_map]
      exact ⟨fun ⟨r, hr, hrs⟩ ↦ by simpa [← hrs] using hr, fun h ↦ ⟨σ⁻¹ s, h, by simp⟩⟩
    simp only [hiff, iff_self, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hback : (∏ s : Fin (p + q), bidegreeOneForm I J (σ⁻¹ s) (v s)) =
        ∏ r : Fin (p + q), bidegreeOneForm I J r (v (σ r)) :=
      (Fintype.prod_equiv σ _ _ fun r ↦ by simp).symm
    rw [hback, ← mul_assoc ((2 : ℂ)⁻¹ ^ (p + q)), ← mul_pow, inv_mul_cancel₀ two_ne_zero,
      one_pow, one_mul]
  · simp only [hmap, ↓reduceIte]
    have hex : ∃ s : Fin (p + q), ¬ (s ∈ S ↔ σ⁻¹ s ∈ firstSlots p q) := by
      by_contra hall; push Not at hall
      apply hmap; ext s; rw [Finset.mem_map, hall s]
      exact ⟨fun ⟨r, hr, hrs⟩ ↦ by simpa [← hrs] using hr, fun h ↦ ⟨σ⁻¹ s, h, by simp⟩⟩
    obtain ⟨s₀, hs₀⟩ := hex
    have hz : (if (s₀ ∈ S ↔ σ⁻¹ s₀ ∈ firstSlots p q) then
        2 * bidegreeOneForm I J (σ⁻¹ s₀) (v s₀) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ (hs₀ h).elim
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hz, mul_zero, mul_zero]

/-- `Complex.bidegreeBasisForm I J` is fixed by the `(p, q)`-bidegree projection. -/
@[simp]
theorem bidegreeProjCLM_bidegreeBasisForm {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p q (bidegreeBasisForm I J) =
      bidegreeBasisForm I J := by
  ext v; rw [bidegreeProjCLM_apply_eq_sum_slotBidegreeProjCLM]; simp only [↓reduceIte]
  simp_rw [slotBidegreeProjCLM_bidegreeBasisForm]
  rw [Finset.sum_comm, bidegreeBasisForm_apply_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hmem : (firstSlots p q).map σ.toEmbedding ∈ Finset.univ.powersetCard p :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, card_firstSlots]⟩
  rw [Finset.sum_eq_single ((firstSlots p q).map σ.toEmbedding)]
  · simp [bidegreeOneForm]
  · intro S _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd hmem hnot

/-- Every `Complex.bidegreeBasisForm I J` is pure of bidegree `(p, q)`. -/
theorem isPureBidegreeForm_bidegreeBasisForm {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    IsPureBidegreeForm p q (bidegreeBasisForm I J) :=
  (isPureBidegreeForm_iff p q (bidegreeBasisForm I J)).mpr (bidegreeProjCLM_bidegreeBasisForm I J)

private noncomputable def evalMLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {k : ℕ}
    (v : Fin k → V) : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ r : Fin k, ‖v r‖) fun f ↦ by simpa [mul_comm] using f.le_opNorm v

/-- The `(I, J)`-coordinate functional on `(p + q)`-forms on `EuclideanSpace ℂ (Fin n)`, defined
by evaluating the first-`p`-slots `ℂ`-linear projection on the coordinate basis tuple
`(e_{I_0}, …, e_{I_{p-1}}, e_{J_0}, …, e_{J_{q-1}})`. -/
noncomputable def bidegreeCoord {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    (EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  (evalMLM (bidegreeBasisVec I J)).comp
    (slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q))

theorem bidegreeCoord_def {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    bidegreeCoord I J α =
      slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q)
        (Finset.univ.filter fun r : Fin (p + q) ↦ r.val < p) α
        (Fin.addCases (fun a ↦ EuclideanSpace.single (I a) (1 : ℂ))
          (fun b ↦ EuclideanSpace.single (J b) (1 : ℂ))) := by rfl

@[simp]
theorem bidegreeCoord_bidegreeProjCLM {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    bidegreeCoord I J (bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p q α) =
      bidegreeCoord I J α := by
  change slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q)
      (bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p q α) (bidegreeBasisVec I J) =
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q) α (bidegreeBasisVec I J)
  rw [slotBidegreeProjCLM_bidegreeProjCLM]; simp [card_firstSlots]

theorem bidegreeCoord_bidegreeProjCLM_of_ne {n p q p' q' : ℕ} (I : Fin p ↪o Fin n)
    (J : Fin q ↪o Fin n) (hp : p' ≠ p) (α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    bidegreeCoord I J (bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p' q' α) = 0 := by
  change slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q)
      (bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p' q' α) (bidegreeBasisVec I J) = 0
  rw [slotBidegreeProjCLM_bidegreeProjCLM]; simp [card_firstSlots, Ne.symm hp]

private def blockPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)

private lemma blockPerm_castAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (a : Fin p) : blockPerm σ₁ σ₂ (Fin.castAdd q a) = Fin.castAdd q (σ₁ a) := by simp [blockPerm]

private lemma blockPerm_natAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (b : Fin q) : blockPerm σ₁ σ₂ (Fin.natAdd p b) = Fin.natAdd p (σ₂ b) := by simp [blockPerm]

private lemma blockPerm_sign {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (blockPerm σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  have h : blockPerm σ₁ σ₂ = Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ₁ σ₂) := rfl
  rw [h, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma blockPerm_map_firstSlots {p q : ℕ} (σ₁ : Equiv.Perm (Fin p))
    (σ₂ : Equiv.Perm (Fin q)) :
    (firstSlots p q).map (blockPerm σ₁ σ₂).toEmbedding = firstSlots p q := by
  ext r; simp only [Finset.mem_map, mem_firstSlots, Equiv.coe_toEmbedding]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
  · simp only [Fin.val_castAdd, a.isLt, iff_true]
    exact ⟨Fin.castAdd q (σ₁⁻¹ a), by simp, by simp [blockPerm_castAdd]⟩
  · simp only [Fin.val_natAdd, not_lt.mpr (Nat.le_add_right p b.val), iff_false]
    rintro ⟨s, hs, hEq⟩
    have hlt : (blockPerm σ₁ σ₂ s).val < p := by
      rw [show s = Fin.castAdd q ⟨s.val, hs⟩ from Fin.ext rfl, blockPerm_castAdd]
      exact (σ₁ ⟨s.val, hs⟩).isLt
    rw [hEq] at hlt; simp at hlt

private lemma exists_blockPerm_of_map_firstSlots {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))}
    (hσ : (firstSlots p q).map σ.toEmbedding = firstSlots p q) :
    ∃ σ₁ : Equiv.Perm (Fin p), ∃ σ₂ : Equiv.Perm (Fin q), σ = blockPerm σ₁ σ₂ := by
  have hlt : ∀ a : Fin p, (σ (Fin.castAdd q a)).val < p := fun a ↦ by
    have hmem : σ (Fin.castAdd q a) ∈ (firstSlots p q).map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨Fin.castAdd q a, mem_firstSlots.mpr a.isLt, rfl⟩
    exact mem_firstSlots.mp (hσ ▸ hmem)
  have hge : ∀ b : Fin q, p ≤ (σ (Fin.natAdd p b)).val := fun b ↦ by
    by_contra hlt'
    obtain ⟨s, hs, hEq⟩ := Finset.mem_map.mp (hσ ▸ mem_firstSlots.mpr (not_le.mp hlt'))
    have hsval : s.val < p := mem_firstSlots.mp hs
    rw [σ.injective hEq] at hsval; simp at hsval
  let f₁ : Fin p → Fin p := fun a ↦ ⟨(σ (Fin.castAdd q a)).val, hlt a⟩
  let f₂ : Fin q → Fin q := fun b ↦
    ⟨(σ (Fin.natAdd p b)).val - p, by have := hge b; have := (σ (Fin.natAdd p b)).isLt; omega⟩
  have hf₁ : Function.Injective f₁ := fun a₁ a₂ h ↦
    Fin.castAdd_injective p q (σ.injective (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)))
  have hf₂ : Function.Injective f₂ := fun b₁ b₂ h ↦ by
    have hval : (σ (Fin.natAdd p b₁)).val - p = (σ (Fin.natAdd p b₂)).val - p :=
      congrArg (Fin.val : Fin q → ℕ) h
    have h1 := hge b₁; have h2 := hge b₂
    exact Fin.natAdd_injective q p (σ.injective (Fin.ext (by omega)))
  let σ₁ : Equiv.Perm (Fin p) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁)
  let σ₂ : Equiv.Perm (Fin q) := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂)
  refine ⟨σ₁, σ₂, Equiv.ext fun r ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r⟩
  · exact Fin.ext (by simp [blockPerm_castAdd, σ₁, f₁])
  · exact Fin.ext (by simp [blockPerm_natAdd, σ₂, f₂, Nat.add_sub_of_le (hge b)])

private lemma blockPerm_injective {p q : ℕ} :
    Function.Injective (fun pair : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↦
      blockPerm pair.1 pair.2) := by
  rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h
  refine Prod.ext (Equiv.ext fun a ↦ ?_) (Equiv.ext fun b ↦ ?_)
  · simpa [blockPerm_castAdd] using
      congrArg (fun e : Equiv.Perm (Fin (p + q)) ↦ e (Fin.castAdd q a)) h
  · simpa [blockPerm_natAdd] using
      congrArg (fun e : Equiv.Perm (Fin (p + q)) ↦ e (Fin.natAdd p b)) h

private lemma slotBidegreeProjCLM_firstSlots_bidegreeBasisForm {n p q : ℕ}
    (I' : Fin p ↪o Fin n) (J' : Fin q ↪o Fin n) (v : Fin (p + q) → EuclideanSpace ℂ (Fin n)) :
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q)
        (bidegreeBasisForm I' J') v =
      (∑ σ₁ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ₁ : ℂ) *
        ∏ a : Fin p, dzCLM n (I' a) (v (Fin.castAdd q (σ₁ a)))) *
      (∑ σ₂ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ₂ : ℂ) *
        ∏ b : Fin q, dbarzCLM n (J' b) (v (Fin.natAdd p (σ₂ b)))) := by
  rw [slotBidegreeProjCLM_bidegreeBasisForm, ← Finset.sum_filter,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Finset.sum_nbij (fun pair : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↦
      blockPerm pair.1 pair.2) ?_ ?_ ?_ ?_).symm
  · intro ⟨σ₁, σ₂⟩ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockPerm_map_firstSlots σ₁ σ₂⟩
  · intro _ _ _ _ h; exact blockPerm_injective h
  · intro σ hσ
    obtain ⟨σ₁, σ₂, rfl⟩ := exists_blockPerm_of_map_firstSlots (Finset.mem_filter.mp hσ).2
    exact ⟨(σ₁, σ₂), Finset.mem_univ _, rfl⟩
  · rintro ⟨σ₁, σ₂⟩ _
    rw [blockPerm_sign, Units.val_mul, Int.cast_mul, Fin.prod_univ_add]
    simp only [blockPerm_castAdd, blockPerm_natAdd, bidegreeOneForm_castAdd, bidegreeOneForm_natAdd]
    ring

private lemma orderEmb_eq_of_range_eq {n k : ℕ} {I I' : Fin k ↪o Fin n}
    (h : Set.range I = Set.range I') : I = I' := by
  let s : Finset (Fin n) := Finset.univ.map I.toEmbedding
  have hs : s.card = k := by simp [s]
  have h1 : ∀ i, I i ∈ s := fun i ↦ by simp [s]
  have h2 : ∀ i, I' i ∈ s := fun i ↦ Finset.mem_map.mpr <| by
    obtain ⟨j, hj⟩ := Set.ext_iff.mp h.symm (I' i) |>.mp ⟨i, rfl⟩; exact ⟨j, Finset.mem_univ j, hj⟩
  exact DFunLike.coe_injective
    ((Finset.orderEmbOfFin_unique hs h1 I.strictMono).trans
      (Finset.orderEmbOfFin_unique hs h2 I'.strictMono).symm)

private lemma sum_perm_prod_ite_orderEmb {n k : ℕ} (I I' : Fin k ↪o Fin n) :
    (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
      ∏ a : Fin k, (if I' a = I (σ a) then (1 : ℂ) else 0)) = if I = I' then 1 else 0 := by
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin k, (if I' a = I (σ a) then (1 : ℂ) else 0) =
        if I = I' ∧ σ = 1 then 1 else 0 := fun σ ↦ by
    by_cases hall : ∀ a : Fin k, I' a = I (σ a)
    · have hII' : I = I' := orderEmb_eq_of_range_eq <| by
        ext x; exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ⁻¹ a, by rw [hall]; simpa using ha⟩,
          fun ⟨a, ha⟩ ↦ ⟨σ a, ha ▸ (hall a).symm⟩⟩
      have hσ1 : σ = 1 := Equiv.ext fun a ↦ I.injective (by rw [← hall a, ← hII']; rfl)
      simp [hII', hσ1]
    · push Not at hall; obtain ⟨a₀, ha₀⟩ := hall
      have hzero : ∏ a : Fin k, (if I' a = I (σ a) then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
      have hnot : ¬ (I = I' ∧ σ = 1) := by rintro ⟨rfl, rfl⟩; exact ha₀ rfl
      simp [hzero, hnot]
  simp_rw [hterm]; by_cases hII' : I = I' <;> simp [hII']

/-- Kronecker-delta orthogonality between `Complex.bidegreeCoord` and `Complex.bidegreeBasisForm`.
-/
@[simp]
theorem bidegreeCoord_bidegreeBasisForm {n p q : ℕ} (I I' : Fin p ↪o Fin n)
    (J J' : Fin q ↪o Fin n) :
    bidegreeCoord I J (bidegreeBasisForm I' J') = if I = I' ∧ J = J' then 1 else 0 := by
  change slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q)
      (bidegreeBasisForm I' J') (bidegreeBasisVec I J) = _
  rw [slotBidegreeProjCLM_firstSlots_bidegreeBasisForm]
  have h1 : (∑ σ₁ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ₁ : ℂ) *
      ∏ a : Fin p, dzCLM n (I' a) (bidegreeBasisVec I J (Fin.castAdd q (σ₁ a)))) =
      if I = I' then 1 else 0 := by
    simpa [bidegreeBasisVec_castAdd, dzCLM_single] using sum_perm_prod_ite_orderEmb I I'
  have h2 : (∑ σ₂ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ₂ : ℂ) *
      ∏ b : Fin q, dbarzCLM n (J' b) (bidegreeBasisVec I J (Fin.natAdd p (σ₂ b)))) =
      if J = J' then 1 else 0 := by
    simpa [bidegreeBasisVec_natAdd, dbarzCLM_single] using sum_perm_prod_ite_orderEmb J J'
  rw [h1, h2]; by_cases hI : I = I' <;> by_cases hJ : J = J' <;> simp [hI, hJ]

private lemma slotBidegreeProjCLM_smul_univ {n k : ℕ} (S : Finset (Fin k))
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin k]→L[ℝ] ℂ) (c : Fin k → ℂ)
    (v : Fin k → EuclideanSpace ℂ (Fin n)) :
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) k S α (fun r ↦ c r • v r) =
      (∏ r : Fin k, if r ∈ S then c r else star (c r)) *
        slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) k S α v := by
  suffices h : ∀ (T : Finset (Fin k)),
      slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) k S α
          (fun r ↦ if r ∈ T then c r • v r else v r) =
        (∏ r ∈ T, if r ∈ S then c r else star (c r)) *
          slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) k S α v by simpa using h Finset.univ
  intro T; classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hupd : (fun r ↦ if r ∈ insert a T then c r • v r else v r) =
        Function.update (fun r ↦ if r ∈ T then c r • v r else v r) a (c a • v a) :=
      funext fun r ↦ by rcases eq_or_ne r a with rfl | hra <;> simp [*]
    have hupd2 : Function.update (fun r ↦ if r ∈ T then c r • v r else v r) a (v a) =
        (fun r ↦ if r ∈ T then c r • v r else v r) :=
      funext fun r ↦ by rcases eq_or_ne r a with rfl | hra <;> simp [Function.update, *]
    rw [hupd, slotBidegreeProjCLM_update_smul, hupd2, ih, Finset.prod_insert ha, mul_assoc]

private lemma slotBidegreeProjCLM_expand {n k : ℕ} (S : Finset (Fin k))
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → EuclideanSpace ℂ (Fin n)) :
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) k S α v =
      ∑ φ : Fin k → Fin n,
        (∏ r : Fin k, if r ∈ S then (v r).ofLp (φ r) else conj ((v r).ofLp (φ r))) *
          slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) k S α
            (fun r ↦ EuclideanSpace.single (φ r) (1 : ℂ)) := by
  have hv : v = fun r ↦ ∑ j : Fin n, (v r).ofLp j • EuclideanSpace.single j (1 : ℂ) :=
    funext fun r ↦ by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv]; rw [ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simpa [Complex.star_def] using slotBidegreeProjCLM_smul_univ S α (fun r ↦ (v r).ofLp (φ r))
    (fun r ↦ EuclideanSpace.single (φ r) (1 : ℂ))

private lemma slotBidegreeProjCLM_firstSlots_eq_zero_of_not_inj {n p q : ℕ}
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ)
    {φ₁ : Fin p → Fin n} {φ₂ : Fin q → Fin n}
    (hnot : ¬ (Function.Injective φ₁ ∧ Function.Injective φ₂)) :
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q) α
      (Fin.addCases (fun a ↦ EuclideanSpace.single (φ₁ a) (1 : ℂ))
        (fun b ↦ EuclideanSpace.single (φ₂ b) (1 : ℂ))) = 0 := by
  have eq0 : ∀ {z : ℂ}, z = -z → z = 0 := fun h ↦
    (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
  let v : Fin (p + q) → EuclideanSpace ℂ (Fin n) :=
    Fin.addCases (fun a ↦ EuclideanSpace.single (φ₁ a) (1 : ℂ))
      (fun b ↦ EuclideanSpace.single (φ₂ b) (1 : ℂ))
  have hτ : ∃ τ : Equiv.Perm (Fin (p + q)),
      (firstSlots p q).map τ.toEmbedding = firstSlots p q ∧
      Equiv.Perm.sign τ = -1 ∧ v ∘ τ = v := by
    rw [not_and_or] at hnot; rcases hnot with h1 | h2
    · unfold Function.Injective at h1; push Not at h1; obtain ⟨a₁, a₂, heq, hne⟩ := h1
      refine ⟨blockPerm (Equiv.swap a₁ a₂) 1, blockPerm_map_firstSlots _ _, ?_, ?_⟩
      · rw [blockPerm_sign, Equiv.Perm.sign_swap hne, Equiv.Perm.sign_one, mul_one]
      · funext r; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ by simp [v, blockPerm_natAdd]) r
        simp only [Function.comp_apply, blockPerm_castAdd, v, Fin.addCases_left]
        rcases eq_or_ne a a₁ with rfl | h1'; · simp [heq]
        rcases eq_or_ne a a₂ with rfl | h2'; · simp [heq]
        simp [Equiv.swap_apply_of_ne_of_ne h1' h2']
    · unfold Function.Injective at h2; push Not at h2; obtain ⟨b₁, b₂, heq, hne⟩ := h2
      refine ⟨blockPerm 1 (Equiv.swap b₁ b₂), blockPerm_map_firstSlots _ _, ?_, ?_⟩
      · rw [blockPerm_sign, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hne, one_mul]
      · funext r; refine Fin.addCases (fun a ↦ by simp [v, blockPerm_castAdd]) (fun b ↦ ?_) r
        simp only [Function.comp_apply, blockPerm_natAdd, v, Fin.addCases_right]
        rcases eq_or_ne b b₁ with rfl | h1'; · simp [heq]
        rcases eq_or_ne b b₂ with rfl | h2'; · simp [heq]
        simp [Equiv.swap_apply_of_ne_of_ne h1' h2']
  obtain ⟨τ, hmap, hsign, hcomp⟩ := hτ
  have hperm := slotBidegreeProjCLM_comp_perm (firstSlots p q) α τ v
  rw [hcomp, hmap, hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul] at hperm
  exact eq0 hperm

private lemma exists_orderEmb_perm_of_injective {n k : ℕ} {φ : Fin k → Fin n}
    (hφ : Function.Injective φ) :
    ∃ I : Fin k ↪o Fin n, ∃ σ : Equiv.Perm (Fin k), φ = I ∘ σ := by
  let s : Finset (Fin n) := Finset.univ.image φ
  have hcard : s.card = k := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]
  let I : Fin k ↪o Fin n := s.orderEmbOfFin hcard
  have hmem : ∀ a : Fin k, φ a ∈ Set.range I := fun a ↦ by
    have h1 : φ a ∈ (s : Set (Fin n)) := Finset.mem_image_of_mem φ (Finset.mem_univ a)
    rwa [← Finset.range_orderEmbOfFin s hcard] at h1
  choose f hf using hmem
  have hfinj : Function.Injective f := fun a₁ a₂ h ↦ hφ (by rw [← hf a₁, ← hf a₂, h])
  exact ⟨I, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
    funext fun a ↦ (hf a).symm⟩

private lemma orderEmb_comp_perm_injective {n k : ℕ} :
    Function.Injective (fun pair : (Fin k ↪o Fin n) × Equiv.Perm (Fin k) ↦
      (pair.1 : Fin k → Fin n) ∘ pair.2) := by
  rintro ⟨I₁, σ₁⟩ ⟨I₂, σ₂⟩ h
  have hI : I₁ = I₂ := orderEmb_eq_of_range_eq <| by
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact ⟨σ₂ (σ₁⁻¹ a), by simpa using (congrFun h (σ₁⁻¹ a)).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨σ₁ (σ₂⁻¹ a), by simpa using congrFun h (σ₂⁻¹ a)⟩
  subst hI; exact Prod.ext rfl (Equiv.ext fun a ↦ I₁.injective (congrFun h a))

private lemma slotBidegreeProjCLM_firstSlots_eq_sum {n p q : ℕ}
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ)
    (v : Fin (p + q) → EuclideanSpace ℂ (Fin n)) :
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q) α v =
      slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q)
        (∑ I : Fin p ↪o Fin n, ∑ J : Fin q ↪o Fin n,
          bidegreeCoord I J α • bidegreeBasisForm I J) v := by
  rw [slotBidegreeProjCLM_expand]
  let eSplit : (Fin (p + q) → Fin n) ≃ (Fin p → Fin n) × (Fin q → Fin n) :=
    { toFun := fun φ ↦ (fun a ↦ φ (Fin.castAdd q a), fun b ↦ φ (Fin.natAdd p b))
      invFun := fun pair ↦ Fin.addCases pair.1 pair.2
      left_inv := fun φ ↦ funext fun r ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  let coeff (pair : (Fin p → Fin n) × (Fin q → Fin n)) : ℂ :=
    (∏ a : Fin p, (v (Fin.castAdd q a)).ofLp (pair.1 a)) *
      ∏ b : Fin q, conj ((v (Fin.natAdd p b)).ofLp (pair.2 b))
  let basisEval (pair : (Fin p → Fin n) × (Fin q → Fin n)) : ℂ :=
    slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q) α
      (Fin.addCases (fun a ↦ EuclideanSpace.single (pair.1 a) (1 : ℂ))
        (fun b ↦ EuclideanSpace.single (pair.2 b) (1 : ℂ)))
  rw [Fintype.sum_equiv eSplit _ (fun pair ↦ coeff pair * basisEval pair) fun φ ↦ by
    congr 1
    · rw [Fin.prod_univ_add]; congr 1
      · exact Finset.prod_congr rfl fun a _ ↦ by simp [mem_firstSlots, eSplit]
      · exact Finset.prod_congr rfl fun b _ ↦ by
          have hnot : Fin.natAdd p b ∉ firstSlots p q := by rw [mem_firstSlots]; simp
          simp [hnot, eSplit]
    · congr 1; funext r
      refine Fin.addCases (fun _ ↦ by simp [eSplit]) (fun _ ↦ by simp [eSplit]) r]
  classical
  have hfilter : (∑ pair, coeff pair * basisEval pair) =
      ∑ pair ∈ Finset.univ.filter (fun pair : (Fin p → Fin n) × (Fin q → Fin n) ↦
          Function.Injective pair.1 ∧ Function.Injective pair.2), coeff pair * basisEval pair := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ⟨φ₁, φ₂⟩ _ ↦ ?_
    split_ifs with hinj; · rfl
    · simp [basisEval, slotBidegreeProjCLM_firstSlots_eq_zero_of_not_inj α hinj]
  rw [hfilter]
  have hbij :
      (∑ pair ∈ Finset.univ.filter (fun pair : (Fin p → Fin n) × (Fin q → Fin n) ↦
            Function.Injective pair.1 ∧ Function.Injective pair.2),
          coeff pair * basisEval pair) =
        ∑ idx : ((Fin p ↪o Fin n) × Equiv.Perm (Fin p)) ×
            ((Fin q ↪o Fin n) × Equiv.Perm (Fin q)),
          coeff ((idx.1.1 : Fin p → Fin n) ∘ idx.1.2, (idx.2.1 : Fin q → Fin n) ∘ idx.2.2) *
          ((Equiv.Perm.sign idx.1.2 : ℂ) * (Equiv.Perm.sign idx.2.2 : ℂ) *
            bidegreeCoord idx.1.1 idx.2.1 α) := by
    refine (Finset.sum_nbij (fun idx : ((Fin p ↪o Fin n) × Equiv.Perm (Fin p)) ×
        ((Fin q ↪o Fin n) × Equiv.Perm (Fin q)) ↦
        ((idx.1.1 : Fin p → Fin n) ∘ idx.1.2, (idx.2.1 : Fin q → Fin n) ∘ idx.2.2))
      ?_ ?_ ?_ ?_).symm
    · rintro ⟨⟨I, σ₁⟩, ⟨J, σ₂⟩⟩ _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, I.injective.comp σ₁.injective, J.injective.comp σ₂.injective⟩
    · rintro _ _ _ _ h
      exact Prod.ext (orderEmb_comp_perm_injective (congrArg Prod.fst h))
        (orderEmb_comp_perm_injective (congrArg Prod.snd h))
    · rintro ⟨φ₁, φ₂⟩ hmem
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
      obtain ⟨I, σ₁, rfl⟩ := exists_orderEmb_perm_of_injective h1
      obtain ⟨J, σ₂, rfl⟩ := exists_orderEmb_perm_of_injective h2
      exact ⟨((I, σ₁), (J, σ₂)), Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨I, σ₁⟩, ⟨J, σ₂⟩⟩ _
      have hvec : Fin.addCases (fun a ↦ EuclideanSpace.single ((I ∘ σ₁) a) (1 : ℂ))
          (fun b ↦ EuclideanSpace.single ((J ∘ σ₂) b) (1 : ℂ)) =
          bidegreeBasisVec I J ∘ blockPerm σ₁ σ₂ := funext fun r ↦
        Fin.addCases (fun _ ↦ by simp [bidegreeBasisVec_castAdd, blockPerm_castAdd])
          (fun _ ↦ by simp [bidegreeBasisVec_natAdd, blockPerm_natAdd]) r
      dsimp only [basisEval]; rw [hvec, slotBidegreeProjCLM_comp_perm, blockPerm_map_firstSlots,
        blockPerm_sign, Units.val_mul, Int.cast_mul]; rfl
  rw [hbij, map_sum, sum_apply]
  simp_rw [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
    slotBidegreeProjCLM_firstSlots_bidegreeBasisForm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin p))) _ _ fun σ₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin q))) _ _ fun σ₂ ↦ ?_
  have hp1 : (∏ a : Fin p, (v (Fin.castAdd q a)).ofLp (I (σ₁ a))) =
      ∏ a : Fin p, dzCLM n (I a) (v (Fin.castAdd q (σ₁⁻¹ a))) :=
    Fintype.prod_equiv σ₁ _ _ fun a ↦ by simp [dzCLM_apply]
  have hp2 : (∏ b : Fin q, conj ((v (Fin.natAdd p b)).ofLp (J (σ₂ b)))) =
      ∏ b : Fin q, dbarzCLM n (J b) (v (Fin.natAdd p (σ₂⁻¹ b))) :=
    Fintype.prod_equiv σ₂ _ _ fun b ↦ by simp [dbarzCLM_apply]
  simp only [coeff, Function.comp_apply, Equiv.inv_apply, Equiv.Perm.sign_inv, hp1, hp2]; ring

private lemma exists_perm_map_firstSlots {p q : ℕ} {S : Finset (Fin (p + q))} (hS : S.card = p) :
    ∃ σ : Equiv.Perm (Fin (p + q)), (firstSlots p q).map σ.toEmbedding = S := by
  have hcard1 : (firstSlots p q).card = S.card := by rw [card_firstSlots, hS]
  let e1 : {x // x ∈ firstSlots p q} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simpa using hcard1)
  let e2 : {x // x ∉ firstSlots p q} ≃ {x // x ∉ S} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard1])
  let σ : Equiv.Perm (Fin (p + q)) := (Equiv.sumCompl (· ∈ firstSlots p q)).symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨σ, ?_⟩; ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]; constructor
  · rintro ⟨x, hx, rfl⟩
    have hinv : (Equiv.sumCompl (· ∈ firstSlots p q)).symm x = Sum.inl ⟨x, hx⟩ :=
      (Equiv.sumCompl (· ∈ firstSlots p q)).injective (by simp)
    rw [show σ x = (e1 ⟨x, hx⟩).1 by simp [σ, hinv]]; exact (e1 ⟨x, hx⟩).2
  · intro hy; refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    have hinv : (Equiv.sumCompl (· ∈ firstSlots p q)).symm (e1.symm ⟨y, hy⟩).1 =
        Sum.inl (e1.symm ⟨y, hy⟩) := (Equiv.sumCompl (· ∈ firstSlots p q)).injective (by simp)
    simp [σ, hinv]

/-- Coordinate expansion of the `(p, q)`-bidegree projection of any `(p + q)`-form on
`EuclideanSpace ℂ (Fin n)`. -/
theorem bidegreeProjCLM_eq_sum_bidegreeCoord {n p q : ℕ}
    (α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p q α =
      ∑ I : Fin p ↪o Fin n, ∑ J : Fin q ↪o Fin n,
        bidegreeCoord I J α • bidegreeBasisForm I J := by
  let β : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ :=
    ∑ I : Fin p ↪o Fin n, ∑ J : Fin q ↪o Fin n, bidegreeCoord I J α • bidegreeBasisForm I J
  have hβ_pure : bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p q β = β := by
    simp only [β, map_sum, map_smul, bidegreeProjCLM_bidegreeBasisForm]
  change bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) p q α = β
  rw [← hβ_pure]; ext v
  rw [bidegreeProjCLM_apply_eq_sum_slotBidegreeProjCLM,
    bidegreeProjCLM_apply_eq_sum_slotBidegreeProjCLM]
  simp only [↓reduceIte]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨σ, hσ⟩ := exists_perm_map_firstSlots (Finset.mem_powersetCard.mp hS).2
  have h1 := slotBidegreeProjCLM_comp_perm (firstSlots p q) α σ v
  have h2 := slotBidegreeProjCLM_comp_perm (firstSlots p q) β σ v
  rw [hσ] at h1 h2
  have hsign : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact mul_left_cancel₀ hsign (by rw [← h1, ← h2]; exact slotBidegreeProjCLM_firstSlots_eq_sum α _)

/-- Every pure `(p, q)`-form on `EuclideanSpace ℂ (Fin n)` expands uniquely in the Euclidean
bidegree basis `Complex.bidegreeBasisForm`. -/
theorem sum_bidegreeCoord_smul_bidegreeBasisForm {n p q : ℕ}
    {α : EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ} (hα : IsPureBidegreeForm p q α) :
    ∑ I : Fin p ↪o Fin n, ∑ J : Fin q ↪o Fin n,
      bidegreeCoord I J α • bidegreeBasisForm I J = α := by
  rw [← bidegreeProjCLM_eq_sum_bidegreeCoord, (isPureBidegreeForm_iff p q α).mp hα]

private lemma filter_succAbove_castAdd_card_ne {p q : ℕ} (a : Fin p) :
    (Finset.univ.filter fun r : Fin (p + q) ↦
        (Fin.castAdd (q + 1) a).succAbove r ∈ firstSlots p (q + 1)).card ≠ p := by
  have hmap : (Finset.univ.filter fun r : Fin (p + q) ↦
      (Fin.castAdd (q + 1) a).succAbove r ∈ firstSlots p (q + 1)).map
      (Fin.succAboveEmb (Fin.castAdd (q + 1) a)) =
      (firstSlots p (q + 1)).erase (Fin.castAdd (q + 1) a) := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply, Finset.mem_erase]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ ⟨Fin.succAbove_ne _ r, hr⟩,
      fun ⟨hne, hx⟩ ↦ let ⟨r, hr⟩ := Fin.exists_succAbove_eq hne; ⟨r, hr ▸ hx, hr⟩⟩
  rw [← Finset.card_map (Fin.succAboveEmb (Fin.castAdd (q + 1) a)), hmap,
    Finset.card_erase_of_mem (mem_firstSlots.mpr a.isLt), card_firstSlots]
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt; omega

private lemma filter_succAbove_natAdd {p q : ℕ} (s : Fin (q + 1)) :
    (Finset.univ.filter fun r : Fin (p + q) ↦
        (Fin.natAdd p s).succAbove r ∈ firstSlots p (q + 1)) = firstSlots p q := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_firstSlots]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
  · have hlt : (Fin.castAdd q a).castSucc < Fin.natAdd p s := by simp [Fin.lt_def]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [a.isLt]
  · by_cases hlt : (Fin.natAdd p b).castSucc < Fin.natAdd p s
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
      simp only [Fin.val_succ, Fin.val_natAdd]; omega

private lemma bidegreeBasisVec_comp_succAbove_natAdd {n p q : ℕ}
    (I : Fin p ↪o Fin n) (K : Fin (q + 1) ↪o Fin n) (s : Fin (q + 1)) :
    bidegreeBasisVec I K ∘ (Fin.natAdd p s).succAbove =
      bidegreeBasisVec I (removeOrderEmb K s) := by
  funext r; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
  · have hlt : (Fin.castAdd q a).castSucc < Fin.natAdd p s := by simp [Fin.lt_def]; omega
    have hcast : (Fin.natAdd p s).succAbove (Fin.castAdd q a) = Fin.castAdd (q + 1) a := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact Fin.ext rfl
    simp [Function.comp_apply, hcast, bidegreeBasisVec_castAdd]
  · have hnat : (Fin.natAdd p s).succAbove (Fin.natAdd p b) = Fin.natAdd p (s.succAbove b) := by
      by_cases hlt : b.castSucc < s
      · have hlt' : (Fin.natAdd p b).castSucc < Fin.natAdd p s := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd] at hlt ⊢; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
        exact Fin.ext rfl
      · have hle : s ≤ b.castSucc := not_lt.mp hlt
        have hle' : Fin.natAdd p s ≤ (Fin.natAdd p b).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_natAdd] at hle ⊢; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
        exact Fin.ext (by simp; omega)
    simp [Function.comp_apply, hnat, bidegreeBasisVec_natAdd, removeOrderEmb_apply]

/-- **Coordinate formula for `testFormDbarCLM`**: for any test `(p + q)`-form `ω` on an open set
`Ω ⊆ ℂ^n`, the `(I, K)`-coordinate of `∂̄ ω` at `z` equals `(-1)^p` times the coordinate Dolbeault
`dbar` of the `(p, q)`-coefficient family `J ↦ bidegreeCoord I J (ω ·)`. -/
theorem bidegreeCoord_testFormDbarCLM {n p q : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    (ω : 𝓓(Ω, EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ))
    (I : Fin p ↪o Fin n) (K : Fin (q + 1) ↪o Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    bidegreeCoord I K (testFormDbarCLM Ω (p + q) ω z) =
      (-1 : ℂ) ^ p * dbar (fun J w ↦ bidegreeCoord I J (ω w)) K z := by
  let ωpq : 𝓓(Ω, EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
    testFormBidegreeProjCLM Ω (p + q) p q ω
  have hstep1 : bidegreeCoord I K (testFormDbarCLM Ω (p + q) ω z) =
      bidegreeCoord I K (extDeriv (ωpq : EuclideanSpace ℂ (Fin n) → _) z) := by
    have heval : testFormDbarCLM Ω (p + q) ω z = ∑ r ∈ Finset.range (p + q + 1),
        bidegreeProjCLM (EuclideanSpace ℂ (Fin n)) ((p + q) + 1) r (p + q - r + 1)
          (TestFunction.extDerivCLM (testFormBidegreeProjCLM Ω (p + q) r (p + q - r) ω) z) := by
      rw [testFormDbarCLM_def, FunLike.coe_sum, Finset.sum_apply, testFunction_sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp
    rw [heval, map_sum, Finset.sum_eq_single p]
    · rw [show p + q - p = q by omega, TestFunction.extDerivCLM_apply]
      exact bidegreeCoord_bidegreeProjCLM I K (extDeriv (ωpq : EuclideanSpace ℂ (Fin n) → _) z)
    · intro r _ hrp; exact bidegreeCoord_bidegreeProjCLM_of_ne I K hrp _
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hstep1]
  have halt := slotBidegreeProjCLM_alternatizeUncurryFin (k := p + q) (firstSlots p (q + 1))
    (fderiv ℝ (ωpq : EuclideanSpace ℂ (Fin n) → _) z) (@bidegreeBasisVec n p (q + 1) I K)
  change slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) ((p + q) + 1) (firstSlots p (q + 1))
      (ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (ωpq : EuclideanSpace ℂ (Fin n) → _) z)) (@bidegreeBasisVec n p (q + 1) I K) = _
  have hsum_split : ∀ F : Fin (p + (q + 1)) → ℂ, (∑ i : Fin ((p + q) + 1), F i) =
      (∑ a : Fin p, F (Fin.castAdd (q + 1) a)) + ∑ s : Fin (q + 1), F (Fin.natAdd p s) :=
    fun F ↦ Fin.sum_univ_add F
  rw [halt, hsum_split]
  have hL_pure : ∀ u : EuclideanSpace ℂ (Fin n),
      IsPureBidegreeForm p q (fderiv ℝ (ωpq : EuclideanSpace ℂ (Fin n) → _) z u) :=
    isPureBidegreeForm_fderiv (ω := (ωpq : EuclideanSpace ℂ (Fin n) → _))
      (fun y ↦ by rw [show ωpq y = bidegreeProjCLM _ (p + q) p q (ω y) by simp [ωpq]];
                  exact isPureBidegreeForm_bidegreeProjCLM p q (ω y))
      (ωpq.contDiff.differentiable (by simp) z)
  have hfirst_zero :
      (∑ a : Fin p, (-1 : ℂ) ^ ((Fin.castAdd (q + 1) a : Fin (p + (q + 1))) : ℕ) *
        ((2 : ℂ)⁻¹ *
          ((if Fin.castAdd (q + 1) a ∈ firstSlots p (q + 1) then -Complex.I else Complex.I) *
              slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q)
                (Finset.univ.filter fun r ↦
                  (Fin.castAdd (q + 1) a).succAbove r ∈ firstSlots p (q + 1))
                (fderiv ℝ (ωpq : EuclideanSpace ℂ (Fin n) → _) z
                  (Complex.I • bidegreeBasisVec I K (Fin.castAdd (q + 1) a)))
                (bidegreeBasisVec I K ∘ (Fin.castAdd (q + 1) a).succAbove) +
            slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q)
              (Finset.univ.filter fun r ↦
                (Fin.castAdd (q + 1) a).succAbove r ∈ firstSlots p (q + 1))
              (fderiv ℝ (ωpq : EuclideanSpace ℂ (Fin n) → _) z
                (bidegreeBasisVec I K (Fin.castAdd (q + 1) a)))
              (bidegreeBasisVec I K ∘ (Fin.castAdd (q + 1) a).succAbove)))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [(hL_pure _).slotBidegreeProjCLM_eq_zero _ (filter_succAbove_castAdd_card_ne a),
        (hL_pure _).slotBidegreeProjCLM_eq_zero _ (filter_succAbove_castAdd_card_ne a)]; simp
  rw [hfirst_zero, zero_add, dbar_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hnot : Fin.natAdd p s ∉ firstSlots p (q + 1) := by simp [mem_firstSlots]
  have hfderiv : ∀ u : EuclideanSpace ℂ (Fin n),
      slotBidegreeProjCLM (EuclideanSpace ℂ (Fin n)) (p + q) (firstSlots p q)
          (fderiv ℝ (ωpq : EuclideanSpace ℂ (Fin n) → _) z u)
          (bidegreeBasisVec I (removeOrderEmb K s)) =
        fderiv ℝ (fun w ↦ bidegreeCoord I (removeOrderEmb K s) (ω w)) z u := fun u ↦ by
    let L := (bidegreeCoord I (removeOrderEmb K s)).restrictScalars ℝ
    have hcomp : (L : _ → ℂ) ∘ (ωpq : EuclideanSpace ℂ (Fin n) → _) =
        fun w ↦ bidegreeCoord I (removeOrderEmb K s) (ω w) :=
      funext fun w ↦ by simp [Function.comp_apply, L, ωpq]
    have hfd := congrArg (fun M : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ ↦ M u)
      ((L.hasFDerivAt.comp z (ωpq.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv)
    rw [hcomp] at hfd; exact hfd.symm
  rw [bidegreeBasisVec_comp_succAbove_natAdd]
  simp only [hnot, ↓reduceIte, filter_succAbove_natAdd, bidegreeBasisVec_natAdd, hfderiv,
    Fin.val_natAdd, pow_add, dbarCoord_def, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]; ring

/-- Scalar multiplication by `Complex.bidegreeBasisForm I J`, as a continuous `ℂ`-linear map
`ℂ →L[ℂ] (EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ)`. -/
noncomputable def smulBidegreeBasisFormCLM {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    ℂ →L[ℂ] (EuclideanSpace ℂ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
  ContinuousLinearMap.toSpanSingleton ℂ (bidegreeBasisForm I J)

theorem smulBidegreeBasisFormCLM_def {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    smulBidegreeBasisFormCLM I J =
      ContinuousLinearMap.toSpanSingleton ℂ (bidegreeBasisForm I J) := by rfl

@[simp, grind =]
theorem smulBidegreeBasisFormCLM_apply {n p q : ℕ} (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n)
    (c : ℂ) : smulBidegreeBasisFormCLM I J c = c • bidegreeBasisForm I J := by rfl

/-- Positive non-vacuity witness on `ℂ²`: there exists a nonzero pure `(1, 1)`-form on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isPureBidegreeForm_fin_two :
    ∃ α : EuclideanSpace ℂ (Fin 2) [⋀^Fin 2]→L[ℝ] ℂ, α ≠ 0 ∧ IsPureBidegreeForm 1 1 α := by
  let I : Fin 1 ↪o Fin 2 := singleOrderEmb (0 : Fin 2)
  let J : Fin 1 ↪o Fin 2 := singleOrderEmb (1 : Fin 2)
  refine ⟨bidegreeBasisForm I J, fun h0 ↦ ?_, isPureBidegreeForm_bidegreeBasisForm I J⟩
  have h1 : bidegreeCoord I J (bidegreeBasisForm I J) = 0 := by rw [h0, map_zero]
  rw [bidegreeCoord_bidegreeBasisForm] at h1; simp at h1

/-- Negative non-vacuity witness on `ℂ²`: there exists a `2`-form on `EuclideanSpace ℂ (Fin 2)`
that is not pure of bidegree `(1, 1)`. -/
theorem exists_not_isPureBidegreeForm_fin_two :
    ∃ α : EuclideanSpace ℂ (Fin 2) [⋀^Fin 2]→L[ℝ] ℂ, ¬ IsPureBidegreeForm 1 1 α := by
  let I : Fin 2 ↪o Fin 2 := pairOrderEmb (by decide : (0 : Fin 2) < 1)
  let J : Fin 0 ↪o Fin 2 := emptyOrderEmb 2
  refine ⟨bidegreeBasisForm I J, fun h11 ↦ ?_⟩
  have h20 : IsPureBidegreeForm 2 0 (bidegreeBasisForm I J) :=
    isPureBidegreeForm_bidegreeBasisForm I J
  have hzero : bidegreeBasisForm I J = 0 := by
    rw [← (isPureBidegreeForm_iff 1 1 (bidegreeBasisForm I J)).mp h11,
      h20.bidegreeProjCLM_eq_zero_of_ne (Or.inl (by decide))]
  have h1 : bidegreeCoord I J (bidegreeBasisForm I J) = 0 := by rw [hzero, map_zero]
  rw [bidegreeCoord_bidegreeBasisForm] at h1; simp at h1

end EuclideanBidegreeBasis
end Complex

/-! ### Test-Function Conjugate Wirtinger Derivative -/

namespace TestFunction
section ConjWirtinger

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Ω Ω' : Opens V}

private noncomputable def conjWirtingerDerivRealCLM (Ω : Opens V) (v : V) :
    𝓓(Ω, ℂ) →L[ℝ] 𝓓(Ω, ℂ) :=
  (2 : ℝ)⁻¹ • (lineDerivCLM ℝ v +
    (postcompCLM ((ContinuousLinearMap.mul ℂ ℂ Complex.I).restrictScalars ℝ)).comp
      (lineDerivCLM ℝ (Complex.I • v)))

private lemma conjWirtingerDerivRealCLM_apply (Ω : Opens V) (v : V) (φ : 𝓓(Ω, ℂ)) (z : V) :
    conjWirtingerDerivRealCLM Ω v φ z = TauCeti.conjWirtingerDeriv (φ : V → ℂ) z v := by
  dsimp only [conjWirtingerDerivRealCLM]
  change (2 : ℝ)⁻¹ • ((lineDerivCLM ℝ v φ : 𝓓(Ω, ℂ)) z +
    Complex.I * (lineDerivCLM ℝ (Complex.I • v) φ : 𝓓(Ω, ℂ)) z) = _
  rw [lineDerivCLM_apply_of_le le_top, lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv,
    (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv,
    TauCeti.conjWirtingerDeriv_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [smul_eq_mul]

/-- The complex-linear **conjugate Wirtinger derivative** `∂̄_v` on complex test functions
`𝓓(Ω, ℂ)` in direction `v : V`, acting pointwise as `TauCeti.conjWirtingerDeriv φ z v`. -/
noncomputable def conjWirtingerDerivCLM (Ω : Opens V) (v : V) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) where
  toFun := conjWirtingerDerivRealCLM Ω v
  map_add' := map_add (conjWirtingerDerivRealCLM Ω v)
  map_smul' c φ := by
    ext z : 1
    change conjWirtingerDerivRealCLM Ω v (c • φ) z = c * conjWirtingerDerivRealCLM Ω v φ z
    rw [conjWirtingerDerivRealCLM_apply, conjWirtingerDerivRealCLM_apply]
    have hsmul : ((c • φ : 𝓓(Ω, ℂ)) : V → ℂ) = c • (φ : V → ℂ) := rfl
    rw [hsmul, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul]
  cont := (conjWirtingerDerivRealCLM Ω v).continuous

theorem conjWirtingerDerivCLM_def (Ω : Opens V) (v : V) (φ : 𝓓(Ω, ℂ)) (z : V) :
    conjWirtingerDerivCLM Ω v φ z = TauCeti.conjWirtingerDeriv (φ : V → ℂ) z v := by
  exact conjWirtingerDerivRealCLM_apply Ω v φ z

@[simp, grind =]
theorem conjWirtingerDerivCLM_apply (Ω : Opens V) (v : V) (φ : 𝓓(Ω, ℂ)) (z : V) :
    conjWirtingerDerivCLM Ω v φ z = TauCeti.conjWirtingerDeriv (φ : V → ℂ) z v := by
  exact conjWirtingerDerivRealCLM_apply Ω v φ z

@[simp]
theorem conjWirtingerDerivCLM_monoCLMℂ (v : V) (φ : 𝓓(Ω', ℂ)) :
    conjWirtingerDerivCLM Ω v (monoCLMℂ φ : 𝓓(Ω, ℂ)) =
      monoCLMℂ (conjWirtingerDerivCLM Ω' v φ) := by
  by_cases h : Ω' ≤ Ω
  · ext z : 1; rw [conjWirtingerDerivCLM_apply, monoCLMℂ_apply h, conjWirtingerDerivCLM_apply]
    rw [show ((monoCLMℂ φ : 𝓓(Ω, ℂ)) : V → ℂ) = (φ : V → ℂ) from
      funext fun x ↦ monoCLMℂ_apply h φ x]
  · simp [monoCLMℂ_eq_zero h]

end ConjWirtinger
end TestFunction

/-! ### Coordinate-Free Bigraded Currents and Dolbeault Current Operators -/

namespace Distribution
section BigradedCurrents

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Ω Ω' : Opens V} {r : ℕ}

private noncomputable def testFormBidegreeProjCLMℂ (Ω : Opens V) (k a b : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) :=
  { toFun := Complex.testFormBidegreeProjCLM Ω k a b, map_add' := map_add _
    map_smul' := Complex.testFormBidegreeProjCLM_smul_complex a b
    cont := (Complex.testFormBidegreeProjCLM Ω k a b).continuous }

private noncomputable def testFormDelCLMℂ (Ω : Opens V) (k : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  { toFun := Complex.testFormDelCLM Ω k, map_add' := map_add _
    map_smul' := Complex.testFormDelCLM_smul_complex
    cont := (Complex.testFormDelCLM Ω k).continuous }

private noncomputable def testFormDbarCLMℂ (Ω : Opens V) (k : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  { toFun := Complex.testFormDbarCLM Ω k, map_add' := map_add _
    map_smul' := Complex.testFormDbarCLM_smul_complex
    cont := (Complex.testFormDbarCLM Ω k).continuous }

/-- Projection of a complex `r`-current on `Ω` onto bidimension `(a, b)`, defined by
precomposing with `Complex.testFormBidegreeProjCLM Ω r a b`. -/
noncomputable def currentBidegreeProjCLM (Ω : Opens V) (r a b : ℕ) :
    CurrentDim Ω r →L[ℂ] CurrentDim Ω r := (testFormBidegreeProjCLMℂ Ω r a b).precomp ℂ

theorem currentBidegreeProjCLM_def (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r)
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) :
    currentBidegreeProjCLM Ω r a b T ω = T (Complex.testFormBidegreeProjCLM Ω r a b ω) := by rfl

@[simp, grind =]
theorem currentBidegreeProjCLM_apply (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r)
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) :
    currentBidegreeProjCLM Ω r a b T ω = T (Complex.testFormBidegreeProjCLM Ω r a b ω) := by rfl

@[simp]
theorem currentBidegreeProjCLM_eq_zero_of_add_ne (Ω : Opens V) {r a b : ℕ} (hab : a + b ≠ r) :
    currentBidegreeProjCLM Ω r a b = 0 := by
  ext T ω; simp [Complex.testFormBidegreeProjCLM_eq_zero_of_add_ne Ω hab]

@[simp]
theorem currentBidegreeProjCLM_currentBidegreeProjCLM (Ω : Opens V) {r : ℕ} (a' b' a b : ℕ)
    (T : CurrentDim Ω r) :
    currentBidegreeProjCLM Ω r a' b' (currentBidegreeProjCLM Ω r a b T) =
      if a' = a ∧ b' = b then currentBidegreeProjCLM Ω r a b T else 0 := by
  ext ω; simp only [currentBidegreeProjCLM_apply,
    Complex.testFormBidegreeProjCLM_testFormBidegreeProjCLM]
  by_cases h : a' = a ∧ b' = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h, show ¬ (a = a' ∧ b = b') from fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩]

theorem currentBidegreeProjCLM_idem (Ω : Opens V) {r : ℕ} (a b : ℕ) (T : CurrentDim Ω r) :
    currentBidegreeProjCLM Ω r a b (currentBidegreeProjCLM Ω r a b T) =
      currentBidegreeProjCLM Ω r a b T := by simp

/-- Every `r`-current decomposes as the sum of its `(a, r - a)`-bidimension projections. -/
theorem sum_currentBidegreeProjCLM (Ω : Opens V) {r : ℕ} (T : CurrentDim Ω r) :
    ∑ a ∈ Finset.range (r + 1), currentBidegreeProjCLM Ω r a (r - a) T = T := by
  ext ω; rw [FunLike.coe_sum, Finset.sum_apply]; simp only [currentBidegreeProjCLM_apply]
  rw [← map_sum, Complex.sum_testFormBidegreeProjCLM]

@[simp]
theorem currentRestrictCLM_currentBidegreeProjCLM (a b : ℕ) (T : CurrentDim Ω r) :
    (currentRestrictCLM (currentBidegreeProjCLM Ω r a b T) : CurrentDim Ω' r) =
      currentBidegreeProjCLM Ω' r a b (currentRestrictCLM T : CurrentDim Ω' r) := by
  ext ω; simp only [currentRestrictCLM_apply, currentBidegreeProjCLM_apply,
    TestFunction.monoCLMℂ_def]
  exact congrArg T (Complex.testFormBidegreeProjCLM_monoCLM a b ω)

/-- Bidimension projection preserves extensibility of currents. -/
theorem IsExtensibleCurrent.currentBidegreeProjCLM {T : CurrentDim Ω r}
    (h : IsExtensibleCurrent T) (a b : ℕ) :
    IsExtensibleCurrent (Distribution.currentBidegreeProjCLM Ω r a b T) := by
  obtain ⟨T', rfl⟩ := (isExtensibleCurrent_iff T).mp h
  exact (isExtensibleCurrent_iff _).mpr ⟨Distribution.currentBidegreeProjCLM ⊤ r a b T',
    currentRestrictCLM_currentBidegreeProjCLM a b T'⟩

/-- A complex `r`-current `T` on `Ω` has **pure bidimension `(a, b)`** if it is fixed by
`currentBidegreeProjCLM Ω r a b`. -/
def IsCurrentBidim (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r) : Prop :=
  currentBidegreeProjCLM Ω r a b T = T

theorem isCurrentBidim_def (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r) :
    IsCurrentBidim Ω r a b T = (currentBidegreeProjCLM Ω r a b T = T) := by rfl

@[simp, grind =]
theorem isCurrentBidim_iff (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r) :
    IsCurrentBidim Ω r a b T ↔ currentBidegreeProjCLM Ω r a b T = T := by rfl

theorem isCurrentBidim_zero (Ω : Opens V) (r a b : ℕ) :
    IsCurrentBidim Ω r a b (0 : CurrentDim Ω r) := by simp [isCurrentBidim_iff]

theorem isCurrentBidim_currentBidegreeProjCLM (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r) :
    IsCurrentBidim Ω r a b (currentBidegreeProjCLM Ω r a b T) := by simp [isCurrentBidim_iff]

/-- The Dolbeault **`∂`-operator on complex currents**, defined by
`(∂T)(ω) = (-1)^{dim_ℝ V - r} T(∂ω)` so that `∂ + ∂̄ = d` on `CurrentDim Ω (r + 1)`. -/
noncomputable def currentDelCLM (Ω : Opens V) (r : ℕ) : CurrentDim Ω (r + 1) →L[ℂ] CurrentDim Ω r :=
  ((-1 : ℂ) ^ (Module.finrank ℝ V - r)) • (testFormDelCLMℂ Ω r).precomp ℂ

theorem currentDelCLM_def (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1))
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) : currentDelCLM Ω r T ω =
      (-1 : ℂ) ^ (Module.finrank ℝ V - r) * T (Complex.testFormDelCLM Ω r ω) := by rfl

@[simp, grind =]
theorem currentDelCLM_apply (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1))
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) : currentDelCLM Ω r T ω =
      (-1 : ℂ) ^ (Module.finrank ℝ V - r) * T (Complex.testFormDelCLM Ω r ω) := by rfl

/-- The Dolbeault **`∂̄`-operator on complex currents**, defined by
`(∂̄T)(ω) = (-1)^{dim_ℝ V - r} T(∂̄ω)` so that `∂ + ∂̄ = d` on `CurrentDim Ω (r + 1)`. -/
noncomputable def currentDbarCLM (Ω : Opens V) (r : ℕ) :
    CurrentDim Ω (r + 1) →L[ℂ] CurrentDim Ω r :=
  ((-1 : ℂ) ^ (Module.finrank ℝ V - r)) • (testFormDbarCLMℂ Ω r).precomp ℂ

theorem currentDbarCLM_def (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1))
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) : currentDbarCLM Ω r T ω =
      (-1 : ℂ) ^ (Module.finrank ℝ V - r) * T (Complex.testFormDbarCLM Ω r ω) := by rfl

@[simp, grind =]
theorem currentDbarCLM_apply (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1))
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) : currentDbarCLM Ω r T ω =
      (-1 : ℂ) ^ (Module.finrank ℝ V - r) * T (Complex.testFormDbarCLM Ω r ω) := by rfl

/-- **Dolbeault–de Rham splitting `∂T + ∂̄T = dT`** on complex currents. -/
theorem currentDelCLM_add_currentDbarCLM (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1)) :
    currentDelCLM Ω r T + currentDbarCLM Ω r T = currentExtDerivCLM Ω r T := by
  ext ω; simp only [add_apply, currentDelCLM_apply, currentDbarCLM_apply, currentExtDerivCLM_apply,
    TestFunction.extDerivCLMℂ_def, ← mul_add, ← map_add, Complex.testFormDelCLM_add_testFormDbarCLM]

/-- **Dolbeault identity `∂² = 0`** on complex currents. -/
@[simp]
theorem currentDelCLM_currentDelCLM (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 2)) :
    currentDelCLM Ω r (currentDelCLM Ω (r + 1) T) = 0 := by ext ω; simp

/-- **Dolbeault identity `∂̄² = 0`** on complex currents. -/
@[simp]
theorem currentDbarCLM_currentDbarCLM (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 2)) :
    currentDbarCLM Ω r (currentDbarCLM Ω (r + 1) T) = 0 := by ext ω; simp

/-- **Dolbeault anticommutation `∂ ∂̄ + ∂̄ ∂ = 0`** on complex currents. -/
theorem currentDelCLM_dbar_add_dbar_del (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 2)) :
    currentDelCLM Ω r (currentDbarCLM Ω (r + 1) T) +
      currentDbarCLM Ω r (currentDelCLM Ω (r + 1) T) = 0 := by
  ext ω; simp only [add_apply, currentDelCLM_apply, currentDbarCLM_apply, zero_apply]
  have h0 := congrArg T (Complex.testFormDelCLM_dbar_add_dbar_del ω)
  rw [map_add, map_zero] at h0
  linear_combination
    ((-1 : ℂ) ^ (Module.finrank ℝ V - r) * (-1 : ℂ) ^ (Module.finrank ℝ V - (r + 1))) * h0

@[simp]
theorem currentRestrictCLM_currentDelCLM (T : CurrentDim Ω (r + 1)) :
    (currentRestrictCLM (currentDelCLM Ω r T) : CurrentDim Ω' r) =
      currentDelCLM Ω' r (currentRestrictCLM T : CurrentDim Ω' (r + 1)) := by
  ext ω; simp only [currentRestrictCLM_apply, currentDelCLM_apply, TestFunction.monoCLMℂ_def]
  exact congrArg (fun z ↦ (-1 : ℂ) ^ (Module.finrank ℝ V - r) * z)
    (congrArg T (Complex.testFormDelCLM_monoCLM ω))

@[simp]
theorem currentRestrictCLM_currentDbarCLM (T : CurrentDim Ω (r + 1)) :
    (currentRestrictCLM (currentDbarCLM Ω r T) : CurrentDim Ω' r) =
      currentDbarCLM Ω' r (currentRestrictCLM T : CurrentDim Ω' (r + 1)) := by
  ext ω; simp only [currentRestrictCLM_apply, currentDbarCLM_apply, TestFunction.monoCLMℂ_def]
  exact congrArg (fun z ↦ (-1 : ℂ) ^ (Module.finrank ℝ V - r) * z)
    (congrArg T (Complex.testFormDbarCLM_monoCLM ω))

/-- `Distribution.currentDelCLM` preserves extensibility of currents. -/
theorem IsExtensibleCurrent.currentDelCLM {T : CurrentDim Ω (r + 1)} (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (Distribution.currentDelCLM Ω r T) := by
  obtain ⟨T', rfl⟩ := (isExtensibleCurrent_iff T).mp h
  exact (isExtensibleCurrent_iff _).mpr
    ⟨Distribution.currentDelCLM ⊤ r T', currentRestrictCLM_currentDelCLM T'⟩

/-- `Distribution.currentDbarCLM` preserves extensibility of currents. -/
theorem IsExtensibleCurrent.currentDbarCLM {T : CurrentDim Ω (r + 1)} (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (Distribution.currentDbarCLM Ω r T) := by
  obtain ⟨T', rfl⟩ := (isExtensibleCurrent_iff T).mp h
  exact (isExtensibleCurrent_iff _).mpr
    ⟨Distribution.currentDbarCLM ⊤ r T', currentRestrictCLM_currentDbarCLM T'⟩

/-- `currentDelCLM` maps currents of pure bidimension `(a + 1, b)` to pure bidimension `(a, b)`. -/
theorem IsCurrentBidim.currentDelCLM {a b : ℕ} {T : CurrentDim Ω (a + b + 1)}
    (hT : IsCurrentBidim Ω (a + b + 1) (a + 1) b T) :
    IsCurrentBidim Ω (a + b) a b (Distribution.currentDelCLM Ω (a + b) T) := by
  rw [isCurrentBidim_iff]; ext ω
  simp only [currentBidegreeProjCLM_apply, currentDelCLM_apply]; congr 1
  rw [← (isCurrentBidim_iff Ω (a + b + 1) (a + 1) b T).mp hT,
    currentBidegreeProjCLM_apply, currentBidegreeProjCLM_apply]; congr 1
  rw [Complex.testFormDelCLM_of_isPure rfl (Complex.testFormBidegreeProjCLM_idem a b ω),
    Complex.testFormBidegreeProjCLM_idem]
  have hsum := congrArg (Complex.testFormBidegreeProjCLM Ω (a + b + 1) (a + 1) b)
    (by rw [Complex.testFormDelCLM_def, FunLike.coe_sum, Finset.sum_apply] :
      Complex.testFormDelCLM Ω (a + b) ω = ∑ p ∈ Finset.range (a + b + 1),
        (Complex.testFormBidegreeProjCLM Ω (a + b + 1) (p + 1) (a + b - p) ∘L
          TestFunction.extDerivCLM ∘L
          Complex.testFormBidegreeProjCLM Ω (a + b) p (a + b - p)) ω)
  rw [map_sum, Finset.sum_eq_single a] at hsum
  · simpa [show a + b - a = b by omega] using hsum.symm
  · intro p _ hpa; simp [Complex.testFormBidegreeProjCLM_testFormBidegreeProjCLM, hpa.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- `currentDbarCLM` maps currents of pure bidimension `(a, b + 1)` to pure bidimension `(a, b)`. -/
theorem IsCurrentBidim.currentDbarCLM {a b : ℕ} {T : CurrentDim Ω (a + b + 1)}
    (hT : IsCurrentBidim Ω (a + b + 1) a (b + 1) T) :
    IsCurrentBidim Ω (a + b) a b (Distribution.currentDbarCLM Ω (a + b) T) := by
  rw [isCurrentBidim_iff]; ext ω
  simp only [currentBidegreeProjCLM_apply, currentDbarCLM_apply]; congr 1
  rw [← (isCurrentBidim_iff Ω (a + b + 1) a (b + 1) T).mp hT,
    currentBidegreeProjCLM_apply, currentBidegreeProjCLM_apply]; congr 1
  rw [Complex.testFormDbarCLM_of_isPure rfl (Complex.testFormBidegreeProjCLM_idem a b ω),
    Complex.testFormBidegreeProjCLM_idem]
  have hsum := congrArg (Complex.testFormBidegreeProjCLM Ω (a + b + 1) a (b + 1))
    (by rw [Complex.testFormDbarCLM_def, FunLike.coe_sum, Finset.sum_apply] :
      Complex.testFormDbarCLM Ω (a + b) ω = ∑ p ∈ Finset.range (a + b + 1),
        (Complex.testFormBidegreeProjCLM Ω (a + b + 1) p (a + b - p + 1) ∘L
          TestFunction.extDerivCLM ∘L
          Complex.testFormBidegreeProjCLM Ω (a + b) p (a + b - p)) ω)
  rw [map_sum, Finset.sum_eq_single a] at hsum
  · simpa [show a + b - a = b by omega] using hsum.symm
  · intro p _ hpa; simp [Complex.testFormBidegreeProjCLM_testFormBidegreeProjCLM, hpa.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Complex conjugation on complex currents: `(conj T)(ω) = conj (T (conj ω))`. -/
noncomputable def currentConjMap (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω r) : CurrentDim Ω r where
  toFun ω := star (T (Complex.testFormConjCLM Ω r ω))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := continuous_star.comp (T.continuous.comp (Complex.testFormConjCLM Ω r).continuous)

theorem currentConjMap_def (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω r)
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) :
    currentConjMap Ω r T ω = star (T (Complex.testFormConjCLM Ω r ω)) := by rfl

@[simp, grind =] theorem currentConjMap_apply (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω r)
    (ω : 𝓓(Ω, V [⋀^Fin r]→L[ℝ] ℂ)) :
    currentConjMap Ω r T ω = star (T (Complex.testFormConjCLM Ω r ω)) := by rfl

@[simp] theorem currentConjMap_currentConjMap (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω r) :
    currentConjMap Ω r (currentConjMap Ω r T) = T := by ext ω; simp

@[simp] theorem currentConjMap_add (Ω : Opens V) (r : ℕ) (T₁ T₂ : CurrentDim Ω r) :
    currentConjMap Ω r (T₁ + T₂) = currentConjMap Ω r T₁ + currentConjMap Ω r T₂ := by ext ω; simp

@[simp] theorem currentConjMap_smul (Ω : Opens V) (r : ℕ) (c : ℂ) (T : CurrentDim Ω r) :
    currentConjMap Ω r (c • T) = star c • currentConjMap Ω r T := by ext ω; simp

@[simp] theorem currentRestrictCLM_currentConjMap (T : CurrentDim Ω r) :
    (currentRestrictCLM (currentConjMap Ω r T) : CurrentDim Ω' r) =
      currentConjMap Ω' r (currentRestrictCLM T : CurrentDim Ω' r) := by
  ext ω; simp only [currentRestrictCLM_apply, currentConjMap_apply, TestFunction.monoCLMℂ_def]
  exact congrArg star (congrArg T (Complex.testFormConjCLM_monoCLM ω))

/-- Complex conjugation preserves extensibility of currents. -/
theorem IsExtensibleCurrent.currentConjMap {T : CurrentDim Ω r} (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (Distribution.currentConjMap Ω r T) := by
  obtain ⟨T', rfl⟩ := (isExtensibleCurrent_iff T).mp h
  exact (isExtensibleCurrent_iff _).mpr
    ⟨Distribution.currentConjMap ⊤ r T', currentRestrictCLM_currentConjMap T'⟩

/-- Complex conjugation swaps `(a, b)` and `(b, a)` bidimension projections on currents. -/
theorem currentConjMap_currentBidegreeProjCLM (Ω : Opens V) (r a b : ℕ) (T : CurrentDim Ω r) :
    currentConjMap Ω r (currentBidegreeProjCLM Ω r a b T) =
      currentBidegreeProjCLM Ω r b a (currentConjMap Ω r T) := by
  ext ω; simp only [currentConjMap_apply, currentBidegreeProjCLM_apply,
    ← Complex.testFormConjCLM_testFormBidegreeProjCLM]

/-- Complex conjugation maps pure bidimension `(a, b)` currents to pure bidimension `(b, a)`. -/
theorem IsCurrentBidim.currentConjMap {a b : ℕ} {T : CurrentDim Ω r}
    (hT : IsCurrentBidim Ω r a b T) :
    IsCurrentBidim Ω r b a (Distribution.currentConjMap Ω r T) := by
  rw [isCurrentBidim_iff, ← currentConjMap_currentBidegreeProjCLM,
    (isCurrentBidim_iff Ω r a b T).mp hT]

/-- Complex conjugation intertwines `currentDelCLM` with `currentDbarCLM`. -/
theorem currentConjMap_currentDelCLM (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1)) :
    currentConjMap Ω r (currentDelCLM Ω r T) =
      currentDbarCLM Ω r (currentConjMap Ω (r + 1) T) := by
  ext ω; simp only [currentConjMap_apply, currentDelCLM_apply, currentDbarCLM_apply, star_mul',
    star_pow, star_neg, star_one, ← Complex.testFormConjCLM_testFormDbarCLM]

/-- Complex conjugation intertwines `currentDbarCLM` with `currentDelCLM`. -/
theorem currentConjMap_currentDbarCLM (Ω : Opens V) (r : ℕ) (T : CurrentDim Ω (r + 1)) :
    currentConjMap Ω r (currentDbarCLM Ω r T) =
      currentDelCLM Ω r (currentConjMap Ω (r + 1) T) := by
  simpa using (congrArg (currentConjMap Ω r)
    (currentConjMap_currentDelCLM Ω r (currentConjMap Ω (r + 1) T))).symm

end BigradedCurrents

/-! ### Bidegree `(p, q)`-Currents and Euclidean Coordinate Representation -/

section EuclideanCurrentCoords

/-- A current `T` of dimension `2 * n - (p + q)` on an open set `Ω ⊆ ℂ^n` has **bidegree `(p, q)`**
(intended for `p ≤ n` and `q ≤ n`, where `(n - p) + (n - q) = 2 * n - (p + q)`) when it has pure
bidimension `(n - p, n - q)`. -/
def IsCurrentBidegree {n : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))} (p q : ℕ)
    (T : CurrentDim Ω (2 * n - (p + q))) : Prop :=
  IsCurrentBidim Ω (2 * n - (p + q)) (n - p) (n - q) T

theorem isCurrentBidegree_def {n : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))} (p q : ℕ)
    (T : CurrentDim Ω (2 * n - (p + q))) :
    IsCurrentBidegree p q T = IsCurrentBidim Ω (2 * n - (p + q)) (n - p) (n - q) T := by rfl

@[simp, grind =] theorem isCurrentBidegree_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    (p q : ℕ) (T : CurrentDim Ω (2 * n - (p + q))) :
    IsCurrentBidegree p q T ↔ IsCurrentBidim Ω (2 * n - (p + q)) (n - p) (n - q) T := by rfl

/-- Distributional conjugate Wirtinger derivative `∂̄_v S` of a complex scalar distribution
`S : 𝓓(Ω, ℂ) →L[ℂ] ℂ` in direction `v`, defined by `(∂̄_v S)(φ) = - S (∂̄_v φ)`. -/
noncomputable def distConjWirtingerDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ω : Opens V) (v : V) : (𝓓(Ω, ℂ) →L[ℂ] ℂ) →L[ℂ] (𝓓(Ω, ℂ) →L[ℂ] ℂ) :=
  -((TestFunction.conjWirtingerDerivCLM Ω v).precomp ℂ)

theorem distConjWirtingerDeriv_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ω : Opens V) (v : V) (S : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (φ : 𝓓(Ω, ℂ)) :
    distConjWirtingerDeriv Ω v S φ = -S (TestFunction.conjWirtingerDerivCLM Ω v φ) := by rfl

@[simp, grind =] theorem distConjWirtingerDeriv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (Ω : Opens V) (v : V) (S : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (φ : 𝓓(Ω, ℂ)) :
    distConjWirtingerDeriv Ω v S φ = -S (TestFunction.conjWirtingerDerivCLM Ω v φ) := by rfl

/-- The `(I, J)`-coordinate scalar distribution of an `(a + b)`-current on
`Ω ⊆ EuclideanSpace ℂ (Fin n)`, defined by `φ ↦ T (φ • bidegreeBasisForm I J)`. -/
noncomputable def currentBidegreeCoordCLM {n a b : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n) : CurrentDim Ω (a + b) →L[ℂ] (𝓓(Ω, ℂ) →L[ℂ] ℂ) :=
  (TestFunction.postcompCLMℂ (Ω := Ω) (Complex.smulBidegreeBasisFormCLM I J)).precomp ℂ

theorem currentBidegreeCoordCLM_def {n a b : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n) (T : CurrentDim Ω (a + b)) (φ : 𝓓(Ω, ℂ)) :
    currentBidegreeCoordCLM Ω I J T φ =
      T (TestFunction.postcompCLMℂ (Complex.smulBidegreeBasisFormCLM I J) φ) := by rfl

@[simp, grind =] theorem currentBidegreeCoordCLM_apply {n a b : ℕ}
    (Ω : Opens (EuclideanSpace ℂ (Fin n))) (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n)
    (T : CurrentDim Ω (a + b)) (φ : 𝓓(Ω, ℂ)) :
    currentBidegreeCoordCLM Ω I J T φ =
      T (TestFunction.postcompCLMℂ (Complex.smulBidegreeBasisFormCLM I J) φ) := by rfl

/-- Reconstruct a current of pure bidimension `(a, b)` on `Ω ⊆ ℂ^n` from its family of scalar
coordinate distributions `S : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → (𝓓(Ω, ℂ) →L[ℂ] ℂ)`. -/
noncomputable def currentOfBidegreeCoords {n a b : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (S : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → (𝓓(Ω, ℂ) →L[ℂ] ℂ)) : CurrentDim Ω (a + b) :=
  ∑ I : Fin a ↪o Fin n, ∑ J : Fin b ↪o Fin n,
    (S I J).comp (TestFunction.postcompCLMℂ (Ω := Ω) (Complex.bidegreeCoord I J))

theorem currentOfBidegreeCoords_def {n a b : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (S : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → (𝓓(Ω, ℂ) →L[ℂ] ℂ)) : currentOfBidegreeCoords Ω S =
      ∑ I : Fin a ↪o Fin n, ∑ J : Fin b ↪o Fin n,
        (S I J).comp (TestFunction.postcompCLMℂ (Ω := Ω) (Complex.bidegreeCoord I J)) := by rfl

@[simp, grind =]
theorem currentOfBidegreeCoords_apply {n a b : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (S : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → (𝓓(Ω, ℂ) →L[ℂ] ℂ))
    (ω : 𝓓(Ω, EuclideanSpace ℂ (Fin n) [⋀^Fin (a + b)]→L[ℝ] ℂ)) :
    currentOfBidegreeCoords Ω S ω = ∑ I : Fin a ↪o Fin n, ∑ J : Fin b ↪o Fin n,
      S I J (TestFunction.postcompCLMℂ (Complex.bidegreeCoord I J) ω) := by
  simp [currentOfBidegreeCoords_def]

/-- `currentOfBidegreeCoords` always produces a current of pure bidimension `(a, b)`. -/
theorem isCurrentBidim_currentOfBidegreeCoords {n a b : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (S : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → (𝓓(Ω, ℂ) →L[ℂ] ℂ)) :
    IsCurrentBidim Ω (a + b) a b (currentOfBidegreeCoords Ω S) := by
  rw [isCurrentBidim_iff]; ext ω
  simp only [currentBidegreeProjCLM_apply, currentOfBidegreeCoords_apply]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ congrArg (S I J) ?_
  ext z : 1; simp

@[simp]
theorem currentBidegreeCoordCLM_currentOfBidegreeCoords {n a b : ℕ}
    (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (S : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → (𝓓(Ω, ℂ) →L[ℂ] ℂ))
    (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n) :
    currentBidegreeCoordCLM Ω I J (currentOfBidegreeCoords Ω S) = S I J := by
  ext φ; simp only [currentBidegreeCoordCLM_apply, currentOfBidegreeCoords_apply]
  have hcomp : ∀ (I' : Fin a ↪o Fin n) (J' : Fin b ↪o Fin n),
      TestFunction.postcompCLMℂ (Complex.bidegreeCoord I' J')
          (TestFunction.postcompCLMℂ (Complex.smulBidegreeBasisFormCLM I J) φ) =
        if I' = I ∧ J' = J then φ else 0 := fun I' J' ↦ by
    ext z : 1; by_cases h : I' = I ∧ J' = J; · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  simp_rw [hcomp]; rw [Finset.sum_eq_single I]
  · rw [Finset.sum_eq_single J]; · simp
    · intro J' _ hJ'; simp [hJ']
    · intro hnot; exact absurd (Finset.mem_univ J) hnot
  · intro I' _ hI'; exact Finset.sum_eq_zero fun J' _ ↦ by simp [hI']
  · intro hnot; exact absurd (Finset.mem_univ I) hnot

private lemma testFormBidegreeProjCLM_eq_sum_coords {n a b : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    (ω : 𝓓(Ω, EuclideanSpace ℂ (Fin n) [⋀^Fin (a + b)]→L[ℝ] ℂ)) :
    Complex.testFormBidegreeProjCLM Ω (a + b) a b ω =
      ∑ I : Fin a ↪o Fin n, ∑ J : Fin b ↪o Fin n,
        TestFunction.postcompCLMℂ (Complex.smulBidegreeBasisFormCLM I J)
          (TestFunction.postcompCLMℂ (Complex.bidegreeCoord I J) ω) := by
  ext z : 1; rw [testFunction_sum_apply]; simp_rw [testFunction_sum_apply]
  simpa using Complex.bidegreeProjCLM_eq_sum_bidegreeCoord (ω z)

/-- Reconstructing `currentBidegreeProjCLM Ω (a + b) a b T` from its coordinate distributions. -/
theorem currentOfBidegreeCoords_currentBidegreeCoordCLM {n a b : ℕ}
    (Ω : Opens (EuclideanSpace ℂ (Fin n))) (T : CurrentDim Ω (a + b)) :
    currentOfBidegreeCoords Ω (fun I J ↦ currentBidegreeCoordCLM Ω I J T) =
      currentBidegreeProjCLM Ω (a + b) a b T := by
  ext ω; simp only [currentOfBidegreeCoords_apply, currentBidegreeCoordCLM_apply,
    currentBidegreeProjCLM_apply]
  rw [testFormBidegreeProjCLM_eq_sum_coords ω, map_sum]
  exact Finset.sum_congr rfl fun I _ ↦ (map_sum T _ _).symm

/-- Every current `T` of pure bidimension `(a, b)` on `Ω ⊆ ℂ^n` is reconstructed from its
coordinate distributions `currentBidegreeCoordCLM Ω I J T`. -/
theorem currentOfBidegreeCoords_eq_self {n a b : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    {T : CurrentDim Ω (a + b)} (hT : IsCurrentBidim Ω (a + b) a b T) :
    currentOfBidegreeCoords Ω (fun I J ↦ currentBidegreeCoordCLM Ω I J T) = T := by
  rw [currentOfBidegreeCoords_currentBidegreeCoordCLM, (isCurrentBidim_iff Ω (a + b) a b T).mp hT]

/-- Restriction commutes with coordinate extraction for currents. -/
theorem currentBidegreeCoordCLM_currentRestrictCLM {n a b : ℕ}
    {Ω Ω' : Opens (EuclideanSpace ℂ (Fin n))} (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n)
    (T : CurrentDim Ω (a + b)) :
    currentBidegreeCoordCLM Ω' I J (currentRestrictCLM T) =
      (currentBidegreeCoordCLM Ω I J T).comp TestFunction.monoCLMℂ := by
  ext φ; simp only [currentBidegreeCoordCLM_apply, currentRestrictCLM_apply,
    ContinuousLinearMap.comp_apply]; congr 1
  by_cases h : Ω' ≤ Ω; · ext z : 1; simp [h]
  · simp [TestFunction.monoCLMℂ_eq_zero h]

/-- **Extensibility equivalence in coordinates**: a pure bidimension `(a, b)` current `T` on
`Ω ⊆ ℂ^n` is extensible if and only if each of its scalar coordinate distributions
`currentBidegreeCoordCLM Ω I J T` extends to a global scalar distribution on `⊤`. -/
theorem isExtensibleCurrent_iff_forall_bidegreeCoord {n a b : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))} {T : CurrentDim Ω (a + b)}
    (hT : IsCurrentBidim Ω (a + b) a b T) :
    IsExtensibleCurrent T ↔
      ∀ (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n),
        ∃ S' : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ,
          S'.comp TestFunction.monoCLMℂ = currentBidegreeCoordCLM Ω I J T := by
  constructor
  · intro hExt I J
    obtain ⟨T', rfl⟩ := (isExtensibleCurrent_iff T).mp hExt
    exact ⟨currentBidegreeCoordCLM ⊤ I J T',
      (currentBidegreeCoordCLM_currentRestrictCLM I J T').symm⟩
  · intro hall; choose S' hS' using hall
    refine (isExtensibleCurrent_iff T).mpr ⟨currentOfBidegreeCoords ⊤ S', ?_⟩
    rw [← currentOfBidegreeCoords_eq_self hT]; ext ω
    simp only [currentRestrictCLM_apply, currentOfBidegreeCoords_apply]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← hS' I J, ContinuousLinearMap.comp_apply]; congr 1; ext z : 1; simp

/-- **Coordinate formula for `currentDbarCLM` on a test form**: pairing `∂̄ T` against any test
`(a + b)`-form `ω` reduces via `Complex.bidegreeCoord_testFormDbarCLM` to the coordinate Dolbeault
operator `Complex.dbar` applied to the `(I, J)`-coefficients of `ω`. -/
theorem currentDbarCLM_apply_eq_sum_dbar {n a b : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    {T : CurrentDim Ω (a + b + 1)} (hT : IsCurrentBidim Ω (a + b + 1) a (b + 1) T)
    (ω : 𝓓(Ω, EuclideanSpace ℂ (Fin n) [⋀^Fin (a + b)]→L[ℝ] ℂ)) :
    currentDbarCLM Ω (a + b) T ω = (-1 : ℂ) ^ (2 * n - (a + b)) *
      ∑ I : Fin a ↪o Fin n, ∑ K : Fin (b + 1) ↪o Fin n, currentBidegreeCoordCLM Ω I K T
        ((-1 : ℂ) ^ a • ∑ s : Fin (b + 1), (-1 : ℂ) ^ (s : ℕ) •
          TestFunction.conjWirtingerDerivCLM Ω (EuclideanSpace.single (K s) 1)
            (TestFunction.postcompCLMℂ (Complex.bidegreeCoord I (Complex.removeOrderEmb K s))
              ω)) := by
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [currentDbarCLM_apply, hfinrank]; congr 1
  conv_lhs => rw [← currentOfBidegreeCoords_eq_self (a := a) (b := b + 1) hT]
  rw [currentOfBidegreeCoords_apply]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
  congr 1; ext z : 1
  rw [TestFunction.postcompCLMℂ_apply, Complex.bidegreeCoord_testFormDbarCLM, Complex.dbar_apply]
  change _ = (-1 : ℂ) ^ a * (∑ s : Fin (b + 1), (-1 : ℂ) ^ (s : ℕ) •
    TestFunction.conjWirtingerDerivCLM Ω (EuclideanSpace.single (K s) 1)
      (TestFunction.postcompCLMℂ (Complex.bidegreeCoord I (Complex.removeOrderEmb K s)) ω) :
    𝓓(Ω, ℂ)) z
  rw [testFunction_sum_apply]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfun : ((TestFunction.postcompCLMℂ (Complex.bidegreeCoord I (Complex.removeOrderEmb K s)) ω :
      𝓓(Ω, ℂ)) : EuclideanSpace ℂ (Fin n) → ℂ) =
      fun w ↦ Complex.bidegreeCoord I (Complex.removeOrderEmb K s) (ω w) :=
    funext fun w ↦ TestFunction.postcompCLMℂ_apply _ ω w
  simp [Complex.dbarCoord_def, hfun]

/-- **Coordinate formula for `currentDbarCLM` in terms of `distConjWirtingerDeriv`**: for a current
`T` of pure bidimension `(a, b + 1)` on `Ω ⊆ ℂ^n`, the `(I, J)`-coordinate distribution of `∂̄ T`
equals a signed sum over `K` containing `J` of distributional conjugate Wirtinger derivatives
`distConjWirtingerDeriv Ω (EuclideanSpace.single (K s) 1)` of the `(I, K)`-coordinates of `T`. -/
theorem currentBidegreeCoordCLM_currentDbarCLM {n a b : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    {T : CurrentDim Ω (a + b + 1)} (hT : IsCurrentBidim Ω (a + b + 1) a (b + 1) T)
    (I : Fin a ↪o Fin n) (J : Fin b ↪o Fin n) :
    currentBidegreeCoordCLM Ω I J (currentDbarCLM Ω (a + b) T) =
      (-1 : ℂ) ^ (2 * n - (a + b) + a + 1) • ∑ K : Fin (b + 1) ↪o Fin n, ∑ s : Fin (b + 1),
        if Complex.removeOrderEmb K s = J then (-1 : ℂ) ^ (s : ℕ) •
          distConjWirtingerDeriv Ω (EuclideanSpace.single (K s) 1) (currentBidegreeCoordCLM Ω I K T)
        else 0 := by
  ext φ; rw [currentBidegreeCoordCLM_apply, currentDbarCLM_apply_eq_sum_dbar hT]
  have hcoord : ∀ (I' : Fin a ↪o Fin n) (K : Fin (b + 1) ↪o Fin n) (s : Fin (b + 1)),
      TestFunction.postcompCLMℂ (Complex.bidegreeCoord I' (Complex.removeOrderEmb K s))
          (TestFunction.postcompCLMℂ (Complex.smulBidegreeBasisFormCLM I J) φ) =
        if I' = I ∧ Complex.removeOrderEmb K s = J then φ else 0 := fun I' K s ↦ by
    ext z : 1; by_cases h : I' = I ∧ Complex.removeOrderEmb K s = J
    · rcases h with ⟨rfl, hKJ⟩; simp [hKJ]
    · simp [h]
  simp_rw [hcoord, map_smul, map_sum, map_smul]; rw [Finset.sum_eq_single I]
  · simp only [true_and, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hKJ : Complex.removeOrderEmb K s = J
    · simp only [hKJ, ↓reduceIte, distConjWirtingerDeriv_apply, smul_apply, smul_eq_mul, pow_add,
        pow_one]; ring
    · simp [hKJ]
  · intro I' _ hI'; exact Finset.sum_eq_zero fun K _ ↦ by simp [hI']
  · intro hnot; exact absurd (Finset.mem_univ I) hnot

end EuclideanCurrentCoords
end Distribution
