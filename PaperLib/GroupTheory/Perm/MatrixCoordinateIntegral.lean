/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Probability.Distributions.Uniform
public import PaperLib.Order.Partition.Coarsening
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Order.Partition.KernelPartition
import TauCeti.Probability.Distributions.Hypergeometric.Moments
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Permutation Matrix Coordinate Integrals and Corner Sums

Matrix-entry integration formulas, proved unconditionally under standard Lean axioms, for the
uniform probability measure on the finite symmetric group `Equiv.Perm α`, connecting coordinate
products of permutation matrices `(σ⁻¹).permMatrix R i j` to kernel partitions `Finpartition.ker`
and identifying the distribution of rectangular corner sums
`∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j` with the hypergeometric law.

## Main results

- `Equiv.Perm.permMatrix_apply`, `Equiv.Perm.permMatrix_inv_apply`: coordinate formulas for
  `σ.permMatrix R i j` and `(σ⁻¹).permMatrix R i j`.
- `Equiv.Perm.permMatrix_inv_injective`, `Equiv.Perm.permMatrix_injective`: separation of points
  (faithfulness) of the permutation matrix representation whenever `(1 : R) ≠ 0`.
- `Equiv.Perm.card_filter_forall_eq`: exact cardinality
  `if Finpartition.ker i = Finpartition.ker j then (Fintype.card α - #(Finpartition.ker j).parts)!
  else 0` of permutations mapping a tuple `j : ι → α` to `i : ι → α`.
- `Equiv.Perm.sum_prod_permMatrix_inv_eq`, `Equiv.Perm.sum_prod_permMatrix_eq`: unnormalized sums
  of `k`-fold matrix coordinate products over `Equiv.Perm α`.
- `ProbabilityTheory.expectation_prod_permMatrix_inv`,
  `ProbabilityTheory.expectation_prod_permMatrix_inv_uniformOn`: uniform expectation of coordinate
  products `(σ⁻¹).permMatrix ℝ (i a) (j a)` under `Measure.uniformOfFinset` and `uniformOn`.
- `ProbabilityTheory.sum_permMatrix_block_eq_card_filter`,
  `ProbabilityTheory.hasLaw_card_filter_perm_hypergeometricMeasure`,
  `ProbabilityTheory.hasLaw_sum_permMatrix_block_hypergeometricMeasure` (with `_uniformOn`
  counterparts): exact hypergeometric law of rectangular corner sums.
- `ProbabilityTheory.moment_sum_permMatrix_block_eq_sum_finpartition`,
  `ProbabilityTheory.integral_pow_sum_permMatrix_block_eq_sum_finpartition`,
  `ProbabilityTheory.integral_pow_sum_permMatrix_block_eq_sum_piFinset`,
  `ProbabilityTheory.integral_pow_sum_permMatrix_block_via_ker`: partition-indexed raw moment
  formulas via both hypergeometric moments and direct kernel-partition Weingarten expansion.
- `ProbabilityTheory.exists_permMatrix_block_hypergeometric_witness`: concrete non-vacuity witness
  on `Fin 3` with `S = T = {0, 1}`.

## References

- P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph
  Series **11** (1988), doi:10.1214/lnms/1215467407.
- Ph. Biane, *Representations of symmetric groups and free probability*, Adv. Math. **138** (1998),
  no. 1, 126–181, doi:10.1006/aima.1998.1745.
- B. Collins and I. Nechita, *Random quantum channels I: Graphical calculus and the Bell state
  phenomenon*, Comm. Math. Phys. **297** (2010), no. 2, 345–370,
  doi:10.1007/s00220-010-1012-0, arXiv:0905.2313.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, Cambridge Studies in Advanced Mathematics
  **49**, Cambridge University Press (1997), doi:10.1017/cbo9780511805967.
- A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical
  Society Lecture Note Series **335**, Cambridge University Press (2006),
  doi:10.1017/cbo9780511735127.
-/

public section

open Finset

namespace Equiv.Perm

section MatrixEntries

/-- Entrywise evaluation of `σ.permMatrix R`:
`(σ.permMatrix R) i j = if σ i = j then 1 else 0`. -/
theorem permMatrix_apply {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (σ : Equiv.Perm α) (i j : α) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Entrywise evaluation of `(σ⁻¹).permMatrix R`:
`((σ⁻¹).permMatrix R) i j = if σ j = i then 1 else 0`. -/
theorem permMatrix_inv_apply {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (σ : Equiv.Perm α) (i j : α) :
    (σ⁻¹).permMatrix R i j = if σ j = i then 1 else 0 := by
  rw [permMatrix_apply]
  congr 1
  exact propext ((Equiv.symm_apply_eq σ).trans eq_comm)

/-- Whenever `(1 : R) ≠ 0`, the inverse permutation matrix map `σ ↦ (σ⁻¹).permMatrix R` separates
points on `Equiv.Perm α`. -/
theorem permMatrix_inv_injective {α R : Type*} [DecidableEq α] [Zero R] [One R]
    [NeZero (1 : R)] :
    Function.Injective (fun σ : Equiv.Perm α ↦ (σ⁻¹).permMatrix R) := by
  intro σ₁ σ₂ h
  ext j
  have hentry := congrFun (congrFun h (σ₁ j)) j
  dsimp only at hentry
  rw [permMatrix_inv_apply, permMatrix_inv_apply,
    ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hentry
  by_contra hne
  rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm)] at hentry
  exact one_ne_zero hentry

/-- Whenever `(1 : R) ≠ 0`, the permutation matrix map `σ ↦ σ.permMatrix R` is injective on
`Equiv.Perm α`. -/
theorem permMatrix_injective {α R : Type*} [DecidableEq α] [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (fun σ : Equiv.Perm α ↦ σ.permMatrix R) := by
  intro σ₁ σ₂ h
  have hinv : σ₁⁻¹ = σ₂⁻¹ := by
    apply permMatrix_inv_injective (R := R)
    simpa only [inv_inv] using h
  exact inv_injective hinv

end MatrixEntries

section FiberCounting

private lemma ker_eq_of_forall_perm_eq {α ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {i j : ι → α} {σ : Equiv.Perm α} (hσ : ∀ a, σ (j a) = i a) :
    Finpartition.ker i = Finpartition.ker j := by
  refine Finpartition.ext_of_part fun a _ ↦ ?_
  ext b
  simp only [Finpartition.mem_part_ker_iff, ← hσ a, ← hσ b, σ.injective.eq_iff]

private noncomputable def imageEquivParts {α ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (j : ι → α) :
    ↥(univ.image j) ≃ ↥(Finpartition.ker j).parts where
  toFun x := ⟨(Finpartition.ker j).part (mem_image.mp x.2).choose,
    (Finpartition.ker j).part_mem.2 (mem_univ _)⟩
  invFun B := ⟨j ((Finpartition.ker j).partRep B.2), mem_image_of_mem j (mem_univ _)⟩
  left_inv x := by
    ext
    set a := (mem_image.mp x.2).choose
    have ha : j a = x.1 := (mem_image.mp x.2).choose_spec.2
    have hmem : (Finpartition.ker j).partRep ((Finpartition.ker j).part_mem.2 (mem_univ a)) ∈
        (Finpartition.ker j).part a :=
      (Finpartition.ker j).partRep_mem _
    exact ((Finpartition.mem_part_ker_iff.mp hmem).symm).trans ha
  right_inv B := by
    apply Subtype.ext
    dsimp only
    set x : ↥(univ.image j) := ⟨j ((Finpartition.ker j).partRep B.2),
      mem_image_of_mem j (mem_univ _)⟩
    set a := (mem_image.mp x.2).choose
    have ha : j a = j ((Finpartition.ker j).partRep B.2) :=
      (mem_image.mp x.2).choose_spec.2
    have hpart : (Finpartition.ker j).part a =
        (Finpartition.ker j).part ((Finpartition.ker j).partRep B.2) := by
      ext b
      simp only [Finpartition.mem_part_ker_iff, ha]
    exact hpart.trans (Finpartition.part_partRep (Finpartition.ker j) B.2)

private noncomputable def imageEquivOfKerEq {α ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {i j : ι → α} (hker : Finpartition.ker i = Finpartition.ker j) :
    ↥(univ.image j) ≃ ↥(univ.image i) where
  toFun x := ⟨i (mem_image.mp x.2).choose, mem_image_of_mem i (mem_univ _)⟩
  invFun y := ⟨j (mem_image.mp y.2).choose, mem_image_of_mem j (mem_univ _)⟩
  left_inv x := by
    ext
    set a := (mem_image.mp x.2).choose
    have ha : j a = x.1 := (mem_image.mp x.2).choose_spec.2
    set y : ↥(univ.image i) := ⟨i a, mem_image_of_mem i (mem_univ _)⟩
    set b := (mem_image.mp y.2).choose
    have hb : i b = i a := (mem_image.mp y.2).choose_spec.2
    have hmem : b ∈ (Finpartition.ker i).part a := Finpartition.mem_part_ker_iff.mpr hb.symm
    rw [hker] at hmem
    exact ((Finpartition.mem_part_ker_iff.mp hmem).symm).trans ha
  right_inv y := by
    ext
    set b := (mem_image.mp y.2).choose
    have hb : i b = y.1 := (mem_image.mp y.2).choose_spec.2
    set x : ↥(univ.image j) := ⟨j b, mem_image_of_mem j (mem_univ _)⟩
    set a := (mem_image.mp x.2).choose
    have ha : j a = j b := (mem_image.mp x.2).choose_spec.2
    have hmem : a ∈ (Finpartition.ker j).part b := Finpartition.mem_part_ker_iff.mpr ha.symm
    rw [← hker] at hmem
    exact ((Finpartition.mem_part_ker_iff.mp hmem).symm).trans hb

private lemma imageEquivOfKerEq_apply {α ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {i j : ι → α} (hker : Finpartition.ker i = Finpartition.ker j) (a : ι) :
    ((imageEquivOfKerEq hker) ⟨j a, mem_image_of_mem j (mem_univ a)⟩ : α) = i a := by
  dsimp [imageEquivOfKerEq]
  set b := (mem_image.mp (mem_image_of_mem j (mem_univ a))).choose
  have hb : j b = j a := (mem_image.mp (mem_image_of_mem j (mem_univ a))).choose_spec.2
  have hmem : b ∈ (Finpartition.ker j).part a := Finpartition.mem_part_ker_iff.mpr hb.symm
  rw [← hker] at hmem
  exact (Finpartition.mem_part_ker_iff.mp hmem).symm

private def permExtensionEquiv {α : Type*} [Fintype α] [DecidableEq α]
    {S T : Finset α} (e₀ : ↥S ≃ ↥T) :
    {σ : Equiv.Perm α // ∀ x : ↥S, σ x.1 = (e₀ x).1} ≃ (↥(Sᶜ : Finset α) ≃ ↥(Tᶜ : Finset α)) where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ.1 x.1, mem_compl.mpr fun hT ↦ by
        have hmem : x.1 ∈ S := by
          have heq : σ.1 x.1 = σ.1 (e₀.symm ⟨σ.1 x.1, hT⟩).1 := by
            rw [σ.2]
            simp
          rw [σ.1.injective heq]
          exact (e₀.symm ⟨σ.1 x.1, hT⟩).2
        exact mem_compl.mp x.2 hmem⟩
      invFun := fun y ↦ ⟨σ.1⁻¹ y.1, mem_compl.mpr fun hS ↦ by
        have hspec := σ.2 ⟨σ.1⁻¹ y.1, hS⟩
        have hy : y.1 = (e₀ ⟨σ.1⁻¹ y.1, hS⟩).1 := by
          calc
            y.1 = σ.1 (σ.1⁻¹ y.1) := (σ.1.apply_symm_apply y.1).symm
            _ = (e₀ ⟨σ.1⁻¹ y.1, hS⟩).1 := hspec
        have hyT : y.1 ∈ T := hy ▸ (e₀ ⟨σ.1⁻¹ y.1, hS⟩).2
        exact mem_compl.mp y.2 hyT⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) }
  invFun g :=
    ⟨{ toFun := fun x ↦ if hx : x ∈ S then (e₀ ⟨x, hx⟩).1 else (g ⟨x, mem_compl.mpr hx⟩).1
       invFun := fun y ↦ if hy : y ∈ T then (e₀.symm ⟨y, hy⟩).1
         else (g.symm ⟨y, mem_compl.mpr hy⟩).1
       left_inv := fun x ↦ by
         dsimp only
         split_ifs with hx hy hy'
         · exact congrArg Subtype.val (e₀.left_inv ⟨x, hx⟩)
         · exact False.elim (hy (e₀ ⟨x, hx⟩).2)
         · exact False.elim ((mem_compl.mp (g ⟨x, mem_compl.mpr hx⟩).2) hy')
         · exact congrArg Subtype.val (g.left_inv ⟨x, mem_compl.mpr hx⟩)
       right_inv := fun y ↦ by
         dsimp only
         split_ifs with hy hx hx'
         · exact congrArg Subtype.val (e₀.right_inv ⟨y, hy⟩)
         · exact False.elim (hx (e₀.symm ⟨y, hy⟩).2)
         · exact False.elim ((mem_compl.mp (g.symm ⟨y, mem_compl.mpr hy⟩).2) hx')
         · exact congrArg Subtype.val (g.right_inv ⟨y, mem_compl.mpr hy⟩) },
     fun x ↦ by
       dsimp only [Equiv.coe_fn_mk]
       split_ifs with hx
       · rfl
       · exact False.elim (hx x.2)⟩
  left_inv σ := by
    ext x
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hx
    · exact (σ.2 ⟨x, hx⟩).symm
    · rfl
  right_inv g := by
    ext x
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hS
    · exact False.elim ((mem_compl.mp x.2) hS)
    · rfl

/-- The number of permutations `σ : Equiv.Perm α` mapping a finite tuple `j : ι → α` pointwise to
`i : ι → α` is `Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts)` when
`Finpartition.ker i = Finpartition.ker j`, and `0` otherwise. -/
theorem card_filter_forall_eq {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (i j : ι → α) :
    #{σ : Equiv.Perm α | ∀ a, σ (j a) = i a} =
      if Finpartition.ker i = Finpartition.ker j then
        Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts)
      else 0 := by
  by_cases hker : Finpartition.ker i = Finpartition.ker j
  · -- Step 1: Identify matching permutations with extensions of `e₀ : image j ≃ image i`.
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hker h]
    let S : Finset α := univ.image j
    let T : Finset α := univ.image i
    let e₀ : ↥S ≃ ↥T := imageEquivOfKerEq hker
    have hpred : ∀ σ : Equiv.Perm α, (∀ a, σ (j a) = i a) ↔ ∀ x : ↥S, σ x.1 = (e₀ x).1 := by
      intro σ
      refine ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
      · set a := (mem_image.mp x.2).choose
        have ha : j a = x.1 := (mem_image.mp x.2).choose_spec.2
        have hb : (e₀ x).1 = i a := by
          have hx : x = ⟨j a, mem_image_of_mem j (mem_univ a)⟩ := Subtype.ext ha.symm
          rw [hx]
          exact imageEquivOfKerEq_apply hker a
        rw [← ha, hb, h a]
      · have ha : (e₀ ⟨j a, mem_image_of_mem j (mem_univ a)⟩).1 = i a :=
          imageEquivOfKerEq_apply hker a
        exact (h ⟨j a, mem_image_of_mem j (mem_univ a)⟩).trans ha
    have hcard_filter :
        #{σ : Equiv.Perm α | ∀ a, σ (j a) = i a} =
          Fintype.card {σ : Equiv.Perm α // ∀ x : ↥S, σ x.1 = (e₀ x).1} := by
      rw [Fintype.card_subtype]
      refine congrArg Finset.card ?_
      ext σ
      simp [hpred σ]
    -- Step 2: Count extensions via bijections between complements `Sᶜ` and `Tᶜ`.
    have hcard_S : #S = #(Finpartition.ker j).parts := by
      simpa only [Fintype.card_coe] using Fintype.card_congr (imageEquivParts j)
    have hcard_ST : #S = #T := by
      simpa only [Fintype.card_coe] using Fintype.card_congr e₀
    have hcard_compl : Fintype.card ↥(Sᶜ : Finset α) = Fintype.card ↥(Tᶜ : Finset α) := by
      simp only [Fintype.card_coe, Finset.card_compl, hcard_ST]
    let τ₀ := Fintype.equivOfCardEq hcard_compl
    rw [hcard_filter, Fintype.card_congr (permExtensionEquiv e₀), Fintype.card_equiv τ₀,
      Fintype.card_coe, Finset.card_compl, hcard_S]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hker h),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    exact hker (ker_eq_of_forall_perm_eq hσ)

private lemma prod_ite_one_zero {ι R : Type*} [Fintype ι] [CommSemiring R]
    (p : ι → Prop) [DecidablePred p] :
    ∏ a : ι, (if p a then (1 : R) else 0) = if ∀ a, p a then 1 else 0 := by
  by_cases hp : ∀ a, p a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    exact Finset.prod_eq_one fun a _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hp a) h
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
    push Not at hp
    obtain ⟨a₀, ha₀⟩ := hp
    exact Finset.prod_eq_zero (Finset.mem_univ a₀)
      (ite_eq_right_iff.mpr fun h ↦ False.elim (ha₀ h))

/-- Sum over all permutations `σ : Equiv.Perm α` of the product `∏ a, (σ⁻¹).permMatrix R (i a)
(j a)`. -/
theorem sum_prod_permMatrix_inv_eq {α ι R : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] [CommSemiring R] (i j : ι → α) :
    ∑ σ : Equiv.Perm α, ∏ a : ι, (σ⁻¹).permMatrix R (i a) (j a) =
      if Finpartition.ker i = Finpartition.ker j then
        (Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts) : R)
      else 0 := by
  have hterm : ∀ σ : Equiv.Perm α,
      ∏ a : ι, (σ⁻¹).permMatrix R (i a) (j a) = if ∀ a, σ (j a) = i a then (1 : R) else 0 := by
    intro σ
    simp_rw [permMatrix_inv_apply]
    exact prod_ite_one_zero fun a ↦ σ (j a) = i a
  simp_rw [hterm, Finset.sum_boole]
  have hcast := congrArg (Nat.cast (R := R)) (card_filter_forall_eq i j)
  simpa only [Finset.card_filter, apply_ite Nat.cast, Nat.cast_zero] using hcast

/-- Sum over all permutations `σ : Equiv.Perm α` of the product `∏ a, σ.permMatrix R (i a)
(j a)`. -/
theorem sum_prod_permMatrix_eq {α ι R : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] [CommSemiring R] (i j : ι → α) :
    ∑ σ : Equiv.Perm α, ∏ a : ι, σ.permMatrix R (i a) (j a) =
      if Finpartition.ker j = Finpartition.ker i then
        (Nat.factorial (Fintype.card α - #(Finpartition.ker i).parts) : R)
      else 0 := by
  have hsum :
      ∑ σ : Equiv.Perm α, ∏ a : ι, σ.permMatrix R (i a) (j a) =
        ∑ σ : Equiv.Perm α, ∏ a : ι, (σ⁻¹).permMatrix R (j a) (i a) := by
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    rw [permMatrix_apply, permMatrix_inv_apply]
  rw [hsum, sum_prod_permMatrix_inv_eq]

end FiberCounting

end Equiv.Perm

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section CoordinateExpectation

/-- Expectation of the `ι`-fold permutation matrix coordinate product
`∏ a : ι, (σ⁻¹).permMatrix ℝ (i a) (j a)` under the uniform measure on `Equiv.Perm α`. -/
theorem expectation_prod_permMatrix_inv {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (i j : ι → α) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ : Equiv.Perm α, (∏ a : ι, (σ⁻¹).permMatrix ℝ (i a) (j a))
      ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)) =
      if Finpartition.ker i = Finpartition.ker j then
        (Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts) : ℝ) /
          (Nat.factorial (Fintype.card α) : ℝ)
      else 0 := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_perm,
    Equiv.Perm.sum_prod_permMatrix_inv_eq]
  split_ifs with hker
  · rw [inv_mul_eq_div]
  · rw [mul_zero]

/-- `ProbabilityTheory.uniformOn` form of `ProbabilityTheory.expectation_prod_permMatrix_inv`. -/
theorem expectation_prod_permMatrix_inv_uniformOn {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (i j : ι → α) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ : Equiv.Perm α, (∏ a : ι, (σ⁻¹).permMatrix ℝ (i a) (j a))
      ∂uniformOn (Set.univ : Set (Equiv.Perm α)) =
      if Finpartition.ker i = Finpartition.ker j then
        (Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts) : ℝ) /
          (Nat.factorial (Fintype.card α) : ℝ)
      else 0 := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact expectation_prod_permMatrix_inv i j

end CoordinateExpectation

section HypergeometricBlockLaw

/-- Rectangular block sum of `(σ⁻¹).permMatrix R` over `S ×ˢ T` equals the count of elements in
`T` mapped into `S` by `σ`. -/
theorem sum_permMatrix_block_eq_card_filter {α R : Type*} [DecidableEq α]
    [AddCommMonoidWithOne R] (σ : Equiv.Perm α) (S T : Finset α) :
    ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix R i j = (#(T.filter fun b ↦ σ b ∈ S) : R) := by
  simp_rw [Equiv.Perm.permMatrix_inv_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ T,
      ∑ i ∈ S, (if σ j = i then (1 : R) else 0) = if σ j ∈ S then (1 : R) else 0 := by
    intro j _
    exact Finset.sum_ite_eq S (σ j) fun _ ↦ (1 : R)
  rw [Finset.sum_congr rfl hinner, Finset.sum_boole, Finset.card_filter]

private lemma card_filter_perm_image_eq {α : Type*} [Fintype α] [DecidableEq α]
    (T U : Finset α) (hU : #U = #T) :
    #{σ : Equiv.Perm α | T.image σ = U} =
      Nat.factorial #T * Nat.factorial (Fintype.card α - #T) := by
  let restrictEquiv (σ : Equiv.Perm α) (hσ : T.image σ = U) : ↥T ≃ ↥U :=
    { toFun := fun x ↦ ⟨σ x.1, (Finset.ext_iff.mp hσ (σ x.1)).mp (mem_image_of_mem _ x.2)⟩
      invFun := fun y ↦ ⟨σ⁻¹ y.1, by
        have hy : y.1 ∈ T.image σ := hσ.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  let eSigma :
      {σ : Equiv.Perm α // T.image σ = U} ≃
        Σ e₀ : ↥T ≃ ↥U, {σ : Equiv.Perm α // ∀ x : ↥T, σ x.1 = (e₀ x).1} :=
    { toFun := fun σ ↦ ⟨restrictEquiv σ.1 σ.2, ⟨σ.1, fun _ ↦ rfl⟩⟩
      invFun := fun ⟨e₀, σ⟩ ↦
        ⟨σ.1, Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun x hx ↦ σ.2 ⟨x, hx⟩ ▸ (e₀ ⟨x, hx⟩).2)
          (by rw [Finset.card_image_of_injective _ σ.1.injective, hU])⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨e₀, σ⟩ ↦ by
        dsimp only
        have he : restrictEquiv σ.1 (Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.mpr fun x hx ↦ σ.2 ⟨x, hx⟩ ▸ (e₀ ⟨x, hx⟩).2)
            (by rw [Finset.card_image_of_injective _ σ.1.injective, hU])) = e₀ := by
          ext x
          exact σ.2 x
        refine Sigma.ext he ?_
        rw [Subtype.heq_iff_coe_eq]
        · intro τ
          simp only [he] }
  have hfiber : ∀ e₀ : ↥T ≃ ↥U,
      Fintype.card {σ : Equiv.Perm α // ∀ x : ↥T, σ x.1 = (e₀ x).1} =
        Nat.factorial (Fintype.card α - #T) := fun e₀ ↦ by
    have h2 : Fintype.card ↥(Tᶜ : Finset α) = Fintype.card ↥(Uᶜ : Finset α) := by
      simp only [Fintype.card_coe, Finset.card_compl, hU]
    rw [Fintype.card_congr (Equiv.Perm.permExtensionEquiv e₀),
      Fintype.card_equiv (Fintype.equivOfCardEq h2), Fintype.card_coe, Finset.card_compl]
  have h1 : Fintype.card ↥T = Fintype.card ↥U := by
    simp only [Fintype.card_coe, hU]
  rw [← Fintype.card_subtype, Fintype.card_congr eSigma, Fintype.card_sigma]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_equiv (Fintype.equivOfCardEq h1), Fintype.card_coe]

private lemma card_image_inter_eq_card_filter {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (S T : Finset α) :
    #(T.image σ ∩ S) = #(T.filter fun b ↦ σ b ∈ S) := by
  have himg : (T.filter fun b ↦ σ b ∈ S).image σ = T.image σ ∩ S := by
    ext y
    simp only [mem_image, mem_inter, mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, ⟨hb, hbs⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hbs⟩
    · rintro ⟨⟨b, hb, rfl⟩, hys⟩
      exact ⟨b, ⟨hb, hys⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ σ.injective]

private lemma hasLaw_image_perm_uniformOn_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (T : Finset α) :
    HasLaw (fun σ : Equiv.Perm α ↦ T.image σ)
      (uniformOn ((Finset.univ : Finset α).powersetCard #T : Set (Finset α)))
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α))) := by
  have hae : AEMeasurable (fun σ : Equiv.Perm α ↦ T.image σ)
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α))) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact Finset.aemeasurable_uniformOn_finset Finset.univ _
  refine ⟨hae, ?_⟩
  apply Measure.ext_of_singleton
  intro U
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton U),
    Finset.uniformOn_coe_finset_apply_singleton]
  split_ifs with hU
  · rw [Finset.card_powersetCard, Finset.card_univ]
    have hUcard : #U = #T := (Finset.mem_powersetCard.mp hU).2
    have hpre : (fun σ : Equiv.Perm α ↦ T.image σ) ⁻¹' {U} =
        ((Finset.univ.filter fun σ : Equiv.Perm α ↦ T.image σ = U : Finset (Equiv.Perm α)) :
          Set (Equiv.Perm α)) := by
      ext σ
      simp
    have hcard_eq :
        (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)))
            ((Finset.univ.filter fun σ : Equiv.Perm α ↦ T.image σ = U : Finset (Equiv.Perm α)) :
              Set (Equiv.Perm α)) =
          ((Nat.factorial #T * Nat.factorial (Fintype.card α - #T) : ℕ) : ℝ≥0∞) /
            (Nat.factorial (Fintype.card α) : ℝ≥0∞) := by
      rw [Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_perm]
      congr 2
      rw [← card_filter_perm_image_eq T U hUcard]
      refine Finset.card_bij (fun σ _ ↦ σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun σ hσ ↦ ⟨σ, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_coe, true_and] at hσ ⊢
        exact hσ
      · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_coe, true_and] at hσ ⊢
        exact hσ
    rw [hpre, hcard_eq]
    have hmul :
        (Fintype.card α).choose #T * (Nat.factorial #T * Nat.factorial (Fintype.card α - #T)) =
          Nat.factorial (Fintype.card α) := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial T.card_le_univ
    have hch_ne : ((Fintype.card α).choose #T : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos T.card_le_univ).ne'
    have hch_top : ((Fintype.card α).choose #T : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hnum_ne :
        ((Nat.factorial #T * Nat.factorial (Fintype.card α - #T) : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    have hnum_top :
        ((Nat.factorial #T * Nat.factorial (Fintype.card α - #T) : ℕ) : ℝ≥0∞) ≠ ∞ :=
      ENNReal.natCast_ne_top _
    have hmul_enn :
        ((Fintype.card α).choose #T : ℝ≥0∞) *
            ((Nat.factorial #T * Nat.factorial (Fintype.card α - #T) : ℕ) : ℝ≥0∞) =
          (Nat.factorial (Fintype.card α) : ℝ≥0∞) := by
      exact_mod_cast hmul
    rw [← hmul_enn, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hch_ne) (Or.inl hch_top),
      mul_assoc, ENNReal.inv_mul_cancel hnum_ne hnum_top, mul_one]
  · have hpre : (fun σ : Equiv.Perm α ↦ T.image σ) ⁻¹' {U} = ∅ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro heq
      apply hU
      rw [← heq, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_image_of_injective T σ.injective⟩
    rw [hpre, measure_empty]

/-- Under the uniform measure on `Equiv.Perm α`, the count `#{b ∈ T | σ b ∈ S}` has the
hypergeometric distribution `hypergeometricMeasure (Fintype.card α) #S #T`. -/
theorem hasLaw_card_filter_perm_hypergeometricMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)] :
    HasLaw (fun σ : Equiv.Perm α ↦ #(T.filter fun b ↦ σ b ∈ S))
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T)
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α))) := by
  let instMeasFinset : MeasurableSpace (Finset α) := ⊤
  let instSingFinset : MeasurableSingletonClass (Finset α) := ⟨fun _ ↦ trivial⟩
  have hhyp :=
    (hasLaw_image_perm_uniformOn_powersetCard T).card_inter_hypergeometricMeasure (t := S)
  simp only [Finset.card_univ, Finset.univ_inter] at hhyp
  have hfun : (fun σ : Equiv.Perm α ↦ #(T.image σ ∩ S)) =
      fun σ : Equiv.Perm α ↦ #(T.filter fun b ↦ σ b ∈ S) := by
    ext σ
    exact card_image_inter_eq_card_filter σ S T
  rwa [hfun] at hhyp

/-- `ProbabilityTheory.uniformOn` form of
`ProbabilityTheory.hasLaw_card_filter_perm_hypergeometricMeasure`. -/
theorem hasLaw_card_filter_perm_hypergeometricMeasure_uniformOn {α : Type*} [Fintype α]
    [DecidableEq α] (S T : Finset α) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    HasLaw (fun σ : Equiv.Perm α ↦ #(T.filter fun b ↦ σ b ∈ S))
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T)
      (uniformOn (Set.univ : Set (Equiv.Perm α))) := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact hasLaw_card_filter_perm_hypergeometricMeasure S T

/-- Under the uniform measure on `Equiv.Perm α`, the rectangular corner sum
`∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j` has the real-cast hypergeometric law
`(hypergeometricMeasure (Fintype.card α) #S #T).map (Nat.cast : ℕ → ℝ)`. -/
theorem hasLaw_sum_permMatrix_block_hypergeometricMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)] :
    HasLaw (fun σ : Equiv.Perm α ↦ ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j)
      ((TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T).map
        (Nat.cast : ℕ → ℝ))
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α))) := by
  have hfun : (fun σ : Equiv.Perm α ↦ ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) =
      fun σ : Equiv.Perm α ↦ ((#(T.filter fun b ↦ σ b ∈ S) : ℕ) : ℝ) := by
    ext σ
    exact sum_permMatrix_block_eq_card_filter σ S T
  rw [hfun]
  have hcast :
      HasLaw (Nat.cast : ℕ → ℝ)
        ((TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T).map
          (Nat.cast : ℕ → ℝ))
        (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T) :=
    hasLaw_map Measurable.of_discrete.aemeasurable
  exact hcast.fun_comp (hasLaw_card_filter_perm_hypergeometricMeasure S T)

/-- `ProbabilityTheory.uniformOn` form of
`ProbabilityTheory.hasLaw_sum_permMatrix_block_hypergeometricMeasure`. -/
theorem hasLaw_sum_permMatrix_block_hypergeometricMeasure_uniformOn {α : Type*} [Fintype α]
    [DecidableEq α] (S T : Finset α) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    HasLaw (fun σ : Equiv.Perm α ↦ ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j)
      ((TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T).map
        (Nat.cast : ℕ → ℝ))
      (uniformOn (Set.univ : Set (Equiv.Perm α))) := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact hasLaw_sum_permMatrix_block_hypergeometricMeasure S T

end HypergeometricBlockLaw

section BlockMoments

/-- The `k`-th raw moment of the rectangular permutation matrix corner sum
`∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j` under the uniform measure on `Equiv.Perm α` equals
the partition sum `∑ π, (#S).descFactorial #π.parts * (#T).descFactorial #π.parts /
(Fintype.card α).descFactorial #π.parts`. -/
theorem moment_sum_permMatrix_block_eq_sum_finpartition {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (k : ℕ) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    moment (fun σ : Equiv.Perm α ↦ ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) k
        (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α))) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((#S).descFactorial #π.parts : ℝ) * ((#T).descFactorial #π.parts : ℝ) /
          ((Fintype.card α).descFactorial #π.parts : ℝ) := by
  rw [moment_def]
  simp only [Pi.pow_apply]
  have hlaw := hasLaw_sum_permMatrix_block_hypergeometricMeasure S T
  have hcomp :
      ∫ σ : Equiv.Perm α, (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ k
          ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)) =
        ∫ x : ℝ, x ^ k
          ∂((TauCeti.Probability.hypergeometricMeasure (Fintype.card α) #S #T).map
            (Nat.cast : ℕ → ℝ)) := by
    simpa only [Function.comp_def] using
      hlaw.integral_comp (f := fun x : ℝ ↦ x ^ k) (continuous_pow k).aestronglyMeasurable
  rw [hcomp, TauCeti.Probability.integral_pow_map_cast_hypergeometricMeasure
    S.card_le_univ T.card_le_univ k]
  have hsum := Finpartition.sum_comp_card_parts_mul (ι := Fin k) (R := ℝ)
    fun j ↦ ((#S).descFactorial j : ℝ) * ((#T).descFactorial j : ℝ) /
      ((Fintype.card α).descFactorial j : ℝ)
  rw [Fintype.card_fin] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm ((#T).descFactorial j : ℝ) ((#S).descFactorial j : ℝ)]

/-- `ProbabilityTheory.uniformOn` form of
`ProbabilityTheory.moment_sum_permMatrix_block_eq_sum_finpartition`. -/
theorem moment_sum_permMatrix_block_eq_sum_finpartition_uniformOn {α : Type*} [Fintype α]
    [DecidableEq α] (S T : Finset α) (k : ℕ) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    moment (fun σ : Equiv.Perm α ↦ ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) k
        (uniformOn (Set.univ : Set (Equiv.Perm α))) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((#S).descFactorial #π.parts : ℝ) * ((#T).descFactorial #π.parts : ℝ) /
          ((Fintype.card α).descFactorial #π.parts : ℝ) := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact moment_sum_permMatrix_block_eq_sum_finpartition S T k

/-- Integral-power formulation of
`ProbabilityTheory.moment_sum_permMatrix_block_eq_sum_finpartition`. -/
theorem integral_pow_sum_permMatrix_block_eq_sum_finpartition {α : Type*} [Fintype α]
    [DecidableEq α] (S T : Finset α) (k : ℕ) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ : Equiv.Perm α, (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ k
        ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((#S).descFactorial #π.parts : ℝ) * ((#T).descFactorial #π.parts : ℝ) /
          ((Fintype.card α).descFactorial #π.parts : ℝ) := by
  simpa only [moment_def, Pi.pow_apply] using
    moment_sum_permMatrix_block_eq_sum_finpartition S T k

/-- `ProbabilityTheory.uniformOn` form of
`ProbabilityTheory.integral_pow_sum_permMatrix_block_eq_sum_finpartition`. -/
theorem integral_pow_sum_permMatrix_block_eq_sum_finpartition_uniformOn {α : Type*} [Fintype α]
    [DecidableEq α] (S T : Finset α) (k : ℕ) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ : Equiv.Perm α, (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ k
        ∂uniformOn (Set.univ : Set (Equiv.Perm α)) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((#S).descFactorial #π.parts : ℝ) * ((#T).descFactorial #π.parts : ℝ) /
          ((Fintype.card α).descFactorial #π.parts : ℝ) := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact integral_pow_sum_permMatrix_block_eq_sum_finpartition S T k

private lemma descFactorial_mul_div_factorial {N a b : ℕ} (ha : a ≤ N) (k : ℕ) :
    ((a.descFactorial k : ℝ) * (b.descFactorial k : ℝ)) *
        ((Nat.factorial (N - k) : ℝ) / (Nat.factorial N : ℝ)) =
      (a.descFactorial k : ℝ) * (b.descFactorial k : ℝ) / (N.descFactorial k : ℝ) := by
  by_cases hk : k ≤ a
  · have hkN : k ≤ N := hk.trans ha
    have hfac : (Nat.factorial (N - k) : ℝ) * (N.descFactorial k : ℝ) =
        (Nat.factorial N : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hkN
    have hN_ne : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    have hdesc_ne : (N.descFactorial k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hkN).ne'
    have hdiv : (Nat.factorial (N - k) : ℝ) / (Nat.factorial N : ℝ) =
        1 / (N.descFactorial k : ℝ) := by
      rw [div_eq_div_iff hN_ne hdesc_ne, one_mul, hfac]
    rw [hdiv, mul_one_div]
  · have hlt : a < k := Nat.lt_of_not_ge hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp

/-- Expansion of the `k`-th moment of the rectangular block sum into a double sum over
`S`-valued and `T`-valued `k`-tuples of expectations of coordinate products. -/
theorem integral_pow_sum_permMatrix_block_eq_sum_piFinset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (k : ℕ) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ : Equiv.Perm α, (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ k
        ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)) =
      ∑ i ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∑ j ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
        ∫ σ : Equiv.Perm α, (∏ a : Fin k, (σ⁻¹).permMatrix ℝ (i a) (j a))
          ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)) := by
  let piS : Finset (Fin k → α) := Fintype.piFinset fun _ : Fin k ↦ S
  let piT : Finset (Fin k → α) := Fintype.piFinset fun _ : Fin k ↦ T
  have hexp : ∀ σ : Equiv.Perm α,
      (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ k =
        ∑ i ∈ piS, ∑ j ∈ piT, ∏ a : Fin k, (σ⁻¹).permMatrix ℝ (i a) (j a) := by
    intro σ
    have hprod :
        ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j =
          ∑ p ∈ S ×ˢ T, (σ⁻¹).permMatrix ℝ p.1 p.2 := by
      exact (Finset.sum_product' S T fun i j ↦ (σ⁻¹).permMatrix ℝ i j).symm
    rw [hprod, Finset.sum_pow', ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ (fun a ↦ (p a).1, fun a ↦ (p a).2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ rfl)
    · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      have hp' := Fintype.mem_piFinset.mp hp
      exact ⟨fun a ↦ (Finset.mem_product.mp (hp' a)).1,
        fun a ↦ (Finset.mem_product.mp (hp' a)).2⟩
    · ext a
      · exact congrFun (congrArg Prod.fst h) a
      · exact congrFun (congrArg Prod.snd h) a
    · refine ⟨fun a ↦ (q.1 a, q.2 a), Fintype.mem_piFinset.mpr fun a ↦ ?_, rfl⟩
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hq
      exact Finset.mem_product.mpr ⟨hq.1 a, hq.2 a⟩
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap :
      ∑ i ∈ piS, ∑ σ : Equiv.Perm α, ∑ j ∈ piT, ∏ a : Fin k, (σ⁻¹).permMatrix ℝ (i a) (j a) =
        ∑ i ∈ piS, ∑ j ∈ piT,
          ∑ σ : Equiv.Perm α, ∏ a : Fin k, (σ⁻¹).permMatrix ℝ (i a) (j a) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]

/-- Direct permutation-matrix proof of the partition moment formula via tuple expansion,
`ProbabilityTheory.expectation_prod_permMatrix_inv`, and
`Finpartition.card_filter_ker_finset_eq`. -/
theorem integral_pow_sum_permMatrix_block_via_ker {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (k : ℕ) [MeasurableSpace (Equiv.Perm α)]
    [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ : Equiv.Perm α, (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ k
        ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm α)) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((#S).descFactorial #π.parts : ℝ) * ((#T).descFactorial #π.parts : ℝ) /
          ((Fintype.card α).descFactorial #π.parts : ℝ) := by
  -- Step 1: Expand the k-th power over S^k x T^k and group tuples by kernel partition.
  rw [integral_pow_sum_permMatrix_block_eq_sum_piFinset]
  let piS : Finset (Fin k → α) := Fintype.piFinset fun _ : Fin k ↦ S
  let piT : Finset (Fin k → α) := Fintype.piFinset fun _ : Fin k ↦ T
  simp_rw [expectation_prod_permMatrix_inv]
  rw [Finpartition.sum_fiberwise_ker piS]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  -- Step 2: Evaluate the inner sum over T^k by filtering on matching kernel partition π.
  have hinner_i : ∀ i ∈ piS.filter (fun i ↦ Finpartition.ker i = π),
      ∑ j ∈ piT,
        (if Finpartition.ker i = Finpartition.ker j then
          (Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts) : ℝ) /
            (Nat.factorial (Fintype.card α) : ℝ)
        else 0) =
      (#T).descFactorial #π.parts *
        ((Nat.factorial (Fintype.card α - #π.parts) : ℝ) /
          (Nat.factorial (Fintype.card α) : ℝ)) := by
    intro i hi
    have hki : Finpartition.ker i = π := (Finset.mem_filter.mp hi).2
    rw [Finpartition.sum_fiberwise_ker piT]
    have hinner_j : ∀ κ : Finpartition (Finset.univ : Finset (Fin k)),
        ∑ j ∈ piT with Finpartition.ker j = κ,
          (if Finpartition.ker i = Finpartition.ker j then
            (Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts) : ℝ) /
              (Nat.factorial (Fintype.card α) : ℝ)
          else 0) =
        if π = κ then
          ((#T).descFactorial #π.parts : ℝ) *
            ((Nat.factorial (Fintype.card α - #π.parts) : ℝ) /
              (Nat.factorial (Fintype.card α) : ℝ))
        else 0 := by
      intro κ
      have hterm : ∀ j ∈ piT.filter (fun j ↦ Finpartition.ker j = κ),
          (if Finpartition.ker i = Finpartition.ker j then
            (Nat.factorial (Fintype.card α - #(Finpartition.ker j).parts) : ℝ) /
              (Nat.factorial (Fintype.card α) : ℝ)
          else 0) =
          if π = κ then
            (Nat.factorial (Fintype.card α - #κ.parts) : ℝ) /
              (Nat.factorial (Fintype.card α) : ℝ)
          else 0 := by
        intro j hj
        rw [hki, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      split_ifs with hpk
      · subst hpk
        rw [Finpartition.card_filter_ker_finset_eq T π]
      · rw [mul_zero]
    simp_rw [hinner_j]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Step 3: Multiply by the S^k fiber count and cancel factorials into falling factorials.
  rw [Finset.sum_congr rfl hinner_i, Finset.sum_const, nsmul_eq_mul,
    Finpartition.card_filter_ker_finset_eq S π, ← mul_assoc]
  exact descFactorial_mul_div_factorial S.card_le_univ #π.parts

end BlockMoments

section Witness

/-- Concrete non-vacuity witness on `Fin 3` with `S = T = {0, 1}`, verifying that the
hypergeometric probability at `s = 1` equals `2 / 3` and the second moment of the corner sum
equals `2`. -/
theorem exists_permMatrix_block_hypergeometric_witness :
    ∃ (m : MeasurableSpace (Equiv.Perm (Fin 3))),
      @MeasurableSingletonClass (Equiv.Perm (Fin 3)) m ∧
      let _ := m
      ∃ S T : Finset (Fin 3), S = {0, 1} ∧ T = {0, 1} ∧
        (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin 3)))).real
          {σ : Equiv.Perm (Fin 3) | #(T.filter fun b ↦ σ b ∈ S) = 1} = 2 / 3 ∧
        (TauCeti.Probability.hypergeometricMeasure 3 2 2).real {1} = 2 / 3 ∧
        moment (fun σ : Equiv.Perm (Fin 3) ↦ ∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) 2
          (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin 3)))) = 2 := by
  let m : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have hm : @MeasurableSingletonClass (Equiv.Perm (Fin 3)) m := ⟨fun _ ↦ trivial⟩
  let S : Finset (Fin 3) := {0, 1}
  let T : Finset (Fin 3) := {0, 1}
  have hS : #S = 2 := by decide
  have hT : #T = 2 := by decide
  have hN : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hhyp : (TauCeti.Probability.hypergeometricMeasure 3 2 2).real {1} = 2 / 3 := by
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (by decide : 2 ≤ 3) 1]
    norm_num [Nat.choose]
  refine ⟨m, hm, S, T, rfl, rfl, ?_, hhyp, ?_⟩
  · have hlaw := hasLaw_card_filter_perm_hypergeometricMeasure S T
    have heq := hlaw.measureReal_eq (measurableSet_singleton 1)
    change (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin 3)))).real
        {σ : Equiv.Perm (Fin 3) | #(T.filter fun b ↦ σ b ∈ S) = 1} =
      (TauCeti.Probability.hypergeometricMeasure 3 2 2).real {1} at heq
    rw [heq]
    exact hhyp
  · rw [moment_def]
    simp only [Pi.pow_apply]
    have hlaw := hasLaw_sum_permMatrix_block_hypergeometricMeasure S T
    have hcomp :
        ∫ σ : Equiv.Perm (Fin 3), (∑ i ∈ S, ∑ j ∈ T, (σ⁻¹).permMatrix ℝ i j) ^ 2
            ∂Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
          ∫ x : ℝ, x ^ 2
            ∂((TauCeti.Probability.hypergeometricMeasure 3 2 2).map (Nat.cast : ℕ → ℝ)) := by
      have h :=
        hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
      simpa only [Function.comp_def, hN, hS, hT] using h
    rw [hcomp, TauCeti.Probability.integral_pow_map_cast_hypergeometricMeasure
      (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) 2]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.descFactorial]

end Witness

end ProbabilityTheory
