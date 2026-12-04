/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PrimitiveRect
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Zero-One Tensors, Primitive Box Tensors, and Mode Flattening Matrices

This module develops multi-mode `{0, 1}`-tensors (`PiTensorProduct.IsZeroOneTensor`), combinatorial
box indicator and primitive tensors (`PiTensorProduct.rectTensor`,
`PiTensorProduct.IsPrimitiveTensor`), mode slices (`PiTensorProduct.sliceTensor`), and coordinate
mode flattening matrices (`PiTensorProduct.flatteningMatrix`), bridging coordinate flattening
matrix rank to `PiTensorProduct.flatteningRank` and `PiTensorProduct.tensorRank`. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PiTensorProduct.IsZeroOneTensor`: predicate asserting every entry of a coordinate tensor is `0`
  or `1`.
* `PiTensorProduct.rectTensor`: indicator tensor of a combinatorial product box `∏ i, Q i`.
* `PiTensorProduct.IsPrimitiveTensor`: predicate asserting a tensor equals `rectTensor Q` for
  nonempty factor sets `Q i`.
* `PiTensorProduct.sliceTensor`: mode-`j` coordinate slice obtained by fixing coordinate `j` to `x`.
* `PiTensorProduct.flatteningMatrix`: mode-`j` matricization `Matrix (∀ i : ({j}ᶜ : Set ι), X i)
  (X j) R` whose columns are the mode-`j` slices.

## Main results

* `PiTensorProduct.rectTensor_eq_coordSegreMap`: expresses a box indicator tensor via
  `coordSegreMap` of single-mode indicators.
* `PiTensorProduct.IsPrimitiveTensor.tensorRank_eq_one` and
  `PiTensorProduct.IsZeroOneTensor.isPrimitiveTensor_of_tensorRank_eq_one`: exact rank-`1`
  characterization of primitive `{0, 1}`-tensors over fields.
* `PiTensorProduct.isZeroOne_flatteningMatrix_iff_isZeroOneTensor`,
  `PiTensorProduct.flatteningMatrix_rectTensor`,
  `PiTensorProduct.IsPrimitiveTensor.flatteningMatrix_isPrimitiveRect`, and
  `PiTensorProduct.isPrimitiveTensor_iff_isPrimitiveRect_flatteningMatrix`: flattening bridges for
  `{0, 1}`-valuedness, box indicators, and order-`2` primitivity.
* `PiTensorProduct.rank_flatteningMatrix_eq_flatteningRank`,
  `PiTensorProduct.rank_flatteningMatrix_le_tensorRank`,
  `PiTensorProduct.rank_flatteningMatrix_sliceTensor_le`,
  `PiTensorProduct.eq_zero_of_rank_flatteningMatrix_eq_zero`,
  `PiTensorProduct.rank_flatteningMatrix_le_card`, and
  `PiTensorProduct.rank_flatteningMatrix_fin_le`: rank identification with `flatteningRank`,
  lower bound on `tensorRank`, slice monotonicity, column-cardinality bound, and rank-`0`
  vanishing.

## References

* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  American Mathematical Society, 2011 (`doi:10.1090/gsm/128`).
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012 (`doi:10.1007/978-3-642-28027-6`).

## Tags

tensor, flattening matrix, zero-one tensor, primitive tensor, tensor rank
-/

public section

open scoped BigOperators TensorProduct

namespace PiTensorProduct

section ZeroOneAndPrimitiveTensors

variable {ι ι' : Type*} {X : ι → Type*} {Y : ι' → Type*} {R K : Type*}

/-- A coordinate tensor `T : (∀ i, X i) → R` is a `{0, 1}`-tensor if every entry is `0` or `1`. -/
@[expose] def IsZeroOneTensor [Zero R] [One R] (T : (∀ i, X i) → R) : Prop :=
  ∀ x, T x = 0 ∨ T x = 1

/-- Definitional unfolding of `PiTensorProduct.IsZeroOneTensor`. -/
theorem isZeroOneTensor_def [Zero R] [One R] (T : (∀ i, X i) → R) :
    IsZeroOneTensor T = ∀ x, T x = 0 ∨ T x = 1 := rfl

/-- Pointwise characterization of `PiTensorProduct.IsZeroOneTensor`. -/
theorem isZeroOneTensor_iff [Zero R] [One R] {T : (∀ i, X i) → R} :
    IsZeroOneTensor T ↔ ∀ x, T x = 0 ∨ T x = 1 := Iff.rfl

/-- The zero coordinate tensor is a `{0, 1}`-tensor. -/
theorem isZeroOneTensor_zero [Zero R] [One R] : IsZeroOneTensor (0 : (∀ i, X i) → R) :=
  fun _ ↦ Or.inl rfl

/-- When `1 ≠ 0` in `R`, an entry of a `{0, 1}`-tensor equals `0` iff it is not `1`. -/
theorem IsZeroOneTensor.eq_zero_iff_ne_one [Zero R] [One R] [NeZero (1 : R)]
    {T : (∀ i, X i) → R} (hT : IsZeroOneTensor T) (x : ∀ i, X i) : T x = 0 ↔ T x ≠ 1 :=
  ⟨fun h0 h1 ↦ zero_ne_one (h0.symm.trans h1), (hT x).resolve_right⟩

/-- When `1 ≠ 0` in `R`, an entry of a `{0, 1}`-tensor equals `1` iff it is nonzero. -/
theorem IsZeroOneTensor.eq_one_iff_ne_zero [Zero R] [One R] [NeZero (1 : R)]
    {T : (∀ i, X i) → R} (hT : IsZeroOneTensor T) (x : ∀ i, X i) : T x = 1 ↔ T x ≠ 0 :=
  ⟨fun h1 h0 ↦ one_ne_zero (h1.symm.trans h0), (hT x).resolve_left⟩

/-- Reindexing modes and coordinates via `Equiv.piCongr` preserves `{0, 1}`-valuedness. -/
theorem IsZeroOneTensor.comp_equiv [Zero R] [One R] {T : (∀ i, X i) → R}
    (hT : IsZeroOneTensor T) (e₁ : ι' ≃ ι) (e₂ : ∀ j, Y j ≃ X (e₁ j)) :
    IsZeroOneTensor (T ∘ e₁.piCongr e₂) := fun y ↦ hT (e₁.piCongr e₂ y)

/-- Coordinatewise bijections preserve `{0, 1}`-valuedness. -/
theorem IsZeroOneTensor.comp_piCongrRight [Zero R] [One R] {T : (∀ i, X i) → R}
    (hT : IsZeroOneTensor T) {Y : ι → Type*} (e : ∀ i, Y i ≃ X i) :
    IsZeroOneTensor (fun y ↦ T (fun i ↦ e i (y i))) := fun y ↦ hT (fun i ↦ e i (y i))

/-- The coordinate box indicator tensor `rectTensor Q` of a product box `∏ i, Q i`, taking value
`1` when `∀ i, x i ∈ Q i` and `0` otherwise. -/
@[expose] noncomputable def rectTensor [Zero R] [One R] (Q : ∀ i, Set (X i)) :
    (∀ i, X i) → R :=
  fun x ↦ if (Classical.propDecidable (∀ i, x i ∈ Q i)).decide then 1 else 0

/-- Definitional unfolding of `PiTensorProduct.rectTensor`. -/
theorem rectTensor_def [Zero R] [One R] (Q : ∀ i, Set (X i)) :
    rectTensor (R := R) Q =
      fun x ↦ if (Classical.propDecidable (∀ i, x i ∈ Q i)).decide then 1 else 0 := rfl

/-- `rectTensor Q` evaluates to `1` on tuples inside the product box `∏ i, Q i`. -/
@[simp]
theorem rectTensor_apply_of_mem [Zero R] [One R] {Q : ∀ i, Set (X i)} {x : ∀ i, X i}
    (hx : ∀ i, x i ∈ Q i) : rectTensor (R := R) Q x = 1 := by simp [rectTensor_def, hx]

/-- `rectTensor Q` evaluates to `0` on tuples outside the product box `∏ i, Q i`. -/
theorem rectTensor_apply_of_not_mem [Zero R] [One R] {Q : ∀ i, Set (X i)} {x : ∀ i, X i}
    (hx : ¬ ∀ i, x i ∈ Q i) : rectTensor (R := R) Q x = 0 := by simp [rectTensor_def, hx]

/-- Every box indicator tensor `rectTensor Q` is a `{0, 1}`-tensor. -/
theorem isZeroOneTensor_rectTensor [Zero R] [One R] (Q : ∀ i, Set (X i)) :
    IsZeroOneTensor (rectTensor (R := R) Q) := fun x ↦ by
  classical
  exact if hx : ∀ i, x i ∈ Q i then Or.inr (rectTensor_apply_of_mem hx)
    else Or.inl (rectTensor_apply_of_not_mem hx)

/-- If any factor `Q i` is empty, `rectTensor Q` vanishes identically. -/
theorem rectTensor_eq_zero_of_empty [Zero R] [One R] {Q : ∀ i, Set (X i)} {i : ι}
    (hi : Q i = ∅) : rectTensor (R := R) Q = 0 := by
  ext x
  exact rectTensor_apply_of_not_mem fun hx ↦ by simpa [hi] using hx i

/-- Pulling back `rectTensor Q` along `Equiv.piCongr` pulls back each factor set. -/
theorem rectTensor_comp_equiv [Zero R] [One R] (Q : ∀ i, Set (X i))
    (e₁ : ι' ≃ ι) (e₂ : ∀ j, Y j ≃ X (e₁ j)) :
    rectTensor (R := R) Q ∘ e₁.piCongr e₂ =
      rectTensor (R := R) (fun j ↦ (e₂ j) ⁻¹' Q (e₁ j)) := by
  ext y
  have hiff : (∀ i, (e₁.piCongr e₂ y) i ∈ Q i) ↔ ∀ j, y j ∈ (e₂ j) ⁻¹' Q (e₁ j) :=
    ⟨fun h j ↦ by simpa [Equiv.piCongr_apply_apply] using h (e₁ j), fun h i ↦ by
      rw [← e₁.apply_symm_apply i, Equiv.piCongr_apply_apply]; exact h (e₁.symm i)⟩
  by_cases hy : ∀ j, y j ∈ (e₂ j) ⁻¹' Q (e₁ j)
  · simp [Function.comp_apply, rectTensor_apply_of_mem (hiff.mpr hy), rectTensor_apply_of_mem hy]
  · simp [Function.comp_apply, rectTensor_apply_of_not_mem (mt hiff.mp hy),
      rectTensor_apply_of_not_mem hy]

/-- Pulling back `rectTensor Q` along coordinatewise bijections pulls back each factor set. -/
theorem rectTensor_comp_piCongrRight [Zero R] [One R] (Q : ∀ i, Set (X i))
    {Y : ι → Type*} (e : ∀ i, Y i ≃ X i) :
    (fun y ↦ rectTensor (R := R) Q (fun i ↦ e i (y i))) =
      rectTensor (R := R) (fun i ↦ (e i) ⁻¹' Q i) := rectTensor_comp_equiv Q (Equiv.refl ι) e

/-- Every box indicator tensor `rectTensor Q` coincides with the coordinate Segre product
`coordSegreMap` of the single-mode indicator functions `1_{Q i}`. -/
theorem rectTensor_eq_coordSegreMap [Fintype ι] [CommSemiring R] (Q : ∀ i, Set (X i)) :
    rectTensor (R := R) Q =
      coordSegreMap R X fun i a ↦ if (Classical.propDecidable (a ∈ Q i)).decide then 1 else 0 := by
  ext x; rw [coordSegreMap_apply]
  by_cases hx : ∀ i, x i ∈ Q i
  · rw [rectTensor_apply_of_mem hx]; exact (Finset.prod_eq_one fun i _ ↦ by simp [hx i]).symm
  · rw [rectTensor_apply_of_not_mem hx]; push Not at hx; obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- A tensor `P : (∀ i, X i) → R` is primitive if it is the indicator tensor `rectTensor Q` of a
combinatorial box `∏ i, Q i` with every side `Q i` nonempty. -/
@[expose] def IsPrimitiveTensor [Zero R] [One R] (P : (∀ i, X i) → R) : Prop :=
  ∃ Q : ∀ i, Set (X i), (∀ i, (Q i).Nonempty) ∧ P = rectTensor Q

/-- Definitional unfolding of `PiTensorProduct.IsPrimitiveTensor`. -/
theorem isPrimitiveTensor_def [Zero R] [One R] (P : (∀ i, X i) → R) :
    IsPrimitiveTensor P =
      (∃ Q : ∀ i, Set (X i), (∀ i, (Q i).Nonempty) ∧ P = rectTensor Q) := rfl

/-- Logical equivalence unfolding `PiTensorProduct.IsPrimitiveTensor`. -/
@[simp, grind =]
theorem isPrimitiveTensor_iff [Zero R] [One R] {P : (∀ i, X i) → R} :
    IsPrimitiveTensor P ↔ ∃ Q : ∀ i, Set (X i), (∀ i, (Q i).Nonempty) ∧ P = rectTensor Q := Iff.rfl

/-- Every box indicator tensor with nonempty sides is primitive. -/
theorem isPrimitiveTensor_rectTensor [Zero R] [One R] {Q : ∀ i, Set (X i)}
    (hQ : ∀ i, (Q i).Nonempty) : IsPrimitiveTensor (rectTensor (R := R) Q) := ⟨Q, hQ, rfl⟩

/-- Every primitive tensor is a `{0, 1}`-tensor. -/
theorem IsPrimitiveTensor.isZeroOneTensor [Zero R] [One R] {P : (∀ i, X i) → R}
    (hP : IsPrimitiveTensor P) : IsZeroOneTensor P := by
  obtain ⟨Q, _, rfl⟩ := hP; exact isZeroOneTensor_rectTensor Q

/-- When `1 ≠ 0` in `R`, every primitive tensor is nonzero. -/
theorem IsPrimitiveTensor.ne_zero [Zero R] [One R] [NeZero (1 : R)] {P : (∀ i, X i) → R}
    (hP : IsPrimitiveTensor P) : P ≠ 0 := by
  obtain ⟨Q, hQ, rfl⟩ := hP; choose x hx using hQ; intro h0
  have h1 : rectTensor (R := R) Q x = 1 := rectTensor_apply_of_mem hx; rw [h0] at h1
  exact zero_ne_one h1

/-- Reindexing along `Equiv.piCongr` preserves tensor primitivity. -/
theorem IsPrimitiveTensor.comp_equiv [Zero R] [One R] {P : (∀ i, X i) → R}
    (hP : IsPrimitiveTensor P) (e₁ : ι' ≃ ι) (e₂ : ∀ j, Y j ≃ X (e₁ j)) :
    IsPrimitiveTensor (P ∘ e₁.piCongr e₂) := by
  obtain ⟨Q, hQ, rfl⟩ := hP
  refine ⟨fun j ↦ (e₂ j) ⁻¹' Q (e₁ j), fun j ↦ ?_, rectTensor_comp_equiv Q e₁ e₂⟩
  obtain ⟨a, ha⟩ := hQ (e₁ j); exact ⟨(e₂ j).symm a, by simpa using ha⟩

private theorem isPrimitiveTensor_of_comp_equiv [Zero R] [One R] {P : (∀ i, X i) → R}
    (e₁ : ι' ≃ ι) (e₂ : ∀ j, Y j ≃ X (e₁ j))
    (hP : IsPrimitiveTensor (P ∘ e₁.piCongr e₂)) : IsPrimitiveTensor P := by
  classical
  obtain ⟨Q', hQ', hPeq⟩ := hP; let Φ := e₁.piCongr e₂
  let Q : ∀ i, Set (X i) := fun i ↦ {a : X i | ∃ y : ∀ j, Y j, Φ y i = a ∧ ∀ j, y j ∈ Q' j}
  choose y₀ hy₀ using hQ'
  refine ⟨Q, fun i ↦ ⟨Φ y₀ i, y₀, rfl, hy₀⟩, funext fun x ↦ ?_⟩
  have hPx : P x = rectTensor (R := R) Q' (Φ.symm x) := by
    conv_lhs => rw [← Equiv.apply_symm_apply Φ x]
    exact congrFun hPeq (Φ.symm x)
  have hiff : (∀ j, Φ.symm x j ∈ Q' j) ↔ ∀ i, x i ∈ Q i := by
    refine ⟨fun h i ↦ ⟨Φ.symm x, by simp, h⟩, fun h j ↦ ?_⟩
    obtain ⟨y, hy1, hy2⟩ := h (e₁ j)
    have h1 : e₂ j (y j) = x (e₁ j) := by simpa [Φ, Equiv.piCongr_apply_apply] using hy1
    have h2 : Φ.symm x j = y j := by simp [Φ, Equiv.piCongr_symm_apply, ← h1]
    exact h2 ▸ hy2 j
  by_cases hx : ∀ j, Φ.symm x j ∈ Q' j
  · rw [hPx, rectTensor_apply_of_mem hx, rectTensor_apply_of_mem (hiff.mp hx)]
  · rw [hPx, rectTensor_apply_of_not_mem hx, rectTensor_apply_of_not_mem (mt hiff.mpr hx)]

/-- Reindexing along `Equiv.piCongr` preserves and reflects tensor primitivity. -/
theorem isPrimitiveTensor_comp_equiv [Zero R] [One R] (P : (∀ i, X i) → R)
    (e₁ : ι' ≃ ι) (e₂ : ∀ j, Y j ≃ X (e₁ j)) :
    IsPrimitiveTensor (P ∘ e₁.piCongr e₂) ↔ IsPrimitiveTensor P :=
  ⟨isPrimitiveTensor_of_comp_equiv e₁ e₂, fun h ↦ h.comp_equiv e₁ e₂⟩

/-- Coordinatewise bijections preserve tensor primitivity. -/
theorem IsPrimitiveTensor.comp_piCongrRight [Zero R] [One R] {P : (∀ i, X i) → R}
    (hP : IsPrimitiveTensor P) {Y : ι → Type*} (e : ∀ i, Y i ≃ X i) :
    IsPrimitiveTensor (fun y ↦ P (fun i ↦ e i (y i))) := hP.comp_equiv (Equiv.refl ι) e

/-- Over a field `K` and nonempty finite index set `ι`, every primitive tensor has CP tensor rank
equal to `1`. -/
theorem IsPrimitiveTensor.tensorRank_eq_one [Finite ι] [Nonempty ι] [∀ i, Finite (X i)]
    [Field K] {P : (∀ i, X i) → K} (hP : IsPrimitiveTensor P) :
    tensorRank K (fun i ↦ X i → K) ((piFunEquiv X).symm P) = 1 := by
  cases nonempty_fintype ι; obtain ⟨Q, hQ, rfl⟩ := hP
  let f : ∀ i, X i → K := fun i a ↦ if (Classical.propDecidable (a ∈ Q i)).decide then 1 else 0
  refine tensorRank_eq_one_iff.mpr ?_
  rw [rectTensor_eq_coordSegreMap Q, piFunEquiv_symm_coordSegreMap]
  refine ⟨f, fun i h0 ↦ ?_, rfl⟩
  obtain ⟨a, ha⟩ := hQ i; have ha1 : f i a = 1 := by simp [f, ha]
  rw [h0] at ha1; exact zero_ne_one ha1

/-- Over a field `K` and a nonempty finite index set `ι`, any `{0, 1}`-tensor whose CP tensor rank
equals `1` is primitive. -/
theorem IsZeroOneTensor.isPrimitiveTensor_of_tensorRank_eq_one [Finite ι] [Nonempty ι]
    [∀ i, Finite (X i)] [Field K] {T : (∀ i, X i) → K} (hT : IsZeroOneTensor T)
    (hr : tensorRank K (fun i ↦ X i → K) ((piFunEquiv X).symm T) = 1) :
    IsPrimitiveTensor T := by
  classical
  cases nonempty_fintype ι
  -- Step 1: Extract a rank-1 pure-tensor factorization and a nonzero base tuple `x₀`.
  obtain ⟨f, hf, hftprod⟩ := tensorRank_eq_one_iff.mp hr
  have hT_eq : T = coordSegreMap K X f := by
    simpa using (congrArg (piFunEquiv (R := K) X) hftprod).symm
  have hfnz : ∀ i, ∃ a : X i, f i a ≠ 0 := fun i ↦ by by_contra! hall; exact hf i (funext hall)
  choose x₀ hx₀ using hfnz
  have hTx₀ : T x₀ = 1 := (hT x₀).resolve_left <| by
    rw [hT_eq, coordSegreMap_apply]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx₀ i
  -- Step 2: Every nonzero value of `f i` must equal `f i (x₀ i)` since `T` is `{0, 1}`-valued.
  have hconst : ∀ (i : ι) (a : X i), f i a ≠ 0 → f i a = f i (x₀ i) := fun i a hfa ↦ by
    let x' : ∀ k, X k := Function.update x₀ i a
    have hTx'1 : T x' = 1 := (hT x').resolve_left <| by
      rw [hT_eq, coordSegreMap_apply]; refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      by_cases hk : k = i
      · subst hk; simpa [x'] using hfa
      · simpa [x', hk] using hx₀ k
    have hratio : coordSegreMap K X f x' / coordSegreMap K X f x₀ = f i a / f i (x₀ i) := by
      simp only [coordSegreMap_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (x' k)) (Finset.mem_univ i)]
      conv_lhs => arg 2; rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (x₀ k))
        (Finset.mem_univ i)]
      have heq_erase : (∏ k ∈ Finset.univ.erase i, f k (x' k)) =
          ∏ k ∈ Finset.univ.erase i, f k (x₀ k) := Finset.prod_congr rfl fun k hk ↦ by
        rw [show x' k = x₀ k from Function.update_of_ne (Finset.ne_of_mem_erase hk) a x₀]
      rw [heq_erase, show x' i = a from Function.update_self i a x₀]
      exact mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx₀ k)
    rw [← hT_eq, hTx'1, hTx₀, div_one] at hratio
    exact (div_eq_one_iff_eq (hx₀ i)).mp hratio.symm
  -- Step 3: Conclude `T = rectTensor (fun i ↦ {a | f i a ≠ 0})`.
  refine ⟨fun i ↦ {a : X i | f i a ≠ 0}, fun i ↦ ⟨x₀ i, hx₀ i⟩, funext fun x ↦ ?_⟩
  by_cases hx : ∀ i, f i (x i) ≠ 0
  · rw [rectTensor_apply_of_mem hx, hT_eq, coordSegreMap_apply,
      Finset.prod_congr rfl fun i _ ↦ hconst i (x i) (hx i),
      ← coordSegreMap_apply (R := K), ← hT_eq, hTx₀]
  · rw [rectTensor_apply_of_not_mem hx, hT_eq, coordSegreMap_apply]
    push Not at hx; obtain ⟨i, hi⟩ := hx; exact Finset.prod_eq_zero (Finset.mem_univ i) hi

end ZeroOneAndPrimitiveTensors

section SlicesAndFlatteningBridge

variable {ι : Type*} {X : ι → Type*} {R K : Type*}

/-- The mode-`j` slice of `T : (∀ i, X i) → R` at `x : X j`, obtained by fixing coordinate `j` to
`x` via `Function.subtypeNeLift`. -/
@[expose] def sliceTensor [DecidableEq ι] (j : ι) (T : (∀ i, X i) → R) (x : X j) :
    (∀ i : ({j}ᶜ : Set ι), X i) → R := fun y ↦ T (Function.subtypeNeLift j y x)

/-- Definitional unfolding of `PiTensorProduct.sliceTensor`. -/
theorem sliceTensor_def [DecidableEq ι] (j : ι) (T : (∀ i, X i) → R) (x : X j) :
    sliceTensor j T x = fun y ↦ T (Function.subtypeNeLift j y x) := rfl

/-- Pointwise evaluation of `PiTensorProduct.sliceTensor`. -/
@[simp, grind =]
theorem sliceTensor_apply [DecidableEq ι] (j : ι) (T : (∀ i, X i) → R)
    (x : X j) (y : ∀ i : ({j}ᶜ : Set ι), X i) :
    sliceTensor j T x y = T (Function.subtypeNeLift j y x) := rfl

/-- Every slice of the zero tensor is zero. -/
@[simp]
theorem sliceTensor_zero [DecidableEq ι] [Zero R] (j : ι) (x : X j) :
    sliceTensor j (0 : (∀ i, X i) → R) x = 0 := rfl

/-- Mode slicing commutes with tensor addition. -/
@[simp]
theorem sliceTensor_add [DecidableEq ι] [Add R] (j : ι) (T₁ T₂ : (∀ i, X i) → R)
    (x : X j) : sliceTensor j (T₁ + T₂) x = sliceTensor j T₁ x + sliceTensor j T₂ x := rfl

/-- Mode slicing commutes with tensor negation. -/
@[simp]
theorem sliceTensor_neg [DecidableEq ι] [Neg R] (j : ι) (T : (∀ i, X i) → R) (x : X j) :
    sliceTensor j (-T) x = -sliceTensor j T x := rfl

/-- Mode slicing commutes with finite sums. -/
@[simp]
theorem sliceTensor_sum [DecidableEq ι] [AddCommMonoid R] {α : Type*} (s : Finset α)
    (j : ι) (f : α → (∀ i, X i) → R) (x : X j) : sliceTensor j (∑ a ∈ s, f a) x =
      ∑ a ∈ s, sliceTensor j (f a) x := by ext y; simp [sliceTensor_apply]

/-- Every mode slice of a `{0, 1}`-tensor is a `{0, 1}`-tensor. -/
theorem IsZeroOneTensor.sliceTensor [DecidableEq ι] [Zero R] [One R] {T : (∀ i, X i) → R}
    (hT : IsZeroOneTensor T) (j : ι) (x : X j) : IsZeroOneTensor (sliceTensor j T x) :=
  fun y ↦ hT (Function.subtypeNeLift j y x)

/-- The mode-`j` flattening matrix of `T : (∀ i, X i) → R`, whose `(y, x)` entry is the `y`-th
coordinate of the `x`-th mode-`j` slice `sliceTensor j T x`. -/
@[expose] def flatteningMatrix [DecidableEq ι] (j : ι) (T : (∀ i, X i) → R) :
    Matrix (∀ i : ({j}ᶜ : Set ι), X i) (X j) R := Matrix.of fun y x ↦ sliceTensor j T x y

/-- Definitional unfolding of `PiTensorProduct.flatteningMatrix`. -/
theorem flatteningMatrix_def [DecidableEq ι] (j : ι) (T : (∀ i, X i) → R) :
    flatteningMatrix j T = Matrix.of fun y x ↦ sliceTensor j T x y := rfl

/-- Entrywise evaluation of `PiTensorProduct.flatteningMatrix`. -/
@[simp, grind =]
theorem flatteningMatrix_apply [DecidableEq ι] (j : ι) (T : (∀ i, X i) → R)
    (y : ∀ i : ({j}ᶜ : Set ι), X i) (x : X j) :
    flatteningMatrix j T y x = sliceTensor j T x y := rfl

/-- The mode-`j` flattening matrix of `0` is `0`. -/
@[simp]
theorem flatteningMatrix_zero [DecidableEq ι] [Zero R] (j : ι) :
    flatteningMatrix j (0 : (∀ i, X i) → R) = 0 := rfl

/-- Mode flattening commutes with tensor addition. -/
@[simp]
theorem flatteningMatrix_add [DecidableEq ι] [Add R] (j : ι) (T₁ T₂ : (∀ i, X i) → R) :
    flatteningMatrix j (T₁ + T₂) = flatteningMatrix j T₁ + flatteningMatrix j T₂ := rfl

/-- Mode flattening commutes with tensor negation. -/
@[simp]
theorem flatteningMatrix_neg [DecidableEq ι] [Neg R] (j : ι) (T : (∀ i, X i) → R) :
    flatteningMatrix j (-T) = -flatteningMatrix j T := rfl

/-- Mode flattening commutes with finite sums. -/
@[simp]
theorem flatteningMatrix_sum [DecidableEq ι] [AddCommMonoid R] {α : Type*} (s : Finset α)
    (j : ι) (f : α → (∀ i, X i) → R) :
    flatteningMatrix j (∑ a ∈ s, f a) = ∑ a ∈ s, flatteningMatrix j (f a) := by
  ext y x; simp [flatteningMatrix_apply, Matrix.sum_apply]

/-- `flatteningMatrix j T` is a `{0, 1}`-matrix if and only if `T` is a `{0, 1}`-tensor. -/
theorem isZeroOne_flatteningMatrix_iff_isZeroOneTensor [DecidableEq ι] [Zero R] [One R]
    (j : ι) (T : (∀ i, X i) → R) : (flatteningMatrix j T).IsZeroOne ↔ IsZeroOneTensor T := by
  refine ⟨fun h z ↦ ?_, fun h y x ↦ h (Function.subtypeNeLift j y x)⟩
  have hlift : Function.subtypeNeLift j (fun i : ({j}ᶜ : Set ι) ↦ z i) (z j) = z := by
    rw [Function.subtypeNeLift_restriction_eq_update, Function.update_eq_self]
  simpa [hlift] using h (fun i : ({j}ᶜ : Set ι) ↦ z i) (z j)

/-- Flattening a box indicator tensor `rectTensor Q` along mode `j` produces the combinatorial
rectangle indicator matrix with row box `{y | ∀ i ≠ j, y i ∈ Q i}` and column factor `Q j`. -/
theorem flatteningMatrix_rectTensor [DecidableEq ι] [Zero R] [One R] (j : ι)
    (Q : ∀ i, Set (X i)) :
    flatteningMatrix j (rectTensor (R := R) Q) =
      Matrix.rectMatrix {y : ∀ i : ({j}ᶜ : Set ι), X i | ∀ i, y i ∈ Q i.1} (Q j) := by
  ext y x; rw [flatteningMatrix_apply, sliceTensor_apply]
  have hiff : (∀ i, Function.subtypeNeLift j y x i ∈ Q i) ↔
      (∀ i : ({j}ᶜ : Set ι), y i ∈ Q i.1) ∧ x ∈ Q j := by
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hy, hx⟩ i ↦ ?_⟩
    · simpa [Function.subtypeNeLift_coe] using h i.1
    · simpa [Function.subtypeNeLift_compl_self] using h j
    · by_cases hi : i = j
      · subst hi; rw [Function.subtypeNeLift_compl_self]; exact hx
      · rw [Function.subtypeNeLift_compl_of_ne j y x i hi]; exact hy ⟨i, hi⟩
  by_cases hy : (∀ i : ({j}ᶜ : Set ι), y i ∈ Q i.1) ∧ x ∈ Q j
  · rw [rectTensor_apply_of_mem (hiff.mpr hy), Matrix.rectMatrix_apply_of_mem hy.1 hy.2]
  · rw [rectTensor_apply_of_not_mem (mt hiff.mp hy), Matrix.rectMatrix_apply_of_not_mem hy]

/-- Every mode flattening matrix of a primitive tensor is a primitive rectangle matrix. -/
theorem IsPrimitiveTensor.flatteningMatrix_isPrimitiveRect [DecidableEq ι] [Zero R] [One R]
    (j : ι) {P : (∀ i, X i) → R} (hP : IsPrimitiveTensor P) :
    (flatteningMatrix j P).IsPrimitiveRect := by
  obtain ⟨Q, hQ, rfl⟩ := hP; choose y₀ hy₀ using fun i : ({j}ᶜ : Set ι) ↦ hQ i.1
  exact Matrix.isPrimitiveRect_iff.mpr ⟨_, Q j, ⟨y₀, hy₀⟩, hQ j, flatteningMatrix_rectTensor j Q⟩

private theorem subsingleton_compl_singleton_of_card_eq_two [Fintype ι]
    (hι : Fintype.card ι = 2) (j : ι) :
    Subsingleton ({j}ᶜ : Set ι) ∧ Nonempty ({j}ᶜ : Set ι) := by
  classical
  have hcard : Fintype.card ({j}ᶜ : Set ι) = 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, hι]
  exact ⟨Fintype.card_le_one_iff_subsingleton.mp hcard.le, Fintype.card_pos_iff.mp (by omega)⟩

/-- When `Fintype.card ι = 2`, a tensor `P` is primitive if and only if its mode-`j` flattening
matrix is primitive. -/
theorem isPrimitiveTensor_iff_isPrimitiveRect_flatteningMatrix [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2) (j : ι) [Zero R] [One R] (P : (∀ i, X i) → R) :
    IsPrimitiveTensor P ↔ (flatteningMatrix j P).IsPrimitiveRect := by
  refine ⟨IsPrimitiveTensor.flatteningMatrix_isPrimitiveRect j, fun hM ↦ ?_⟩
  -- Step 1: Identify the singleton complementary mode `k₀` and extract rectangle factors `A, B`.
  obtain ⟨_, ⟨k₀⟩⟩ := subsingleton_compl_singleton_of_card_eq_two hι j
  obtain ⟨A, B, ⟨y₀, hy₀⟩, hB, hM_eq⟩ := Matrix.isPrimitiveRect_iff.mp hM
  -- Step 2: Reconstruct mode factors `Q i` matching `B` at mode `j` and the image of `A` on `k₀`.
  let Q : ∀ i, Set (X i) := fun i ↦
    if hi : i = j then (hi ▸ B) else {a : X i | ∃ y ∈ A, y ⟨i, hi⟩ = a}
  have hQ_ne : ∀ (i : ({j}ᶜ : Set ι)) (a : X i.1), a ∈ Q i.1 ↔ ∃ y ∈ A, y i = a := fun i a ↦ by
    dsimp only [Q]; split_ifs with h
    · exact absurd h i.2
    · rfl
  have hQ_eq : Q j = B := by simp [Q]
  refine ⟨Q, fun i ↦ ?_, funext fun z ↦ ?_⟩
  · by_cases hi : i = j
    · subst hi; rwa [hQ_eq]
    · exact ⟨y₀ ⟨i, hi⟩, (hQ_ne ⟨i, hi⟩ _).mpr ⟨y₀, hy₀, rfl⟩⟩
  · -- Step 3: Compare `P z` against `rectTensor Q z` using the complementary mode restriction.
    have hlift : Function.subtypeNeLift j (fun i : ({j}ᶜ : Set ι) ↦ z i) (z j) = z := by
      rw [Function.subtypeNeLift_restriction_eq_update, Function.update_eq_self]
    have hmat := congrFun (congrFun hM_eq (fun i : ({j}ᶜ : Set ι) ↦ z i)) (z j)
    rw [flatteningMatrix_apply, sliceTensor_apply, hlift] at hmat
    have hzA : (fun i : ({j}ᶜ : Set ι) ↦ z i) ∈ A ↔ ∀ i : ({j}ᶜ : Set ι), z i ∈ Q i.1 := by
      refine ⟨fun hz i ↦ (hQ_ne i (z i)).mpr ⟨_, hz, rfl⟩, fun hz ↦ ?_⟩
      obtain ⟨y', hy'A, hy'eq⟩ := (hQ_ne k₀ (z k₀)).mp (hz k₀)
      exact (funext fun i ↦ by rw [Subsingleton.elim i k₀, hy'eq] :
        (fun i : ({j}ᶜ : Set ι) ↦ z i) = y') ▸ hy'A
    have hiff : (∀ i, z i ∈ Q i) ↔ (fun i : ({j}ᶜ : Set ι) ↦ z i) ∈ A ∧ z j ∈ B := by
      rw [hzA]; refine ⟨fun h ↦ ⟨fun i ↦ h i, hQ_eq ▸ h j⟩, fun ⟨hc, hj⟩ i ↦ ?_⟩
      by_cases hi : i = j
      · subst hi; rwa [hQ_eq]
      · exact hc ⟨i, hi⟩
    by_cases hcond : (fun i : ({j}ᶜ : Set ι) ↦ z i) ∈ A ∧ z j ∈ B
    · rw [hmat, Matrix.rectMatrix_apply_of_mem hcond.1 hcond.2,
        rectTensor_apply_of_mem (hiff.mpr hcond)]
    · rw [hmat, Matrix.rectMatrix_apply_of_not_mem hcond,
        rectTensor_apply_of_not_mem (mt hiff.mp hcond)]

private noncomputable def evalDualFunEquiv {α K : Type*} [Fintype α] [DecidableEq α] [Field K] :
    (α → K) ≃ₗ[K] Module.Dual K (α → K) where
  toFun v := ∑ x : α, v x • LinearMap.proj x
  invFun φ := fun x ↦ φ (Pi.single x 1)
  map_add' _ _ := by ext f; simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext f; simp [Finset.smul_sum, mul_smul]
  left_inv v := by ext x; simp [LinearMap.sum_apply, Pi.single_apply]
  right_inv φ := LinearMap.ext fun f ↦ by
    have hrepr : f = ∑ x : α, f x • Pi.single x (1 : K) := by ext y; simp [Pi.single_apply]
    conv_rhs => rw [hrepr]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      map_sum, map_smul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem evalDualFunEquiv_apply {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (v f : α → K) : evalDualFunEquiv v f = ∑ x : α, v x * f x := by
  simp [evalDualFunEquiv, LinearMap.sum_apply]

/-- The linear rank of the mode-`j` flattening matrix `flatteningMatrix j T` equals the
coordinate-free flattening rank `flatteningRank K (fun i ↦ X i → K) j ((piFunEquiv X).symm T)`. -/
theorem rank_flatteningMatrix_eq_flatteningRank [Finite ι] [DecidableEq ι] [∀ i, Finite (X i)]
    (j : ι) [Fintype (X j)] [Field K] (T : (∀ i, X i) → K) : (flatteningMatrix j T).rank =
      flatteningRank K (fun i ↦ X i → K) j ((piFunEquiv X).symm T) := by
  classical
  cases nonempty_fintype ι
  let eDom : (X j → K) ≃ₗ[K] Module.Dual K (X j → K) := evalDualFunEquiv
  let eCodom : (⨂[K] i : ({j}ᶜ : Set ι), (X i → K)) ≃ₗ[K] ((∀ i : ({j}ᶜ : Set ι), X i) → K) :=
    piFunEquiv (R := K) (fun i : ({j}ᶜ : Set ι) ↦ X i)
  -- Step 1: Show by `PiTensorProduct.induction_on` that conjugation by `eDom` and `eCodom`
  -- turns `modeFlattening` into `Matrix.mulVecLin (flatteningMatrix j T)`.
  have hcomp_tprod : ∀ (U : ⨂[K] i, (X i → K)),
      eCodom.toLinearMap ∘ₗ modeFlattening K (fun i ↦ X i → K) j U ∘ₗ eDom.toLinearMap =
        (flatteningMatrix j (piFunEquiv X U)).mulVecLin := by
    intro U; induction U using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      refine LinearMap.ext fun v ↦ funext fun y ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, modeFlattening_smul,
        LinearMap.smul_apply, modeFlattening_tprod, map_smul, Pi.smul_apply, smul_eq_mul,
        eCodom, piFunEquiv_tprod_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        flatteningMatrix_apply, sliceTensor_apply]
      change c * (eDom v (f j) * ∏ i : ({j}ᶜ : Set ι), f i.1 (y i)) =
        ∑ x : X j, (c * ∏ i : ι, f i (Function.subtypeNeLift j y x i)) * v x
      rw [evalDualFunEquiv_apply]
      have hprod : ∀ x : X j, (∏ i : ι, f i (Function.subtypeNeLift j y x i)) =
          f j x * ∏ i : ({j}ᶜ : Set ι), f i.1 (y i) := fun x ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.subtypeNeLift_compl_self]; congr 1; symm
        exact Finset.prod_bij (fun i _ ↦ i.1)
          (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ congrArg (f i.1) (Function.subtypeNeLift_coe j y x i).symm)
      simp_rw [hprod, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | add U₁ U₂ ih₁ ih₂ =>
      simp only [modeFlattening_add, LinearMap.add_comp, LinearMap.comp_add, ih₁, ih₂,
        map_add, flatteningMatrix_add]
  -- Step 2: Conclude equality of range finranks since `eDom` and `eCodom` are linear equivalences.
  have hcomp := hcomp_tprod ((piFunEquiv X).symm T); rw [LinearEquiv.apply_symm_apply] at hcomp
  rw [Matrix.rank, ← hcomp, flatteningRank_def, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]; exact LinearEquiv.finrank_map_eq eCodom _

/-- The linear rank of the mode-`j` flattening matrix `flatteningMatrix j T` is bounded above by the
CP tensor rank of `(piFunEquiv X).symm T`. -/
theorem rank_flatteningMatrix_le_tensorRank [Finite ι] [DecidableEq ι] [∀ i, Finite (X i)]
    (j : ι) [Fintype (X j)] [Field K] (T : (∀ i, X i) → K) :
    (flatteningMatrix j T).rank ≤
      tensorRank K (fun i ↦ X i → K) ((piFunEquiv X).symm T) := by
  have : Nonempty ι := ⟨j⟩; rw [rank_flatteningMatrix_eq_flatteningRank j T]
  exact flatteningRank_le_tensorRank j ((piFunEquiv X).symm T)

private def sliceRowLift [DecidableEq ι] (l : ι) (j : ({l}ᶜ : Set ι)) (x : X l)
    (y' : ∀ i : ({j}ᶜ : Set ({l}ᶜ : Set ι)), X i.1) : ∀ i : ({j.1}ᶜ : Set ι), X i := fun i ↦
  if hi : i.1 = l then (hi.symm ▸ x)
  else y' ⟨⟨i.1, hi⟩, fun h ↦ i.2 (congrArg Subtype.val h)⟩

private theorem flatteningMatrix_sliceTensor_eq_submatrix [DecidableEq ι] (l : ι)
    (j : ({l}ᶜ : Set ι)) (T : (∀ i, X i) → R) (x : X l) :
    flatteningMatrix j (sliceTensor l T x) =
      (flatteningMatrix j.1 T).submatrix (sliceRowLift l j x) id := by
  ext y' z; simp only [flatteningMatrix_apply, sliceTensor_apply, Matrix.submatrix_apply, id_eq]
  congr 1; ext i
  by_cases h1 : i = j.1
  · subst h1; rw [Function.subtypeNeLift_compl_self,
      Function.subtypeNeLift_compl_of_ne l _ x j.1 j.2, Function.subtypeNeLift_compl_self]
  · rw [Function.subtypeNeLift_compl_of_ne j.1 _ z i h1]
    by_cases h2 : i = l
    · subst h2; rw [Function.subtypeNeLift_compl_self]; dsimp [sliceRowLift]; simp
    · rw [Function.subtypeNeLift_compl_of_ne l _ x i h2]
      have hij : (⟨i, h2⟩ : ({l}ᶜ : Set ι)) ≠ j := fun h ↦ h1 (congrArg Subtype.val h)
      rw [Function.subtypeNeLift_coe (M := fun k : ({l}ᶜ : Set ι) ↦ X k.1)
        j y' z ⟨⟨i, h2⟩, hij⟩]; dsimp [sliceRowLift]; simp [h2]

/-- Mode slicing along `l` does not increase the flattening matrix rank in any remaining mode
`j : ({l}ᶜ : Set ι)`. -/
theorem rank_flatteningMatrix_sliceTensor_le [DecidableEq ι] (l : ι) (j : ({l}ᶜ : Set ι))
    [Fintype (X j.1)] [Field K] (T : (∀ i, X i) → K) (x : X l) :
    (flatteningMatrix j (sliceTensor l T x)).rank ≤ (flatteningMatrix j.1 T).rank := by
  rw [flatteningMatrix_sliceTensor_eq_submatrix l j T x]
  exact Matrix.rank_submatrix_le (flatteningMatrix j.1 T) (sliceRowLift l j x) id

/-- Over a field, if a mode-`j` flattening matrix has linear rank `0`, then `T = 0`. -/
theorem eq_zero_of_rank_flatteningMatrix_eq_zero [DecidableEq ι] (j : ι) [Fintype (X j)] [Field K]
    {T : (∀ i, X i) → K} (hr : (flatteningMatrix j T).rank = 0) : T = 0 := by
  have hM0 : flatteningMatrix j T = 0 := Matrix.eq_zero_of_rank_eq_zero hr
  ext z
  have hlift : Function.subtypeNeLift j (fun i : ({j}ᶜ : Set ι) ↦ z i) (z j) = z := by
    rw [Function.subtypeNeLift_restriction_eq_update, Function.update_eq_self]
  simpa [hlift] using congrFun (congrFun hM0 (fun i : ({j}ᶜ : Set ι) ↦ z i)) (z j)

/-- Every tensor `T : (Fin ℓ → Fin r) → K` over a field `K` has mode-`μ` flattening rank at most
`r` in every mode `μ : Fin ℓ`. -/
theorem rank_flatteningMatrix_fin_le {ℓ r : ℕ} {K : Type*} [Field K]
    (T : (Fin ℓ → Fin r) → K) (μ : Fin ℓ) : (flatteningMatrix μ T).rank ≤ r :=
  (Matrix.rank_le_card_width (flatteningMatrix μ T)).trans_eq (Fintype.card_fin r)

/-- Positive and negative witnesses on `Fin 3 → Fin 2` over `ℚ`: the box indicator tensor `P` has
`IsPrimitiveTensor P` and `(flatteningMatrix 0 P).rank = 1`, whereas the `3`-mode identity tensor
`T₃` satisfies `IsZeroOneTensor T₃`, `(flatteningMatrix 0 T₃).rank = 2`, and
`¬ IsPrimitiveTensor T₃`. -/
theorem exists_primitive_and_nonprimitive_zeroOneTensor_witnesses :
    ∃ P T₃ : (Fin 3 → Fin 2) → ℚ,
      IsPrimitiveTensor P ∧ (flatteningMatrix 0 P).rank = 1 ∧
      IsZeroOneTensor T₃ ∧ ¬ IsPrimitiveTensor T₃ ∧ (flatteningMatrix 0 T₃).rank = 2 := by
  let P : (Fin 3 → Fin 2) → ℚ := rectTensor (fun i : Fin 3 ↦ if i = 0 then {0} else {0, 1})
  let T₃ : (Fin 3 → Fin 2) → ℚ := fun x ↦ if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0
  have hP_prim : IsPrimitiveTensor P :=
    isPrimitiveTensor_rectTensor fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  have hP_rk : (flatteningMatrix 0 P).rank = 1 :=
    (hP_prim.flatteningMatrix_isPrimitiveRect 0).rank_eq_one
  have hT₃_zo : IsZeroOneTensor T₃ := fun x ↦ by
    by_cases hx : x 0 = x 1 ∧ x 1 = x 2 <;> simp [T₃, hx]
  have hT₃_ge : 2 ≤ (flatteningMatrix (0 : Fin 3) T₃).rank := by
    let r : Fin 2 ↪ ∀ _ : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), Fin 2 :=
      ⟨fun a _ ↦ a, fun _ _ h ↦ congrFun h ⟨1, by decide⟩⟩
    let c : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    have hsub : ((flatteningMatrix (0 : Fin 3) T₃).submatrix r c) =
        (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      simp only [Matrix.submatrix_apply, flatteningMatrix_apply, sliceTensor_apply, T₃, c,
        Function.Embedding.refl_apply, Matrix.one_apply]
      rw [Function.subtypeNeLift_compl_self (M := fun _ : Fin 3 ↦ Fin 2),
        Function.subtypeNeLift_compl_of_ne (M := fun _ : Fin 3 ↦ Fin 2) _ _ _ 1 (by decide),
        Function.subtypeNeLift_compl_of_ne (M := fun _ : Fin 3 ↦ Fin 2) _ _ _ 2 (by decide)]
      change (if j = i ∧ i = i then (1 : ℚ) else 0) = if i = j then 1 else 0
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℚ).rank := by simp
      _ = ((flatteningMatrix (0 : Fin 3) T₃).submatrix r c).rank := by rw [hsub]
      _ ≤ (flatteningMatrix (0 : Fin 3) T₃).rank := Matrix.rank_submatrix_le _ r c
  have hT₃_rk : (flatteningMatrix 0 T₃).rank = 2 :=
    le_antisymm (rank_flatteningMatrix_fin_le T₃ 0) hT₃_ge
  have hT₃_not_prim : ¬ IsPrimitiveTensor T₃ := fun hprim ↦ by
    have h1 := (hprim.flatteningMatrix_isPrimitiveRect 0).rank_eq_one
    omega
  exact ⟨P, T₃, hP_prim, hP_rk, hT₃_zo, hT₃_not_prim, hT₃_rk⟩

end SlicesAndFlatteningBridge

end PiTensorProduct
