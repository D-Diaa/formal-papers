module

public import PaperLib.Analysis.VonNeumannAlgebra.EndomorphismSector
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Cuntz–Krieger Families, Automatic Orthogonality, and Concrete Shift Realizations

This module defines the no-zero-row condition on transition matrices `A : Matrix (Fin k) (Fin k) ℕ`,
Cuntz–Krieger `A`-families `PaperLib.CuntzKrieger.IsCuntzKriegerFamily` in unital `⋆`-rings and
unital complex `C*`-algebras, and the `k × k` all-ones matrix `PaperLib.CuntzKrieger.allOnesMatrix`.
In any unital complex `C*`-algebra, we prove that the range elements `S i * star (S i)` of a
Cuntz–Krieger family are self-adjoint projections of norm at most `1` (`‖S i‖ ≤ 1`), deduce
automatic pairwise orthogonality `(S i * star (S i)) * (S j * star (S j)) = 0` and
`star (S i) * S j = 0` (`i ≠ j`) from the spectral partial order without assuming orthogonality in
the axioms, and establish the equivalence
`IsCuntzKriegerFamily (allOnesMatrix k) S ↔ StarAlgHom.IsCuntzFamily S` for `1 ≤ k`. We also
construct the concrete `n`-adic shift Cuntz families on `ℓ²(ℕ, ℂ)` for all `1 ≤ n` together with
positive (`![lp.evenShift, lp.oddShift]`) and negative (`![1, 1]`) benchmark witnesses.

## Main declarations

* `PaperLib.CuntzKrieger.HasNoZeroRow`, `PaperLib.CuntzKrieger.hasNoZeroRow_def`,
  `PaperLib.CuntzKrieger.hasNoZeroRow_iff`.
* `PaperLib.CuntzKrieger.IsCuntzKriegerFamily`, `PaperLib.CuntzKrieger.isCuntzKriegerFamily_def`,
  `PaperLib.CuntzKrieger.isCuntzKriegerFamily_iff`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.isStarProjection_mul_star`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.isStarProjection_star_mul_self`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.map`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.norm_le_one`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.mul_star_mul_eq_zero_of_ne`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.mul_star_mul_mul_star_of_ne`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.star_mul_of_ne`,
  `PaperLib.CuntzKrieger.IsCuntzKriegerFamily.smul_circle`.
* `PaperLib.CuntzKrieger.allOnesMatrix`, `PaperLib.CuntzKrieger.isZeroOne_allOnesMatrix`,
  `PaperLib.CuntzKrieger.hasNoZeroRow_allOnesMatrix`,
  `PaperLib.CuntzKrieger.not_hasNoZeroRow_zero`,
  `PaperLib.CuntzKrieger.isCuntzKriegerFamily_allOnesMatrix_iff`.
* `PaperLib.CuntzKrieger.cuntzShift`, `PaperLib.CuntzKrieger.isCuntzFamily_cuntzShift`,
  `PaperLib.CuntzKrieger.isCuntzKriegerFamily_cuntzShift`,
  `PaperLib.CuntzKrieger.isCuntzKriegerFamily_evenShift_oddShift`,
  `PaperLib.CuntzKrieger.not_isCuntzKriegerFamily_one_one`.
-/

public section

open scoped ENNReal InnerProductSpace lp ComplexOrder CStarAlgebra

namespace PaperLib.CuntzKrieger

/-! ### Transition Matrices and No-Zero-Row Condition -/

section Matrices

/-- A square matrix `A : Matrix (Fin k) (Fin k) ℕ` has **no zero row** if every row `i` contains at
least one nonzero entry `A i j ≠ 0`. -/
@[expose] def HasNoZeroRow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) : Prop :=
  ∀ i : Fin k, ∃ j : Fin k, A i j ≠ 0

/-- Definitional unfolding of `PaperLib.CuntzKrieger.HasNoZeroRow`. -/
theorem hasNoZeroRow_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    HasNoZeroRow A = (∀ i : Fin k, ∃ j : Fin k, A i j ≠ 0) := rfl

@[grind =]
theorem hasNoZeroRow_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ} :
    HasNoZeroRow A ↔ ∀ i : Fin k, ∃ j : Fin k, A i j ≠ 0 := Iff.rfl

/-- The `k × k` **all-ones matrix** with every entry equal to `1 : ℕ`. -/
@[expose] def allOnesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℕ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `PaperLib.CuntzKrieger.allOnesMatrix`. -/
theorem allOnesMatrix_def (k : ℕ) : allOnesMatrix k = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesMatrix_apply (k : ℕ) (i j : Fin k) : allOnesMatrix k i j = 1 := rfl

/-- Every `allOnesMatrix k` is a `{0, 1}`-matrix. -/
theorem isZeroOne_allOnesMatrix (k : ℕ) : (allOnesMatrix k).IsZeroOne :=
  fun _ _ ↦ Or.inr rfl

/-- For `1 ≤ k`, `allOnesMatrix k` has no zero row. -/
theorem hasNoZeroRow_allOnesMatrix {k : ℕ} (hk : 1 ≤ k) : HasNoZeroRow (allOnesMatrix k) :=
  fun _ ↦ ⟨⟨0, hk⟩, one_ne_zero⟩

/-- For `1 ≤ k`, the `k × k` zero matrix fails `HasNoZeroRow`. -/
theorem not_hasNoZeroRow_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasNoZeroRow (0 : Matrix (Fin k) (Fin k) ℕ) := by
  rw [hasNoZeroRow_iff]
  push Not
  exact ⟨⟨0, hk⟩, fun _ ↦ rfl⟩

end Matrices

/-! ### Cuntz–Krieger Families in Unital `⋆`-Rings -/

section StarRing

variable {B : Type*} [Ring B] [StarRing B]

/-- A tuple `S : Fin k → B` in a unital `⋆`-ring `B` is a **Cuntz–Krieger `A`-family** for
`A : Matrix (Fin k) (Fin k) ℕ` if each `S j` is a partial isometry (`S j * star (S j) * S j = S j`),
the range projections sum to the identity (`∑ i, S i * star (S i) = 1`), and each initial
projection satisfies `star (S j) * S j = ∑ i, A j i • (S i * star (S i))`. -/
@[expose] def IsCuntzKriegerFamily {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (S : Fin k → B) :
    Prop :=
  (∀ j : Fin k, S j * star (S j) * S j = S j) ∧
    (∑ i : Fin k, S i * star (S i) = 1) ∧
    (∀ j : Fin k, star (S j) * S j = ∑ i : Fin k, A j i • (S i * star (S i)))

/-- Definitional unfolding of `PaperLib.CuntzKrieger.IsCuntzKriegerFamily`. -/
theorem isCuntzKriegerFamily_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (S : Fin k → B) :
    IsCuntzKriegerFamily A S =
      ((∀ j : Fin k, S j * star (S j) * S j = S j) ∧
        (∑ i : Fin k, S i * star (S i) = 1) ∧
        (∀ j : Fin k, star (S j) * S j = ∑ i : Fin k, A j i • (S i * star (S i)))) := rfl

@[grind =]
theorem isCuntzKriegerFamily_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ} {S : Fin k → B} :
    IsCuntzKriegerFamily A S ↔
      (∀ j : Fin k, S j * star (S j) * S j = S j) ∧
        (∑ i : Fin k, S i * star (S i) = 1) ∧
        (∀ j : Fin k, star (S j) * S j = ∑ i : Fin k, A j i • (S i * star (S i))) := Iff.rfl

/-- Partial-isometry identity `S j * star (S j) * S j = S j` for a Cuntz–Krieger family. -/
theorem IsCuntzKriegerFamily.mul_star_mul_self {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (j : Fin k) :
    S j * star (S j) * S j = S j := hS.1 j

/-- Dual partial-isometry identity `star (S j) * S j * star (S j) = star (S j)` for a
Cuntz–Krieger family. -/
theorem IsCuntzKriegerFamily.star_mul_self_mul {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (j : Fin k) :
    star (S j) * S j * star (S j) = star (S j) := by
  simpa only [star_mul, star_star, mul_assoc] using congrArg star (hS.mul_star_mul_self j)

/-- Partition-of-unity relation `∑ i, S i * star (S i) = 1` for a Cuntz–Krieger family. -/
theorem IsCuntzKriegerFamily.sum_mul_star {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) :
    ∑ i : Fin k, S i * star (S i) = 1 := hS.2.1

/-- Transition relation `star (S j) * S j = ∑ i, A j i • (S i * star (S i))` for a Cuntz–Krieger
family. -/
theorem IsCuntzKriegerFamily.star_mul_self {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (j : Fin k) :
    star (S j) * S j = ∑ i : Fin k, A j i • (S i * star (S i)) := hS.2.2 j

/-- Each range element `S i * star (S i)` of a Cuntz–Krieger family is a self-adjoint projection. -/
theorem IsCuntzKriegerFamily.isStarProjection_mul_star {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (i : Fin k) :
    IsStarProjection (S i * star (S i)) := by
  rw [isStarProjection_iff']
  exact ⟨by rw [← mul_assoc, hS.mul_star_mul_self i], by rw [star_mul, star_star]⟩

/-- Each initial element `star (S j) * S j` of a Cuntz–Krieger family is a self-adjoint
projection. -/
theorem IsCuntzKriegerFamily.isStarProjection_star_mul_self {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (j : Fin k) :
    IsStarProjection (star (S j) * S j) := by
  rw [isStarProjection_iff']
  exact ⟨by rw [mul_assoc, ← mul_assoc (S j), hS.mul_star_mul_self j],
    by rw [star_mul, star_star]⟩

/-- Unital `⋆`-ring homomorphisms preserve Cuntz–Krieger `A`-families. -/
theorem IsCuntzKriegerFamily.map {D F : Type*} [Ring D] [StarRing D]
    [FunLike F B D] [RingHomClass F B D] [StarHomClass F B D]
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ} {S : Fin k → B}
    (hS : IsCuntzKriegerFamily A S) (φ : F) :
    IsCuntzKriegerFamily A (fun i ↦ φ (S i)) := by
  refine ⟨fun j ↦ ?_, ?_, fun j ↦ ?_⟩
  · simpa only [map_mul, map_star] using congrArg φ (hS.mul_star_mul_self j)
  · simpa only [map_sum, map_mul, map_star, map_one] using congrArg φ hS.sum_mul_star
  · simpa only [map_mul, map_star, map_sum, map_nsmul] using congrArg φ (hS.star_mul_self j)

/-- In a subsingleton unital `⋆`-ring, the zero family satisfies `IsCuntzKriegerFamily A` for every
`k : ℕ` and every `A : Matrix (Fin k) (Fin k) ℕ`. -/
theorem isCuntzKriegerFamily_zero_of_subsingleton [Subsingleton B] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℕ) :
    IsCuntzKriegerFamily A (fun _ : Fin k ↦ (0 : B)) :=
  ⟨fun _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- Every Cuntz family in a unital `⋆`-ring is a Cuntz–Krieger family for `allOnesMatrix k`. -/
theorem isCuntzKriegerFamily_of_isCuntzFamily {k : ℕ} {S : Fin k → B}
    (hS : StarAlgHom.IsCuntzFamily S) :
    IsCuntzKriegerFamily (allOnesMatrix k) S := by
  refine ⟨fun j ↦ ?_, hS.sum_mul_star, fun j ↦ ?_⟩
  · rw [mul_assoc, hS.star_mul_self j, mul_one]
  · simp only [allOnesMatrix_apply, one_smul]
    rw [hS.star_mul_self j, hS.sum_mul_star]

end StarRing

/-! ### Automatic Orthogonality, Norm Bounds, and Equivalence with Cuntz Families in `C*`-Algebras
-/

section CStarAlgebra

variable {B : Type*} [CStarAlgebra B]

/-- Every generator `S i` of a Cuntz–Krieger family in a unital `C*`-algebra has norm at most `1`.
-/
theorem IsCuntzKriegerFamily.norm_le_one {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (i : Fin k) :
    ‖S i‖ ≤ 1 := by
  have hp : ‖S i * star (S i)‖ ≤ 1 := (hS.isStarProjection_mul_star i).norm_le
  rw [CStarRing.norm_self_mul_star] at hp
  nlinarith [norm_nonneg (S i)]

/-- In a unital `C*`-algebra, distinct generators of a Cuntz–Krieger family satisfy
`(S i * star (S i)) * S j = 0` (`i ≠ j`). -/
theorem IsCuntzKriegerFamily.mul_star_mul_eq_zero_of_ne {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) {i j : Fin k} (hij : i ≠ j) :
    S i * star (S i) * S j = 0 := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  set P : Fin k → B := fun m ↦ S m * star (S m)
  have hPi : IsStarProjection (P i) := hS.isStarProjection_mul_star i
  have hP_nonneg : ∀ m : Fin k, 0 ≤ P m := fun m ↦ (hS.isStarProjection_mul_star m).nonneg
  have hsum : P i + ∑ m ∈ Finset.univ.erase i, P m = 1 :=
    (Finset.add_sum_erase Finset.univ P (Finset.mem_univ i)).trans hS.sum_mul_star
  have hPj_le : P j ≤ 1 - P i := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    calc P j ≤ ∑ m ∈ Finset.univ.erase i, P m :=
          Finset.single_le_sum (fun m _ ↦ hP_nonneg m) hj_mem
      _ = 1 - P i := eq_sub_of_add_eq' hsum
  have hconj_le : P i * P j * P i ≤ 0 := by
    calc P i * P j * P i ≤ P i * (1 - P i) * P i :=
          hPi.isSelfAdjoint.conjugate_le_conjugate hPj_le
      _ = 0 := by rw [hPi.mul_one_sub_self, zero_mul]
  have hconj_nonneg : 0 ≤ P i * P j * P i :=
    hPi.isSelfAdjoint.conjugate_nonneg (hP_nonneg j)
  have hconj_zero : P i * P j * P i = 0 := le_antisymm hconj_le hconj_nonneg
  have hprod : (P i * S j) * star (P i * S j) = 0 := by
    calc (P i * S j) * star (P i * S j)
        = P i * (S j * star (S j)) * star (P i) := by simp only [star_mul, mul_assoc]
      _ = P i * P j * P i := by rw [hPi.isSelfAdjoint.star_eq]
      _ = 0 := hconj_zero
  exact mul_star_self_eq_zero.mp hprod

/-- **Automatic range orthogonality.** In a unital `C*`-algebra, the range projections
`P i = S i * star (S i)` of any Cuntz–Krieger family are pairwise orthogonal (`i ≠ j`). -/
theorem IsCuntzKriegerFamily.mul_star_mul_mul_star_of_ne {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) {i j : Fin k} (hij : i ≠ j) :
    (S i * star (S i)) * (S j * star (S j)) = 0 := by
  rw [← mul_assoc (S i * star (S i)), hS.mul_star_mul_eq_zero_of_ne hij, zero_mul]

/-- **Automatic generator orthogonality.** In a unital `C*`-algebra, distinct generators of any
Cuntz–Krieger family satisfy `star (S i) * S j = 0` (`i ≠ j`). -/
theorem IsCuntzKriegerFamily.star_mul_of_ne {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) {i j : Fin k} (hij : i ≠ j) :
    star (S i) * S j = 0 := by
  calc star (S i) * S j
      = (star (S i) * S i * star (S i)) * S j := by rw [hS.star_mul_self_mul i]
    _ = star (S i) * (S i * star (S i) * S j) := by simp only [mul_assoc]
    _ = 0 := by rw [hS.mul_star_mul_eq_zero_of_ne hij, mul_zero]

/-- Scaling every generator of a Cuntz–Krieger family by `z : Circle` preserves
`IsCuntzKriegerFamily A`. -/
theorem IsCuntzKriegerFamily.smul_circle {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → B} (hS : IsCuntzKriegerFamily A S) (z : Circle) :
    IsCuntzKriegerFamily A (fun i ↦ (z : ℂ) • S i) := by
  have hz_star_mul : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [Complex.star_def, RCLike.conj_mul, Circle.norm_coe]
    norm_num
  have hz_mul_star : (z : ℂ) * star (z : ℂ) = 1 := by rw [mul_comm, hz_star_mul]
  have hmul_star : ∀ i : Fin k, ((z : ℂ) • S i) * star ((z : ℂ) • S i) = S i * star (S i) :=
    fun i ↦ by rw [star_smul, smul_mul_smul_comm, hz_mul_star, one_smul]
  refine ⟨fun j ↦ ?_, ?_, fun j ↦ ?_⟩
  · rw [hmul_star j, mul_smul_comm, hS.mul_star_mul_self j]
  · simp_rw [hmul_star]; exact hS.sum_mul_star
  · simp_rw [hmul_star]
    rw [star_smul, smul_mul_smul_comm, hz_star_mul, one_smul, hS.star_mul_self j]

/-- In a unital `C*`-algebra, for `1 ≤ k`, `S : Fin k → B` is a Cuntz–Krieger family for
`allOnesMatrix k` if and only if `S` is a Cuntz family (`StarAlgHom.IsCuntzFamily S`). -/
theorem isCuntzKriegerFamily_allOnesMatrix_iff {k : ℕ} (hk : 1 ≤ k) {S : Fin k → B} :
    IsCuntzKriegerFamily (allOnesMatrix k) S ↔ StarAlgHom.IsCuntzFamily S := by
  refine ⟨fun hS ↦ ⟨hk, fun i j ↦ ?_, hS.sum_mul_star⟩, isCuntzKriegerFamily_of_isCuntzFamily⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hS.star_mul_self i, allOnesMatrix_apply, one_smul]
    exact hS.sum_mul_star
  · simp only [hij, ↓reduceIte]
    exact hS.star_mul_of_ne hij

end CStarAlgebra

/-! ### Concrete `n`-adic Shift Cuntz Families and Witnesses on `ℓ²(ℕ, ℂ)` -/

section Shifts

open ContinuousLinearMap

/-- The `n`-adic remainder-`r` shift on `ℓ²(ℕ, ℂ)` placing `ξ q` at index `n * q + r` (`m % n = r`
and `q = m / n`, vanishing when `n = 0` or `m % n ≠ r`). -/
noncomputable def cuntzShift (n r : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  if _hn : n = 0 then 0
  else
    have hinj : {m : ℕ | m % n = r}.InjOn (fun m ↦ m / n) := fun a ha b hb h ↦ by
      change a % n = r at ha
      change b % n = r at hb
      change a / n = b / n at h
      calc a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
        _ = n * (b / n) + b % n := by rw [h, ha, hb]
        _ = b := Nat.div_add_mod b n
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ ⟨{m : ℕ | m % n = r}.indicator (ξ ∘ fun m ↦ m / n),
          Memℓp.indicator_comp (lp.memℓp ξ) hinj⟩
        map_add' := fun ξ η ↦ by
          ext m
          change {k : ℕ | k % n = r}.indicator (⇑(ξ + η) ∘ fun k ↦ k / n) m =
            {k : ℕ | k % n = r}.indicator (⇑ξ ∘ fun k ↦ k / n) m +
              {k : ℕ | k % n = r}.indicator (⇑η ∘ fun k ↦ k / n) m
          by_cases hm : m % n = r
          · have hmem : m ∈ {k : ℕ | k % n = r} := hm
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
            rfl
          · have hnmem : m ∉ {k : ℕ | k % n = r} := hm
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem,
              Set.indicator_of_notMem hnmem, add_zero]
        map_smul' := fun c ξ ↦ by
          ext m
          change {k : ℕ | k % n = r}.indicator (⇑(c • ξ) ∘ fun k ↦ k / n) m =
            c • {k : ℕ | k % n = r}.indicator (⇑ξ ∘ fun k ↦ k / n) m
          by_cases hm : m % n = r
          · have hmem : m ∈ {k : ℕ | k % n = r} := hm
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
            rfl
          · have hnmem : m ∉ {k : ℕ | k % n = r} := hm
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem, smul_zero] }
      1 fun ξ ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_eq_indicator_comp hinj fun _ ↦ rfl

/-- Definitional characterization of `PaperLib.CuntzKrieger.cuntzShift` on entries for `1 ≤ n`. -/
theorem cuntzShift_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    cuntzShift n r ξ m = if m % n = r then ξ (m / n) else 0 := by
  have hn0 : n ≠ 0 := by omega
  unfold cuntzShift
  simp only [hn0, ↓reduceDIte]
  change ({k : ℕ | k % n = r}.indicator (⇑ξ ∘ fun k ↦ k / n)) m = _
  by_cases hm : m % n = r <;> simp [hm]

@[simp, grind =]
theorem cuntzShift_apply {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    cuntzShift n r ξ m = if m % n = r then ξ (m / n) else 0 :=
  cuntzShift_def hn r ξ m

private noncomputable def cuntzShiftAdj {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  have hinj : (Set.univ : Set ℕ).InjOn (fun q ↦ n * q + r) := fun a _ b _ h ↦ by
    change n * a + r = n * b + r at h
    have hmul : n * a = n * b := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hmul
  LinearMap.mkContinuous
    { toFun := fun η ↦ ⟨(Set.univ : Set ℕ).indicator (η ∘ fun q ↦ n * q + r),
        Memℓp.indicator_comp (lp.memℓp η) hinj⟩
      map_add' := fun ξ η ↦ by
        ext q
        change (Set.univ : Set ℕ).indicator (⇑(ξ + η) ∘ fun k ↦ n * k + r) q =
          (Set.univ : Set ℕ).indicator (⇑ξ ∘ fun k ↦ n * k + r) q +
            (Set.univ : Set ℕ).indicator (⇑η ∘ fun k ↦ n * k + r) q
        simp only [Set.indicator_of_mem (Set.mem_univ q)]
        rfl
      map_smul' := fun c ξ ↦ by
        ext q
        change (Set.univ : Set ℕ).indicator (⇑(c • ξ) ∘ fun k ↦ n * k + r) q =
          c • (Set.univ : Set ℕ).indicator (⇑ξ ∘ fun k ↦ n * k + r) q
        simp only [Set.indicator_of_mem (Set.mem_univ q)]
        rfl }
    1 fun η ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hinj fun _ ↦ rfl

private lemma cuntzShiftAdj_apply {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) (q : ℕ) :
    cuntzShiftAdj hn r η q = η (n * q + r) :=
  Set.indicator_of_mem (Set.mem_univ q) (⇑η ∘ fun k ↦ n * k + r)

private lemma mul_add_mod_of_lt {n r : ℕ} (hr : r < n) (q : ℕ) :
    (n * q + r) % n = r := by
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma mul_add_div_of_lt {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) (q : ℕ) :
    (n * q + r) / n = q := by
  rw [Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hr, add_zero]

private lemma star_cuntzShift_eq {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    star (cuntzShift n r) = cuntzShiftAdj hn r := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  let emb : ℕ → ℕ := fun q ↦ n * q + r
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by dsimp [emb] at h; omega)
  have hsum_adj : HasSum (fun q ↦ ⟪η (emb q), cuntzShift n r ξ (emb q)⟫_ℂ)
      ⟪cuntzShiftAdj hn r η, ξ⟫_ℂ := by
    convert lp.hasSum_inner (cuntzShiftAdj hn r η) ξ using 1
    ext q
    rw [cuntzShiftAdj_apply hn r η q]
    dsimp [emb]
    simp only [cuntzShift_apply hn r ξ (n * q + r), mul_add_mod_of_lt hr q, ↓reduceIte,
      mul_add_div_of_lt hn hr q]
  have hsum_all : HasSum (fun m ↦ ⟪η m, cuntzShift n r ξ m⟫_ℂ)
      ⟪cuntzShiftAdj hn r η, ξ⟫_ℂ := by
    refine (hemb_inj.hasSum_iff ?_).mp hsum_adj
    intro m hm
    have hmod : m % n ≠ r := fun hmr ↦
      hm ⟨m / n, by dsimp [emb]; rw [← hmr]; exact Nat.div_add_mod m n⟩
    simp only [cuntzShift_apply hn r ξ m, hmod, ↓reduceIte, inner_zero_right]
  rw [lp.inner_eq_tsum]
  exact hsum_all.tsum_eq.symm

/-- Entrywise evaluation of the Hilbert-space adjoint `star (cuntzShift n r)` for `1 ≤ n` and
`r < n`. -/
@[simp, grind =]
theorem star_cuntzShift_apply {n r : ℕ} (hn : 1 ≤ n) (hr : r < n)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) (q : ℕ) :
    (star (cuntzShift n r)) η q = η (n * q + r) := by
  rw [star_cuntzShift_eq hn hr]
  exact cuntzShiftAdj_apply hn r η q

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- For every `1 ≤ n`, the `n`-adic shifts `fun i : Fin n ↦ cuntzShift n i.1` form a Cuntz family
of size `n` on `ℓ²(ℕ, ℂ)`. -/
theorem isCuntzFamily_cuntzShift {n : ℕ} (hn : 1 ≤ n) :
    StarAlgHom.IsCuntzFamily (fun i : Fin n ↦ cuntzShift n i.1) := by
  refine ⟨hn, fun i j ↦ ?_, ?_⟩
  · ext ξ q
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_apply_eq_comp, one_apply_eq_self,
        star_cuntzShift_apply hn i.2, cuntzShift_apply hn, mul_add_mod_of_lt i.2,
        mul_add_div_of_lt hn i.2]
    · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      simp only [hij, ↓reduceIte, mul_apply_eq_comp, zero_apply,
        lp.coeFn_zero, Pi.zero_apply, star_cuntzShift_apply hn i.2, cuntzShift_apply hn,
        mul_add_mod_of_lt i.2, hval]
  · ext ξ m
    rw [FunLike.coe_sum, Finset.sum_apply, lp_sum_apply]
    let r : Fin n := ⟨m % n, Nat.mod_lt m (by omega)⟩
    rw [Finset.sum_eq_single r]
    · have hr_eq : m % n = r.1 := rfl
      have hdiv : n * (m / n) + r.1 = m := Nat.div_add_mod m n
      simp only [mul_apply_eq_comp, one_apply_eq_self, cuntzShift_apply hn,
        star_cuntzShift_apply hn r.2, hr_eq, ↓reduceIte, hdiv]
    · intro i _ hir
      have hne : m % n ≠ i.1 := fun h ↦ hir (Fin.ext h.symm)
      simp only [mul_apply_eq_comp, cuntzShift_apply hn, hne, ↓reduceIte]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- For every `1 ≤ n`, the `n`-adic shifts `fun i : Fin n ↦ cuntzShift n i.1` form a Cuntz–Krieger
family for `allOnesMatrix n` on `ℓ²(ℕ, ℂ)`. -/
theorem isCuntzKriegerFamily_cuntzShift {n : ℕ} (hn : 1 ≤ n) :
    IsCuntzKriegerFamily (allOnesMatrix n) (fun i : Fin n ↦ cuntzShift n i.1) :=
  isCuntzKriegerFamily_of_isCuntzFamily (isCuntzFamily_cuntzShift hn)

/-- Concrete positive witness: `![lp.evenShift, lp.oddShift]` on `ℓ²(ℕ, ℂ)` is a Cuntz–Krieger
family for `allOnesMatrix 2`. -/
theorem isCuntzKriegerFamily_evenShift_oddShift :
    IsCuntzKriegerFamily (allOnesMatrix 2) ![lp.evenShift, lp.oddShift] :=
  isCuntzKriegerFamily_of_isCuntzFamily lp.isCuntzFamily_evenShift_oddShift

/-- Concrete negative witness: `![1, 1]` on `ℓ²(ℕ, ℂ)` fails
`IsCuntzKriegerFamily (allOnesMatrix 2)`. -/
theorem not_isCuntzKriegerFamily_one_one :
    ¬ IsCuntzKriegerFamily (allOnesMatrix 2)
        (![1, 1] : Fin 2 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro hS
  have horth := hS.star_mul_of_ne (i := (0 : Fin 2)) (j := (1 : Fin 2)) Fin.zero_ne_one
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    star_one, one_mul] at horth
  have happ := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u 0)
    (DFunLike.congr_fun horth (lp.single 2 0 (1 : ℂ)))
  simp only [one_apply_eq_self, zero_apply, lp.coeFn_zero, Pi.zero_apply,
    lp.single_apply_self] at happ
  exact one_ne_zero happ

end Shifts

end PaperLib.CuntzKrieger
