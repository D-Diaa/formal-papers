module

public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Sigma

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fractional Block Sensitivity and Fractional Certificate Complexity

This module develops the primal and dual linear-programming theory of fractional block sensitivity
and fractional certificate complexity for Boolean functions on finite coordinate sets under standard
Lean axioms.

Given a Boolean function `f : (I → Bool) → Bool` on a finite coordinate set `I` and an input
`x : I → Bool`, a subset `B : Finset I` is a sensitive block for `f` at `x` when flipping all
coordinates in `B` changes `f x`. The fractional block sensitivity
`PaperLib.QueryComplexity.fractionalBlockSensitivityAt` maximizes the total weight assigned to
sensitive blocks subject to unit load on every coordinate, while the dual fractional certificate
complexity `PaperLib.QueryComplexity.fractionalCertificateComplexityAt` minimizes the total
coordinate weight subject to covering every sensitive block with weight at least `1`.

## Main definitions

* `PaperLib.QueryComplexity.flipCoords`: flip all coordinates of `x : I → Bool` belonging to
  `B : Finset I`.
* `PaperLib.QueryComplexity.IsSensitiveCoordSet`,
  `PaperLib.QueryComplexity.sensitiveCoordSets`: sensitive coordinate subsets for `f` at `x`.
* `PaperLib.QueryComplexity.IsFractionalBlockPacking`,
  `PaperLib.QueryComplexity.fractionalBlockSensitivityAt`,
  `PaperLib.QueryComplexity.fractionalBlockSensitivity`: primal fractional block packing LP and
  fractional block sensitivity `fbs_x(f)`, `fbs(f)`.
* `PaperLib.QueryComplexity.IsFractionalCertificate`,
  `PaperLib.QueryComplexity.fractionalCertificateComplexityAt`,
  `PaperLib.QueryComplexity.fractionalCertificateComplexity`: dual fractional certificate LP and
  fractional certificate complexity `FC_x(f)`, `FC(f)`.

## Main results

* `PaperLib.QueryComplexity.exists_isGreatest_fractionalBlockPacking`,
  `PaperLib.QueryComplexity.exists_isLeast_fractionalCertificate`,
  `PaperLib.QueryComplexity.fractionalBlockSensitivityAt_eq_fractionalCertificateComplexityAt`:
  attainment and strong LP duality `fbs_x(f) = FC_x(f)`.
* `PaperLib.QueryComplexity.blockSensitivityAt_le_fractionalBlockSensitivityAt`,
  `PaperLib.QueryComplexity.fractionalBlockSensitivityAt_le_certificateComplexityAt`:
  sandwich inequalities `bs(f, x) ≤ fbs_x(f) ≤ C(f, x)` connecting to `Cslib.QueryComplexity`.
* `PaperLib.QueryComplexity.exists_sensitiveCoordSet_sum_le_inv`,
  `PaperLib.QueryComplexity.le_fractionalBlockSensitivityAt_of_forall_prob`:
  minimax / light-sensitive-block characterization over coordinate probability distributions.
* `PaperLib.QueryComplexity.fractionalBlockSensitivityAt_blockCompose_ge`:
  multiplicative lower bound for disjoint block composition `fbs_x(f ∘ g) ≥ ρ₁ · ρ₂`.

## References

* S. Aaronson, *Quantum certificate complexity*, Journal of Computer and System Sciences **74**
  (2008), no. 3, 313–322, `doi:10.1016/j.jcss.2007.06.020`.
* A. Tal, *Properties and applications of boolean function composition*, Proceedings of the 4th
  Conference on Innovations in Theoretical Computer Science (ITCS 2013), 441–454,
  `doi:10.1145/2422436.2422485`.
* R. Kulkarni and A. Tal, *On fractional block sensitivity*, Chicago Journal of Theoretical
  Computer Science **2016** (2016), Article 8, 1–16, `doi:10.4086/cjtcs.2016.008`.
* J. Gilmer, M. Saks, and S. Srinivasan, *Composition limits and separating examples for some
  Boolean function complexity measures*, Combinatorica **36** (2016), no. 3, 265–311,
  `doi:10.1007/s00493-014-3189-x`.

## Tags

query complexity, Boolean functions, fractional block sensitivity, fractional certificate
complexity, linear programming duality, composition
-/

public section

namespace PaperLib

namespace QueryComplexity

open scoped BigOperators Matrix

section CoordinateFlip

variable {I : Type*}

/-- Flip all coordinates of `x : I → Bool` belonging to `B : Finset I`, leaving coordinates
outside `B` unchanged. -/
noncomputable def flipCoords (B : Finset I) (x : I → Bool) (i : I) : Bool :=
  @ite Bool (i ∈ B) (Classical.propDecidable (i ∈ B)) (!x i) (x i)

/-- At a coordinate `i ∈ B`, `flipCoords B x` negates `x i`. -/
theorem flipCoords_apply_of_mem {B : Finset I} {x : I → Bool} {i : I} (hi : i ∈ B) :
    flipCoords B x i = !x i := by
  simp only [flipCoords, hi, ↓reduceIte]

/-- At a coordinate `i ∉ B`, `flipCoords B x` agrees with `x i`. -/
theorem flipCoords_apply_of_notMem {B : Finset I} {x : I → Bool} {i : I} (hi : i ∉ B) :
    flipCoords B x i = x i := by
  simp only [flipCoords, hi, ↓reduceIte]

/-- Flipping the empty coordinate set leaves `x` unchanged. -/
@[simp]
theorem flipCoords_empty (x : I → Bool) : flipCoords (∅ : Finset I) x = x := by
  ext i
  exact flipCoords_apply_of_notMem (Finset.notMem_empty i)

/-- Flipping the same coordinate set twice returns the original assignment. -/
@[simp]
theorem flipCoords_flipCoords (B : Finset I) (x : I → Bool) :
    flipCoords B (flipCoords B x) = x := by
  ext i
  by_cases hi : i ∈ B
  · simp only [flipCoords_apply_of_mem hi, Bool.not_not]
  · simp only [flipCoords_apply_of_notMem hi]

/-- Coordinate-set flipping is an involution. -/
theorem flipCoords_involutive (B : Finset I) : Function.Involutive (flipCoords B) :=
  flipCoords_flipCoords B

/-- On `Fin n`, `flipCoords` agrees with `Cslib.BitString.flipBlock`. -/
theorem flipCoords_eq_flipBlock {n : ℕ} (B : Finset (Fin n)) (x : Cslib.BitString n) :
    flipCoords B x = Cslib.BitString.flipBlock B x := by
  ext i
  by_cases hi : i ∈ B
  · rw [flipCoords_apply_of_mem hi, Cslib.BitString.flipBlock_apply_of_mem hi]
  · rw [flipCoords_apply_of_notMem hi, Cslib.BitString.flipBlock_apply_of_notMem hi]

/-- A finite coordinate set `B` is a sensitive block for `f` at `x` when flipping all coordinates
in `B` changes the Boolean value `f x`. -/
@[expose]
def IsSensitiveCoordSet (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I) : Prop :=
  f (flipCoords B x) ≠ f x

/-- The empty coordinate set is never sensitive. -/
@[simp]
theorem not_isSensitiveCoordSet_empty (f : (I → Bool) → Bool) (x : I → Bool) :
    ¬ IsSensitiveCoordSet f x ∅ := by
  rw [IsSensitiveCoordSet, flipCoords_empty]
  exact not_not.mpr rfl

/-- Every sensitive coordinate set is nonempty. -/
theorem IsSensitiveCoordSet.nonempty {f : (I → Bool) → Bool} {x : I → Bool} {B : Finset I}
    (hB : IsSensitiveCoordSet f x B) : B.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact not_isSensitiveCoordSet_empty f x hB

/-- For Boolean outputs, sensitivity flips `f x` to `!f x`. -/
theorem IsSensitiveCoordSet.eval_flipCoords {f : (I → Bool) → Bool} {x : I → Bool} {B : Finset I}
    (hB : IsSensitiveCoordSet f x B) : f (flipCoords B x) = !f x := by
  rcases Bool.eq_false_or_eq_true (f x) with hfx | hfx <;>
    rcases Bool.eq_false_or_eq_true (f (flipCoords B x)) with hflip | hflip
  · exfalso; exact hB (by rw [hfx, hflip])
  · rw [hfx, hflip]; rfl
  · rw [hfx, hflip]; rfl
  · exfalso; exact hB (by rw [hfx, hflip])

/-- On `Fin n`, `IsSensitiveCoordSet` agrees with `Cslib.QueryComplexity.IsSensitiveBlock`. -/
theorem isSensitiveCoordSet_iff_isSensitiveBlock {n : ℕ} {f : Cslib.BooleanFunction n}
    {x : Cslib.BitString n} {B : Cslib.QueryComplexity.Block n} :
    IsSensitiveCoordSet f x B ↔ Cslib.QueryComplexity.IsSensitiveBlock f x B := by
  change f (flipCoords B x) ≠ f x ↔ f (Cslib.BitString.flipBlock B x) ≠ f x
  rw [flipCoords_eq_flipBlock]

end CoordinateFlip

section LinearPrograms

/-- The finite family of all sensitive coordinate sets for `f` at `x`. -/
noncomputable def sensitiveCoordSets {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset (Finset I) :=
  @Finset.filter (Finset I) (IsSensitiveCoordSet f x)
    (fun B ↦ Classical.propDecidable (IsSensitiveCoordSet f x B))
    (@Finset.univ I (Fintype.ofFinite I)).powerset

/-- Membership in `sensitiveCoordSets f x` is `IsSensitiveCoordSet f x`. -/
@[simp]
theorem mem_sensitiveCoordSets {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool} {B : Finset I} :
    B ∈ sensitiveCoordSets f x ↔ IsSensitiveCoordSet f x B := by
  let _ := Fintype.ofFinite I
  rw [sensitiveCoordSets, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_powerset.mpr (Finset.subset_univ B), h⟩⟩

/-- Primal feasibility for fractional block sensitivity at `x`: nonnegative weights on sensitive
blocks such that every coordinate `i : I` receives total weight at most `1`. -/
def IsFractionalBlockPacking {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) (w : Finset I → ℝ) : Prop :=
  (∀ B ∈ sensitiveCoordSets f x, 0 ≤ w B) ∧
    ∀ i : I, (∑ B ∈ sensitiveCoordSets f x, (B : Set I).indicator (fun _ ↦ w B) i) ≤ 1

/-- Under `[DecidableEq I]`, the coordinate load constraint in `IsFractionalBlockPacking` is the
filtered sum `∑ B ∈ sensitiveCoordSets f x with i ∈ B, w B ≤ 1`. -/
theorem isFractionalBlockPacking_iff_sum_filter {I : Type*} [Finite I] [DecidableEq I]
    {f : (I → Bool) → Bool} {x : I → Bool} {w : Finset I → ℝ} :
    IsFractionalBlockPacking f x w ↔
      (∀ B ∈ sensitiveCoordSets f x, 0 ≤ w B) ∧
        ∀ i : I, (∑ B ∈ (sensitiveCoordSets f x).filter (i ∈ ·), w B) ≤ 1 := by
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  rw [Finset.sum_filter]
  have hsum : (∑ B ∈ sensitiveCoordSets f x, (B : Set I).indicator (fun _ ↦ w B) i) =
      ∑ B ∈ sensitiveCoordSets f x, if i ∈ B then w B else 0 := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hi : i ∈ B
    · simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hi), hi, ↓reduceIte]
    · simp only [Set.indicator_of_notMem (fun h ↦ hi (Finset.mem_coe.mp h)), hi, ↓reduceIte]
  rw [hsum]

/-- The zero weight vector is always primal-feasible for fractional block sensitivity. -/
theorem isFractionalBlockPacking_zero {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    IsFractionalBlockPacking f x 0 := by
  refine ⟨fun _ _ ↦ le_rfl, fun i ↦ ?_⟩
  simp [Set.indicator]

/-- Dual feasibility for fractional block sensitivity (fractional certificate complexity) at `x`:
nonnegative coordinate weights `t : I → ℝ` assigning total weight at least `1` to every sensitive
block at `x`. -/
@[expose]
def IsFractionalCertificate {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) (t : I → ℝ) : Prop :=
  (∀ i : I, 0 ≤ t i) ∧ ∀ B ∈ sensitiveCoordSets f x, 1 ≤ ∑ i ∈ B, t i

/-- Assigning weight `1` to every coordinate is always a valid fractional certificate. -/
theorem isFractionalCertificate_one {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    IsFractionalCertificate f x (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun B hB ↦ ?_⟩
  have hne : B.Nonempty := (mem_sensitiveCoordSets.mp hB).nonempty
  have hcard : (1 : ℕ) ≤ B.card := Finset.Nonempty.card_pos hne
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.one_le_cast] using hcard

/-- Weak LP duality between any fractional block packing `w` and any fractional certificate `t`:
`∑ B ∈ sensitiveCoordSets f x, w B ≤ ∑ i, t i`. -/
theorem sum_le_sum_of_packing_of_certificate {I : Type*} [Fintype I]
    {f : (I → Bool) → Bool} {x : I → Bool}
    {w : Finset I → ℝ} {t : I → ℝ} (hw : IsFractionalBlockPacking f x w)
    (ht : IsFractionalCertificate f x t) :
    ∑ B ∈ sensitiveCoordSets f x, w B ≤ ∑ i : I, t i := by
  classical
  calc
    ∑ B ∈ sensitiveCoordSets f x, w B
        = ∑ B ∈ sensitiveCoordSets f x, w B * 1 := by simp only [mul_one]
    _ ≤ ∑ B ∈ sensitiveCoordSets f x, w B * ∑ i ∈ B, t i := by
        refine Finset.sum_le_sum fun B hB ↦ ?_
        exact mul_le_mul_of_nonneg_left (ht.2 B hB) (hw.1 B hB)
    _ = ∑ B ∈ sensitiveCoordSets f x, ∑ i : I,
          t i * (B : Set I).indicator (fun _ ↦ w B) i := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi), mul_comm]
        · intro i _ hi
          rw [Set.indicator_of_notMem (by simpa using hi), mul_zero]
    _ = ∑ i : I, t i * ∑ B ∈ sensitiveCoordSets f x,
          (B : Set I).indicator (fun _ ↦ w B) i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i : I, t i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hw.2 i) (ht.1 i)
    _ = ∑ i : I, t i := by simp only [mul_one]

/-- The **fractional block sensitivity** `fbs_x(f)` of `f` at `x`, defined as the optimal value of
the primal packing linear program over `sensitiveCoordSets f x`. -/
noncomputable def fractionalBlockSensitivityAt {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  sSup ((fun w : Finset I → ℝ ↦ ∑ B ∈ sensitiveCoordSets f x, w B) ''
    {w | IsFractionalBlockPacking f x w})

/-- The **fractional certificate complexity** `FC_x(f)` of `f` at `x`, defined as the optimal
value of the dual covering linear program over coordinates `I`. -/
noncomputable def fractionalCertificateComplexityAt {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  sInf ((fun t : I → ℝ ↦ @Finset.sum I ℝ _ (@Finset.univ I (Fintype.ofFinite I)) t) ''
    {t | IsFractionalCertificate f x t})

/-- The **fractional block sensitivity** `fbs(f) = max_x fbs_x(f)` of a Boolean function `f`. -/
noncomputable def fractionalBlockSensitivity {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) : ℝ :=
  (@Finset.univ (I → Bool) (Fintype.ofFinite (I → Bool))).sup'
    (@Finset.univ_nonempty (I → Bool) (Fintype.ofFinite (I → Bool)) _)
    (fractionalBlockSensitivityAt f)

/-- The **fractional certificate complexity** `FC(f) = max_x FC_x(f)` of a Boolean function `f`. -/
noncomputable def fractionalCertificateComplexity {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) : ℝ :=
  (@Finset.univ (I → Bool) (Fintype.ofFinite (I → Bool))).sup'
    (@Finset.univ_nonempty (I → Bool) (Fintype.ofFinite (I → Bool)) _)
    (fractionalCertificateComplexityAt f)

private theorem sum_univ_eq_of_fintype {I : Type*} (inst₁ inst₂ : Fintype I) (t : I → ℝ) :
    @Finset.sum I ℝ _ (@Finset.univ I inst₁) t =
      @Finset.sum I ℝ _ (@Finset.univ I inst₂) t := by
  exact Finset.sum_equiv (Equiv.refl I) (fun i ↦ by simp) (fun _ _ ↦ rfl)

private theorem exists_common_primal_dual_optimum {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    ∃ v : ℝ,
      IsGreatest ((fun w : Finset I → ℝ ↦ ∑ B ∈ sensitiveCoordSets f x, w B) ''
        {w | IsFractionalBlockPacking f x w}) v ∧
      IsLeast ((fun t : I → ℝ ↦ ∑ i : I, t i) ''
        {t | IsFractionalCertificate f x t}) v := by
  classical
  let S := sensitiveCoordSets f x
  let κ := {B : Finset I // B ∈ S}
  let A : Matrix I κ ℝ := Matrix.of fun i B ↦ if i ∈ B.1 then 1 else 0
  let b : I → ℝ := fun _ ↦ 1
  let c : κ → ℝ := fun _ ↦ 1
  have hP : ∃ w : κ → ℝ, 0 ≤ w ∧ A *ᵥ w ≤ b :=
    ⟨0, le_rfl, fun i ↦ by simp [A, b, Matrix.mulVec, dotProduct]⟩
  have hD : ∃ t : I → ℝ, 0 ≤ t ∧ c ≤ t ᵥ* A := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun B ↦ ?_⟩
    have hne : B.1.Nonempty := (mem_sensitiveCoordSets.mp B.2).nonempty
    have hcard : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hne
    have hvec : ((fun _ : I ↦ (1 : ℝ)) ᵥ* A) B = (B.1.card : ℝ) := by
      simp only [A, Matrix.vecMul, dotProduct, Matrix.of_apply, one_mul, Finset.sum_boole,
        Finset.filter_univ_mem]
    rw [hvec]
    exact hcard
  obtain ⟨v, hGreat, hLeast⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  have hPrimalSet :
      (c ⬝ᵥ ·) '' {w : κ → ℝ | 0 ≤ w ∧ A *ᵥ w ≤ b} =
        (fun w : Finset I → ℝ ↦ ∑ B ∈ S, w B) '' {w | IsFractionalBlockPacking f x w} := by
    ext r
    constructor
    · rintro ⟨w, ⟨hw0, hAw⟩, rfl⟩
      let wExt : Finset I → ℝ := fun B ↦ if hB : B ∈ S then w ⟨B, hB⟩ else 0
      refine ⟨wExt, ?_, ?_⟩
      · refine ⟨fun B hB ↦ ?_, fun i ↦ ?_⟩
        · dsimp only [wExt]
          split_ifs with hB'
          · exact hw0 ⟨B, hB'⟩
          · exact (hB' hB).elim
        · have hi := hAw i
          have hsum : (∑ B ∈ S, (B : Set I).indicator (fun _ ↦ wExt B) i) = (A *ᵥ w) i := by
            rw [← Finset.sum_coe_sort S]
            simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, wExt]
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            by_cases hmem : i ∈ B.1
            · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hmem)]
              simp only [B.2, ↓reduceDIte, hmem, ↓reduceIte, one_mul]
            · rw [Set.indicator_of_notMem (fun h ↦ hmem (Finset.mem_coe.mp h))]
              simp only [hmem, ↓reduceIte, zero_mul]
          rwa [hsum]
      · dsimp only [c, dotProduct, wExt]
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        simp only [B.2, ↓reduceDIte, one_mul]
    · rintro ⟨w', hw', rfl⟩
      let w : κ → ℝ := fun B ↦ w' B.1
      refine ⟨w, ⟨fun B ↦ hw'.1 B.1 B.2, fun i ↦ ?_⟩, ?_⟩
      · have hi := hw'.2 i
        have hsum : (A *ᵥ w) i = ∑ B ∈ S, (B : Set I).indicator (fun _ ↦ w' B) i := by
          rw [← Finset.sum_coe_sort S]
          simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, w]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases hmem : i ∈ B.1
          · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hmem)]
            simp only [hmem, ↓reduceIte, one_mul]
          · rw [Set.indicator_of_notMem (fun h ↦ hmem (Finset.mem_coe.mp h))]
            simp only [hmem, ↓reduceIte, zero_mul]
        rwa [hsum]
      · dsimp only [c, dotProduct, w]
        simp only [one_mul]
        exact Finset.sum_coe_sort S w'
  have hDualSet :
      (· ⬝ᵥ b) '' {t : I → ℝ | 0 ≤ t ∧ c ≤ t ᵥ* A} =
        (fun t : I → ℝ ↦ ∑ i : I, t i) '' {t | IsFractionalCertificate f x t} := by
    ext r
    constructor
    · rintro ⟨t, ⟨ht0, hct⟩, rfl⟩
      refine ⟨t, ⟨ht0, fun B hB ↦ ?_⟩, by simp [b, dotProduct]⟩
      have hB' := hct ⟨B, hB⟩
      have hvec : (t ᵥ* A) ⟨B, hB⟩ = ∑ i ∈ B, t i := by
        simp only [A, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        simp only [Finset.filter_univ_mem]
      rwa [hvec] at hB'
    · rintro ⟨t, ⟨ht0, htB⟩, rfl⟩
      refine ⟨t, ⟨ht0, fun B ↦ ?_⟩, by simp [b, dotProduct]⟩
      have hvec : (t ᵥ* A) B = ∑ i ∈ B.1, t i := by
        simp only [A, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        simp only [Finset.filter_univ_mem]
      rw [hvec]
      exact htB B.1 B.2
  rw [hPrimalSet] at hGreat
  rw [hDualSet] at hLeast
  exact ⟨v, hGreat, hLeast⟩

/-- The primal fractional block sensitivity LP attains its maximum at `x`. -/
theorem exists_isGreatest_fractionalBlockPacking {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    IsGreatest ((fun w : Finset I → ℝ ↦ ∑ B ∈ sensitiveCoordSets f x, w B) ''
      {w | IsFractionalBlockPacking f x w}) (fractionalBlockSensitivityAt f x) := by
  let _ := Fintype.ofFinite I
  obtain ⟨v, hGreat, _⟩ := exists_common_primal_dual_optimum f x
  have hv : fractionalBlockSensitivityAt f x = v := by
    rw [fractionalBlockSensitivityAt]
    exact hGreat.csSup_eq
  rwa [hv]

/-- There exists an optimal primal fractional block packing achieving
`fractionalBlockSensitivityAt f x`. -/
theorem exists_optimal_fractionalBlockPacking {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    ∃ w : Finset I → ℝ, IsFractionalBlockPacking f x w ∧
      ∑ B ∈ sensitiveCoordSets f x, w B = fractionalBlockSensitivityAt f x := by
  obtain ⟨w, hw, hval⟩ := (exists_isGreatest_fractionalBlockPacking f x).1
  exact ⟨w, hw, hval⟩

/-- The dual fractional certificate LP attains its minimum at `x`. -/
theorem exists_isLeast_fractionalCertificate {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    IsLeast ((fun t : I → ℝ ↦ ∑ i : I, t i) '' {t | IsFractionalCertificate f x t})
      (fractionalCertificateComplexityAt f x) := by
  obtain ⟨v, _, hLeast⟩ := exists_common_primal_dual_optimum f x
  have hEqFun : (fun t : I → ℝ ↦ @Finset.sum I ℝ _ (@Finset.univ I (Fintype.ofFinite I)) t) =
      (fun t : I → ℝ ↦ ∑ i : I, t i) := by
    funext t
    exact sum_univ_eq_of_fintype (Fintype.ofFinite I) inferInstance t
  have hv : fractionalCertificateComplexityAt f x = v := by
    rw [fractionalCertificateComplexityAt, hEqFun]
    exact hLeast.isGLB.csInf_eq hLeast.nonempty
  rwa [hv]

/-- **Strong LP duality for fractional block sensitivity**: the primal maximum
`fractionalBlockSensitivityAt f x` equals the dual minimum
`fractionalCertificateComplexityAt f x`. -/
theorem fractionalBlockSensitivityAt_eq_fractionalCertificateComplexityAt
    {I : Type*} [Finite I] (f : (I → Bool) → Bool) (x : I → Bool) :
    fractionalBlockSensitivityAt f x = fractionalCertificateComplexityAt f x := by
  let _ := Fintype.ofFinite I
  obtain ⟨v, hGreat, hLeast⟩ := exists_common_primal_dual_optimum f x
  have h1 : fractionalBlockSensitivityAt f x = v := by
    rw [fractionalBlockSensitivityAt]
    exact hGreat.csSup_eq
  have h2 : fractionalCertificateComplexityAt f x = v := by
    have hLeast' := exists_isLeast_fractionalCertificate f x
    exact le_antisymm (hLeast'.2 hLeast.1) (hLeast.2 hLeast'.1)
  rw [h1, h2]

/-- Global strong LP duality: `fractionalBlockSensitivity f = fractionalCertificateComplexity f`. -/
theorem fractionalBlockSensitivity_eq_fractionalCertificateComplexity
    {I : Type*} [Finite I] (f : (I → Bool) → Bool) :
    fractionalBlockSensitivity f = fractionalCertificateComplexity f := by
  simp only [fractionalBlockSensitivity, fractionalCertificateComplexity,
    fractionalBlockSensitivityAt_eq_fractionalCertificateComplexityAt]

/-- There exists an optimal fractional certificate `t : I → ℝ` whose total weight equals
`fractionalBlockSensitivityAt f x`. -/
theorem exists_optimal_fractionalCertificate {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    ∃ t : I → ℝ, IsFractionalCertificate f x t ∧
      (∑ i : I, t i) = fractionalBlockSensitivityAt f x := by
  rw [fractionalBlockSensitivityAt_eq_fractionalCertificateComplexityAt]
  obtain ⟨t, ht, hval⟩ := (exists_isLeast_fractionalCertificate f x).1
  exact ⟨t, ht, hval⟩

/-- Lower-bound rule for `fractionalBlockSensitivityAt`: every primal-feasible packing has total
weight at most `fractionalBlockSensitivityAt f x`. -/
theorem sum_le_fractionalBlockSensitivityAt {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool}
    {w : Finset I → ℝ} (hw : IsFractionalBlockPacking f x w) :
    ∑ B ∈ sensitiveCoordSets f x, w B ≤ fractionalBlockSensitivityAt f x :=
  (exists_isGreatest_fractionalBlockPacking f x).2 ⟨w, hw, rfl⟩

/-- Upper-bound rule for `fractionalBlockSensitivityAt`: every fractional certificate has total
weight at least `fractionalBlockSensitivityAt f x`. -/
theorem fractionalBlockSensitivityAt_le_sum {I : Type*} [Fintype I]
    {f : (I → Bool) → Bool} {x : I → Bool}
    {t : I → ℝ} (ht : IsFractionalCertificate f x t) :
    fractionalBlockSensitivityAt f x ≤ ∑ i : I, t i := by
  rw [fractionalBlockSensitivityAt_eq_fractionalCertificateComplexityAt]
  exact (exists_isLeast_fractionalCertificate f x).2 ⟨t, ht, rfl⟩

/-- Fractional block sensitivity at any input is nonnegative. -/
theorem fractionalBlockSensitivityAt_nonneg {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  simpa using sum_le_fractionalBlockSensitivityAt (isFractionalBlockPacking_zero f x)

/-- Pointwise fractional block sensitivity is at most global fractional block sensitivity. -/
theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f := by
  rw [fractionalBlockSensitivity]
  let _ := Fintype.ofFinite (I → Bool)
  exact Finset.le_sup' (fractionalBlockSensitivityAt f) (Finset.mem_univ x)

/-- Global fractional block sensitivity is nonnegative. -/
theorem fractionalBlockSensitivity_nonneg {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) :
    0 ≤ fractionalBlockSensitivity f :=
  (fractionalBlockSensitivityAt_nonneg f (fun _ ↦ false)).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f (fun _ ↦ false))

/-- Some input attains `fractionalBlockSensitivity f`. -/
theorem exists_fractionalBlockSensitivityAt_eq {I : Type*} [Finite I]
    (f : (I → Bool) → Bool) :
    ∃ x : I → Bool, fractionalBlockSensitivityAt f x = fractionalBlockSensitivity f := by
  rw [fractionalBlockSensitivity]
  let _ := Fintype.ofFinite (I → Bool)
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fractionalBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- Pointwise fractional block sensitivity is at most `|I|`. -/
theorem fractionalBlockSensitivityAt_le_card {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    fractionalBlockSensitivityAt f x ≤ (Fintype.card I : ℝ) := by
  simpa using fractionalBlockSensitivityAt_le_sum (isFractionalCertificate_one f x)

/-- Global fractional block sensitivity is at most `|I|`. -/
theorem fractionalBlockSensitivity_le_card {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) :
    fractionalBlockSensitivity f ≤ (Fintype.card I : ℝ) := by
  rw [fractionalBlockSensitivity]
  let _ := Fintype.ofFinite (I → Bool)
  exact Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ fractionalBlockSensitivityAt_le_card f x

/-- If every sensitive block at `x` has cardinality at least `k > 0`, then
`fractionalBlockSensitivityAt f x ≤ |I| / k` (uniform dual certificate bound). -/
theorem fractionalBlockSensitivityAt_le_card_div {I : Type*} [Fintype I]
    {f : (I → Bool) → Bool} {x : I → Bool}
    {k : ℕ} (hk : 0 < k) (hmin : ∀ B ∈ sensitiveCoordSets f x, k ≤ B.card) :
    fractionalBlockSensitivityAt f x ≤ (Fintype.card I : ℝ) / (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcert : IsFractionalCertificate f x (fun _ ↦ (k : ℝ)⁻¹) := by
    refine ⟨fun _ ↦ by positivity, fun B hB ↦ ?_⟩
    have hcard : (k : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (hmin B hB)
    calc
      (1 : ℝ) = (k : ℝ) * (k : ℝ)⁻¹ := (mul_inv_cancel₀ hkR.ne').symm
      _ ≤ (B.card : ℝ) * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _i ∈ B, (k : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
  refine (fractionalBlockSensitivityAt_le_sum hcert).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Any single sensitive block `B` yields `1 ≤ fractionalBlockSensitivityAt f x`. -/
theorem one_le_fractionalBlockSensitivityAt_of_isSensitiveCoordSet {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool} {B : Finset I} (hB : IsSensitiveCoordSet f x B) :
    1 ≤ fractionalBlockSensitivityAt f x := by
  classical
  let w : Finset I → ℝ := fun C ↦ if C = B then 1 else 0
  have hw : IsFractionalBlockPacking f x w := by
    refine ⟨fun C _ ↦ by dsimp only [w]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    have hle : (∑ C ∈ sensitiveCoordSets f x, (C : Set I).indicator (fun _ ↦ w C) i) ≤
        ∑ C ∈ sensitiveCoordSets f x, if C = B then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun C _ ↦ ?_
      by_cases hi : i ∈ C
      · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi)]
      · rw [Set.indicator_of_notMem (fun h ↦ hi (Finset.mem_coe.mp h))]
        split_ifs <;> norm_num
    refine hle.trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have hsum : ∑ C ∈ sensitiveCoordSets f x, w C = 1 := by
    simp only [w, Finset.sum_ite_eq', mem_sensitiveCoordSets.mpr hB, ↓reduceIte]
  exact hsum ▸ sum_le_fractionalBlockSensitivityAt hw

/-- When no sensitive block exists at `x`, `fractionalBlockSensitivityAt f x = 0`. -/
theorem fractionalBlockSensitivityAt_eq_zero_of_isEmpty {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool}
    (h : sensitiveCoordSets f x = ∅) : fractionalBlockSensitivityAt f x = 0 := by
  let _ := Fintype.ofFinite I
  apply le_antisymm
  · have hcert : IsFractionalCertificate f x 0 := ⟨fun _ ↦ le_rfl, fun B hB ↦ by simp [h] at hB⟩
    simpa using fractionalBlockSensitivityAt_le_sum hcert
  · exact fractionalBlockSensitivityAt_nonneg f x

/-- `fractionalBlockSensitivityAt f x = 0` if and only if `sensitiveCoordSets f x = ∅`. -/
theorem fractionalBlockSensitivityAt_eq_zero_iff {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool} :
    fractionalBlockSensitivityAt f x = 0 ↔ sensitiveCoordSets f x = ∅ := by
  refine ⟨fun h0 ↦ ?_, fractionalBlockSensitivityAt_eq_zero_of_isEmpty⟩
  by_contra hne
  obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 := one_le_fractionalBlockSensitivityAt_of_isSensitiveCoordSet
    (mem_sensitiveCoordSets.mp hB)
  linarith

/-- `0 < fractionalBlockSensitivityAt f x` if and only if `sensitiveCoordSets f x` is nonempty. -/
theorem fractionalBlockSensitivityAt_pos_iff {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool} :
    0 < fractionalBlockSensitivityAt f x ↔ (sensitiveCoordSets f x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  constructor
  · intro h h0
    rw [fractionalBlockSensitivityAt_eq_zero_of_isEmpty h0] at h
    exact lt_irrefl 0 h
  · intro hne
    have hne0 : fractionalBlockSensitivityAt f x ≠ 0 :=
      fun h0 ↦ hne (fractionalBlockSensitivityAt_eq_zero_iff.mp h0)
    exact lt_of_le_of_ne (fractionalBlockSensitivityAt_nonneg f x) hne0.symm

/-- `1 ≤ fractionalBlockSensitivityAt f x` if and only if `sensitiveCoordSets f x` is nonempty. -/
theorem one_le_fractionalBlockSensitivityAt_iff {I : Type*} [Finite I]
    {f : (I → Bool) → Bool} {x : I → Bool} :
    1 ≤ fractionalBlockSensitivityAt f x ↔ (sensitiveCoordSets f x).Nonempty := by
  refine ⟨fun h1 ↦ fractionalBlockSensitivityAt_pos_iff.mp (by linarith), fun ⟨B, hB⟩ ↦
    one_le_fractionalBlockSensitivityAt_of_isSensitiveCoordSet (mem_sensitiveCoordSets.mp hB)⟩

end LinearPrograms

section CslibBridges

variable {n : ℕ}

/-- Pointwise block sensitivity is at most fractional block sensitivity:
`bs(f, x) ≤ fbs_x(f)`. -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt
    (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    (Cslib.QueryComplexity.blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  have hempty : (∅ : Finset (Cslib.QueryComplexity.Block n)) ∈
      Cslib.QueryComplexity.sensitiveFamilies f x := by
    rw [Cslib.QueryComplexity.mem_sensitiveFamilies]
    exact ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h _ _ _ ↦ (Finset.notMem_empty _ h).elim⟩
  obtain ⟨F, hF_mem, hF_card⟩ := Finset.exists_mem_eq_sup
    (Cslib.QueryComplexity.sensitiveFamilies f x) ⟨∅, hempty⟩ Finset.card
  rw [show Cslib.QueryComplexity.blockSensitivityAt f x = F.card from hF_card]
  have hF : Cslib.QueryComplexity.IsSensitiveFamily f x F :=
    Cslib.QueryComplexity.mem_sensitiveFamilies.mp hF_mem
  let w : Finset (Fin n) → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hF_sub : F ⊆ sensitiveCoordSets f x := fun B hB ↦
    mem_sensitiveCoordSets.mpr (isSensitiveCoordSet_iff_isSensitiveBlock.mpr (hF.1 B hB))
  have hw : IsFractionalBlockPacking f x w := by
    rw [isFractionalBlockPacking_iff_sum_filter]
    refine ⟨fun B _ ↦ by dsimp only [w]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    have hsub : ((sensitiveCoordSets f x).filter (i ∈ ·)).filter (· ∈ F) ⊆ F.filter (i ∈ ·) := by
      intro B hB
      simp only [Finset.mem_filter] at hB ⊢
      exact ⟨hB.2, hB.1.2⟩
    have hcard_le : (F.filter (i ∈ ·)).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro P Q hP hQ
      obtain ⟨hPF, hiP⟩ := Finset.mem_filter.mp hP
      obtain ⟨hQF, hiQ⟩ := Finset.mem_filter.mp hQ
      by_contra hPQ
      exact Finset.disjoint_left.mp (hF.2 hPF hQF hPQ) hiP hiQ
    calc
      ∑ B ∈ (sensitiveCoordSets f x).filter (i ∈ ·), w B
          = (((sensitiveCoordSets f x).filter (i ∈ ·)).filter (· ∈ F)).card := by
            simp only [w, Finset.sum_boole]
      _ ≤ (F.filter (i ∈ ·)).card := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ 1 := by exact_mod_cast hcard_le
  have hsum : ∑ B ∈ sensitiveCoordSets f x, w B = (F.card : ℝ) := by
    simp only [w, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hF_sub]
  exact hsum ▸ sum_le_fractionalBlockSensitivityAt hw

/-- Global block sensitivity is at most global fractional block sensitivity: `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity (f : Cslib.BooleanFunction n) :
    (Cslib.QueryComplexity.blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  have hsup : Cslib.QueryComplexity.blockSensitivity f ≤
      Finset.univ.sup' Finset.univ_nonempty (Cslib.QueryComplexity.blockSensitivityAt f) :=
    Finset.sup_le fun x hx ↦ Finset.le_sup' (Cslib.QueryComplexity.blockSensitivityAt f) hx
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (Cslib.QueryComplexity.blockSensitivityAt f)
  have hle : Cslib.QueryComplexity.blockSensitivity f ≤
      Cslib.QueryComplexity.blockSensitivityAt f x := hsup.trans_eq hx
  exact (Nat.cast_le.mpr hle).trans
    ((blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
      (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x))

/-- Pointwise fractional block sensitivity is at most deterministic certificate complexity:
`fbs_x(f) ≤ C(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt
    (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    fractionalBlockSensitivityAt f x ≤ (Cslib.QueryComplexity.certificateComplexityAt f x : ℝ) := by
  obtain ⟨S, hS_cert, hS_card⟩ := Cslib.QueryComplexity.exists_isCertificate_card_eq f x
  rw [← hS_card]
  let t : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have ht : IsFractionalCertificate f x t := by
    refine ⟨fun i ↦ by dsimp only [t]; split_ifs <;> norm_num, fun B hB ↦ ?_⟩
    have hBs : Cslib.QueryComplexity.IsSensitiveBlock f x B :=
      isSensitiveCoordSet_iff_isSensitiveBlock.mp (mem_sensitiveCoordSets.mp hB)
    obtain ⟨i, hi⟩ := Cslib.QueryComplexity.sensitiveBlock_inter_nonempty hBs hS_cert
    have hcard : (1 : ℝ) ≤ ((B ∩ S).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos ⟨i, hi⟩
    have hsum : ∑ j ∈ B, t j = ((B ∩ S).card : ℝ) := by
      simp only [t, Finset.sum_boole, Finset.filter_mem_eq_inter]
    linarith
  refine (fractionalBlockSensitivityAt_le_sum ht).trans_eq ?_
  simp only [t, Finset.sum_boole, Finset.filter_univ_mem]

/-- Global fractional block sensitivity is at most global certificate complexity:
`fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity (f : Cslib.BooleanFunction n) :
    fractionalBlockSensitivity f ≤ (Cslib.QueryComplexity.certificateComplexity f : ℝ) := by
  rw [fractionalBlockSensitivity]
  let _ := Fintype.ofFinite (Cslib.BitString n)
  refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  exact (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
    (Nat.cast_le.mpr (Cslib.QueryComplexity.certificateComplexityAt_le_certificateComplexity f x))

end CslibBridges

section MinimaxAndComposition

/-- **Light sensitive block lemma** (Kulkarni–Tal 2016): for every Boolean function
`f : (I → Bool) → Bool` on a finite coordinate set `I`, input `x : I → Bool` with
`0 < fractionalBlockSensitivityAt f x`, and coordinate probability distribution `p : I → ℝ`
(`∀ i, 0 ≤ p i` and `∑ i, p i = 1`), there exists a sensitive block `H ∈ sensitiveCoordSets f x`
whose `p`-mass satisfies `∑ i ∈ H, p i ≤ (fractionalBlockSensitivityAt f x)⁻¹`. -/
theorem exists_sensitiveCoordSet_sum_le_inv {I : Type*} [Fintype I]
    {f : (I → Bool) → Bool} {x : I → Bool} (hR : 0 < fractionalBlockSensitivityAt f x)
    {p : I → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1) :
    ∃ H ∈ sensitiveCoordSets f x, ∑ i ∈ H, p i ≤ (fractionalBlockSensitivityAt f x)⁻¹ := by
  classical
  set R := fractionalBlockSensitivityAt f x
  obtain ⟨w, hw, hw_sum⟩ := exists_optimal_fractionalBlockPacking f x
  have hweighted :
      ∑ H ∈ sensitiveCoordSets f x, w H * (∑ i ∈ H, p i) ≤ 1 := by
    calc
      ∑ H ∈ sensitiveCoordSets f x, w H * (∑ i ∈ H, p i)
          = ∑ H ∈ sensitiveCoordSets f x, ∑ i : I,
              p i * (H : Set I).indicator (fun _ ↦ w H) i := by
            refine Finset.sum_congr rfl fun H _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ H)]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi), mul_comm]
            · intro i _ hi
              rw [Set.indicator_of_notMem (fun h ↦ hi (Finset.mem_coe.mp h)), mul_zero]
      _ = ∑ i : I, p i * ∑ H ∈ sensitiveCoordSets f x,
            (H : Set I).indicator (fun _ ↦ w H) i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ ≤ ∑ i : I, p i * 1 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw.2 i) (hp_nonneg i)
      _ = 1 := by simp only [mul_one, hp_sum]
  by_contra! hgt
  have hstrict :
      1 < ∑ H ∈ sensitiveCoordSets f x, w H * (∑ i ∈ H, p i) := by
    have hpos_exists : ∃ H ∈ sensitiveCoordSets f x, 0 < w H := by
      by_contra! hle0
      have hzero : ∑ H ∈ sensitiveCoordSets f x, w H = 0 :=
        Finset.sum_eq_zero fun H hH ↦ le_antisymm (hle0 H hH) (hw.1 H hH)
      linarith
    obtain ⟨H₀, hH₀, hwH₀⟩ := hpos_exists
    calc
      (1 : ℝ) = R * R⁻¹ := (mul_inv_cancel₀ hR.ne').symm
      _ = ∑ H ∈ sensitiveCoordSets f x, w H * R⁻¹ := by
            rw [← Finset.sum_mul, hw_sum]
      _ < ∑ H ∈ sensitiveCoordSets f x, w H * (∑ i ∈ H, p i) := by
            refine Finset.sum_lt_sum (fun H hH ↦ ?_) ⟨H₀, hH₀, ?_⟩
            · exact mul_le_mul_of_nonneg_left (hgt H hH).le (hw.1 H hH)
            · exact mul_lt_mul_of_pos_left (hgt H₀ hH₀) hwH₀
  linarith

/-- **Minimax lower-bound criterion for fractional block sensitivity**: on a nonempty finite
coordinate set `I`, if `0 < R` and every probability distribution `p : I → ℝ` admits a sensitive
block `H ∈ sensitiveCoordSets f x` of `p`-mass at most `R⁻¹`, then
`R ≤ fractionalBlockSensitivityAt f x`. -/
theorem le_fractionalBlockSensitivityAt_of_forall_prob {I : Type*} [Fintype I] [Nonempty I]
    {f : (I → Bool) → Bool} {x : I → Bool} {R : ℝ} (hR : 0 < R)
    (hprob : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i : I, p i = 1) →
      ∃ H ∈ sensitiveCoordSets f x, ∑ i ∈ H, p i ≤ R⁻¹) :
    R ≤ fractionalBlockSensitivityAt f x := by
  have hcard_pos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_sum : ∑ _i : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  obtain ⟨H₀, hH₀, -⟩ := hprob (fun _ ↦ (Fintype.card I : ℝ)⁻¹)
    (fun _ ↦ by positivity) hunif_sum
  have hS_pos : 0 < fractionalBlockSensitivityAt f x :=
    fractionalBlockSensitivityAt_pos_iff.mpr ⟨H₀, hH₀⟩
  obtain ⟨t, ht, ht_sum⟩ := exists_optimal_fractionalCertificate f x
  set S := fractionalBlockSensitivityAt f x
  let p : I → ℝ := fun i ↦ t i / S
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (ht.1 i) hS_pos.le
  have hp_sum : ∑ i : I, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul, ht_sum]
    exact mul_inv_cancel₀ hS_pos.ne'
  obtain ⟨H, hH, hH_mass⟩ := hprob p hp_nonneg hp_sum
  have hcover : 1 ≤ ∑ i ∈ H, t i := ht.2 H hH
  have hmass' : (∑ i ∈ H, t i) / S ≤ R⁻¹ := by
    simpa only [p, div_eq_mul_inv, ← Finset.sum_mul] using hH_mass
  have h1 : 1 ≤ S * R⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hmass' hS_pos.le
    rw [mul_div_cancel₀ _ hS_pos.ne'] at hmul
    exact hcover.trans hmul
  have h2 := mul_le_mul_of_nonneg_right h1 hR.le
  rwa [one_mul, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at h2

/-- **Disjoint block composition lower bound for fractional block sensitivity** (Tal 2013;
Gilmer–Saks–Srinivasan 2016): if `f : (I → Bool) → Bool` has
`ρ₁ ≤ fractionalBlockSensitivityAt f (fun i ↦ g i (x i))` (`0 < ρ₁`) and every inner function
`g i : (J i → Bool) → Bool` has `ρ₂ ≤ fractionalBlockSensitivityAt (g i) (x i)` (`0 < ρ₂`),
then the composed Boolean function on `Σ i, J i` has fractional block sensitivity at least
`ρ₁ * ρ₂` at `fun ⟨i, j⟩ ↦ x i j`. -/
theorem fractionalBlockSensitivityAt_blockCompose_ge
    {I : Type*} {J : I → Type*} [Finite I] [∀ i, Finite (J i)]
    (f : (I → Bool) → Bool) (g : (i : I) → (J i → Bool) → Bool)
    (x : (i : I) → J i → Bool) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hf : ρ₁ ≤ fractionalBlockSensitivityAt f (fun i ↦ g i (x i)))
    (hg : ∀ i : I, ρ₂ ≤ fractionalBlockSensitivityAt (g i) (x i)) :
    ρ₁ * ρ₂ ≤
      fractionalBlockSensitivityAt
        (fun y : (Σ i, J i) → Bool ↦ f (fun i ↦ g i (fun j ↦ y ⟨i, j⟩)))
        (fun u ↦ x u.1 u.2) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : ∀ i, Fintype (J i) := fun i ↦ Fintype.ofFinite (J i)
  set z : I → Bool := fun i ↦ g i (x i)
  set F : ((Σ i, J i) → Bool) → Bool := fun y ↦ f (fun i ↦ g i (fun j ↦ y ⟨i, j⟩))
  set xFlat : (Σ i, J i) → Bool := fun u ↦ x u.1 u.2
  obtain ⟨B₀, hB₀⟩ := fractionalBlockSensitivityAt_pos_iff.mp (lt_of_lt_of_le hρ₁ hf)
  obtain ⟨i₀, _⟩ := (mem_sensitiveCoordSets.mp hB₀).nonempty
  obtain ⟨C₀, hC₀⟩ := fractionalBlockSensitivityAt_pos_iff.mp (lt_of_lt_of_le hρ₂ (hg i₀))
  obtain ⟨j₀, _⟩ := (mem_sensitiveCoordSets.mp hC₀).nonempty
  have : Nonempty (Σ i, J i) := ⟨⟨i₀, j₀⟩⟩
  refine le_fractionalBlockSensitivityAt_of_forall_prob (mul_pos hρ₁ hρ₂) fun p hp hp_sum ↦ ?_
  -- Step 1: Marginal distribution on outer coordinates `I`.
  let pI : I → ℝ := fun i ↦ ∑ j : J i, p ⟨i, j⟩
  have hpI_nonneg : ∀ i, 0 ≤ pI i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hp ⟨i, j⟩
  have hpI_sum : ∑ i : I, pI i = 1 := by
    simpa only [pI, Fintype.sum_sigma] using hp_sum
  obtain ⟨K, hK_mem, hK_mass⟩ :=
    exists_sensitiveCoordSet_sum_le_inv (lt_of_lt_of_le hρ₁ hf) hpI_nonneg hpI_sum
  have hK_bound : ∑ i ∈ K, pI i ≤ ρ₁⁻¹ :=
    hK_mass.trans (inv_anti₀ hρ₁ hf)
  -- Step 2: For each `i : I`, pick a light sensitive block `H i` for `g i` at `x i`.
  have hInner : ∀ i : I, ∃ Hi ∈ sensitiveCoordSets (g i) (x i),
      ∑ j ∈ Hi, p ⟨i, j⟩ ≤ pI i * ρ₂⁻¹ := by
    intro i
    have hgi_pos : 0 < fractionalBlockSensitivityAt (g i) (x i) := lt_of_lt_of_le hρ₂ (hg i)
    obtain ⟨Ci, hCi⟩ := fractionalBlockSensitivityAt_pos_iff.mp hgi_pos
    by_cases hpi : 0 < pI i
    · let q : J i → ℝ := fun j ↦ p ⟨i, j⟩ / pI i
      have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg (hp ⟨i, j⟩) hpi.le
      have hq_sum : ∑ j : J i, q j = 1 := by
        simp only [q, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hpi.ne'
      obtain ⟨Hi, hHi_mem, hHi_mass⟩ :=
        exists_sensitiveCoordSet_sum_le_inv hgi_pos hq_nonneg hq_sum
      have hHi_le : ∑ j ∈ Hi, q j ≤ ρ₂⁻¹ := hHi_mass.trans (inv_anti₀ hρ₂ (hg i))
      refine ⟨Hi, hHi_mem, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hHi_le hpi.le
      have hrewrite : pI i * (∑ j ∈ Hi, q j) = ∑ j ∈ Hi, p ⟨i, j⟩ := by
        simp only [q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ _ hpi.ne'
      rwa [hrewrite] at hmul
    · have hpi0 : pI i = 0 := le_antisymm (le_of_not_gt hpi) (hpI_nonneg i)
      have hpj0 : ∀ j : J i, p ⟨i, j⟩ = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hp ⟨i, j'⟩).mp hpi0 j (Finset.mem_univ j)
      refine ⟨Ci, hCi, ?_⟩
      simp only [hpj0, Finset.sum_const_zero, hpi0, zero_mul, le_refl]
  choose H hH_mem hH_mass using hInner
  -- Step 3: Lift `⋃_{i ∈ K} ({i} × H i)` to `Σ i, J i`.
  let Htot : Finset (Σ i, J i) :=
    K.biUnion fun i ↦ (H i).map ⟨Sigma.mk i, sigma_mk_injective⟩
  have hmem_Htot : ∀ (i : I) (j : J i), (⟨i, j⟩ : Σ i, J i) ∈ Htot ↔ i ∈ K ∧ j ∈ H i := by
    intro i j
    simp only [Htot, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i', hi'K, j', hj'H, heq⟩
      cases heq
      exact ⟨hi'K, hj'H⟩
    · rintro ⟨hiK, hjH⟩
      exact ⟨i, hiK, j, hjH, rfl⟩
  have hHtot_sens : Htot ∈ sensitiveCoordSets F xFlat := by
    rw [mem_sensitiveCoordSets, IsSensitiveCoordSet]
    have hchild : (fun i ↦ g i (fun j ↦ flipCoords Htot xFlat ⟨i, j⟩)) = flipCoords K z := by
      ext i
      by_cases hiK : i ∈ K
      · have hslice : (fun j ↦ flipCoords Htot xFlat ⟨i, j⟩) = flipCoords (H i) (x i) := by
          ext j
          by_cases hj : j ∈ H i
          · rw [flipCoords_apply_of_mem ((hmem_Htot i j).mpr ⟨hiK, hj⟩),
              flipCoords_apply_of_mem hj]
          · rw [flipCoords_apply_of_notMem (fun h ↦ hj ((hmem_Htot i j).mp h).2),
              flipCoords_apply_of_notMem hj]
        rw [hslice, (mem_sensitiveCoordSets.mp (hH_mem i)).eval_flipCoords,
          flipCoords_apply_of_mem hiK]
      · have hslice : (fun j ↦ flipCoords Htot xFlat ⟨i, j⟩) = x i := by
          ext j
          exact flipCoords_apply_of_notMem (fun h ↦ hiK ((hmem_Htot i j).mp h).1)
        rw [hslice, flipCoords_apply_of_notMem hiK]
    change f (fun i ↦ g i (fun j ↦ flipCoords Htot xFlat ⟨i, j⟩)) ≠ f z
    rw [hchild]
    exact mem_sensitiveCoordSets.mp hK_mem
  refine ⟨Htot, hHtot_sens, ?_⟩
  have hdisj : (K : Set I).PairwiseDisjoint
      (fun i ↦ (H i).map ⟨Sigma.mk i, sigma_mk_injective⟩) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu₁ hu₂
    obtain ⟨_, _, rfl⟩ := hu₁
    obtain ⟨_, _, h2⟩ := hu₂
    exact hne (congrArg Sigma.fst h2).symm
  calc
    ∑ u ∈ Htot, p u
        = ∑ i ∈ K, ∑ j ∈ H i, p ⟨i, j⟩ := by
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_map, Function.Embedding.coeFn_mk]
    _ ≤ ∑ i ∈ K, pI i * ρ₂⁻¹ := Finset.sum_le_sum fun i _ ↦ hH_mass i
    _ = (∑ i ∈ K, pI i) * ρ₂⁻¹ := (Finset.sum_mul K pI ρ₂⁻¹).symm
    _ ≤ ρ₁⁻¹ * ρ₂⁻¹ := mul_le_mul_of_nonneg_right hK_bound (by positivity)
    _ = (ρ₁ * ρ₂)⁻¹ := (mul_comm ρ₁⁻¹ ρ₂⁻¹).trans (mul_inv_rev ρ₁ ρ₂).symm

end MinimaxAndComposition

-- Non-vacuity benchmark: Boolean AND on `(true, true, true)` has `fbs = 3`.
example : fractionalBlockSensitivityAt
    (fun x : Cslib.BitString 3 ↦ x 0 && (x 1 && x 2)) (fun _ ↦ true) = 3 := by
  apply le_antisymm
  · simpa using fractionalBlockSensitivityAt_le_card
      (fun x : Cslib.BitString 3 ↦ x 0 && (x 1 && x 2)) (fun _ ↦ true)
  · have hfam : Cslib.QueryComplexity.IsSensitiveFamily
        (fun x : Cslib.BitString 3 ↦ x 0 && (x 1 && x 2)) (fun _ ↦ true)
        ({{0}, {1}, {2}} : Finset (Cslib.QueryComplexity.Block 3)) := by
      decide
    have hcard : (3 : ℝ) ≤ (Cslib.QueryComplexity.blockSensitivityAt
        (fun x : Cslib.BitString 3 ↦ x 0 && (x 1 && x 2)) (fun _ ↦ true) : ℝ) := by
      exact_mod_cast (show 3 ≤ Cslib.QueryComplexity.blockSensitivityAt _ _ from
        by simpa using Cslib.QueryComplexity.card_le_blockSensitivityAt hfam)
    exact hcard.trans (blockSensitivityAt_le_fractionalBlockSensitivityAt _ _)

end QueryComplexity

end PaperLib
