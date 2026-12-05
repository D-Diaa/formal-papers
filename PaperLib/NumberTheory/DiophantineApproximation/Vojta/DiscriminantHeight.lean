module

public import PaperLib.NumberTheory.Height.Resultant
public import PaperLib.NumberTheory.DiophantineApproximation.Vojta.Basic
public import TauCeti.NumberTheory.Height.Polynomial.Factor

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.FreeModule.CardQuotient
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.Different.Length
import TauCeti.RingTheory.DedekindDomain.Discriminant.Localization
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Trace.IntegralBasis

/-!
# Polynomial Discriminant Heights and Relative Logarithmic Discriminant Bounds

Archimedean, nonarchimedean, and global Weil height bounds for polynomial discriminants and the
Birch–Merriman–Silverman relative logarithmic discriminant bound for simple extensions of number
fields:

- **Absolute projective polynomial height** (`PaperLib.Polynomial.absLogHeight`) over number fields,
  with scalar and extension invariance, Gelfond factorization comparison
  (`PaperLib.Polynomial.sum_absLogHeight_le_absLogHeight_prod_add`), and two-sided root-height
  comparisons (`PaperLib.Polynomial.IsRootEnumeration.absLogHeight_le_sum_absLogHeight₁`,
  `PaperLib.Polynomial.IsRootEnumeration.sum_absLogHeight₁_le_absLogHeight_add`,
  `PaperLib.Polynomial.absLogHeight_le_sum_absLogHeight₁_roots`).
- **Local discriminant bounds**: algebraic-closure root-difference discriminant formula
  (`PaperLib.Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq_algebraicClosure`),
  archimedean Mahler/Landau bounds
  (`PaperLib.Polynomial.apply_discr_le_natDegree_pow_mul_mahlerMeasure_pow`,
  `PaperLib.Polynomial.apply_discr_le_natDegree_pow_mul_gaussNorm_pow`), and nonarchimedean
  Gauss-norm bound (`PaperLib.Polynomial.apply_discr_le_gaussNorm_pow`).
- **Global discriminant height & relative logarithmic discriminant bounds**:
  `PaperLib.Polynomial.Monic.absLogHeight₁_discr_le`, `PaperLib.Polynomial.absLogHeight₁_discr_le`,
  `PaperLib.Polynomial.exists_absLogHeight₁_discr_gt_without_leadingCoeff`,
  `PaperLib.NumberField.relRootDiscr_adjoinSimple_le`, and `PaperLib.NumberField.relLogDiscr_le`.

## Main declarations

* `PaperLib.Polynomial.absLogHeight`, `PaperLib.Polynomial.absLogHeight_def`,
  `PaperLib.Polynomial.absLogHeight_nonneg`, `PaperLib.Polynomial.absLogHeight_zero`,
  `PaperLib.Polynomial.absLogHeight_C`, `PaperLib.Polynomial.absLogHeight_smul`,
  `PaperLib.Polynomial.absLogHeight_C_mul`, `PaperLib.Polynomial.absLogHeight_X_sub_C`,
  `PaperLib.Polynomial.absLogHeight_map`,
  `PaperLib.Polynomial.sum_absLogHeight_le_absLogHeight_prod_add`,
  `PaperLib.Polynomial.absLogHeight_le_sum_absLogHeight₁_roots`.
* `PaperLib.Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq_algebraicClosure`,
  `PaperLib.Polynomial.apply_discr_le_natDegree_pow_mul_mahlerMeasure_pow`,
  `PaperLib.Polynomial.apply_discr_le_natDegree_pow_mul_gaussNorm_pow`,
  `PaperLib.Polynomial.apply_discr_le_gaussNorm_pow`.
* `PaperLib.Polynomial.Monic.absLogHeight₁_discr_le`, `PaperLib.Polynomial.absLogHeight₁_discr_le`,
  `PaperLib.Polynomial.exists_absLogHeight₁_discr_gt_without_leadingCoeff`,
  `PaperLib.Polynomial.absLogHeight₁_discr_X_sq_sub_two`.
* `PaperLib.NumberField.relRootDiscr_adjoinSimple_le`, `PaperLib.NumberField.relLogDiscr_le`,
  `PaperLib.NumberField.exists_relLogDiscr_eq_log_two_and_absLogHeight₁_eq_zero`.

## References

* K. Mahler, *An inequality for the discriminant of a polynomial*, Michigan Math. J. 11 (1964),
  257–262.
* B. J. Birch and J. R. Merriman, *Finiteness theorems for binary forms with given discriminant*,
  Proc. London Math. Soc. (3) 24 (1972), 385–394.
* J. H. Silverman, *Lower bounds for height functions*, Duke Math. J. 51 (1984), 395–403.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006.
* A. Bérczes, J.-H. Evertse, and K. Győry, *Effective results for hyper- and superelliptic
  equations over number fields*, Publ. Math. Debrecen 82 (2013), 727–756.
-/

public section

open scoped IntermediateField Matrix NumberField Polynomial nonZeroDivisors
open Finset Height IsDedekindDomain Module NumberField Polynomial

namespace PaperLib.Polynomial

/-! ### Absolute projective logarithmic height of univariate polynomials -/

section AbsLogHeight

universe u
variable {k : Type u} [Field k] [NumberField k]

/-- The **absolute projective logarithmic height** of a polynomial `f : k[X]` over a number field
`k`, defined as `f.logHeight / [k : ℚ]`. -/
noncomputable def absLogHeight (f : k[X]) : ℝ :=
  f.logHeight / (Module.finrank ℚ k : ℝ)

/-- Defining equation for `PaperLib.Polynomial.absLogHeight`. -/
theorem absLogHeight_def (f : k[X]) :
    absLogHeight f = f.logHeight / (Module.finrank ℚ k : ℝ) := by
  rw [absLogHeight]

/-- `PaperLib.Polynomial.absLogHeight` is always nonnegative. -/
theorem absLogHeight_nonneg (f : k[X]) : 0 ≤ absLogHeight f := by
  rw [absLogHeight_def]
  exact div_nonneg f.logHeight_nonneg (Nat.cast_nonneg _)

@[simp] theorem absLogHeight_zero : absLogHeight (0 : k[X]) = 0 := by simp [absLogHeight_def]

@[simp] theorem absLogHeight_one : absLogHeight (1 : k[X]) = 0 := by simp [absLogHeight_def]

@[simp] theorem absLogHeight_C (c : k) : absLogHeight (C c) = 0 := by simp [absLogHeight_def]

@[simp] theorem absLogHeight_X : absLogHeight (X : k[X]) = 0 := by simp [absLogHeight_def]

@[simp]
theorem absLogHeight_monomial (n : ℕ) (c : k) : absLogHeight (monomial n c) = 0 := by
  simp [absLogHeight_def]

@[simp]
theorem absLogHeight_X_pow (n : ℕ) : absLogHeight (X ^ n : k[X]) = 0 := by simp [absLogHeight_def]

@[simp]
theorem absLogHeight_neg (f : k[X]) : absLogHeight (-f) = absLogHeight f := by
  simp [absLogHeight_def]

/-- Nonzero scalar multiplication preserves the projective polynomial height `absLogHeight`. -/
@[simp]
theorem absLogHeight_smul (f : k[X]) {c : k} (hc : c ≠ 0) :
    absLogHeight (c • f) = absLogHeight f := by simp [absLogHeight_def, logHeight_smul f hc]

/-- Left multiplication by a nonzero constant polynomial preserves `absLogHeight`. -/
@[simp]
theorem absLogHeight_C_mul (f : k[X]) {c : k} (hc : c ≠ 0) :
    absLogHeight (C c * f) = absLogHeight f := by simp [absLogHeight_def, logHeight_C_mul f hc]

/-- The absolute projective logarithmic height of `X - C a` equals `absLogHeight₁ a`. -/
@[simp↓]
theorem absLogHeight_X_sub_C (a : k) :
    absLogHeight (X - C a) = NumberField.absLogHeight₁ a := by
  rw [absLogHeight_def, logHeight_X_sub_C, NumberField.absLogHeight₁_eq_div]

/-- Extension invariance of `PaperLib.Polynomial.absLogHeight` along finite extensions of number
fields. -/
@[simp]
theorem absLogHeight_map {L : Type*} [Field L] [NumberField L] [Algebra k L] (f : k[X]) :
    absLogHeight (f.map (algebraMap k L)) = absLogHeight f := by
  have hlt_f : f.natDegree < f.natDegree + 1 := Nat.lt_succ_self _
  have hlt_map : (f.map (algebraMap k L)).natDegree < f.natDegree + 1 :=
    natDegree_map_le.trans_lt hlt_f
  have hcomp : (fun i : Fin (f.natDegree + 1) ↦ (f.map (algebraMap k L)).coeff i) =
      algebraMap k L ∘ fun i : Fin (f.natDegree + 1) ↦ f.coeff i := by ext i; simp
  have hd_ne : (Module.finrank k L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [absLogHeight_def, absLogHeight_def, logHeight_eq_coeff_of_natDegree_lt _ hlt_map,
    logHeight_eq_coeff_of_natDegree_lt f hlt_f, hcomp, NumberField.logHeight_algebraMap,
    ← Module.finrank_mul_finrank ℚ k L, Nat.cast_mul, mul_comm (Module.finrank ℚ k : ℝ),
    mul_div_mul_left _ _ hd_ne]

/-- Subadditivity of `PaperLib.Polynomial.absLogHeight` under polynomial multiplication. -/
theorem absLogHeight_mul_le (f g : k[X]) :
    absLogHeight (f * g) ≤
      Real.log (min f.natDegree g.natDegree + 1 : ℕ) + absLogHeight f + absLogHeight g := by
  have hk_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.mpr Module.finrank_pos
  have hmul := logHeight_mul_le f g
  rw [NumberField.totalWeight_eq_finrank] at hmul
  rw [absLogHeight_def, absLogHeight_def, absLogHeight_def]
  have hdiv := div_le_div_of_nonneg_right hmul hk_pos.le
  rwa [add_div, add_div, mul_div_cancel_left₀ _ hk_pos.ne'] at hdiv

/-- **Gelfond's inequality** for absolute projective logarithmic polynomial heights over a number
field: the sum of factor heights is at most the height of the product plus `deg(∏ f_i) * log 2`. -/
theorem sum_absLogHeight_le_absLogHeight_prod_add {ι : Type*} (s : Finset ι) (f : ι → k[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ∑ i ∈ s, absLogHeight (f i) ≤
      absLogHeight (∏ i ∈ s, f i) + ((∏ i ∈ s, f i).natDegree : ℝ) * Real.log 2 := by
  have hk_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.mpr Module.finrank_pos
  have hdiv := div_le_div_of_nonneg_right (sum_logHeight_le_logHeight_prod_add s f hf) hk_pos.le
  simp_rw [absLogHeight_def]
  rw [← Finset.sum_div]
  exact hdiv.trans_eq (by rw [add_div, mul_assoc, mul_div_cancel_left₀ _ hk_pos.ne'])

/-- Two-factor form of `PaperLib.Polynomial.sum_absLogHeight_le_absLogHeight_prod_add`. -/
theorem absLogHeight_add_absLogHeight_le_absLogHeight_mul_add {f g : k[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    absLogHeight f + absLogHeight g ≤
      absLogHeight (f * g) + ((f * g).natDegree : ℝ) * Real.log 2 := by
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using
    sum_absLogHeight_le_absLogHeight_prod_add Finset.univ ![f, g]
      (by simp [Fin.forall_fin_two, hf, hg])

private lemma absLogHeight_prod_X_sub_C_le {L : Type*} [Field L] [NumberField L]
    {d : ℕ} (r : Fin d → L) :
    absLogHeight (∏ i : Fin d, (X - C (r i))) ≤
      (∑ i : Fin d, NumberField.absLogHeight₁ (r i)) + (d : ℝ) * Real.log 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hmul := absLogHeight_mul_le (X - C (r 0)) (∏ i : Fin d, (X - C (r i.succ)))
    rw [natDegree_X_sub_C, absLogHeight_X_sub_C] at hmul
    have hmin : ((min 1 (∏ i : Fin d, (X - C (r i.succ))).natDegree + 1 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.succ_le_succ (Nat.min_le_left 1 _)
    have hlog := Real.log_le_log (by positivity) hmin
    have hih := ih (fun i ↦ r i.succ)
    push_cast
    linarith

private lemma exists_splittingField_rootHeight_eq {E : Type*} [Field E] [CharZero E]
    [Algebra k E] {f : k[X]} {r : Fin f.natDegree → E} (hr : IsRootEnumeration f r)
    (hf : f ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (rL : Fin f.natDegree → L),
      (∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (rL i)) =
        (∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (r i)) ∧
      absLogHeight f = absLogHeight (∏ i : Fin f.natDegree, (X - C (rL i))) := by
  let L := f.SplittingField
  have _ : FiniteDimensional k L := Polynomial.IsSplittingField.finiteDimensional L f
  have _ : FiniteDimensional ℚ L := Module.Finite.trans (R := ℚ) k L
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let _ : NumberField L := ⟨⟩
  let φ : L →ₐ[k] E := Polynomial.SplittingField.lift f (hr.splits (by simp))
  obtain ⟨rL, hrL⟩ : ∃ rL : Fin f.natDegree → L, IsRootEnumeration f rL :=
    (exists_isRootEnumeration_iff_splits (by simp)).mpr (Polynomial.SplittingField.splits f)
  have hrφ : IsRootEnumeration f (φ ∘ rL) := hrL.map (by simp) φ φ.injective
  have hms : Finset.univ.val.map (φ ∘ rL) = Finset.univ.val.map r :=
    (isRootEnumeration_iff.mp hrφ).symm.trans (isRootEnumeration_iff.mp hr)
  have hsum_eq : (∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (rL i)) =
      ∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (r i) := by
    calc ∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (rL i)
        = ∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (φ (rL i)) :=
          Finset.sum_congr rfl fun i _ ↦ (NumberField.absLogHeight₁_map (φ : L →+* E) (rL i)).symm
      _ = ((Finset.univ.val.map (φ ∘ rL)).map NumberField.absLogHeight₁).sum := by
          rw [Multiset.map_map]; rfl
      _ = ((Finset.univ.val.map r).map NumberField.absLogHeight₁).sum := by rw [hms]
      _ = ∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (r i) := by
          rw [Multiset.map_map]; rfl
  have hlc : algebraMap k L f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap k L) (algebraMap k L).injective).mpr (leadingCoeff_ne_zero.mpr hf)
  have hht_eq : absLogHeight f = absLogHeight (∏ i : Fin f.natDegree, (X - C (rL i))) := by
    rw [← absLogHeight_map (L := L) f, hrL.map_eq_C_mul_prod_X_sub_C, absLogHeight_C_mul _ hlc]
  exact ⟨L, inferInstance, inferInstance, rL, hsum_eq, hht_eq⟩

/-- If `r : Fin f.natDegree → E` enumerates the roots of a nonzero polynomial `f : k[X]` in a
characteristic-zero extension `E / k`, then `absLogHeight f` is bounded above by the sum of the
absolute logarithmic heights of its roots plus `deg(f) * log 2`. -/
theorem IsRootEnumeration.absLogHeight_le_sum_absLogHeight₁ {E : Type*} [Field E] [CharZero E]
    [Algebra k E] {f : k[X]} {r : Fin f.natDegree → E} (hr : IsRootEnumeration f r)
    (hf : f ≠ 0) :
    absLogHeight f ≤
      (∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (r i)) +
        (f.natDegree : ℝ) * Real.log 2 := by
  obtain ⟨L, _, _, rL, hsum_eq, hht_eq⟩ := exists_splittingField_rootHeight_eq hr hf
  rw [hht_eq, ← hsum_eq]
  exact absLogHeight_prod_X_sub_C_le rL

/-- Gelfond root-height lower bound: if `r : Fin f.natDegree → E` enumerates the roots of a nonzero
polynomial `f : k[X]` in a characteristic-zero extension `E / k`, then the sum of the absolute
logarithmic heights of its roots is at most `absLogHeight f + deg(f) * log 2`. -/
theorem IsRootEnumeration.sum_absLogHeight₁_le_absLogHeight_add {E : Type*} [Field E] [CharZero E]
    [Algebra k E] {f : k[X]} {r : Fin f.natDegree → E} (hr : IsRootEnumeration f r)
    (hf : f ≠ 0) :
    ∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (r i) ≤
      absLogHeight f + (f.natDegree : ℝ) * Real.log 2 := by
  obtain ⟨L, _, _, rL, hsum_eq, hht_eq⟩ := exists_splittingField_rootHeight_eq hr hf
  have hgelf := sum_absLogHeight_le_absLogHeight_prod_add Finset.univ
    (fun i : Fin f.natDegree ↦ X - C (rL i)) (fun i _ ↦ X_sub_C_ne_zero (rL i))
  have hpdeg : (∏ i : Fin f.natDegree, (X - C (rL i))).natDegree = f.natDegree := by simp
  simp only [absLogHeight_X_sub_C, hpdeg] at hgelf
  rwa [← hsum_eq, hht_eq]

end AbsLogHeight

/-! ### Part (1): Root-difference discriminant and local archimedean / nonarchimedean bounds -/

section LocalDiscriminantBounds

/-- Every polynomial `f : k[X]` over a field `k` admits a degree-sized root enumeration
`r : Fin f.natDegree → AlgebraicClosure k` expressing `f.discr` as its leading-coefficient power
times the product of squared root differences. -/
theorem discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq_algebraicClosure
    {k : Type*} [Field k] (f : k[X]) :
    ∃ r : Fin f.natDegree → AlgebraicClosure k,
      IsRootEnumeration f r ∧
      algebraMap k (AlgebraicClosure k) f.discr =
        algebraMap k (AlgebraicClosure k) f.leadingCoeff ^ (2 * f.natDegree - 2) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : Fin f.natDegree → AlgebraicClosure k, IsRootEnumeration f r :=
    (exists_isRootEnumeration_iff_splits (by simp)).mpr (IsAlgClosed.splits _)
  exact ⟨r, hr, discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr⟩

/-- For any nonzero polynomial `f : k[X]` over a number field `k`, `absLogHeight f` is bounded
above by the sum of `absLogHeight₁` over its roots (with multiplicity) in `AlgebraicClosure k`
plus `deg(f) * log 2`. -/
theorem absLogHeight_le_sum_absLogHeight₁_roots {k : Type*} [Field k] [NumberField k]
    {f : k[X]} (hf : f ≠ 0) :
    absLogHeight f ≤
      ((f.aroots (AlgebraicClosure k)).map NumberField.absLogHeight₁).sum +
        (f.natDegree : ℝ) * Real.log 2 := by
  obtain ⟨r, hr, -⟩ := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq_algebraicClosure f
  have haroots : ((f.aroots (AlgebraicClosure k)).map NumberField.absLogHeight₁).sum =
      ∑ i : Fin f.natDegree, NumberField.absLogHeight₁ (r i) := by
    rw [aroots_def, isRootEnumeration_iff.mp hr, Multiset.map_map]; rfl
  rw [haroots]
  exact IsRootEnumeration.absLogHeight_le_sum_absLogHeight₁ hr hf

/-- **Archimedean Mahler discriminant bound** at an infinite place `v` of a field `k`: for
`f : k[X]` of degree `d = f.natDegree ≥ 1`,
`v f.discr ≤ d ^ d * (f.map v.embedding).mahlerMeasure ^ (2 * d - 2)`. -/
theorem apply_discr_le_natDegree_pow_mul_mahlerMeasure_pow {k : Type*} [Field k] {f : k[X]}
    (hd : 1 ≤ f.natDegree) (v : InfinitePlace k) :
    v f.discr ≤
      (f.natDegree : ℝ) ^ f.natDegree *
        (f.map v.embedding).mahlerMeasure ^ (2 * f.natDegree - 2) := by
  have hdeg : (f.map v.embedding).natDegree = f.natDegree := natDegree_map v.embedding
  rw [← v.norm_embedding_eq, ← discr_map_of_natDegree_eq v.embedding hdeg]
  simpa [hdeg] using
    norm_discr_le_natDegree_pow_mul_mahlerMeasure_pow (f := f.map v.embedding) (hdeg ▸ hd)

/-- **Archimedean Landau discriminant bound** at an infinite place `v` of a field `k`: for
`f : k[X]` of degree `d = f.natDegree ≥ 1`,
`v f.discr ≤ d ^ d * (d + 1) ^ (d - 1) * (f.gaussNorm v.val 1) ^ (2 * d - 2)`. -/
theorem apply_discr_le_natDegree_pow_mul_gaussNorm_pow {k : Type*} [Field k] {f : k[X]}
    (hd : 1 ≤ f.natDegree) (v : InfinitePlace k) :
    v f.discr ≤
      (f.natDegree : ℝ) ^ f.natDegree * (f.natDegree + 1 : ℝ) ^ (f.natDegree - 1) *
        (f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2) := by
  have hdeg : (f.map v.embedding).natDegree = f.natDegree := natDegree_map v.embedding
  have hsup : (f.map v.embedding).supNorm = f.gaussNorm v.val 1 := by
    simp only [gaussNorm_eq_iSup _ _ zero_le_one, one_pow, mul_one,
      supNorm_eq_iSup, coeff_map, InfinitePlace.norm_embedding_eq, InfinitePlace.coe_apply]
  have hlandau : (f.map v.embedding).mahlerMeasure ≤
      √((f.natDegree : ℝ) + 1) * f.gaussNorm v.val 1 := by
    calc (f.map v.embedding).mahlerMeasure
        ≤ (f.map v.embedding).l2Norm := (f.map v.embedding).mahlerMeasure_le_l2Norm
      _ ≤ √(((f.map v.embedding).natDegree : ℝ) + 1) * (f.map v.embedding).supNorm :=
          l2Norm_le_sqrt_add_one_mul_supNorm_of_degree_le degree_le_natDegree
      _ = √((f.natDegree : ℝ) + 1) * f.gaussNorm v.val 1 := by rw [hdeg, hsup]
  have hexp : 2 * f.natDegree - 2 = 2 * (f.natDegree - 1) := by omega
  have hpow : (f.map v.embedding).mahlerMeasure ^ (2 * f.natDegree - 2) ≤
      ((f.natDegree : ℝ) + 1) ^ (f.natDegree - 1) *
        (f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2) := by
    calc (f.map v.embedding).mahlerMeasure ^ (2 * f.natDegree - 2)
        ≤ (√((f.natDegree : ℝ) + 1) * f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2) :=
          pow_le_pow_left₀ (mahlerMeasure_nonneg _) hlandau _
      _ = (√((f.natDegree : ℝ) + 1) ^ 2) ^ (f.natDegree - 1) *
            (f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2) := by
          rw [mul_pow, ← pow_mul]; congr 2
      _ = ((f.natDegree : ℝ) + 1) ^ (f.natDegree - 1) *
            (f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2) := by
          rw [Real.sq_sqrt (by positivity)]
  calc v f.discr
      ≤ (f.natDegree : ℝ) ^ f.natDegree *
          (f.map v.embedding).mahlerMeasure ^ (2 * f.natDegree - 2) :=
        apply_discr_le_natDegree_pow_mul_mahlerMeasure_pow hd v
    _ ≤ (f.natDegree : ℝ) ^ f.natDegree *
          (((f.natDegree : ℝ) + 1) ^ (f.natDegree - 1) *
            (f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (f.natDegree : ℝ) ^ f.natDegree * (f.natDegree + 1 : ℝ) ^ (f.natDegree - 1) *
          (f.gaussNorm v.val 1) ^ (2 * f.natDegree - 2) := by ring

private lemma exists_localizationAtPrime_lift_of_gaussNorm {k : Type*} [Field k] [NumberField k]
    {f : k[X]} (hf : f ≠ 0) (v : HeightOneSpectrum (𝓞 k)) :
    ∃ (c : k) (G : (Localization.AtPrime v.asIdeal)[X]),
      c ≠ 0 ∧
      FinitePlace.mk v c = f.gaussNorm (FinitePlace.mk v).val 1 ∧
      G.map (algebraMap (Localization.AtPrime v.asIdeal) k) = C c⁻¹ * f ∧
      G.natDegree = f.natDegree := by
  classical
  let w : FinitePlace k := FinitePlace.mk v
  obtain ⟨m, hm⟩ := exists_eq_gaussNorm w.val 1 f
  have hm' : f.gaussNorm w.val 1 = w (f.coeff m) := by
    rw [hm, one_pow, mul_one]; rfl
  let c : k := f.coeff m
  obtain ⟨j, hj⟩ := support_nonempty.mpr hf
  have hj_pos : 0 < w (f.coeff j) := FinitePlace.pos_iff.mpr (mem_support_iff.mp hj)
  have hgauss_pos : 0 < f.gaussNorm w.val 1 := by
    have hle : w (f.coeff j) * 1 ^ j ≤ f.gaussNorm w.val 1 := le_gaussNorm w.val f zero_le_one j
    rw [one_pow, mul_one] at hle
    exact hj_pos.trans_le hle
  have hc0 : c ≠ 0 := by
    intro h0
    have hwc : w c = 0 := by rw [h0, map_zero]
    linarith [hm']
  let g : k[X] := C c⁻¹ * f
  have hg_deg : g.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hc0)
  have hv_int := v.integers_valuation_of_isLocalizationAtPrime
    (Localization.AtPrime v.asIdeal) (K := k)
  have hg_coeff (n : ℕ) : ∃ b : Localization.AtPrime v.asIdeal,
      algebraMap (Localization.AtPrime v.asIdeal) k b = g.coeff n := by
    apply hv_int.exists_of_le_one
    rw [← FinitePlace.mk_apply_le_one_iff]
    change w ((C c⁻¹ * f).coeff n) ≤ 1
    have hle : w (f.coeff n) * 1 ^ n ≤ f.gaussNorm w.val 1 := le_gaussNorm w.val f zero_le_one n
    rw [one_pow, mul_one] at hle
    rw [coeff_C_mul, map_mul, map_inv₀, show w c = f.gaussNorm w.val 1 from hm'.symm]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hgauss_pos.le)).trans_eq
      (inv_mul_cancel₀ hgauss_pos.ne')
  choose b hb using hg_coeff
  let G : (Localization.AtPrime v.asIdeal)[X] :=
    ∑ n ∈ Finset.range (g.natDegree + 1), monomial n (b n)
  have hG_map : G.map (algebraMap (Localization.AtPrime v.asIdeal) k) = g := by
    ext n
    rw [coeff_map, finsetSum_coeff]
    simp_rw [coeff_monomial_apply]
    by_cases hn : n < g.natDegree + 1
    · have hmem : n ∈ Finset.range (g.natDegree + 1) := Finset.mem_range.mpr hn
      simp [hmem, hb]
    · have hnot : n ∉ Finset.range (g.natDegree + 1) := Finset.mem_range.not.mpr hn
      simp [hnot, coeff_eq_zero_of_natDegree_lt (show g.natDegree < n by omega)]
  have hinj := IsFractionRing.injective (Localization.AtPrime v.asIdeal) k
  exact ⟨c, G, hc0, hm'.symm, hG_map,
    by rw [← hg_deg, ← hG_map, natDegree_map_eq_of_injective hinj]⟩

/-- **Nonarchimedean Gauss-norm discriminant bound**: at every finite place `w` of a number field
`k` and every nonzero polynomial `f : k[X]`,
`w f.discr ≤ (f.gaussNorm w.val 1) ^ (2 * f.natDegree - 2)`. -/
theorem apply_discr_le_gaussNorm_pow {k : Type*} [Field k] [NumberField k] {f : k[X]}
    (hf : f ≠ 0) (w : FinitePlace k) :
    w f.discr ≤ (f.gaussNorm w.val 1) ^ (2 * f.natDegree - 2) := by
  let v := w.maximalIdeal
  have hwv : FinitePlace.mk v = w := w.mk_maximalIdeal
  obtain ⟨c, G, hc0, hc_eq, hG_map, hG_deg⟩ := exists_localizationAtPrime_lift_of_gaussNorm hf v
  rw [hwv] at hc_eq
  have hf_eq : f = C c * (C c⁻¹ * f) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have hdeg_map : (G.map (algebraMap (Localization.AtPrime v.asIdeal) k)).natDegree =
      G.natDegree := by rw [hG_map, natDegree_C_mul (inv_ne_zero hc0), hG_deg]
  have hdiscr_f : f.discr = c ^ (2 * f.natDegree - 2) *
      algebraMap (Localization.AtPrime v.asIdeal) k G.discr := by
    conv_lhs => rw [hf_eq]
    rw [TauCeti.discr_C_mul c hc0, natDegree_C_mul (inv_ne_zero hc0),
      ← hG_map, discr_map_of_natDegree_eq _ hdeg_map]
  have hw_G : w (algebraMap (Localization.AtPrime v.asIdeal) k G.discr) ≤ 1 := by
    rw [← hwv, FinitePlace.mk_apply_le_one_iff]
    exact (v.integers_valuation_of_isLocalizationAtPrime
      (Localization.AtPrime v.asIdeal) (K := k)).map_le_one G.discr
  rw [hdiscr_f, map_mul, map_pow, hc_eq]
  exact mul_le_of_le_one_right (pow_nonneg (gaussNorm_nonneg _ _ zero_le_one) _) hw_G

end LocalDiscriminantBounds

/-! ### Part (2): Projective Weil height of the polynomial discriminant -/

section DiscriminantHeight

variable {k : Type*} [Field k] [NumberField k]

/-- **Discriminant height inequality for monic polynomials**: for every monic polynomial `f : k[X]`
of degree `d = f.natDegree ≥ 1` over a number field `k`,
`absLogHeight₁ f.discr ≤ 2 * (d - 1) * absLogHeight f + d * log d + (d - 1) * log (d + 1)`. -/
theorem Monic.absLogHeight₁_discr_le {f : k[X]} (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    NumberField.absLogHeight₁ f.discr ≤
      2 * ((f.natDegree : ℝ) - 1) * absLogHeight f +
        (f.natDegree : ℝ) * Real.log f.natDegree +
        ((f.natDegree : ℝ) - 1) * Real.log (f.natDegree + 1) := by
  classical
  let d := f.natDegree
  let C_arch : ℝ := (d : ℝ) ^ d * (d + 1 : ℝ) ^ (d - 1)
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC_one : 1 ≤ C_arch :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd_one) (one_le_pow₀ (by linarith))
  have hC_pos : 0 < C_arch := zero_lt_one.trans_le hC_one
  have harch (v : InfinitePlace k) :
      max (v f.discr) 1 ≤ C_arch * (f.gaussNorm v.val 1) ^ (2 * d - 2) := by
    refine max_le (apply_discr_le_natDegree_pow_mul_gaussNorm_pow hd v) ?_
    have h1 : 1 ≤ f.gaussNorm v.val 1 := by
      simpa [d, hf.coeff_natDegree] using le_gaussNorm v.val f zero_le_one d
    exact one_le_mul_of_one_le_of_one_le hC_one (one_le_pow₀ h1)
  have hfin (w : FinitePlace k) :
      max (w f.discr) 1 ≤ (f.gaussNorm w.val 1) ^ (2 * d - 2) := by
    refine max_le (apply_discr_le_gaussNorm_pow hf.ne_zero w) ?_
    have h1 : 1 ≤ f.gaussNorm w.val 1 := by
      simpa [d, hf.coeff_natDegree] using le_gaussNorm w.val f zero_le_one d
    exact one_le_pow₀ h1
  have hprod_arch :
      ∏ v : InfinitePlace k, max (v f.discr) 1 ^ v.mult ≤
        C_arch ^ Module.finrank ℚ k *
          (∏ v : InfinitePlace k, f.gaussNorm v.val 1 ^ v.mult) ^ (2 * d - 2) := by
    calc ∏ v : InfinitePlace k, max (v f.discr) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace k, (C_arch * (f.gaussNorm v.val 1) ^ (2 * d - 2)) ^ v.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦
            pow_le_pow_left₀ (by positivity) (harch v) v.mult
      _ = (∏ v : InfinitePlace k, C_arch ^ v.mult) *
            ∏ v : InfinitePlace k, (f.gaussNorm v.val 1 ^ v.mult) ^ (2 * d - 2) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun v _ ↦ by
            rw [mul_pow, ← pow_mul, mul_comm (2 * d - 2), pow_mul]
      _ = C_arch ^ Module.finrank ℚ k *
            (∏ v : InfinitePlace k, f.gaussNorm v.val 1 ^ v.mult) ^ (2 * d - 2) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Finset.prod_pow]
  have hsupp_l := FinitePlace.hasFiniteMulSupport_max_one f.discr
  have hsupp_g := hasFiniteMulSupport_gaussNorm hf.ne_zero
  have hfinprod_le :
      ∏ᶠ w : FinitePlace k, max (w f.discr) 1 ≤
        (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ (2 * d - 2) := by
    rw [finprod_eq_prod_of_mulSupport_subset _
        (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp_l.mem_toFinset.mpr hw))),
      finprod_eq_prod_of_mulSupport_subset _
        (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_g.mem_toFinset.mpr hw))),
      ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hfin w
  have harch_nonneg : 0 ≤ C_arch ^ Module.finrank ℚ k *
      (∏ v : InfinitePlace k, f.gaussNorm v.val 1 ^ v.mult) ^ (2 * d - 2) :=
    mul_nonneg (pow_nonneg hC_pos.le _)
      (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (gaussNorm_nonneg _ _ zero_le_one) _) _)
  have hmulH : Height.mulHeight₁ f.discr ≤
      C_arch ^ Module.finrank ℚ k * f.mulHeight ^ (2 * d - 2) := by
    calc Height.mulHeight₁ f.discr
        = (∏ v : InfinitePlace k, max (v f.discr) 1 ^ v.mult) *
            ∏ᶠ w : FinitePlace k, max (w f.discr) 1 := NumberField.mulHeight₁_eq f.discr
      _ ≤ (C_arch ^ Module.finrank ℚ k *
            (∏ v : InfinitePlace k, f.gaussNorm v.val 1 ^ v.mult) ^ (2 * d - 2)) *
            (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ (2 * d - 2) :=
          mul_le_mul hprod_arch hfinprod_le (finprod_nonneg fun _ ↦ by positivity) harch_nonneg
      _ = C_arch ^ Module.finrank ℚ k * f.mulHeight ^ (2 * d - 2) := by
          rw [mulHeight_eq_of_numberField hf.ne_zero,
            mul_pow (_ : ℝ) (_ : ℝ) (2 * d - 2), mul_assoc]
  have hk_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.mpr Module.finrank_pos
  have hlog := Real.log_le_log (Height.mulHeight₁_pos f.discr) hmulH
  rw [Real.log_mul (pow_pos hC_pos _).ne' (pow_ne_zero _ f.mulHeight_pos.ne'),
    Real.log_pow, Real.log_pow, ← Height.logHeight₁_eq_log_mulHeight₁,
    ← Polynomial.logHeight_eq_log_mulHeight] at hlog
  have hlogC : Real.log C_arch =
      (d : ℝ) * Real.log d + ((d : ℝ) - 1) * Real.log (d + 1) := by
    dsimp only [C_arch]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
  have hexp : ((2 * d - 2 : ℕ) : ℝ) = 2 * ((d : ℝ) - 1) := by
    have : 2 * d - 2 = 2 * (d - 1) := by omega
    rw [this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd, Nat.cast_one]
  rw [hlogC, hexp] at hlog
  rw [NumberField.absLogHeight₁_eq_div, absLogHeight_def]
  have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hk_pos.ne', mul_div_assoc] at hdiv
  dsimp only [d] at hdiv
  linarith

/-- **Discriminant height inequality for arbitrary polynomials**: for any polynomial `f : k[X]` of
degree `d = f.natDegree ≥ 1` over a number field `k`,
`absLogHeight₁ f.discr ≤ 2 * (d - 1) * (absLogHeight f + absLogHeight₁ f.leadingCoeff) +
  d * log d + (d - 1) * log (d + 1)`. -/
theorem absLogHeight₁_discr_le {f : k[X]} (hd : 1 ≤ f.natDegree) :
    NumberField.absLogHeight₁ f.discr ≤
      2 * ((f.natDegree : ℝ) - 1) *
          (absLogHeight f + NumberField.absLogHeight₁ f.leadingCoeff) +
        (f.natDegree : ℝ) * Real.log f.natDegree +
        ((f.natDegree : ℝ) - 1) * Real.log (f.natDegree + 1) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  let g : k[X] := C f.leadingCoeff⁻¹ * f
  have hg_monic : g.Monic := by
    change (C f.leadingCoeff⁻¹ * f).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf0
  have hg_deg : g.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero ha)
  have hg_ht : absLogHeight g = absLogHeight f := absLogHeight_C_mul f (inv_ne_zero ha)
  have hf_eq : f = C f.leadingCoeff * g := by
    dsimp only [g]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
  have hdiscr : f.discr = f.leadingCoeff ^ (2 * f.natDegree - 2) * g.discr := by
    conv_lhs => rw [hf_eq]
    rw [TauCeti.discr_C_mul f.leadingCoeff ha, hg_deg]
  have halg : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  have hmul := NumberField.absLogHeight₁_mul_le
    (Algebra.IsAlgebraic.isAlgebraic (f.leadingCoeff ^ (2 * f.natDegree - 2)))
    (Algebra.IsAlgebraic.isAlgebraic g.discr)
  rw [← hdiscr, NumberField.absLogHeight₁_pow] at hmul
  have hexp : ((2 * f.natDegree - 2 : ℕ) : ℝ) = 2 * ((f.natDegree : ℝ) - 1) := by
    have : 2 * f.natDegree - 2 = 2 * (f.natDegree - 1) := by omega
    rw [this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd, Nat.cast_one]
  have hg_bound := Monic.absLogHeight₁_discr_le hg_monic (hg_deg ▸ hd)
  rw [hg_deg, hg_ht] at hg_bound
  rw [hexp] at hmul
  linarith

/-- Sharpness counterexample showing that the monic hypothesis (or leading-coefficient height term
`2 * (d - 1) * absLogHeight₁ f.leadingCoeff`) cannot be omitted from `absLogHeight₁_discr_le`:
`f(X) = 10(X ^ 2 - 1) ∈ ℚ[X]` has degree `2`, `f.discr = 400 ≠ 0`, and projective height
`absLogHeight f = 0`, so `absLogHeight₁ f.discr = log 400 > 2 * log 2 + log 3 = log 12`. -/
theorem exists_absLogHeight₁_discr_gt_without_leadingCoeff :
    ∃ f : ℚ[X], 2 ≤ f.natDegree ∧ f.discr ≠ 0 ∧ absLogHeight f = 0 ∧
      2 * ((f.natDegree : ℝ) - 1) * absLogHeight f +
          (f.natDegree : ℝ) * Real.log f.natDegree +
          ((f.natDegree : ℝ) - 1) * Real.log (f.natDegree + 1) <
        NumberField.absLogHeight₁ f.discr := by
  let f : ℚ[X] := C 10 * (X ^ 2 - C 1)
  have hdeg_base : (X ^ 2 - C 1 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := 1)
  have hdeg : f.natDegree = 2 := by dsimp only [f]; rw [natDegree_C_mul (by norm_num), hdeg_base]
  have hdiscr : f.discr = 400 := by
    dsimp only [f]
    rw [TauCeti.discr_C_mul 10 (by norm_num), hdeg_base, discr_X_pow_sub_C]; norm_num
  have hht_base : (X ^ 2 - C 1 : ℚ[X]).mulHeight = 1 := by
    apply le_antisymm _ (Polynomial.one_le_mulHeight _)
    rw [mulHeight_eq_coeff_of_natDegree_lt _ (n := 3) (by omega)]
    have h1 : (fun i : Fin 3 ↦ (X ^ 2 - C 1 : ℚ[X]).coeff i) =
        fun i : Fin 3 ↦ (((![(-1 : 𝓞 ℚ), 0, 1] i : 𝓞 ℚ) : ℚ)) := by
      ext i; fin_cases i <;> simp [coeff_X_pow, coeff_one]
    rw [h1]
    have hne : (![(-1 : 𝓞 ℚ), 0, 1] : Fin 3 → 𝓞 ℚ) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    simpa [Module.finrank_self] using
      (NumberField.mulHeight_le_pow_finrank_of_forall_le hne (c := 1) fun i w ↦ by
        fin_cases i <;> simp)
  have hht : absLogHeight f = 0 := by
    dsimp only [f]
    rw [absLogHeight_C_mul _ (by norm_num), absLogHeight_def,
      Polynomial.logHeight_eq_log_mulHeight, hht_base, Real.log_one, zero_div]
  refine ⟨f, by omega, by rw [hdiscr]; norm_num, hht, ?_⟩
  rw [hdeg, hht, hdiscr, show (400 : ℚ) = ((400 : ℕ) : ℚ) by norm_num,
    NumberField.absLogHeight₁_natCast]
  have hlog : (2 : ℝ) * Real.log 2 + Real.log (2 + 1) = Real.log 12 := by
    have h2 : Real.log ((2 : ℝ) ^ 2) = (2 : ℝ) * Real.log 2 := by simp [Real.log_pow]
    rw [← h2, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlt : Real.log 12 < Real.log 400 := Real.log_lt_log (by norm_num) (by norm_num)
  push_cast; linarith

/-- Explicit `[Nontrivial]` evaluation of `PaperLib.Polynomial.Monic.absLogHeight₁_discr_le` on
`X ^ 2 - C 2 : ℚ[X]`: `discr(X ^ 2 - 2) = 8`, `absLogHeight₁ 8 = log 8`, and
`absLogHeight (X ^ 2 - 2) = log 2`. -/
theorem absLogHeight₁_discr_X_sq_sub_two :
    (X ^ 2 - C 2 : ℚ[X]).discr = 8 ∧
      NumberField.absLogHeight₁ (X ^ 2 - C 2 : ℚ[X]).discr = Real.log 8 ∧
      absLogHeight (X ^ 2 - C 2 : ℚ[X]) = Real.log 2 ∧
      NumberField.absLogHeight₁ (X ^ 2 - C 2 : ℚ[X]).discr ≤
        2 * (((X ^ 2 - C 2 : ℚ[X]).natDegree : ℝ) - 1) * absLogHeight (X ^ 2 - C 2 : ℚ[X]) +
          ((X ^ 2 - C 2 : ℚ[X]).natDegree : ℝ) * Real.log (X ^ 2 - C 2 : ℚ[X]).natDegree +
          (((X ^ 2 - C 2 : ℚ[X]).natDegree : ℝ) - 1) *
            Real.log ((X ^ 2 - C 2 : ℚ[X]).natDegree + 1) := by
  have hmon : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by decide)
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  have hdiscr : (X ^ 2 - C 2 : ℚ[X]).discr = 8 := by rw [discr_X_pow_sub_C]; norm_num
  have hdiscr_ht : NumberField.absLogHeight₁ (X ^ 2 - C 2 : ℚ[X]).discr = Real.log 8 := by
    rw [hdiscr, show (8 : ℚ) = ((8 : ℕ) : ℚ) by norm_num, NumberField.absLogHeight₁_natCast]
    norm_num
  have hmulH : (X ^ 2 - C 2 : ℚ[X]).mulHeight = 2 := by
    rw [mulHeight_eq_coeff_of_natDegree_lt _ (n := 3) (by omega)]
    apply le_antisymm
    · have h1 : (fun i : Fin 3 ↦ (X ^ 2 - C 2 : ℚ[X]).coeff i) =
          fun i : Fin 3 ↦ (((![(-2 : 𝓞 ℚ), 0, 1] i : 𝓞 ℚ) : ℚ)) := by
        ext i; fin_cases i <;> simp [coeff_X_pow, map_ofNat]
      rw [h1]
      have hne : (![(-2 : 𝓞 ℚ), 0, 1] : Fin 3 → 𝓞 ℚ) ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp at this
      simpa [Module.finrank_self] using
        (NumberField.mulHeight_le_pow_finrank_of_forall_le hne (c := 2) fun i w ↦ by
          fin_cases i
          · change w.val ((algebraMap (𝓞 ℚ) ℚ) (-2)) ≤ 2
            rw [map_neg, map_ofNat, w.val.map_neg]; change w 2 ≤ 2
            rw [← w.norm_embedding_eq, map_ofNat, Complex.norm_ofNat]
          · simp
          · change w.val ((algebraMap (𝓞 ℚ) ℚ) 1) ≤ 2
            rw [map_one, w.val.map_one]; norm_num)
    · have hcomp : ![-2, (1 : ℚ)] =
          (fun i : Fin 3 ↦ (X ^ 2 - C 2 : ℚ[X]).coeff i) ∘ ![0, 2] := by
        ext j; fin_cases j <;> simp [coeff_X_pow]
      have hle := Height.mulHeight_comp_le (![0, 2] : Fin 2 → Fin 3)
        (fun i : Fin 3 ↦ (X ^ 2 - C 2 : ℚ[X]).coeff i)
      rw [← hcomp, ← Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_neg,
        show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.mulHeight₁_natCast] at hle
      exact_mod_cast hle
  have hht : absLogHeight (X ^ 2 - C 2 : ℚ[X]) = Real.log 2 := by
    rw [absLogHeight_def, Polynomial.logHeight_eq_log_mulHeight, hmulH, Module.finrank_self,
      Nat.cast_one, div_one]
  exact ⟨hdiscr, hdiscr_ht, hht, Monic.absLogHeight₁_discr_le hmon (by omega)⟩

end DiscriminantHeight

end PaperLib.Polynomial

/-! ### Part (3): Relative logarithmic discriminant bound via Birch–Merriman lattices -/

namespace PaperLib.NumberField

section BirchMerriman

private def hornerPartial {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (θ : K) (b : ℕ → R) : ℕ → K
  | 0 => algebraMap R K (b 0)
  | j + 1 => θ * hornerPartial θ b j + algebraMap R K (b (j + 1))

private lemma hornerPartial_eq_sum {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (θ : K) (b : ℕ → R) (j : ℕ) :
    hornerPartial θ b j =
      ∑ m ∈ Finset.range (j + 1), algebraMap R K (b m) * θ ^ (j - m) := by
  induction j with
  | zero => simp [hornerPartial]
  | succ j ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [hornerPartial, ih, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
    refine congrArg (· + algebraMap R K (b (j + 1))) (Finset.sum_congr rfl fun m hm ↦ ?_)
    have hlt : m < j + 1 := Finset.mem_range.mp hm
    have hexp : j + 1 - m = (j - m) + 1 := by omega
    rw [hexp, pow_succ]; ring

private lemma hornerPartial_natDegree_eq_zero {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] [Algebra R K] [IsScalarTower R k K]
    {f : k[X]} {θ : K} (hroot : Polynomial.aeval θ f = 0) {b₀ : R}
    {c : ℕ → R} (hc : ∀ m, algebraMap R k (c m) = algebraMap R k b₀ * f.coeff m) :
    hornerPartial θ (fun m ↦ c (f.natDegree - m)) f.natDegree = 0 := by
  rw [hornerPartial_eq_sum]
  have hterm (m : ℕ) (_ : m ∈ Finset.range (f.natDegree + 1)) :
      algebraMap R K (c (f.natDegree - m)) * θ ^ (f.natDegree - m) =
        algebraMap R K b₀ *
          (algebraMap k K (f.coeff (f.natDegree - m)) * θ ^ (f.natDegree - m)) := by
    rw [IsScalarTower.algebraMap_apply R k K, hc, map_mul, ← IsScalarTower.algebraMap_apply R k K,
      mul_assoc]
  have hrefl := Finset.sum_range_reflect
    (fun i ↦ algebraMap k K (f.coeff i) * θ ^ i) (f.natDegree + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  have haeval : ∑ x ∈ Finset.range (f.natDegree + 1), algebraMap k K (f.coeff x) * θ ^ x =
      Polynomial.aeval θ f := by
    rw [Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun x _ ↦ (Algebra.smul_def _ _).symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrefl, haeval, hroot, mul_zero]

private lemma hornerPartial_mem_range_of_dedekind {R B K : Type*} [CommRing R] [CommRing B]
    [IsDedekindDomain B] [Field K] [Algebra R B] [Algebra B K] [Algebra R K]
    [IsScalarTower R B K] [IsFractionRing B K] {θ : K} {b : ℕ → R} {D : ℕ}
    (hD : hornerPartial θ b D = 0) {j : ℕ} (hj : j ≤ D) :
    hornerPartial θ b j ∈ (algebraMap B K).range := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun P ↦ ?_
  have hb_val (n : ℕ) : P.valuation K (algebraMap R K (b n)) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply R B K, P.valuation_of_algebraMap]
    exact P.intValuation_le_one _
  by_cases hθ : P.valuation K θ ≤ 1
  · clear hj hD
    induction j with
    | zero => exact hb_val 0
    | succ m ih =>
      rw [hornerPartial]
      exact ((P.valuation K).map_add _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hθ ih) (hb_val (m + 1)))
  · have hθ_gt : 1 < P.valuation K θ := not_le.mp hθ
    have hθ_ne : θ ≠ 0 := by rintro rfl; simp at hθ_gt
    have hθ_inv : P.valuation K θ⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hθ_gt.le
    have hback : ∀ t : ℕ, t ≤ D → P.valuation K (hornerPartial θ b (D - t)) ≤ 1 := by
      intro t
      induction t with
      | zero => intro _; simp [hD]
      | succ t ih =>
        intro ht
        have hstep : D - t = (D - (t + 1)) + 1 := by omega
        have hrec : hornerPartial θ b (D - (t + 1)) =
            θ⁻¹ * (hornerPartial θ b (D - t) - algebraMap R K (b (D - t))) := by
          rw [hstep, hornerPartial]; field_simp [hθ_ne]; ring
        rw [hrec, map_mul]
        exact mul_le_one' hθ_inv
          (((P.valuation K).map_sub _ _).trans (max_le (ih (by omega)) (hb_val _)))
    simpa [Nat.sub_sub_self hj] using hback (D - j) (Nat.sub_le D j)

private def birchMerrimanVec {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra k K] [Algebra R K]
    (pb : PowerBasis k K) (c : ℕ → R) (j : Fin pb.dim) : K :=
  if (j : ℕ) = 0 then 1
  else hornerPartial pb.gen (fun m ↦ c (pb.dim - m)) j - algebraMap R K (c (pb.dim - j))

private def birchMerrimanMatrix {R k : Type*} [CommRing R] [Field k] [Algebra R k]
    (D : ℕ) (c : ℕ → R) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 0 then (if (i : ℕ) = 0 then 1 else 0)
    else if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) then
      algebraMap R k (c (D - ((j : ℕ) - (i : ℕ))))
    else 0

private lemma birchMerrimanVec_eq_vecMul {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] [Algebra R K] [IsScalarTower R k K]
    (pb : PowerBasis k K) (c : ℕ → R) :
    birchMerrimanVec pb c =
      pb.basis ᵥ* (birchMerrimanMatrix pb.dim c).map (algebraMap k K) := by
  ext j
  rw [birchMerrimanVec, Matrix.vecMul, dotProduct]
  by_cases hj0 : (j : ℕ) = 0
  · simp only [hj0, ↓reduceIte, birchMerrimanMatrix, Matrix.map_apply, Matrix.of_apply]
    let i₀ : Fin pb.dim := ⟨0, pb.dim_pos⟩
    have hite (i : Fin pb.dim) :
        pb.basis i * algebraMap k K (if (i : ℕ) = 0 then 1 else 0) =
          if i = i₀ then 1 else 0 := by
      by_cases hi : i = i₀
      · subst hi; simp [i₀, PowerBasis.coe_basis]
      · have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hi, hne]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [hj0, ↓reduceIte, hornerPartial_eq_sum, Finset.sum_range_succ, Nat.sub_self,
      pow_zero, mul_one, add_sub_cancel_right, birchMerrimanMatrix, Matrix.map_apply,
      Matrix.of_apply, PowerBasis.coe_basis]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ pb.gen ^ i *
        algebraMap k K (if 1 ≤ i ∧ i ≤ (j : ℕ) then algebraMap R k (c (pb.dim - ((j : ℕ) - i)))
          else 0)) pb.dim]
    have hsub : Finset.filter (fun i ↦ 1 ≤ i ∧ i ≤ (j : ℕ)) (Finset.range pb.dim) =
        Finset.Icc 1 (j : ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 j.isLt, h⟩⟩
    have hsum1 :
        (∑ i ∈ Finset.range pb.dim, pb.gen ^ i *
          algebraMap k K (if 1 ≤ i ∧ i ≤ (j : ℕ) then
            algebraMap R k (c (pb.dim - ((j : ℕ) - i))) else 0)) =
        ∑ i ∈ Finset.Icc 1 (j : ℕ),
          pb.gen ^ i * algebraMap R K (c (pb.dim - ((j : ℕ) - i))) := by
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [← IsScalarTower.algebraMap_apply R k K]
      · simp
    rw [hsum1]
    refine Finset.sum_bij (fun m _ ↦ (j : ℕ) - m)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by rw [Finset.mem_range] at hm₁ hm₂; omega)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact ⟨(j : ℕ) - i, Finset.mem_range.mpr (by omega), by omega⟩)
      fun m hm ↦ by
        rw [Finset.mem_range] at hm
        have hjm : (j : ℕ) - ((j : ℕ) - m) = m := by omega
        rw [hjm, mul_comm]

private lemma det_birchMerrimanMatrix {R k : Type*} [CommRing R] [Field k] [Algebra R k]
    {D : ℕ} (hD : 1 ≤ D) (c : ℕ → R) :
    (birchMerrimanMatrix D c).det = algebraMap R k (c D) ^ (D - 1) := by
  have htri : (birchMerrimanMatrix (k := k) D c).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    dsimp only [birchMerrimanMatrix]; rw [Matrix.of_apply]
    split_ifs <;> first | omega | rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  let i₀ : Fin D := ⟨0, hD⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
  have hi₀_diag : birchMerrimanMatrix (k := k) D c i₀ i₀ = 1 := by
    dsimp only [birchMerrimanMatrix, i₀]; rw [Matrix.of_apply]; simp
  have hother : ∀ j ∈ Finset.univ.erase i₀,
      birchMerrimanMatrix (k := k) D c j j = algebraMap R k (c D) := fun j hj ↦ by
    have hj_ne : (j : ℕ) ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hj (Fin.ext h0)
    have hj_ge : 1 ≤ (j : ℕ) := by omega
    dsimp only [birchMerrimanMatrix]; rw [Matrix.of_apply]
    simp [hj_ne, hj_ge]
  rw [hi₀_diag, mul_one, Finset.prod_congr rfl hother, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

private lemma natCard_quotient_le_of_le {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hIJ : I ≤ J) :
    Nat.card (R ⧸ J) ≤ Nat.card (R ⧸ I) := by
  have _ : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have hmul := Submodule.card_quotient_mul_card_quotient J I hIJ
  have hpos : 0 < Nat.card (R ⧸ I) := Nat.card_pos
  have hmap_pos : 0 < Nat.card ↥(Submodule.map I.mkQ J) :=
    Nat.pos_of_mul_pos_right (hmul.symm ▸ hpos)
  nlinarith

private lemma isIntegralClosure_ringOfIntegers_over {k K : Type*} [Field k]
    [Field K] [NumberField K] [Algebra k K] :
    IsIntegralClosure (𝓞 K) (𝓞 k) K where
  algebraMap_injective := IsFractionRing.injective (𝓞 K) K
  isIntegral_iff {x} := by
    constructor
    · intro hx
      have _ : Algebra.IsIntegral ℤ (𝓞 k) :=
        ⟨fun y ↦ IsIntegralClosure.isIntegral ℤ k y⟩
      exact ⟨⟨x, isIntegral_trans (A := 𝓞 k) x hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral_coe y)

private lemma natCard_quotient_relDiscr_eq_natCard_quotient_span_discr
    {A K B L : Type*} [CommRing A] [IsPrincipalIdealRing A] [IsDedekindDomain A]
    [Field K] [CommRing B] [IsPrincipalIdealRing B] [IsDedekindDomain B]
    [Field L] [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K] [IsFractionRing B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {n : ℕ} (e : Module.Basis (Fin n) A B) :
    Nat.card (A ⧸ TauCeti.relDiscr A B) = Nat.card (A ⧸ Ideal.span {Algebra.discr A e}) := by
  have _ : Module.Free A B := Module.Free.of_basis e
  have _ : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    IsIntegralClosure.isLocalization A K L B
  let δ : B := Submodule.IsPrincipal.generator (differentIdeal A B)
  have hδ : differentIdeal A B = Ideal.span {δ} := (Ideal.span_singleton_generator _).symm
  have hδ0 : δ ≠ 0 := fun h0 ↦
    TauCeti.differentIdeal_ne_bot_of_isSeparable (R := A) (S := B) (K := K) (L := L)
      (by rw [hδ, h0, Ideal.span_singleton_zero])
  have hrel : TauCeti.relDiscr A B = Ideal.span {Algebra.norm A δ} := by
    rw [TauCeti.relDiscr_def, ← Ideal.spanNorm_eq, hδ, Ideal.spanNorm_singleton,
      Algebra.intNorm_eq_norm]
  have hdet_lmul : (Algebra.lmul A B δ).det = Algebra.norm A δ := rfl
  have hnorm_ne : Algebra.norm A δ ≠ 0 := by
    apply (IsFractionRing.injective A K).ne_iff.mp
    rw [map_zero, ← Algebra.norm_localization (R := A) (Rₘ := K) (S := B) (Sₘ := L) A⁰ δ,
      Algebra.norm_ne_zero_iff]
    exact (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hδ0
  have hcard1 : Nat.card (A ⧸ TauCeti.relDiscr A B) = Nat.card (B ⧸ differentIdeal A B) := by
    rw [hrel, ← hdet_lmul,
      ← LinearMap.card_quotient_range_eq_card_quotient_span_det (hdet_lmul.symm ▸ hnorm_ne), hδ]
    have hrange : LinearMap.range (Algebra.lmul A B δ) =
        (Ideal.span ({δ} : Set B)).restrictScalars A := by
      ext x; simp [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
    rw [hrange]; rfl
  have hcard2 : Nat.card (B ⧸ differentIdeal A B) =
      Nat.card ((Submodule.traceDual A K (1 : Submodule B L)) ⧸
        (1 : Submodule B L).comap (Submodule.traceDual A K (1 : Submodule B L)).subtype) :=
    Nat.card_congr (TauCeti.quotientDifferentIdealEquivTraceDualQuotient
      (K := K) (L := L) hδ).toEquiv
  have hcard3 :
      Nat.card ((Submodule.traceDual A K (1 : Submodule B L)) ⧸
        (1 : Submodule B L).comap (Submodule.traceDual A K (1 : Submodule B L)).subtype) =
      Nat.card ((Fin n → A) ⧸ LinearMap.range (Matrix.mulVecLin (Algebra.traceMatrix A e))) := by
    have heq_dual : (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A) =
        (Submodule.traceDual A K (1 : Submodule B L)).restrictScalars A :=
      Submodule.restrictScalars_traceDual.symm
    let eqv1 := Submodule.Quotient.equiv
      (LinearMap.range (e.algebraToTraceDual (K := K) (L := L)))
      (((1 : Submodule B L).comap
        (Submodule.traceDual A K (1 : Submodule B L)).subtype).restrictScalars A)
      (LinearEquiv.ofEq _ _ heq_dual)
      (by
        ext z
        simp only [Submodule.mem_map]
        constructor
        · rintro ⟨w, ⟨b_el, rfl⟩, rfl⟩
          exact Submodule.mem_one.mpr ⟨b_el, (e.coe_algebraToTraceDual (K := K) (L := L) b_el).symm⟩
        · intro hz
          obtain ⟨b_el, hb_el⟩ := Submodule.mem_one.mp hz
          refine ⟨e.algebraToTraceDual (K := K) (L := L) b_el, ⟨b_el, rfl⟩, Subtype.ext ?_⟩
          change (e.algebraToTraceDual (K := K) (L := L) b_el : L) = (z : L)
          rw [e.coe_algebraToTraceDual]
          exact hb_el)
    exact (Nat.card_congr eqv1.symm.toEquiv).trans
      (Nat.card_congr (e.traceDualQuotientEquiv (K := K) (L := L)).toEquiv)
  have hdiscr_ne : Algebra.discr A e ≠ 0 := by
    apply (IsFractionRing.injective A K).ne_iff.mp
    rw [map_zero, ← Algebra.discr_localizationLocalization A A⁰ L (Rₘ := K) e]
    exact Algebra.discr_not_zero_of_basis K (e.localizationLocalization K A⁰ L)
  have hcard4 :
      Nat.card ((Fin n → A) ⧸ LinearMap.range (Matrix.mulVecLin (Algebra.traceMatrix A e))) =
        Nat.card (A ⧸ Ideal.span {Algebra.discr A e}) := by
    rw [Matrix.card_quotient_range_mulVecLin_eq_card_quotient_span_det
      (by rwa [← Algebra.discr_def]), Algebra.discr_def]
  exact hcard1.trans (hcard2.trans (hcard3.trans hcard4))

private lemma span_discr_lift_le_span_discr_basis
    {R k B K : Type*} [CommRing R] [IsDomain R] [Field k] [CharZero k] [CommRing B]
    [IsDedekindDomain B] [Field K] [Algebra R k] [Algebra R B] [Algebra B K] [Algebra k K]
    [Algebra R K] [IsScalarTower R k K] [IsScalarTower R B K] [IsFractionRing R k]
    [IsFractionRing B K] [IsIntegralClosure B R K]
    (pb : PowerBasis k K) (hd : 2 ≤ pb.dim) (e : Module.Basis (Fin pb.dim) R B)
    {c_val : k} (hc0 : c_val ≠ 0) {G : R[X]}
    (hG_map : G.map (algebraMap R k) = C c_val⁻¹ * minpoly k pb.gen) :
    G.discr ≠ 0 ∧
      Ideal.span {G.discr} ≤ Ideal.span {Algebra.discr R e} ∧
      algebraMap R k G.discr = c_val⁻¹ ^ (2 * pb.dim - 2) * (minpoly k pb.gen).discr := by
  have _ : FiniteDimensional k K := pb.finite
  have _ : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  have _ : IsLocalization (Algebra.algebraMapSubmonoid B R⁰) K :=
    IsIntegralClosure.isLocalization R k K B
  let f := minpoly k pb.gen
  have hf_mon : f.Monic := minpoly.monic pb.isIntegral_gen
  have hf_irr : Irreducible f := minpoly.irreducible pb.isIntegral_gen
  let coeffR : ℕ → R := fun m ↦ G.coeff m
  have hb0_inv : algebraMap R k (coeffR pb.dim) = c_val⁻¹ := by
    have hmD := congrArg (fun p : k[X] ↦ p.coeff f.natDegree) hG_map
    rw [coeff_map, coeff_C_mul, hf_mon.coeff_natDegree, mul_one,
      show f.natDegree = pb.dim from pb.natDegree_minpoly] at hmD
    exact hmD
  have hcoeffR (m : ℕ) : algebraMap R k (coeffR m) =
      algebraMap R k (coeffR pb.dim) * f.coeff m := by
    have hm1 := congrArg (fun p : k[X] ↦ p.coeff m) hG_map
    simp only [coeff_map, coeff_C_mul] at hm1
    rw [hm1, hb0_inv]
  have hhorner0 : hornerPartial pb.gen (fun m ↦ coeffR (pb.dim - m)) pb.dim = 0 := by
    have hD_eq : f.natDegree = pb.dim := pb.natDegree_minpoly
    simpa [hD_eq] using hornerPartial_natDegree_eq_zero (minpoly.aeval k pb.gen) hcoeffR
  let u : Fin pb.dim → K := birchMerrimanVec pb coeffR
  have hu_mem (j : Fin pb.dim) : u j ∈ (algebraMap B K).range := by
    dsimp only [u, birchMerrimanVec]
    split_ifs with hj0
    · exact ⟨1, map_one _⟩
    · obtain ⟨y₁, hy₁⟩ :=
        hornerPartial_mem_range_of_dedekind (R := R) (B := B) hhorner0 j.isLt.le
      exact ⟨y₁ - algebraMap R B (coeffR (pb.dim - j)), by
        rw [map_sub, hy₁, ← IsScalarTower.algebraMap_apply R B K]⟩
  choose uB huB using hu_mem
  let eK : Module.Basis (Fin pb.dim) k K := e.localizationLocalization k R⁰ K
  let P_mat : Matrix (Fin pb.dim) (Fin pb.dim) R := Matrix.of fun i j ↦ e.repr (uB j) i
  have hu_eK : u = eK ᵥ* (P_mat.map (algebraMap R k)).map (algebraMap k K) := by
    ext j
    have hmap_P : P_mat.map (algebraMap R k) = eK.toMatrix u := by
      ext r s
      dsimp only [P_mat, eK]
      rw [Matrix.map_apply, Matrix.of_apply, Module.Basis.toMatrix_apply, ← huB s,
        Module.Basis.localizationLocalization_repr_algebraMap]
    rw [hmap_P, ← congrFun (Module.Basis.toMatrix_map_vecMul eK u) j]
  have hdiscr_u1 : Algebra.discr k u =
      algebraMap R k (P_mat.det ^ 2 * Algebra.discr R e) := by
    rw [hu_eK, Algebra.discr_of_matrix_vecMul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Algebra.discr_localizationLocalization R R⁰ K (Rₘ := k) e, map_mul, map_pow]
  have hdiscr_u2 : Algebra.discr k u =
      (algebraMap R k (coeffR pb.dim)) ^ (2 * pb.dim - 2) * f.discr := by
    rw [show u = pb.basis ᵥ* (birchMerrimanMatrix pb.dim coeffR).map (algebraMap k K) from
        birchMerrimanVec_eq_vecMul pb coeffR,
      Algebra.discr_of_matrix_vecMul, det_birchMerrimanMatrix (by omega) coeffR,
      Algebra.discr_powerBasis_eq_minpoly_discr pb, ← pow_mul]
    have hexp : (pb.dim - 1) * 2 = 2 * pb.dim - 2 := by omega
    rw [hexp]
  have hG_discr_k : algebraMap R k G.discr = c_val⁻¹ ^ (2 * pb.dim - 2) * f.discr := by
    have hdeg_map : (G.map (algebraMap R k)).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective R k) G
    rw [← discr_map_of_natDegree_eq (algebraMap R k) hdeg_map, hG_map,
      TauCeti.discr_C_mul c_val⁻¹ (inv_ne_zero hc0), pb.natDegree_minpoly]
  have hG_eq : G.discr = P_mat.det ^ 2 * Algebra.discr R e :=
    IsFractionRing.injective R k
      (hG_discr_k.trans ((hb0_inv ▸ hdiscr_u2).symm.trans hdiscr_u1))
  have hf_discr_ne : f.discr ≠ 0 := hf_mon.discr_ne_zero_iff.mpr hf_irr.separable
  have hG_discr_ne : G.discr ≠ 0 := fun h0 ↦
    mul_ne_zero (pow_ne_zero (2 * pb.dim - 2) (inv_ne_zero hc0)) hf_discr_ne
      (by rw [← hG_discr_k, h0, map_zero])
  exact ⟨hG_discr_ne, Ideal.span_singleton_le_span_singleton.mpr ⟨P_mat.det ^ 2,
    by rw [hG_eq, mul_comm]⟩, hG_discr_k⟩

private lemma local_absNorm_pow_multiplicity_relDiscr_le {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] (pb : PowerBasis k K) (hd : 2 ≤ pb.dim)
    (v : HeightOneSpectrum (𝓞 k)) :
    let f := minpoly k pb.gen
    let w := FinitePlace.mk v
    (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 k) (𝓞 K)) ≤
      (f.gaussNorm w.val 1) ^ (2 * pb.dim - 2) * (w f.discr)⁻¹ := by
  classical
  intro f w
  let R_v := Localization.AtPrime v.asIdeal
  let _ : Algebra R_v K := RingHom.toAlgebra ((algebraMap k K).comp (algebraMap R_v k))
  have _ : IsScalarTower R_v k K := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 k) R_v K := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap (𝓞 k) K x = (algebraMap k K) (algebraMap R_v k (algebraMap (𝓞 k) R_v x))
    rw [← IsScalarTower.algebraMap_apply (𝓞 k) R_v k, ← IsScalarTower.algebraMap_apply (𝓞 k) k K]
  let B_v := ↥(integralClosure R_v K)
  have _ : IsIntegralClosure (𝓞 K) (𝓞 k) K := isIntegralClosure_ringOfIntegers_over
  let φ_OK_Bv : 𝓞 K →+* B_v :=
    { toFun := fun y ↦ ⟨algebraMap (𝓞 K) K y,
        IsIntegral.tower_top (R := 𝓞 k)
          (IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral_coe y))⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let _ : Algebra (𝓞 K) B_v := φ_OK_Bv.toAlgebra
  have _ : IsScalarTower (𝓞 K) B_v K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 k) (𝓞 K) B_v := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K x).symm
  have _ : IsScalarTower (𝓞 k) R_v B_v := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply (𝓞 k) R_v K x)
  have _ : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K) v.asIdeal.primeCompl) B_v :=
    TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure
      (R := 𝓞 k) (Rₘ := R_v) (S := 𝓞 K) (Sₘ := B_v) (L := K) (M := v.asIdeal.primeCompl)
  have hsub_le : Algebra.algebraMapSubmonoid (𝓞 K) v.asIdeal.primeCompl ≤ (𝓞 K)⁰ :=
    algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul (𝓞 K)
      v.asIdeal.primeCompl_le_nonZeroDivisors
  have _ : IsDomain B_v := IsLocalization.isDomain_of_le_nonZeroDivisors B_v hsub_le
  have _ : IsDedekindDomain B_v := IsLocalization.isDedekindDomain (𝓞 K) hsub_le B_v
  have _ : IsPrincipalIdealRing B_v :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 K) v.asIdeal v.ne_bot
  have _ : IsFractionRing B_v K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Algebra.algebraMapSubmonoid (𝓞 K) v.asIdeal.primeCompl) B_v K
  have _ : Module.Finite R_v B_v :=
    Module.Finite.of_isLocalization (𝓞 k) (𝓞 K) v.asIdeal.primeCompl
  have _ : Module.IsTorsionFree R_v K := .trans_faithfulSMul R_v k K
  have _ : Module.IsTorsionFree R_v B_v := IsIntegralClosure.isTorsionFree R_v K
  have _ : Module.Free R_v B_v := Module.free_of_finite_type_torsion_free'
  have hcard_res : Nat.card (IsLocalRing.ResidueField R_v) = v.asIdeal.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R_v).toEquiv).symm
  have _ : Finite (IsLocalRing.ResidueField R_v) :=
    Nat.finite_of_card_ne_zero
      (by rw [hcard_res]; exact (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne')
  have _ : IsLocalization (Algebra.algebraMapSubmonoid B_v R_v⁰) K :=
    IsIntegralClosure.isLocalization R_v k K B_v
  let b0_basis := Module.Free.chooseBasis R_v B_v
  let e : Module.Basis (Fin pb.dim) R_v B_v :=
    b0_basis.reindex (Fintype.equivOfCardEq <| by
      rw [← Module.finrank_eq_card_basis (b0_basis.localizationLocalization k R_v⁰ K),
        pb.finrank, Fintype.card_fin])
  have hf_mon : f.Monic := minpoly.monic pb.isIntegral_gen
  obtain ⟨c_val, G, hc0, hc_eq, hG_map, -⟩ :=
    PaperLib.Polynomial.exists_localizationAtPrime_lift_of_gaussNorm hf_mon.ne_zero v
  obtain ⟨hG_discr_ne, hspan_le, hG_discr_k⟩ :=
    span_discr_lift_le_span_discr_basis pb hd e hc0 hG_map
  let m_v := multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 k) (𝓞 K))
  have hrel_le_pow : TauCeti.relDiscr R_v B_v ≤ IsLocalRing.maximalIdeal R_v ^ m_v := by
    have hmap := Ideal.map_mono (f := algebraMap (𝓞 k) R_v)
      (Ideal.dvd_iff_le.mp (pow_multiplicity_dvd v.asIdeal (TauCeti.relDiscr (𝓞 k) (𝓞 K))))
    rwa [TauCeti.relDiscr_localization v.asIdeal.primeCompl R_v B_v, Ideal.map_pow,
      Localization.AtPrime.map_eq_maximalIdeal] at hmap
  have hrel_ne_bot : TauCeti.relDiscr R_v B_v ≠ ⊥ :=
    TauCeti.relDiscr_eq_bot_iff.not.mpr
      (TauCeti.differentIdeal_ne_bot_of_isSeparable (R := R_v) (S := B_v) (K := k) (L := K))
  have hcard_chain : v.asIdeal.absNorm ^ m_v ≤ Nat.card (R_v ⧸ Ideal.span {G.discr}) := by
    calc v.asIdeal.absNorm ^ m_v
        = Nat.card (R_v ⧸ IsLocalRing.maximalIdeal R_v ^ m_v) := by
          rw [← hcard_res, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      _ ≤ Nat.card (R_v ⧸ TauCeti.relDiscr R_v B_v) :=
          natCard_quotient_le_of_le hrel_ne_bot hrel_le_pow
      _ = Nat.card (R_v ⧸ Ideal.span {Algebra.discr R_v e}) :=
          natCard_quotient_relDiscr_eq_natCard_quotient_span_discr (K := k) (L := K) e
      _ ≤ Nat.card (R_v ⧸ Ideal.span {G.discr}) :=
          natCard_quotient_le_of_le (mt Ideal.span_singleton_eq_bot.mp hG_discr_ne) hspan_le
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ_irr : Irreducible (algebraMap (𝓞 k) R_v ϖ) :=
    v.irreducible_algebraMap_localizationAtPrime hϖ
  obtain ⟨n_v, u_unit, hG_fac⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hG_discr_ne hϖ_irr
  have hcard_G : Nat.card (R_v ⧸ Ideal.span {G.discr}) = v.asIdeal.absNorm ^ n_v := by
    rw [hG_fac, Ideal.span_singleton_mul_left_unit u_unit.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ_irr.maximalIdeal_eq,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, hcard_res]
  have hw_u : w (algebraMap R_v k u_unit) = 1 :=
    (FinitePlace.mk_apply_eq_one_iff v _).mpr
      ((v.integers_valuation_of_isLocalizationAtPrime R_v (K := k)).valuation_unit u_unit)
  have hϖ_val : v.valuation k (algebraMap (𝓞 k) k ϖ) = WithZero.exp (-1 : ℤ) := by
    rw [← RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap, hϖ]
  have hϖ_ne : (algebraMap (𝓞 k) k ϖ) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hϖ_val
    exact WithZero.exp_ne_zero hϖ_val.symm
  have hw_ϖ : w (algebraMap R_v k (algebraMap (𝓞 k) R_v ϖ)) = (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 k) R_v k, w.apply_eq_absNorm_zpow hϖ_ne,
      FinitePlace.maximalIdeal_mk, hϖ_val, WithZero.log_exp, zpow_neg_one]
  have hw_G : (w (algebraMap R_v k G.discr))⁻¹ = (v.asIdeal.absNorm : ℝ) ^ n_v := by
    rw [hG_fac, map_mul, map_pow, map_mul, map_pow, hw_u, one_mul, hw_ϖ, inv_pow, inv_inv]
  have hG_val : w (algebraMap R_v k G.discr) =
      (f.gaussNorm w.val 1)⁻¹ ^ (2 * pb.dim - 2) * w f.discr := by
    rw [hG_discr_k, map_mul, map_pow, map_inv₀, hc_eq]
  have hreal_le : ((v.asIdeal.absNorm ^ m_v : ℕ) : ℝ) ≤ ((v.asIdeal.absNorm ^ n_v : ℕ) : ℝ) := by
    exact_mod_cast (hcard_chain.trans_eq hcard_G)
  rw [Nat.cast_pow, Nat.cast_pow, ← hw_G, hG_val, mul_inv, inv_pow, inv_inv] at hreal_le
  exact hreal_le

private lemma mahlerMeasure_map_starRingEnd (g : ℂ[X]) :
    (g.map (starRingEnd ℂ)).mahlerMeasure = g.mahlerMeasure := by
  by_cases hg : g = 0
  · simp [hg]
  have hsp : g.Splits := IsAlgClosed.splits g
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (RingHom.injective (starRingEnd ℂ)),
    hsp.roots_map_of_injective (RingHom.injective (starRingEnd ℂ)),
    Complex.norm_conj, Multiset.map_map]
  congr 2
  ext z
  simp

private lemma mahlerMeasure_prod_X_sub_C {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∏ i ∈ s, (X - C (z i))).mahlerMeasure = ∏ i ∈ s, max 1 ‖z i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, mahlerMeasure_X_sub_C, ih]

private lemma prod_mahlerMeasure_mul_finprod_gaussNorm_minpoly_eq
    {k : Type*} [Field k] [NumberField k] (α : AlgebraicClosure k) :
    let f := minpoly k α
    (∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) *
        (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) =
      absMulHeight₁ α ^ Module.finrank ℚ k⟮α⟯ := by
  classical
  intro f
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hf_mon : f.Monic := minpoly.monic hα_int
  have hf_irr : Irreducible f := minpoly.irreducible hα_int
  let d := f.natDegree
  have hd_eq : d = Module.finrank k k⟮α⟯ := (IntermediateField.adjoin.finrank hα_int).symm
  let L := f.SplittingField
  have _ : FiniteDimensional k L := Polynomial.IsSplittingField.finiteDimensional L f
  have _ : FiniteDimensional ℚ L := Module.Finite.trans (R := ℚ) k L
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let _ : NumberField L := ⟨⟩
  let N := Module.finrank k L
  have hN_ne : N ≠ 0 := Module.finrank_pos.ne'
  let fL : L[X] := f.map (algebraMap k L)
  obtain ⟨r, hr⟩ : ∃ r : Fin d → L, IsRootEnumeration f r :=
    (exists_isRootEnumeration_iff_splits (by simp [d])).mpr (Polynomial.SplittingField.splits f)
  have hfL_eq : fL = ∏ i : Fin d, (X - C (r i)) := by
    simpa [fL, hf_mon.leadingCoeff] using hr.map_eq_C_mul_prod_X_sub_C
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  have _ : CharZero (AdjoinRoot f) :=
    charZero_of_injective_algebraMap (algebraMap k (AdjoinRoot f)).injective
  have hr_ht (i : Fin d) : mulHeight₁ (r i) = absMulHeight₁ α ^ Module.finrank ℚ L := by
    have hroot_r : Polynomial.aeval (r i) f = 0 := by
      have hmem : r i ∈ (f.map (algebraMap k L)).roots := by
        rw [isRootEnumeration_iff.mp hr]
        exact Multiset.mem_map_of_mem r (Finset.mem_val.mpr (Finset.mem_univ i))
      exact (Polynomial.mem_aroots.mp hmem).2
    let φ₁ : AdjoinRoot f →+* L := AdjoinRoot.lift (algebraMap k L) (r i) hroot_r
    let φ₂ : AdjoinRoot f →+* AlgebraicClosure k :=
      AdjoinRoot.lift (algebraMap k (AlgebraicClosure k)) α (minpoly.aeval k α)
    have h1 : absMulHeight₁ (r i) = absMulHeight₁ (AdjoinRoot.root f) := by
      have hr_eq : φ₁ (AdjoinRoot.root f) = r i := AdjoinRoot.lift_root hroot_r
      rw [← hr_eq]
      exact NumberField.absMulHeight₁_map φ₁ (AdjoinRoot.root f)
    have h2 : absMulHeight₁ α = absMulHeight₁ (AdjoinRoot.root f) := by
      have hα_eq : φ₂ (AdjoinRoot.root f) = α := AdjoinRoot.lift_root (minpoly.aeval k α)
      rw [← hα_eq]
      exact NumberField.absMulHeight₁_map φ₂ (AdjoinRoot.root f)
    rw [h2, ← h1, NumberField.absMulHeight₁_eq_rpow,
      Real.rpow_inv_natCast_pow (Height.mulHeight₁_nonneg (r i)) Module.finrank_pos.ne']
  have hprod_mulH : (∏ i : Fin d, mulHeight₁ (r i)) =
      (absMulHeight₁ α ^ Module.finrank ℚ k⟮α⟯) ^ N := by
    rw [Finset.prod_congr rfl fun i _ ↦ hr_ht i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, ← pow_mul]
    congr 1
    rw [← Module.finrank_mul_finrank ℚ k L, ← Module.finrank_mul_finrank ℚ k k⟮α⟯, hd_eq]
    ring
  have harch_place (u' : InfinitePlace L) :
      (∏ i : Fin d, max (u' (r i)) 1) =
        (f.map (u'.comap (algebraMap k L)).embedding).mahlerMeasure := by
    let u := u'.comap (algebraMap k L)
    have hprod_M : (fL.map u'.embedding).mahlerMeasure = ∏ i : Fin d, max (u' (r i)) 1 := by
      have hmap_eq : fL.map u'.embedding = ∏ i : Fin d, (X - C (u'.embedding (r i))) := by
        rw [hfL_eq, Polynomial.map_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hmap_eq, mahlerMeasure_prod_X_sub_C]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [u'.norm_embedding_eq, max_comm]
    rw [← hprod_M]
    change ((f.map (algebraMap k L)).map u'.embedding).mahlerMeasure = _
    rw [Polynomial.map_map]
    rcases InfinitePlace.LiesOver.embedding_comp_eq_and_conjugate_embedding_comp_eq_or u' u with
      ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, show ComplexEmbedding.conjugate u.embedding = (starRingEnd ℂ).comp u.embedding
        from rfl, ← Polynomial.map_map, mahlerMeasure_map_starRingEnd]
  have harch_prod :
      (∏ u' : InfinitePlace L, (∏ i : Fin d, max (u' (r i)) 1) ^ u'.mult) =
        (∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) ^ N := by
    simp_rw [harch_place]
    rw [InfinitePlace.prod_comap_pow_mult
        (fun u : InfinitePlace k ↦ (f.map u.embedding).mahlerMeasure),
      ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun u _ ↦ pow_mul _ u.mult N
  have hfin_place (w' : FinitePlace L) :
      (∏ i : Fin d, max (w' (r i)) 1) = fL.gaussNorm w'.val 1 := by
    have hms : (∏ i : Fin d, (X - C (r i))) =
        (Finset.univ.val.map fun i : Fin d ↦ X - C (r i)).prod := rfl
    rw [hfL_eq, hms, gaussNorm_multiset_prod (fun a b ↦ w'.add_le a b) zero_le_one,
      Multiset.map_map]
    simp_rw [Function.comp_apply, gaussNorm_X_sub_C zero_le_one, max_comm, FinitePlace.coe_apply]
    rfl
  have hfin_prod :
      (∏ᶠ w' : FinitePlace L, fL.gaussNorm w'.val 1) =
        (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ N := by
    have hAk_pos : 0 < ∏ u : InfinitePlace k, f.gaussNorm u.val 1 ^ u.mult := by
      refine Finset.prod_pos fun u _ ↦ pow_pos ?_ u.mult
      have h1 : (1 : ℝ) ≤ f.gaussNorm u.val 1 := by
        simpa [d, hf_mon.coeff_natDegree] using le_gaussNorm u.val f zero_le_one d
      exact zero_lt_one.trans_le h1
    have hAL_eq : (∏ u' : InfinitePlace L, fL.gaussNorm u'.val 1 ^ u'.mult) =
        (∏ u : InfinitePlace k, f.gaussNorm u.val 1 ^ u.mult) ^ N := by
      let gk : InfinitePlace k → ℝ := fun u ↦ f.gaussNorm u.val 1
      have hg_u' (u' : InfinitePlace L) :
          fL.gaussNorm u'.val 1 = gk (u'.comap (algebraMap k L)) := by
        dsimp only [fL, gk]
        rw [gaussNorm_eq_iSup _ _ zero_le_one, gaussNorm_eq_iSup _ _ zero_le_one]
        congr 1; ext m; simp only [one_pow, mul_one, coeff_map]
        exact (u'.comap_apply (algebraMap k L) (f.coeff m)).symm
      simp_rw [hg_u']
      rw [InfinitePlace.prod_comap_pow_mult gk, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun u _ ↦ pow_mul _ u.mult N
    have hmulH_eq : fL.mulHeight = f.mulHeight ^ N := by
      have hlt1 : f.natDegree < d + 1 := Nat.lt_succ_self d
      have hlt2 : fL.natDegree < d + 1 := by simp [fL, d]
      have hcomp : (fun i : Fin (d + 1) ↦ fL.coeff i) =
          algebraMap k L ∘ fun i : Fin (d + 1) ↦ f.coeff i := by ext i; simp [fL]
      rw [mulHeight_eq_coeff_of_natDegree_lt fL hlt2, mulHeight_eq_coeff_of_natDegree_lt f hlt1,
        hcomp, NumberField.mulHeight_algebraMap]
    rw [mulHeight_eq_of_numberField (map_ne_zero hf_mon.ne_zero),
      mulHeight_eq_of_numberField hf_mon.ne_zero, mul_pow, hAL_eq] at hmulH_eq
    exact mul_left_cancel₀ (pow_pos hAk_pos N).ne' hmulH_eq
  have hlhs_N :
      ((∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) *
        (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1)) ^ N =
        ∏ i : Fin d, mulHeight₁ (r i) := by
    calc ((∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) *
            (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1)) ^ N
        = (∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) ^ N *
            (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ N := mul_pow _ _ N
      _ = (∏ u' : InfinitePlace L, (∏ i : Fin d, max (u' (r i)) 1) ^ u'.mult) *
            (∏ᶠ w' : FinitePlace L, ∏ i : Fin d, max (w' (r i)) 1) := by
          rw [← harch_prod, ← hfin_prod]
          exact congrArg (_ * ·) (finprod_congr fun w' ↦ (hfin_place w').symm)
      _ = ∏ i : Fin d, ((∏ u' : InfinitePlace L, max (u' (r i)) 1 ^ u'.mult) *
            (∏ᶠ w' : FinitePlace L, max (w' (r i)) 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_comm,
            prod_finprod_comm _ _ fun i _ ↦ FinitePlace.hasFiniteMulSupport_max_one (r i)]
          simp_rw [Finset.prod_pow]
      _ = ∏ i : Fin d, mulHeight₁ (r i) :=
          Finset.prod_congr rfl fun i _ ↦ (NumberField.mulHeight₁_eq (r i)).symm
  refine (pow_left_inj₀ ?_ ?_ hN_ne).mp (hlhs_N.trans hprod_mulH)
  · exact mul_nonneg (Finset.prod_nonneg fun u _ ↦ pow_nonneg (mahlerMeasure_nonneg _) _)
      (finprod_nonneg fun w ↦ gaussNorm_nonneg _ _ zero_le_one)
  · exact pow_nonneg (zero_le_one.trans (NumberField.one_le_absMulHeight₁ α)) _

private lemma finite_mulSupport_multiplicity_ideal {k : Type*} [Field k] [NumberField k]
    {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) :
    {w : FinitePlace k | multiplicity w.maximalIdeal.asIdeal I ≠ 0}.Finite := by
  refine ((Ideal.finite_factors hI).preimage
    (fun w₁ _ w₂ _ h ↦ (FinitePlace.maximalIdeal_inj w₁ w₂).mp h)).subset ?_
  intro w hw
  rw [Set.mem_ofPred_eq] at hw
  have h1 := pow_dvd_pow w.maximalIdeal.asIdeal (Nat.one_le_iff_ne_zero.mpr hw)
  rw [pow_one] at h1
  exact dvd_trans h1 (pow_multiplicity_dvd _ _)

private lemma absNorm_le_finprod_pow_mul_inv {k : Type*} [Field k] [NumberField k]
    {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) {g d_fn : FinitePlace k → ℝ} {m : ℕ}
    (hg : g.HasFiniteMulSupport) (hd : d_fn.HasFiniteMulSupport)
    (hle : ∀ w : FinitePlace k,
      (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I ≤
        g w ^ m * (d_fn w)⁻¹) :
    (Ideal.absNorm I : ℝ) ≤ (∏ᶠ w, g w) ^ m * (∏ᶠ w, d_fn w)⁻¹ := by
  classical
  have hfin_all := ((finite_mulSupport_multiplicity_ideal hI).union hg).union hd
  let S : Finset (FinitePlace k) := hfin_all.toFinset
  have habsNorm_S : (Ideal.absNorm I : ℝ) =
      ∏ w ∈ S, (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I := by
    have hfac := FinitePlace.finprod_finitePlace_pow_multiplicity hI
    have hsub1 : Function.mulSupport
        (fun w : FinitePlace k ↦ w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal I) ⊆
        (S : Set (FinitePlace k)) := fun w hw ↦ by
      rw [Finset.mem_coe, hfin_all.mem_toFinset]
      refine Or.inl (Or.inl ?_)
      rw [Set.mem_ofPred_eq]; intro hm0
      simp [Function.mem_mulSupport, hm0, Ideal.one_eq_top] at hw
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub1] at hfac
    conv_lhs => rw [← hfac]
    rw [map_prod Ideal.absNorm, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [map_pow, Nat.cast_pow]
  have hsub_g : Function.mulSupport g ⊆ (S : Set (FinitePlace k)) := fun w hw ↦
    Finset.mem_coe.mpr (hfin_all.mem_toFinset.mpr (Or.inl (Or.inr hw)))
  have hsub_d : Function.mulSupport d_fn ⊆ (S : Set (FinitePlace k)) := fun w hw ↦
    Finset.mem_coe.mpr (hfin_all.mem_toFinset.mpr (Or.inr hw))
  rw [habsNorm_S, finprod_eq_prod_of_mulSupport_subset g hsub_g,
    finprod_eq_prod_of_mulSupport_subset d_fn hsub_d,
    ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hle w

/-- **Multiplicative Birch–Merriman–Silverman relative root discriminant bound**: for every number
field `k` and `α : AlgebraicClosure k`,
`relRootDiscr k k⟮α⟯ ≤ [k(α) : k] * absMulHeight₁ α ^ (2 * ([k(α) : k] - 1))`. -/
theorem relRootDiscr_adjoinSimple_le (k : Type*) [Field k] [NumberField k]
    (α : AlgebraicClosure k) [NumberField k⟮α⟯] :
    relRootDiscr k k⟮α⟯ ≤
      (Module.finrank k k⟮α⟯ : ℝ) *
        absMulHeight₁ α ^ (2 * (Module.finrank k k⟮α⟯ - 1)) := by
  classical
  have _ : FiniteDimensional k k⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  let d := Module.finrank k k⟮α⟯
  have hd_pos : 1 ≤ d := Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · obtain ⟨x, hx⟩ : ∃ x : k, algebraMap k (AlgebraicClosure k) x = α := by
      have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd1.symm
      obtain ⟨x, hx⟩ := hbij.2 (IntermediateField.AdjoinSimple.gen k α)
      exact ⟨x, by simpa using congrArg (algebraMap k⟮α⟯ (AlgebraicClosure k)) hx⟩
    have hlog := relLogDiscr_algebraMap k x
    rw [hx, relLogDiscr_def] at hlog
    have hrd1 : relRootDiscr k k⟮α⟯ = 1 :=
      (Real.log_eq_zero.mp hlog).resolve_left (relRootDiscr_pos k k⟮α⟯).ne'
        |>.resolve_right (by linarith [one_le_relRootDiscr k k⟮α⟯])
    change relRootDiscr k k⟮α⟯ ≤ (d : ℝ) * absMulHeight₁ α ^ (2 * (d - 1))
    rw [hrd1, ← hd1]; simp
  · let pb : PowerBasis k k⟮α⟯ :=
      IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral α)
    have hpb_dim : pb.dim = d := pb.finrank.symm
    have hpb_gen_minpoly : minpoly k pb.gen = minpoly k α := by
      rw [IntermediateField.adjoin.powerBasis_gen]
      exact (minpoly.algHom_eq (IsScalarTower.toAlgHom k k⟮α⟯ (AlgebraicClosure k))
        (IsScalarTower.toAlgHom k k⟮α⟯ (AlgebraicClosure k)).injective _).symm
    let f := minpoly k pb.gen
    have hf_mon : f.Monic := minpoly.monic pb.isIntegral_gen
    have hf_irr : Irreducible f := minpoly.irreducible pb.isIntegral_gen
    have hf_discr_ne : f.discr ≠ 0 := hf_mon.discr_ne_zero_iff.mpr hf_irr.separable
    let 𝔇 := TauCeti.relDiscr (𝓞 k) (𝓞 k⟮α⟯)
    have hfinprod_le : (Ideal.absNorm 𝔇 : ℝ) ≤
        (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ (2 * d - 2) *
          (∏ᶠ w : FinitePlace k, w f.discr)⁻¹ :=
      absNorm_le_finprod_pow_mul_inv TauCeti.relDiscr_ne_bot
        (Polynomial.hasFiniteMulSupport_gaussNorm hf_mon.ne_zero)
        (FinitePlace.hasFiniteMulSupport hf_discr_ne) fun w ↦ by
          simpa only [f, 𝔇, hpb_dim, w.mk_maximalIdeal] using
            local_absNorm_pow_multiplicity_relDiscr_le pb (by omega) w.maximalIdeal
    have hpf : (∏ᶠ w : FinitePlace k, w f.discr)⁻¹ =
        ∏ u : InfinitePlace k, u f.discr ^ u.mult :=
      (eq_inv_of_mul_eq_one_left (NumberField.prod_abs_eq_one hf_discr_ne)).symm
    have hdeg_f : f.natDegree = d := pb.natDegree_minpoly.trans hpb_dim
    have harch_le : ∏ u : InfinitePlace k, u f.discr ^ u.mult ≤
        (d : ℝ) ^ Module.finrank ℚ k⟮α⟯ *
          (∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) ^ (2 * d - 2) := by
      calc ∏ u : InfinitePlace k, u f.discr ^ u.mult
          ≤ ∏ u : InfinitePlace k,
              ((d : ℝ) ^ d * (f.map u.embedding).mahlerMeasure ^ (2 * d - 2)) ^ u.mult := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u _ ↦
              pow_le_pow_left₀ (apply_nonneg u _) ?_ u.mult
            simpa [hdeg_f] using
              PaperLib.Polynomial.apply_discr_le_natDegree_pow_mul_mahlerMeasure_pow
                (f := f) (by omega) u
        _ = (∏ u : InfinitePlace k, ((d : ℝ) ^ d) ^ u.mult) *
              ∏ u : InfinitePlace k,
                ((f.map u.embedding).mahlerMeasure ^ u.mult) ^ (2 * d - 2) := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun u _ ↦ by
              rw [mul_pow, pow_right_comm (f.map u.embedding).mahlerMeasure _ u.mult]
        _ = (d : ℝ) ^ Module.finrank ℚ k⟮α⟯ *
              (∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) ^
                (2 * d - 2) := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← pow_mul,
              mul_comm d (Module.finrank ℚ k), Finset.prod_pow, Module.finrank_mul_finrank ℚ k k⟮α⟯]
    have hQ := hpb_gen_minpoly ▸ prod_mahlerMeasure_mul_finprod_gaussNorm_minpoly_eq α
    have hexp : 2 * d - 2 = 2 * (d - 1) := by omega
    have hnorm_bound : (Ideal.absNorm 𝔇 : ℝ) ≤
        ((d : ℝ) * absMulHeight₁ α ^ (2 * (d - 1))) ^ Module.finrank ℚ k⟮α⟯ := by
      calc (Ideal.absNorm 𝔇 : ℝ)
          ≤ (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ (2 * d - 2) *
              (∏ u : InfinitePlace k, u f.discr ^ u.mult) := by rwa [hpf] at hfinprod_le
        _ ≤ (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1) ^ (2 * d - 2) *
              ((d : ℝ) ^ Module.finrank ℚ k⟮α⟯ *
                (∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) ^
                  (2 * d - 2)) :=
            mul_le_mul_of_nonneg_left harch_le
              (pow_nonneg (finprod_nonneg fun _ ↦ gaussNorm_nonneg _ _ zero_le_one) _)
        _ = (d : ℝ) ^ Module.finrank ℚ k⟮α⟯ *
              ((∏ u : InfinitePlace k, (f.map u.embedding).mahlerMeasure ^ u.mult) *
                (∏ᶠ w : FinitePlace k, f.gaussNorm w.val 1)) ^ (2 * d - 2) := by rw [mul_pow]; ring
        _ = ((d : ℝ) * absMulHeight₁ α ^ (2 * (d - 1))) ^ Module.finrank ℚ k⟮α⟯ := by
            rw [hQ, hexp, mul_pow, ← pow_mul, mul_comm (Module.finrank ℚ k⟮α⟯), pow_mul]
    refine (pow_le_pow_iff_left₀ (relRootDiscr_pos k k⟮α⟯).le ?_
      (Module.finrank_pos (R := ℚ) (M := k⟮α⟯)).ne').mp (by rwa [relRootDiscr_pow_finrank])
    exact mul_nonneg (Nat.cast_nonneg d)
      (pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ α)) _)

/-- **Birch–Merriman–Silverman relative logarithmic discriminant bound**: for every number field `k`
and every `α : AlgebraicClosure k`,
`relLogDiscr k α ≤ 2 * ([k(α) : k] - 1) * absLogHeight₁ α + log [k(α) : k]`. -/
theorem relLogDiscr_le (k : Type*) [Field k] [NumberField k] (α : AlgebraicClosure k) :
    relLogDiscr k α ≤
      2 * ((Module.finrank k k⟮α⟯ : ℝ) - 1) * absLogHeight₁ α +
        Real.log (Module.finrank k k⟮α⟯) := by
  have _ : FiniteDimensional k k⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  have _ : FiniteDimensional ℚ k⟮α⟯ := Module.Finite.trans (R := ℚ) k k⟮α⟯
  let _ : NumberField k⟮α⟯ := ⟨⟩
  have hd_pos : 1 ≤ Module.finrank k k⟮α⟯ := Module.finrank_pos
  have hlog := Real.log_le_log (relRootDiscr_pos k k⟮α⟯) (relRootDiscr_adjoinSimple_le k α)
  have hmul_ne : (Module.finrank k k⟮α⟯ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hpow_pos : 0 < absMulHeight₁ α ^ (2 * (Module.finrank k k⟮α⟯ - 1)) :=
    pow_pos (zero_lt_one.trans_le (one_le_absMulHeight₁ α)) _
  rw [Real.log_mul hmul_ne hpow_pos.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hd_pos, Nat.cast_one, ← absLogHeight₁, ← relLogDiscr_def] at hlog
  linarith

/-- Sharpness and `[Nontrivial]` witness for `PaperLib.NumberField.relLogDiscr_le`: for a primitive
fourth root of unity `α ∈ AlgebraicClosure ℚ`, `[ℚ(α) : ℚ] = 2`, `absLogHeight₁ α = 0`, and
`relLogDiscr ℚ α = log 2 = 2 * (2 - 1) * absLogHeight₁ α + log 2`. -/
theorem exists_relLogDiscr_eq_log_two_and_absLogHeight₁_eq_zero :
    ∃ α : AlgebraicClosure ℚ,
      Module.finrank ℚ ℚ⟮α⟯ = 2 ∧
      absLogHeight₁ α = 0 ∧
      relLogDiscr ℚ α = Real.log 2 ∧
      relLogDiscr ℚ α =
        2 * ((Module.finrank ℚ ℚ⟮α⟯ : ℝ) - 1) * absLogHeight₁ α +
          Real.log (Module.finrank ℚ ℚ⟮α⟯) := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let φ : CyclotomicField 4 ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ζ : CyclotomicField 4 ℚ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  let α : AlgebraicClosure ℚ := φ ζ
  have hζ_prim : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hα_prim : IsPrimitiveRoot α 4 := hζ_prim.map_of_injective φ.injective
  have htop_cyc : IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField 4 ℚ)) = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic ζ), IntermediateField.top_toSubalgebra]
    simpa using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ_prim
  have hdeg_cyc : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hrange_eq : φ.fieldRange = ℚ⟮α⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← htop_cyc, IntermediateField.adjoin_map, Set.image_singleton]
  let σ : CyclotomicField 4 ℚ ≃ₐ[ℚ] ℚ⟮α⟯ :=
    (AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hrange_eq)
  have hdeg : Module.finrank ℚ ℚ⟮α⟯ = 2 := by rw [← σ.toLinearEquiv.finrank_eq, hdeg_cyc]
  have hht : absLogHeight₁ α = 0 := by
    rw [absLogHeight₁_eq_zero_iff (Algebra.IsIntegral.isIntegral α)]
    exact Or.inr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hα_prim.pow_eq_one⟩)
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  let _ : NumberField ℚ⟮α⟯ := ⟨⟩
  have hrd_α : rootDiscr ℚ⟮α⟯ = 2 := by
    rw [← rootDiscr_eq_of_algEquiv σ, rootDiscr_cyclotomicField_four.1]
  have hrel : relLogDiscr ℚ α = Real.log 2 := by
    rw [relLogDiscr_def]
    have hmul := rootDiscr_eq_mul_relRootDiscr ℚ ℚ⟮α⟯
    rw [hrd_α, rootDiscr_rat, one_mul] at hmul; rw [← hmul]
  exact ⟨α, hdeg, hht, hrel, by rw [hrel, hdeg, hht]; push_cast; ring⟩
end BirchMerriman
end PaperLib.NumberField
end
