/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.WeilHeightNorthcott.MorphismHeightNullstellensatz
public import PaperLib.AlgebraicGeometry.Arithmetic.WeilHeightNorthcott.WeilHeightSegre
public import TauCeti.LinearAlgebra.Projectivization.Veronese
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import PaperLib.NumberTheory.Height.PolyEval
import PaperLib.NumberTheory.Height.ProjectiveNorthcott
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MvPolynomial
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Projective Weil Heights, Algebraic Veronese Scaling, Functoriality, and Northcott Finiteness

This module develops product-formula place decompositions for `Projectivization.logHeight`,
Veronese homogeneity for `TauCeti.absoluteProjectiveTupleHeight` over arbitrary characteristic-zero
algebraic extensions `F / ℚ`, universal degree-`d` morphism functoriality across extensions `E / K`
and compositions, and Northcott finiteness for projective points of bounded field degree over `ℚ`,
proving all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

(Note: To avoid incompatible transitive build dependencies in
`PaperLib.AlgebraicGeometry.ArakelovHeight.NeronTateHeight`,
`PaperLib.LinearAlgebra.Projectivization.SegreVeronese`,
`PaperLib.NumberTheory.Height.ProjectiveMorphism`, and
`PaperLib.NumberTheory.Height.NorthcottNumber`, this module builds directly on
`TauCeti.absoluteProjectiveTupleHeight`, `Projectivization.veronese`,
`Projectivization.logHeight`, `MorphismHeightNullstellensatz`, and `WeilHeightSegre` without
duplicating their carriers.)

1. **Product-formula decomposition and primitive integer formula**:
   `Projectivization.logHeight_productFormula_wellDefined`,
   `Projectivization.logHeight_eq_of_proportional`,
   `Projectivization.log_absoluteProjectiveTupleHeight_primitiveIntRep`.
2. **Veronese homogeneity over algebraic extensions**:
   `Projectivization.log_absoluteProjectiveTupleHeight_veronese_rep`.
3. **Weil's Height Machine across extensions and compositions**:
   `MvPolynomial.IsAlgClosedBasePointFreeHomogeneous.map`,
   `Projectivization.exists_abs_log_absoluteProjectiveTupleHeight_algClosedHomogEvalMap_sub_le`,
   `Projectivization.exists_abs_logHeight_algClosedHomogEvalMap_comp_sub_le`.
4. **Northcott finiteness for bounded algebraic degree and bounded height**:
   `Projectivization.IsBoundedFieldDegreePoint` (with `_def`, `@[simp, grind =] _iff`, `_mono`,
   `_rat`), `Projectivization.northcott_boundedDegreeHeight_finite`,
   `Projectivization.boundedDegreeHeight_rat_veronese_witness`, and
   `Projectivization.northcott_boundedDegree_sharpness_witness`.
-/

open scoped LinearAlgebra.Projectivization Polynomial

public section

open Height MvPolynomial

/-! ### 1. Product-formula decomposition, primitive integers, and algebraic Veronese -/

namespace Projectivization

section ProductFormulaAndVeronese

private lemma iSup_abv_pos_of_ne_zero {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : AbsoluteValue K ℝ) {x : ι → K} (hx : x ≠ 0) : 0 < ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  exact (v.pos hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)

private lemma log_absTupleHeight_mk {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight (mk F x hx).rep) =
      Real.log (TauCeti.absoluteProjectiveTupleHeight x) := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep F x hx
  rw [← hu, Units.smul_def]
  congr 1
  exact TauCeti.absoluteProjectiveTupleHeight_smul x u.ne_zero
    (Algebra.IsAlgebraic.isAlgebraic (u : F))

private lemma log_absTupleHeight_eq_div_finrank {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (p : ℙ K (ι → K)) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) =
      p.logHeight / (Module.finrank ℚ K : ℝ) := by
  rw [TauCeti.absoluteProjectiveTupleHeight_eq, Real.log_rpow (Height.mulHeight_pos _),
    ← Height.logHeight_eq_log_mulHeight, ← logHeight_mk p.rep_ne_zero, Projectivization.mk_rep,
    inv_mul_eq_div]

/-- **Product-formula well-definedness of projective Weil height**: over any product-formula field
`K` (`Height.AdmissibleAbsValues K`), scaling a nonzero coordinate tuple `x : ι → K` by `c ≠ 0`
preserves `Projectivization.logHeight`, and `logHeight (mk K x hx)` decomposes into the explicit
local sum of `log (⨆ i, v (x i))` over archimedean and nonarchimedean places. -/
theorem logHeight_productFormula_wellDefined
    {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {x : ι → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    (mk K (c • x) (smul_ne_zero hc hx)).logHeight = (mk K x hx).logHeight ∧
    (mk K x hx).logHeight =
      (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ ↦
        Real.log (⨆ i, v (x i))).sum +
      ∑ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), Real.log (⨆ i, v.val (x i)) := by
  refine ⟨?_, ?_⟩
  · rw [logHeight_mk, logHeight_mk, logHeight_smul_eq_logHeight x hc]
  · rw [logHeight_mk, Height.logHeight_eq_log_mulHeight, Height.mulHeight_eq hx]
    have harch_ne : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ ↦
        ⨆ i, v (x i)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun hr ↦ ?_
      rcases Multiset.mem_map.mp hr with ⟨v, _, hv⟩
      exact (iSup_abv_pos_of_ne_zero v hx).ne' hv
    have hnonarch_ne :
        (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ≠ 0 :=
      finprod_ne_zero (fun v ↦ (iSup_abv_pos_of_ne_zero v.val hx).ne')
    have hlog_fp :
        Real.log (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (x i)) =
        ∑ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), Real.log (⨆ i, v.val (x i)) :=
      Real.log_finprod (fun v ↦ iSup_abv_pos_of_ne_zero v.val hx)
    rw [Real.log_mul harch_ne hnonarch_ne, Real.log_multiset_prod (fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨v, _, rfl⟩
      exact (iSup_abv_pos_of_ne_zero v hx).ne'),
      Multiset.map_map, hlog_fp]
    rfl

/-- Proportional nonzero tuples define projective points of equal `Projectivization.logHeight`. -/
theorem logHeight_eq_of_proportional
    {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) (hprop : ∃ c : Kˣ, (c : K) • x = y) :
    (mk K x hx).logHeight = (mk K y hy).logHeight := by
  obtain ⟨c, rfl⟩ := hprop
  exact (logHeight_productFormula_wellDefined hx c.ne_zero).1.symm

/-- Explicit formula for the absolute logarithmic projective height on a primitive integer tuple
over `ℚ`. -/
theorem log_absoluteProjectiveTupleHeight_primitiveIntRep {ι : Type*} [Fintype ι]
    {z : ι → ℤ} (hz : IsPrimitiveIntRep z) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight
        (mk ℚ (fun i ↦ (z i : ℚ)) hz.cast_ne_zero).rep) =
      Real.log (Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) := by
  rw [log_absTupleHeight_eq_div_finrank, Module.finrank_self, Nat.cast_one, div_one,
    logHeight_mk_eq_log_max_natAbs_of_isPrimitiveIntRep hz]

private lemma mulHeight_veroneseMonomials_eq {K : Type*} [Field K] [AdmissibleAbsValues K]
    {N : ℕ} [NeZero N] (d : ℕ) (v : Fin N → K) :
    Height.mulHeight (TauCeti.veroneseMonomials d v) = Height.mulHeight v ^ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have hsub : Subsingleton (Fin (TauCeti.veroneseDim N 0)) := by
      refine ⟨fun a b ↦ TauCeti.veroneseExponent_injective 0 (funext fun i ↦ ?_)⟩
      have ha := Finset.sum_eq_zero_iff.mp (TauCeti.sum_veroneseExponent 0 a) i (Finset.mem_univ i)
      have hb := Finset.sum_eq_zero_iff.mp (TauCeti.sum_veroneseExponent 0 b) i (Finset.mem_univ i)
      omega
    rw [Height.mulHeight_eq_one_of_subsingleton, pow_zero]
  · rcases eq_or_ne v 0 with rfl | hv
    · have h0 : TauCeti.veroneseMonomials d (0 : Fin N → K) = 0 := by
        ext k
        rw [TauCeti.veroneseMonomials_apply]
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, TauCeti.veroneseExponent N d k i ≠ 0 := by
          by_contra h
          push Not at h
          have hsum := TauCeti.sum_veroneseExponent d k
          simp [h] at hsum
          omega
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀)
      rw [h0, Height.mulHeight_zero, Height.mulHeight_zero, one_pow]
    · rw [← Height.mulHeight_pow v d]
      refine Height.mulHeight_eq_of_forall_iSup_eq fun w ↦ le_antisymm ?_ ?_
      · refine ciSup_le fun k ↦ ?_
        rw [TauCeti.veroneseMonomials_apply, map_prod]
        calc ∏ i : Fin N, w (v i ^ TauCeti.veroneseExponent N d k i)
            = ∏ i : Fin N, w (v i) ^ TauCeti.veroneseExponent N d k i := by simp [map_pow]
          _ ≤ ∏ i : Fin N, (⨆ j : Fin N, w (v j)) ^ TauCeti.veroneseExponent N d k i := by
              gcongr with i; exact Finite.le_ciSup_of_le i le_rfl
          _ = (⨆ j : Fin N, w (v j)) ^ d := by
              rw [Finset.prod_pow_eq_pow_sum, TauCeti.sum_veroneseExponent]
          _ = ⨆ j : Fin N, w ((v ^ d) j) := by
              obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
                (fun j : Fin N ↦ w (v j)) Finset.univ_nonempty
              have hmax : (⨆ j : Fin N, w (v j)) = w (v i₀) :=
                le_antisymm (ciSup_le fun j ↦ hi₀ j (Finset.mem_univ j))
                  (Finite.le_ciSup_of_le i₀ le_rfl)
              rw [hmax]
              refine le_antisymm (Finite.le_ciSup_of_le i₀ (by simp [map_pow]))
                (ciSup_le fun j ↦ ?_)
              simp only [Pi.pow_apply, map_pow]; gcongr; exact hi₀ j (Finset.mem_univ j)
      · refine ciSup_le fun i ↦ ?_
        let k₀ : Fin (TauCeti.veroneseDim N d) :=
          (TauCeti.veroneseExponentEquiv N d).symm ⟨Pi.single i d, Fintype.sum_pi_single' i d⟩
        exact Finite.le_ciSup_of_le k₀ (by simp [k₀, TauCeti.veroneseMonomials_apply,
          Fintype.prod_pow_pi_single])

/-- **Veronese `d`-homogeneity** of the absolute logarithmic projective height over any
characteristic-zero algebraic extension `F / ℚ`. -/
theorem log_absoluteProjectiveTupleHeight_veronese_rep {F : Type*} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {N : ℕ} [NeZero N] (d : ℕ) (p : ℙ F (Fin N → F)) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight (veronese F d p).rep) =
      (d : ℝ) * Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) := by
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨K, _, y, hy⟩ :=
    TauCeti.exists_numberField_comp (fun i : Fin N ↦ Algebra.IsAlgebraic.isAlgebraic (v i))
  have hvm : TauCeti.veroneseMonomials d v = algebraMap K F ∘ TauCeti.veroneseMonomials d y := by
    ext k
    simp [TauCeti.veroneseMonomials_apply, ← hy]
  rw [veronese_mk, log_absTupleHeight_mk, log_absTupleHeight_mk, hvm, ← hy,
    TauCeti.absoluteProjectiveTupleHeight_comp, TauCeti.absoluteProjectiveTupleHeight_comp,
    TauCeti.absoluteProjectiveTupleHeight_eq, TauCeti.absoluteProjectiveTupleHeight_eq,
    mulHeight_veroneseMonomials_eq d y,
    ← Real.rpow_natCast (Height.mulHeight y) d,
    ← Real.rpow_mul (Height.mulHeight_pos _).le, mul_comm (d : ℝ),
    Real.rpow_mul (Height.mulHeight_pos _).le, Real.rpow_natCast, Real.log_pow]

end ProductFormulaAndVeronese

end Projectivization

/-! ### 2. Weil's Height Machine across extensions and compositions -/

namespace MvPolynomial

/-- Base-change of geometric basepoint-freeness along any field extension `E / K` when `L / K` is
algebraically closed. -/
theorem IsAlgClosedBasePointFreeHomogeneous.map
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {ι ι' : Type*} [Finite ι] [Finite ι'] {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [Algebra K E] :
    IsAlgClosedBasePointFreeHomogeneous E (AlgebraicClosure E) d
      (fun j ↦ (P j).map (algebraMap K E)) := by
  let _ := Fintype.ofFinite ι'
  obtain ⟨m, Q, _, hPQ⟩ := hP.exists_homogeneous_nullstellensatz_cofactors
  refine IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz (m := m)
    (fun j ↦ (hP.isHomogeneous j).map (algebraMap K E))
    (Q := fun a ↦ (Q a).map (algebraMap K E)) (fun i ↦ ?_)
  have hmap := congrArg (MvPolynomial.map (algebraMap K E)) (hPQ i)
  simpa only [map_sum, map_mul, map_pow, map_X] using hmap

end MvPolynomial

namespace Projectivization

section WeilHeightMachine

/-- **Universal Weil Height Machine across all algebraic extensions `E / K`**: for a geometrically
basepoint-free homogeneous morphism `P` of degree `d` defined over a number field `K`, there is a
single constant `C ≥ 0` (independent of `E / K`) bounding the absolute height distortion of
`algClosedHomogEvalMap (hP.map E)` over every algebraic extension `E / K`. -/
theorem exists_abs_log_absoluteProjectiveTupleHeight_algClosedHomogEvalMap_sub_le
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosed L]
    {ι ι' : Type*} [Finite ι] [Finite ι'] {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
        (p : ℙ E (ι → E)),
        |Real.log (TauCeti.absoluteProjectiveTupleHeight
              (algClosedHomogEvalMap (hP.map E) p).rep) -
          (d : ℝ) * Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)| ≤ C := by
  let _ := Fintype.ofFinite ι'
  obtain ⟨m, Q, hQ, hPQ⟩ := hP.exists_homogeneous_nullstellensatz_cofactors
  refine ⟨NumberField.mvPolyTwoSidedConst P Q, NumberField.mvPolyTwoSidedConst_nonneg P Q,
    fun E _ _ _ _ p ↦ ?_⟩
  induction p using Projectivization.ind with | h x hx =>
  have hPE := hP.map E
  rw [algClosedHomogEvalMap_mk hPE hx, log_absTupleHeight_mk, log_absTupleHeight_mk]
  have heval_eq :
      (fun j ↦ ((P j).map (algebraMap K E)).eval x) = fun j ↦ MvPolynomial.aeval x (P j) := by
    ext j
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [heval_eq]
  exact NumberField.abs_log_absoluteProjectiveTupleHeight_aeval_sub_le hP.isHomogeneous hQ hPQ
    (fun i ↦ Algebra.IsAlgebraic.isAlgebraic (x i))

/-- **Functoriality of Weil's height machine under morphism composition**: composing two
geometrically basepoint-free homogeneous morphisms of degrees `d₁` and `d₂` yields bounded
deviation from `(d₁ * d₂) * h(p)`. -/
theorem exists_abs_logHeight_algClosedHomogEvalMap_comp_sub_le
    {K L : Type*} [Field K] [AdmissibleAbsValues K] [Field L] [Algebra K L] [IsAlgClosed L]
    {ι₁ ι₂ ι₃ : Type*} [Finite ι₁] [Finite ι₂] [Finite ι₃] {d₁ d₂ : ℕ}
    {P₁ : ι₂ → MvPolynomial ι₁ K} (hP₁ : IsAlgClosedBasePointFreeHomogeneous K L d₁ P₁)
    {P₂ : ι₃ → MvPolynomial ι₂ K} (hP₂ : IsAlgClosedBasePointFreeHomogeneous K L d₂ P₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℙ K (ι₁ → K),
      |(algClosedHomogEvalMap hP₂ (algClosedHomogEvalMap hP₁ p)).logHeight -
        ((d₁ * d₂ : ℕ) : ℝ) * p.logHeight| ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_logHeight_algClosedHomogEvalMap_sub_le hP₁
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_logHeight_algClosedHomogEvalMap_sub_le hP₂
  refine ⟨C₂ + (d₂ : ℝ) * C₁, by positivity, fun p ↦ ?_⟩
  have hcomp :
      (algClosedHomogEvalMap hP₂ (algClosedHomogEvalMap hP₁ p)).logHeight -
        ((d₁ * d₂ : ℕ) : ℝ) * p.logHeight =
      ((algClosedHomogEvalMap hP₂ (algClosedHomogEvalMap hP₁ p)).logHeight -
        (d₂ : ℝ) * (algClosedHomogEvalMap hP₁ p).logHeight) +
      (d₂ : ℝ) * ((algClosedHomogEvalMap hP₁ p).logHeight - (d₁ : ℝ) * p.logHeight) := by
    push_cast
    ring
  have hmul :
      |(d₂ : ℝ) * ((algClosedHomogEvalMap hP₁ p).logHeight - (d₁ : ℝ) * p.logHeight)| =
      (d₂ : ℝ) * |(algClosedHomogEvalMap hP₁ p).logHeight - (d₁ : ℝ) * p.logHeight| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d₂)]
  rw [hcomp]
  calc |((algClosedHomogEvalMap hP₂ (algClosedHomogEvalMap hP₁ p)).logHeight -
          (d₂ : ℝ) * (algClosedHomogEvalMap hP₁ p).logHeight) +
        (d₂ : ℝ) * ((algClosedHomogEvalMap hP₁ p).logHeight - (d₁ : ℝ) * p.logHeight)|
      ≤ |(algClosedHomogEvalMap hP₂ (algClosedHomogEvalMap hP₁ p)).logHeight -
          (d₂ : ℝ) * (algClosedHomogEvalMap hP₁ p).logHeight| +
        |(d₂ : ℝ) * ((algClosedHomogEvalMap hP₁ p).logHeight - (d₁ : ℝ) * p.logHeight)| :=
        abs_add_le _ _
    _ = |(algClosedHomogEvalMap hP₂ (algClosedHomogEvalMap hP₁ p)).logHeight -
          (d₂ : ℝ) * (algClosedHomogEvalMap hP₁ p).logHeight| +
        (d₂ : ℝ) * |(algClosedHomogEvalMap hP₁ p).logHeight - (d₁ : ℝ) * p.logHeight| := by
        rw [hmul]
    _ ≤ C₂ + (d₂ : ℝ) * C₁ :=
        add_le_add (h2 (algClosedHomogEvalMap hP₁ p))
          (mul_le_mul_of_nonneg_left (h1 p) (Nat.cast_nonneg d₂))

end WeilHeightMachine

/-! ### 3. Northcott's bounded-degree finiteness theorem and sharpness witnesses -/

section NorthcottBoundedDegree

/-- A projective point `p : ℙ F (ι → F)` has **field of definition degree at most `d`** over `ℚ`
if it admits a representative with entries in some finite-dimensional intermediate field
`K : IntermediateField ℚ F` of `ℚ`-dimension `Module.finrank ℚ K ≤ d`. -/
def IsBoundedFieldDegreePoint {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (d : ℕ) (p : ℙ F (ι → F)) : Prop :=
  ∃ K : IntermediateField ℚ F, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ d ∧
    ∃ (y : ι → K) (hy : y ≠ 0),
      p = mk F (fun i ↦ (y i : F)) (fun h ↦ hy (funext fun i ↦ Subtype.ext (congrFun h i)))

/-- Definitional unfolding of `Projectivization.IsBoundedFieldDegreePoint`. -/
theorem isBoundedFieldDegreePoint_def {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (d : ℕ) (p : ℙ F (ι → F)) :
    IsBoundedFieldDegreePoint d p =
      (∃ K : IntermediateField ℚ F, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ d ∧
        ∃ (y : ι → K) (hy : y ≠ 0),
          p = mk F (fun i ↦ (y i : F))
            (fun h ↦ hy (funext fun i ↦ Subtype.ext (congrFun h i)))) := by
  rw [IsBoundedFieldDegreePoint]

/-- Equivalence characterizing `Projectivization.IsBoundedFieldDegreePoint`. -/
@[simp, grind =] theorem isBoundedFieldDegreePoint_iff {F : Type*} [Field F] [CharZero F]
    {ι : Type*} (d : ℕ) (p : ℙ F (ι → F)) :
    IsBoundedFieldDegreePoint d p ↔
      ∃ K : IntermediateField ℚ F, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ d ∧
        ∃ (y : ι → K) (hy : y ≠ 0),
          p = mk F (fun i ↦ (y i : F))
            (fun h ↦ hy (funext fun i ↦ Subtype.ext (congrFun h i))) := by
  rw [isBoundedFieldDegreePoint_def]

/-- Monotonicity of `Projectivization.IsBoundedFieldDegreePoint` in the degree bound `d`. -/
theorem isBoundedFieldDegreePoint_mono {F : Type*} [Field F] [CharZero F] {ι : Type*}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : ℙ F (ι → F)} (hp : IsBoundedFieldDegreePoint d₁ p) :
    IsBoundedFieldDegreePoint d₂ p := by
  rcases isBoundedFieldDegreePoint_iff d₁ p |>.mp hp with ⟨K, hfin, hdeg, y, hy, rfl⟩
  exact (isBoundedFieldDegreePoint_iff d₂ _).mpr ⟨K, hfin, hdeg.trans hd, y, hy, rfl⟩

/-- Every rational projective point `p : ℙ ℚ (ι → ℚ)` has bounded field degree `1`. -/
theorem isBoundedFieldDegreePoint_rat {ι : Type*} (p : ℙ ℚ (ι → ℚ)) :
    IsBoundedFieldDegreePoint 1 p := by
  refine (isBoundedFieldDegreePoint_iff 1 p).mpr
    ⟨⊥, inferInstance, by simp, fun i ↦ ⟨p.rep i, IntermediateField.algebraMap_mem ⊥ _⟩, ?_, ?_⟩
  · intro h0
    apply p.rep_ne_zero
    ext i
    exact congrArg Subtype.val (congrFun h0 i)
  · exact p.mk_rep.symm

private noncomputable def tupleToProjOrFallback {F : Type*} [Field F] {ι : Type*} [Nonempty ι]
    (z : ι → F) : ℙ F (ι → F) := by
  classical
  exact if hz : z = 0 then mk F (fun _ ↦ (1 : F)) (Function.ne_iff.mpr ⟨Classical.arbitrary ι,
    one_ne_zero⟩)
  else mk F z hz

/-- **Northcott's Bounded-Degree Finiteness Theorem**: for any algebraic extension `F / ℚ`, finite
dimension index `ι`, degree bound `d : ℕ`, and height bound `B : ℝ`, the set of projective points
`p ∈ ℙ F (ι → F)` defined over subfields of degree at most `d` with
`Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) ≤ B` is finite. -/
theorem northcott_boundedDegreeHeight_finite
    {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {ι : Type*} [Finite ι] (d : ℕ) (B : ℝ) :
    {p : ℙ F (ι → F) | IsBoundedFieldDegreePoint d p ∧
      Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) ≤ B}.Finite := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hempty : {p : ℙ F (ι → F) |
        IsBoundedFieldDegreePoint d p ∧
          Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) ≤ B} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun _ ↦ p.rep_ne_zero (Subsingleton.elim p.rep 0)
    rw [hempty]
    exact Set.finite_empty
  let S : Set F :=
    {α : F | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d ∧
      NumberField.absMulHeight₁ α ≤ Real.exp B}
  have hS : S.Finite := TauCeti.finite_setOf_absMulHeight₁_le d (Real.exp B)
  have hpi : {f : ι → F | ∀ i, f i ∈ S}.Finite := Set.Finite.pi' fun _ ↦ hS
  refine (hpi.image (tupleToProjOrFallback (F := F) (ι := ι))).subset ?_
  rintro p ⟨hp_deg, hp_ht⟩
  rcases (isBoundedFieldDegreePoint_iff d p).mp hp_deg with ⟨K, hfinK, hdegK, y, hy, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  let z : ι → F := fun i ↦ ((y i / y i₀ : K) : F)
  have hz_i₀ : z i₀ = 1 := by
    change ((y i₀ / y i₀ : K) : F) = 1
    rw [div_self hi₀, OneMemClass.coe_one]
  have hz : z ≠ 0 := Function.ne_iff.mpr ⟨i₀, by rw [hz_i₀]; exact one_ne_zero⟩
  have hyF : (fun i ↦ (y i : F)) ≠ 0 := fun h ↦ hy (funext fun i ↦ Subtype.ext (congrFun h i))
  have hyi₀F : (y i₀ : F) ≠ 0 := fun h ↦ hi₀ (Subtype.ext h)
  have hz_eq : mk F z hz = mk F (fun i ↦ (y i : F)) hyF := by
    refine ((mk_eq_mk_iff' F (fun i ↦ (y i : F)) z hyF hz).mpr
      ⟨(y i₀ : F), funext fun i ↦ ?_⟩).symm
    simp only [Pi.smul_apply, smul_eq_mul, z, IntermediateField.coe_div]
    exact mul_div_cancel₀ _ hyi₀F
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · have halg : IsAlgebraic ℚ (z i) := Algebra.IsAlgebraic.isAlgebraic (z i)
    have hmemK : z i ∈ K := (y i / y i₀).2
    have hleK : IntermediateField.adjoin ℚ ({z i} : Set F) ≤ K :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmemK)
    have hfin_adjoin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({z i} : Set F)) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hleK).toLinearMap
        (IntermediateField.inclusion hleK).injective
    have hdeg_le : (minpoly ℚ (z i)).natDegree ≤ d := by
      rw [← IntermediateField.adjoin.finrank halg.isIntegral]
      exact (Submodule.finrank_mono
        (show (IntermediateField.adjoin ℚ ({z i} : Set F)).toSubmodule ≤
            K.toSubmodule from hleK)).trans hdegK
    have hht_le : NumberField.absMulHeight₁ (z i) ≤ Real.exp B := by
      rw [TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight]
      have hpair : (![z i, 1] : Fin 2 → F) = z ∘ ![i, i₀] := by
        ext k
        fin_cases k
        · rfl
        · exact hz_i₀.symm
      rw [hpair]
      have hcomp := TauCeti.absoluteProjectiveTupleHeight_comp_le
        (fun j ↦ Algebra.IsAlgebraic.isAlgebraic (z j)) ![i, i₀]
      rw [log_absTupleHeight_mk, Real.log_le_iff_le_exp
        (TauCeti.absoluteProjectiveTupleHeight_pos _)] at hp_ht
      have hz_ht : TauCeti.absoluteProjectiveTupleHeight z =
          TauCeti.absoluteProjectiveTupleHeight (fun j ↦ (y j : F)) := by
        have hmk := congrArg (fun q : ℙ F (ι → F) ↦
          Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)) hz_eq
        rw [log_absTupleHeight_mk, log_absTupleHeight_mk] at hmk
        exact Real.log_injOn_pos (TauCeti.absoluteProjectiveTupleHeight_pos _)
          (TauCeti.absoluteProjectiveTupleHeight_pos _) hmk
      exact hcomp.trans (hz_ht ▸ hp_ht)
    exact ⟨halg, hdeg_le, hht_le⟩
  · simp only [tupleToProjOrFallback]
    split_ifs with h0
    · exact absurd h0 hz
    · exact hz_eq

/-- Positive non-vacuity witness on `ℙ¹(ℚ)`: explicit Veronese square height `2 * log 2` and
Northcott bounded-degree finiteness at `(d = 1, B = log 2)`. -/
theorem boundedDegreeHeight_rat_veronese_witness :
    let x : Fin 2 → ℚ := ![1, 2]
    have hx : x ≠ 0 := by simp [x]
    let p : ℙ ℚ (Fin 2 → ℚ) := mk ℚ x hx
    Real.log (TauCeti.absoluteProjectiveTupleHeight (veronese ℚ 2 p).rep) = 2 * Real.log 2 ∧
    {r : ℙ ℚ (Fin 2 → ℚ) | IsBoundedFieldDegreePoint 1 r ∧
      Real.log (TauCeti.absoluteProjectiveTupleHeight r.rep) ≤ Real.log 2}.Finite ∧
    p ≠ mk ℚ ![1, 1] (by simp) ∧
    IsBoundedFieldDegreePoint 1 p ∧
    Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) ≤ Real.log 2 := by
  dsimp only
  have hx : (![(1 : ℚ), 2] : Fin 2 → ℚ) ≠ 0 := by simp
  have h1 : (![(1 : ℚ), 1] : Fin 2 → ℚ) ≠ 0 := by simp
  let p := mk ℚ ![(1 : ℚ), 2] hx
  have hp_ht : Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) = Real.log 2 := by
    have hz : IsPrimitiveIntRep ![(1 : ℤ), 2] := by rw [isPrimitiveIntRep_iff]; decide
    have hvec : (![(1 : ℚ), 2] : Fin 2 → ℚ) = fun i : Fin 2 ↦ ((![(1 : ℤ), 2] i : ℤ) : ℚ) := by
      ext i; fin_cases i <;> rfl
    have hmk : p = mk ℚ (fun i : Fin 2 ↦ ((![(1 : ℤ), 2] i : ℤ) : ℚ)) hz.cast_ne_zero := by
      simp_rw [p, hvec]
    rw [hmk, log_absoluteProjectiveTupleHeight_primitiveIntRep hz]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (![(1 : ℤ), 2] i).natAbs) = 2 := by decide
    rw [hsup]; norm_num
  have hne : p ≠ mk ℚ ![(1 : ℚ), 1] h1 := by
    intro heq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ hx h1).mp heq
    have h0 := congrFun hc 0
    have h1' := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1'
    linarith
  refine ⟨?_, northcott_boundedDegreeHeight_finite 1 (Real.log 2), hne,
    isBoundedFieldDegreePoint_rat p, hp_ht.le⟩
  rw [log_absoluteProjectiveTupleHeight_veronese_rep, hp_ht]
  norm_num

/-- **Sharpness witness for Northcott finiteness**:
(1) Dropping the height bound yields infinitely many degree-`1` points in `ℙ¹(ℚ)`;
(2) Dropping the degree bound yields infinitely many height-`0` root-of-unity points in
`ℙ¹(AlgebraicClosure ℚ)`. -/
theorem northcott_boundedDegree_sharpness_witness :
    {p : ℙ ℚ (Fin 2 → ℚ) | IsBoundedFieldDegreePoint 1 p}.Infinite ∧
    {p : ℙ (AlgebraicClosure ℚ) (Fin 2 → AlgebraicClosure ℚ) |
      Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) ≤ 0}.Infinite := by
  classical
  refine ⟨?_, ?_⟩
  · let f : ℕ → ℙ ℚ (Fin 2 → ℚ) := fun n ↦
      mk ℚ ![(n : ℚ), 1] (Function.ne_iff.mpr ⟨1, by simp⟩)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp hmn
      have h1 : (c : ℚ) * 1 = 1 := by simpa [Units.smul_def, smul_eq_mul] using congrFun hc 1
      have h0 : (c : ℚ) * (n : ℚ) = (m : ℚ) := by
        simpa [Units.smul_def, smul_eq_mul] using congrFun hc 0
      rw [mul_one] at h1
      rw [h1, one_mul] at h0
      exact Nat.cast_injective h0.symm
    exact (Set.infinite_range_of_injective hf_inj).mono (by
      rintro _ ⟨n, rfl⟩
      exact isBoundedFieldDegreePoint_rat _)
  · let S : Set (ℙ (AlgebraicClosure ℚ) (Fin 2 → AlgebraicClosure ℚ)) :=
      {p | Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) ≤ 0}
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let N : ℕ := hfin.toFinset.card + 2
    have hN : 0 < N := by omega
    have hsep : (Polynomial.X ^ N - 1 : (AlgebraicClosure ℚ)[X]).Separable := by
      simpa using Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure ℚ)
        (by exact_mod_cast hN.ne') one_ne_zero
    let roots : Finset (AlgebraicClosure ℚ) :=
      (Polynomial.X ^ N - 1 : (AlgebraicClosure ℚ)[X]).roots.toFinset
    have hcard_roots : roots.card = N := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        Polynomial.splits_iff_card_roots.mp
          (IsAlgClosed.splits (Polynomial.X ^ N - 1 : (AlgebraicClosure ℚ)[X])),
        show (Polynomial.X ^ N - 1 : (AlgebraicClosure ℚ)[X]) =
          Polynomial.X ^ N - Polynomial.C (1 : AlgebraicClosure ℚ) by simp,
        Polynomial.natDegree_X_pow_sub_C]
    let g : AlgebraicClosure ℚ → ℙ (AlgebraicClosure ℚ) (Fin 2 → AlgebraicClosure ℚ) :=
      fun ζ ↦ mk (AlgebraicClosure ℚ) ![ζ, 1] (Function.ne_iff.mpr ⟨1, by simp⟩)
    have hg_inj : Function.Injective g := by
      intro a b hab
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (AlgebraicClosure ℚ) _ _ _ _).mp hab
      have h1 : (c : AlgebraicClosure ℚ) * 1 = 1 := by
        simpa [Units.smul_def, smul_eq_mul] using congrFun hc 1
      have h0 : (c : AlgebraicClosure ℚ) * b = a := by
        simpa [Units.smul_def, smul_eq_mul] using congrFun hc 0
      rw [mul_one] at h1
      rw [h1, one_mul] at h0
      exact h0.symm
    have himg_sub : (roots.image g : Set (ℙ (AlgebraicClosure ℚ) (Fin 2 → AlgebraicClosure ℚ))) ⊆
        S := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      rcases hp with ⟨ζ, hζ, rfl⟩
      have hroot : ζ ^ N = 1 := by
        have hmem := Multiset.mem_toFinset.mp hζ
        have hne : (Polynomial.X ^ N - 1 : (AlgebraicClosure ℚ)[X]) ≠ 0 := by
          simpa using Polynomial.X_pow_sub_C_ne_zero hN (1 : AlgebraicClosure ℚ)
        rw [Polynomial.mem_roots hne] at hmem
        simpa [Polynomial.IsRoot, sub_eq_zero] using hmem
      have hht1 : NumberField.absMulHeight₁ ζ = 1 := by
        have hpow : NumberField.absMulHeight₁ ζ ^ N = 1 := by
          rw [← NumberField.absMulHeight₁_pow, hroot, NumberField.absMulHeight₁_one]
        have hle1 : NumberField.absMulHeight₁ ζ ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have : 1 < NumberField.absMulHeight₁ ζ ^ N := one_lt_pow₀ hgt hN.ne'
          linarith
        exact le_antisymm hle1 (NumberField.one_le_absMulHeight₁ ζ)
      change Real.log (TauCeti.absoluteProjectiveTupleHeight (g ζ).rep) ≤ 0
      dsimp only [g]
      rw [log_absTupleHeight_mk, ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight,
        hht1, Real.log_one]
    have hcard_le : (roots.image g).card ≤ hfin.toFinset.card :=
      Finset.card_le_card (fun p hp ↦ hfin.mem_toFinset.mpr (himg_sub hp))
    rw [Finset.card_image_of_injective roots hg_inj, hcard_roots] at hcard_le
    omega

end NorthcottBoundedDegree

end Projectivization

end
