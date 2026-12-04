module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Multivariate Additive Rational Separation and Sinnott's Linear Independence Theorem

Let `k` be an arbitrary field and `L` a field extension of `k`. Given a `k`-algebraically
independent family `y : ι → L`, each `y i` is transcendental over `k`, so polynomial evaluation
`Polynomial.aeval (y i) : k[X] →ₐ[k] L` lifts via `IsFractionRing.liftAlgHom` to an injective
`k`-algebra homomorphism `ratFuncEval : RatFunc k →ₐ[k] L`. Following W. Sinnott (1984),
*Invent. Math.* 75, 273–282, §2 (Lemma 2.1 and Theorem 2.1), and S. Lang (1990), *Cyclotomic Fields
I and II*, GTM 121, Ch. 16, §3, we prove multivariate additive rational separation over arbitrary
fields `k` (including finite fields `ZMod p` without algebraic closure), Sinnott's `k`-linear
independence of `{1} ∪ {R(y_i)}` for `R ∉ Set.range RatFunc.C`, characteristic-`p` Frobenius
difference non-constancy `R - R ^ p ∉ Set.range RatFunc.C`, concrete witnesses over `ZMod 2` and
`ZMod 3`, and sharpness constructions for constant rational functions and `![X, X]`.

## Main declarations

* `aeval_ne_zero_of_transcendental`, `ratFuncEval`, `ratFuncEval_def`, `ratFuncEval_algebraMap`,
  `ratFuncEval_C`, `ratFuncEval_X`, `ratFuncEval_div_algebraMap`, `ratFuncEval_eq_num_div_denom`,
  `ratFuncEval_injective`, `ratFuncEval_eq_algebraMap_iff`,
  `ratFuncEval_mem_range_algebraMap_iff`: canonical rational evaluation at a transcendental point.
* `sum_ratFuncEval_mem_range_iff`, `sum_ratFuncEval_eq_zero_iff`: multivariate additive rational
  separation and zero-sum characterization over arbitrary fields.
* `sum_smul_ratFuncEval_eq_zero_iff`, `sum_smul_ratFuncEval_eq_zero_iff_forall_eq_zero`,
  `linearIndependent_ratFuncEval`, `linearIndependent_optionElim_one_ratFuncEval`: Sinnott's
  `k`-linear independence of `{R(y_i)}` and `{1} ∪ {R(y_i)}`.
* `div_notMem_range_C_of_not_dvd`, `X_notMem_range_C`, `inv_X_sub_C_notMem_range_C`,
  `inv_X_sub_one_notMem_range_C`, `sub_pow_notMem_range_C`, `sub_frobenius_notMem_range_C`,
  `sub_pow_charP_notMem_range_C`, `linearIndependent_ratFuncEval_sub_pow_charP`: non-constancy
  criteria and characteristic-`p` Frobenius differences.
* `bivariateCoord`, `bivariateCoord_def`, `algebraicIndependent_bivariateCoord`,
  `linearIndependent_zmod2_inv_X_sub_one`, `linearIndependent_zmod2_frobeniusDiff_inv_X_sub_one`,
  `add_ratFuncEval_zmod2_notMem_range`, `linearIndependent_zmod3_inv_X_sub_one`,
  `linearIndependent_zmod3_frobeniusDiff_inv_X_sub_one`, `sum_ratFuncEval_C_one_neg_one_eq_zero`,
  `not_linearIndependent_ratFuncEval_C_one`, `diagCoord`, `diagCoord_zero`, `diagCoord_one`,
  `transcendental_diagCoord`, `not_algebraicIndependent_diagCoord`,
  `sum_smul_ratFuncEval_X_diagCoord_eq_zero`, `not_linearIndependent_ratFuncEval_X_diagCoord`:
  finite-field witnesses and hypothesis-sharpness results.
-/

@[expose] public section

open scoped Polynomial

namespace Iwasawa.RationalSeparation

/-! ### 1. Canonical Rational-Function Evaluation at a Transcendental Element -/

section TranscendentalEval

private lemma aeval_ne_zero_of_transcendental_ring {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {x : A} (hx : Transcendental R x) {Q : R[X]} (hQ : Q ≠ 0) :
    Polynomial.aeval x Q ≠ 0 := by
  intro hzero
  exact hQ ((transcendental_iff.mp hx) Q hzero)

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- A nonzero polynomial `Q ∈ k[X]` evaluates to a nonzero element at any transcendental `x : L`. -/
theorem aeval_ne_zero_of_transcendental {x : L} (hx : Transcendental k x) {Q : k[X]}
    (hQ : Q ≠ 0) : Polynomial.aeval x Q ≠ 0 :=
  aeval_ne_zero_of_transcendental_ring hx hQ

/-- Canonical `k`-algebra homomorphism `RatFunc k →ₐ[k] L` evaluating rational functions at an
element `x : L` transcendental over `k`, obtained via `IsFractionRing.liftAlgHom`. -/
noncomputable def ratFuncEval {x : L} (hx : Transcendental k x) : RatFunc k →ₐ[k] L :=
  IsFractionRing.liftAlgHom (K := RatFunc k) (transcendental_iff_injective.mp hx)

/-- Definitional expansion of `Iwasawa.RationalSeparation.ratFuncEval`. -/
theorem ratFuncEval_def {x : L} (hx : Transcendental k x) :
    ratFuncEval hx =
      IsFractionRing.liftAlgHom (K := RatFunc k) (transcendental_iff_injective.mp hx) :=
  rfl

/-- Evaluating `P : k[X]` coerced to `RatFunc k` at `x` agrees with `Polynomial.aeval x P`. -/
@[simp]
theorem ratFuncEval_algebraMap {x : L} (hx : Transcendental k x) (P : k[X]) :
    ratFuncEval hx (algebraMap k[X] (RatFunc k) P) = Polynomial.aeval x P := by
  rw [ratFuncEval_def, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- Evaluating a constant rational function `RatFunc.C a` at `x` yields `algebraMap k L a`. -/
@[simp]
theorem ratFuncEval_C {x : L} (hx : Transcendental k x) (a : k) :
    ratFuncEval hx (RatFunc.C a) = algebraMap k L a := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

/-- Evaluating the indeterminate `RatFunc.X` at `x` yields `x`. -/
@[simp]
theorem ratFuncEval_X {x : L} (hx : Transcendental k x) :
    ratFuncEval hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, ratFuncEval_algebraMap, Polynomial.aeval_X]

/-- Evaluating `P / Q` in `RatFunc k` at `x` equals `aeval x P / aeval x Q` in `L`. -/
theorem ratFuncEval_div_algebraMap {x : L} (hx : Transcendental k x) (P Q : k[X]) :
    ratFuncEval hx (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) =
      Polynomial.aeval x P / Polynomial.aeval x Q := by
  rw [map_div₀, ratFuncEval_algebraMap, ratFuncEval_algebraMap]

/-- Every `R : RatFunc k` evaluates at `x` to `aeval x R.num / aeval x R.denom`. -/
theorem ratFuncEval_eq_num_div_denom {x : L} (hx : Transcendental k x) (R : RatFunc k) :
    ratFuncEval hx R = Polynomial.aeval x R.num / Polynomial.aeval x R.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom R]
  exact ratFuncEval_div_algebraMap hx R.num R.denom

/-- Evaluation at a transcendental element `x : L` is injective. -/
theorem ratFuncEval_injective {x : L} (hx : Transcendental k x) :
    Function.Injective (ratFuncEval hx) :=
  (ratFuncEval hx).toRingHom.injective

/-- For `R : RatFunc k` and `a : k`, `R(x) = algebraMap k L a` if and only if `R = RatFunc.C a`. -/
theorem ratFuncEval_eq_algebraMap_iff {x : L} (hx : Transcendental k x) (R : RatFunc k) (a : k) :
    ratFuncEval hx R = algebraMap k L a ↔ R = RatFunc.C a := by
  rw [← ratFuncEval_C hx a]
  exact (ratFuncEval_injective hx).eq_iff

/-- For `R : RatFunc k`, `R(x) ∈ Set.range (algebraMap k L)` iff `R ∈ Set.range RatFunc.C`. -/
theorem ratFuncEval_mem_range_algebraMap_iff {x : L} (hx : Transcendental k x) (R : RatFunc k) :
    ratFuncEval hx R ∈ Set.range (algebraMap k L) ↔ R ∈ Set.range RatFunc.C := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, ((ratFuncEval_eq_algebraMap_iff hx R a).mp ha.symm).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (ratFuncEval_C hx a).symm⟩

end TranscendentalEval

/-! ### 2. Multivariate Additive Rational Separation Over Arbitrary Fields -/

section AdditiveSeparation

private lemma sum_div_mul_prod_eq {ι L : Type*} [DecidableEq ι] [Field L] (s : Finset ι)
    (p q : ι → L) (hq : ∀ i ∈ s, q i ≠ 0) :
    (∑ i ∈ s, p i / q i) * (∏ j ∈ s, q j) = ∑ i ∈ s, p i * ∏ j ∈ s.erase i, q j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.mul_prod_erase s q hi, ← mul_assoc, div_mul_cancel₀ _ (hq i hi)]

private lemma mvAeval_aeval_X {ι k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (y : ι → L) (i : ι) (F : k[X]) :
    MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι k) F) =
      Polynomial.aeval (y i) F := by
  have hcomp :
      (MvPolynomial.aeval y).comp (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι k)) =
        Polynomial.aeval (y i) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun hcomp F

private noncomputable def splitVarMap {ι k : Type*} [DecidableEq ι] [CommRing k] (i₀ : ι) :
    MvPolynomial ι k →ₐ[k] (MvPolynomial {j : ι // j ≠ i₀} k)[X] :=
  MvPolynomial.aeval fun j : ι ↦
    if hj : j = i₀ then (Polynomial.X : (MvPolynomial {j : ι // j ≠ i₀} k)[X])
    else Polynomial.C (MvPolynomial.X ⟨j, hj⟩)

private noncomputable def otherVar {ι k : Type*} [DecidableEq ι] [CommRing k] (i₀ j : ι) :
    MvPolynomial {r : ι // r ≠ i₀} k :=
  if hj : j = i₀ then 0 else MvPolynomial.X ⟨j, hj⟩

private lemma splitVarMap_aeval_self {ι k : Type*} [DecidableEq ι] [CommRing k] (i₀ : ι)
    (F : k[X]) :
    splitVarMap i₀ (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial ι k) F) =
      F.map (algebraMap k (MvPolynomial {j : ι // j ≠ i₀} k)) := by
  let A := MvPolynomial {j : ι // j ≠ i₀} k
  have hcomp :
      (splitVarMap i₀).comp (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial ι k)) =
        Polynomial.mapAlgHom (Algebra.ofId k A) := by
    apply Polynomial.algHom_ext
    simp [splitVarMap]
  exact DFunLike.congr_fun hcomp F

private lemma splitVarMap_aeval_ne {ι k : Type*} [DecidableEq ι] [CommRing k] {i₀ j : ι}
    (hj : j ≠ i₀) (F : k[X]) :
    splitVarMap i₀ (Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι k) F) =
      Polynomial.C (Polynomial.aeval (otherVar i₀ j) F) := by
  let A := MvPolynomial {r : ι // r ≠ i₀} k
  have hcomp :
      (splitVarMap i₀).comp (Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι k)) =
        (IsScalarTower.toAlgHom k A A[X]).comp (Polynomial.aeval (otherVar i₀ j)) := by
    apply Polynomial.algHom_ext
    simp [splitVarMap, otherVar, hj]
  simpa [Polynomial.algebraMap_eq] using AlgHom.congr_fun hcomp F

private lemma splitVarMap_prod_erase {ι k : Type*} [DecidableEq ι] [CommRing k] (i₀ : ι)
    (t : Finset ι) (Q : ι → k[X]) :
    (∏ j ∈ t.erase i₀,
        splitVarMap i₀ (Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι k) (Q j))) =
      Polynomial.C (∏ j ∈ t.erase i₀, Polynomial.aeval (otherVar i₀ j) (Q j)) := by
  rw [Polynomial.C_eq_algebraMap, map_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← Polynomial.C_eq_algebraMap]
  exact splitVarMap_aeval_ne (Finset.ne_of_mem_erase hj) (Q j)

private lemma eq_C_mul_of_map_mul_C_eq {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] {P Q : k[X]} (hQ : Q.Monic) {prodOther B : A} (hprodOther : prodOther ≠ 0)
    (hEq : P.map (algebraMap k A) * Polynomial.C prodOther =
      Q.map (algebraMap k A) * Polynomial.C B) :
    P = Polynomial.C (P.coeff Q.natDegree) * Q := by
  let d := Q.natDegree
  let a₀ : k := P.coeff d
  have hcoeff := congr_arg (fun f : A[X] ↦ f.coeff d) hEq
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    Polynomial.coeff_map, hQ.coeff_natDegree, map_one, one_mul] at hcoeff
  rw [← hcoeff, Polynomial.C_mul, ← mul_assoc] at hEq
  have hCprod : (Polynomial.C prodOther : A[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hprodOther
  have hmap_eq : P.map (algebraMap k A) = (Polynomial.C a₀ * Q).map (algebraMap k A) := by
    rw [Polynomial.map_mul, Polynomial.map_C, mul_comm]
    exact mul_right_cancel₀ hCprod hEq
  exact Polynomial.map_injective (algebraMap k A) (algebraMap k A).injective hmap_eq

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L]

/-- **Multivariate Additive Rational Separation Theorem** (Sinnott, Lemma 2.1, generalized to
arbitrary base fields `k`): if `y : ι → L` is algebraically independent over `k`, then for any
finite index set `s : Finset ι` and family `R : ι → RatFunc k`, the sum `∑ i ∈ s, R_i(y_i)` lies
in `Set.range (algebraMap k L)` iff every `R_i` (`i ∈ s`) belongs to `Set.range RatFunc.C`. -/
theorem sum_ratFuncEval_mem_range_iff {y : ι → L} (hy : AlgebraicIndependent k y) (s : Finset ι)
    (R : ι → RatFunc k) :
    (∑ i ∈ s, ratFuncEval (hy.transcendental i) (R i)) ∈ Set.range (algebraMap k L) ↔
      ∀ i ∈ s, R i ∈ Set.range RatFunc.C := by
  constructor
  · rintro ⟨c, hc⟩ i₀ hi₀
    classical
    let P : ι → k[X] := fun i ↦ (R i).num
    let Q : ι → k[X] := fun i ↦ (R i).denom
    have hQ_ne : ∀ i, Q i ≠ 0 := fun i ↦ RatFunc.denom_ne_zero (R i)
    have hQ_eval_ne : ∀ i ∈ s, Polynomial.aeval (y i) (Q i) ≠ 0 := fun i _ ↦
      aeval_ne_zero_of_transcendental (hy.transcendental i) (hQ_ne i)
    have hsum_div :
        ∑ i ∈ s, Polynomial.aeval (y i) (P i) / Polynomial.aeval (y i) (Q i) =
          algebraMap k L c := by
      rw [hc]
      exact Finset.sum_congr rfl fun i _ ↦
        (ratFuncEval_eq_num_div_denom (hy.transcendental i) (R i)).symm
    have hcleared_L :
        (∑ i ∈ s, Polynomial.aeval (y i) (P i) *
            ∏ j ∈ s.erase i, Polynomial.aeval (y j) (Q j)) =
          algebraMap k L c * ∏ j ∈ s, Polynomial.aeval (y j) (Q j) := by
      rw [← sum_div_mul_prod_eq s (fun i ↦ Polynomial.aeval (y i) (P i))
        (fun i ↦ Polynomial.aeval (y i) (Q i)) hQ_eval_ne, hsum_div]
    let liftVar (i : ι) (F : k[X]) : MvPolynomial ι k :=
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι k) F
    let M : MvPolynomial ι k :=
      (∑ i ∈ s, liftVar i (P i) * ∏ j ∈ s.erase i, liftVar j (Q j)) -
        MvPolynomial.C c * ∏ j ∈ s, liftVar j (Q j)
    have hM_eval : MvPolynomial.aeval y M = 0 := by
      simp only [M, liftVar, map_sub, map_sum, map_mul, map_prod, MvPolynomial.aeval_C,
        mvAeval_aeval_X]
      exact sub_eq_zero.mpr hcleared_L
    have hM_eq :
        (∑ i ∈ s, liftVar i (P i) * ∏ j ∈ s.erase i, liftVar j (Q j)) =
          MvPolynomial.C c * ∏ j ∈ s, liftVar j (Q j) :=
      sub_eq_zero.mp (hy.eq_zero_of_aeval_eq_zero M hM_eval)
    let A := MvPolynomial {j : ι // j ≠ i₀} k
    let prodOther : A := ∏ j ∈ s.erase i₀, Polynomial.aeval (otherVar i₀ j) (Q j)
    let sumRest : A :=
      ∑ i ∈ s.erase i₀,
        Polynomial.aeval (otherVar i₀ i) (P i) *
          ∏ j ∈ (s.erase i).erase i₀, Polynomial.aeval (otherVar i₀ j) (Q j)
    have hterm_i₀ :
        splitVarMap i₀ (liftVar i₀ (P i₀) * ∏ j ∈ s.erase i₀, liftVar j (Q j)) =
          (P i₀).map (algebraMap k A) * Polynomial.C prodOther := by
      rw [map_mul, map_prod, splitVarMap_aeval_self, splitVarMap_prod_erase i₀ s Q]
    have hsum_rest :
        (∑ i ∈ s.erase i₀,
            splitVarMap i₀ (liftVar i (P i) * ∏ j ∈ s.erase i, liftVar j (Q j))) =
          (Q i₀).map (algebraMap k A) * Polynomial.C sumRest := by
      rw [Polynomial.C_eq_algebraMap, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hi₀_mem : i₀ ∈ s.erase i := Finset.mem_erase.mpr ⟨hi_ne.symm, hi₀⟩
      rw [map_mul, map_prod, ← Finset.mul_prod_erase (s.erase i) _ hi₀_mem,
        splitVarMap_aeval_ne hi_ne (P i), splitVarMap_aeval_self i₀ (Q i₀),
        splitVarMap_prod_erase i₀ (s.erase i) Q, map_mul, ← Polynomial.C_eq_algebraMap,
        ← Polynomial.C_eq_algebraMap]
      ring
    have hrhs :
        splitVarMap i₀ (MvPolynomial.C c * ∏ j ∈ s, liftVar j (Q j)) =
          (Q i₀).map (algebraMap k A) * Polynomial.C (algebraMap k A c * prodOther) := by
      rw [map_mul, map_prod, ← Finset.mul_prod_erase s _ hi₀, splitVarMap_aeval_self,
        splitVarMap_prod_erase i₀ s Q]
      have hφC : splitVarMap i₀ (MvPolynomial.C c) = Polynomial.C (algebraMap k A c) := by
        simp [splitVarMap]
        rfl
      rw [hφC, Polynomial.C_mul]
      ring
    have hadd_eq :
        (P i₀).map (algebraMap k A) * Polynomial.C prodOther +
            (Q i₀).map (algebraMap k A) * Polynomial.C sumRest =
          (Q i₀).map (algebraMap k A) * Polynomial.C (algebraMap k A c * prodOther) := by
      rw [← hterm_i₀, ← hsum_rest, ← hrhs,
        Finset.add_sum_erase s
          (fun i ↦ splitVarMap i₀ (liftVar i (P i) * ∏ j ∈ s.erase i, liftVar j (Q j))) hi₀,
        ← map_sum, hM_eq]
    have hpoly_eq :
        (P i₀).map (algebraMap k A) * Polynomial.C prodOther =
          (Q i₀).map (algebraMap k A) *
            Polynomial.C (algebraMap k A c * prodOther - sumRest) := by
      rw [Polynomial.C_sub, mul_sub, eq_sub_of_add_eq hadd_eq]
    have hprodOther_ne : prodOther ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hother : otherVar (k := k) i₀ j = (MvPolynomial.X ⟨j, hj_ne⟩ : A) := by
        simp [otherVar, hj_ne]
      rw [hother]
      have htrans_X : Transcendental k (MvPolynomial.X ⟨j, hj_ne⟩ : A) :=
        (MvPolynomial.algebraicIndependent_X {r : ι // r ≠ i₀} k).transcendental ⟨j, hj_ne⟩
      exact aeval_ne_zero_of_transcendental_ring htrans_X (hQ_ne j)
    let a₀ : k := (P i₀).coeff (Q i₀).natDegree
    have hP_eq : P i₀ = Polynomial.C a₀ * Q i₀ :=
      eq_C_mul_of_map_mul_C_eq (RatFunc.monic_denom (R i₀)) hprodOther_ne hpoly_eq
    refine ⟨a₀, ?_⟩
    conv_rhs =>
      rw [← RatFunc.num_div_denom (R i₀), show (R i₀).num = P i₀ from rfl,
        show (R i₀).denom = Q i₀ from rfl, hP_eq, map_mul, RatFunc.algebraMap_C,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (hQ_ne i₀))]
  · intro hconst
    refine Finset.sum_induction (fun i ↦ ratFuncEval (hy.transcendental i) (R i))
      (· ∈ Set.range (algebraMap k L)) ?_ ⟨0, map_zero _⟩ ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add (algebraMap k L) a b⟩
    · intro i hi
      obtain ⟨a, ha⟩ := hconst i hi
      rw [← ha, ratFuncEval_C]
      exact ⟨a, rfl⟩

/-- **Zero-Sum Characterization for Algebraically Independent Rational Evaluations**: for an
algebraically independent family `y : ι → L`, `∑ i ∈ s, R_i(y_i) = 0` iff there exist constants
`a : ι → k` with `R_i = RatFunc.C (a i)` for every `i ∈ s` and `∑ i ∈ s, a i = 0`. -/
theorem sum_ratFuncEval_eq_zero_iff {y : ι → L} (hy : AlgebraicIndependent k y) (s : Finset ι)
    (R : ι → RatFunc k) :
    (∑ i ∈ s, ratFuncEval (hy.transcendental i) (R i)) = 0 ↔
      ∃ a : ι → k, (∀ i ∈ s, R i = RatFunc.C (a i)) ∧ ∑ i ∈ s, a i = 0 := by
  constructor
  · intro hsum
    have hmem :
        (∑ i ∈ s, ratFuncEval (hy.transcendental i) (R i)) ∈ Set.range (algebraMap k L) := by
      rw [hsum]
      exact ⟨0, map_zero (algebraMap k L)⟩
    have hC := (sum_ratFuncEval_mem_range_iff hy s R).mp hmem
    classical
    let a : ι → k := fun i ↦ if hi : i ∈ s then (hC i hi).choose else 0
    have haR : ∀ i ∈ s, R i = RatFunc.C (a i) := by
      intro i hi
      simp only [a, hi, ↓reduceDIte]
      exact (hC i hi).choose_spec.symm
    refine ⟨a, haR, ?_⟩
    have hmap_sum : algebraMap k L (∑ i ∈ s, a i) = 0 := by
      rw [map_sum, ← hsum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [haR i hi, ratFuncEval_C]
    exact (algebraMap k L).injective (by rw [hmap_sum, map_zero])
  · rintro ⟨a, haR, hasum⟩
    calc
      ∑ i ∈ s, ratFuncEval (hy.transcendental i) (R i) = ∑ i ∈ s, algebraMap k L (a i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [haR i hi, ratFuncEval_C]
      _ = algebraMap k L (∑ i ∈ s, a i) := (map_sum (algebraMap k L) a s).symm
      _ = 0 := by rw [hasum, map_zero]

/-- **Sinnott's Linear Independence Theorem (`{R(y_i)}` and `1`)** (Sinnott, Theorem 2.1): if
`y : ι → L` is algebraically independent over `k` and `R ∉ Set.range RatFunc.C`, then
`(∑ i ∈ s, c_i • R(y_i)) + algebraMap k L c_0 = 0` iff `c_0 = 0` and `∀ i ∈ s, c_i = 0`. -/
theorem sum_smul_ratFuncEval_eq_zero_iff {y : ι → L} (hy : AlgebraicIndependent k y)
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) (s : Finset ι) (c : ι → k) (c₀ : k) :
    (∑ i ∈ s, c i • ratFuncEval (hy.transcendental i) R) + algebraMap k L c₀ = 0 ↔
      c₀ = 0 ∧ ∀ i ∈ s, c i = 0 := by
  constructor
  · intro hzero
    have hsum_range :
        (∑ i ∈ s, ratFuncEval (hy.transcendental i) (c i • R)) ∈ Set.range (algebraMap k L) := by
      refine ⟨-c₀, ?_⟩
      rw [map_neg]
      have hrew :
          ∑ i ∈ s, ratFuncEval (hy.transcendental i) (c i • R) =
            ∑ i ∈ s, c i • ratFuncEval (hy.transcendental i) R :=
        Finset.sum_congr rfl fun i _ ↦ map_smul (ratFuncEval (hy.transcendental i)) (c i) R
      rw [hrew]
      exact (eq_neg_of_add_eq_zero_left hzero).symm
    have hall_C := (sum_ratFuncEval_mem_range_iff hy s (fun i ↦ c i • R)).mp hsum_range
    have hc_zero : ∀ i ∈ s, c i = 0 := by
      intro i hi
      by_contra hci
      obtain ⟨a, ha⟩ := hall_C i hi
      have hR_eq : R = RatFunc.C ((c i)⁻¹ * a) := by
        calc
          R = (c i)⁻¹ • (c i • R) := (inv_smul_smul₀ hci R).symm
          _ = (c i)⁻¹ • RatFunc.C a := by rw [ha]
          _ = RatFunc.C ((c i)⁻¹ * a) := by rw [RatFunc.smul_eq_C_mul, ← map_mul]
      exact hR ⟨(c i)⁻¹ * a, hR_eq.symm⟩
    refine ⟨?_, hc_zero⟩
    have hsum_zero : ∑ i ∈ s, c i • ratFuncEval (hy.transcendental i) R = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hc_zero i hi, zero_smul]
    rw [hsum_zero, zero_add] at hzero
    exact (algebraMap k L).injective (by rw [hzero, map_zero])
  · rintro ⟨rfl, hc_zero⟩
    rw [map_zero, add_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hc_zero i hi, zero_smul]

/-- Homogeneous corollary of `sum_smul_ratFuncEval_eq_zero_iff`: for non-constant `R : RatFunc k`,
`∑ i ∈ s, c_i • R(y_i) = 0` iff `c_i = 0` for all `i ∈ s`. -/
theorem sum_smul_ratFuncEval_eq_zero_iff_forall_eq_zero {y : ι → L}
    (hy : AlgebraicIndependent k y) {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C)
    (s : Finset ι) (c : ι → k) :
    (∑ i ∈ s, c i • ratFuncEval (hy.transcendental i) R) = 0 ↔ ∀ i ∈ s, c i = 0 := by
  simpa using sum_smul_ratFuncEval_eq_zero_iff hy hR s c 0

/-- For an algebraically independent family `y : ι → L` over `k` and `R ∉ Set.range RatFunc.C`,
the family `i ↦ R(y_i)` in `L` is `k`-linearly independent. -/
theorem linearIndependent_ratFuncEval {y : ι → L} (hy : AlgebraicIndependent k y) {R : RatFunc k}
    (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k (fun i : ι ↦ ratFuncEval (hy.transcendental i) R) := by
  rw [linearIndependent_iff']
  exact fun s c hsum ↦ (sum_smul_ratFuncEval_eq_zero_iff_forall_eq_zero hy hR s c).mp hsum

/-- Global `LinearIndependent` formulation of Sinnott's Theorem 2.1: for an algebraically
independent family `y : ι → L` over `k` and `R ∉ Set.range RatFunc.C`, the augmented family
`fun o : Option ι ↦ o.elim 1 (fun i ↦ R(y_i))` is linearly independent over `k`. -/
theorem linearIndependent_optionElim_one_ratFuncEval {y : ι → L} (hy : AlgebraicIndependent k y)
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k
      (fun o : Option ι ↦ o.elim (1 : L) (fun i ↦ ratFuncEval (hy.transcendental i) R)) := by
  rw [linearIndependent_option]
  refine ⟨linearIndependent_ratFuncEval hy hR, ?_⟩
  intro hmem
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  simp only [Function.comp_apply, Option.elim_some, Option.elim_none] at hf
  have hzero :
      (∑ i ∈ f.support, f i • ratFuncEval (hy.transcendental i) R) +
        algebraMap k L (-1) = 0 := by
    change f.sum (fun i a ↦ a • ratFuncEval (hy.transcendental i) R) + algebraMap k L (-1) = 0
    rw [hf, map_neg, map_one, add_neg_cancel]
  exact neg_ne_zero.mpr one_ne_zero
    ((sum_smul_ratFuncEval_eq_zero_iff hy hR f.support f (-1)).mp hzero).1

end AdditiveSeparation

/-! ### 3. Non-Constancy Criteria and Characteristic-`p` Frobenius Differences -/

section FrobeniusDifference

variable {k : Type*} [Field k]

/-- Rational divisibility criterion for non-constancy: if `Q ≠ 0` and `¬ Q ∣ P` in `k[X]`, then
the rational function `P / Q` in `RatFunc k` is not constant. -/
theorem div_notMem_range_C_of_not_dvd {P Q : k[X]} (hQ : Q ≠ 0) (hndvd : ¬ Q ∣ P) :
    algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q ∉ Set.range RatFunc.C := by
  rintro ⟨c, hc⟩
  have hQ_map : algebraMap k[X] (RatFunc k) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hmul :
      algebraMap k[X] (RatFunc k) (Polynomial.C c * Q) = algebraMap k[X] (RatFunc k) P := by
    rw [map_mul, RatFunc.algebraMap_C, hc, div_mul_cancel₀ _ hQ_map]
  exact hndvd ⟨Polynomial.C c, by rw [mul_comm, RatFunc.algebraMap_injective k hmul]⟩

/-- The indeterminate `RatFunc.X` is not a constant rational function over any field `k`. -/
theorem X_notMem_range_C : (RatFunc.X : RatFunc k) ∉ Set.range RatFunc.C := by
  rintro ⟨c, hc⟩
  have hdeg := congr_arg (fun f : RatFunc k ↦ f.num.natDegree) hc
  rw [RatFunc.num_C, RatFunc.num_X, Polynomial.natDegree_C, Polynomial.natDegree_X] at hdeg
  exact zero_ne_one hdeg

/-- For every `a : k`, `(RatFunc.X - RatFunc.C a)⁻¹` is not constant. -/
theorem inv_X_sub_C_notMem_range_C (a : k) :
    (RatFunc.X - RatFunc.C a)⁻¹ ∉ Set.range RatFunc.C := by
  have hrew :
      (RatFunc.X - RatFunc.C a)⁻¹ =
        algebraMap k[X] (RatFunc k) 1 /
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) := by
    rw [map_one, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, one_div]
  rw [hrew]
  refine div_notMem_range_C_of_not_dvd (Polynomial.X_sub_C_ne_zero a) fun hdvd ↦ ?_
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
  rw [Polynomial.natDegree_X_sub_C] at hdeg0
  exact one_ne_zero hdeg0

/-- Special case `a = 1`: `(RatFunc.X - 1)⁻¹` is not constant over any field `k`. -/
theorem inv_X_sub_one_notMem_range_C :
    (RatFunc.X - 1 : RatFunc k)⁻¹ ∉ Set.range RatFunc.C := by
  simpa using inv_X_sub_C_notMem_range_C (1 : k)

/-- General power-difference non-constancy: over any field `k`, for every `n ≥ 2` and non-constant
`R : RatFunc k`, the difference `R - R ^ n` is also non-constant. -/
theorem sub_pow_notMem_range_C {n : ℕ} (hn : 2 ≤ n) {R : RatFunc k}
    (hR : R ∉ Set.range RatFunc.C) : R - R ^ n ∉ Set.range RatFunc.C := by
  rintro ⟨c, hc⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let P : k[X] := R.num
  let Q : k[X] := R.denom
  have hQ_monic : Q.Monic := RatFunc.monic_denom R
  have hQ_ne : Q ≠ 0 := RatFunc.denom_ne_zero R
  have hQ_map : algebraMap k[X] (RatFunc k) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ_ne
  have hQn_map : algebraMap k[X] (RatFunc k) (Q ^ (m + 2)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero (m + 2) hQ_ne)
  have hR_div : R = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q :=
    (RatFunc.num_div_denom R).symm
  have hmul_rat :
      algebraMap k[X] (RatFunc k) (Polynomial.C c * Q ^ (m + 2)) =
        algebraMap k[X] (RatFunc k) (P * Q ^ (m + 1) - P ^ (m + 2)) := by
    rw [map_mul, RatFunc.algebraMap_C, hc, sub_mul]
    conv_lhs => rw [hR_div, div_pow, ← map_pow, ← map_pow]
    have hterm1 :
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q *
            algebraMap k[X] (RatFunc k) (Q ^ (m + 2)) =
          algebraMap k[X] (RatFunc k) (P * Q ^ (m + 1)) := by
      have hsplit : Q ^ (m + 2) = Q * Q ^ (m + 1) := by ring
      rw [hsplit, map_mul, ← mul_assoc, div_mul_cancel₀ _ hQ_map, ← map_mul]
    rw [hterm1, div_mul_cancel₀ _ hQn_map, map_sub]
  have hpoly : Polynomial.C c * Q ^ (m + 2) = P * Q ^ (m + 1) - P ^ (m + 2) :=
    RatFunc.algebraMap_injective k hmul_rat
  by_cases hQdeg : Q.natDegree = 0
  · have hQ_one : Q = 1 :=
      hQ_monic.degree_le_zero_iff_eq_one.mp
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hQdeg)
    have hP_deg_pos : 0 < P.natDegree := by
      refine Nat.pos_of_ne_zero fun hPdeg0 ↦ hR ?_
      obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hPdeg0
      exact ⟨a, by rw [hR_div, hQ_one, ← ha, map_one, div_one, RatFunc.algebraMap_C]⟩
    rw [hQ_one, one_pow, one_pow, mul_one, mul_one] at hpoly
    have hdeg_lt : P.natDegree < (P ^ (m + 2)).natDegree := by
      rw [Polynomial.natDegree_pow]
      exact lt_mul_of_one_lt_left hP_deg_pos (by omega)
    have hdeg_eq := congr_arg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_C, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hdeg_lt]
      at hdeg_eq
    exact (lt_of_le_of_lt (Nat.zero_le _) hdeg_lt).ne hdeg_eq
  · have hQ_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQdeg
    have hdvd_pow : Q ∣ P ^ (m + 2) := by
      refine ⟨P * Q ^ m - Polynomial.C c * Q ^ (m + 1), ?_⟩
      calc
        P ^ (m + 2) = P * Q ^ (m + 1) - Polynomial.C c * Q ^ (m + 2) := by
          rw [hpoly]
          ring
        _ = Q * (P * Q ^ m - Polynomial.C c * Q ^ (m + 1)) := by ring
    have hcop : IsCoprime Q (P ^ (m + 2)) := (RatFunc.isCoprime_num_denom R).symm.pow_right
    have hdvd_one : Q ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd_pow)
    exact hQ_pos.ne' (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd_one))

/-- Characteristic-`p` Frobenius endomorphism formulation: if `R ∉ Set.range RatFunc.C`, then
`R - frobenius (RatFunc k) p R ∉ Set.range RatFunc.C`. -/
theorem sub_frobenius_notMem_range_C {p : ℕ} [Fact p.Prime] [CharP k p] {R : RatFunc k}
    (hR : R ∉ Set.range RatFunc.C) :
    R - frobenius (RatFunc k) p R ∉ Set.range RatFunc.C := by
  rw [frobenius_def]
  exact sub_pow_notMem_range_C (Fact.out : p.Prime).two_le hR

/-- **Characteristic-`p` Frobenius Difference Non-Constancy**: over a field `k` of prime
characteristic `p`, if `R ∉ Set.range RatFunc.C`, then `R - R ^ p ∉ Set.range RatFunc.C`. -/
theorem sub_pow_charP_notMem_range_C {p : ℕ} [Fact p.Prime] [CharP k p] {R : RatFunc k}
    (hR : R ∉ Set.range RatFunc.C) :
    R - R ^ p ∉ Set.range RatFunc.C := by
  rw [← frobenius_def (R := RatFunc k) p R]
  exact sub_frobenius_notMem_range_C hR

/-- Over a field `k` of prime characteristic `p`, for any algebraically independent family
`y : ι → L` and `R ∉ Set.range RatFunc.C`, `i ↦ R(y_i) - R(y_i) ^ p` is `k`-linearly
independent. -/
theorem linearIndependent_ratFuncEval_sub_pow_charP {L ι : Type*} [Field L] [Algebra k L]
    {p : ℕ} [Fact p.Prime] [CharP k p] {y : ι → L} (hy : AlgebraicIndependent k y)
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k
      (fun i : ι ↦ ratFuncEval (hy.transcendental i) R -
        ratFuncEval (hy.transcendental i) R ^ p) := by
  have hfun :
      (fun i : ι ↦ ratFuncEval (hy.transcendental i) R -
          ratFuncEval (hy.transcendental i) R ^ p) =
        fun i : ι ↦ ratFuncEval (hy.transcendental i) (R - R ^ p) := by
    funext i
    rw [map_sub, map_pow]
  rw [hfun]
  exact linearIndependent_ratFuncEval hy (sub_pow_charP_notMem_range_C hR)

end FrobeniusDifference

/-! ### 4. Concrete Finite-Field Witnesses and Sharpness Constructions -/

section WitnessesAndSharpness

/-- The canonical pair `(X_0, X_1)` of bivariate indeterminates in
`FractionRing (MvPolynomial (Fin 2) k)` over an arbitrary field `k`. -/
noncomputable def bivariateCoord (k : Type*) [Field k] :
    Fin 2 → FractionRing (MvPolynomial (Fin 2) k) :=
  fun i ↦ algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
    (MvPolynomial.X i)

/-- Definitional expansion of `Iwasawa.RationalSeparation.bivariateCoord`. -/
theorem bivariateCoord_def (k : Type*) [Field k] (i : Fin 2) :
    bivariateCoord k i =
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
        (MvPolynomial.X i) :=
  rfl

/-- Unconditional algebraic independence of `bivariateCoord k` over any field `k`. -/
theorem algebraicIndependent_bivariateCoord (k : Type*) [Field k] :
    AlgebraicIndependent k (bivariateCoord k) := by
  let f : MvPolynomial (Fin 2) k →ₐ[k] FractionRing (MvPolynomial (Fin 2) k) :=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
  have hf_inj : Function.Injective f :=
    IsFractionRing.injective (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
  have hcomp : f ∘ MvPolynomial.X = bivariateCoord k := by
    funext i
    exact IsScalarTower.toAlgHom_apply k (MvPolynomial (Fin 2) k)
      (FractionRing (MvPolynomial (Fin 2) k)) (MvPolynomial.X i)
  rw [← hcomp]
  exact (MvPolynomial.algebraicIndependent_X (Fin 2) k).map' hf_inj

/-- Concrete witness over `ZMod 2`: evaluations of `(X - 1)⁻¹` at `bivariateCoord (ZMod 2)`. -/
theorem linearIndependent_zmod2_inv_X_sub_one :
    LinearIndependent (ZMod 2) (fun i : Fin 2 ↦
      ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 2)).transcendental i)
        (RatFunc.X - 1)⁻¹) :=
  linearIndependent_ratFuncEval (algebraicIndependent_bivariateCoord (ZMod 2))
    inv_X_sub_one_notMem_range_C

/-- Concrete Frobenius-difference witness over `ZMod 2` for `(X - 1)⁻¹ - ((X - 1)⁻¹) ^ 2`. -/
theorem linearIndependent_zmod2_frobeniusDiff_inv_X_sub_one :
    LinearIndependent (ZMod 2) (fun i : Fin 2 ↦
      ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 2)).transcendental i)
        ((RatFunc.X - 1)⁻¹ - (RatFunc.X - 1)⁻¹ ^ 2)) :=
  linearIndependent_ratFuncEval (algebraicIndependent_bivariateCoord (ZMod 2))
    (sub_pow_charP_notMem_range_C (p := 2) inv_X_sub_one_notMem_range_C)

/-- Concrete additive separation witness over `ZMod 2`: `(X_0 - 1)⁻¹ + (X_1 - 1)⁻¹ ∉ ZMod 2`. -/
theorem add_ratFuncEval_zmod2_notMem_range :
    ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 2)).transcendental 0)
        (RatFunc.X - 1)⁻¹ +
      ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 2)).transcendental 1)
        (RatFunc.X - 1)⁻¹ ∉
      Set.range (algebraMap (ZMod 2) (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))) := by
  intro hmem
  let ev : Fin 2 → FractionRing (MvPolynomial (Fin 2) (ZMod 2)) := fun i ↦
    ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 2)).transcendental i) (RatFunc.X - 1)⁻¹
  have hsum : ev 0 + ev 1 = ∑ i : Fin 2, ev i := (Fin.sum_univ_two ev).symm
  change ev 0 + ev 1 ∈ _ at hmem
  rw [hsum] at hmem
  have hall := (sum_ratFuncEval_mem_range_iff (algebraicIndependent_bivariateCoord (ZMod 2))
    Finset.univ (fun _ ↦ (RatFunc.X - 1)⁻¹)).mp hmem
  exact inv_X_sub_one_notMem_range_C (hall 0 (Finset.mem_univ 0))

/-- Concrete witness over `ZMod 3`: evaluations of `(X - 1)⁻¹` at `bivariateCoord (ZMod 3)`. -/
theorem linearIndependent_zmod3_inv_X_sub_one :
    LinearIndependent (ZMod 3) (fun i : Fin 2 ↦
      ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 3)).transcendental i)
        (RatFunc.X - 1)⁻¹) :=
  linearIndependent_ratFuncEval (algebraicIndependent_bivariateCoord (ZMod 3))
    inv_X_sub_one_notMem_range_C

/-- Concrete Frobenius-difference witness over `ZMod 3` for `(X - 1)⁻¹ - ((X - 1)⁻¹) ^ 3`. -/
theorem linearIndependent_zmod3_frobeniusDiff_inv_X_sub_one :
    LinearIndependent (ZMod 3) (fun i : Fin 2 ↦
      ratFuncEval ((algebraicIndependent_bivariateCoord (ZMod 3)).transcendental i)
        ((RatFunc.X - 1)⁻¹ - (RatFunc.X - 1)⁻¹ ^ 3)) :=
  linearIndependent_ratFuncEval (algebraicIndependent_bivariateCoord (ZMod 3))
    (sub_pow_charP_notMem_range_C (p := 3) inv_X_sub_one_notMem_range_C)

/-- Sharpness of non-constancy (part 1): `RatFunc.C 1` and `RatFunc.C (-1)` sum to `0`. -/
theorem sum_ratFuncEval_C_one_neg_one_eq_zero {k L : Type*} [Field k] [Field L] [Algebra k L]
    {y : Fin 2 → L} (hy : AlgebraicIndependent k y) :
    ∑ i : Fin 2, ratFuncEval (hy.transcendental i) (![RatFunc.C 1, RatFunc.C (-1)] i) = 0 := by
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ratFuncEval_C, ratFuncEval_C, map_one, map_neg, map_one, add_neg_cancel]

/-- Sharpness of non-constancy (part 2): evaluations of `RatFunc.C 1` are linearly dependent. -/
theorem not_linearIndependent_ratFuncEval_C_one {k L : Type*} [Field k] [Field L] [Algebra k L]
    {y : Fin 2 → L} (hy : AlgebraicIndependent k y) :
    ¬ LinearIndependent k (fun i : Fin 2 ↦ ratFuncEval (hy.transcendental i) (RatFunc.C 1)) := by
  intro hli
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![(1 : k), -1] i) • ratFuncEval (hy.transcendental i) (RatFunc.C 1) = 0 := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ratFuncEval_C, ratFuncEval_C, map_one, one_smul, neg_one_smul, add_neg_cancel]
  have hzero :=
    (linearIndependent_iff'.mp hli) Finset.univ ![(1 : k), -1] hsum 0 (Finset.mem_univ 0)
  rw [Matrix.cons_val_zero] at hzero
  exact one_ne_zero hzero

/-- The diagonal coordinate pair `![RatFunc.X, RatFunc.X] : Fin 2 → RatFunc k`. -/
noncomputable def diagCoord (k : Type*) [Field k] : Fin 2 → RatFunc k := ![RatFunc.X, RatFunc.X]

/-- First coordinate of `diagCoord k`. -/
@[simp]
theorem diagCoord_zero (k : Type*) [Field k] : diagCoord k 0 = RatFunc.X := rfl

/-- Second coordinate of `diagCoord k`. -/
@[simp]
theorem diagCoord_one (k : Type*) [Field k] : diagCoord k 1 = RatFunc.X := rfl

/-- Every coordinate of `diagCoord k` is transcendental over `k`. -/
theorem transcendental_diagCoord (k : Type*) [Field k] (i : Fin 2) :
    Transcendental k (diagCoord k i) := by
  fin_cases i
  · exact RatFunc.transcendental_X
  · exact RatFunc.transcendental_X

/-- Sharpness of independence (part 1): `diagCoord k` is not algebraically independent. -/
theorem not_algebraicIndependent_diagCoord (k : Type*) [Field k] :
    ¬ AlgebraicIndependent k (diagCoord k) := fun hai ↦
  Fin.zero_ne_one (hai.injective (by rw [diagCoord_zero, diagCoord_one]))

/-- Sharpness of independence (part 2): `1 • X(y 0) + (-1) • X(y 1) = 0` at `diagCoord`. -/
theorem sum_smul_ratFuncEval_X_diagCoord_eq_zero (k : Type*) [Field k] :
    (1 : k) • ratFuncEval (transcendental_diagCoord k 0) RatFunc.X +
      (-1 : k) • ratFuncEval (transcendental_diagCoord k 1) RatFunc.X = 0 := by
  rw [ratFuncEval_X, ratFuncEval_X, diagCoord_zero, diagCoord_one, one_smul, neg_one_smul,
    add_neg_cancel]

/-- Sharpness of independence (part 3): evaluations of `X` at `diagCoord` are dependent. -/
theorem not_linearIndependent_ratFuncEval_X_diagCoord (k : Type*) [Field k] :
    ¬ LinearIndependent k
      (fun i : Fin 2 ↦ ratFuncEval (transcendental_diagCoord k i) (RatFunc.X : RatFunc k)) := by
  intro hli
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![(1 : k), -1] i) • ratFuncEval (transcendental_diagCoord k i) (RatFunc.X : RatFunc k) =
      0 := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact sum_smul_ratFuncEval_X_diagCoord_eq_zero k
  have hzero :=
    (linearIndependent_iff'.mp hli) Finset.univ ![(1 : k), -1] hsum 0 (Finset.mem_univ 0)
  rw [Matrix.cons_val_zero] at hzero
  exact one_ne_zero hzero

end WitnessesAndSharpness

end Iwasawa.RationalSeparation
