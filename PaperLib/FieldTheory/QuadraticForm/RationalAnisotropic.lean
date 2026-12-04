module

public import PaperLib.FieldTheory.QuadraticForm.PfisterWitt
public import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.Polynomial.Basis
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank

/-!
# Rational-Extension Anisotropy, Multiplier Forms, and Clifford Invariants

Over any field $K$ (including characteristic $2$), Lam's exercise on polynomial/rational function
extensions (Lam IX, Exercise 1) asserts that if $Q_1$ and $Q_2$ are anisotropic quadratic forms
over $K$, then the orthogonal sum $Q_{1, K(X)} \perp X \cdot Q_{2, K(X)}$ remains anisotropic over
$K(X)$, proved via degree parity of $Q(p)$ in $K[X] \otimes_K V$. Iterating $K \mapsto K(X)$ yields
(under standard Lean axioms) anisotropic multipliers of every rank $n \neq 2$ with trivial
discriminant (with a sharp
counterexample at $n = 2$ whenever $-1$ is a square, e.g. over any extension of $\mathbb{C}$),
together with Clifford-invariant formulas on even-rank forms and explicit $10$-dimensional
anisotropic forms realizing prescribed quaternion classes and signed discriminants.

## Main declarations

* `PaperLib.QuadraticForm.anisotropic_charFreeBaseChange_prod_X_smul`,
  `PaperLib.QuadraticForm.anisotropic_charFreeBaseChange_ratFunc_iff`,
  `PaperLib.QuadraticForm.anisotropic_baseChange_prod_X_smul`,
  `PaperLib.QuadraticForm.anisotropic_baseChange_ratFunc_iff`,
  `PaperLib.RegularFormClass.anisotropic_baseChange_add_mkRankOne_X_mul`,
  `PaperLib.RegularFormClass.anisotropic_baseChange_ratFunc_iff`: **Lam IX Exercise 1** over
  `RatFunc K` in characteristic-free form and for `RegularFormClass`.
* `PaperLib.RegularFormClass.exists_anisotropic_multiplier`,
  `PaperLib.RegularFormClass.not_anisotropic_of_rank_eq_two_of_discr_eq_zero_of_isSquare_neg_one`,
  `PaperLib.RegularFormClass.not_anisotropic_rank_two_discr_zero_algebra_complex`: iterated
  rational-extension anisotropic multipliers of every rank $n \neq 2$ with trivial discriminant, and
  the sharp $n = 2$ counterexample over $\mathbb{C}$.
* `PaperLib.RegularFormClass.cliffordInvariant_mkRankOne_mul_of_even`,
  `PaperLib.RegularFormClass.cliffordInvariant_add_of_even`,
  `PaperLib.RegularFormClass.cliffordInvariant_mk_pfisterTwo`: Clifford-invariant scaling and
  orthogonal-sum formulas in even rank and on two-fold Pfister presentations.
* `PaperLib.RatFunc.isSquare_C_iff`, `PaperLib.RatFunc.isSquare_algebraMap_iff`,
  `PaperLib.RatFunc.not_isSquare_of_not_isSquare`,
  `PaperLib.RegularFormClass.exists_anisotropic_rank_ten_cliffordInvariant_quaternion`,
  `PaperLib.RegularFormClass.exists_anisotropic_rank_ten_cliffordInvariant_signedDiscr`:
  persistence of non-squares in `RatFunc K` and $10$-dimensional anisotropic forms over rational
  extensions realizing prescribed quaternion Brauer classes and signed discriminants.
-/

public section

noncomputable section

open scoped Polynomial TensorProduct
open Polynomial QuadraticMap QuadraticForm TauCeti

/-! ### 1. Lam IX Exercise 1 over `RatFunc K` -/

section LamRatFunc
namespace PaperLib.QuadraticForm

section Helpers
variable {K A B V : Type*} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [AddCommGroup V] [Module K V]

private theorem polar_charFreeBaseChange_rTensor (φ : A →ₐ[K] B) (Q : QuadraticForm K V)
    (x y : A ⊗[K] V) :
    QuadraticMap.polar (Q.charFreeBaseChange B) (φ.toLinearMap.rTensor V x)
        (φ.toLinearMap.rTensor V y) =
      φ (QuadraticMap.polar (Q.charFreeBaseChange A) x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ m₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul a₂ m₂ => simp [QuadraticForm.polar_charFreeBaseChange_tmul, Algebra.smul_def]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [map_add, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, map_add, ihy₁, ihy₂]
  | add x₁ x₂ ihx₁ ihx₂ =>
    rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, map_add, ihx₁, ihx₂]

private theorem map_charFreeBaseChange_rTensor (φ : A →ₐ[K] B) (Q : QuadraticForm K V)
    (x : A ⊗[K] V) :
    Q.charFreeBaseChange B (φ.toLinearMap.rTensor V x) = φ (Q.charFreeBaseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [QuadraticForm.charFreeBaseChange_tmul, Algebra.smul_def]
  | add x y hx hy =>
    rw [map_add, QuadraticMap.map_add (Q.charFreeBaseChange B),
      QuadraticMap.map_add (Q.charFreeBaseChange A), map_add, map_add, hx, hy,
      polar_charFreeBaseChange_rTensor]

end Helpers

section PolyAndRatFunc
variable {K : Type*} [Field K]

private def polyToRatFuncAlgHom : K[X] →ₐ[K] RatFunc K where
  toRingHom := algebraMap K[X] (RatFunc K)
  commutes' r := (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) r).symm

private theorem exists_polynomial_sum_expansion {V : Type*} [AddCommGroup V] [Module K V]
    {z : K[X] ⊗[K] V} (hz : z ≠ 0) :
    ∃ (d : ℕ) (v : ℕ → V), v d ≠ 0 ∧
      z = ∑ i ∈ Finset.range (d + 1), (X ^ i : K[X]) ⊗ₜ[K] v i := by
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) (Polynomial.basisMonomials K)
  let c : ℕ →₀ V := e z
  have hc_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc0 ↦
    hz (e.injective (hc0.trans (map_zero e).symm))
  let d : ℕ := c.support.max' hc_ne
  refine ⟨d, c, Finsupp.mem_support_iff.mp (Finset.max'_mem c.support hc_ne), ?_⟩
  have hsymm := e.symm_apply_apply z
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at hsymm
  have hexp : z = ∑ n ∈ c.support, (X ^ n : K[X]) ⊗ₜ[K] c n := by
    simpa [c, Finsupp.sum, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
      using hsymm.symm
  rw [hexp]
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr ?_) fun n _ hn_not ↦ ?_
  · have hle := Finset.le_max' c.support n hn; omega
  · rw [Finsupp.notMem_support_iff.mp hn_not, TensorProduct.tmul_zero]

private theorem anisotropic_charFreeBaseChange_polynomial_prod_X_smul
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.Anisotropic) (hQ₂ : Q₂.Anisotropic)
    {p₁ : K[X] ⊗[K] V₁} {p₂ : K[X] ⊗[K] V₂}
    (hsum : Q₁.charFreeBaseChange K[X] p₁ + Polynomial.X * Q₂.charFreeBaseChange K[X] p₂ = 0) :
    p₁ = 0 ∧ p₂ = 0 := by
  by_cases hp₁ : p₁ = 0
  · refine ⟨hp₁, ?_⟩
    rw [hp₁, map_zero, zero_add, mul_eq_zero] at hsum
    rcases hsum with hX | hQ₂p
    · exact absurd hX Polynomial.X_ne_zero
    · exact (anisotropic_charFreeBaseChange_polynomial_iff Q₂).mpr hQ₂ p₂ hQ₂p
  · by_cases hp₂ : p₂ = 0
    · refine ⟨?_, hp₂⟩
      rw [hp₂, map_zero, mul_zero, add_zero] at hsum
      exact (anisotropic_charFreeBaseChange_polynomial_iff Q₁).mpr hQ₁ p₁ hsum
    · exfalso
      obtain ⟨d₁, v₁, hv₁, rfl⟩ := exists_polynomial_sum_expansion hp₁
      obtain ⟨d₂, v₂, hv₂, rfl⟩ := exists_polynomial_sum_expansion hp₂
      have hne₂ := charFreeBaseChange_polynomial_sum_ne_zero hQ₂ hv₂
      have hdeg₁ := natDegree_charFreeBaseChange_polynomial_sum hQ₁ hv₁
      have hdeg₂ := natDegree_charFreeBaseChange_polynomial_sum hQ₂ hv₂
      have heq : Q₁.charFreeBaseChange K[X]
            (∑ i ∈ Finset.range (d₁ + 1), (X ^ i : K[X]) ⊗ₜ[K] v₁ i) =
          -(Polynomial.X * Q₂.charFreeBaseChange K[X]
            (∑ i ∈ Finset.range (d₂ + 1), (X ^ i : K[X]) ⊗ₜ[K] v₂ i)) :=
        eq_neg_of_add_eq_zero_left hsum
      have hdeg_eq := congrArg Polynomial.natDegree heq
      rw [hdeg₁, Polynomial.natDegree_neg, Polynomial.natDegree_X_mul hne₂, hdeg₂] at hdeg_eq
      omega

private theorem rTensor_smul_poly {V : Type*} [AddCommGroup V] [Module K V]
    (r : K[X]) (p : K[X] ⊗[K] V) :
    (polyToRatFuncAlgHom (K := K)).toLinearMap.rTensor V (r • p) =
      (algebraMap K[X] (RatFunc K) r) •
        ((polyToRatFuncAlgHom (K := K)).toLinearMap.rTensor V p) := by
  induction p using TensorProduct.inductionOn with
  | tmul a m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
    congr 1
    simp [polyToRatFuncAlgHom]
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]

private theorem clear_denom_ratFunc_tensor {V : Type*} [AddCommGroup V] [Module K V]
    (u : RatFunc K ⊗[K] V) :
    ∃ (D : K[X]) (p : K[X] ⊗[K] V), D ≠ 0 ∧
      (polyToRatFuncAlgHom (K := K)).toLinearMap.rTensor V p =
        (algebraMap K[X] (RatFunc K) D) • u := by
  obtain ⟨k, a, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq u
  let D : K[X] := ∏ i : Fin k, (a i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (a i)
  let p : K[X] ⊗[K] V := ∑ i : Fin k,
    ((a i).num * ∏ j ∈ Finset.univ.erase i, (a j).denom) ⊗ₜ[K] v i
  refine ⟨D, p, hD, ?_⟩
  dsimp only [p]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  congr 1
  change algebraMap K[X] (RatFunc K) _ = algebraMap K[X] (RatFunc K) D * a i
  have hD_split : D = (a i).denom * ∏ j ∈ Finset.univ.erase i, (a j).denom :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (a j).denom) (Finset.mem_univ i)).symm
  have hden : algebraMap K[X] (RatFunc K) (a i).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (a i))
  have hnum : algebraMap K[X] (RatFunc K) (a i).num =
      algebraMap K[X] (RatFunc K) (a i).denom * a i :=
    ((div_eq_iff hden).mp (RatFunc.num_div_denom (a i))).trans (mul_comm _ _)
  calc algebraMap K[X] (RatFunc K) ((a i).num * ∏ j ∈ Finset.univ.erase i, (a j).denom)
      = algebraMap K[X] (RatFunc K) (a i).num *
          algebraMap K[X] (RatFunc K) (∏ j ∈ Finset.univ.erase i, (a j).denom) := map_mul _ _ _
    _ = (algebraMap K[X] (RatFunc K) (a i).denom * a i) *
          algebraMap K[X] (RatFunc K) (∏ j ∈ Finset.univ.erase i, (a j).denom) := by
        rw [hnum]
    _ = (algebraMap K[X] (RatFunc K) ((a i).denom *
          ∏ j ∈ Finset.univ.erase i, (a j).denom)) * a i := by
        rw [map_mul]; ring
    _ = algebraMap K[X] (RatFunc K) D * a i := by rw [← hD_split]

/-- **Lam IX Exercise 1** (characteristic-free form): if `Q₁` and `Q₂` are anisotropic quadratic
forms over an arbitrary field `K`, then `Q₁ ⊥ X • Q₂` is anisotropic over `RatFunc K`. -/
theorem anisotropic_charFreeBaseChange_prod_X_smul
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.Anisotropic) (hQ₂ : Q₂.Anisotropic) :
    ((Q₁.charFreeBaseChange (RatFunc K)).prod
      ((RatFunc.X : RatFunc K) • Q₂.charFreeBaseChange (RatFunc K))).Anisotropic := by
  rintro ⟨u₁, u₂⟩ hu
  rw [QuadraticMap.prod_apply, smul_apply, smul_eq_mul] at hu
  obtain ⟨D₁, p₁, hD₁, hp₁⟩ := clear_denom_ratFunc_tensor u₁
  obtain ⟨D₂, p₂, hD₂, hp₂⟩ := clear_denom_ratFunc_tensor u₂
  let D : K[X] := D₁ * D₂
  have hD : D ≠ 0 := mul_ne_zero hD₁ hD₂
  have hD_rat : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  let q₁ : K[X] ⊗[K] V₁ := D₂ • p₁
  let q₂ : K[X] ⊗[K] V₂ := D₁ • p₂
  let φ : K[X] →ₐ[K] RatFunc K := polyToRatFuncAlgHom
  have hq₁ : φ.toLinearMap.rTensor V₁ q₁ = algebraMap K[X] (RatFunc K) D • u₁ := by
    dsimp [q₁, D, φ]
    rw [rTensor_smul_poly, hp₁, smul_smul, ← map_mul, mul_comm D₂ D₁]
  have hq₂ : φ.toLinearMap.rTensor V₂ q₂ = algebraMap K[X] (RatFunc K) D • u₂ := by
    dsimp [q₂, D, φ]
    rw [rTensor_smul_poly, hp₂, smul_smul, ← map_mul]
  have hzero : algebraMap K[X] (RatFunc K)
      (Q₁.charFreeBaseChange K[X] q₁ + Polynomial.X * Q₂.charFreeBaseChange K[X] q₂) =
      algebraMap K[X] (RatFunc K) 0 := by
    rw [map_zero]
    change φ (Q₁.charFreeBaseChange K[X] q₁ + Polynomial.X * Q₂.charFreeBaseChange K[X] q₂) = 0
    rw [map_add, map_mul]
    have hX : φ Polynomial.X = RatFunc.X := RatFunc.algebraMap_X
    rw [hX, ← map_charFreeBaseChange_rTensor φ Q₁ q₁, ← map_charFreeBaseChange_rTensor φ Q₂ q₂,
      hq₁, hq₂, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (algebraMap K[X] (RatFunc K) D ^ 2) * hu
  have hpoly : Q₁.charFreeBaseChange K[X] q₁ + Polynomial.X * Q₂.charFreeBaseChange K[X] q₂ = 0 :=
    RatFunc.algebraMap_injective K hzero
  obtain ⟨hq₁0, hq₂0⟩ := anisotropic_charFreeBaseChange_polynomial_prod_X_smul hQ₁ hQ₂ hpoly
  have hu₁0 : u₁ = 0 := by
    have hsm : algebraMap K[X] (RatFunc K) D • u₁ = 0 := by rw [← hq₁, hq₁0, map_zero]
    exact (smul_eq_zero.mp hsm).resolve_left hD_rat
  have hu₂0 : u₂ = 0 := by
    have hsm : algebraMap K[X] (RatFunc K) D • u₂ = 0 := by rw [← hq₂, hq₂0, map_zero]
    exact (smul_eq_zero.mp hsm).resolve_left hD_rat
  ext <;> simp [hu₁0, hu₂0]

/-- A quadratic form `Q : QuadraticForm K V` over an arbitrary field `K` is anisotropic after
characteristic-free scalar extension to `RatFunc K` if and only if `Q` is anisotropic. -/
@[simp, grind =]
theorem anisotropic_charFreeBaseChange_ratFunc_iff
    {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    (Q.charFreeBaseChange (RatFunc K)).Anisotropic ↔ Q.Anisotropic := by
  refine ⟨fun hQL v hv ↦ ?_, fun hQ ↦ ?_⟩
  · have h0 : Q.charFreeBaseChange (RatFunc K) ((1 : RatFunc K) ⊗ₜ[K] v) = 0 := by
      rw [QuadraticForm.charFreeBaseChange_one_tmul, hv, map_zero]
    exact Module.Flat.tensorProduct_mk_injective K V (RatFunc K)
      (by simpa using hQL ((1 : RatFunc K) ⊗ₜ[K] v) h0)
  · have hprod := anisotropic_charFreeBaseChange_prod_X_smul hQ
      (fun x _ ↦ Subsingleton.elim x 0 : (0 : QuadraticForm K PUnit.{1}).Anisotropic)
    intro w hw
    have h0 := hprod (w, (0 : RatFunc K ⊗[K] PUnit.{1})) (by simp [QuadraticMap.prod_apply, hw])
    exact congrArg Prod.fst h0

/-- **Lam IX Exercise 1** (`[Invertible (2 : K)]` form): if `Q₁` and `Q₂` are anisotropic quadratic
forms over `K`, then `Q₁.baseChange (RatFunc K) ⊥ X • Q₂.baseChange (RatFunc K)` is anisotropic. -/
theorem anisotropic_baseChange_prod_X_smul [Invertible (2 : K)]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.Anisotropic) (hQ₂ : Q₂.Anisotropic) :
    ((Q₁.baseChange (RatFunc K)).prod
      ((RatFunc.X : RatFunc K) • Q₂.baseChange (RatFunc K))).Anisotropic := by
  rw [← charFreeBaseChange_eq_baseChange (A := RatFunc K) Q₁,
    ← charFreeBaseChange_eq_baseChange (A := RatFunc K) Q₂]
  exact anisotropic_charFreeBaseChange_prod_X_smul hQ₁ hQ₂

/-- Over a field `K` with `[Invertible (2 : K)]`, `Q.baseChange (RatFunc K)` is anisotropic if
and only if `Q` is anisotropic. -/
@[simp, grind =]
theorem anisotropic_baseChange_ratFunc_iff [Invertible (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    (Q.baseChange (RatFunc K)).Anisotropic ↔ Q.Anisotropic := by
  rw [← charFreeBaseChange_eq_baseChange (A := RatFunc K) Q]
  exact anisotropic_charFreeBaseChange_ratFunc_iff Q

end PolyAndRatFunc
end PaperLib.QuadraticForm

namespace PaperLib.RegularFormClass

section RegularAnisotropicAPI
open TauCeti.RegularFormClass
universe u
variable {K : Type u} [Field K]

private def scalePresentedFormEquiv (c : Kˣ) (p : RegularFormPresentation K) :
    ((c : K) • presentedForm p).IsometryEquiv
      (presentedForm (⟨p.1, fun i ↦ c * p.2 i⟩ : RegularFormPresentation K)) where
  toLinearEquiv := LinearEquiv.refl K (Fin p.1 → K)
  map_app' x := by simp [presentedForm_apply, Finset.mul_sum, mul_assoc]

/-- Scalar extension of `mkRankOne a` along `K → L` is `mkRankOne (Units.map (algebraMap K L) a)`.
-/
@[simp, grind =]
theorem baseChange_mkRankOne {L : Type*} [Field L] [Algebra K L]
    [Invertible (2 : K)] (a : Kˣ) :
    baseChange L (mkRankOne a) =
      mkRankOne (Units.map (algebraMap K L).toMonoidHom a) := by
  rw [mkRankOne_def, mkRankOne_def, baseChange_mk]
  exact congrArg (Quotient.mk (regularFormSetoid L))
    (RegularFormPresentation.ext (by simp) fun _ ↦ Units.ext (by simp))

/-- Scalar extension of a Pfister form class maps each slot into the extension field. -/
@[simp, grind =]
theorem baseChange_pfisterFormClass {L : Type*} [Field L] [Algebra K L]
    [Invertible (2 : K)] [Invertible (2 : L)] {n : ℕ} (a : Fin n → Kˣ) :
    baseChange L (pfisterFormClass a) =
      pfisterFormClass (fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) := by
  simp only [pfisterFormClass_def, ← baseChangeHom_apply, map_prod, map_add, map_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mkRankOne_def, ← mkRankOne_def, baseChangeHom_apply, baseChange_mkRankOne]
  congr 1; exact congrArg mkRankOne (Units.ext (by simp))

/-- A left summand of an anisotropic orthogonal sum is anisotropic. -/
theorem anisotropic_of_anisotropic_add_left {x y : RegularFormClass K}
    (h : (x + y).Anisotropic) : x.Anisotropic := by
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      rw [mk_add_mk, anisotropic_mk] at h
      rw [anisotropic_mk]
      have hprod := (equivalent_presentedForm_append_prod p q).anisotropic_iff.mp h
      intro v hv
      exact congrArg Prod.fst (hprod (v, 0) (by simp [QuadraticMap.prod_apply, hv]))

/-- A right summand of an anisotropic orthogonal sum is anisotropic. -/
theorem anisotropic_of_anisotropic_add_right {x y : RegularFormClass K}
    (h : (x + y).Anisotropic) : y.Anisotropic :=
  anisotropic_of_anisotropic_add_left (add_comm x y ▸ h)

/-- Scaling a regular-form class by a rank-one class preserves anisotropy. -/
@[simp, grind =]
theorem anisotropic_mkRankOne_mul_iff [Invertible (2 : K)] (a : Kˣ)
    (x : RegularFormClass K) :
    (mkRankOne a * x).Anisotropic ↔ x.Anisotropic := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [mkRankOne_def, mk_mul_mk, RegularFormPresentation.rankOne_tmul, anisotropic_mk,
      anisotropic_mk, ← (QuadraticMap.Equivalent.anisotropic_iff ⟨scalePresentedFormEquiv a p⟩)]
    refine ⟨fun h v hv ↦ h v (by simp [hv]), fun h v hv ↦ h v ?_⟩
    simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hv
    exact hv.resolve_left a.ne_zero

private def smulIsometryEquiv {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}
    (c : F) (e : Q₁.IsometryEquiv Q₂) : (c • Q₁).IsometryEquiv (c • Q₂) where
  toLinearEquiv := e.toLinearEquiv
  map_app' v := by simp [e.map_app]

/-- **Lam IX Exercise 1** for `RegularFormClass`: if `x₁` and `x₂` are anisotropic over `K`, then
`x₁_{K(X)} + ⟨X⟩ * x₂_{K(X)}` is anisotropic over `RatFunc K`. -/
theorem anisotropic_baseChange_add_mkRankOne_X_mul
    [Invertible (2 : K)] [Invertible (2 : RatFunc K)]
    {x₁ x₂ : RegularFormClass K} (hx₁ : x₁.Anisotropic) (hx₂ : x₂.Anisotropic) :
    (x₁.baseChange (RatFunc K) +
      mkRankOne (Units.mk0 RatFunc.X RatFunc.X_ne_zero) *
        x₂.baseChange (RatFunc K)).Anisotropic := by
  induction x₁ using Quotient.inductionOn with
  | h p₁ =>
    induction x₂ using Quotient.inductionOn with
    | h p₂ =>
      let tX : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      rw [anisotropic_mk] at hx₁ hx₂
      rw [baseChange_mk, baseChange_mk, mkRankOne_def, mk_mul_mk,
        RegularFormPresentation.rankOne_tmul, mk_add_mk, anisotropic_mk]
      have he₁ : (presentedForm (p₁.baseChange (RatFunc K))).Equivalent
          ((presentedForm p₁).baseChange (RatFunc K)) :=
        ⟨(presentedFormBaseChange (L := RatFunc K) p₁).symm⟩
      have he₂ :
          (presentedForm
            ⟨(p₂.baseChange (RatFunc K)).1,
              fun i ↦ tX * (p₂.baseChange (RatFunc K)).2 i⟩).Equivalent
          ((RatFunc.X : RatFunc K) • ((presentedForm p₂).baseChange (RatFunc K))) :=
        ⟨(scalePresentedFormEquiv tX (p₂.baseChange (RatFunc K))).symm.trans
          (smulIsometryEquiv (tX : RatFunc K)
            (presentedFormBaseChange (L := RatFunc K) p₂).symm)⟩
      have htot := (equivalent_presentedForm_append_prod _ _).trans (he₁.prod he₂)
      exact htot.anisotropic_iff.mpr
        (PaperLib.QuadraticForm.anisotropic_baseChange_prod_X_smul hx₁ hx₂)

/-- A regular-form class over `K` remains anisotropic over `RatFunc K` if and only if it is
anisotropic over `K`. -/
@[simp, grind =]
theorem anisotropic_baseChange_ratFunc_iff [Invertible (2 : K)]
    (x : RegularFormClass K) :
    (x.baseChange (RatFunc K)).Anisotropic ↔ x.Anisotropic := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [baseChange_mk, anisotropic_mk, anisotropic_mk,
      ← (QuadraticMap.Equivalent.anisotropic_iff ⟨presentedFormBaseChange (L := RatFunc K) p⟩)]
    exact PaperLib.QuadraticForm.anisotropic_baseChange_ratFunc_iff (presentedForm p)

end RegularAnisotropicAPI
end PaperLib.RegularFormClass
end LamRatFunc

/-! ### 2. Iterated rational-extension anisotropic multipliers -/

section Multiplier
namespace PaperLib.RegularFormClass
open TauCeti.RegularFormClass
universe u

section TowerHelpers
attribute [local instance] Polynomial.algebra

@[instance_reducible]
private noncomputable def ratFuncTowerAlgebra (K L₀ : Type u) [Field K] [Field L₀]
    [Algebra K L₀] : Algebra K (RatFunc L₀) where
  smul := (· • ·)
  algebraMap := (algebraMap L₀ (RatFunc L₀)).comp (algebraMap K L₀)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    rw [RingHom.comp_apply, ← Algebra.smul_def (algebraMap K L₀ r) x,
      Algebra.algebraMap_eq_smul_one r, smul_assoc, one_smul]

end TowerHelpers

@[instance_reducible]
private noncomputable def ratFuncInvertibleTwo (L₀ : Type*) [Field L₀] [Invertible (2 : L₀)] :
    Invertible (2 : RatFunc L₀) :=
  invertibleOfNonzero (by
    rw [← map_ofNat (RatFunc.C (K := L₀)) 2, ← map_zero (RatFunc.C (K := L₀))]
    exact RatFunc.C_injective.ne (Invertible.ne_zero (2 : L₀)))

private theorem exists_anisotropic_pfister_tower {K : Type u} [Field K] [Invertible (2 : K)] :
    ∀ m : ℕ, ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Invertible (2 : L))
      (t : Fin m → Lˣ),
      ∀ x : RegularFormClass K, x.Anisotropic → (x.baseChange L * pfisterFormClass t).Anisotropic
  | 0 => ⟨K, inferInstance, inferInstance, inferInstance, Fin.elim0, fun x hx ↦ by
      simpa using hx⟩
  | m + 1 => by
      obtain ⟨L₀, hF₀, hAlg₀, h2₀, t₀, hani₀⟩ := exists_anisotropic_pfister_tower (K := K) m
      let _ := hF₀; let _ := hAlg₀; let _ := h2₀
      let L : Type u := RatFunc L₀
      let _ : Algebra K L := ratFuncTowerAlgebra K L₀
      let _ : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let _ : Invertible (2 : L) := ratFuncInvertibleTwo L₀
      let tX : Lˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      let t : Fin (m + 1) → Lˣ :=
        Fin.cons (-tX) fun i ↦ Units.map (algebraMap L₀ L).toMonoidHom (t₀ i)
      refine ⟨L, inferInstance, inferInstance, inferInstance, t, fun x hx ↦ ?_⟩
      let y : RegularFormClass L₀ := x.baseChange L₀ * pfisterFormClass t₀
      have hy : y.Anisotropic := hani₀ x hx
      have hlam := anisotropic_baseChange_add_mkRankOne_X_mul hy hy
      have heq : x.baseChange L * pfisterFormClass t =
          y.baseChange L + mkRankOne tX * y.baseChange L := by
        have hpf : pfisterFormClass t =
            (1 + mkRankOne tX) * (pfisterFormClass t₀).baseChange L := by
          dsimp [t]
          rw [pfisterFormClass_cons, neg_neg, ← mkRankOne_def, baseChange_pfisterFormClass]
          rfl
        rw [hpf, show y.baseChange L = x.baseChange L * (pfisterFormClass t₀).baseChange L by
          simp [y, baseChange_baseChange], add_mul, one_mul]
        ring
      rwa [heq]

private theorem prod_mkRankOne {L : Type*} [Field L] [Invertible (2 : L)]
    {ι : Type*} (s : Finset ι) (f : ι → Lˣ) :
    ∏ i ∈ s, mkRankOne (f i) = mkRankOne (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, mkRankOne_mul]

private theorem pfisterFormClass_eq_sum_powerset {L : Type*} [Field L] [Invertible (2 : L)]
    {m : ℕ} (t : Fin m → Lˣ) :
    pfisterFormClass t = ∑ s : Finset (Fin m), mkRankOne (∏ i ∈ s, -t i) := by
  rw [pfisterFormClass_def]
  simp_rw [← mkRankOne_def]
  have hprod : (∏ i : Fin m, (1 + mkRankOne (-t i))) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, ∏ i ∈ s, mkRankOne (-t i) := by
    rw [Finset.prod_one_add]
  rw [hprod, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun s _ ↦ prod_mkRankOne s (fun i ↦ -t i)

/-- **Iterated rational-extension anisotropic multiplier**: for every field `K` with
`[Invertible (2 : K)]` and every `n : ℕ` with `n ≠ 2`, there exist a field extension `L / K`
(with `Invertible (2 : L)`) and a regular form `g : RegularFormClass L` of rank `n` and trivial
discriminant `g.discr = 0` such that `(x.baseChange L * g).Anisotropic` for every anisotropic
`x : RegularFormClass K`. -/
theorem exists_anisotropic_multiplier {K : Type u} [Field K] [Invertible (2 : K)]
    {n : ℕ} (hn : n ≠ 2) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Invertible (2 : L))
      (g : RegularFormClass L),
      g.rank = n ∧ g.discr = 0 ∧
        ∀ x : RegularFormClass K, x.Anisotropic → (x.baseChange L * g).Anisotropic := by
  rcases Nat.lt_trichotomy n 2 with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨K, inferInstance, inferInstance, inferInstance, 0, rank_zero, discr_zero,
        fun _ _ ↦ by simp⟩
    · obtain rfl : n = 1 := by omega
      exact ⟨K, inferInstance, inferInstance, inferInstance, 1, rank_one, discr_one,
        fun x hx ↦ by simpa using hx⟩
  · exact absurd heq hn
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 ∧ 2 ≤ m := ⟨n - 1, by omega, by omega⟩
    obtain ⟨L, hF, hAlg, h2, t, hani⟩ := exists_anisotropic_pfister_tower (K := K) m
    let _ := hF; let _ := hAlg; let _ := h2
    let g : RegularFormClass L :=
      (∑ i : Fin m, mkRankOne (-t i)) + mkRankOne (∏ i : Fin m, -t i)
    let S₀ : Finset (Finset (Fin m)) :=
      insert Finset.univ (Finset.image (fun i : Fin m ↦ ({i} : Finset (Fin m))) Finset.univ)
    have huniv_not : (Finset.univ : Finset (Fin m)) ∉
        Finset.image (fun i : Fin m ↦ ({i} : Finset (Fin m))) Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have hcard := congrArg Finset.card hi
      simp at hcard
      omega
    have hsplit : pfisterFormClass t = g + ∑ s ∈ S₀ᶜ, mkRankOne (∏ i ∈ s, -t i) := by
      rw [pfisterFormClass_eq_sum_powerset, ← Finset.sum_add_sum_compl S₀]
      congr 1
      dsimp [S₀, g]
      rw [Finset.sum_insert huniv_not,
        Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
      simp [add_comm]
    refine ⟨L, inferInstance, inferInstance, inferInstance, g, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [rank_add, ← rankHom_apply, map_sum]
      simp [rankHom_apply, rank_mkRankOne, hm.1]
    · have hd_sum : discr (∑ i : Fin m, mkRankOne (-t i)) = squareClass (∏ i : Fin m, -t i) := by
        rw [← discrHom_apply, map_sum]
        simp_rw [discrHom_apply]
        change ∑ i : Fin m, discr (mkRankOne (-t i)) = _
        simp_rw [mkRankOne_def, discr_mk, Fin.prod_univ_one]
        induction (Finset.univ : Finset (Fin m)) using Finset.induction with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, ih, squareClass_mul]
      rw [discr_add, hd_sum, mkRankOne_def, discr_mk, Fin.prod_univ_one, ← two_nsmul,
        ZModModule.char_nsmul_eq_zero 2]
    · have htot := hani x hx
      rw [hsplit, mul_add] at htot
      exact anisotropic_of_anisotropic_add_left htot

/-- **Sharpness at `n = 2`**: over any field `K` (`[Invertible (2 : K)]`) in which `-1` is a
square, no regular form of rank `2` and trivial discriminant is anisotropic. -/
theorem not_anisotropic_of_rank_eq_two_of_discr_eq_zero_of_isSquare_neg_one
    {K : Type u} [Field K] [Invertible (2 : K)] (hneg : IsSquare (-1 : K))
    {x : RegularFormClass K} (hr : x.rank = 2) (hd : x.discr = 0) :
    ¬ x.Anisotropic := by
  have hsq : squareClass (-1 : Kˣ) = 0 := by
    rw [squareClass_eq_zero_iff]
    exact Units.isSquare_coe_iff.mp hneg
  exact (not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two hr).mpr (hd.trans hsq.symm)

/-- Over any field extension `L / ℂ`, no regular form of rank `2` and trivial discriminant is
anisotropic (refuting the `n = 2` case of the multiplier lemma). -/
theorem not_anisotropic_rank_two_discr_zero_algebra_complex
    {L : Type*} [Field L] [Algebra ℂ L] [Invertible (2 : L)]
    {g : RegularFormClass L} (hr : g.rank = 2) (hd : g.discr = 0) :
    ¬ g.Anisotropic :=
  not_anisotropic_of_rank_eq_two_of_discr_eq_zero_of_isSquare_neg_one
    ⟨algebraMap ℂ L Complex.I, by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]⟩ hr hd

end PaperLib.RegularFormClass
end Multiplier

/-! ### 3. Clifford invariant formulas on even-rank classes -/

section CliffordFormulas
namespace PaperLib.RegularFormClass
open TauCeti.RegularFormClass
universe u
variable {K : Type u} [Field K] [Invertible (2 : K)]

private theorem pow_eq_pow_of_sq_eq_one_modEq {G : Type*} [Monoid G] {u : G}
    (hu : u ^ 2 = 1) {a b : ℕ} (hab : a ≡ b [MOD 2]) : u ^ a = u ^ b := by
  have hmod (k : ℕ) : u ^ k = u ^ (k % 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, hu, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

/-- **Scaling formula for the Clifford invariant in even rank**: for `a : Kˣ` and `Even x.rank`,
`c(⟨a⟩ ⊗ x) = c(x) · [([a], d±(x))]`. -/
theorem cliffordInvariant_mkRankOne_mul_of_even (a : Kˣ) {x : RegularFormClass K}
    (hx : Even x.rank) :
    cliffordInvariant (mkRankOne a * x) =
      cliffordInvariant x *
        BrauerGroup.quaternionClassOnSquareClasses (squareClass a) x.signedDiscr := by
  rcases Nat.eq_zero_or_pos x.rank with hr0 | hrpos
  · obtain rfl := rank_eq_zero_iff.mp hr0
    simp
  · obtain ⟨m, hm⟩ := hx
    have hm_pos : 1 ≤ m := by omega
    have hrank : (mkRankOne a * x).rank = x.rank := by rw [rank_mul, rank_mkRankOne, one_mul]
    have hdiscr : discr (mkRankOne a * x) = discr x := by
      rw [mkRankOne_def]; exact discr_mk_rankOne_mul_of_even a ⟨m, hm⟩
    have hch_mod : x.rank.choose 2 ≡ m [MOD 2] := by
      rw [hm, ← two_mul, Nat.choose_two_right]
      have hdiv : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
        rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]
      rw [hdiv]
      change m * (2 * m - 1) % 2 = m % 2
      have hodd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [hodd, mul_add, mul_one, ← mul_assoc, mul_comm m 2, mul_assoc, Nat.mul_add_mod]
    have hodd_mod : x.rank - 1 ≡ 1 [MOD 2] := by
      change (x.rank - 1) % 2 = 1 % 2
      omega
    have hpair :
        BrauerGroup.quaternionClass a (-1) ^ x.rank.choose 2 *
          BrauerGroup.quaternionClassOnSquareClasses (squareClass a) (discr x) ^ (x.rank - 1) =
          BrauerGroup.quaternionClassOnSquareClasses (squareClass a) x.signedDiscr := by
      rw [pow_eq_pow_of_sq_eq_one_modEq (BrauerGroup.quaternionClass_sq a (-1)) hch_mod,
        pow_eq_pow_of_sq_eq_one_modEq (BrauerGroup.quaternionClassOnSquareClasses_sq _ _) hodd_mod,
        pow_one, signedDiscr_eq_sign_add_discr]
      have h2ch : x.rank.choose 2 • squareClass (-1 : Kˣ) = m • squareClass (-1 : Kˣ) := by
        obtain ⟨k, hk⟩ : ∃ k, x.rank.choose 2 + m = 2 * k := by
          have hmod0 : (x.rank.choose 2 + m) % 2 = 0 := by
            rw [Nat.add_mod, hch_mod, ← Nat.two_mul]; simp
          exact ⟨(x.rank.choose 2 + m) / 2, by omega⟩
        have hadd : (x.rank.choose 2 + m) • squareClass (-1 : Kˣ) = 0 := by
          rw [hk, mul_nsmul', ZModModule.char_nsmul_eq_zero 2]
        rw [add_nsmul] at hadd
        have hneg : x.rank.choose 2 • squareClass (-1 : Kˣ) =
            -(m • squareClass (-1 : Kˣ)) := eq_neg_of_add_eq_zero_left hadd
        have hself : -(m • squareClass (-1 : Kˣ)) = m • squareClass (-1 : Kˣ) :=
          neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 _)
        exact hneg.trans hself
      rw [h2ch, BrauerGroup.quaternionClassOnSquareClasses_add_right]
      congr 1
      clear hm hm_pos hch_mod h2ch
      induction m with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, BrauerGroup.quaternionClassOnSquareClasses_add_right,
          BrauerGroup.quaternionClassOnSquareClasses_squareClass, pow_succ, ih]
    rw [cliffordInvariant_eq_hasseInvariant_mul (mkRankOne a * x),
      cliffordInvariant_eq_hasseInvariant_mul x, hrank, hdiscr, mkRankOne_def,
      hasseInvariant_mk_rankOne_mul]
    calc (hasseInvariant x * BrauerGroup.quaternionClass a (-1) ^ x.rank.choose 2 *
          BrauerGroup.quaternionClassOnSquareClasses (squareClass a) (discr x) ^ (x.rank - 1)) *
          BrauerGroup.quaternionClassOnSquareClasses (squareClass (-1 : Kˣ)) (discr x) ^
            (x.rank - 1).choose 2 *
          BrauerGroup.quaternionClass (-1) (-1) ^ (x.rank + 1).choose 4
        = (hasseInvariant x *
            BrauerGroup.quaternionClassOnSquareClasses (squareClass (-1 : Kˣ)) (discr x) ^
              (x.rank - 1).choose 2 *
            BrauerGroup.quaternionClass (-1) (-1) ^ (x.rank + 1).choose 4) *
          (BrauerGroup.quaternionClass a (-1) ^ x.rank.choose 2 *
            BrauerGroup.quaternionClassOnSquareClasses (squareClass a) (discr x) ^
              (x.rank - 1)) := by ac_rfl
      _ = _ := by rw [hpair]

/-- **Orthogonal-sum formula for the Clifford invariant in even rank**: for `Even x.rank` and
`Even y.rank`, `c(x + y) = c(x) · c(y) · [(d±(x), d±(y))]`. -/
theorem cliffordInvariant_add_of_even {x y : RegularFormClass K}
    (hx : Even x.rank) (hy : Even y.rank) :
    cliffordInvariant (x + y) =
      cliffordInvariant x * cliffordInvariant y *
        BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr y.signedDiscr := by
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, squareClass u = x.signedDiscr :=
    ⟨_, squareClass_toMul_out x.signedDiscr⟩
  let p : RegularFormClass K := Quotient.mk (regularFormSetoid K) ⟨2, ![1, -u]⟩
  have hp_rank : p.rank = 2 := by simp [p]
  have hp_signed : p.signedDiscr = squareClass u := by
    simp only [p, signedDiscr_mk, Nat.choose_self, one_nsmul, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, ← squareClass_mul]
    have hneg : (-1 : Kˣ) * -u = u := by simp
    rw [hneg]
  let x' : RegularFormClass K := p + x
  have hx'_even : Even x'.rank := by rw [rank_add, hp_rank]; exact even_two.add hx
  have hx'_signed : x'.signedDiscr = 0 := by
    rw [signedDiscr_add, hp_rank, hp_signed, hu]
    have h2 : (2 * x.rank) • squareClass (-1 : Kˣ) = 0 := by
      rw [mul_nsmul', ZModModule.char_nsmul_eq_zero 2]
    rw [h2, zero_add, ← two_nsmul, ZModModule.char_nsmul_eq_zero 2]
  have h1 : cliffordInvariant (x' + y) =
      cliffordInvariant x * cliffordInvariant y *
        BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr x.signedDiscr := by
    rw [cliffordInvariant_add_of_signedDiscr_eq_zero hx'_even hx'_signed y]
    have hx'c : cliffordInvariant x' = cliffordInvariant x *
        BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr x.signedDiscr := by
      rw [cliffordInvariant_mk_binary_add 1 (-u) hx, BrauerGroup.quaternionClass_one_left,
        one_mul, show -(1 * -u) = u by simp, ← mkRankOne_def,
        cliffordInvariant_mkRankOne_mul_of_even u hx, hu]
    rw [hx'c]; ac_rfl
  have h2 : cliffordInvariant (x' + y) =
      cliffordInvariant (x + y) *
        BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr x.signedDiscr *
        BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr y.signedDiscr := by
    rw [show x' + y = p + (x + y) by simp [x', add_assoc],
      cliffordInvariant_mk_binary_add 1 (-u) (by rw [rank_add]; exact hx.add hy),
      BrauerGroup.quaternionClass_one_left, one_mul, show -(1 * -u) = u by simp,
      ← mkRankOne_def,
      cliffordInvariant_mkRankOne_mul_of_even u (by rw [rank_add]; exact hx.add hy),
      hu, signedDiscr_add]
    obtain ⟨k₁, hk₁⟩ := hx
    obtain ⟨k₂, hk₂⟩ := hy
    have hcross : (x.rank * y.rank) • squareClass (-1 : Kˣ) = 0 := by
      rw [hk₁, hk₂, show (k₁ + k₁) * (k₂ + k₂) = 2 * (2 * k₁ * k₂) by ring, mul_nsmul',
        ZModModule.char_nsmul_eq_zero 2]
    rw [hcross, zero_add, BrauerGroup.quaternionClassOnSquareClasses_add_right, mul_assoc]
  have h3 := h2.symm.trans h1
  let dxx := BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr x.signedDiscr
  let dxy := BrauerGroup.quaternionClassOnSquareClasses x.signedDiscr y.signedDiscr
  have hdxx : dxx * dxx = 1 := by
    rw [← pow_two]; exact BrauerGroup.quaternionClassOnSquareClasses_sq _ _
  have hdxy : dxy * dxy = 1 := by
    rw [← pow_two]; exact BrauerGroup.quaternionClassOnSquareClasses_sq _ _
  calc cliffordInvariant (x + y)
      = (cliffordInvariant (x + y) * dxx * dxy) * (dxx * dxy) := by
          calc cliffordInvariant (x + y)
              = cliffordInvariant (x + y) * (dxx * dxx) * (dxy * dxy) := by
                  rw [hdxx, hdxy, mul_one, mul_one]
            _ = (cliffordInvariant (x + y) * dxx * dxy) * (dxx * dxy) := by ac_rfl
    _ = (cliffordInvariant x * cliffordInvariant y * dxx) * (dxx * dxy) := by rw [h3]
    _ = cliffordInvariant x * cliffordInvariant y * dxy * (dxx * dxx) := by ac_rfl
    _ = cliffordInvariant x * cliffordInvariant y * dxy := by rw [hdxx, mul_one]

/-- The Clifford invariant of the two-fold Pfister presentation `⟨1, -a, -b, ab⟩` is `[(a, b)]`.
-/
theorem cliffordInvariant_mk_pfisterTwo (a b : Kˣ) :
    cliffordInvariant (Quotient.mk (regularFormSetoid K) ⟨4, ![1, -a, -b, a * b]⟩) =
      BrauerGroup.quaternionClass a b := by
  rw [← pfisterFormClass_two, cliffordInvariant_pfisterFormClass_two]

end PaperLib.RegularFormClass
end CliffordFormulas

/-! ### 4. Non-square persistence and 10-dimensional anisotropic forms -/

section RankTenAnisotropic

namespace PaperLib.RatFunc

/-- An element `c : K` is a square in `RatFunc K` if and only if it is a square in `K`. -/
@[simp, grind =]
theorem isSquare_C_iff {K : Type*} [Field K] (c : K) :
    IsSquare (_root_.RatFunc.C c) ↔ IsSquare c := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨_root_.RatFunc.C s, by rw [← map_mul, hs]⟩⟩
  induction r using _root_.RatFunc.induction_on with | f p q hq =>
  by_cases hp : p = 0
  · rw [hp, map_zero, zero_div, mul_zero] at hr
    have hc : c = 0 := _root_.RatFunc.C_injective (hr.trans (map_zero _).symm)
    exact ⟨0, by simp [hc]⟩
  · by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · have hq_rat : algebraMap K[X] (_root_.RatFunc K) q ≠ 0 :=
        _root_.RatFunc.algebraMap_ne_zero hq
      have hpoly_rat : algebraMap K[X] (_root_.RatFunc K) (Polynomial.C c * q ^ 2) =
          algebraMap K[X] (_root_.RatFunc K) (p ^ 2) := by
        rw [map_mul, _root_.RatFunc.algebraMap_C, map_pow, map_pow, hr]
        field_simp [hq_rat]
      have hpoly : Polynomial.C c * q ^ 2 = p ^ 2 :=
        _root_.RatFunc.algebraMap_injective K hpoly_rat
      have hlead := congrArg Polynomial.leadingCoeff hpoly
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow,
        Polynomial.leadingCoeff_pow] at hlead
      have hq_lead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      refine ⟨p.leadingCoeff / q.leadingCoeff, ?_⟩
      calc c = (c * q.leadingCoeff ^ 2) / q.leadingCoeff ^ 2 := by field_simp [hq_lead]
        _ = p.leadingCoeff ^ 2 / q.leadingCoeff ^ 2 := by rw [hlead]
        _ = (p.leadingCoeff / q.leadingCoeff) * (p.leadingCoeff / q.leadingCoeff) := by ring

/-- An element `c : K` is a square via `algebraMap K (RatFunc K)` if and only if it is a
square in `K`. -/
theorem isSquare_algebraMap_iff {K : Type*} [Field K] (c : K) :
    IsSquare (algebraMap K (_root_.RatFunc K) c) ↔ IsSquare c := by
  rw [_root_.RatFunc.algebraMap_eq_C, isSquare_C_iff]

/-- Non-squares in `K` remain non-squares in `RatFunc K`. -/
theorem not_isSquare_of_not_isSquare {K : Type*} [Field K] {c : K} (hc : ¬ IsSquare c) :
    ¬ IsSquare (algebraMap K (_root_.RatFunc K) c) := by
  rw [isSquare_algebraMap_iff]
  exact hc

end PaperLib.RatFunc

namespace PaperLib.RegularFormClass
open TauCeti.RegularFormClass
universe u
variable {K : Type u} [Field K] [Invertible (2 : K)]

private theorem anisotropic_one_add_mkRankOne_neg_X_mul_baseChange
    {L₀ : Type u} [Field L₀] [Invertible (2 : L₀)] [Invertible (2 : RatFunc L₀)]
    {x : RegularFormClass L₀} (hx : x.Anisotropic) :
    ((1 + mkRankOne (-(Units.mk0 (RatFunc.X : RatFunc L₀) RatFunc.X_ne_zero))) *
      x.baseChange (RatFunc L₀)).Anisotropic := by
  let tX : (RatFunc L₀)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hneg : mkRankOne (-tX) =
      mkRankOne tX * (mkRankOne (-1 : L₀ˣ)).baseChange (RatFunc L₀) := by
    rw [baseChange_mkRankOne, mkRankOne_mul]
    congr 1; ext; simp [tX]
  rw [add_mul, one_mul, hneg, mul_assoc, ← baseChange_mul]
  exact anisotropic_baseChange_add_mkRankOne_X_mul hx ((anisotropic_mkRankOne_mul_iff _ _).mpr hx)

private theorem pfisterFormClass_one_X_anisotropic (L₀ : Type u) [Field L₀] [Invertible (2 : L₀)]
    [Invertible (2 : RatFunc L₀)] :
    (pfisterFormClass ![Units.mk0 (RatFunc.X : RatFunc L₀) RatFunc.X_ne_zero]).Anisotropic := by
  let tX : (RatFunc L₀)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hpf : pfisterFormClass ![tX] =
      (1 + mkRankOne (-tX)) * (1 : RegularFormClass L₀).baseChange (RatFunc L₀) := by
    rw [pfisterFormClass_one, baseChange_one, mul_one, ← mkRankOne_one, mkRankOne_def,
      mkRankOne_def, mk_add_mk, RegularFormPresentation.append_def]
    refine congrArg (Quotient.mk (regularFormSetoid (RatFunc L₀)))
      (RegularFormPresentation.ext rfl fun i ↦ ?_)
    fin_cases i <;> rfl
  rw [hpf]
  exact anisotropic_one_add_mkRankOne_neg_X_mul_baseChange
    (anisotropic_of_rank_le_one (by simp))

private theorem pfisterFormClass_append_X_anisotropic {L₀ : Type u} [Field L₀]
    [Invertible (2 : L₀)] [Invertible (2 : RatFunc L₀)]
    {a : L₀ˣ} (ha : (pfisterFormClass ![a]).Anisotropic) :
    (pfisterFormClass ![Units.map (algebraMap L₀ (RatFunc L₀)).toMonoidHom a,
      Units.mk0 (RatFunc.X : RatFunc L₀) RatFunc.X_ne_zero]).Anisotropic := by
  let L := RatFunc L₀
  let tX : Lˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let a' : Lˣ := Units.map (algebraMap L₀ L).toMonoidHom a
  have hswap : ![tX, a'] ∘ Equiv.swap 0 1 = ![a', tX] := by
    funext i; fin_cases i <;> rfl
  have hpf : pfisterFormClass ![a', tX] =
      (1 + mkRankOne (-tX)) * (pfisterFormClass ![a]).baseChange L := by
    rw [← hswap, pfisterFormClass_comp_equiv, ← Fin.cons_self_tail ![tX, a'],
      pfisterFormClass_cons]
    have htail : Fin.tail ![tX, a'] = ![a'] := by funext i; fin_cases i; rfl
    rw [htail, Matrix.cons_val_zero, mkRankOne_def, baseChange_pfisterFormClass]
    congr 2; funext i; fin_cases i; rfl
  rw [hpf]
  exact anisotropic_one_add_mkRankOne_neg_X_mul_baseChange ha

private theorem anisotropic_mk_neg_neg_mul_of_quaternionClass_ne_one {a b : Kˣ}
    (hq : BrauerGroup.quaternionClass a b ≠ 1) :
    Anisotropic (Quotient.mk (regularFormSetoid K) ⟨3, ![-a, -b, a * b]⟩ :
      RegularFormClass K) := by
  rw [anisotropic_mk]
  intro v hv
  have hnot := (BrauerGroup.quaternionClass_eq_one_iff_not_anisotropic_weightedSumSquares a b).not
  have hnot' := hnot.mp hq
  push Not at hnot'
  rw [presentedForm_apply, Fin.sum_univ_three] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_neg,
    Units.val_mul] at hv
  have hzero : weightedSumSquares K ![1, -(a : K), -(b : K)]
      ![(a : K) * b * v 2, b * v 1, a * v 0] = 0 := by
    rw [weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
      one_mul]
    linear_combination (a : K) * b * hv
  have hvec := hnot' ![((a : K) * b * v 2), (b : K) * v 1, (a : K) * v 0] hzero
  have hv0 : v 0 = 0 := by
    have h2 := congrFun hvec 2
    simpa [a.ne_zero] using h2
  have hv1 : v 1 = 0 := by
    have h1 := congrFun hvec 1
    simpa [b.ne_zero] using h1
  have hv2 : v 2 = 0 := by
    have h0 := congrFun hvec 0
    simpa [a.ne_zero, b.ne_zero] using h0
  funext i; fin_cases i <;> simp [hv0, hv1, hv2]

private theorem signedDiscr_pfisterFormClass_one (t : Kˣ) :
    signedDiscr (pfisterFormClass ![t]) = squareClass t := by
  rw [pfisterFormClass_one, signedDiscr_mk, Nat.choose_self, one_nsmul, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, ← squareClass_mul]
  congr 1; simp

private theorem signedDiscr_pfisterFormClass_two (a b : Kˣ) :
    signedDiscr (pfisterFormClass ![a, b]) = 0 := by
  rw [signedDiscr_eq_sign_add_discr, rank_pfisterFormClass,
    discr_pfisterFormClass _ (by decide), add_zero]
  have h6 : (2 ^ 2).choose 2 = 2 * 3 := by decide
  rw [h6, mul_nsmul', ZModModule.char_nsmul_eq_zero 2]

private theorem signedDiscr_pfisterFormClass_three (a b c : Kˣ) :
    signedDiscr (pfisterFormClass ![a, b, c]) = 0 := by
  rw [signedDiscr_eq_sign_add_discr, rank_pfisterFormClass,
    discr_pfisterFormClass _ (by decide), add_zero]
  have h28 : (2 ^ 3).choose 2 = 2 * 14 := by decide
  rw [h28, mul_nsmul', ZModModule.char_nsmul_eq_zero 2]

/-- **10-dimensional anisotropic form realizing a nontrivial quaternion symbol**: for any
`a b : Kˣ` with `[(a, b)] ≠ 1` in `BrauerGroup K`, over a `3`-step rational extension `L / K`
there exists an anisotropic `10`-dimensional form `q` with `q.signedDiscr = 0` and
`q.cliffordInvariant = BrauerGroup.baseChange K L (BrauerGroup.quaternionClass a b)`. -/
theorem exists_anisotropic_rank_ten_cliffordInvariant_quaternion {a b : Kˣ}
    (hq : BrauerGroup.quaternionClass a b ≠ 1) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Invertible (2 : L))
      (q : RegularFormClass L),
      q.Anisotropic ∧ q.rank = 10 ∧ q.signedDiscr = 0 ∧
        q.cliffordInvariant = BrauerGroup.baseChange K L (BrauerGroup.quaternionClass a b) := by
  let q₀ : RegularFormClass K := Quotient.mk (regularFormSetoid K) ⟨3, ![-a, -b, a * b]⟩
  have hq₀_ani : q₀.Anisotropic := anisotropic_mk_neg_neg_mul_of_quaternionClass_ne_one hq
  have hq₀_rank : q₀.rank = 3 := by simp [q₀]
  -- Step 1: `K₁ = RatFunc K`, `t₁ = X`
  let K₁ : Type u := RatFunc K
  let _ : Invertible (2 : K₁) := ratFuncInvertibleTwo K
  let t₁ : K₁ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let q₁ : RegularFormClass K₁ := q₀.baseChange K₁ + mkRankOne t₁ * (1 : RegularFormClass K₁)
  have hq₁_ani : q₁.Anisotropic := by
    dsimp [q₁]
    rw [← baseChange_one (K := K) (L := K₁)]
    exact anisotropic_baseChange_add_mkRankOne_X_mul hq₀_ani
      (anisotropic_of_rank_le_one (by simp))
  have hq₁_rank : q₁.rank = 4 := by simp [q₁, hq₀_rank]
  have hq₁_signed : q₁.signedDiscr = squareClass t₁ := by
    have hq₀_discr : q₀.discr = 0 := by
      rw [discr_mk, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_mul, mul_neg, neg_neg, squareClass_eq_zero_iff]
      exact ⟨a * b, by simp [mul_assoc, mul_left_comm]⟩
    rw [signedDiscr_eq_sign_add_discr, hq₁_rank, show (4 : ℕ).choose 2 = 2 * 3 by decide,
      mul_nsmul', ZModModule.char_nsmul_eq_zero 2, zero_add, discr_add, discr_baseChange,
      hq₀_discr, map_zero, zero_add, mul_one, mkRankOne_def, discr_mk, Fin.prod_univ_one]
  let a₁ : K₁ˣ := Units.map (algebraMap K K₁).toMonoidHom a
  let b₁ : K₁ˣ := Units.map (algebraMap K K₁).toMonoidHom b
  have hq₁_cliff : q₁.cliffordInvariant =
      BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass (-1) t₁ := by
    have hq₁_mk : q₁ = Quotient.mk (regularFormSetoid K₁) ⟨4, ![-a₁, -b₁, a₁ * b₁, t₁]⟩ := by
      dsimp [q₁, q₀]
      rw [baseChange_mk, RegularFormPresentation.baseChange_def, mul_one, mkRankOne_def,
        mk_add_mk, RegularFormPresentation.append_def]
      refine congrArg (Quotient.mk (regularFormSetoid K₁))
        (RegularFormPresentation.ext rfl fun i ↦ ?_)
      fin_cases i
      · exact Units.ext (by simp [Fin.append, Fin.addCases, a₁])
      · exact Units.ext (by simp [Fin.append, Fin.addCases, b₁])
      · dsimp
        rw [show (2 : Fin (3 + 1)) = Fin.castAdd 1 2 from rfl, Fin.append_left]
        exact Units.ext (by simp [a₁, b₁])
      · rfl
    rw [hq₁_mk, cliffordInvariant_mk_quaternary]
    have hl : -(-a₁ * -b₁) * (a₁ * b₁) = -(a₁ * b₁) ^ 2 := by
      ext; simp [pow_two]
    have hr : -(-a₁ * -b₁) * t₁ = (-1) * t₁ * (a₁ * b₁) := by
      ext; simp; ring
    have hswap : BrauerGroup.quaternionClass (-(a₁ * b₁) ^ 2) ((-1) * t₁ * (a₁ * b₁)) =
        BrauerGroup.quaternionClass (-1) ((-1) * t₁ * (a₁ * b₁)) := by
      rw [show -(a₁ * b₁) ^ 2 = (-1) * (a₁ * b₁) ^ 2 by ext; simp [pow_two],
        BrauerGroup.quaternionClass_mul_sq_left]
    rw [hl, hr, hswap]
    have hna₁ : -a₁ = (-1) * a₁ := (neg_one_mul a₁).symm
    have hnb₁ : -b₁ = (-1) * b₁ := (neg_one_mul b₁).symm
    rw [hna₁, hnb₁]
    simp only [BrauerGroup.quaternionClass_mul, BrauerGroup.quaternionClass_mul_left,
      BrauerGroup.quaternionClass_comm _ (-1)]
    have hc_11 := BrauerGroup.quaternionClass_sq (-1 : K₁ˣ) (-1)
    have hc_1a := BrauerGroup.quaternionClass_sq (-1 : K₁ˣ) a₁
    have hc_1b := BrauerGroup.quaternionClass_sq (-1 : K₁ˣ) b₁
    calc (BrauerGroup.quaternionClass (-1) (-1) * BrauerGroup.quaternionClass (-1) a₁ *
            (BrauerGroup.quaternionClass (-1) b₁ * BrauerGroup.quaternionClass a₁ b₁)) *
          (BrauerGroup.quaternionClass (-1) (-1) * BrauerGroup.quaternionClass (-1) t₁ *
            (BrauerGroup.quaternionClass (-1) a₁ * BrauerGroup.quaternionClass (-1) b₁))
        = BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass (-1) t₁ *
            (BrauerGroup.quaternionClass (-1) (-1) ^ 2 *
              BrauerGroup.quaternionClass (-1) a₁ ^ 2 *
              BrauerGroup.quaternionClass (-1) b₁ ^ 2) := by
            simp only [pow_two]; ac_rfl
      _ = BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass (-1) t₁ := by
            rw [hc_11, hc_1a, hc_1b]; simp
  have hp₁_ani : (pfisterFormClass ![t₁]).Anisotropic := pfisterFormClass_one_X_anisotropic K
  -- Step 2: `K₂ = RatFunc K₁`, `t₂ = X`
  let K₂ : Type u := RatFunc K₁
  let _ : Algebra K K₂ := ratFuncTowerAlgebra K K₁
  let _ : IsScalarTower K K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Invertible (2 : K₂) := ratFuncInvertibleTwo K₁
  let t₂ : K₂ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let t₁' : K₂ˣ := Units.map (algebraMap K₁ K₂).toMonoidHom t₁
  let a₂ : K₂ˣ := Units.map (algebraMap K₁ K₂).toMonoidHom a₁
  let b₂ : K₂ˣ := Units.map (algebraMap K₁ K₂).toMonoidHom b₁
  let q₂ : RegularFormClass K₂ :=
    q₁.baseChange K₂ + mkRankOne t₂ * (pfisterFormClass ![t₁]).baseChange K₂
  have hq₂_ani : q₂.Anisotropic := anisotropic_baseChange_add_mkRankOne_X_mul hq₁_ani hp₁_ani
  have hq₂_rank : q₂.rank = 6 := by simp [q₂, hq₁_rank]
  have hpf₁'_eq : (pfisterFormClass ![t₁]).baseChange K₂ = pfisterFormClass ![t₁'] := by
    rw [baseChange_pfisterFormClass]; congr 1; funext i; fin_cases i; rfl
  have hpf₁_signed : (mkRankOne t₂ * pfisterFormClass ![t₁']).signedDiscr = squareClass t₁' := by
    rw [mkRankOne_def, signedDiscr_mk_rankOne_mul_of_even t₂ (by simp),
      signedDiscr_pfisterFormClass_one]
  have hq₂_signed : q₂.signedDiscr = 0 := by
    rw [show q₂ = q₁.baseChange K₂ + mkRankOne t₂ * pfisterFormClass ![t₁'] by rw [← hpf₁'_eq],
      signedDiscr_add, rank_baseChange, hq₁_rank, rank_mul, rank_mkRankOne, rank_pfisterFormClass,
      one_mul, show 4 * 2 ^ 1 = 2 * 4 by decide, mul_nsmul', ZModModule.char_nsmul_eq_zero 2,
      zero_add, signedDiscr_baseChange, hq₁_signed, hpf₁_signed, RingHom.squareClassMap_apply,
      ← two_nsmul, ZModModule.char_nsmul_eq_zero 2]
  have hq₂_cliff : q₂.cliffordInvariant =
      BrauerGroup.quaternionClass a₂ b₂ * BrauerGroup.quaternionClass t₁' t₂ := by
    rw [show q₂ = q₁.baseChange K₂ + mkRankOne t₂ * pfisterFormClass ![t₁'] by rw [← hpf₁'_eq],
      cliffordInvariant_add_of_even (by rw [rank_baseChange, hq₁_rank]; decide) (by simp),
      cliffordInvariant_baseChange, hq₁_cliff, map_mul, BrauerGroup.baseChange_quaternionClass,
      BrauerGroup.baseChange_quaternionClass, cliffordInvariant_mkRankOne_mul_of_even t₂ (by simp),
      signedDiscr_pfisterFormClass_one, signedDiscr_baseChange, hq₁_signed,
      RingHom.squareClassMap_apply, hpf₁_signed,
      BrauerGroup.quaternionClassOnSquareClasses_squareClass,
      BrauerGroup.quaternionClassOnSquareClasses_squareClass, pfisterFormClass_one,
      cliffordInvariant_mk_binary, BrauerGroup.quaternionClass_one_left, one_mul,
      BrauerGroup.quaternionClass_comm t₂ t₁']
    have hself : BrauerGroup.quaternionClass t₁' t₁' = BrauerGroup.quaternionClass (-1) t₁' := by
      rw [BrauerGroup.quaternionClass_self, BrauerGroup.quaternionClass_comm]
    have hneg1 : Units.map (algebraMap K₁ K₂).toMonoidHom (-1 : K₁ˣ) = (-1 : K₂ˣ) := by
      ext; simp
    rw [hneg1, hself]
    have hsq := BrauerGroup.quaternionClass_sq (-1 : K₂ˣ) t₁'
    calc (BrauerGroup.quaternionClass a₂ b₂ * BrauerGroup.quaternionClass (-1) t₁') *
            BrauerGroup.quaternionClass t₁' t₂ * BrauerGroup.quaternionClass (-1) t₁'
        = BrauerGroup.quaternionClass a₂ b₂ * BrauerGroup.quaternionClass t₁' t₂ *
            BrauerGroup.quaternionClass (-1) t₁' ^ 2 := by simp only [pow_two]; ac_rfl
      _ = BrauerGroup.quaternionClass a₂ b₂ * BrauerGroup.quaternionClass t₁' t₂ := by
          rw [hsq, mul_one]
  have hp₂_ani : (pfisterFormClass ![t₁', t₂]).Anisotropic :=
    pfisterFormClass_append_X_anisotropic hp₁_ani
  -- Step 3: `K₃ = RatFunc K₂`, `t₃ = X`
  let K₃ : Type u := RatFunc K₂
  let _ : Algebra K K₃ := ratFuncTowerAlgebra K K₂
  let _ : IsScalarTower K K₂ K₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K₁ K₃ := ratFuncTowerAlgebra K₁ K₂
  let _ : IsScalarTower K₁ K₂ K₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Invertible (2 : K₃) := ratFuncInvertibleTwo K₂
  let t₃ : K₃ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let t₁'' : K₃ˣ := Units.map (algebraMap K₂ K₃).toMonoidHom t₁'
  let t₂' : K₃ˣ := Units.map (algebraMap K₂ K₃).toMonoidHom t₂
  let a₃ : K₃ˣ := Units.map (algebraMap K₂ K₃).toMonoidHom a₂
  let b₃ : K₃ˣ := Units.map (algebraMap K₂ K₃).toMonoidHom b₂
  let q : RegularFormClass K₃ :=
    q₂.baseChange K₃ + mkRankOne t₃ * (pfisterFormClass ![t₁', t₂]).baseChange K₃
  have hpf₂'_eq : (pfisterFormClass ![t₁', t₂]).baseChange K₃ = pfisterFormClass ![t₁'', t₂'] := by
    rw [baseChange_pfisterFormClass]; congr 1; funext i; fin_cases i <;> rfl
  refine ⟨K₃, inferInstance, inferInstance, inferInstance, q, ?_, ?_, ?_, ?_⟩
  · exact anisotropic_baseChange_add_mkRankOne_X_mul hq₂_ani hp₂_ani
  · simp [q, hq₂_rank]
  · rw [show q = q₂.baseChange K₃ + mkRankOne t₃ * pfisterFormClass ![t₁'', t₂'] by
      rw [← hpf₂'_eq], signedDiscr_add, rank_baseChange, hq₂_rank, rank_mul, rank_mkRankOne,
      rank_pfisterFormClass, one_mul, show 6 * 2 ^ 2 = 2 * 12 by decide, mul_nsmul',
      ZModModule.char_nsmul_eq_zero 2, zero_add, signedDiscr_baseChange, hq₂_signed, map_zero,
      zero_add, mkRankOne_def,
      signedDiscr_mk_rankOne_mul_of_even t₃ (by rw [rank_pfisterFormClass]; decide),
      signedDiscr_pfisterFormClass_two]
  · rw [show q = q₂.baseChange K₃ + mkRankOne t₃ * pfisterFormClass ![t₁'', t₂'] by
      rw [← hpf₂'_eq],
      cliffordInvariant_add_of_signedDiscr_eq_zero (by rw [rank_baseChange, hq₂_rank]; decide)
        (by simp [hq₂_signed]), cliffordInvariant_baseChange, hq₂_cliff, map_mul,
      BrauerGroup.baseChange_quaternionClass, BrauerGroup.baseChange_quaternionClass,
      mkRankOne_def, cliffordInvariant_mk_rankOne_mul_pfisterFormClass_two, mul_assoc,
      ← pow_two, BrauerGroup.quaternionClass_sq, mul_one, BrauerGroup.baseChange_quaternionClass]
    exact congrArg₂ BrauerGroup.quaternionClass (Units.ext rfl) (Units.ext rfl)

/-- **10-dimensional anisotropic form realizing a prescribed nontrivial signed discriminant and
quaternion invariant**: for any `a δ : Kˣ` with `¬ IsSquare (δ : K)`, over a `4`-step rational
extension `L / K` there exists an anisotropic `10`-dimensional form `q` with
`q.signedDiscr = squareClass δ_L`, `q.cliffordInvariant = [(a_L, δ_L)]`, and
`¬ IsSquare (algebraMap K L (δ : K))`. -/
theorem exists_anisotropic_rank_ten_cliffordInvariant_signedDiscr {a δ : Kˣ}
    (hδ : ¬ IsSquare (δ : K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Invertible (2 : L))
      (q : RegularFormClass L),
      q.Anisotropic ∧ q.rank = 10 ∧
        q.signedDiscr = squareClass (Units.map (algebraMap K L).toMonoidHom δ) ∧
        q.cliffordInvariant =
          BrauerGroup.quaternionClass (Units.map (algebraMap K L).toMonoidHom a)
            (Units.map (algebraMap K L).toMonoidHom δ) ∧
        ¬ IsSquare (algebraMap K L (δ : K)) := by
  let q₀ : RegularFormClass K := Quotient.mk (regularFormSetoid K) ⟨2, ![a, -(a * δ)]⟩
  have hq₀_ani : q₀.Anisotropic := by
    rw [anisotropic_mk]
    intro v hv
    rw [presentedForm_apply, Fin.sum_univ_two] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_mul] at hv
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 = 0 := by
        rw [hv1] at hv
        simp only [mul_zero, add_zero, mul_eq_zero, Units.ne_zero, false_or] at hv
        rcases hv with h0 | h0 <;> exact h0
      funext i; fin_cases i <;> simp [hv0, hv1]
    · exfalso
      apply hδ
      refine ⟨v 0 / v 1, ?_⟩
      have ha : (a : K) ≠ 0 := a.ne_zero
      have h_eq : (δ : K) * v 1 ^ 2 = v 0 ^ 2 := mul_left_cancel₀ ha (by linear_combination -hv)
      calc (δ : K) = ((δ : K) * v 1 ^ 2) / v 1 ^ 2 := by field_simp [hv1]
        _ = v 0 ^ 2 / v 1 ^ 2 := by rw [h_eq]
        _ = (v 0 / v 1) * (v 0 / v 1) := by ring
  have hq₀_rank : q₀.rank = 2 := by simp [q₀]
  have hq₀_signed : q₀.signedDiscr = squareClass δ := by
    rw [signedDiscr_mk, Nat.choose_self, one_nsmul, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← squareClass_mul]
    have hsq : (-1 : Kˣ) * (a * -(a * δ)) = δ * a ^ 2 := by ext; simp [pow_two]; ring
    rw [hsq, squareClass_mul, squareClass_pow, ZModModule.char_nsmul_eq_zero 2, add_zero]
  have hq₀_cliff : q₀.cliffordInvariant = BrauerGroup.quaternionClass a δ := by
    rw [cliffordInvariant_mk_binary, show -(a * δ) = (-a) * δ from (neg_mul a δ).symm,
      BrauerGroup.quaternionClass_mul, BrauerGroup.quaternionClass_neg_self, one_mul]
  let K₁ : Type u := RatFunc K
  let _ : Invertible (2 : K₁) := ratFuncInvertibleTwo K
  let t₁ : K₁ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hp₁_ani : (pfisterFormClass ![t₁]).Anisotropic := pfisterFormClass_one_X_anisotropic K
  let K₂ : Type u := RatFunc K₁
  let _ : Algebra K K₂ := ratFuncTowerAlgebra K K₁
  let _ : IsScalarTower K K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Invertible (2 : K₂) := ratFuncInvertibleTwo K₁
  let t₂ : K₂ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let t₁' : K₂ˣ := Units.map (algebraMap K₁ K₂).toMonoidHom t₁
  have hp₂_ani : (pfisterFormClass ![t₁', t₂]).Anisotropic :=
    pfisterFormClass_append_X_anisotropic hp₁_ani
  let K₃ : Type u := RatFunc K₂
  let _ : Algebra K K₃ := ratFuncTowerAlgebra K K₂
  let _ : IsScalarTower K K₂ K₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K₁ K₃ := ratFuncTowerAlgebra K₁ K₂
  let _ : IsScalarTower K₁ K₂ K₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Invertible (2 : K₃) := ratFuncInvertibleTwo K₂
  let t₃ : K₃ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let t₁'' : K₃ˣ := Units.map (algebraMap K₂ K₃).toMonoidHom t₁'
  let t₂' : K₃ˣ := Units.map (algebraMap K₂ K₃).toMonoidHom t₂
  let p₃ : RegularFormClass K₃ := pfisterFormClass ![t₁'', t₂', t₃]
  have hp₃_ani : p₃.Anisotropic := by
    have hpf3 : p₃ = (1 + mkRankOne (-t₃)) * (pfisterFormClass ![t₁', t₂]).baseChange K₃ := by
      let e : Fin 3 ≃ Fin 3 :=
        { toFun := ![1, 2, 0]
          invFun := ![2, 0, 1]
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      have hcomp : ![t₃, t₁'', t₂'] ∘ e = ![t₁'', t₂', t₃] := by
        funext i; fin_cases i <;> rfl
      rw [show p₃ = pfisterFormClass ![t₁'', t₂', t₃] from rfl, ← hcomp,
        pfisterFormClass_comp_equiv, ← Fin.cons_self_tail ![t₃, t₁'', t₂'], pfisterFormClass_cons]
      have htail : Fin.tail ![t₃, t₁'', t₂'] = ![t₁'', t₂'] := by
        funext i; fin_cases i <;> rfl
      have hbc : (pfisterFormClass ![t₁', t₂]).baseChange K₃ = pfisterFormClass ![t₁'', t₂'] := by
        rw [baseChange_pfisterFormClass]; congr 1; funext i; fin_cases i <;> rfl
      rw [htail, Matrix.cons_val_zero, mkRankOne_def, hbc]
    rw [hpf3]
    exact anisotropic_one_add_mkRankOne_neg_X_mul_baseChange hp₂_ani
  let K₄ : Type u := RatFunc K₃
  let _ : Algebra K K₄ := ratFuncTowerAlgebra K K₃
  let _ : IsScalarTower K K₃ K₄ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K₁ K₄ := ratFuncTowerAlgebra K₁ K₃
  let _ : IsScalarTower K₁ K₃ K₄ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K₂ K₄ := ratFuncTowerAlgebra K₂ K₃
  let _ : IsScalarTower K₂ K₃ K₄ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Invertible (2 : K₄) := ratFuncInvertibleTwo K₃
  let t₄ : K₄ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let t₁''' : K₄ˣ := Units.map (algebraMap K₃ K₄).toMonoidHom t₁''
  let t₂'' : K₄ˣ := Units.map (algebraMap K₃ K₄).toMonoidHom t₂'
  let t₃' : K₄ˣ := Units.map (algebraMap K₃ K₄).toMonoidHom t₃
  let q : RegularFormClass K₄ := q₀.baseChange K₄ + mkRankOne t₄ * p₃.baseChange K₄
  have hp₃_bc : p₃.baseChange K₄ = pfisterFormClass ![t₁''', t₂'', t₃'] := by
    dsimp [p₃]; rw [baseChange_pfisterFormClass]
    congr 1; funext i; fin_cases i <;> rfl
  have hq₀_K₃_ani : (q₀.baseChange K₃).Anisotropic := by
    have hq0_eq : q₀.baseChange K₃ = ((q₀.baseChange K₁).baseChange K₂).baseChange K₃ := by
      rw [baseChange_baseChange, baseChange_baseChange]
    rw [hq0_eq]
    exact (anisotropic_baseChange_ratFunc_iff _).mpr
      ((anisotropic_baseChange_ratFunc_iff _).mpr
        ((anisotropic_baseChange_ratFunc_iff _).mpr hq₀_ani))
  have hδ₁ : ¬ IsSquare (algebraMap K K₁ (δ : K)) :=
    PaperLib.RatFunc.not_isSquare_of_not_isSquare hδ
  have hδ₂ : ¬ IsSquare (algebraMap K K₂ (δ : K)) :=
    PaperLib.RatFunc.not_isSquare_of_not_isSquare hδ₁
  have hδ₃ : ¬ IsSquare (algebraMap K K₃ (δ : K)) :=
    PaperLib.RatFunc.not_isSquare_of_not_isSquare hδ₂
  have hδ₄ : ¬ IsSquare (algebraMap K K₄ (δ : K)) :=
    PaperLib.RatFunc.not_isSquare_of_not_isSquare hδ₃
  refine ⟨K₄, inferInstance, inferInstance, inferInstance, q, ?_, ?_, ?_, ?_, hδ₄⟩
  · have hq_eq : q = (q₀.baseChange K₃).baseChange K₄ + mkRankOne t₄ * p₃.baseChange K₄ := by
      dsimp [q]; rw [baseChange_baseChange]
    rw [hq_eq]
    exact anisotropic_baseChange_add_mkRankOne_X_mul hq₀_K₃_ani hp₃_ani
  · simp [q, hq₀_rank, p₃]
  · have h_p3_signed : (mkRankOne t₄ * pfisterFormClass ![t₁''', t₂'', t₃']).signedDiscr = 0 := by
      rw [mkRankOne_def,
        signedDiscr_mk_rankOne_mul_of_even t₄ (by rw [rank_pfisterFormClass]; decide),
        signedDiscr_pfisterFormClass_three]
    rw [show q = q₀.baseChange K₄ + mkRankOne t₄ * pfisterFormClass ![t₁''', t₂'', t₃'] by
      rw [← hp₃_bc], signedDiscr_add, rank_baseChange, hq₀_rank, rank_mul, rank_mkRankOne,
      rank_pfisterFormClass, one_mul, show 2 * 2 ^ 3 = 2 * 8 by decide, mul_nsmul',
      ZModModule.char_nsmul_eq_zero 2, zero_add, signedDiscr_baseChange, hq₀_signed,
      RingHom.squareClassMap_apply, h_p3_signed, add_zero]
  · have h_p3_signed : (mkRankOne t₄ * pfisterFormClass ![t₁''', t₂'', t₃']).signedDiscr = 0 := by
      rw [mkRankOne_def,
        signedDiscr_mk_rankOne_mul_of_even t₄ (by rw [rank_pfisterFormClass]; decide),
        signedDiscr_pfisterFormClass_three]
    rw [show q = q₀.baseChange K₄ + mkRankOne t₄ * pfisterFormClass ![t₁''', t₂'', t₃'] by
      rw [← hp₃_bc],
      cliffordInvariant_add_of_even (by simp [hq₀_rank])
        (by rw [rank_mul, rank_mkRankOne, rank_pfisterFormClass, one_mul]; decide),
      cliffordInvariant_baseChange, hq₀_cliff, BrauerGroup.baseChange_quaternionClass,
      mkRankOne_def, cliffordInvariant_mk_rankOne_mul_of_signedDiscr_eq_zero t₄
        (signedDiscr_pfisterFormClass_three _ _ _),
      cliffordInvariant_pfisterFormClass_three, mul_one, signedDiscr_baseChange, hq₀_signed,
      ← mkRankOne_def, h_p3_signed, BrauerGroup.quaternionClassOnSquareClasses_zero_right, mul_one]

end PaperLib.RegularFormClass
end RankTenAnisotropic

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses
namespace PaperLib.FieldTheory.QuadraticForm

/-- Positive `[Nontrivial]` witness for Lam IX Exercise 1: over `ℝ` and `RatFunc ℝ`, the
characteristic-free orthogonal sum `sq ⊥ X • sq` is anisotropic. -/
theorem quadraticForm_sq_prod_X_smul_ratFunc_real_anisotropic :
    ((QuadraticForm.charFreeBaseChange (RatFunc ℝ) (QuadraticMap.sq (R := ℝ))).prod
      ((RatFunc.X : RatFunc ℝ) •
        QuadraticForm.charFreeBaseChange (RatFunc ℝ) (QuadraticMap.sq (R := ℝ)))).Anisotropic :=
  PaperLib.QuadraticForm.anisotropic_charFreeBaseChange_prod_X_smul
    (Q₁ := (QuadraticMap.sq (R := ℝ) : QuadraticForm ℝ ℝ))
    (Q₂ := (QuadraticMap.sq (R := ℝ) : QuadraticForm ℝ ℝ))
    (fun _ hx ↦ sq_eq_zero_iff.mp (by simpa [QuadraticMap.sq_apply] using hx))
    (fun _ hx ↦ sq_eq_zero_iff.mp (by simpa [QuadraticMap.sq_apply] using hx))

/-- Positive `[Nontrivial]` witness for `RegularFormClass`: over `RatFunc ℝ`, the class
`⟨1, X⟩` is anisotropic. -/
theorem regularFormClass_one_add_X_ratFunc_real_anisotropic :
    ((1 : RegularFormClass ℝ).baseChange (RatFunc ℝ) +
      RegularFormClass.mkRankOne (Units.mk0 (RatFunc.X : RatFunc ℝ) RatFunc.X_ne_zero) *
        (1 : RegularFormClass ℝ).baseChange (RatFunc ℝ)).Anisotropic :=
  PaperLib.RegularFormClass.anisotropic_baseChange_add_mkRankOne_X_mul
    (RegularFormClass.anisotropic_of_rank_le_one (x := (1 : RegularFormClass ℝ)) (by simp))
    (RegularFormClass.anisotropic_of_rank_le_one (x := (1 : RegularFormClass ℝ)) (by simp))

/-- The Hamilton quaternion class `[(-1, -1)]` is nontrivial in `BrauerGroup ℝ`. -/
theorem brauerGroup_quaternionClass_neg_one_real_ne_one :
    BrauerGroup.quaternionClass (-1 : ℝˣ) (-1 : ℝˣ) ≠ 1 := by
  intro h
  obtain ⟨x, y, hxy⟩ := (BrauerGroup.quaternionClass_eq_one_iff_exists_eq_sq_sub_mul_sq _ _).mp h
  have hnonneg : (0 : ℝ) ≤ x ^ 2 + y ^ 2 := by positivity
  simp only [Units.val_neg, Units.val_one] at hxy
  linarith

/-- Active positive witness for `exists_anisotropic_rank_ten_cliffordInvariant_quaternion` over
`ℝ` with `a = b = -1`. -/
theorem exists_anisotropic_rank_ten_cliffordInvariant_quaternion_real :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℝ L) (_ : Invertible (2 : L))
      (q : RegularFormClass L),
      q.Anisotropic ∧ q.rank = 10 ∧ q.signedDiscr = 0 ∧
        q.cliffordInvariant =
          BrauerGroup.baseChange ℝ L (BrauerGroup.quaternionClass (-1 : ℝˣ) (-1 : ℝˣ)) :=
  PaperLib.RegularFormClass.exists_anisotropic_rank_ten_cliffordInvariant_quaternion
    brauerGroup_quaternionClass_neg_one_real_ne_one

private theorem rat_two_not_isSquare : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨r, hr⟩
  have h1 : r ^ 2 = 2 := by linear_combination -hr
  have hnum : (r.num : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    have hq : (r : ℚ) = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hq2 : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at h1
      exact h1
    exact_mod_cast hq2
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    zify; simpa [sq_abs] using hnum
  have h2_dvd_num : 2 ∣ r.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨r.den ^ 2, hnat⟩
  have ⟨k, hk⟩ := h2_dvd_num
  have h2_dvd_den : 2 ∣ r.den := by
    have hden_sq : r.den ^ 2 = 2 * k ^ 2 := by rw [hk, mul_pow] at hnat; linarith
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden_sq⟩
  have h2_dvd_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2_dvd_num h2_dvd_den
  rw [r.reduced] at h2_dvd_gcd
  norm_num at h2_dvd_gcd

/-- Active positive witness for `exists_anisotropic_rank_ten_cliffordInvariant_signedDiscr` over
`ℚ` with `a = 1` and `δ = 2`. -/
theorem exists_anisotropic_rank_ten_cliffordInvariant_signedDiscr_rat :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : Invertible (2 : L))
      (q : RegularFormClass L),
      q.Anisotropic ∧ q.rank = 10 ∧
        q.signedDiscr =
          squareClass (Units.map (algebraMap ℚ L).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)) ∧
        q.cliffordInvariant =
          BrauerGroup.quaternionClass 1
            (Units.map (algebraMap ℚ L).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)) ∧
        ¬ IsSquare (algebraMap ℚ L (2 : ℚ)) := by
  simpa only [map_one, Units.val_mk0] using
    PaperLib.RegularFormClass.exists_anisotropic_rank_ten_cliffordInvariant_signedDiscr
      (a := (1 : ℚˣ)) (δ := Units.mk0 (2 : ℚ) two_ne_zero) rat_two_not_isSquare

/-- Sharpness witness at `n = 2`: over `ℂ`, the concrete `2`-dimensional form `1 + 1` has
rank `2` and trivial discriminant `0`, and is not anisotropic. -/
theorem regularFormClass_rank_two_discr_zero_not_anisotropic_complex :
    ∃ g : RegularFormClass ℂ, g.rank = 2 ∧ g.discr = 0 ∧ ¬ g.Anisotropic := by
  refine ⟨(1 : RegularFormClass ℂ) + 1, by simp, by simp, ?_⟩
  exact PaperLib.RegularFormClass.not_anisotropic_rank_two_discr_zero_algebra_complex
    (by simp) (by simp)

end PaperLib.FieldTheory.QuadraticForm
end Witnesses

