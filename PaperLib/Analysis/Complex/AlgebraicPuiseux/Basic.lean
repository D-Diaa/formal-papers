/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.RingTheory.LaurentSeries.Level.Basis
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.RingTheory.LaurentSeries.Puiseux.FiniteExtension
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Algebraic Puiseux expansions

This module develops algebraic Puiseux expansions over fields of characteristic zero, bridging
bivariate polynomial coordinate transformations, complete splitting in ramified Laurent/Puiseux
levels, pole-order bounds via integral closure of formal power series, function-field place
uniformization, and Galois degree bounds on Puiseux branch coefficients.

## Main declarations

* `PaperLib.Polynomial.shiftX`, `PaperLib.Polynomial.recipX`,
  `PaperLib.Polynomial.bivariateLift`: bivariate coordinate transformations on `R[X][Y]`
  (`X ↦ X + ξ`, reversal `X^m f(X⁻¹, Y)`, and ramified lift `X ↦ X ^ e` into `R⸨X⸩[X]`).
* `PaperLib.Polynomial.exists_roots_puiseuxLevel_factorial`: complete splitting of a
  `K(X)`-separable bivariate polynomial `f : K[X][Y]` of degree `d` into `d` distinct roots in
  level `d!`.
* `PaperLib.Polynomial.ord_ge_neg_mul_of_isRoot_bivariateLift`: pole-order bound
  `t ^ (m * e) * z ∈ K⟦X⟧` for any Laurent root `z` of `bivariateLift e f` when all `X`-degrees
  are bounded by `m`.
* `PaperLib.Polynomial.exists_roots_bivariateLift_recipX_factorial`: complete splitting and
  pole-order bound at `∞` via `recipX m f`.
* `PaperLib.Place.exists_algHom_laurentSeries_of_ord_pos`,
  `PaperLib.Place.exists_puiseuxExpansion_at_sub`,
  `PaperLib.Place.exists_puiseuxExpansion_at_infty`: bridge from rational places of algebraic
  function fields to Laurent/Puiseux expansions with `x - ξ ↦ u ^ e` (or `x⁻¹ ↦ u ^ e`) and
  `(u ^ (e * m)) * y_u ∈ K⟦X⟧`.
* `PaperLib.Polynomial.coeff_mem_algebraicClosure_of_isRoot_bivariateLift`,
  `PaperLib.Polynomial.finrank_adjoin_single_branch_coeffs_le`,
  `PaperLib.Polynomial.finrank_adjoin_all_branch_coeffs_le`,
  `PaperLib.Polynomial.puiseux_witness_sq_sub_X`,
  `PaperLib.Polynomial.puiseux_witness_X_mul_sub_one`:
  algebraicity, Galois degree bounds (`≤ n` per branch and `∣ n!` / `≤ n!` / `≤ n ^ n` for all
  branches jointly) for coefficients of Puiseux roots over a characteristic-zero base field, and
  concrete Puiseux witnesses (`Y ^ 2 - C X` and `C X * Y - 1`).

## References

* J. W. S. Cassels, *Local Fields* (1986).
* S. Lang, *Algebra* (3rd ed., 2002).
* F. Kirwan, *Complex Algebraic Curves* (1992), doi:10.1017/cbo9780511623929.
* J. Neukirch, *Algebraic Number Theory* (1999).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial.Bivariate RatFunc IntermediateField
open HahnSeries LaurentSeries

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Bivariate coordinate transformations -/

section ShiftX

variable {R : Type*} [CommSemiring R]

/-- Substitutes `X ↦ X + C ξ` into every `X`-polynomial coefficient of `f : R[X][Y]`. -/
@[expose] noncomputable def shiftX (ξ : R) (f : R[X][Y]) : R[X][Y] :=
  f.map (taylorAlgHom ξ).toRingHom

/-- Defining equation of `PaperLib.Polynomial.shiftX`. -/
theorem shiftX_def (ξ : R) (f : R[X][Y]) :
    shiftX ξ f = f.map (taylorAlgHom ξ).toRingHom := rfl

/-- `PaperLib.Polynomial.shiftX` as an `R`-algebra endomorphism of `R[X][Y]`. -/
@[expose] noncomputable def shiftXAlgHom (ξ : R) : R[X][Y] →ₐ[R] R[X][Y] :=
  mapAlgHom (taylorAlgHom ξ)

@[simp] theorem shiftXAlgHom_apply (ξ : R) (f : R[X][Y]) :
    shiftXAlgHom ξ f = shiftX ξ f := rfl
@[simp] theorem coeff_shiftX (ξ : R) (f : R[X][Y]) (j : ℕ) :
    (shiftX ξ f).coeff j = taylor ξ (f.coeff j) := by simp [shiftX_def]
@[simp] theorem shiftX_zero (f : R[X][Y]) : shiftX (0 : R) f = f := by ext j k; simp
@[simp] theorem shiftX_shiftX (ξ₁ ξ₂ : R) (f : R[X][Y]) :
    shiftX ξ₁ (shiftX ξ₂ f) = shiftX (ξ₁ + ξ₂) f := by ext j k; simp [taylor_taylor]
/-- Shifting by `ξ₁ + ξ₂` agrees with shifting successively by `ξ₂` and `ξ₁`. -/
theorem shiftX_add (ξ₁ ξ₂ : R) (f : R[X][Y]) :
    shiftX (ξ₁ + ξ₂) f = shiftX ξ₁ (shiftX ξ₂ f) := (shiftX_shiftX ξ₁ ξ₂ f).symm
@[simp] theorem shiftX_zero_poly (ξ : R) : shiftX ξ (0 : R[X][Y]) = 0 := (shiftXAlgHom ξ).map_zero
@[simp] theorem shiftX_one (ξ : R) : shiftX ξ (1 : R[X][Y]) = 1 := (shiftXAlgHom ξ).map_one
@[simp] theorem shiftX_add_poly (ξ : R) (f g : R[X][Y]) :
    shiftX ξ (f + g) = shiftX ξ f + shiftX ξ g := (shiftXAlgHom ξ).map_add f g
@[simp] theorem shiftX_mul (ξ : R) (f g : R[X][Y]) :
    shiftX ξ (f * g) = shiftX ξ f * shiftX ξ g := (shiftXAlgHom ξ).map_mul f g
@[simp] theorem shiftX_C (ξ : R) (p : R[X]) :
    shiftX ξ (C p) = C (taylor ξ p) := by simp [shiftX_def]
@[simp] theorem shiftX_X (ξ : R) : shiftX ξ (Y : R[X][Y]) = Y := by simp [shiftX_def]
/-- Shifting a constant bivariate polynomial leaves it unchanged. -/
theorem shiftX_CC (ξ r : R) : shiftX ξ (CC r) = CC r := by simp [CC]

@[simp] theorem shiftX_eq_zero_iff (ξ : R) {f : R[X][Y]} : shiftX ξ f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ shiftX_zero_poly ξ⟩
  ext j k
  have hj : (shiftX ξ f).coeff j = 0 := by rw [h, Polynomial.coeff_zero]
  rw [coeff_shiftX, taylor_eq_zero] at hj
  simp [hj]

@[simp] theorem natDegree_shiftX (ξ : R) (f : R[X][Y]) :
    (shiftX ξ f).natDegree = f.natDegree := by
  rw [shiftX_def, natDegree_map_eq_iff]
  by_cases hf : f = 0
  · simp [hf]
  · exact Or.inl (by simpa [taylor_eq_zero] using leadingCoeff_ne_zero.mpr hf)

/-- Each `Y`-coefficient of `shiftX ξ f` has the same `X`-degree as the corresponding coefficient
of `f`. -/
theorem natDegree_coeff_shiftX (ξ : R) (f : R[X][Y]) (j : ℕ) :
    ((shiftX ξ f).coeff j).natDegree = (f.coeff j).natDegree := by simp [natDegree_taylor]

/-- Evaluating `shiftX ξ f` at `(x, y)` in an `R`-algebra evaluates `f` at `(x + ξ, y)`. -/
theorem aevalAeval_shiftX {A : Type*} [CommSemiring A] [Algebra R A] (ξ : R) (x y : A)
    (f : R[X][Y]) :
    (shiftX ξ f).aevalAeval x y = f.aevalAeval (x + algebraMap R A ξ) y := by
  rw [aevalAeval_eq_eval₂, aevalAeval_eq_eval₂, shiftX_def, eval₂_map]
  congr 1; refine RingHom.ext fun p ↦ ?_
  change aeval x (taylor ξ p) = aeval (x + algebraMap R A ξ) p
  rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C]

/-- Evaluating `shiftX ξ f` at `(x, y) ∈ R × R` evaluates `f` at `(x + ξ, y)`. -/
theorem evalEval_shiftX (ξ x y : R) (f : R[X][Y]) :
    (shiftX ξ f).evalEval x y = f.evalEval (x + ξ) y := by
  have h := aevalAeval_shiftX (A := R) ξ x y f
  rw [← congrFun (coe_aevalAeval_eq_evalEval x y) (shiftX ξ f),
    ← congrFun (coe_aevalAeval_eq_evalEval (x + ξ) y) f]; simpa using h

end ShiftX

section ShiftXRing

variable {R : Type*} [CommRing R]

/-- `PaperLib.Polynomial.shiftX` as an `R`-algebra automorphism of `R[X][Y]`. -/
@[expose] noncomputable def shiftXEquiv (ξ : R) : R[X][Y] ≃ₐ[R] R[X][Y] :=
  mapAlgEquiv (taylorEquiv ξ)

@[simp] theorem shiftXEquiv_apply (ξ : R) (f : R[X][Y]) : shiftXEquiv ξ f = shiftX ξ f := rfl

@[simp] theorem shiftXEquiv_symm (ξ : R) : (shiftXEquiv ξ).symm = shiftXEquiv (-ξ) := by
  refine AlgEquiv.ext fun f ↦ ?_
  rw [AlgEquiv.symm_apply_eq, shiftXEquiv_apply, shiftXEquiv_apply, shiftX_shiftX,
    add_neg_cancel, shiftX_zero]

@[simp] theorem irreducible_shiftX_iff (ξ : R) (f : R[X][Y]) :
    Irreducible (shiftX ξ f) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (shiftXEquiv ξ).toMulEquiv

end ShiftXRing

section ShiftXField

variable {K : Type*} [Field K]

/-- Shifting `X ↦ X + ξ` preserves separability over `K(X)`. -/
theorem separable_map_shiftX_iff (ξ : K) (f : K[X][Y]) :
    Separable ((shiftX ξ f).map (algebraMap K[X] (RatFunc K))) ↔
      Separable (f.map (algebraMap K[X] (RatFunc K))) := by
  let τ : RatFunc K ≃ₐ[K] RatFunc K := IsFractionRing.algEquivOfAlgEquiv (taylorEquiv ξ)
  have hcomp : (algebraMap K[X] (RatFunc K)).comp (taylorAlgHom ξ).toRingHom =
      τ.toRingHom.comp (algebraMap K[X] (RatFunc K)) := by
    refine RingHom.ext fun p ↦ ?_
    change algebraMap K[X] (RatFunc K) (taylor ξ p) = τ (algebraMap K[X] (RatFunc K) p)
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]; rfl
  have hmap : (shiftX ξ f).map (algebraMap K[X] (RatFunc K)) =
      (f.map (algebraMap K[X] (RatFunc K))).map τ.toRingHom := by
    rw [shiftX_def, Polynomial.map_map, Polynomial.map_map, hcomp]
  rw [hmap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map⟩
  have hback := h.map (f := τ.symm.toRingHom)
  rw [Polynomial.map_map] at hback
  have hid : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id (RatFunc K) :=
    RingHom.ext fun x ↦ by simp
  rwa [hid, Polynomial.map_id] at hback

end ShiftXField

section RecipX

variable {R : Type*} [Semiring R]

/-- Reverses the `X`-coefficients of a bivariate polynomial `f : R[X][Y]` with respect to an
`X`-degree bound `m`, computing `X ^ m * f(X⁻¹, Y)` when every `Y`-coefficient of `f` has
`X`-degree at most `m`. -/
@[expose] noncomputable def recipX (m : ℕ) (f : R[X][Y]) : R[X][Y] :=
  ∑ j ∈ f.support, monomial j ((f.coeff j).reflect m)

/-- Defining equation of `PaperLib.Polynomial.recipX`. -/
theorem recipX_def (m : ℕ) (f : R[X][Y]) :
    recipX m f = ∑ j ∈ f.support, monomial j ((f.coeff j).reflect m) := rfl

@[simp] theorem coeff_recipX (m : ℕ) (f : R[X][Y]) (j : ℕ) :
    (recipX m f).coeff j = (f.coeff j).reflect m := by
  classical
  rw [recipX_def, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_monomial]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single j] <;> simp_all
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hj, reflect_zero]
    · intro b hb; have hbj : b ≠ j := fun h ↦ hj (h ▸ hb); simp [hbj]

/-- Explicit coefficient formula for `recipX m f` below the `X`-degree bound `m`. -/
theorem coeff_coeff_recipX_of_le (m : ℕ) (f : R[X][Y]) (j : ℕ) {k : ℕ} (hk : k ≤ m) :
    ((recipX m f).coeff j).coeff k = (f.coeff j).coeff (m - k) := by simp [revAt_le hk]

/-- Above `m`, the `X`-coefficients of `recipX m f` vanish whenever all `X`-degrees of `f` are
at most `m`. -/
theorem coeff_coeff_recipX_of_gt {m : ℕ} {f : R[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m)
    (j : ℕ) {k : ℕ} (hk : m < k) : ((recipX m f).coeff j).coeff k = 0 := by
  rw [coeff_recipX, coeff_reflect, revAt_eq_self_of_lt hk]
  exact coeff_eq_zero_of_natDegree_lt ((hm j).trans_lt hk)

@[simp] theorem recipX_zero (m : ℕ) : recipX m (0 : R[X][Y]) = 0 := by ext j k; simp
@[simp] theorem recipX_eq_zero_iff (m : ℕ) {f : R[X][Y]} : recipX m f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext j k; have hj : (recipX m f).coeff j = 0 := by rw [h, Polynomial.coeff_zero]
    rw [coeff_recipX, reflect_eq_zero_iff] at hj; simp [hj]
  · rintro rfl; exact recipX_zero m
@[simp] theorem recipX_add (m : ℕ) (f g : R[X][Y]) :
    recipX m (f + g) = recipX m f + recipX m g := by ext j k; simp
@[simp] theorem recipX_recipX (m : ℕ) (f : R[X][Y]) :
    recipX m (recipX m f) = f := by ext j k; simp
@[simp] theorem recipX_C (m : ℕ) (p : R[X]) :
    recipX m (C p) = C (p.reflect m) := by ext j; rcases j with _ | j <;> simp
@[simp] theorem recipX_monomial (m j : ℕ) (p : R[X]) :
    recipX m (monomial j p) = monomial j (p.reflect m) := by
  ext k; rw [coeff_recipX, coeff_monomial, coeff_monomial, Finsupp.single_apply,
    Finsupp.single_apply]; split_ifs <;> simp
@[simp] theorem natDegree_recipX (m : ℕ) (f : R[X][Y]) :
    (recipX m f).natDegree = f.natDegree := by
  refine natDegree_eq_of_degree_eq ?_
  have hsupp : (recipX m f).support = f.support := by ext j; simp [mem_support_iff]
  simp only [degree, hsupp]
@[simp] theorem degree_recipX (m : ℕ) (f : R[X][Y]) : (recipX m f).degree = f.degree := by
  have hsupp : (recipX m f).support = f.support := by ext j; simp [mem_support_iff]
  simp only [degree, hsupp]
/-- If every `Y`-coefficient of `f` has `X`-degree at most `m`, then so does `recipX m f`. -/
theorem natDegree_coeff_recipX_le {m : ℕ} {f : R[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m)
    (j : ℕ) : ((recipX m f).coeff j).natDegree ≤ m := by
  rw [coeff_recipX]; exact natDegree_reflect_le_of_natDegree_le (hm j)

/-- `recipX` is multiplicative with respect to added `X`-degree bounds. -/
theorem recipX_mul {m n : ℕ} {f g : R[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m)
    (hn : ∀ j, (g.coeff j).natDegree ≤ n) :
    recipX (m + n) (f * g) = recipX m f * recipX n g := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
  let rf : R[X] →+ R[X] :=
    { toFun := Polynomial.reflect (m + n), map_zero' := reflect_zero,
      map_add' := fun a b ↦ reflect_add a b (m + n) }
  rw [coeff_recipX, Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (map_sum rf (fun x : ℕ × ℕ ↦ f.coeff x.1 * g.coeff x.2)
    (Finset.HasAntidiagonal.antidiagonal j)).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  change (f.coeff x.1 * g.coeff x.2).reflect (m + n) =
    (recipX m f).coeff x.1 * (recipX n g).coeff x.2
  rw [reflect_mul _ _ (hm x.1) (hn x.2), coeff_recipX, coeff_recipX]

end RecipX

section RecipXEval

variable {R : Type*} [CommSemiring R]

/-- Evaluating `recipX m f` at `(⅟x, y)` and multiplying by `x ^ m` recovers `f(x, y)`, under the
`X`-degree bound `∀ j, (f.coeff j).natDegree ≤ m`. -/
theorem aevalAeval_recipX_mul_pow {A : Type*} [CommSemiring A] [Algebra R A] {m : ℕ}
    {f : R[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m) (x y : A) [Invertible x] :
    (recipX m f).aevalAeval (⅟x) y * x ^ m = f.aevalAeval x y := by
  rw [aevalAeval_eq_eval₂, aevalAeval_eq_eval₂, eval₂_eq_sum_range, eval₂_eq_sum_range,
    natDegree_recipX, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def]
  rw [coeff_recipX, mul_right_comm, eval₂_reflect_mul_pow' _ _ x (hm j)]

/-- Over a field `A`, evaluating `recipX m f` at `(x⁻¹, y)` and multiplying by `x ^ m` recovers
`f(x, y)` for any nonzero `x : A`. -/
theorem aevalAeval_recipX_inv_mul_pow {A : Type*} [Field A] [Algebra R A] {m : ℕ}
    {f : R[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m) {x : A} (hx : x ≠ 0) (y : A) :
    (recipX m f).aevalAeval x⁻¹ y * x ^ m = f.aevalAeval x y := by
  let _ := invertibleOfNonzero hx
  simpa only [invOf_eq_inv] using aevalAeval_recipX_mul_pow hm x y

/-- Over a field `A`, `(x⁻¹, y)` is a root of `recipX m f` iff `(x, y)` is a root of `f` for
any nonzero `x : A` and `∀ j, (f.coeff j).natDegree ≤ m`. -/
theorem aevalAeval_recipX_inv_eq_zero_iff {A : Type*} [Field A] [Algebra R A] {m : ℕ}
    {f : R[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m) {x : A} (hx : x ≠ 0) (y : A) :
    (recipX m f).aevalAeval x⁻¹ y = 0 ↔ f.aevalAeval x y = 0 := by
  rw [← aevalAeval_recipX_inv_mul_pow hm hx y, mul_eq_zero, or_iff_left]
  exact pow_ne_zero m hx

end RecipXEval

section RecipXField

variable {K : Type*} [Field K]

private noncomputable def ratFuncInvAlgEquiv : RatFunc K ≃ₐ[K] RatFunc K :=
  let hinv : Transcendental K (RatFunc.X : RatFunc K)⁻¹ :=
    fun h ↦ RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  let htop : K⟮(RatFunc.X : RatFunc K)⁻¹⟯ = ⊤ := by
    rw [TauCeti.IntermediateField.adjoin_simple_inv, RatFunc.adjoin_X]
  (RatFunc.algEquivOfTranscendental (RatFunc.X : RatFunc K)⁻¹ hinv).trans
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)

private theorem ratFuncInvAlgEquiv_algebraMap (p : K[X]) :
    ratFuncInvAlgEquiv (K := K) (algebraMap K[X] (RatFunc K) p) =
      p.eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ := by
  have hX : ratFuncInvAlgEquiv (K := K) (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc K)⁻¹ := by
    dsimp only [ratFuncInvAlgEquiv]; rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    exact RatFunc.algEquivOfTranscendental_X _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, eval₂_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, RatFunc.algebraMap_X, hX,
      eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RatFunc.algebraMap_eq_C]

/-- Reversal `recipX m` preserves separability over `K(X)` whenever all `X`-degrees of `f` are
bounded by `m`. -/
theorem separable_map_recipX_iff {m : ℕ} {f : K[X][Y]} (hm : ∀ j, (f.coeff j).natDegree ≤ m) :
    Separable ((recipX m f).map (algebraMap K[X] (RatFunc K))) ↔
      Separable (f.map (algebraMap K[X] (RatFunc K))) := by
  let τ : RatFunc K ≃ₐ[K] RatFunc K := ratFuncInvAlgEquiv (K := K)
  have hmap : (recipX m f).map (algebraMap K[X] (RatFunc K)) =
      C ((RatFunc.X : RatFunc K) ^ m) *
        (f.map (algebraMap K[X] (RatFunc K))).map τ.toRingHom := by
    ext j
    rw [coeff_map, coeff_recipX, coeff_C_mul, coeff_map, coeff_map]
    have hq : ((f.coeff j).reflect m).natDegree ≤ m := natDegree_reflect_le_of_natDegree_le (hm j)
    have hrel := eval₂_inv_reflect_mul_pow ((f.coeff j).reflect m) (algebraMap K (RatFunc K))
      RatFunc.X_ne_zero hq
    rw [reflect_reflect, ← ratFuncInvAlgEquiv_algebraMap] at hrel
    change algebraMap K[X] (RatFunc K) ((f.coeff j).reflect m) =
      (RatFunc.X : RatFunc K) ^ m * τ (algebraMap K[X] (RatFunc K) (f.coeff j))
    rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_def, ← hrel, mul_comm]
  rw [hmap]
  have hsep_C : Separable (C ((RatFunc.X : RatFunc K) ^ m) *
        (f.map (algebraMap K[X] (RatFunc K))).map τ.toRingHom) ↔
      Separable ((f.map (algebraMap K[X] (RatFunc K))).map τ.toRingHom) :=
    ⟨fun h ↦ h.of_mul_right,
      fun h ↦ h.unit_mul (isUnit_C.mpr (pow_ne_zero m RatFunc.X_ne_zero).isUnit)⟩
  rw [hsep_C]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map⟩
  have hback := h.map (f := τ.symm.toRingHom)
  rw [Polynomial.map_map] at hback
  have hid : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id (RatFunc K) :=
    RingHom.ext fun x ↦ by simp
  rwa [hid, Polynomial.map_id] at hback

end RecipXField

section BivariateLift

variable {R : Type*} [CommSemiring R]

/-- Lifts a bivariate polynomial `f : R[X][Y]` to `R⸨X⸩[X]` by substituting `X ↦ X ^ (e : ℕ)` in
the `X`-polynomial coefficients. -/
@[expose] noncomputable def bivariateLift (e : ℕ+) (f : R[X][Y]) : R⸨X⸩[X] :=
  f.map ((LaurentSeries.expand R e).toRingHom.comp (algebraMap R[X] R⸨X⸩))

/-- Defining equation of `PaperLib.Polynomial.bivariateLift`. -/
theorem bivariateLift_def (e : ℕ+) (f : R[X][Y]) :
    bivariateLift e f =
      f.map ((LaurentSeries.expand R e).toRingHom.comp (algebraMap R[X] R⸨X⸩)) := rfl

private theorem expand_algebraMap_eq_aeval (e : ℕ+) (p : R[X]) :
    LaurentSeries.expand R e (algebraMap R[X] R⸨X⸩ p) =
      aeval (single (e : ℤ) (1 : R)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp only [algebraMap_hahnSeries_apply, Polynomial.coe_C, Polynomial.coe_X,
      ← PowerSeries.algebraMap_eq, ← HahnSeries.algebraMap_apply', AlgHom.commutes,
      ofPowerSeries_X, expand_single, map_mul, map_pow, aeval_C, aeval_X,
      HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, mul_comm (n : ℤ) (e : ℤ)]

private theorem expand_algebraMap_injective (e : ℕ+) :
    Function.Injective ((LaurentSeries.expand R e).toRingHom.comp (algebraMap R[X] R⸨X⸩)) :=
  (LaurentSeries.expand_injective e).comp (algebraMap_hahnSeries_injective ℤ)

@[simp] theorem coeff_bivariateLift (e : ℕ+) (f : R[X][Y]) (j : ℕ) :
    (bivariateLift e f).coeff j = LaurentSeries.expand R e (algebraMap R[X] R⸨X⸩ (f.coeff j)) := by
  simp [bivariateLift_def]
@[simp] theorem bivariateLift_zero (e : ℕ+) :
    bivariateLift e (0 : R[X][Y]) = 0 := by simp [bivariateLift_def]
@[simp] theorem bivariateLift_one (e : ℕ+) :
    bivariateLift e (1 : R[X][Y]) = 1 := by simp [bivariateLift_def]
@[simp] theorem bivariateLift_add (e : ℕ+) (f g : R[X][Y]) :
    bivariateLift e (f + g) = bivariateLift e f + bivariateLift e g := by simp [bivariateLift_def]
@[simp] theorem bivariateLift_mul (e : ℕ+) (f g : R[X][Y]) :
    bivariateLift e (f * g) = bivariateLift e f * bivariateLift e g := by simp [bivariateLift_def]
@[simp] theorem bivariateLift_C (e : ℕ+) (p : R[X]) :
    bivariateLift e (C p) =
      C (LaurentSeries.expand R e (algebraMap R[X] R⸨X⸩ p)) := by simp [bivariateLift_def]
@[simp] theorem bivariateLift_X (e : ℕ+) :
    bivariateLift e (Y : R[X][Y]) = X := by simp [bivariateLift_def]
/-- Lifting a constant bivariate polynomial embeds the constant. -/
theorem bivariateLift_CC (e : ℕ+) (r : R) :
    bivariateLift e (CC r) = C (algebraMap R R⸨X⸩ r) := by
  rw [CC, bivariateLift_C, algebraMap_hahnSeries_apply, Polynomial.coe_C,
    ← PowerSeries.algebraMap_eq, ← HahnSeries.algebraMap_apply', AlgHom.commutes]
@[simp] theorem bivariateLift_eq_zero_iff (e : ℕ+) {f : R[X][Y]} : bivariateLift e f = 0 ↔ f = 0 :=
  ⟨fun h ↦ map_injective _ (expand_algebraMap_injective e) (by simpa [bivariateLift_def] using h),
    fun h ↦ by rw [h, bivariateLift_zero]⟩
@[simp] theorem natDegree_bivariateLift (e : ℕ+) (f : R[X][Y]) :
    (bivariateLift e f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (expand_algebraMap_injective e) f
@[simp] theorem degree_bivariateLift (e : ℕ+) (f : R[X][Y]) :
    (bivariateLift e f).degree = f.degree :=
  degree_map_eq_of_injective (expand_algebraMap_injective e) f
/-- The leading coefficient of `bivariateLift e f` is the ramified lift of `f.leadingCoeff`. -/
theorem leadingCoeff_bivariateLift (e : ℕ+) (f : R[X][Y]) :
    (bivariateLift e f).leadingCoeff =
      LaurentSeries.expand R e (algebraMap R[X] R⸨X⸩ f.leadingCoeff) := by
  rw [Polynomial.leadingCoeff, natDegree_bivariateLift,
    coeff_bivariateLift, Polynomial.leadingCoeff]
@[simp] theorem map_expand_bivariateLift (e d : ℕ+) (f : R[X][Y]) :
    (bivariateLift e f).map (LaurentSeries.expand R d) = bivariateLift (d * e) f := by
  rw [bivariateLift_def, bivariateLift_def, Polynomial.map_map]
  congr 1; exact RingHom.ext fun p ↦ LaurentSeries.expand_expand d e _
/-- Evaluating `bivariateLift e f` at `z : R⸨X⸩` agrees with `f.aevalAeval (X ^ e) z`. -/
theorem eval_bivariateLift_eq_aevalAeval (e : ℕ+) (f : R[X][Y]) (z : R⸨X⸩) :
    (bivariateLift e f).eval z = f.aevalAeval (single (e : ℤ) 1) z := by
  rw [bivariateLift_def, eval_map, aevalAeval_eq_eval₂]
  congr 1; exact RingHom.ext fun p ↦ expand_algebraMap_eq_aeval e p
/-- `z : R⸨X⸩` is a root of `bivariateLift e f` iff `(X ^ e, z)` is a zero of `f`. -/
theorem isRoot_bivariateLift_iff_aevalAeval_eq_zero (e : ℕ+) (f : R[X][Y]) (z : R⸨X⸩) :
    (bivariateLift e f).IsRoot z ↔ f.aevalAeval (single (e : ℤ) 1) z = 0 := by
  rw [IsRoot, eval_bivariateLift_eq_aevalAeval]

end BivariateLift

section BivariateLiftField

variable {K : Type*} [Field K]

/-- Pushing `bivariateLift e f` into `(puiseuxField K)[X]` along `levelEmbedding K e` equals
pushing `bivariateLift 1 f` along `algebraMap K⸨X⸩ (puiseuxField K)`. -/
theorem map_levelEmbedding_bivariateLift (e : ℕ+) (f : K[X][Y]) :
    (bivariateLift e f).map (TauCeti.puiseuxField.levelEmbedding K e).toRingHom =
      (bivariateLift 1 f).map (algebraMap K⸨X⸩ (TauCeti.puiseuxField K)) := by
  rw [bivariateLift_def, bivariateLift_def, Polynomial.map_map, Polynomial.map_map]
  congr 1; refine RingHom.ext fun p ↦ ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    LaurentSeries.expand_one, AlgHom.id_apply]
  have h1 := TauCeti.puiseuxField.levelEmbedding_expand (K := K) 1 e (algebraMap K[X] K⸨X⸩ p)
  rwa [one_mul] at h1

/-- If `f : K[X][Y]` is separable over `K(X)`, then `bivariateLift 1 f` is separable over
`K⸨X⸩`. -/
theorem separable_bivariateLift_one {f : K[X][Y]}
    (hsep : Separable (f.map (algebraMap K[X] (RatFunc K)))) :
    Separable (bivariateLift 1 f) := by
  have hcomp : bivariateLift 1 f =
      (f.map (algebraMap K[X] (RatFunc K))).map (algebraMap (RatFunc K) K⸨X⸩) := by
    rw [bivariateLift_def, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun p ↦ by simp [IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
  rw [hcomp]; exact hsep.map

/-- If `f : K[X][Y]` is separable over `K(X)`, then `bivariateLift e f` is separable over
`K⸨X⸩` for every `e : ℕ+`. -/
theorem separable_bivariateLift (e : ℕ+) {f : K[X][Y]}
    (hsep : Separable (f.map (algebraMap K[X] (RatFunc K)))) :
    Separable (bivariateLift e f) := by
  have hmap : bivariateLift e f = (bivariateLift 1 f).map (LaurentSeries.expand K e) := by
    rw [map_expand_bivariateLift, mul_one]
  rw [hmap]; exact (separable_bivariateLift_one hsep).map

end BivariateLiftField

/-! ### Pole-order bounds via integral closure -/

section PoleBound

variable {K : Type*} [Field K]

private noncomputable def bivariateLiftPowerSeries (e : ℕ+) (f : K[X][Y]) : K⟦X⟧[X] :=
  f.map ((PowerSeries.expand (e : ℕ) e.ne_zero).toRingHom.comp
    (Polynomial.coeToPowerSeries.ringHom (R := K)))

private theorem map_ofPowerSeries_bivariateLiftPowerSeries (e : ℕ+) (f : K[X][Y]) :
    (bivariateLiftPowerSeries e f).map (HahnSeries.ofPowerSeries ℤ K) = bivariateLift e f := by
  rw [bivariateLiftPowerSeries, bivariateLift_def, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p ↦ by
    simp [LaurentSeries.expand_coe, Polynomial.algebraMap_hahnSeries_apply]

/-- **Pole-order bound for Laurent roots of bivariate polynomials.** If `f : K[X][Y]` is nonzero
with all `X`-degrees bounded by `m`, and `z : K⸨X⸩` is a root of `bivariateLift e f`, then
`t ^ (m * e) * z` lies in the image of `K⟦X⟧`. -/
theorem ord_ge_neg_mul_of_isRoot_bivariateLift {e : ℕ+} {m : ℕ} {f : K[X][Y]} (hf : f ≠ 0)
    (hm : ∀ j, (f.coeff j).natDegree ≤ m) {z : K⸨X⸩} (hz : (bivariateLift e f).IsRoot z) :
    single ((m * e : ℕ) : ℤ) (1 : K) * z ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, by simp⟩
  let F : K⟦X⟧[X] := bivariateLiftPowerSeries e f
  have hFmap : F.map (algebraMap K⟦X⟧ K⸨X⸩) = bivariateLift e f :=
    map_ofPowerSeries_bivariateLiftPowerSeries e f
  have hFle : (algebraMap K⟦X⟧ K⸨X⸩) F.leadingCoeff = (bivariateLift e f).leadingCoeff := by
    rw [← leadingCoeff_map_of_injective HahnSeries.ofPowerSeries_injective F, hFmap]
  have hint : IsIntegral K⟦X⟧ ((bivariateLift e f).leadingCoeff * z) := by
    have haeval : aeval z F = 0 := by rw [aeval_def, eval₂_eq_eval_map, hFmap]; exact hz.eq_zero
    simpa [Algebra.smul_def, hFle] using _root_.isIntegral_leadingCoeff_smul F z haeval
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hL0 : (bivariateLift e f).leadingCoeff ≠ 0 := by
    rw [ne_eq, Polynomial.leadingCoeff_eq_zero, bivariateLift_eq_zero_iff]; exact hf
  have hLorder : (bivariateLift e f).leadingCoeff.order ≤ (m * e : ℕ) := by
    let k := f.leadingCoeff.natDegree; have hk : k ≤ m := hm f.natDegree
    have hcoeff : ((bivariateLift e f).leadingCoeff).coeff ((e : ℤ) * k) ≠ 0 := by
      rw [leadingCoeff_bivariateLift, LaurentSeries.coeff_expand_mul,
        algebraMap_hahnSeries_apply, ofPowerSeries_apply_coeff, Polynomial.coeff_coe]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
    calc (bivariateLift e f).leadingCoeff.order ≤ (e : ℤ) * k :=
          HahnSeries.order_le_of_coeff_ne_zero hcoeff
      _ ≤ (m * e : ℕ) := by push_cast; nlinarith [e.pos]
  have hzorder : -((m * e : ℕ) : ℤ) ≤ z.order := by
    have hmul0 : (bivariateLift e f).leadingCoeff * z ≠ 0 := mul_ne_zero hL0 hz0
    have hord_mul : ((bivariateLift e f).leadingCoeff * z).order =
        (bivariateLift e f).leadingCoeff.order + z.order := by
      apply WithTop.coe_inj.mp
      rw [HahnSeries.order_eq_orderTop_of_ne_zero hmul0, HahnSeries.orderTop_mul,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hL0,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hz0, WithTop.coe_add]
    have hord_nonneg : 0 ≤ ((bivariateLift e f).leadingCoeff * z).order := by
      rw [← hg, LaurentSeries.coe_algebraMap, PowerSeries.order_coe]; exact Int.natCast_nonneg _
    omega
  rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]; intro n _
  rw [HahnSeries.coeff_single_mul, one_mul]; exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- Additive pole-order bound for a nonzero Laurent root `z` of `bivariateLift e f`:
`-(m * e) ≤ z.order`. -/
theorem neg_mul_le_order_of_isRoot_bivariateLift {e : ℕ+} {m : ℕ} {f : K[X][Y]} (hf : f ≠ 0)
    (hm : ∀ j, (f.coeff j).natDegree ≤ m) {z : K⸨X⸩} (hz0 : z ≠ 0)
    (hz : (bivariateLift e f).IsRoot z) : -((m * e : ℕ) : ℤ) ≤ z.order := by
  obtain ⟨g, hg⟩ := ord_ge_neg_mul_of_isRoot_bivariateLift hf hm hz
  have hprod0 : single ((m * e : ℕ) : ℤ) (1 : K) * z ≠ 0 :=
    mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) hz0
  have hord : (single ((m * e : ℕ) : ℤ) (1 : K) * z).order = ((m * e : ℕ) : ℤ) + z.order := by
    apply WithTop.coe_inj.mp
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hprod0, HahnSeries.orderTop_mul,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero),
      ← HahnSeries.order_eq_orderTop_of_ne_zero hz0, HahnSeries.order_single one_ne_zero,
      WithTop.coe_add]
  have hnonneg : 0 ≤ (single ((m * e : ℕ) : ℤ) (1 : K) * z).order := by
    rw [← hg, PowerSeries.order_coe]; exact Int.natCast_nonneg _
  omega
/-- Valuation form of `ord_ge_neg_mul_of_isRoot_bivariateLift`: `Valued.v z ≤ exp (m * e)`. -/
theorem valuation_le_exp_mul_of_isRoot_bivariateLift {e : ℕ+} {m : ℕ} {f : K[X][Y]} (hf : f ≠ 0)
    (hm : ∀ j, (f.coeff j).natDegree ≤ m) {z : K⸨X⸩} (hz : (bivariateLift e f).IsRoot z) :
    Valued.v z ≤ WithZero.exp ((m * e : ℕ) : ℤ) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hz0, WithZero.exp_le_exp]
  have := neg_mul_le_order_of_isRoot_bivariateLift hf hm hz0 hz; omega

end PoleBound

/-! ### Complete algebraic Puiseux splitting & corollary at infinity -/

section PuiseuxSplitting

open TauCeti (puiseuxField)
open TauCeti.puiseuxField

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- **Complete algebraic Puiseux splitting at level `d!`.** A polynomial `f : K[X][Y]` that is
separable over `K(X)` splits completely into `f.natDegree` distinct linear factors over the
ramified level `level K f.natDegree.factorial.toPNat'` inside `puiseuxField K`. -/
theorem exists_roots_puiseuxLevel_factorial {f : K[X][Y]}
    (hsep : Separable (f.map (algebraMap K[X] (RatFunc K)))) :
    ∃ r : Fin f.natDegree → level K f.natDegree.factorial.toPNat',
      Function.Injective r ∧
        (bivariateLift 1 f).map (algebraMap K⸨X⸩ (puiseuxField K)) =
          Polynomial.C ((bivariateLift 1 f).map (algebraMap K⸨X⸩ (puiseuxField K))).leadingCoeff *
            ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (r i : puiseuxField K)) := by
  classical
  let E : ℕ+ := f.natDegree.factorial.toPNat'
  let P : (puiseuxField K)[X] := (bivariateLift 1 f).map (algebraMap K⸨X⸩ (puiseuxField K))
  have hPsep : P.Separable := (separable_bivariateLift_one hsep).map
  have hP0 : P ≠ 0 := Polynomial.Separable.ne_zero hPsep
  have hPdeg : P.natDegree = f.natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap K⸨X⸩ (puiseuxField K)).injective,
      natDegree_bivariateLift]
  have hPsplits : P.Splits := IsAlgClosed.splits P
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hPsep
  have hcard : P.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hPsplits.natDegree_eq_card_roots, hPdeg]
  let eFin : Fin f.natDegree ≃ P.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have hmem : ∀ i : Fin f.natDegree, (eFin i : puiseuxField K) ∈ level K E := fun i ↦ by
    have hi : (eFin i : puiseuxField K) ∈ P.roots := Multiset.mem_toFinset.mp (eFin i).2
    have hroot : aeval (eFin i : puiseuxField K) (bivariateLift 1 f) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hP0).mp hi
    have hne : bivariateLift 1 f ≠ 0 := fun h ↦ by
      dsimp only [P] at hP0; rw [h, Polynomial.map_zero] at hP0; exact hP0 rfl
    simpa [E, natDegree_bivariateLift] using mem_level_factorial_of_aeval_eq_zero hne hroot
  refine ⟨fun i ↦ ⟨eFin i, hmem i⟩, fun i j hij ↦ eFin.injective (Subtype.ext ?_), ?_⟩
  · exact congrArg (fun x : level K E ↦ (x : puiseuxField K)) hij
  · refine hPsplits.eq_prod_roots.trans (congrArg _ ?_)
    have hprod : ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (eFin i : puiseuxField K)) =
        (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [eFin.prod_comp (fun x : P.roots.toFinset ↦
          Polynomial.X - Polynomial.C (x : puiseuxField K)),
        Finset.prod_coe_sort P.roots.toFinset (fun x ↦ Polynomial.X - Polynomial.C x)]
      change (P.roots.toFinset.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod = _
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    exact hprod.symm

/-- **Complete algebraic Puiseux splitting in `K⸨X⸩` at level `d!`.** Under the hypotheses of
`exists_roots_puiseuxLevel_factorial`, `bivariateLift d! f` splits into `d` distinct linear factors
over `K⸨X⸩`. -/
theorem exists_roots_bivariateLift_factorial {f : K[X][Y]}
    (hsep : Separable (f.map (algebraMap K[X] (RatFunc K)))) :
    ∃ y : Fin f.natDegree → K⸨X⸩,
      Function.Injective y ∧
        bivariateLift f.natDegree.factorial.toPNat' f =
          Polynomial.C (bivariateLift f.natDegree.factorial.toPNat' f).leadingCoeff *
            ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (y i)) := by
  let E : ℕ+ := f.natDegree.factorial.toPNat'
  obtain ⟨r, hrinj, hsplit⟩ := exists_roots_puiseuxLevel_factorial hsep
  have hy : ∀ i : Fin f.natDegree, ∃ yi : K⸨X⸩, levelEmbedding K E yi = (r i : puiseuxField K) :=
    fun i ↦ (mem_level_iff K E (r i : puiseuxField K)).mp (r i).2
  choose y hy_eq using hy
  refine ⟨y, fun i j hij ↦ hrinj (Subtype.ext (by rw [← hy_eq i, ← hy_eq j, hij])), ?_⟩
  apply map_injective (levelEmbedding K E).toRingHom (levelEmbedding K E).injective
  have hlead : (levelEmbedding K E).toRingHom (bivariateLift E f).leadingCoeff =
      ((bivariateLift 1 f).map (algebraMap K⸨X⸩ (puiseuxField K))).leadingCoeff := by
    rw [← leadingCoeff_map_of_injective (levelEmbedding K E).injective,
      ← map_levelEmbedding_bivariateLift E f]
  change (bivariateLift E f).map (levelEmbedding K E).toRingHom =
    (Polynomial.C (bivariateLift E f).leadingCoeff *
      ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (y i))).map
      (levelEmbedding K E).toRingHom
  rw [map_levelEmbedding_bivariateLift, hsplit, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_prod, ← hlead]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [hy_eq i]

/-- **Corollary at infinity.** Under `Separable (f.map (algebraMap K[X] (RatFunc K)))` and
`∀ j, (f.coeff j).natDegree ≤ m`, `bivariateLift d! (recipX m f)` splits into `d` distinct
Laurent roots `y i ∈ K⸨X⸩` satisfying `t ^ (m * d!) * y i ∈ K⟦X⟧`. -/
theorem exists_roots_bivariateLift_recipX_factorial {m : ℕ} {f : K[X][Y]}
    (hsep : Separable (f.map (algebraMap K[X] (RatFunc K))))
    (hm : ∀ j, (f.coeff j).natDegree ≤ m) :
    ∃ y : Fin f.natDegree → K⸨X⸩,
      Function.Injective y ∧
        bivariateLift f.natDegree.factorial.toPNat' (recipX m f) =
          Polynomial.C (bivariateLift f.natDegree.factorial.toPNat' (recipX m f)).leadingCoeff *
            ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (y i)) ∧
        (∀ i : Fin f.natDegree,
          (bivariateLift f.natDegree.factorial.toPNat' (recipX m f)).IsRoot (y i)) ∧
        (∀ i : Fin f.natDegree,
          HahnSeries.single ((m * f.natDegree.factorial : ℕ) : ℤ) (1 : K) * y i ∈
            Set.range (HahnSeries.ofPowerSeries ℤ K)) := by
  have hsep_rec : Separable ((recipX m f).map (algebraMap K[X] (RatFunc K))) :=
    (separable_map_recipX_iff hm).mpr hsep
  have hf0 : f ≠ 0 := fun h ↦ Polynomial.Separable.ne_zero (by simpa [h] using hsep) rfl
  obtain ⟨y₀, hyinj, hsplit⟩ := exists_roots_bivariateLift_factorial hsep_rec
  have hdeg : (recipX m f).natDegree = f.natDegree := natDegree_recipX m f
  let y : Fin f.natDegree → K⸨X⸩ := fun i ↦ y₀ (i.cast hdeg.symm)
  have hy_inj : Function.Injective y := fun i j hij ↦ Fin.cast_injective _ (hyinj hij)
  have hsplit' : bivariateLift f.natDegree.factorial.toPNat' (recipX m f) =
      Polynomial.C (bivariateLift f.natDegree.factorial.toPNat' (recipX m f)).leadingCoeff *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (y i)) :=
    (by simpa only [hdeg] using hsplit : bivariateLift f.natDegree.factorial.toPNat'
      (recipX m f) = _).trans (congrArg _ (((Fin.castOrderIso hdeg.symm).toEquiv.prod_comp
        (fun i ↦ Polynomial.X - Polynomial.C (y₀ i))).symm))
  have hroots : ∀ i : Fin f.natDegree,
      (bivariateLift f.natDegree.factorial.toPNat' (recipX m f)).IsRoot (y i) := fun i ↦ by
    rw [IsRoot, hsplit', eval_mul, eval_C, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    · rw [mul_zero]
    · simp
  refine ⟨y, hy_inj, hsplit', hroots, fun i ↦ ?_⟩
  have hrec0 : recipX m f ≠ 0 := (recipX_eq_zero_iff m).not.mpr hf0
  have hcoe : (f.natDegree.factorial.toPNat' : ℕ) = f.natDegree.factorial :=
    PNat.toPNat'_coe f.natDegree.factorial_pos
  simpa [hcoe] using
    ord_ge_neg_mul_of_isRoot_bivariateLift hrec0 (natDegree_coeff_recipX_le hm) (hroots i)

end PuiseuxSplitting

end PaperLib.Polynomial

/-! ### Function-field places and Puiseux series bridge -/

namespace PaperLib.Place

open _root_.Polynomial TauCeti PaperLib.Polynomial

section PlaceBridge

variable {K F : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]

private theorem algHom_aevalAeval {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (Ψ : A →ₐ[R] B) (x y : A) (f : R[X][Y]) :
    Ψ (f.aevalAeval x y) = f.aevalAeval (Ψ x) (Ψ y) := by
  rw [aevalAeval_eq_eval₂, aevalAeval_eq_eval₂, ← AlgHom.coe_toRingHom, hom_eval₂]
  congr 1; refine RingHom.ext fun p ↦ ?_
  change Ψ (aeval x p) = aeval (Ψ x) p
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, hom_eval₂]
  congr 1; ext c; exact AlgHom.commutes Ψ c

/-- **Local parameter uniformization at a rational place.** Given a place `P` of a function field
`F / K` over an algebraically closed field `K` of characteristic zero and an element `z₀ : F`
with `0 < P.ord z₀`, let `e = (P.ord z₀).toNat.toPNat' : ℕ+`. Then `P.degree = 1`, and
composing `P.laurentSeriesExpansion` with a formal coordinate change extracted via Hensel's lemma
yields a `K`-algebra embedding `Ψ : F →ₐ[K] K⸨X⸩` sending `z₀ ↦ X ^ e` and identifying
`P.valuation` with the `X`-adic valuation on `K⸨X⸩`. -/
theorem exists_algHom_laurentSeries_of_ord_pos (P : Place K F) (hF : IsFunctionField K F)
    {z₀ : F} (hz₀ : 0 < P.ord z₀) :
    ∃ (hP : P.degree = 1) (t : F) (ht : P.ord t = 1) (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩),
      let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
      Ψ z₀ = single ((P.ord z₀).toNat.toPNat' : ℤ) 1 ∧
      (∀ w : F, Valued.v (Ψ w) = P.valuation w) ∧
      (∀ w : F, w ∈ P.integers ↔ Ψ w ∈ Set.range (HahnSeries.ofPowerSeries ℤ K)) := by
  have hP : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨t, htU⟩ := P.exists_isUniformizer
  have ht : P.ord t = 1 := (P.isUniformizer_iff_ord_eq_one).mp htU
  let e : ℕ+ := (P.ord z₀).toNat.toPNat'
  have he : ((e : ℕ) : ℤ) = P.ord z₀ := by
    have hpos : 0 < (P.ord z₀).toNat := by omega
    rw [PNat.toPNat'_coe hpos]; exact Int.toNat_of_nonneg hz₀.le
  let Φ : F →ₐ[K] K⸨X⸩ := P.laurentSeriesExpansion hP ht
  have hz₀0 : z₀ ≠ 0 := fun h ↦ by simp [h] at hz₀
  have hΦz₀0 : Φ z₀ ≠ 0 := (map_ne_zero_iff Φ Φ.injective).mpr hz₀0
  have hordΦ : (Φ z₀).order = (e : ℤ) := by
    have hv := P.valuation_laurentSeriesExpansion hP ht z₀
    rw [P.valuation_eq_exp_neg_ord hz₀0, TauCeti.LaurentSeries.valuation_eq_exp_neg_order hΦz₀0,
      WithZero.exp_inj, neg_inj] at hv
    omega
  let u₀ : K⟦X⟧ := (Φ z₀).powerSeriesPart
  have hu₀ : IsUnit u₀ := TauCeti.LaurentSeries.isUnit_powerSeriesPart hΦz₀0
  have heK : ((e : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e.ne_zero
  obtain ⟨v, hv⟩ := PowerSeries.exists_pow_eq_of_isUnit heK hu₀
  have hv1 : IsUnit (PowerSeries.constantCoeff v) := by
    have hu₀c : PowerSeries.constantCoeff u₀ ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mp hu₀).ne_zero
    rw [← hv, map_pow] at hu₀c
    refine isUnit_iff_ne_zero.mpr fun h ↦ hu₀c ?_
    rw [h, zero_pow e.ne_zero]
  let φ : TauCeti.FormalCoordinate K :=
    { toPowerSeries := PowerSeries.X * v
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        simpa [mul_comm PowerSeries.X v, PowerSeries.coeff_mul_X_pow v 1 0] using hv1 }
  let σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩ := (TauCeti.LaurentSeries.substAlgEquiv φ).symm
  have hval : ∀ w : F, Valued.v (σ (Φ w)) = P.valuation w := fun w ↦ by
    have hsub := TauCeti.LaurentSeries.valuation_substAlgHom
      φ⁻¹.constantCoeff_toPowerSeries φ⁻¹.toPowerSeries_ne_zero (Φ w)
    have hcoe : σ (Φ w) = TauCeti.LaurentSeries.substAlgHom
        φ⁻¹.constantCoeff_toPowerSeries φ⁻¹.toPowerSeries_ne_zero (Φ w) := by
      dsimp only [σ]
      rw [TauCeti.LaurentSeries.substAlgEquiv_symm, TauCeti.LaurentSeries.coe_substAlgEquiv]
    rw [hcoe, hsub, φ⁻¹.order_toPowerSeries, ENat.toNat_one, pow_one,
      P.valuation_laurentSeriesExpansion hP ht w]
  refine ⟨hP, t, ht, σ, ?_, hval, fun w ↦ ?_⟩
  · dsimp only [σ]
    change (TauCeti.LaurentSeries.substAlgEquiv φ).symm (Φ z₀) = single ((e : ℕ) : ℤ) 1
    rw [AlgEquiv.symm_apply_eq]
    have hpow : (single ((e : ℕ) : ℤ) (1 : K)) = (single (1 : ℤ) 1) ^ (e : ℕ) := by
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [hpow, map_pow, TauCeti.LaurentSeries.coe_substAlgEquiv,
      TauCeti.LaurentSeries.substAlgHom_single_one]
    have hprod : ((φ.toPowerSeries : K⸨X⸩) ^ (e : ℕ)) = Φ z₀ := by
      change (((PowerSeries.X * v : K⟦X⟧) : K⸨X⸩) ^ (e : ℕ)) = Φ z₀
      rw [PowerSeries.coe_mul, mul_pow, PowerSeries.coe_X, ← PowerSeries.coe_pow, hv,
        ← single_order_mul_powerSeriesPart (Φ z₀), hordΦ]
      simp [u₀]
    exact hprod.symm
  · rw [P.mem_integers_iff, ← hval w, _root_.LaurentSeries.val_le_one_iff_eq_coe]; rfl

/-- **Puiseux expansion at a finite center `ξ`.** Given a place `P` of `F / K` with
`0 < P.ord (x - algebraMap K F ξ)`, and `f.aevalAeval x y = 0` with `f ≠ 0` and all `X`-degrees
at most `m`, `P.laurentSeriesExpansion` produces a Laurent expansion `y_u ∈ K⸨X⸩` solving
`bivariateLift e (shiftX ξ f)` and satisfying `u ^ (e * m) * y_u ∈ K⟦X⟧`, where
`e = (P.ord (x - algebraMap K F ξ)).toNat.toPNat'`. -/
theorem exists_puiseuxExpansion_at_sub (P : Place K F) (hF : IsFunctionField K F)
    {x y : F} {m : ℕ} {f : K[X][Y]} (hf : f ≠ 0) (hm : ∀ j, (f.coeff j).natDegree ≤ m)
    (hxy : f.aevalAeval x y = 0) {ξ : K} (hz₀ : 0 < P.ord (x - algebraMap K F ξ)) :
    P.degree = 1 ∧
      ∃ (hP : P.degree = 1) (t : F) (ht : P.ord t = 1) (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩),
        let e : ℕ+ := (P.ord (x - algebraMap K F ξ)).toNat.toPNat'
        let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
        Ψ (x - algebraMap K F ξ) = single (e : ℤ) 1 ∧
        (bivariateLift e (shiftX ξ f)).IsRoot (Ψ y) ∧
        single ((m * e : ℕ) : ℤ) (1 : K) * Ψ y ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  obtain ⟨hP, t, ht, σ, hz, -, -⟩ := exists_algHom_laurentSeries_of_ord_pos P hF hz₀
  let e : ℕ+ := (P.ord (x - algebraMap K F ξ)).toNat.toPNat'
  let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
  have hroot : (bivariateLift e (shiftX ξ f)).IsRoot (Ψ y) := by
    rw [isRoot_bivariateLift_iff_aevalAeval_eq_zero, ← hz, aevalAeval_shiftX,
      ← AlgHom.commutes Ψ ξ, ← map_add, sub_add_cancel, ← algHom_aevalAeval, hxy, map_zero]
  exact ⟨hP, hP, t, ht, σ, hz, hroot,
    ord_ge_neg_mul_of_isRoot_bivariateLift ((shiftX_eq_zero_iff ξ).not.mpr hf)
      (fun j ↦ by simpa only [natDegree_coeff_shiftX] using hm j) hroot⟩

/-- **Puiseux expansion at infinity.** Given a place `P` of `F / K` with `0 < P.ord x⁻¹`,
and `f.aevalAeval x y = 0` with `f ≠ 0` and all `X`-degrees at most `m`,
`P.laurentSeriesExpansion` produces a Laurent expansion `y_u ∈ K⸨X⸩` solving
`bivariateLift e (recipX m f)` and satisfying `u ^ (e * m) * y_u ∈ K⟦X⟧`, where
`e = (P.ord x⁻¹).toNat.toPNat'`. -/
theorem exists_puiseuxExpansion_at_infty (P : Place K F) (hF : IsFunctionField K F)
    {x y : F} {m : ℕ} {f : K[X][Y]} (hf : f ≠ 0) (hm : ∀ j, (f.coeff j).natDegree ≤ m)
    (hxy : f.aevalAeval x y = 0) (hz₀ : 0 < P.ord x⁻¹) :
    P.degree = 1 ∧
      ∃ (hP : P.degree = 1) (t : F) (ht : P.ord t = 1) (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩),
        let e : ℕ+ := (P.ord x⁻¹).toNat.toPNat'
        let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
        Ψ x⁻¹ = single (e : ℤ) 1 ∧
        (bivariateLift e (recipX m f)).IsRoot (Ψ y) ∧
        single ((m * e : ℕ) : ℤ) (1 : K) * Ψ y ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  obtain ⟨hP, t, ht, σ, hz, -, -⟩ := exists_algHom_laurentSeries_of_ord_pos P hF hz₀
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hz₀
  have hrecip : (recipX m f).aevalAeval x⁻¹ y = 0 :=
    (aevalAeval_recipX_inv_eq_zero_iff hm hx0 y).mpr hxy
  let e : ℕ+ := (P.ord x⁻¹).toNat.toPNat'
  let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
  have hroot : (bivariateLift e (recipX m f)).IsRoot (Ψ y) := by
    rw [isRoot_bivariateLift_iff_aevalAeval_eq_zero, ← hz, ← algHom_aevalAeval, hrecip, map_zero]
  exact ⟨hP, hP, t, ht, σ, hz, hroot,
    ord_ge_neg_mul_of_isRoot_bivariateLift ((recipX_eq_zero_iff m).not.mpr hf)
      (natDegree_coeff_recipX_le hm) hroot⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem planeCurve_isFunctionField_and_finrank_le {x y : F} {f : K[X][Y]}
    (hf : f ≠ 0) (hx : Transcendental K x) (hgen : K⟮x, y⟯ = ⊤) (hxy : f.aevalAeval x y = 0) :
    IsFunctionField K F ∧ Module.finrank K⟮x⟯ F ≤ f.natDegree := by
  let gMv : MvPolynomial (Fin 2) K := Bivariate.equivMvPolynomial K f
  have hgMv0 : gMv ≠ 0 :=
    (map_ne_zero_iff _ (Bivariate.equivMvPolynomial K).injective).mpr hf
  have hgMvev : MvPolynomial.aeval ![x, y] gMv = 0 := by
    rw [← DFunLike.congr_fun (Bivariate.aevalAeval_comp_equivMvPolynomial_symm x y) gMv,
      AlgHom.comp_apply]
    simpa [gMv] using hxy
  have hF : IsFunctionField K F :=
    TauCeti.isFunctionField_of_aeval_eq_zero hgMv0 hx hgen hgMvev
  refine ⟨hF, ?_⟩
  let x' := IntermediateField.AdjoinSimple.gen K x
  have hx' : Transcendental K x' :=
    (transcendental_algebraMap_iff (algebraMap K⟮x⟯ F).injective).mp
      (by rwa [IntermediateField.AdjoinSimple.algebraMap_gen])
  let _ : Algebra K[X] K⟮x⟯ := (Polynomial.aeval x').toRingHom.toAlgebra
  have : IsScalarTower K K[X] K⟮x⟯ := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  let q : K⟮x⟯[X] := f.map (algebraMap K[X] K⟮x⟯)
  have hq0 : q ≠ 0 :=
    (Polynomial.map_ne_zero_iff (transcendental_iff_injective.mp hx')).mpr hf
  have hqy : aeval y q = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : ((algebraMap K⟮x⟯ F).comp (algebraMap K[X] K⟮x⟯)) = (aeval x).toRingHom :=
      Polynomial.ringHom_ext (fun c ↦ by simp [RingHom.algebraMap_toAlgebra])
        (by simp [RingHom.algebraMap_toAlgebra, x'])
    rw [hcomp, ← aevalAeval_eq_eval₂, hxy]
  have hyint : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨q, hq0, hqy⟩
  have htop : K⟮x⟯⟮y⟯ = ⊤ := IntermediateField.restrictScalars_injective K <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  have heq : Module.finrank K⟮x⟯ F = Module.finrank K⟮x⟯ K⟮x⟯⟮y⟯ :=
    ((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv.finrank_eq.symm
  rw [heq, IntermediateField.adjoin.finrank hyint]
  have hmin := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K⟮x⟯ y hq0 hqy)
  exact hmin.trans_eq (natDegree_map_eq_of_injective (transcendental_iff_injective.mp hx') f)

/-- **Plane-curve specialization at `ξ`.** When `F = K(x, y)` is generated by transcendental `x`
and `y` satisfying an irreducible `f : K[X][Y]`, every place `P` with `0 < P.ord (x - ξ)` has
`P.degree = 1`, ramification index `e ≤ f.natDegree`, and a Puiseux expansion in `K⸨X⸩` at level
`e`. -/
theorem exists_puiseuxExpansion_of_planeCurve (P : Place K F) {x y : F} {m : ℕ} {f : K[X][Y]}
    (hf : Irreducible f) (hm : ∀ j, (f.coeff j).natDegree ≤ m) (hx : Transcendental K x)
    (hgen : K⟮x, y⟯ = ⊤) (hxy : f.aevalAeval x y = 0) {ξ : K}
    (hz₀ : 0 < P.ord (x - algebraMap K F ξ)) :
    IsFunctionField K F ∧
      (P.ord (x - algebraMap K F ξ)).toNat ≤ f.natDegree ∧
      P.degree = 1 ∧
      ∃ (hP : P.degree = 1) (t : F) (ht : P.ord t = 1) (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩),
        let e : ℕ+ := (P.ord (x - algebraMap K F ξ)).toNat.toPNat'
        let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
        Ψ (x - algebraMap K F ξ) = single (e : ℤ) 1 ∧
        (bivariateLift e (shiftX ξ f)).IsRoot (Ψ y) ∧
        single ((m * e : ℕ) : ℤ) (1 : K) * Ψ y ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  obtain ⟨hF, hdeg_le⟩ := planeCurve_isFunctionField_and_finrank_le hf.ne_zero hx hgen hxy
  have hP1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hle : (P.ord (x - algebraMap K F ξ)).toNat ≤ f.natDegree := by
    let z₀ := x - algebraMap K F ξ
    have hz₀_adjoin : K⟮z₀⟯ = K⟮x⟯ := by
      refine le_antisymm ?_ ?_
      · exact IntermediateField.adjoin_simple_le_iff.mpr
          (sub_mem (IntermediateField.mem_adjoin_simple_self K x)
            (IntermediateField.algebraMap_mem K⟮x⟯ ξ))
      · refine IntermediateField.adjoin_simple_le_iff.mpr ?_
        have hsum : z₀ + algebraMap K F ξ = x := sub_add_cancel x (algebraMap K F ξ)
        rw [← hsum]
        exact add_mem (IntermediateField.mem_adjoin_simple_self K z₀)
          (IntermediateField.algebraMap_mem K⟮z₀⟯ ξ)
    have hfin : FiniteDimensional K⟮z₀⟯ F :=
      hF.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero hz₀.ne')
    have hsum := TauCeti.Place.sum_ord_mul_degree_le_finrank (S := {P})
      fun Q hQ ↦ by simpa [Finset.mem_singleton.mp hQ] using hz₀
    simp only [Finset.sum_singleton, hP1, Nat.cast_one, mul_one] at hsum
    rw [hz₀_adjoin] at hsum
    have hle_int : P.ord (x - algebraMap K F ξ) ≤ (f.natDegree : ℤ) :=
      hsum.trans (Int.ofNat_le.mpr hdeg_le)
    omega
  exact ⟨hF, hle, exists_puiseuxExpansion_at_sub P hF hf.ne_zero hm hxy hz₀⟩

/-- **Plane-curve specialization at `∞`.** When `F = K(x, y)` is generated by transcendental `x`
and `y` satisfying an irreducible `f : K[X][Y]`, every place `P` with `0 < P.ord x⁻¹` has
`P.degree = 1`, ramification index `e ≤ f.natDegree`, and a Puiseux expansion in `K⸨X⸩` at level
`e`. -/
theorem exists_puiseuxExpansion_at_infty_of_planeCurve (P : Place K F) {x y : F} {m : ℕ}
    {f : K[X][Y]} (hf : Irreducible f) (hm : ∀ j, (f.coeff j).natDegree ≤ m)
    (hx : Transcendental K x) (hgen : K⟮x, y⟯ = ⊤) (hxy : f.aevalAeval x y = 0)
    (hz₀ : 0 < P.ord x⁻¹) :
    IsFunctionField K F ∧
      (P.ord x⁻¹).toNat ≤ f.natDegree ∧
      P.degree = 1 ∧
      ∃ (hP : P.degree = 1) (t : F) (ht : P.ord t = 1) (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩),
        let e : ℕ+ := (P.ord x⁻¹).toNat.toPNat'
        let Ψ : F →ₐ[K] K⸨X⸩ := σ.toAlgHom.comp (P.laurentSeriesExpansion hP ht)
        Ψ x⁻¹ = single (e : ℤ) 1 ∧
        (bivariateLift e (recipX m f)).IsRoot (Ψ y) ∧
        single ((m * e : ℕ) : ℤ) (1 : K) * Ψ y ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  obtain ⟨hF, hdeg_le⟩ := planeCurve_isFunctionField_and_finrank_le hf.ne_zero hx hgen hxy
  have hP1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hle : (P.ord x⁻¹).toNat ≤ f.natDegree := by
    have hfin : FiniteDimensional K⟮x⁻¹⟯ F :=
      hF.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero hz₀.ne')
    have hsum := TauCeti.Place.sum_ord_mul_degree_le_finrank (S := {P}) (x := x⁻¹)
      fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; exact hz₀
    simp only [Finset.sum_singleton, hP1, Nat.cast_one, mul_one] at hsum
    rw [TauCeti.IntermediateField.adjoin_simple_inv] at hsum
    have hle_int : P.ord x⁻¹ ≤ (f.natDegree : ℤ) := hsum.trans (Int.ofNat_le.mpr hdeg_le)
    omega
  exact ⟨hF, hle, exists_puiseuxExpansion_at_infty P hF hf.ne_zero hm hxy hz₀⟩

end PlaceBridge

end PaperLib.Place

/-! ### Galois orbit degree bounds on Puiseux coefficients -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section GaloisBounds

open TauCeti (puiseuxField)
open TauCeti.puiseuxField (coe_algebraMap_laurentSeries)
open LaurentSeries (ramifiedEmbedding coeff_ramifiedEmbedding_intCast_div
  coeff_ramifiedEmbedding_of_not_den_dvd)

private theorem isAlgClosed_algebraicClosure (K₀ Kbar : Type*) [Field K₀] [Field Kbar]
    [IsAlgClosed Kbar] [Algebra K₀ Kbar] : IsAlgClosed (algebraicClosure K₀ Kbar) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hirr ↦ ?_
  let A := algebraicClosure K₀ Kbar
  have hdeg : (p.map (algebraMap A Kbar)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap A Kbar).injective]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have halgA : IsAlgebraic A α := ⟨p, hirr.ne_zero, by rwa [aeval_def, ← eval_map]⟩
  refine ⟨⟨α, mem_algebraicClosure_iff'.mpr (isIntegral_trans α halgA.isIntegral)⟩, ?_⟩
  have h0 : algebraMap A Kbar
      (p.eval ⟨α, mem_algebraicClosure_iff'.mpr (isIntegral_trans α halgA.isIntegral)⟩) = 0 := by
    rw [← eval₂_id, hom_eval₂, RingHom.comp_id, ← eval_map]; exact hα.eq_zero
  exact (algebraMap A Kbar).injective (by simpa [IsRoot] using h0)

private theorem map_mapRingHom_bivariateLift {R S : Type*} [CommSemiring R] [CommSemiring S]
    (σ : R →+* S) (e : ℕ+) (f : R[X][Y]) :
    (bivariateLift e f).map (HahnSeries.mapRingHom σ) =
      bivariateLift e (f.map (Polynomial.mapRingHom σ)) := by
  rw [bivariateLift_def, bivariateLift_def, Polynomial.map_map, Polynomial.map_map]
  congr 1; refine RingHom.ext fun p ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 := ((HahnSeries.mapRingHom σ).comp
      ((LaurentSeries.expand R e).toRingHom.comp (algebraMap R[X] R⸨X⸩))).map_add p q
    have h2 := (((LaurentSeries.expand S e).toRingHom.comp (algebraMap S[X] S⸨X⸩)).comp
      (Polynomial.mapRingHom σ)).map_add p q
    exact h1.trans ((congrArg₂ (· + ·) hp hq).trans h2.symm)
  | monomial n a =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_mapRingHom,
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, algebraMap_hahnSeries_apply,
      Polynomial.coe_C, Polynomial.coe_X, ofPowerSeries_C, ofPowerSeries_X, expand_single,
      HahnSeries.C_apply, mul_one, mul_zero]
    rw [← map_pow, ← map_mul, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      HahnSeries.single_mul_single, zero_add, mul_one]
    ext k
    simp [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, mul_comm (n : ℤ) (e : ℤ),
      apply_ite σ]

private theorem ramifiedEmbedding_mapRingHom_comm {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (g : R⸨X⸩) :
    HahnSeries.mapRingHom σ (ramifiedEmbedding R 1 g) =
      ramifiedEmbedding S 1 (HahnSeries.mapRingHom σ g) := by
  ext q
  by_cases hq : q.den ∣ 1
  · have hqint : ((q.num : ℤ) : ℚ) = q := by
      calc ((q.num : ℤ) : ℚ) = (q.num : ℚ) / (1 : ℕ) := by simp
        _ = (q.num : ℚ) / q.den := by rw [Nat.eq_one_of_dvd_one hq]
        _ = q := Rat.num_div_den q
    have hq1 : q = ((q.num : ℤ) : ℚ) / (1 : ℕ+) := by
      rw [PNat.one_coe, Nat.cast_one, div_one, hqint]
    rw [hq1, HahnSeries.coeff_mapRingHom, coeff_ramifiedEmbedding_intCast_div,
      coeff_ramifiedEmbedding_intCast_div, HahnSeries.coeff_mapRingHom]
  · rw [HahnSeries.coeff_mapRingHom, coeff_ramifiedEmbedding_of_not_den_dvd _ _ hq,
      coeff_ramifiedEmbedding_of_not_den_dvd _ _ hq, map_zero]

private theorem coeff_mem_range_of_isAlgClosed {A Kbar : Type*} [Field A] [CharZero A]
    [IsAlgClosed A] [Field Kbar] [Algebra A Kbar] {E : ℕ+} {fA : A[X][Y]} (hfA : fA ≠ 0)
    {y : Kbar⸨X⸩}
    (hy : (bivariateLift E (fA.map (Polynomial.mapRingHom (algebraMap A Kbar)))).IsRoot y)
    (k : ℤ) : y.coeff k ∈ Set.range (algebraMap A Kbar) := by
  let PA : (puiseuxField A)[X] := (bivariateLift E fA).map (algebraMap A⸨X⸩ (puiseuxField A))
  have hPA0 : PA ≠ 0 := Polynomial.map_ne_zero ((bivariateLift_eq_zero_iff E).not.mpr hfA)
  let toHahn : puiseuxField A →+* HahnSeries ℚ Kbar :=
    (HahnSeries.mapRingHom (algebraMap A Kbar)).comp (puiseuxField A).val.toRingHom
  have hcomp_lift :
      PA.map toHahn =
        (bivariateLift E (fA.map (Polynomial.mapRingHom (algebraMap A Kbar)))).map
          (ramifiedEmbedding Kbar 1).toRingHom := by
    rw [Polynomial.map_map]
    have h1 : toHahn.comp (algebraMap A⸨X⸩ (puiseuxField A)) =
        (ramifiedEmbedding Kbar 1).toRingHom.comp (HahnSeries.mapRingHom (algebraMap A Kbar)) := by
      refine RingHom.ext fun g ↦ ?_
      change HahnSeries.mapRingHom (algebraMap A Kbar)
          ((algebraMap A⸨X⸩ (puiseuxField A) g : puiseuxField A) : HahnSeries ℚ A) =
        ramifiedEmbedding Kbar 1 (HahnSeries.mapRingHom (algebraMap A Kbar) g)
      rw [TauCeti.puiseuxField.coe_algebraMap_laurentSeries]
      exact ramifiedEmbedding_mapRingHom_comm (algebraMap A Kbar) g
    rw [h1, ← Polynomial.map_map, map_mapRingHom_bivariateLift]
  have hroot_hahn : (PA.map toHahn).IsRoot (ramifiedEmbedding Kbar 1 y) := by
    rw [hcomp_lift]; exact hy.map (ramifiedEmbedding Kbar 1).toRingHom
  rw [(IsAlgClosed.splits PA).eq_prod_roots, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_multiset_prod, Multiset.map_map, IsRoot, eval_mul, eval_C,
    mul_eq_zero] at hroot_hahn
  have hlead0 : toHahn PA.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff toHahn ((HahnSeries.mapRingHom_injective
      (algebraMap A Kbar).injective).comp Subtype.val_injective)).mpr
      (leadingCoeff_ne_zero.mpr hPA0)
  have hprod0 := hroot_hahn.resolve_left hlead0
  rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
  rcases hprod0 with ⟨q, hq, hq0⟩
  rw [Multiset.mem_map] at hq
  rcases hq with ⟨a, -, rfl⟩
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub,
    eval_X, eval_C, sub_eq_zero] at hq0
  refine ⟨(a : HahnSeries ℚ A).coeff (k : ℚ), ?_⟩
  have h := congrArg (fun s : HahnSeries ℚ Kbar ↦ s.coeff (k : ℚ)) hq0
  have hk : (k : ℚ) = (k : ℚ) / (1 : ℕ+) := by simp
  rw [hk, coeff_ramifiedEmbedding_intCast_div] at h
  have hto : (toHahn a).coeff ((k : ℚ) / (1 : ℕ+)) =
      algebraMap A Kbar ((a : HahnSeries ℚ A).coeff (k : ℚ)) := by
    rw [← hk]
    exact HahnSeries.coeff_mapRingHom (algebraMap A Kbar) (a : HahnSeries ℚ A) (k : ℚ)
  exact (h.trans hto).symm

section Action

variable {K₀ A : Type*} [Field K₀] [Field A] [Algebra K₀ A]

private noncomputable def galoisActSeries (σ : Gal(A/K₀)) : A⸨X⸩ ≃+* A⸨X⸩ :=
  { HahnSeries.mapRingHom σ.toRingHom with
    invFun := HahnSeries.mapRingHom σ.symm.toRingHom
    left_inv := fun g ↦ by ext k; simp
    right_inv := fun g ↦ by ext k; simp }

private theorem galoisActSeries_fixes_poly {E : ℕ+} (f : K₀[X][Y]) (σ : Gal(A/K₀)) :
    (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ A)))).map
        (galoisActSeries σ).toRingHom =
      bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ A))) := by
  change (bivariateLift E _).map (HahnSeries.mapRingHom σ.toRingHom) = _
  rw [map_mapRingHom_bivariateLift, Polynomial.map_map]
  congr 1; ext p j; simp [AlgEquiv.commutes]

private theorem coeff_galoisActSeries (σ : Gal(A/K₀)) (g : A⸨X⸩) (k : ℤ) :
    (galoisActSeries σ g).coeff k = σ (g.coeff k) :=
  HahnSeries.coeff_mapRingHom σ.toRingHom g k

end Action

private theorem isGalois_algebraicClosure (K₀ Kbar : Type*) [Field K₀] [CharZero K₀]
    [Field Kbar] [IsAlgClosed Kbar] [Algebra K₀ Kbar] :
    IsGalois K₀ (algebraicClosure K₀ Kbar) :=
  let _ : IsAlgClosed (algebraicClosure K₀ Kbar) := isAlgClosed_algebraicClosure K₀ Kbar
  let _ : CharZero (algebraicClosure K₀ Kbar) :=
    charZero_of_injective_algebraMap (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective
  let _ : IsAlgClosure K₀ (algebraicClosure K₀ Kbar) := ⟨inferInstance, inferInstance⟩
  ⟨⟩

variable {K₀ Kbar : Type*} [Field K₀] [CharZero K₀] [Field Kbar] [IsAlgClosed Kbar]
  [Algebra K₀ Kbar]

/-- **Algebraicity of Puiseux branch coefficients.** Every coefficient `(y.coeff k)` of a Laurent
root `y ∈ K̄⸨X⸩` of a nonzero polynomial `f : K₀[X][Y]` lifted via `X ↦ X ^ E` is algebraic over
`K₀`, i.e. lies in `algebraicClosure K₀ K̄`. -/
theorem coeff_mem_algebraicClosure_of_isRoot_bivariateLift {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    {y : Kbar⸨X⸩}
    (hy : (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot y)
    (k : ℤ) : y.coeff k ∈ algebraicClosure K₀ Kbar := by
  let _ : IsAlgClosed (algebraicClosure K₀ Kbar) := isAlgClosed_algebraicClosure K₀ Kbar
  let _ : CharZero (algebraicClosure K₀ Kbar) :=
    charZero_of_injective_algebraMap (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective
  let fA : (algebraicClosure K₀ Kbar)[X][Y] :=
    f.map (Polynomial.mapRingHom (algebraMap K₀ (algebraicClosure K₀ Kbar)))
  have hfA : fA ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Polynomial.map_injective _
      (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective)).mpr hf
  have hyA : (bivariateLift E
      (fA.map (Polynomial.mapRingHom (algebraMap (algebraicClosure K₀ Kbar) Kbar)))).IsRoot y := by
    dsimp only [fA]; rw [Polynomial.map_map]; convert hy using 3
    refine RingHom.ext fun p ↦ ?_; ext j; simp
  obtain ⟨c, hc⟩ := coeff_mem_range_of_isAlgClosed hfA hyA k
  rw [← hc]; exact c.2

private noncomputable def liftRootToAlgClosure {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    (y : Kbar⸨X⸩)
    (hy : (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot y) :
    (algebraicClosure K₀ Kbar)⸨X⸩ :=
  HahnSeries.ofSuppBddBelow (fun k : ℤ ↦
    ⟨y.coeff k, coeff_mem_algebraicClosure_of_isRoot_bivariateLift hf hy k⟩) <| by
    refine ⟨y.order, fun k hk ↦ HahnSeries.order_le_of_coeff_ne_zero ?_⟩
    simp only [Function.mem_support, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero] at hk; exact hk

private theorem isRoot_liftRootToAlgClosure {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    (y : Kbar⸨X⸩)
    (hy : (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot y) :
    (bivariateLift E
      (f.map (Polynomial.mapRingHom (algebraMap K₀ (algebraicClosure K₀ Kbar))))).IsRoot
      (liftRootToAlgClosure hf y hy) := by
  let σ : algebraicClosure K₀ Kbar →+* Kbar := (algebraicClosure K₀ Kbar).val.toRingHom
  apply HahnSeries.mapRingHom_injective (f := σ) Subtype.val_injective
  have hmap : HahnSeries.mapRingHom σ (liftRootToAlgClosure hf y hy) = y := by
    refine HahnSeries.ext (_root_.funext fun k ↦ ?_); rw [HahnSeries.coeff_mapRingHom]; rfl
  have hfcomp : (f.map (Polynomial.mapRingHom (algebraMap K₀ (algebraicClosure K₀ Kbar)))).map
      (Polynomial.mapRingHom σ) = f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)) := by
    rw [Polynomial.map_map]; congr 1; refine RingHom.ext fun p ↦ ?_; ext j; simp [σ]
  have hev : (bivariateLift E ((f.map (Polynomial.mapRingHom
      (algebraMap K₀ (algebraicClosure K₀ Kbar)))).map (Polynomial.mapRingHom σ))).eval
      (HahnSeries.mapRingHom σ (liftRootToAlgClosure hf y hy)) = 0 := by
    rw [hmap, hfcomp]; exact hy.eq_zero
  have h1 : HahnSeries.mapRingHom σ ((bivariateLift E (f.map (Polynomial.mapRingHom
      (algebraMap K₀ (algebraicClosure K₀ Kbar))))).eval (liftRootToAlgClosure hf y hy)) =
      ((bivariateLift E (f.map (Polynomial.mapRingHom
        (algebraMap K₀ (algebraicClosure K₀ Kbar))))).map (HahnSeries.mapRingHom σ)).eval
        (HahnSeries.mapRingHom σ (liftRootToAlgClosure hf y hy)) := by
    rw [eval_map, ← eval₂_id, hom_eval₂, RingHom.comp_id]
  rw [map_zero, ← hev]
  conv_rhs => rw [← map_mapRingHom_bivariateLift]
  exact h1

private theorem finrank_map_algClosure_of_index_dvd
    (LA : IntermediateField K₀ (algebraicClosure K₀ Kbar))
    {N : ℕ} (hN : 0 < N) (hdvd : LA.fixingSubgroup.index ∣ N) :
    FiniteDimensional K₀ (LA.map (algebraicClosure K₀ Kbar).val) ∧
      Module.finrank K₀ (LA.map (algebraicClosure K₀ Kbar).val) ∣ N := by
  let _ : IsGalois K₀ (algebraicClosure K₀ Kbar) := isGalois_algebraicClosure K₀ Kbar
  have hidx_pos : LA.fixingSubgroup.index ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hdvd
  have hidx := IntermediateField.finrank_eq_fixingSubgroup_index (algebraicClosure K₀ Kbar) LA
  have hfin_LA : FiniteDimensional K₀ LA := by
    by_contra hinf
    have h0 := Module.finrank_of_infinite_dimensional hinf
    rw [hidx] at h0; exact hidx_pos h0
  have heqv := (IntermediateField.equivMap LA (algebraicClosure K₀ Kbar).val).toLinearEquiv
  refine ⟨heqv.finiteDimensional, ?_⟩
  rw [← heqv.finrank_eq, hidx]; exact hdvd

private theorem single_branch_bound_aux {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0) {y : Kbar⸨X⸩}
    (hy : (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot y) :
    FiniteDimensional K₀ (IntermediateField.adjoin K₀ {x : Kbar | ∃ k : ℤ, x = y.coeff k}) ∧
      Module.finrank K₀ (IntermediateField.adjoin K₀ {x : Kbar | ∃ k : ℤ, x = y.coeff k}) ≤
        f.natDegree := by
  classical
  let _ : IsGalois K₀ (algebraicClosure K₀ Kbar) := isGalois_algebraicClosure K₀ Kbar
  let yA := liftRootToAlgClosure hf y hy
  let fA := bivariateLift E
    (f.map (Polynomial.mapRingHom (algebraMap K₀ (algebraicClosure K₀ Kbar))))
  have hfA0 : fA ≠ 0 := (bivariateLift_eq_zero_iff E).not.mpr
    ((Polynomial.map_ne_zero_iff (Polynomial.map_injective _
      (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective)).mpr hf)
  let LA : IntermediateField K₀ (algebraicClosure K₀ Kbar) :=
    IntermediateField.adjoin K₀ {c : algebraicClosure K₀ Kbar | ∃ k : ℤ, c = yA.coeff k}
  have hLmap : LA.map (algebraicClosure K₀ Kbar).val =
      IntermediateField.adjoin K₀ {x : Kbar | ∃ k : ℤ, x = y.coeff k} := by
    rw [IntermediateField.adjoin_map]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, IntermediateField.coe_val]
    exact ⟨fun ⟨c, ⟨k, hk⟩, hx⟩ ↦ ⟨k, by rw [← hx, hk]; rfl⟩,
      fun ⟨k, hk⟩ ↦ ⟨yA.coeff k, ⟨k, rfl⟩, by rw [hk]; rfl⟩⟩
  have hfix_iff : ∀ σ : Gal((algebraicClosure K₀ Kbar)/K₀),
      σ ∈ LA.fixingSubgroup ↔ galoisActSeries σ yA = yA := fun σ ↦ by
    rw [IntermediateField.mem_fixingSubgroup_iff]; refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · refine HahnSeries.ext (_root_.funext fun k ↦ ?_)
      rw [coeff_galoisActSeries]
      exact h (yA.coeff k) (IntermediateField.subset_adjoin K₀ _ ⟨k, rfl⟩)
    · dsimp only [LA] at hx
      induction hx using IntermediateField.adjoin_induction with
      | mem c hc =>
        rcases hc with ⟨k, rfl⟩
        simpa [coeff_galoisActSeries] using
          congrArg (fun g : (algebraicClosure K₀ Kbar)⸨X⸩ ↦ g.coeff k) h
      | algebraMap r => exact AlgEquiv.commutes σ r
      | add _ _ _ _ ha hb => simp [ha, hb]
      | inv _ _ ha => simp [ha]
      | mul _ _ _ _ ha hb => simp [ha, hb]
  have hroot_act : ∀ σ : Gal((algebraicClosure K₀ Kbar)/K₀),
      galoisActSeries σ yA ∈ fA.roots.toFinset := fun σ ↦ by
    rw [Multiset.mem_toFinset, mem_roots hfA0]
    have hyA := (isRoot_liftRootToAlgClosure hf y hy).map (galoisActSeries σ).toRingHom
    dsimp only [fA]; rw [galoisActSeries_fixes_poly f σ] at hyA; exact hyA.eq_zero
  let φ : Gal((algebraicClosure K₀ Kbar)/K₀) ⧸ LA.fixingSubgroup → fA.roots.toFinset :=
    Quotient.lift (fun σ ↦ ⟨galoisActSeries σ yA, hroot_act σ⟩) fun σ₁ σ₂ h ↦ by
      have hfix := (hfix_iff (σ₁⁻¹ * σ₂)).mp (QuotientGroup.leftRel_apply.mp h)
      apply Subtype.ext
      have hmul := congrArg (galoisActSeries σ₁) hfix
      have hcomp : galoisActSeries σ₁ (galoisActSeries (σ₁⁻¹ * σ₂) yA) = galoisActSeries σ₂ yA := by
        refine HahnSeries.ext (_root_.funext fun k ↦ ?_)
        rw [coeff_galoisActSeries, coeff_galoisActSeries, coeff_galoisActSeries]
        change σ₁ ((σ₁⁻¹ * σ₂) (yA.coeff k)) = σ₂ (yA.coeff k); simp
      exact (hcomp.symm.trans hmul).symm
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | _ σ₁ =>
    induction q₂ using Quotient.inductionOn with | _ σ₂ =>
    have heq : galoisActSeries σ₁ yA = galoisActSeries σ₂ yA := congrArg Subtype.val hq
    rw [QuotientGroup.eq, hfix_iff]; refine HahnSeries.ext (_root_.funext fun k ↦ ?_)
    have hc := congrArg (fun g : (algebraicClosure K₀ Kbar)⸨X⸩ ↦ g.coeff k) heq
    rw [coeff_galoisActSeries, coeff_galoisActSeries] at hc
    rw [coeff_galoisActSeries]; change (σ₁⁻¹ * σ₂) (yA.coeff k) = yA.coeff k; simp [← hc]
  have hidx_le : LA.fixingSubgroup.index ≤ fA.roots.toFinset.card := by
    rw [Subgroup.index_eq_card]
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    rw [Nat.card_eq_fintype_card (α := fA.roots.toFinset), Fintype.card_coe] at hle; exact hle
  have hidx_pos : 0 < LA.fixingSubgroup.index := by
    let _ : Finite (Gal((algebraicClosure K₀ Kbar)/K₀) ⧸ LA.fixingSubgroup) :=
      Finite.of_injective φ hφ_inj
    rw [Subgroup.index_eq_card]; exact Nat.card_pos
  have hdeg : fA.natDegree = f.natDegree := by
    rw [natDegree_bivariateLift, natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective)]
  obtain ⟨hfin, -⟩ := finrank_map_algClosure_of_index_dvd LA hidx_pos dvd_rfl
  rw [← hLmap]; refine ⟨hfin, ?_⟩
  have hfeq : Module.finrank K₀ (LA.map (algebraicClosure K₀ Kbar).val) =
      LA.fixingSubgroup.index := by
    rw [← (IntermediateField.equivMap LA (algebraicClosure K₀ Kbar).val).toLinearEquiv.finrank_eq]
    exact IntermediateField.finrank_eq_fixingSubgroup_index (algebraicClosure K₀ Kbar) LA
  rw [hfeq]
  exact hidx_le.trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fA).trans_eq hdeg))

/-- **Galois degree bound for a single Puiseux branch (finiteness).** The intermediate field
generated over `K₀` by all coefficients of a Laurent root `y ∈ K̄⸨X⸩` of `bivariateLift E f` is
finite-dimensional over `K₀`. -/
theorem finiteDimensional_adjoin_branch_coeffs {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    {y : Kbar⸨X⸩}
    (hy : (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot y) :
    FiniteDimensional K₀ (IntermediateField.adjoin K₀ {x : Kbar | ∃ k : ℤ, x = y.coeff k}) :=
  (single_branch_bound_aux hf hy).1

/-- **Galois degree bound for a single Puiseux branch.** The field generated over `K₀` by all
coefficients of a Laurent root `y ∈ K̄⸨X⸩` of `bivariateLift E f` has degree at most `f.natDegree`
over `K₀`. -/
theorem finrank_adjoin_single_branch_coeffs_le {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    {y : Kbar⸨X⸩}
    (hy : (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot y) :
    Module.finrank K₀ (IntermediateField.adjoin K₀ {x : Kbar | ∃ k : ℤ, x = y.coeff k}) ≤
      f.natDegree :=
  (single_branch_bound_aux hf hy).2

/-- **Galois degree bound for all Puiseux branches jointly (finiteness and divisibility of `n!`).**
The intermediate field generated over `K₀` by all coefficients of any family `y : ι → K̄⸨X⸩` of
Laurent roots of `bivariateLift E f` is finite-dimensional over `K₀`, and its degree divides
`f.natDegree!`. -/
theorem finiteDimensional_and_finrank_adjoin_all_branch_coeffs_dvd_factorial {E : ℕ+}
    {f : K₀[X][Y]} (hf : f ≠ 0) {ι : Type*} {y : ι → Kbar⸨X⸩}
    (hy : ∀ i,
      (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot (y i)) :
    FiniteDimensional K₀
        (IntermediateField.adjoin K₀ {x : Kbar | ∃ (i : ι) (k : ℤ), x = (y i).coeff k}) ∧
      Module.finrank K₀
        (IntermediateField.adjoin K₀ {x : Kbar | ∃ (i : ι) (k : ℤ), x = (y i).coeff k}) ∣
        f.natDegree.factorial := by
  classical
  let _ : IsGalois K₀ (algebraicClosure K₀ Kbar) := isGalois_algebraicClosure K₀ Kbar
  let yA : ι → (algebraicClosure K₀ Kbar)⸨X⸩ := fun i ↦ liftRootToAlgClosure hf (y i) (hy i)
  let fA := bivariateLift E
    (f.map (Polynomial.mapRingHom (algebraMap K₀ (algebraicClosure K₀ Kbar))))
  have hfA0 : fA ≠ 0 := (bivariateLift_eq_zero_iff E).not.mpr
    ((Polynomial.map_ne_zero_iff (Polynomial.map_injective _
      (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective)).mpr hf)
  let R := fA.roots.toFinset
  let LA : IntermediateField K₀ (algebraicClosure K₀ Kbar) :=
    IntermediateField.adjoin K₀
      {c : algebraicClosure K₀ Kbar | ∃ (i : ι) (k : ℤ), c = (yA i).coeff k}
  have hLmap : LA.map (algebraicClosure K₀ Kbar).val =
      IntermediateField.adjoin K₀ {x : Kbar | ∃ (i : ι) (k : ℤ), x = (y i).coeff k} := by
    rw [IntermediateField.adjoin_map]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, IntermediateField.coe_val]
    exact ⟨fun ⟨c, ⟨i, k, hk⟩, hx⟩ ↦ ⟨i, k, by rw [← hx, hk]; rfl⟩,
      fun ⟨i, k, hk⟩ ↦ ⟨(yA i).coeff k, ⟨i, k, rfl⟩, by rw [hk]; rfl⟩⟩
  have hmemR : ∀ σ : Gal((algebraicClosure K₀ Kbar)/K₀),
      ∀ z ∈ R, galoisActSeries σ z ∈ R := by
    intro σ z hz; dsimp only [R] at hz ⊢; rw [Multiset.mem_toFinset, mem_roots hfA0] at hz ⊢
    have hact := (hz : fA.IsRoot z).map (galoisActSeries σ).toRingHom
    dsimp only [fA] at hact ⊢; rw [galoisActSeries_fixes_poly f σ] at hact; exact hact.eq_zero
  let ρ : Gal((algebraicClosure K₀ Kbar)/K₀) →* Equiv.Perm R :=
    { toFun := fun σ ↦
        { toFun := fun z ↦ ⟨galoisActSeries σ z, hmemR σ z z.2⟩
          invFun := fun z ↦ ⟨galoisActSeries σ⁻¹ z, hmemR σ⁻¹ z z.2⟩
          left_inv := fun z ↦ Subtype.ext (HahnSeries.ext (_root_.funext fun k ↦ by
            rw [coeff_galoisActSeries, coeff_galoisActSeries]; exact σ.symm_apply_apply _))
          right_inv := fun z ↦ Subtype.ext (HahnSeries.ext (_root_.funext fun k ↦ by
            rw [coeff_galoisActSeries, coeff_galoisActSeries]; exact σ.apply_symm_apply _)) }
      map_one' := by ext z k; simp [galoisActSeries]
      map_mul' := fun σ τ ↦ by ext z k; simp [galoisActSeries] }
  have hker : ρ.ker ≤ LA.fixingSubgroup := by
    intro σ hσ; rw [MonoidHom.mem_ker] at hσ; rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx; dsimp only [LA] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem c hc =>
      rcases hc with ⟨i, k, rfl⟩
      have hyAi : yA i ∈ R := by
        dsimp only [R]; rw [Multiset.mem_toFinset, mem_roots hfA0]
        exact (isRoot_liftRootToAlgClosure hf (y i) (hy i)).eq_zero
      have hact := congrArg (fun p : Equiv.Perm R ↦
        ((p ⟨yA i, hyAi⟩ : R) : (algebraicClosure K₀ Kbar)⸨X⸩).coeff k) hσ
      simpa [ρ, galoisActSeries] using hact
    | algebraMap r => exact AlgEquiv.commutes σ r
    | add _ _ _ _ ha hb | mul _ _ _ _ ha hb => simp [ha, hb]
    | inv _ _ ha => simp [ha]
  have hker_dvd : ρ.ker.index ∣ R.card.factorial := by
    rw [Subgroup.index_ker]
    calc Nat.card ρ.range ∣ Nat.card (Equiv.Perm R) := Subgroup.card_subgroup_dvd_card ρ.range
      _ = R.card.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hRdeg : R.card ≤ f.natDegree := by
    have hdeg : fA.natDegree = f.natDegree := by
      rw [natDegree_bivariateLift, natDegree_map_eq_of_injective
        (Polynomial.map_injective _ (algebraMap K₀ (algebraicClosure K₀ Kbar)).injective)]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fA).trans_eq hdeg)
  have hdvd : LA.fixingSubgroup.index ∣ f.natDegree.factorial :=
    (Subgroup.index_dvd_of_le hker).trans (hker_dvd.trans (Nat.factorial_dvd_factorial hRdeg))
  rw [← hLmap]; exact finrank_map_algClosure_of_index_dvd LA f.natDegree.factorial_pos hdvd

/-- **Galois degree bound for all Puiseux branches jointly (`≤ n!`).** -/
theorem finrank_adjoin_all_branch_coeffs_le {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    {ι : Type*} {y : ι → Kbar⸨X⸩}
    (hy : ∀ i,
      (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot (y i)) :
    Module.finrank K₀
        (IntermediateField.adjoin K₀ {x : Kbar | ∃ (i : ι) (k : ℤ), x = (y i).coeff k}) ≤
      f.natDegree.factorial :=
  Nat.le_of_dvd f.natDegree.factorial_pos
    (finiteDimensional_and_finrank_adjoin_all_branch_coeffs_dvd_factorial hf hy).2
/-- **Galois degree bound for all Puiseux branches jointly (`≤ n ^ n`).** -/
theorem finrank_adjoin_all_branch_coeffs_le_pow {E : ℕ+} {f : K₀[X][Y]} (hf : f ≠ 0)
    {ι : Type*} {y : ι → Kbar⸨X⸩}
    (hy : ∀ i,
      (bivariateLift E (f.map (Polynomial.mapRingHom (algebraMap K₀ Kbar)))).IsRoot (y i)) :
    Module.finrank K₀
        (IntermediateField.adjoin K₀ {x : Kbar | ∃ (i : ι) (k : ℤ), x = (y i).coeff k}) ≤
      f.natDegree ^ f.natDegree :=
  (finrank_adjoin_all_branch_coeffs_le hf hy).trans (Nat.factorial_le_pow f.natDegree)

end GaloisBounds

/-! ### Concrete witnesses -/

section Witnesses
open TauCeti (Place)
open TauCeti.Place (adicOfIrreducible isUniformizer_adicOfIrreducible)

/-- **Concrete witness (`y^2 - X` at `ξ = 0`, `e = 2`).** Over any field `K` of characteristic
zero, `f = Y^2 - C X` splits at level `e = 2 = 2!` into the two distinct Laurent
branches `±u` (`single 1 1` and `-single 1 1`), and at the `X`-adic place of `RatFunc K` with
`x = RatFunc.X ^ 2` and `y = RatFunc.X`, we have `P.ord (x - 0) = 2` and `P.laurentSeriesExpansion`
sends `y ↦ u`, `x ↦ u ^ 2`. -/
theorem puiseux_witness_sq_sub_X (K : Type*) [Field K] [CharZero K] :
    let f : K[X][Y] := Y ^ 2 - Polynomial.C Polynomial.X
    f.natDegree = 2 ∧
      bivariateLift (2 : ℕ+) f =
        (Polynomial.X - Polynomial.C (single (1 : ℤ) (1 : K))) *
          (Polynomial.X - Polynomial.C (-single (1 : ℤ) (1 : K))) ∧
      (single (1 : ℤ) (1 : K) ≠ -single (1 : ℤ) (1 : K)) ∧
      let P : Place K (RatFunc K) := adicOfIrreducible Polynomial.irreducible_X
      let x : RatFunc K := RatFunc.X ^ 2
      let y : RatFunc K := RatFunc.X
      P.degree = 1 ∧
      P.ord (x - algebraMap K (RatFunc K) 0) = 2 ∧
      f.aevalAeval x y = 0 ∧
      ∃ ht : P.ord y = 1,
        P.laurentSeriesExpansion (by simp [P]) ht y = single (1 : ℤ) 1 ∧
        P.laurentSeriesExpansion (by simp [P]) ht x = single (2 : ℤ) 1 := by
  intro f
  have hdeg : f.natDegree = 2 := by simp [f]
  have hfac : bivariateLift (2 : ℕ+) f =
      (Polynomial.X - Polynomial.C (single (1 : ℤ) (1 : K))) *
        (Polynomial.X - Polynomial.C (-single (1 : ℤ) (1 : K))) := by
    simp only [f, bivariateLift_def, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      algebraMap_hahnSeries_apply, Polynomial.coe_X, ofPowerSeries_X, expand_single]
    rw [show single ((((2 : ℕ+) : ℕ) : ℤ) * 1) (1 : K) = single (1 : ℤ) 1 ^ 2 by
      rw [single_pow, one_pow, nsmul_eq_mul]; norm_num]
    simp only [sq, map_neg, map_mul]; ring
  have hne : single (1 : ℤ) (1 : K) ≠ -single (1 : ℤ) (1 : K) := by
    intro h; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 1) h
    simp only [coeff_single_same, HahnSeries.coeff_neg] at hc
    exact two_ne_zero (by linear_combination hc : (2 : K) = 0)
  let P : Place K (RatFunc K) := adicOfIrreducible Polynomial.irreducible_X
  have hP1 : P.degree = 1 := by simp [P]
  have hordy : P.ord (RatFunc.X : RatFunc K) = 1 := by
    rw [← P.isUniformizer_iff_ord_eq_one, ← RatFunc.algebraMap_X]
    exact isUniformizer_adicOfIrreducible Polynomial.irreducible_X
  have hordx : P.ord ((RatFunc.X : RatFunc K) ^ 2 - algebraMap K (RatFunc K) 0) = 2 := by
    rw [map_zero, sub_zero, P.ord_pow, hordy]; ring
  refine ⟨hdeg, hfac, hne, hP1, hordx, by simp [f], hordy,
    P.laurentSeriesExpansion_uniformizer hP1 hordy, ?_⟩
  rw [map_pow, P.laurentSeriesExpansion_uniformizer hP1 hordy, single_pow, one_pow]; simp

/-- **Concrete witness (`X * y - 1` at `ξ = 0`, illustrating the `(x - ξ)⁻¹` pole).** For
`f = C X * Y - 1 : K[X][Y]` (`m = 1`), the unique Laurent root at `e = 1` is `z = X⁻¹`,
which does not lie in `K⟦X⟧` while `X * z = 1 ∈ K⟦X⟧`. In the function field `RatFunc K` at the
`X`-adic place `P`, `x = RatFunc.X` and `y = RatFunc.X⁻¹` satisfy `P.ord x = 1`, `P.ord y = -1`,
and `P.laurentSeriesExpansion` sends `y ↦ X⁻¹`. -/
theorem puiseux_witness_X_mul_sub_one (K : Type*) [Field K] :
    let f : K[X][Y] := Polynomial.C Polynomial.X * Y - 1
    f ≠ 0 ∧ (∀ j, (f.coeff j).natDegree ≤ 1) ∧
      (bivariateLift (1 : ℕ+) f).IsRoot (single (-1 : ℤ) (1 : K)) ∧
      single (1 : ℤ) (1 : K) * single (-1 : ℤ) (1 : K) ∈
        Set.range (HahnSeries.ofPowerSeries ℤ K) ∧
      single (-1 : ℤ) (1 : K) ∉ Set.range (HahnSeries.ofPowerSeries ℤ K) ∧
      let P : Place K (RatFunc K) := adicOfIrreducible Polynomial.irreducible_X
      P.degree = 1 ∧
      P.ord (RatFunc.X - algebraMap K (RatFunc K) 0) = 1 ∧
      P.ord (RatFunc.X : RatFunc K)⁻¹ = -1 ∧
      f.aevalAeval (RatFunc.X : RatFunc K) (RatFunc.X : RatFunc K)⁻¹ = 0 ∧
      ∃ ht : P.ord (RatFunc.X : RatFunc K) = 1,
        P.laurentSeriesExpansion (by simp [P]) ht (RatFunc.X : RatFunc K)⁻¹ =
          single (-1 : ℤ) 1 := by
  intro f
  have hf0 : f ≠ 0 := fun h ↦ by simpa [f] using congrArg (fun p : K[X][Y] ↦ p.coeff 0) h
  have hm : ∀ j, (f.coeff j).natDegree ≤ 1 := fun j ↦ by
    dsimp only [f]; rcases j with _ | _ | j <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have hroot : (bivariateLift (1 : ℕ+) f).IsRoot (single (-1 : ℤ) (1 : K)) := by
    rw [isRoot_bivariateLift_iff_aevalAeval_eq_zero]; dsimp only [f]; simp
  have hnotmem : single (-1 : ℤ) (1 : K) ∉ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
    rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]; push Not; exact ⟨-1, by omega, by simp⟩
  let P : Place K (RatFunc K) := adicOfIrreducible Polynomial.irreducible_X
  have hP1 : P.degree = 1 := by simp [P]
  have hordx : P.ord (RatFunc.X : RatFunc K) = 1 := by
    rw [← P.isUniformizer_iff_ord_eq_one, ← RatFunc.algebraMap_X]
    exact isUniformizer_adicOfIrreducible Polynomial.irreducible_X
  refine ⟨hf0, hm, hroot, ⟨1, by simp⟩, hnotmem, hP1, by simpa using hordx,
    by rw [P.ord_inv, hordx], by simp [f, RatFunc.X_ne_zero], hordx, ?_⟩
  rw [map_inv₀, P.laurentSeriesExpansion_uniformizer hP1 hordx, HahnSeries.inv_single, inv_one]
end Witnesses
end PaperLib.Polynomial
