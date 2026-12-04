module

public import PaperLib.FieldTheory.Minpoly.Tschirnhaus
public import PaperLib.RingTheory.Jacobian.PolyMap
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX
import TauCeti.RingTheory.AdjoinRoot.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultant Elimination Power Formulas and the Adjamagbo–van den Essen Inversion Criterion

This module establishes resultant power laws for univariate and bivariate polynomial elimination
and proves the two-dimensional Adjamagbo–van den Essen resultant criterion for polynomial
invertibility:

1. **Weierstrass–Hejmej–García-Barroso–Gwoździewicz univariate resultant power formula**:
   `resultant (f.map C) (g.map C - C X) = (-1) ^ f.natDegree * f.tschirnhausPolynomial g` over any
   commutative ring `R`, and over a field `k` with `f : k[X]` monic irreducible and
   `β := AdjoinRoot.mk f g` it equals `((-1) ^ f.natDegree * minpoly k β) ^ [AdjoinRoot f : k⟮β⟯]`.
2. **Abhyankar–McKay–Wang bivariate resultant power formula**: for `f, g : k[X]` over a field `k`
   not both constant, `resultant (subMvX f 0) (subMvX g 1) = C α * m ^ l` with `α : kˣ`,
   `m : MvPolynomial (Fin 2) k` irreducible, and `l = [RatFunc k : k(f(X), g(X))] > 0`.
3. **Bivariate elimination resultants and the Adjamagbo–van den Essen inversion criterion**:
   defining `toPolyY`, `toPolyX`, `IsYMonicLeading`, `resultantY`, and `resultantX`, a map
   `f : Fin 2 → MvPolynomial (Fin 2) k` has a polynomial inverse iff `resultantY (f 0) (f 1)` and
   `resultantX (f 0) (f 1)` are `kˣ`-multiples of `X - C g₁` and `X - C g₂` (`f⁻¹ = ![g₁, g₂]`).
4. **Concrete witnesses and exponent-sharpness counterexample**: explicit shear computations on
   `![X 0 + X 1 ^ 2, X 1]` over `ℚ` and a (standard Lean axioms) `RatFunc ℚ` witness separating
   `[AdjoinRoot f : k⟮AdjoinRoot.mk f g⟯] = 2` from `[RatFunc k : k(f, g)] = 1`.

## Main declarations

- `Polynomial.resultant_map_C_sub_C_X_eq_tschirnhausPolynomial`,
  `Polynomial.irreducible_neg_one_pow_natDegree_mul_minpoly_mk`,
  `Polynomial.resultant_map_C_sub_C_X_eq_pow_minpoly`,
  `Polynomial.exists_irreducible_pow_resultant_map_C_sub_C_X`: univariate resultant power law.
- `MvPolynomial.toPolyY`, `MvPolynomial.toPolyYEquiv`, `MvPolynomial.toPolyX`,
  `MvPolynomial.toPolyXEquiv`, `MvPolynomial.toPolyX_eq_toPolyY_rename_swap`,
  `MvPolynomial.IsYMonicLeading`, `MvPolynomial.isYMonicLeading_iff_coeff`: bivariate `R[X][X]`
  conversions and `y`-monic leading normal form.
- `Polynomial.subMvX`, `Polynomial.subMvX_def`, `Polynomial.natDegree_subMvX`,
  `Polynomial.exists_irreducible_resultant_subMvX_eq_C_mul_pow`: Abhyankar–McKay–Wang power law.
- `MvPolynomial.resultantY`, `MvPolynomial.resultantX`,
  `MvPolynomial.resultantX_eq_resultantY_swap`, `MvPolynomial.resultantY_eval₂_eq`,
  `MvPolynomial.isPolyInverse_of_resultantY_resultantX`,
  `MvPolynomial.exists_resultantY_resultantX_of_isPolyInverse`,
  `MvPolynomial.hasPolyInverse_fin_two_iff_resultant`: Adjamagbo–van den Essen criterion.
- `MvPolynomial.isYMonicLeading_shearRat`,
  `MvPolynomial.not_isYMonicLeading_X_zero_sq_add_X_one_rat`, `MvPolynomial.resultantY_shearRat`,
  `MvPolynomial.resultantX_shearRat`, `MvPolynomial.isPolyInverse_shearRat`,
  `Polynomial.resultant_exponent_ne_ratFunc_finrank_witness`: shear and sharpness witnesses.
-/

public section

open IntermediateField
open scoped Polynomial

/-! ### 1. Univariate Resultant Sign Bridge and `AdjoinRoot` Power Formula -/

namespace Polynomial

section UnivariateSignBridge

variable {R : Type*} [CommRing R]

private lemma neg_one_pow_mul_pow {S : Type*} [Ring S] (m l : ℕ) :
    ((-1 : S) ^ (m * l)) ^ l = (-1 : S) ^ (m * l) := by
  rcases Nat.even_or_odd l with hl | hl
  · rw [(hl.mul_left m).neg_one_pow, one_pow]
  · rw [pow_right_comm, hl.neg_one_pow]

/-- Over any commutative ring `R`, the resultant in `X` of `f(X)` and `g(X) - Y` equals
`(-1) ^ f.natDegree` times the Tschirnhaus transform `f.tschirnhausPolynomial g`. -/
theorem resultant_map_C_sub_C_X_eq_tschirnhausPolynomial (f g : R[X]) :
    resultant (f.map C) (g.map C - C X : R[X][X]) =
      (-1) ^ f.natDegree * f.tschirnhausPolynomial g := by
  have hneg : (g.map C - C X : R[X][X]) = -(C X - g.map C) := by ring
  have hdeg : (g.map C - C X : R[X][X]).natDegree = (C X - g.map C : R[X][X]).natDegree := by
    rw [hneg, natDegree_neg]
  have hmul : (g.map C - C X : R[X][X]) = C (-1 : R[X]) * (C X - g.map C) := by
    rw [C_neg, C_1, neg_one_mul, hneg]
  rw [tschirnhausPolynomial_def]
  change resultant (f.map C) (g.map C - C X : R[X][X]) (f.map C).natDegree
    (g.map C - C X : R[X][X]).natDegree = _
  rw [hdeg, hmul, resultant_C_mul_right, natDegree_map_eq_of_injective C_injective]

end UnivariateSignBridge

section UnivariatePowerLaw

variable {k : Type*} [Field k]

/-- For an irreducible polynomial `f : k[X]` over a field `k` and any `g : k[X]`, multiplying
`minpoly k (AdjoinRoot.mk f g)` by `(-1) ^ f.natDegree` yields an irreducible polynomial in
`k[X]`. -/
theorem irreducible_neg_one_pow_natDegree_mul_minpoly_mk {f : k[X]} (hf : Irreducible f)
    (g : k[X]) :
    Irreducible ((-1) ^ f.natDegree * minpoly k (AdjoinRoot.mk f g)) :=
  (associated_unit_mul_left _ _ (isUnit_one.neg.pow f.natDegree)).symm.irreducible
    (AdjoinRoot.irreducible_minpoly_mk g hf)

/-- **Weierstrass–Hejmej–García-Barroso–Gwoździewicz Resultant Power Formula**: over a field `k`,
for a monic irreducible polynomial `f : k[X]` and any `g : k[X]`, setting `β := AdjoinRoot.mk f g`,
`resultant (f.map C) (g.map C - C X)` equals `((-1) ^ f.natDegree * minpoly k β)` raised to the
field extension degree `Module.finrank k⟮β⟯ (AdjoinRoot f)`. -/
theorem resultant_map_C_sub_C_X_eq_pow_minpoly {f : k[X]} (hf : f.Monic)
    [Fact (Irreducible f)] (g : k[X]) :
    resultant (f.map C) (g.map C - C X : k[X][X]) =
      ((-1) ^ f.natDegree * minpoly k (AdjoinRoot.mk f g)) ^
        Module.finrank k⟮AdjoinRoot.mk f g⟯ (AdjoinRoot f) := by
  have : FiniteDimensional k (AdjoinRoot f) := hf.finite_adjoinRoot
  let β : AdjoinRoot f := AdjoinRoot.mk f g
  let l : ℕ := Module.finrank k⟮β⟯ (AdjoinRoot f)
  have hts : f.tschirnhausPolynomial g = minpoly k β ^ l := by
    have hpow := minpoly.tschirnhausPolynomial_eq_pow_of_adjoin_eq_top
      (IntermediateField.adjoin_root_eq_top f) g
    rwa [AdjoinRoot.minpoly_root_of_monic hf, AdjoinRoot.aeval_eq] at hpow
  have hdeg : (minpoly k β).natDegree * l = f.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β),
      Module.finrank_mul_finrank k k⟮β⟯ (AdjoinRoot f),
      (AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  rw [resultant_map_C_sub_C_X_eq_tschirnhausPolynomial, hts, mul_pow, ← hdeg,
    neg_one_pow_mul_pow]

/-- Over a field `k`, for any monic irreducible `f : k[X]` and any `g : k[X]`, the elimination
resultant `resultant (f.map C) (g.map C - C X)` is a positive power of an irreducible polynomial
in `k[X]`. -/
theorem exists_irreducible_pow_resultant_map_C_sub_C_X {f : k[X]} (hf : f.Monic)
    (hf_irr : Irreducible f) (g : k[X]) :
    ∃ (q : k[X]) (l : ℕ), Irreducible q ∧ 0 < l ∧
      resultant (f.map C) (g.map C - C X : k[X][X]) = q ^ l := by
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  have : FiniteDimensional k (AdjoinRoot f) := hf.finite_adjoinRoot
  exact ⟨(-1) ^ f.natDegree * minpoly k (AdjoinRoot.mk f g),
    Module.finrank k⟮AdjoinRoot.mk f g⟯ (AdjoinRoot f),
    irreducible_neg_one_pow_natDegree_mul_minpoly_mk hf_irr g,
    Module.finrank_pos, resultant_map_C_sub_C_X_eq_pow_minpoly hf g⟩

end UnivariatePowerLaw

end Polynomial

/-! ### 2. Bivariate Variable Conversions and `y`-Monic Leading Normal Form -/

namespace MvPolynomial

section BivariateConversions

variable {R : Type*} [CommRing R]

/-- View `p : MvPolynomial (Fin 2) R` as a polynomial in the second variable `X 1` (`y`) with
coefficients in `R[X]` (where `X 0` becomes `Polynomial.X`). -/
@[expose]
noncomputable def toPolyY (p : MvPolynomial (Fin 2) R) : R[X][X] :=
  aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → R[X][X]) p

/-- Definitional expansion of `MvPolynomial.toPolyY`. -/
theorem toPolyY_def (p : MvPolynomial (Fin 2) R) :
    toPolyY p = aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → R[X][X]) p := rfl

@[simp, grind =]
theorem toPolyY_C (r : R) :
    toPolyY (C r : MvPolynomial (Fin 2) R) = Polynomial.C (Polynomial.C r) := aeval_C _ r

@[simp, grind =]
theorem toPolyY_X_zero : toPolyY (X 0 : MvPolynomial (Fin 2) R) = Polynomial.C Polynomial.X := by
  simp [toPolyY_def]

@[simp, grind =]
theorem toPolyY_X_one : toPolyY (X 1 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [toPolyY_def]

/-- `R`-algebra equivalence `MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X]` sending `X 0 ↦ C X` and
`X 1 ↦ X`. -/
@[expose]
noncomputable def toPolyYEquiv : MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  AlgEquiv.ofAlgHom (aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → R[X][X]))
    (Polynomial.aevalAeval (X 0) (X 1))
    (Polynomial.algHom_ext' (Polynomial.algHom_ext <| by simp) (by simp))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)

@[simp]
theorem toPolyYEquiv_apply (p : MvPolynomial (Fin 2) R) : toPolyYEquiv p = toPolyY p := rfl

@[simp]
theorem toPolyYEquiv_symm_C (p : R[X]) :
    toPolyYEquiv.symm (Polynomial.C p) = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) p := by
  simp [toPolyYEquiv, Polynomial.aeval_def, Polynomial.eval_map]

@[simp]
theorem toPolyYEquiv_symm_X :
    toPolyYEquiv.symm (Polynomial.X : R[X][X]) = (X 1 : MvPolynomial (Fin 2) R) := by
  simp [toPolyYEquiv]

private lemma eval₂_eval₂RingHom_toPolyY {S : Type*} [CommRing S] (φ : R →+* S) (x y : S)
    (p : MvPolynomial (Fin 2) R) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom φ x) y (toPolyY p) = eval₂ φ ![x, y] p := by
  let lhs : MvPolynomial (Fin 2) R →+* S :=
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ x) y).comp toPolyYEquiv.toRingHom
  have h : lhs = eval₂Hom φ ![x, y] :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [lhs]) (fun i ↦ by fin_cases i <;> simp [lhs])
  exact RingHom.congr_fun h p

private lemma map_mapRingHom_toPolyY {S : Type*} [CommRing S] (φ : R →+* S)
    (p : MvPolynomial (Fin 2) R) :
    (toPolyY p).map (Polynomial.mapRingHom φ) = toPolyY (p.map φ) := by
  let lhs : MvPolynomial (Fin 2) R →+* S[X][X] :=
    (Polynomial.mapRingHom (Polynomial.mapRingHom φ)).comp toPolyYEquiv.toRingHom
  let rhs : MvPolynomial (Fin 2) R →+* S[X][X] := toPolyYEquiv.toRingHom.comp (MvPolynomial.map φ)
  have h : lhs = rhs := MvPolynomial.ringHom_ext (fun r ↦ by simp [lhs, rhs])
    (fun i ↦ by fin_cases i <;> simp [lhs, rhs])
  exact RingHom.congr_fun h p

/-- View `p : MvPolynomial (Fin 2) R` as a polynomial in the first variable `X 0` (`x`) with
coefficients in `R[X]` (where `X 1` becomes `Polynomial.X`). -/
@[expose]
noncomputable def toPolyX (p : MvPolynomial (Fin 2) R) : R[X][X] :=
  aeval (![Polynomial.X, Polynomial.C Polynomial.X] : Fin 2 → R[X][X]) p

/-- Definitional expansion of `MvPolynomial.toPolyX`. -/
theorem toPolyX_def (p : MvPolynomial (Fin 2) R) :
    toPolyX p = aeval (![Polynomial.X, Polynomial.C Polynomial.X] : Fin 2 → R[X][X]) p := rfl

@[simp, grind =]
theorem toPolyX_C (r : R) :
    toPolyX (C r : MvPolynomial (Fin 2) R) = Polynomial.C (Polynomial.C r) := aeval_C _ r

@[simp, grind =]
theorem toPolyX_X_zero : toPolyX (X 0 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [toPolyX_def]

@[simp, grind =]
theorem toPolyX_X_one : toPolyX (X 1 : MvPolynomial (Fin 2) R) = Polynomial.C Polynomial.X := by
  simp [toPolyX_def]

/-- Swapping `X 0` and `X 1` intertwines `toPolyX` and `toPolyY`. -/
theorem toPolyX_eq_toPolyY_rename_swap (p : MvPolynomial (Fin 2) R) :
    toPolyX p = toPolyY (rename (Equiv.swap (0 : Fin 2) 1) p) := by
  rw [toPolyY_def, toPolyX_def, aeval_rename]
  congr 1; ext i; fin_cases i <;> simp

/-- `R`-algebra equivalence `MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X]` sending `X 0 ↦ X` and
`X 1 ↦ C X`. -/
@[expose]
noncomputable def toPolyXEquiv : MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  (renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans toPolyYEquiv

@[simp]
theorem toPolyXEquiv_apply (p : MvPolynomial (Fin 2) R) :
    toPolyXEquiv p = toPolyX p := (toPolyX_eq_toPolyY_rename_swap p).symm

private lemma symm_pair_apply_zero (a b : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 0 = a :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![a, b]) 0

private lemma symm_pair_apply_one (a b : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 1 = b :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![a, b]) 1

private lemma coeff_coeff_toPolyY (p : MvPolynomial (Fin 2) R) (a b : ℕ) :
    ((toPolyY p).coeff b).coeff a = p.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [toPolyY_def, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.algebraMap_apply, ← Polynomial.C_pow]
    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hb
    · subst hb
      rw [Polynomial.coeff_C_mul_X_pow, coeff_monomial]
      refine if_congr ⟨fun ha ↦ ?_, fun hm ↦ ?_⟩ rfl rfl
      · subst ha; ext i; fin_cases i
        · exact (symm_pair_apply_zero _ _).symm
        · exact (symm_pair_apply_one _ _).symm
      · exact ((congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hm).trans (symm_pair_apply_zero a (m 1))).symm
    · rw [Polynomial.coeff_zero, coeff_monomial, eq_comm, ite_eq_right_iff]
      exact fun hm ↦ absurd ((congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hm).trans
        (symm_pair_apply_one a b)).symm hb
  | add p₁ p₂ hp₁ hp₂ =>
    rw [← toPolyYEquiv_apply, map_add, toPolyYEquiv_apply, toPolyYEquiv_apply,
      Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]

private lemma add_le_totalDegree_of_coeff_ne_zero {p : MvPolynomial (Fin 2) R} {a b : ℕ}
    (hne : p.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) ≠ 0) :
    a + b ≤ p.totalDegree := by
  have hle := le_totalDegree (mem_support_iff.mpr hne)
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, symm_pair_apply_zero,
    symm_pair_apply_one] at hle

private lemma natDegree_toPolyY_le_totalDegree (p : MvPolynomial (Fin 2) R) :
    (toPolyY p).natDegree ≤ p.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun b hb ↦ ?_
  ext a
  rw [Polynomial.coeff_zero, coeff_coeff_toPolyY]
  by_contra hne
  have := add_le_totalDegree_of_coeff_ne_zero hne
  omega

private lemma coeff_totalDegree_toPolyY (p : MvPolynomial (Fin 2) R) :
    (toPolyY p).coeff p.totalDegree =
      Polynomial.C (p.coeff (Finsupp.equivFunOnFinite.symm ![0, p.totalDegree])) := by
  ext a
  rw [coeff_coeff_toPolyY, Polynomial.coeff_C]
  split_ifs with ha
  · subst ha; rfl
  · by_contra hne
    have := add_le_totalDegree_of_coeff_ne_zero hne
    omega

/-- A bivariate polynomial `p : MvPolynomial (Fin 2) R` is in *`y`-monic leading normal form* if
`toPolyY p` is monic in `y` (`X 1`) of degree equal to the total degree `p.totalDegree`. -/
def IsYMonicLeading (p : MvPolynomial (Fin 2) R) : Prop :=
  (toPolyY p).Monic ∧ (toPolyY p).natDegree = p.totalDegree

/-- Definitional expansion of `MvPolynomial.IsYMonicLeading`. -/
theorem isYMonicLeading_def (p : MvPolynomial (Fin 2) R) :
    IsYMonicLeading p ↔ (toPolyY p).Monic ∧ (toPolyY p).natDegree = p.totalDegree := Iff.rfl

/-- Over any nontrivial commutative ring `R`, `p : MvPolynomial (Fin 2) R` satisfies
`IsYMonicLeading p` if and only if the pure `X 1 ^ p.totalDegree` coefficient of `p` is `1`. -/
theorem isYMonicLeading_iff_coeff [Nontrivial R] (p : MvPolynomial (Fin 2) R) :
    IsYMonicLeading p ↔
      p.coeff (Finsupp.equivFunOnFinite.symm ![0, p.totalDegree]) = 1 := by
  rw [isYMonicLeading_def]
  constructor
  · rintro ⟨hmon, hdeg⟩
    have hlc : (toPolyY p).coeff p.totalDegree = 1 := by
      rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
    rw [coeff_totalDegree_toPolyY] at hlc
    simpa using congrArg (fun q : R[X] ↦ q.coeff 0) hlc
  · intro hc
    have hcoeff : (toPolyY p).coeff p.totalDegree = 1 := by
      rw [coeff_totalDegree_toPolyY, hc, Polynomial.C_1]
    have hdeg : (toPolyY p).natDegree = p.totalDegree :=
      le_antisymm (natDegree_toPolyY_le_totalDegree p)
        (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ one_ne_zero))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff], hdeg⟩

end BivariateConversions

end MvPolynomial

/-! ### 3. Abhyankar–McKay–Wang Bivariate Resultant Power Formula -/

namespace Polynomial

section SubMvX

variable {R : Type*} [CommRing R]

/-- Lift a univariate polynomial `f : R[X]` to `f(T) - X i` in `(MvPolynomial (Fin 2) R)[X]`, where
the coefficients of `f` become constants in `MvPolynomial (Fin 2) R` and `X i` (`i = 0` for `u`,
`i = 1` for `v`) is subtracted from the constant term. -/
@[expose]
noncomputable def subMvX (f : R[X]) (i : Fin 2) : (MvPolynomial (Fin 2) R)[X] :=
  f.map MvPolynomial.C - Polynomial.C (MvPolynomial.X i)

/-- Definitional expansion of `Polynomial.subMvX`. -/
theorem subMvX_def (f : R[X]) (i : Fin 2) :
    subMvX f i = f.map MvPolynomial.C - Polynomial.C (MvPolynomial.X i) := rfl

/-- Subtracting the indeterminate `C (MvPolynomial.X i)` preserves `natDegree` for every
`f : R[X]`. -/
@[simp, grind =]
theorem natDegree_subMvX (f : R[X]) (i : Fin 2) :
    (subMvX f i).natDegree = f.natDegree := by
  nontriviality R
  rw [subMvX_def, natDegree_sub_C,
    natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 2) R)]

end SubMvX

section McKayWang

open algebraAdjoinAdjoin

variable {k : Type*} [Field k]

private lemma ratFunc_finrank_adjoin_polynomial (h : k[X]) :
    Module.finrank k⟮algebraMap k[X] (RatFunc k) h⟯ (RatFunc k) = h.natDegree := by
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_one, Nat.max_zero]

private lemma ratFunc_ne_C_of_natDegree_pos {h : k[X]} (hh : 0 < h.natDegree) :
    ¬ ∃ c : k, algebraMap k[X] (RatFunc k) h = RatFunc.C c := by
  rintro ⟨c, hc⟩
  rw [← RatFunc.algebraMap_C] at hc
  have heq : h = C c := RatFunc.algebraMap_injective k hc
  simp [heq] at hh

private lemma minpoly_ratFunc_X_of_num_denom (fR : RatFunc k) (f : k[X])
    (hf_pos : 0 < f.natDegree) (hf_nc : ¬ ∃ c : k, fR = RatFunc.C c)
    (hf_num : fR.num = f) (hf_den : fR.denom = 1) :
    FiniteDimensional k⟮fR⟯ (RatFunc k) ∧
      (C (algebraMap k k⟮fR⟯ f.leadingCoeff⁻¹) *
        (f.map (algebraMap k k⟮fR⟯) - C (AdjoinSimple.gen k fR))).Monic ∧
      minpoly k⟮fR⟯ (RatFunc.X : RatFunc k) =
        C (algebraMap k k⟮fR⟯ f.leadingCoeff⁻¹) *
          (f.map (algebraMap k k⟮fR⟯) - C (AdjoinSimple.gen k fR)) := by
  have : FiniteDimensional k⟮fR⟯ (k⟮fR⟯)⟮(RatFunc.X : RatFunc k)⟯ :=
    adjoin.finiteDimensional (fR.isAlgebraic_adjoin_simple_X hf_nc).isIntegral
  have hfin : FiniteDimensional k⟮fR⟯ (RatFunc k) :=
    (RatFunc.IntermediateField.adjoinXEquiv k⟮fR⟯).toLinearEquiv.finiteDimensional
  let a : k := f.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf_pos)
  have hgen : algebraMap (Algebra.adjoin k {fR}) k⟮fR⟯
      ⟨fR, Algebra.self_mem_adjoin_singleton k fR⟩ = AdjoinSimple.gen k fR :=
    Subtype.ext (by simp [AdjoinSimple.gen])
  have hminX_raw : fR.minpolyX k⟮fR⟯ =
      f.map (algebraMap k k⟮fR⟯) - C (AdjoinSimple.gen k fR) := by
    simp [RatFunc.minpolyX, hf_num, hf_den, hgen]
  let μX : (k⟮fR⟯)[X] := C (algebraMap k k⟮fR⟯ a⁻¹) *
    (f.map (algebraMap k k⟮fR⟯) - C (AdjoinSimple.gen k fR))
  have hμX_monic : μX.Monic := by
    have hlc : (f.map (algebraMap k k⟮fR⟯) - C (AdjoinSimple.gen k fR)).leadingCoeff =
        algebraMap k k⟮fR⟯ a := by
      rw [leadingCoeff, natDegree_sub_C, natDegree_map, coeff_sub,
        coeff_C_of_ne_zero hf_pos.ne', sub_zero, coeff_map, ← leadingCoeff]
    rw [Monic, leadingCoeff, natDegree_C_mul (by simp [ha]), coeff_C_mul, ← leadingCoeff, hlc,
      ← map_mul, inv_mul_cancel₀ ha, map_one]
  have hμX_irr : Irreducible μX :=
    (associated_unit_mul_left _ _
      (isUnit_C.mpr ((algebraMap k k⟮fR⟯).isUnit_map (Ne.isUnit ha).inv))).symm.irreducible
      (hminX_raw ▸ fR.irreducible_minpolyX hf_nc)
  have h0 := fR.minpolyX_aeval_X
  rw [hminX_raw] at h0
  exact ⟨hfin, hμX_monic,
    (minpoly.eq_of_irreducible_of_monic hμX_irr (by simp [μX, h0]) hμX_monic).symm⟩

/-- **Abhyankar–McKay–Wang Resultant Power Formula**: over any field `k`, for polynomials
`f, g : k[X]` not both constant (`0 < f.natDegree ∨ 0 < g.natDegree`), let
`E := IntermediateField.adjoin k {algebraMap k[X] (RatFunc k) f, algebraMap k[X] (RatFunc k) g}`
and `l := Module.finrank E (RatFunc k)`. Then `0 < l` and there exist `α : kˣ` and an irreducible
polynomial `m : MvPolynomial (Fin 2) k` such that
`resultant (subMvX f 0) (subMvX g 1) = MvPolynomial.C (α : k) * m ^ l`. -/
theorem exists_irreducible_resultant_subMvX_eq_C_mul_pow {f g : k[X]}
    (hfg : 0 < f.natDegree ∨ 0 < g.natDegree) :
    let E : IntermediateField k (RatFunc k) :=
      IntermediateField.adjoin k {algebraMap k[X] (RatFunc k) f, algebraMap k[X] (RatFunc k) g}
    0 < Module.finrank E (RatFunc k) ∧
      ∃ (α : kˣ) (m : MvPolynomial (Fin 2) k),
        Irreducible m ∧
          resultant (subMvX f 0) (subMvX g 1) =
            MvPolynomial.C (α : k) * m ^ Module.finrank E (RatFunc k) := by
  let fR : RatFunc k := algebraMap k[X] (RatFunc k) f
  let gR : RatFunc k := algebraMap k[X] (RatFunc k) g
  let E : IntermediateField k (RatFunc k) := IntermediateField.adjoin k {fR, gR}
  change 0 < Module.finrank E (RatFunc k) ∧
    ∃ (α : kˣ) (m : MvPolynomial (Fin 2) k), Irreducible m ∧
      resultant (subMvX f 0) (subMvX g 1) =
        MvPolynomial.C (α : k) * m ^ Module.finrank E (RatFunc k)
  by_cases hf0 : f.natDegree = 0
  · have hg_pos : 0 < g.natDegree := hfg.resolve_left (by omega)
    let c₀ : k := f.coeff 0
    have hfC : f = C c₀ := eq_C_of_natDegree_eq_zero hf0
    have hfR_C : fR = algebraMap k (RatFunc k) c₀ := by
      change algebraMap k[X] (RatFunc k) f = _
      rw [hfC, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    have hE : E = k⟮gR⟯ := le_antisymm
      (adjoin_le_iff.mpr (by rintro x (rfl | rfl)
                             · exact hfR_C ▸ k⟮gR⟯.algebraMap_mem c₀
                             · exact mem_adjoin_simple_self k gR))
      (adjoin.mono k _ _ (Set.subset_insert _ _))
    have hl : Module.finrank E (RatFunc k) = g.natDegree := by
      rw [hE, ratFunc_finrank_adjoin_polynomial]
    refine ⟨hl ▸ hg_pos, (-1 : kˣ) ^ g.natDegree, MvPolynomial.X 0 - MvPolynomial.C c₀, ?_, ?_⟩
    · rw [← MulEquiv.irreducible_iff MvPolynomial.toPolyXEquiv.toMulEquiv]
      simpa [MvPolynomial.toPolyXEquiv_apply, map_sub] using irreducible_X_sub_C (C c₀ : k[X])
    · rw [hl]
      have hsub0 : subMvX f 0 = C (MvPolynomial.C c₀ - MvPolynomial.X 0) := by
        rw [subMvX_def, hfC, map_C, ← C_sub]
      change resultant (subMvX f 0) (subMvX g 1) (subMvX f 0).natDegree (subMvX g 1).natDegree = _
      rw [natDegree_subMvX, natDegree_subMvX, hf0, hsub0, resultant_C_zero_left]
      have hneg : MvPolynomial.C c₀ - MvPolynomial.X (0 : Fin 2) =
          MvPolynomial.C (-1 : k) * (MvPolynomial.X 0 - MvPolynomial.C c₀) := by
        rw [map_neg, map_one]; ring
      rw [hneg, mul_pow, ← map_pow]; simp
  · have hf_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hf0
    by_cases hg0 : g.natDegree = 0
    · let c₀ : k := g.coeff 0
      have hgC : g = C c₀ := eq_C_of_natDegree_eq_zero hg0
      have hgR_C : gR = algebraMap k (RatFunc k) c₀ := by
        change algebraMap k[X] (RatFunc k) g = _
        rw [hgC, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      have hE : E = k⟮fR⟯ := le_antisymm
        (adjoin_le_iff.mpr (by rintro x (rfl | rfl)
                               · exact mem_adjoin_simple_self k fR
                               · exact hgR_C ▸ k⟮fR⟯.algebraMap_mem c₀))
        (adjoin.mono k _ _ (by intro x hx; simp at hx; simp [hx]))
      have hl : Module.finrank E (RatFunc k) = f.natDegree := by
        rw [hE, ratFunc_finrank_adjoin_polynomial]
      refine ⟨hl ▸ hf_pos, (-1 : kˣ) ^ f.natDegree, MvPolynomial.X 1 - MvPolynomial.C c₀, ?_, ?_⟩
      · rw [← MulEquiv.irreducible_iff MvPolynomial.toPolyYEquiv.toMulEquiv]
        simpa [MvPolynomial.toPolyYEquiv_apply, map_sub] using irreducible_X_sub_C (C c₀ : k[X])
      · rw [hl]
        have hsub1 : subMvX g 1 = C (MvPolynomial.C c₀ - MvPolynomial.X 1) := by
          rw [subMvX_def, hgC, map_C, ← C_sub]
        change resultant (subMvX f 0) (subMvX g 1) (subMvX f 0).natDegree (subMvX g 1).natDegree = _
        rw [natDegree_subMvX, natDegree_subMvX, hg0, hsub1, resultant_C_zero_right]
        have hneg : MvPolynomial.C c₀ - MvPolynomial.X (1 : Fin 2) =
            MvPolynomial.C (-1 : k) * (MvPolynomial.X 1 - MvPolynomial.C c₀) := by
          rw [map_neg, map_one]; ring
        rw [hneg, mul_pow, ← map_pow]; simp
    · have hf_nc : ¬ ∃ c : k, fR = RatFunc.C c := ratFunc_ne_C_of_natDegree_pos hf_pos
      obtain ⟨_, hμX_monic, hmin_eq⟩ := minpoly_ratFunc_X_of_num_denom fR f hf_pos hf_nc
        (RatFunc.num_algebraMap f) (RatFunc.denom_algebraMap f)
      have hE_eq : ((k⟮fR⟯)⟮gR⟯).restrictScalars k = E := by
        rw [IntermediateField.restrictScalars_adjoin]
        refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
        · rintro x (hx | rfl)
          · exact adjoin.mono k _ _ (by intro y hy; simp at hy; simp [hy]) hx
          · exact subset_adjoin k {fR, gR} (by simp)
        · rintro x (rfl | rfl)
          · exact subset_adjoin k _ (Or.inl (mem_adjoin_simple_self k fR))
          · exact subset_adjoin k _ (Or.inr rfl)
      have hl_eq : Module.finrank E (RatFunc k) = Module.finrank (k⟮fR⟯)⟮gR⟯ (RatFunc k) := by
        rw [← hE_eq]; rfl
      have : FiniteDimensional (k⟮fR⟯)⟮gR⟯ (RatFunc k) := .right k⟮fR⟯ (k⟮fR⟯)⟮gR⟯ (RatFunc k)
      have hl_pos : 0 < Module.finrank E (RatFunc k) := hl_eq ▸ Module.finrank_pos
      let l : ℕ := Module.finrank (k⟮fR⟯)⟮gR⟯ (RatFunc k)
      let a : k := f.leadingCoeff
      have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf_pos)
      let μX : (k⟮fR⟯)[X] := C (algebraMap k k⟮fR⟯ a⁻¹) *
        (f.map (algebraMap k k⟮fR⟯) - C (AdjoinSimple.gen k fR))
      have htsK : μX.tschirnhausPolynomial (g.map (algebraMap k k⟮fR⟯)) =
          (minpoly k⟮fR⟯ gR) ^ l := by
        have hpow := minpoly.tschirnhausPolynomial_eq_pow_of_adjoin_eq_top
          (RatFunc.IntermediateField.adjoin_X k⟮fR⟯) (g.map (algebraMap k k⟮fR⟯))
        rwa [hmin_eq, aeval_map_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at hpow
      let F := RatFunc k
      let e : F ≃ₐ[k] k⟮fR⟯ :=
        RatFunc.algEquivOfTranscendental fR (fR.transcendental_of_ne_C hf_nc)
      let φ : k⟮fR⟯ →+* F := e.symm.toRingHom
      have hφ_alg : φ.comp (algebraMap k k⟮fR⟯) = algebraMap k F :=
        RingHom.ext fun c ↦ e.symm.commutes c
      have hφ_gen : φ (AdjoinSimple.gen k fR) = (RatFunc.X : F) :=
        RatFunc.algEquivOfTranscendental_symm_gen fR _
      let qF : F[X] := (minpoly k⟮fR⟯ gR).map φ
      have hqF_monic : qF.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral gR)).map φ
      have hqF_irr : Irreducible qF :=
        (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm.toRingEquiv).toMulEquiv).mpr
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral gR))
      let f_u : F[X] := f.map (algebraMap k F) - C (RatFunc.X : F)
      let gF : F[X] := g.map (algebraMap k F)
      have htsF : (C (algebraMap k F a⁻¹) * f_u).tschirnhausPolynomial gF = qF ^ l := by
        have hm := congrArg (Polynomial.map φ) htsK
        have hμF : μX.map φ = C (algebraMap k F a⁻¹) * f_u := by
          have ha' : φ (algebraMap k k⟮fR⟯ a) = algebraMap k F a := e.symm.commutes a
          simp [μX, f_u, Polynomial.map_map, hφ_alg, hφ_gen, ha']
        have hgF : (g.map (algebraMap k k⟮fR⟯)).map φ = gF := by
          simp [gF, Polynomial.map_map, hφ_alg]
        rwa [map_tschirnhausPolynomial hμX_monic, hμF, hgF, Polynomial.map_pow] at hm
      have hf_u_deg : f_u.natDegree = f.natDegree := by rw [natDegree_sub_C, natDegree_map]
      have hμF_deg : (C (algebraMap k F a⁻¹) * f_u).natDegree = f.natDegree := by
        rw [natDegree_C_mul (by simp [ha]), hf_u_deg]
      have hgF_deg : (gF.map C - C X : F[X][X]).natDegree = g.natDegree := by
        rw [natDegree_sub_C, natDegree_map_eq_of_injective C_injective, natDegree_map]
      have hres_μF :=
        resultant_map_C_sub_C_X_eq_tschirnhausPolynomial (C (algebraMap k F a⁻¹) * f_u) gF
      rw [hμF_deg, htsF] at hres_μF
      have hres_scale :
          resultant ((C (algebraMap k F a⁻¹) * f_u).map C) (gF.map C - C X : F[X][X]) =
            C (algebraMap k F a⁻¹) ^ g.natDegree *
              resultant (f_u.map C) (gF.map C - C X : F[X][X]) := by
        change resultant ((C (algebraMap k F a⁻¹) * f_u).map C) (gF.map C - C X : F[X][X])
          ((C (algebraMap k F a⁻¹) * f_u).map C).natDegree
          (gF.map C - C X : F[X][X]).natDegree = _
        rw [natDegree_map_eq_of_injective C_injective, hμF_deg, hgF_deg, Polynomial.map_mul, map_C,
          resultant_C_mul_left, ← hf_u_deg, ← natDegree_map_eq_of_injective C_injective f_u,
          ← hgF_deg]
      let α : kˣ := Units.mk0 a ha ^ g.natDegree * (-1 : kˣ) ^ f.natDegree
      have hres_fu : resultant (f_u.map C) (gF.map C - C X : F[X][X]) =
          C (algebraMap k F (α : k)) * qF ^ l := by
        rw [hres_scale] at hres_μF
        have hmul := congrArg (fun p : F[X] ↦ C (algebraMap k F a) ^ g.natDegree * p) hres_μF
        rw [show C (algebraMap k F a) ^ g.natDegree *
            (C (algebraMap k F a⁻¹) ^ g.natDegree *
              resultant (f_u.map C) (gF.map C - C X : F[X][X])) =
            resultant (f_u.map C) (gF.map C - C X : F[X][X]) by
          rw [← mul_assoc, ← mul_pow, ← C_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, C_1,
            one_pow, one_mul]] at hmul
        rw [hmul, ← mul_assoc]; congr 1; simp [α, C_pow]
      let ιF : k[X][X] →+* F[X] := Polynomial.mapRingHom (algebraMap k[X] F)
      have hιF_inj : Function.Injective ιF :=
        Polynomial.map_injective _ (RatFunc.algebraMap_injective k)
      let ψ : MvPolynomial (Fin 2) k →+* F[X] := ιF.comp MvPolynomial.toPolyYEquiv.toRingHom
      have hψ_inj : Function.Injective ψ := hιF_inj.comp MvPolynomial.toPolyYEquiv.injective
      have hψ_C : ψ.comp MvPolynomial.C = C.comp (algebraMap k F) := RingHom.ext fun c ↦ by
        change (MvPolynomial.toPolyY (MvPolynomial.C c)).map (algebraMap k[X] F) = _
        rw [MvPolynomial.toPolyY_C, map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]; rfl
      have hsub0_ψ : (subMvX f 0).map ψ = f_u.map C := by
        rw [subMvX_def, Polynomial.map_sub, Polynomial.map_map, hψ_C, Polynomial.map_C]
        have hx0 : ψ (MvPolynomial.X 0) = C (RatFunc.X : F) := by
          change (MvPolynomial.toPolyY (MvPolynomial.X 0)).map (algebraMap k[X] F) = _
          rw [MvPolynomial.toPolyY_X_zero, map_C, RatFunc.algebraMap_X]
        rw [hx0, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
      have hsub1_ψ : (subMvX g 1).map ψ = (gF.map C - C X : F[X][X]) := by
        rw [subMvX_def, Polynomial.map_sub, Polynomial.map_map, hψ_C, Polynomial.map_C]
        have hx1 : ψ (MvPolynomial.X 1) = (X : F[X]) := by simp [ψ, ιF]
        rw [hx1, Polynomial.map_map]
      let R_bv : k[X][X] := MvPolynomial.toPolyYEquiv (resultant (subMvX f 0) (subMvX g 1))
      have hR_map : R_bv.map (algebraMap k[X] F) = C (algebraMap k F (α : k)) * qF ^ l := by
        change ψ (resultant (subMvX f 0) (subMvX g 1)) = _
        rw [← resultant_map_of_natDegree_eq ψ (natDegree_map_eq_of_injective hψ_inj _)
          (natDegree_map_eq_of_injective hψ_inj _), hsub0_ψ, hsub1_ψ, hres_fu]
      let P_bv : k[X][X] := C (C (↑α⁻¹ : k)) * R_bv
      have hP_map : P_bv.map (algebraMap k[X] F) = qF ^ l := by
        rw [Polynomial.map_mul, map_C, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hR_map,
          ← mul_assoc, ← C_mul, ← map_mul, Units.inv_mul, map_one, C_1, one_mul]
      have hP_monic : P_bv.Monic :=
        (RatFunc.algebraMap_injective k).monic_map_iff.mpr (hP_map.symm ▸ hqF_monic.pow l)
      obtain ⟨m₀, hm₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hP_monic
        (hP_map ▸ dvd_pow_self qF (hl_eq ▸ hl_pos).ne')
      rw [hqF_monic.leadingCoeff, C_1, mul_one] at hm₀
      have hm₀_monic : m₀.Monic :=
        (RatFunc.algebraMap_injective k).monic_map_iff.mpr (hm₀.symm ▸ hqF_monic)
      have hm₀_irr : Irreducible m₀ :=
        (hm₀_monic.irreducible_iff_irreducible_map_fraction_map (K := F)).mpr (hm₀ ▸ hqF_irr)
      have hP_eq : P_bv = m₀ ^ l := hιF_inj <| by
        change P_bv.map (algebraMap k[X] F) = (m₀ ^ l).map (algebraMap k[X] F)
        rw [hP_map, Polynomial.map_pow, hm₀]
      let m : MvPolynomial (Fin 2) k := MvPolynomial.toPolyYEquiv.symm m₀
      refine ⟨hl_pos, α, m,
        (MulEquiv.irreducible_iff MvPolynomial.toPolyYEquiv.symm.toMulEquiv).mpr hm₀_irr, ?_⟩
      rw [hl_eq]; apply MvPolynomial.toPolyYEquiv.injective
      change R_bv = MvPolynomial.toPolyYEquiv (MvPolynomial.C (α : k) * m ^ l)
      have hR_eq : R_bv = C (C (α : k)) * m₀ ^ l := by
        rw [← hP_eq]; simp [P_bv, ← mul_assoc, ← C_mul]
      rw [hR_eq, map_mul, map_pow]; simp [m]

end McKayWang

end Polynomial

/-! ### 4. Bivariate Elimination Resultants and the Adjamagbo–van den Essen Criterion -/

namespace MvPolynomial

section EliminationResultants

variable {R : Type*} [CommRing R]

private noncomputable def subLiftY (p : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial (Fin 2) R)[X][X] :=
  (toPolyY p).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X i))

private lemma natDegree_subLiftY (p : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (subLiftY p i).natDegree = (toPolyY p).natDegree := by
  nontriviality R
  rw [subLiftY, Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (C_injective (Fin 2) R))]

/-- Bivariate elimination resultant eliminating `y` (`X 1`) between `p(x, y) - u` and
`q(x, y) - v`, yielding a univariate polynomial in `x` (`Polynomial.X`) over
`MvPolynomial (Fin 2) R` (`X 0` is `u`, `X 1` is `v`). -/
@[expose]
noncomputable def resultantY (p q : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  Polynomial.resultant
    ((toPolyY p).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 0)))
    ((toPolyY q).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 1)))

/-- Definitional expansion of `MvPolynomial.resultantY`. -/
theorem resultantY_def (p q : MvPolynomial (Fin 2) R) :
    resultantY p q =
      Polynomial.resultant
        ((toPolyY p).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 0)))
        ((toPolyY q).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 1))) := rfl

/-- Bivariate elimination resultant eliminating `x` (`X 0`) between `p(x, y) - u` and
`q(x, y) - v`, yielding a univariate polynomial in `y` (`Polynomial.X`) over
`MvPolynomial (Fin 2) R` (`X 0` is `u`, `X 1` is `v`). -/
@[expose]
noncomputable def resultantX (p q : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  Polynomial.resultant
    ((toPolyX p).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 0)))
    ((toPolyX q).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 1)))

/-- Definitional expansion of `MvPolynomial.resultantX`. -/
theorem resultantX_def (p q : MvPolynomial (Fin 2) R) :
    resultantX p q =
      Polynomial.resultant
        ((toPolyX p).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 0)))
        ((toPolyX q).map (Polynomial.mapRingHom C) - Polynomial.C (Polynomial.C (X 1))) := rfl

/-- Coordinate-swap symmetry relating `resultantX` and `resultantY`. -/
theorem resultantX_eq_resultantY_swap (p q : MvPolynomial (Fin 2) R) :
    resultantX p q =
      resultantY (rename (Equiv.swap (0 : Fin 2) 1) p) (rename (Equiv.swap (0 : Fin 2) 1) q) := by
  rw [resultantX_def, resultantY_def, toPolyX_eq_toPolyY_rename_swap,
    toPolyX_eq_toPolyY_rename_swap]

/-- Specialization commutativity for `resultantY`: when `toPolyY p` and `toPolyY q` are monic of
positive degree, evaluating `resultantY p q` along any ring homomorphism
`φ : MvPolynomial (Fin 2) R →+* S` and point `x : S` commutes with taking the univariate resultant
in `S[X]`. -/
theorem resultantY_eval₂_eq {S : Type*} [CommRing S] {p q : MvPolynomial (Fin 2) R}
    (hp : (toPolyY p).Monic) (hq : (toPolyY q).Monic)
    (hpd : 0 < (toPolyY p).natDegree) (hqd : 0 < (toPolyY q).natDegree)
    (φ : MvPolynomial (Fin 2) R →+* S) (x : S) :
    Polynomial.eval₂ φ x (resultantY p q) =
      Polynomial.resultant
        ((toPolyY p).map (Polynomial.eval₂RingHom (φ.comp C) x) - Polynomial.C (φ (X 0)))
        ((toPolyY q).map (Polynomial.eval₂RingHom (φ.comp C) x) - Polynomial.C (φ (X 1))) := by
  nontriviality S
  have : Nontrivial (MvPolynomial (Fin 2) R) := φ.domain_nontrivial
  have : Nontrivial R := (C : R →+* MvPolynomial (Fin 2) R).domain_nontrivial
  let ψ : (MvPolynomial (Fin 2) R)[X] →+* S := Polynomial.eval₂RingHom φ x
  have hA_monic : (subLiftY p 0).Monic :=
    (hp.map (Polynomial.mapRingHom C)).sub_of_left <|
      Polynomial.degree_C_le.trans_lt <| Polynomial.natDegree_pos_iff_degree_pos.mp <| by
        rwa [hp.natDegree_map]
  have hB_monic : (subLiftY q 1).Monic :=
    (hq.map (Polynomial.mapRingHom C)).sub_of_left <|
      Polynomial.degree_C_le.trans_lt <| Polynomial.natDegree_pos_iff_degree_pos.mp <| by
        rwa [hq.natDegree_map]
  have hcomp : ψ.comp (Polynomial.mapRingHom C) = Polynomial.eval₂RingHom (φ.comp C) x := by
    ext <;> simp [ψ]
  change ψ ((subLiftY p 0).resultant (subLiftY q 1)) = _
  rw [← Polynomial.resultant_map_of_natDegree_eq ψ (hA_monic.natDegree_map ψ)
    (hB_monic.natDegree_map ψ)]
  congr 1 <;> simp [subLiftY, Polynomial.map_map, hcomp, ψ]

end EliminationResultants

/-! ### 5. Proof of the Adjamagbo–van den Essen Criterion -/

section AdjamagboVanDenEssen

variable {k : Type*} [Field k]

private lemma injective_of_surjective_noetherian {A : Type*} [Ring A] [IsNoetherianRing A]
    {φ : A →+* A} (hφ : Function.Surjective φ) : Function.Injective φ := by
  have hmono : Monotone (fun n : ℕ ↦ RingHom.ker (φ ^ n)) :=
    monotone_nat_of_le_succ fun n x hx ↦ by
      rw [RingHom.mem_ker, RingHom.coe_pow, Function.iterate_succ_apply']
      rw [RingHom.mem_ker, RingHom.coe_pow] at hx
      rw [hx, map_zero]
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, hmono⟩
  have hstab : RingHom.ker (φ ^ n) = RingHom.ker (φ ^ (n + 1)) := hn (n + 1) (Nat.le_succ n)
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [RingHom.mem_ker] at hx
  obtain ⟨y, rfl⟩ := hφ.iterate n x
  have hy1 : y ∈ RingHom.ker (φ ^ (n + 1)) := by
    rw [RingHom.mem_ker, RingHom.coe_pow, Function.iterate_succ_apply']; exact hx
  have hy0 : y ∈ RingHom.ker (φ ^ n) := hstab ▸ hy1
  rwa [RingHom.mem_ker, RingHom.coe_pow] at hy0

private lemma isPolyInverse_of_compPoly_eq_X {σ : Type*} [Finite σ]
    {f g : σ → MvPolynomial σ k} (hgf : compPoly g f = X) : IsPolyInverse f g := by
  refine (isPolyInverse_def f g).mpr ⟨hgf, ?_⟩
  let ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval f
  let φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval g
  have hcomp : ψ.comp φ = AlgHom.id k (MvPolynomial σ k) :=
    MvPolynomial.algHom_ext fun i ↦ by simpa [ψ, φ, AlgHom.comp_apply] using congrFun hgf i
  have hinj : Function.Injective ψ :=
    injective_of_surjective_noetherian (fun p ↦ ⟨φ p, AlgHom.congr_fun hcomp p⟩)
  exact _root_.funext fun i ↦
    hinj (by simpa [ψ, φ, compPoly_apply, AlgHom.comp_apply] using AlgHom.congr_fun hcomp (ψ (X i)))

private lemma isPolyInverse_rename_swap {S : Type*} [CommSemiring S]
    {f g : Fin 2 → MvPolynomial (Fin 2) S} (hfg : IsPolyInverse f g) :
    IsPolyInverse (fun i ↦ rename (Equiv.swap (0 : Fin 2) 1) (f i))
      (fun i ↦ g (Equiv.swap (0 : Fin 2) 1 i)) := by
  obtain ⟨hgf, hfg2⟩ := (isPolyInverse_def f g).mp hfg
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine (isPolyInverse_def _ _).mpr ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
  · have hcomp : aeval (fun j ↦ rename s (f j)) = (rename s).comp (aeval f) :=
      MvPolynomial.algHom_ext fun j ↦ by simp [s]
    rw [compPoly_apply, AlgHom.congr_fun hcomp (g (s i)), AlgHom.comp_apply,
      show aeval f (g (s i)) = compPoly g f (s i) from rfl, hgf]
    simp [s]
  · rw [compPoly_apply, aeval_rename, show (fun j ↦ g (s j)) ∘ s = g from by ext j; simp [s]]
    exact congrFun hfg2 i

private lemma aeval_eq_X_zero_of_resultantY {f : Fin 2 → MvPolynomial (Fin 2) k}
    {u₁ : kˣ} {g₁ : MvPolynomial (Fin 2) k}
    (hY : resultantY (f 0) (f 1) =
      Polynomial.C (MvPolynomial.C (u₁ : k)) * (Polynomial.X - Polynomial.C g₁)) :
    aeval f g₁ = X 0 := by
  have hne : (subLiftY (f 0) 0).natDegree ≠ 0 ∨ (subLiftY (f 1) 1).natDegree ≠ 0 := by
    by_contra! h0
    have hres1 : resultantY (f 0) (f 1) = 1 := by
      change Polynomial.resultant (subLiftY (f 0) 0) (subLiftY (f 1) 1)
        (subLiftY (f 0) 0).natDegree (subLiftY (f 1) 1).natDegree = 1
      rw [h0.1, h0.2, Polynomial.resultant_zero_left_deg, pow_zero]
    rw [hres1] at hY
    have hdeg := congrArg Polynomial.natDegree hY
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul (C_ne_zero.mpr u₁.ne_zero),
      Polynomial.natDegree_X_sub_C] at hdeg
    omega
  obtain ⟨P, Q, -, -, hPQ⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (subLiftY (f 0) 0) (subLiftY (f 1) 1)
      le_rfl le_rfl hne
  let ev_x : (MvPolynomial (Fin 2) k)[X] →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom (aeval f).toRingHom (X 0)
  let Φ : (MvPolynomial (Fin 2) k)[X][X] →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom ev_x (X 1)
  have hΦ_lift : ∀ p : MvPolynomial (Fin 2) k,
      Φ ((toPolyY p).map (Polynomial.mapRingHom C)) = p := fun p ↦ by
    change Polynomial.eval₂ ev_x (X 1) ((toPolyY p).map (Polynomial.mapRingHom C)) = p
    rw [Polynomial.eval₂_map]
    have hcomp : ev_x.comp (Polynomial.mapRingHom C) = Polynomial.eval₂RingHom C (X 0) := by
      ext <;> simp [ev_x]
    have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) k) = X := by ext i; fin_cases i <;> rfl
    rw [hcomp, eval₂_eval₂RingHom_toPolyY, hX, eval₂_eta]
  have hΦA : Φ (subLiftY (f 0) 0) = 0 := by rw [subLiftY, map_sub, hΦ_lift]; simp [Φ, ev_x]
  have hΦB : Φ (subLiftY (f 1) 1) = 0 := by rw [subLiftY, map_sub, hΦ_lift]; simp [Φ, ev_x]
  have h0 := congrArg Φ hPQ
  simp only [map_add, map_mul, hΦA, hΦB, zero_mul, add_zero] at h0
  have h0' : 0 = ev_x (resultantY (f 0) (f 1)) := by simpa [Φ, resultantY_def, subLiftY] using h0
  rw [hY] at h0'
  simp only [ev_x, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_C, algebraMap_eq] at h0'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h0'.symm).resolve_left (C_ne_zero.mpr u₁.ne_zero))).symm

/-- **Sufficiency in the Adjamagbo–van den Essen Criterion**: over a field `k`, if
`resultantY (f 0) (f 1)` and `resultantX (f 0) (f 1)` are `kˣ`-scalar multiples of
`X - C g₁` and `X - C g₂`, then `![g₁, g₂]` is a two-sided polynomial inverse of `f`. -/
theorem isPolyInverse_of_resultantY_resultantX {f : Fin 2 → MvPolynomial (Fin 2) k}
    {u₁ u₂ : kˣ} {g₁ g₂ : MvPolynomial (Fin 2) k}
    (hY : resultantY (f 0) (f 1) =
      Polynomial.C (MvPolynomial.C (u₁ : k)) * (Polynomial.X - Polynomial.C g₁))
    (hX : resultantX (f 0) (f 1) =
      Polynomial.C (MvPolynomial.C (u₂ : k)) * (Polynomial.X - Polynomial.C g₂)) :
    IsPolyInverse f ![g₁, g₂] := by
  refine isPolyInverse_of_compPoly_eq_X (_root_.funext fun i ↦ ?_)
  fin_cases i
  · simpa using aeval_eq_X_zero_of_resultantY hY
  · let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let f' : Fin 2 → MvPolynomial (Fin 2) k := ![rename s (f 0), rename s (f 1)]
    have hY' : resultantY (f' 0) (f' 1) =
        Polynomial.C (MvPolynomial.C (u₂ : k)) * (Polynomial.X - Polynomial.C g₂) := by
      simpa [f', s, ← resultantX_eq_resultantY_swap] using hX
    have hren := congrArg (rename s) (aeval_eq_X_zero_of_resultantY hY')
    have hs2 : (s : Fin 2 → Fin 2) ∘ s = id := by ext x; fin_cases x <;> decide
    have hcomp : (rename s).comp (aeval f') = aeval f :=
      MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp [f', rename_rename, hs2]
    simpa [s, compPoly_apply, AlgHom.comp_apply] using (AlgHom.congr_fun hcomp g₂).symm.trans hren

private lemma natDegree_toPolyY_pos_or_pos_of_isPolyInverse
    {f g : Fin 2 → MvPolynomial (Fin 2) k} (hfg : IsPolyInverse f g) :
    0 < (toPolyY (f 0)).natDegree ∨ 0 < (toPolyY (f 1)).natDegree := by
  by_contra! h0
  have hev_eq : ∀ p : MvPolynomial (Fin 2) k, (toPolyY p).natDegree = 0 →
      eval ![0, 0] p = eval ![0, 1] p := fun p hp0 ↦ by
    obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hp0
    have hp : p = toPolyYEquiv.symm (Polynomial.C q) :=
      toPolyYEquiv.injective <| by rw [toPolyYEquiv_apply, ← hq, AlgEquiv.apply_symm_apply]
    rw [hp, toPolyYEquiv_symm_C]
    exact RingHom.congr_fun
      (show (eval ![0, 0]).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).toRingHom =
        (eval ![0, 1]).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).toRingHom by
        ext <;> simp) q
  have hf_eq : (fun i : Fin 2 ↦ eval ![0, 0] (f i)) = (fun i : Fin 2 ↦ eval ![0, 1] (f i)) := by
    ext i; fin_cases i
    · exact hev_eq (f 0) (Nat.le_zero.mp h0.1)
    · exact hev_eq (f 1) (Nat.le_zero.mp h0.2)
  have hc1 : compPoly g f 1 = X 1 := congrFun ((isPolyInverse_def f g).mp hfg).1 1
  have he0 := congrArg (eval (![0, 0] : Fin 2 → k)) hc1
  have he1 := congrArg (eval (![0, 1] : Fin 2 → k)) hc1
  rw [eval_compPoly, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at he0 he1
  rw [hf_eq, he1] at he0
  exact one_ne_zero he0

private lemma ne_C_of_isPolyInverse_zero {f g : Fin 2 → MvPolynomial (Fin 2) k}
    (hfg : IsPolyInverse f g) (c : k) : g 0 ≠ MvPolynomial.C c := by
  intro hc
  have h1 : compPoly g f 0 = X 0 := congrFun ((isPolyInverse_def f g).mp hfg).1 0
  rw [compPoly_apply, hc, aeval_C, algebraMap_eq] at h1
  have he0 := congrArg (eval (![0, 0] : Fin 2 → k)) h1
  have he1 := congrArg (eval (![1, 0] : Fin 2 → k)) h1
  simp only [eval_C, eval_X, Matrix.cons_val_zero] at he0 he1
  exact zero_ne_one (he0.symm.trans he1)

private lemma dvd_resultantY_of_isPolyInverse {f g : Fin 2 → MvPolynomial (Fin 2) k}
    (hfg : IsPolyInverse f g) :
    Polynomial.X - Polynomial.C (g 0) ∣ resultantY (f 0) (f 1) := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hne : (subLiftY (f 0) 0).natDegree ≠ 0 ∨ (subLiftY (f 1) 1).natDegree ≠ 0 :=
    (natDegree_toPolyY_pos_or_pos_of_isPolyInverse hfg).imp
      (fun h ↦ (natDegree_subLiftY (f 0) 0) ▸ h.ne')
      (fun h ↦ (natDegree_subLiftY (f 1) 1) ▸ h.ne')
  obtain ⟨P, Q, -, -, hPQ⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (subLiftY (f 0) 0) (subLiftY (f 1) 1)
      le_rfl le_rfl hne
  let Ψ : (MvPolynomial (Fin 2) k)[X][X] →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom (Polynomial.evalRingHom (g 0)) (g 1)
  have hΨ_lift : ∀ p : MvPolynomial (Fin 2) k,
      Ψ ((toPolyY p).map (Polynomial.mapRingHom C)) = aeval g p := fun p ↦ by
    change Polynomial.eval₂ (Polynomial.evalRingHom (g 0)) (g 1)
      ((toPolyY p).map (Polynomial.mapRingHom C)) = aeval g p
    rw [Polynomial.eval₂_map]
    have hcomp : (Polynomial.evalRingHom (g 0)).comp (Polynomial.mapRingHom C) =
        Polynomial.eval₂RingHom C (g 0) := by ext <;> simp
    rw [hcomp, eval₂_eval₂RingHom_toPolyY, aeval_def]
    congr 1; ext i; fin_cases i <;> rfl
  have hfg2 := ((isPolyInverse_def f g).mp hfg).2
  have hΨA : Ψ (subLiftY (f 0) 0) = 0 := by
    rw [subLiftY, map_sub, hΨ_lift]; simpa [Ψ] using sub_eq_zero.mpr (congrFun hfg2 0)
  have hΨB : Ψ (subLiftY (f 1) 1) = 0 := by
    rw [subLiftY, map_sub, hΨ_lift]; simpa [Ψ] using sub_eq_zero.mpr (congrFun hfg2 1)
  have h0 := congrArg Ψ hPQ
  simp only [map_add, map_mul, hΨA, hΨB, zero_mul, add_zero] at h0
  simpa [Ψ, resultantY_def, subLiftY] using h0.symm

private lemma aeval_pair_eq_aeval_map_evalRingHom {S A : Type*} [CommRing S] [CommRing A]
    [Algebra S A] (a : S) (b : A) (p : MvPolynomial (Fin 2) S) :
    aeval ![algebraMap S A a, b] p =
      Polynomial.aeval b ((toPolyY p).map (Polynomial.evalRingHom a)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap S A).comp (Polynomial.evalRingHom a) =
      Polynomial.eval₂RingHom (algebraMap S A) (algebraMap S A a) := by ext <;> simp
  rw [hcomp, eval₂_eval₂RingHom_toPolyY, aeval_def]

private noncomputable def adjoinRootFiberEquiv {L : Type*} [Field L]
    {f g : Fin 2 → MvPolynomial (Fin 2) L} (hfg : IsPolyInverse f g) (c u₀ : L) :
    AdjoinRoot ((toPolyY (f 0)).map (Polynomial.evalRingHom c) - Polynomial.C u₀) ≃ₐ[L]
      AdjoinRoot ((toPolyY (g 0)).map (Polynomial.evalRingHom u₀) - Polynomial.C c) := by
  obtain ⟨hgf, hfg'⟩ := (isPolyInverse_def f g).mp hfg
  let P : L[X] := (toPolyY (f 0)).map (Polynomial.evalRingHom c) - Polynomial.C u₀
  let Q : L[X] := (toPolyY (g 0)).map (Polynomial.evalRingHom u₀) - Polynomial.C c
  let ybar : AdjoinRoot P := AdjoinRoot.root P
  let vbar : AdjoinRoot Q := AdjoinRoot.root Q
  let η : AdjoinRoot Q := aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar] (g 1)
  let ξ : AdjoinRoot P := aeval ![algebraMap L (AdjoinRoot P) c, ybar] (f 1)
  have hgtup : ![algebraMap L (AdjoinRoot Q) c, η] =
      fun i ↦ aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar] (g i) := by
    have hg0 : aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar] (g 0) =
        algebraMap L (AdjoinRoot Q) c := by
      rw [aeval_pair_eq_aeval_map_evalRingHom]
      have hQ0 : Polynomial.aeval vbar Q = 0 := AdjoinRoot.aeval_eq Q ▸ AdjoinRoot.mk_self
      rwa [map_sub, Polynomial.aeval_C, sub_eq_zero] at hQ0
    ext i; fin_cases i
    · exact hg0.symm
    · rfl
  have hftup : ![algebraMap L (AdjoinRoot P) u₀, ξ] =
      fun i ↦ aeval ![algebraMap L (AdjoinRoot P) c, ybar] (f i) := by
    have hf0 : aeval ![algebraMap L (AdjoinRoot P) c, ybar] (f 0) =
        algebraMap L (AdjoinRoot P) u₀ := by
      rw [aeval_pair_eq_aeval_map_evalRingHom]
      have hP0 : Polynomial.aeval ybar P = 0 := AdjoinRoot.aeval_eq P ▸ AdjoinRoot.mk_self
      rwa [map_sub, Polynomial.aeval_C, sub_eq_zero] at hP0
    ext i; fin_cases i
    · exact hf0.symm
    · rfl
  have hcomp_g : (aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar]).comp (aeval g) =
      aeval ![algebraMap L (AdjoinRoot Q) c, η] := by
    rw [hgtup]; exact MvPolynomial.algHom_ext fun _ ↦ by simp
  have hcomp_f : (aeval ![algebraMap L (AdjoinRoot P) c, ybar]).comp (aeval f) =
      aeval ![algebraMap L (AdjoinRoot P) u₀, ξ] := by
    rw [hftup]; exact MvPolynomial.algHom_ext fun _ ↦ by simp
  have hP_η : Polynomial.aeval η P = 0 := by
    rw [map_sub, Polynomial.aeval_C, ← aeval_pair_eq_aeval_map_evalRingHom,
      ← AlgHom.congr_fun hcomp_g (f 0)]
    change aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar] (compPoly f g 0) - _ = 0; rw [hfg']; simp
  have hQ_ξ : Polynomial.aeval ξ Q = 0 := by
    rw [map_sub, Polynomial.aeval_C, ← aeval_pair_eq_aeval_map_evalRingHom,
      ← AlgHom.congr_fun hcomp_f (g 0)]
    change aeval ![algebraMap L (AdjoinRoot P) c, ybar] (compPoly g f 0) - _ = 0; rw [hgf]; simp
  let φ := AdjoinRoot.liftAlgHom P (Algebra.ofId L (AdjoinRoot Q)) η hP_η
  let ψ := AdjoinRoot.liftAlgHom Q (Algebra.ofId L (AdjoinRoot P)) ξ hQ_ξ
  refine AlgEquiv.ofAlgHom φ ψ (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)
  · rw [AlgHom.comp_apply, AlgHom.id_apply,
      show ψ (AdjoinRoot.root _) = ξ from AdjoinRoot.liftAlgHom_root Q _ ξ hQ_ξ]
    have hφ_tup : φ.comp (aeval ![algebraMap L (AdjoinRoot P) c, ybar]) =
        aeval ![algebraMap L (AdjoinRoot Q) c, η] := MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i
      · simpa using φ.commutes c
      · simpa using AdjoinRoot.liftAlgHom_root P (Algebra.ofId L (AdjoinRoot Q)) η hP_η
    rw [show φ ξ = (φ.comp (aeval ![algebraMap L (AdjoinRoot P) c, ybar])) (f 1) from rfl,
      hφ_tup, ← AlgHom.congr_fun hcomp_g (f 1)]
    change aeval _ (compPoly f g 1) = vbar; rw [hfg']; simp [vbar]
  · rw [AlgHom.comp_apply, AlgHom.id_apply,
      show φ (AdjoinRoot.root _) = η from AdjoinRoot.liftAlgHom_root P _ η hP_η]
    have hψ_tup : ψ.comp (aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar]) =
        aeval ![algebraMap L (AdjoinRoot P) u₀, ξ] := MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i
      · simpa using ψ.commutes u₀
      · simpa using AdjoinRoot.liftAlgHom_root Q (Algebra.ofId L (AdjoinRoot P)) ξ hQ_ξ
    rw [show ψ η = (ψ.comp (aeval ![algebraMap L (AdjoinRoot Q) u₀, vbar])) (g 1) from rfl,
      hψ_tup, ← AlgHom.congr_fun hcomp_f (g 1)]
    change aeval _ (compPoly g f 1) = ybar; rw [hgf]; simp [ybar]

private lemma adjoinRoot_zero_not_finiteDimensional (L : Type*) [Field L] :
    ¬ FiniteDimensional L (AdjoinRoot (0 : L[X])) := fun _ ↦
  Polynomial.not_finite <| Module.Finite.of_injective (AdjoinRoot.mkₐ (0 : L[X])).toLinearMap
    fun p q hpq ↦ sub_eq_zero.mp <| zero_dvd_iff.mp <| AdjoinRoot.mk_eq_zero.mp <| by
      change (AdjoinRoot.mkₐ (0 : L[X])) p - (AdjoinRoot.mkₐ (0 : L[X])) q = 0
      exact sub_eq_zero.mpr hpq

private lemma exists_eval_ne_zero_of_infinite {L : Type*} [Field L] [Infinite L] {p : L[X]}
    (hp : p ≠ 0) : ∃ x : L, p.eval x ≠ 0 := by
  by_contra! h
  exact hp (Polynomial.zero_of_eval_zero p h)

private lemma natDegree_map_evalRingHom_toPolyY_zero {L : Type*} [Field L] [Infinite L]
    {f g : Fin 2 → MvPolynomial (Fin 2) L} (hfg : IsPolyInverse f g) (c : L) :
    ((toPolyY (f 0)).map (Polynomial.evalRingHom c)).natDegree = (toPolyY (f 0)).natDegree := by
  have hex_u₀ : ∀ c' : L, ∃ u₀ : L,
      (toPolyY (g 0)).map (Polynomial.evalRingHom u₀) - Polynomial.C c' ≠ 0 ∧
        ((toPolyY (g 0)).map (Polynomial.evalRingHom u₀)).natDegree =
          (toPolyY (g 0)).natDegree := fun c' ↦ by
    by_cases hd : (toPolyY (g 0)).natDegree = 0
    · obtain ⟨b₀, hb₀⟩ := Polynomial.natDegree_eq_zero.mp hd
      have hb_nc : b₀ - Polynomial.C c' ≠ 0 := fun h0 ↦
        ne_C_of_isPolyInverse_zero hfg c' <| toPolyYEquiv.injective <| by
          rw [toPolyYEquiv_apply, toPolyYEquiv_apply, ← hb₀, sub_eq_zero.mp h0, toPolyY_C]
      obtain ⟨u₀, hu₀⟩ := exists_eval_ne_zero_of_infinite hb_nc
      refine ⟨u₀, ?_, by rw [← hb₀]; simp⟩
      rw [← hb₀]
      exact fun hC0 ↦ hu₀ (by simpa using congrArg (fun p : L[X] ↦ p.coeff 0) hC0)
    · obtain ⟨u₀, hu₀⟩ := exists_eval_ne_zero_of_infinite
        (Polynomial.leadingCoeff_ne_zero.mpr
          (Polynomial.ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)))
      have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero
        (Polynomial.evalRingHom u₀) hu₀
      refine ⟨u₀, Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_, hdeg⟩
      rw [Polynomial.natDegree_sub_C, hdeg]; exact Nat.pos_of_ne_zero hd
  have hp_deg_eq : ∀ c' : L,
      ((toPolyY (f 0)).map (Polynomial.evalRingHom c')).natDegree =
        (toPolyY (g 0)).natDegree := fun c' ↦ by
    obtain ⟨u₀, hQ0, hru_deg⟩ := hex_u₀ c'
    let P := (toPolyY (f 0)).map (Polynomial.evalRingHom c') - Polynomial.C u₀
    let Q := (toPolyY (g 0)).map (Polynomial.evalRingHom u₀) - Polynomial.C c'
    let e := adjoinRootFiberEquiv hfg c' u₀
    have : FiniteDimensional L (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQ0).finite
    have hfinP : FiniteDimensional L (AdjoinRoot P) := e.symm.toLinearEquiv.finiteDimensional
    have hP0 : P ≠ 0 := fun h0 ↦ adjoinRoot_zero_not_finiteDimensional L (h0 ▸ hfinP)
    have hfin := e.toLinearEquiv.finrank_eq
    rw [(AdjoinRoot.powerBasis hP0).finrank, AdjoinRoot.powerBasis_dim,
      (AdjoinRoot.powerBasis hQ0).finrank, AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_sub_C, Polynomial.natDegree_sub_C, hru_deg] at hfin
    exact hfin
  by_cases hH : toPolyY (f 0) = 0
  · simp [hH]
  · obtain ⟨c₁, hc₁⟩ := exists_eval_ne_zero_of_infinite (Polynomial.leadingCoeff_ne_zero.mpr hH)
    rw [hp_deg_eq c,
      ← Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom c₁) hc₁,
      hp_deg_eq c₁]

private lemma natDegree_map_evalRingHom_toPolyY_one {L : Type*} [Field L] [Infinite L]
    {f g : Fin 2 → MvPolynomial (Fin 2) L} (hfg : IsPolyInverse f g) (c : L) :
    ((toPolyY (f 1)).map (Polynomial.evalRingHom c)).natDegree = (toPolyY (f 1)).natDegree :=
  natDegree_map_evalRingHom_toPolyY_zero (isPolyInverse_rename_swap hfg.symm).symm c

private lemma exists_resultantY_of_isPolyInverse {f g : Fin 2 → MvPolynomial (Fin 2) k}
    (hfg : IsPolyInverse f g) :
    ∃ u₁ : kˣ,
      resultantY (f 0) (f 1) =
        Polynomial.C (MvPolynomial.C (u₁ : k)) * (Polynomial.X - Polynomial.C (g 0)) := by
  obtain ⟨Q_rem, hfac⟩ := dvd_resultantY_of_isPolyInverse hfg
  let K := RatFunc k
  let α₁ : (MvPolynomial (Fin 2) k)[X] →+* MvPolynomial (Fin 2) k[X] :=
    Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
  let β₁ : MvPolynomial (Fin 2) k[X] →+* (MvPolynomial (Fin 2) k)[X] :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
      (fun i ↦ Polynomial.C (MvPolynomial.X i))
  have hβα : β₁.comp α₁ = RingHom.id _ := by ext x <;> simp [α₁, β₁]
  let ιK : MvPolynomial (Fin 2) k[X] →+* MvPolynomial (Fin 2) K :=
    MvPolynomial.map (algebraMap k[X] K)
  let Θ : (MvPolynomial (Fin 2) k)[X] →+* MvPolynomial (Fin 2) K := ιK.comp α₁
  let F₀ : K[X] := (toPolyY (f 0)).map (algebraMap k[X] K)
  let F₁ : K[X] := (toPolyY (f 1)).map (algebraMap k[X] K)
  have hF₀_deg : F₀.natDegree = (toPolyY (f 0)).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k) _
  have hF₁_deg : F₁.natDegree = (toPolyY (f 1)).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k) _
  have hF_pos : 0 < F₀.natDegree ∨ 0 < F₁.natDegree := by
    rw [hF₀_deg, hF₁_deg]; exact natDegree_toPolyY_pos_or_pos_of_isPolyInverse hfg
  have hΘ_mapC : Θ.comp (Polynomial.mapRingHom C) = MvPolynomial.C.comp (algebraMap k[X] K) := by
    ext <;> simp [Θ, ιK, α₁]
  have hA_Θ : (subLiftY (f 0) 0).map Θ = Polynomial.subMvX F₀ 0 := by
    rw [subLiftY, Polynomial.subMvX_def, Polynomial.map_sub, Polynomial.map_map, hΘ_mapC,
      Polynomial.map_C, Polynomial.map_map]
    simp [Θ, ιK, α₁]
  have hB_Θ : (subLiftY (f 1) 1).map Θ = Polynomial.subMvX F₁ 1 := by
    rw [subLiftY, Polynomial.subMvX_def, Polynomial.map_sub, Polynomial.map_map, hΘ_mapC,
      Polynomial.map_C, Polynomial.map_map]
    simp [Θ, ιK, α₁]
  have hA_deg : ((subLiftY (f 0) 0).map Θ).natDegree = (subLiftY (f 0) 0).natDegree := by
    rw [hA_Θ, Polynomial.natDegree_subMvX, hF₀_deg, natDegree_subLiftY]
  have hB_deg : ((subLiftY (f 1) 1).map Θ).natDegree = (subLiftY (f 1) 1).natDegree := by
    rw [hB_Θ, Polynomial.natDegree_subMvX, hF₁_deg, natDegree_subLiftY]
  have hΘ_res : Θ (resultantY (f 0) (f 1)) =
      Polynomial.resultant (Polynomial.subMvX F₀ 0) (Polynomial.subMvX F₁ 1) := by
    change Θ ((subLiftY (f 0) 0).resultant (subLiftY (f 1) 1)) = _
    rw [← Polynomial.resultant_map_of_natDegree_eq Θ hA_deg hB_deg, hA_Θ, hB_Θ]
  let x_K : RatFunc K := algebraMap K (RatFunc K) (RatFunc.X : K)
  let y_K : RatFunc K := (RatFunc.X : RatFunc K)
  let ev_xy : MvPolynomial (Fin 2) k →ₐ[k] RatFunc K := aeval ![x_K, y_K]
  have hev_F : ∀ p : MvPolynomial (Fin 2) k,
      algebraMap K[X] (RatFunc K) ((toPolyY p).map (algebraMap k[X] K)) = ev_xy p := fun p ↦ by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K (RatFunc K)).comp (algebraMap k[X] K) =
        Polynomial.eval₂RingHom (algebraMap k (RatFunc K)) x_K := by
      ext c
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, x_K]
        rw [show algebraMap k[X] K Polynomial.X = (RatFunc.X : K) from RatFunc.algebraMap_X]
    rw [hcomp, eval₂_eval₂RingHom_toPolyY, aeval_def]
  let E_K : IntermediateField K (RatFunc K) :=
    IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) F₀, algebraMap K[X] (RatFunc K) F₁}
  have hE_top : E_K = ⊤ := by
    have hy_mem : y_K ∈ E_K := by
      have hc1 : aeval f (g 1) = X 1 := congrFun ((isPolyInverse_def f g).mp hfg).1 1
      have hev1 := congrArg ev_xy hc1
      have hcomp : ev_xy.comp (aeval f) = aeval ![ev_xy (f 0), ev_xy (f 1)] :=
        MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
      rw [show y_K = aeval ![ev_xy (f 0), ev_xy (f 1)] (g 1) from by
        simpa [ev_xy, y_K, AlgHom.comp_apply] using hev1.symm.trans (AlgHom.congr_fun hcomp (g 1))]
      have hf0_mem : ev_xy (f 0) ∈ E_K := hev_F (f 0) ▸ subset_adjoin K _ (by simp [F₀])
      have hf1_mem : ev_xy (f 1) ∈ E_K := hev_F (f 1) ▸ subset_adjoin K _ (by simp [F₁])
      induction (g 1) using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C, IsScalarTower.algebraMap_apply k K (RatFunc K)]; exact E_K.algebraMap_mem _
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact E_K.add_mem hp₁ hp₂
      | mul_X _ i h => rw [map_mul, aeval_X]; exact E_K.mul_mem h (by fin_cases i <;> assumption)
    exact top_unique ((RatFunc.adjoin_X (K := K)) ▸ adjoin_simple_le_iff.mpr hy_mem)
  obtain ⟨-, α_K, m_K, hm_K_irr, hMW⟩ :=
    Polynomial.exists_irreducible_resultant_subMvX_eq_C_mul_pow hF_pos
  change Polynomial.resultant (Polynomial.subMvX F₀ 0) (Polynomial.subMvX F₁ 1) =
    MvPolynomial.C (α_K : K) * m_K ^ Module.finrank E_K (RatFunc K) at hMW
  rw [hE_top, IntermediateField.finrank_top, pow_one] at hMW
  have hirr_Θ : Irreducible (Θ (resultantY (f 0) (f 1))) := by
    rw [hΘ_res, hMW]
    exact (associated_unit_mul_left _ _
      ((C : K →+* MvPolynomial (Fin 2) K).isUnit_map α_K.isUnit)).symm.irreducible hm_K_irr
  have hΘ_fac : Θ (resultantY (f 0) (f 1)) =
      Θ (Polynomial.X - Polynomial.C (g 0)) * Θ Q_rem := by rw [hfac, map_mul, mul_comm]
  have hnot_unit : ¬ IsUnit (Θ (Polynomial.X - Polynomial.C (g 0))) := by
    intro hu
    have hmap_g0 : ιK ((g 0).map Polynomial.C) = (g 0).map (algebraMap k K) := by
      rw [show ιK = MvPolynomial.map (algebraMap k[X] K) from rfl, MvPolynomial.map_map]; rfl
    have hlin : Θ (Polynomial.X - Polynomial.C (g 0)) =
        MvPolynomial.C (RatFunc.X : K) - (g 0).map (algebraMap k K) := by
      rw [RingHom.comp_apply, map_sub]
      have hx : α₁ Polynomial.X = MvPolynomial.C Polynomial.X := by simp [α₁]
      have hc : α₁ (Polynomial.C (g 0)) = (g 0).map Polynomial.C := by simp [α₁]
      rw [hx, hc, map_sub, hmap_g0]
      simp only [ιK, map_C, sub_left_inj]
      exact congrArg MvPolynomial.C RatFunc.algebraMap_X
    rw [hlin] at hu
    obtain ⟨hC_eq, -⟩ := eq_C_of_isUnit hu
    let κ : K := (RatFunc.X : K) -
      eval 0 (MvPolynomial.C (RatFunc.X : K) - (g 0).map (algebraMap k K))
    have hg_map : (g 0).map (algebraMap k K) = MvPolynomial.C κ := by
      have h1 := eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hC_eq).symm; rwa [← map_sub] at h1
    have hc0 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff 0) hg_map
    rw [coeff_map, coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc0
    rw [← hc0, ← map_C] at hg_map
    exact ne_C_of_isPolyInverse_zero hfg ((g 0).coeff 0)
      (MvPolynomial.map_injective _ (algebraMap k K).injective hg_map)
  have hunit_Q : IsUnit (Θ Q_rem) := (hirr_Θ.isUnit_or_isUnit hΘ_fac).resolve_left hnot_unit
  obtain ⟨hQ_C, -⟩ := eq_C_of_isUnit hunit_Q
  let G : k[X] := (α₁ Q_rem).coeff 0
  have hα₁_Q : α₁ Q_rem = MvPolynomial.C G := MvPolynomial.ext _ _ fun d ↦ by
    by_cases hd0 : d = 0
    · subst hd0; simp [G]
    · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd0]
      apply RatFunc.algebraMap_injective k
      have hd_map := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff d) hQ_C
      change (ιK (α₁ Q_rem)).coeff d = (MvPolynomial.C _).coeff d at hd_map
      rwa [coeff_map, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd0,
        ← RingHom.map_zero (algebraMap k[X] K)] at hd_map
  have hQ_rem_eq : Q_rem = G.map MvPolynomial.C :=
    (RingHom.congr_fun hβα Q_rem).symm.trans ((congrArg β₁ hα₁_Q).trans (by simp [β₁]))
  have hG_ne : G ≠ 0 := fun hG0 ↦
    not_isUnit_zero (by rwa [hQ_rem_eq, hG0, Polynomial.map_zero, map_zero] at hunit_Q)
  have hG_deg : G.natDegree = 0 := by
    by_contra hG_nd
    let L := AlgebraicClosure k
    have hdeg_ne : (G.map (algebraMap k L)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap k L).injective]
      exact fun h0 ↦ hG_nd (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hdeg_ne
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hc
    let f_L : Fin 2 → MvPolynomial (Fin 2) L := fun i ↦ (f i).map (algebraMap k L)
    let g_L : Fin 2 → MvPolynomial (Fin 2) L := fun i ↦ (g i).map (algebraMap k L)
    have hmap_comp : ∀ P₁ P₂ : Fin 2 → MvPolynomial (Fin 2) k,
        ∀ i, compPoly (fun j ↦ (P₁ j).map (algebraMap k L))
          (fun j ↦ (P₂ j).map (algebraMap k L)) i = (compPoly P₁ P₂ i).map (algebraMap k L) := by
      intro P₁ P₂ i
      let φ₁ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) L :=
        { toRingHom := (aeval fun j ↦ (P₂ j).map (algebraMap k L)).toRingHom.comp
            (MvPolynomial.map (algebraMap k L)), commutes' := fun r ↦ by simp }
      let φ₂ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) L :=
        { toRingHom := (MvPolynomial.map (algebraMap k L)).comp (aeval P₂).toRingHom,
          commutes' := fun r ↦ by simp }
      have hφ : φ₁ = φ₂ := MvPolynomial.algHom_ext fun j ↦ by simp [φ₁, φ₂]
      exact AlgHom.congr_fun hφ (P₁ i)
    obtain ⟨hgf_k, hfg_k⟩ := (isPolyInverse_def f g).mp hfg
    have hfg_L : IsPolyInverse f_L g_L := (isPolyInverse_def f_L g_L).mpr
      ⟨_root_.funext fun i ↦ by rw [hmap_comp g f i, hgf_k, map_X],
       _root_.funext fun i ↦ by rw [hmap_comp f g i, hfg_k, map_X]⟩
    let p_c : L[X] := (toPolyY (f_L 0)).map (Polynomial.evalRingHom c)
    let q_c : L[X] := (toPolyY (f_L 1)).map (Polynomial.evalRingHom c)
    have hinj_kL := Polynomial.map_injective _ (algebraMap k L).injective
    have hp_c_deg : p_c.natDegree = (toPolyY (f 0)).natDegree := by
      rw [natDegree_map_evalRingHom_toPolyY_zero hfg_L c, ← map_mapRingHom_toPolyY,
        Polynomial.natDegree_map_eq_of_injective hinj_kL]
    have hq_c_deg : q_c.natDegree = (toPolyY (f 1)).natDegree := by
      rw [natDegree_map_evalRingHom_toPolyY_one hfg_L c, ← map_mapRingHom_toPolyY,
        Polynomial.natDegree_map_eq_of_injective hinj_kL]
    let ψ_c : (MvPolynomial (Fin 2) k)[X] →+* MvPolynomial (Fin 2) L :=
      Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap k L)) (MvPolynomial.C c)
    have hψ_rhs : ψ_c (resultantY (f 0) (f 1)) = 0 := by
      rw [hfac, hQ_rem_eq, mul_comm, map_mul]
      have hψG : ψ_c (G.map MvPolynomial.C) = MvPolynomial.C (Polynomial.aeval c G) :=
        RingHom.congr_fun (show ψ_c.comp (Polynomial.mapRingHom MvPolynomial.C) =
          MvPolynomial.C.comp (Polynomial.aeval c).toRingHom by ext <;> simp [ψ_c]) G
      rw [hψG, hc, map_zero, zero_mul]
    have hψ_compC : ψ_c.comp (Polynomial.mapRingHom C) =
        MvPolynomial.C.comp ((Polynomial.evalRingHom c).comp
          (Polynomial.mapRingHom (algebraMap k L))) := by ext <;> simp [ψ_c]
    have hA_ψ : (subLiftY (f 0) 0).map ψ_c = Polynomial.subMvX p_c 0 := by
      rw [subLiftY, Polynomial.subMvX_def, Polynomial.map_sub, Polynomial.map_map, hψ_compC,
        Polynomial.map_C, ← Polynomial.map_map, ← Polynomial.map_map, map_mapRingHom_toPolyY]
      simp [ψ_c, p_c, f_L]
    have hB_ψ : (subLiftY (f 1) 1).map ψ_c = Polynomial.subMvX q_c 1 := by
      rw [subLiftY, Polynomial.subMvX_def, Polynomial.map_sub, Polynomial.map_map, hψ_compC,
        Polynomial.map_C, ← Polynomial.map_map, ← Polynomial.map_map, map_mapRingHom_toPolyY]
      simp [ψ_c, q_c, f_L]
    have hA_ψ_deg : ((subLiftY (f 0) 0).map ψ_c).natDegree = (subLiftY (f 0) 0).natDegree := by
      rw [hA_ψ, Polynomial.natDegree_subMvX, hp_c_deg, natDegree_subLiftY]
    have hB_ψ_deg : ((subLiftY (f 1) 1).map ψ_c).natDegree = (subLiftY (f 1) 1).natDegree := by
      rw [hB_ψ, Polynomial.natDegree_subMvX, hq_c_deg, natDegree_subLiftY]
    have hres_pc_qc : Polynomial.resultant (Polynomial.subMvX p_c 0) (Polynomial.subMvX q_c 1) =
        0 := by
      rw [← hA_ψ, ← hB_ψ, Polynomial.resultant_map_of_natDegree_eq ψ_c hA_ψ_deg hB_ψ_deg]
      exact hψ_rhs
    have hpc_qc_pos : 0 < p_c.natDegree ∨ 0 < q_c.natDegree := by
      rw [hp_c_deg, hq_c_deg]; exact natDegree_toPolyY_pos_or_pos_of_isPolyInverse hfg
    obtain ⟨-, α_L, m_L, hm_L_irr, hMW_L⟩ :=
      Polynomial.exists_irreducible_resultant_subMvX_eq_C_mul_pow hpc_qc_pos
    rw [hres_pc_qc] at hMW_L
    exact mul_ne_zero (C_ne_zero.mpr α_L.ne_zero) (pow_ne_zero _ hm_L_irr.ne_zero) hMW_L.symm
  let c₁ : k := G.coeff 0
  have hG_C : G = Polynomial.C c₁ := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
  have hc0_ne : c₁ ≠ 0 := fun h0 ↦ hG_ne (hG_C.trans (by simp [h0]))
  refine ⟨Units.mk0 c₁ hc0_ne, ?_⟩
  rw [hfac, hQ_rem_eq, hG_C, Polynomial.map_C, mul_comm]; rfl

/-- **Necessity in the Adjamagbo–van den Essen Criterion**: over a field `k`, if `f` and `g` are
mutual polynomial inverses on `Fin 2`, then `resultantY (f 0) (f 1)` and `resultantX (f 0) (f 1)`
are `kˣ`-scalar multiples of `X - C (g 0)` and `X - C (g 1)`. -/
theorem exists_resultantY_resultantX_of_isPolyInverse {f g : Fin 2 → MvPolynomial (Fin 2) k}
    (hfg : IsPolyInverse f g) :
    ∃ u₁ u₂ : kˣ,
      resultantY (f 0) (f 1) =
        Polynomial.C (MvPolynomial.C (u₁ : k)) * (Polynomial.X - Polynomial.C (g 0)) ∧
      resultantX (f 0) (f 1) =
        Polynomial.C (MvPolynomial.C (u₂ : k)) * (Polynomial.X - Polynomial.C (g 1)) := by
  obtain ⟨u₁, hY⟩ := exists_resultantY_of_isPolyInverse hfg
  obtain ⟨u₂, hX⟩ := exists_resultantY_of_isPolyInverse (isPolyInverse_rename_swap hfg)
  exact ⟨u₁, u₂, hY, by simpa [← resultantX_eq_resultantY_swap] using hX⟩

/-- **Adjamagbo–van den Essen Polynomial-Invertibility Criterion**: over any field `k`, a bivariate
polynomial map `f : Fin 2 → MvPolynomial (Fin 2) k` has a polynomial inverse if and only if both
`resultantY (f 0) (f 1)` and `resultantX (f 0) (f 1)` are `kˣ`-scalar multiples of monic linear
polynomials in `Polynomial.X`. -/
theorem hasPolyInverse_fin_two_iff_resultant (f : Fin 2 → MvPolynomial (Fin 2) k) :
    HasPolyInverse f ↔
      ∃ (u₁ u₂ : kˣ) (g₁ g₂ : MvPolynomial (Fin 2) k),
        resultantY (f 0) (f 1) =
          Polynomial.C (MvPolynomial.C (u₁ : k)) * (Polynomial.X - Polynomial.C g₁) ∧
        resultantX (f 0) (f 1) =
          Polynomial.C (MvPolynomial.C (u₂ : k)) * (Polynomial.X - Polynomial.C g₂) := by
  rw [hasPolyInverse_def f]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨u₁, u₂, hY, hX⟩ := exists_resultantY_resultantX_of_isPolyInverse hg
    exact ⟨u₁, u₂, g 0, g 1, hY, hX⟩
  · rintro ⟨u₁, u₂, g₁, g₂, hY, hX⟩
    exact ⟨![g₁, g₂], isPolyInverse_of_resultantY_resultantX hY hX⟩

end AdjamagboVanDenEssen

/-! ### 6. Concrete Shear and Sharpness Witnesses -/

section ShearWitnesses

/-- Positive witness for `IsYMonicLeading`: `X 0 + X 1 ^ 2` over `ℚ` has `y`-degree `2` equal to
its total degree `2` and monic leading `y`-term. -/
theorem isYMonicLeading_shearRat :
    IsYMonicLeading (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  have hto : toPolyY (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) =
      Polynomial.X ^ 2 + Polynomial.C Polynomial.X := by
    rw [← toPolyYEquiv_apply, map_add, map_pow]; simp [add_comm]
  have hmon : (Polynomial.X ^ 2 + Polynomial.C Polynomial.X : ℚ[X][X]).Monic :=
    (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_C_le.trans_lt (by simp))
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C Polynomial.X : ℚ[X][X]).natDegree = 2 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  have htot : (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree = 2 := le_antisymm
    ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (by simp))))
    (by have hle := natDegree_toPolyY_le_totalDegree (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ)
        rwa [hto, hdeg] at hle)
  rw [isYMonicLeading_def, hto]; exact ⟨hmon, hdeg.trans htot.symm⟩

/-- Negative witness for `IsYMonicLeading`: `X 0 ^ 2 + X 1` over `ℚ` is monic in `y` (`X 1`) of
`y`-degree `1`, yet fails `IsYMonicLeading` because its total degree is `2`. -/
theorem not_isYMonicLeading_X_zero_sq_add_X_one_rat :
    ¬ IsYMonicLeading (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ) := by
  rw [isYMonicLeading_def]
  rintro ⟨-, hdeg⟩
  have hto : toPolyY (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ) =
      Polynomial.X + Polynomial.C (Polynomial.X ^ 2) := by
    rw [← toPolyYEquiv_apply, map_add, map_pow]; simp [add_comm]
  have hy_deg : (toPolyY (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ)).natDegree = 1 := by
    rw [hto, Polynomial.natDegree_add_C, Polynomial.natDegree_X]
  have htot_ge : 2 ≤ (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ).totalDegree := by
    have hle := (natDegree_toPolyY_le_totalDegree
      (rename (Equiv.swap (0 : Fin 2) 1) (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ))).trans
      (totalDegree_rename_le _ _)
    rw [← toPolyX_eq_toPolyY_rename_swap] at hle
    have htoX : toPolyX (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ) =
        Polynomial.X ^ 2 + Polynomial.C Polynomial.X := by
      rw [← toPolyXEquiv_apply, map_add, map_pow]; simp
    rwa [htoX, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow] at hle
  omega

/-- Explicit `resultantY` computation for the nonlinear shear `(X 0 + X 1 ^ 2, X 1)` over `ℚ`. -/
theorem resultantY_shearRat :
    resultantY (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) (X 1) =
      Polynomial.X - Polynomial.C (X 0 - X 1 ^ 2) := by
  let P₁ : (MvPolynomial (Fin 2) ℚ)[X][X] :=
    Polynomial.X ^ 2 + Polynomial.C (Polynomial.X - Polynomial.C (X 0))
  let P₂ : (MvPolynomial (Fin 2) ℚ)[X][X] := Polynomial.X - Polynomial.C (Polynomial.C (X 1))
  have hA : subLiftY (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) 0 = P₁ := by
    rw [subLiftY, ← toPolyYEquiv_apply, map_add, map_pow]; simp [P₁]; ring
  have hB : subLiftY (X 1 : MvPolynomial (Fin 2) ℚ) 1 = P₂ := by simp [subLiftY, P₂]
  have hA_deg : P₁.natDegree = 2 := by rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  change Polynomial.resultant (subLiftY _ 0) (subLiftY _ 1) = _
  rw [hA, hB]
  change Polynomial.resultant P₁ P₂ P₁.natDegree P₂.natDegree = _
  rw [hA_deg, Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_right _ _ _ hA_deg.le]
  simp [P₁]; ring

/-- Explicit `resultantX` computation for the nonlinear shear `(X 0 + X 1 ^ 2, X 1)` over `ℚ`. -/
theorem resultantX_shearRat :
    resultantX (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) (X 1) =
      Polynomial.X - Polynomial.C (X 1) := by
  let P₁ : (MvPolynomial (Fin 2) ℚ)[X][X] :=
    Polynomial.X + Polynomial.C (Polynomial.X ^ 2 - Polynomial.C (X 0))
  let P₂ : (MvPolynomial (Fin 2) ℚ)[X][X] := Polynomial.C (Polynomial.X - Polynomial.C (X 1))
  have hA : (toPolyX (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ)).map (Polynomial.mapRingHom C) -
      Polynomial.C (Polynomial.C (X 0)) = P₁ := by
    rw [← toPolyXEquiv_apply, map_add, map_pow]; simp [P₁]; ring
  have hB : (toPolyX (X 1 : MvPolynomial (Fin 2) ℚ)).map (Polynomial.mapRingHom C) -
      Polynomial.C (Polynomial.C (X 1)) = P₂ := by
    rw [toPolyX_X_one, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      ← Polynomial.C_sub]
  have hA_deg : P₁.natDegree = 1 := by rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X]
  rw [resultantX_def, hA, hB]
  change Polynomial.resultant P₁ P₂ P₁.natDegree P₂.natDegree = _
  rw [hA_deg, Polynomial.natDegree_C, Polynomial.resultant_C_zero_right, pow_one]

/-- Concrete verification of `IsPolyInverse` on the quadratic shear `![X 0 + X 1 ^ 2, X 1]` over
`ℚ` via the Adjamagbo–van den Essen resultant criterion. -/
theorem isPolyInverse_shearRat :
    IsPolyInverse
      (![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
      ![X 0 - X 1 ^ 2, X 1] :=
  isPolyInverse_of_resultantY_resultantX (u₁ := 1) (u₂ := 1)
    (by simp [resultantY_shearRat]) (by simp [resultantX_shearRat])

end ShearWitnesses

end MvPolynomial

namespace Polynomial

section SharpnessWitness

/-- **Exponent-sharpness counterexample** over `k := RatFunc ℚ` (`x := RatFunc.X`): for
`f := X ^ 2 - C x` and `g := X ^ 4 + X * (X ^ 2 - C x)`, both `f` and `g` are monic with `f`
irreducible, `resultant (f.map C) (g.map C - C X) = (X - C (x ^ 2)) ^ 2` has irreducible base
`X - C (x ^ 2)` and multiplicity `[AdjoinRoot f : k⟮AdjoinRoot.mk f g⟯] = 2`, whereas
`IntermediateField.adjoin k {f(X), g(X)} = ⊤` in `RatFunc k` has extension degree `1`. -/
theorem resultant_exponent_ne_ratFunc_finrank_witness :
    let k := RatFunc ℚ
    let x : k := RatFunc.X
    let f : k[X] := X ^ 2 - C x
    let g : k[X] := X ^ 4 + X * (X ^ 2 - C x)
    f.Monic ∧
      g.Monic ∧
      Irreducible f ∧
      Irreducible (X - C (x ^ 2) : k[X]) ∧
      resultant (f.map C) (g.map C - C X : k[X][X]) = (X - C (x ^ 2)) ^ 2 ∧
      IntermediateField.adjoin k {algebraMap k[X] (RatFunc k) f, algebraMap k[X] (RatFunc k) g} =
        ⊤ ∧
      Module.finrank
        (IntermediateField.adjoin k {algebraMap k[X] (RatFunc k) f, algebraMap k[X] (RatFunc k) g})
        (RatFunc k) = 1 := by
  let k := RatFunc ℚ; let x : k := RatFunc.X
  let f : k[X] := X ^ 2 - C x; let g : k[X] := X ^ 4 + X * (X ^ 2 - C x)
  have hf_monic : f.Monic := monic_X_pow_sub_C x (by decide)
  have hg_monic : g.Monic := by
    refine (monic_X_pow 4).add_of_left ?_
    have hdeg3 : (X * (X ^ 2 - C x) : k[X]).degree ≤ 3 := by
      refine (degree_mul_le _ _).trans ?_
      have h2 : (X ^ 2 - C x : k[X]).degree ≤ 2 :=
        (degree_sub_le _ _).trans (max_le (by simp) (degree_C_le.trans (by norm_num)))
      exact (add_le_add degree_X_le h2).trans_eq (by norm_num)
    exact hdeg3.trans_lt (by rw [degree_X_pow]; norm_num)
  have hf_irr : Irreducible f := TauCeti.irreducible_X_pow_sub_C_X ℚ 2
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  have hmk_g : AdjoinRoot.mk f g = algebraMap k (AdjoinRoot f) (x ^ 2) := by
    have hg_eq : g = (X ^ 2 + C x + X) * f + C (x ^ 2) := by dsimp only [f, g]; rw [C_pow]; ring
    rw [hg_eq, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, AdjoinRoot.mk_C,
      AdjoinRoot.algebraMap_eq]
  have hbot : k⟮AdjoinRoot.mk f g⟯ = ⊥ := by
    rw [hmk_g, adjoin_simple_eq_bot_iff]
    exact (⊥ : IntermediateField k (AdjoinRoot f)).algebraMap_mem (x ^ 2)
  have hfin2 : Module.finrank k⟮AdjoinRoot.mk f g⟯ (AdjoinRoot f) = 2 := by
    rw [hbot, IntermediateField.finrank_bot', TauCeti.finrank_adjoinRoot_X_pow_sub_C_X ℚ 2]
  have hf_deg : f.natDegree = 2 := by rw [show f = X ^ 2 - C x from rfl, natDegree_X_pow_sub_C]
  have hmin_g : minpoly k (AdjoinRoot.mk f g) = X - C (x ^ 2) := by rw [hmk_g, minpoly.eq_X_sub_C]
  have hres : resultant (f.map C) (g.map C - C X : k[X][X]) = (X - C (x ^ 2)) ^ 2 := by
    rw [resultant_map_C_sub_C_X_eq_pow_minpoly hf_monic g, hmin_g, hfin2, hf_deg]; ring
  let f_t : RatFunc k := algebraMap k[X] (RatFunc k) f
  let g_t : RatFunc k := algebraMap k[X] (RatFunc k) g
  let E : IntermediateField k (RatFunc k) := IntermediateField.adjoin k {f_t, g_t}
  have hE_top : E = ⊤ := by
    let t : RatFunc k := RatFunc.X
    have hft_mem : f_t ∈ E := subset_adjoin k _ (by simp)
    have hgt_mem : g_t ∈ E := subset_adjoin k _ (by simp)
    have hft_eq : f_t = t ^ 2 - algebraMap k (RatFunc k) x := by
      simp [f_t, f, t, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    have hgt_eq : g_t = t ^ 4 + t * f_t := by simp [g_t, g, f_t, f, t, RatFunc.algebraMap_X]
    have ht2_mem : t ^ 2 ∈ E := by
      have : f_t + algebraMap k (RatFunc k) x ∈ E := E.add_mem hft_mem (E.algebraMap_mem x)
      rwa [hft_eq, sub_add_cancel] at this
    have htf_mem : t * f_t ∈ E := by
      have ht4 : t ^ 4 ∈ E := (show t ^ 4 = (t ^ 2) ^ 2 by ring) ▸ E.pow_mem ht2_mem 2
      have : g_t - t ^ 4 ∈ E := E.sub_mem hgt_mem ht4
      rwa [hgt_eq, add_comm, add_sub_cancel_right] at this
    have hft_ne : f_t ≠ 0 := (map_ne_zero_iff (algebraMap k[X] (RatFunc k))
      (RatFunc.algebraMap_injective k)).mpr hf_monic.ne_zero
    have ht_mem : t ∈ E := (mul_inv_cancel_right₀ hft_ne t) ▸ E.mul_mem htf_mem (E.inv_mem hft_mem)
    exact top_unique ((RatFunc.adjoin_X (K := k)) ▸ adjoin_simple_le_iff.mpr ht_mem)
  have hfin1 : Module.finrank E (RatFunc k) = 1 := by rw [hE_top, IntermediateField.finrank_top]
  exact ⟨hf_monic, hg_monic, hf_irr, irreducible_X_sub_C (x ^ 2), hres, hE_top, hfin1⟩

end SharpnessWitness

end Polynomial

end
