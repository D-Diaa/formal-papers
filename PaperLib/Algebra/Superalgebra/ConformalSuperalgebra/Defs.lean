module

public import PaperLib.Algebra.Superalgebra.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Conformal Polynomial Calculus, Conformal Superalgebras, Varieties, and Derivations

Foundational algebraic framework for conformal superalgebras over arbitrary commutative rings `R` on
internally `ZMod 2`-graded `R[X]`-modules `(L, ℒ)`:

1. **Conformal polynomial calculus**: the translation operator `partialOp` (`∂`), its extension
   `partialPoly` (`1 ⊗ ∂`) to `R[X] ⊗[R] L`, `λ`-coefficient extraction `conformalCoeff` and
   `conformalExt`, evaluation at `λ = 0` (`conformalEvalZero`), divided-power `n`-th products
   `conformalNthProduct`, multivariate polynomial operator actions `conformalAct`, spectral
   substitution `conformalSubst`, the involutive `-∂ - λ` transform `conformalNegSub`, left and
   right sesquilinear extensions `conformalExtend`, `conformalLeft`, `conformalRight`, and
   multivariate spectral specialization `conformalEvalMv`.
2. **Conformal superalgebras and algebraic varieties**: parity-preserving (`IsEvenConformal`) and
   sesquilinear (`IsConformalSesquilinear`) `λ`-operations (`IsConformalSuperalgebra`), Koszul
   commutativity (`IsCommutativeConformal`) and skew-symmetry (`IsSkewSymmConformal`), associative
   and commutative associative conformal superalgebras (`IsAssociativeConformal`,
   `IsAssociativeConformalSuperalgebra`, `IsCommAssocConformalSuperalgebra`), Lie and Hom-Lie
   conformal superalgebras (`IsJacobiConformal`, `IsLieConformalSuperalgebra`,
   `IsHomLieConformalSuperalgebra`), and left-symmetric and Novikov conformal superalgebras
   (`IsLeftSymmetricConformal`, `IsNovikovConformal`).
3. **Conformal linear maps and derivations**: conformal linear maps (`IsConformalLinearMap`),
   parity-`0` unary conformal maps (`IsEvenConformalUnary`), conformal `δ`-derivations and conformal
   derivations (`IsConformalDeltaDerivation`, `IsConformalDerivation`), and ordinary `R[X]`-linear
   conformal derivations (`IsOrdinaryConformalDerivation`).

## Main definitions

- `PaperLib.ConformalSuperalgebra.partialOp`, `PaperLib.ConformalSuperalgebra.partialPoly`,
  `PaperLib.ConformalSuperalgebra.conformalCoeff`,
  `PaperLib.ConformalSuperalgebra.conformalEvalZero`,
  `PaperLib.ConformalSuperalgebra.conformalNthProduct`,
  `PaperLib.ConformalSuperalgebra.conformalAct`, `PaperLib.ConformalSuperalgebra.conformalSubst`,
  `PaperLib.ConformalSuperalgebra.conformalNegSub`,
  `PaperLib.ConformalSuperalgebra.conformalExtend`,
  `PaperLib.ConformalSuperalgebra.conformalLeft`,
  `PaperLib.ConformalSuperalgebra.conformalRight`,
  `PaperLib.ConformalSuperalgebra.conformalEvalMv`.
- `PaperLib.ConformalSuperalgebra.IsEvenConformal`,
  `PaperLib.ConformalSuperalgebra.IsEvenConformalUnary`,
  `PaperLib.ConformalSuperalgebra.IsConformalSesquilinear`,
  `PaperLib.ConformalSuperalgebra.IsConformalSuperalgebra`,
  `PaperLib.ConformalSuperalgebra.IsCommutativeConformal`,
  `PaperLib.ConformalSuperalgebra.IsSkewSymmConformal`,
  `PaperLib.ConformalSuperalgebra.IsAssociativeConformal`,
  `PaperLib.ConformalSuperalgebra.IsAssociativeConformalSuperalgebra`,
  `PaperLib.ConformalSuperalgebra.IsCommAssocConformalSuperalgebra`,
  `PaperLib.ConformalSuperalgebra.IsJacobiConformal`,
  `PaperLib.ConformalSuperalgebra.IsLieConformalSuperalgebra`,
  `PaperLib.ConformalSuperalgebra.IsHomLieConformalSuperalgebra`,
  `PaperLib.ConformalSuperalgebra.IsLeftSymmetricConformal`,
  `PaperLib.ConformalSuperalgebra.IsNovikovConformal`,
  `PaperLib.ConformalSuperalgebra.IsConformalLinearMap`,
  `PaperLib.ConformalSuperalgebra.IsConformalDeltaDerivation`,
  `PaperLib.ConformalSuperalgebra.IsConformalDerivation`,
  `PaperLib.ConformalSuperalgebra.IsOrdinaryConformalDerivation`.

## Main results

- `PaperLib.ConformalSuperalgebra.conformalExt`, `PaperLib.ConformalSuperalgebra.conformal_eq_sum`,
  `PaperLib.ConformalSuperalgebra.conformalNegSub_conformalNegSub`,
  `PaperLib.ConformalSuperalgebra.conformalEvalMv_conformalRight`,
  `PaperLib.ConformalSuperalgebra.conformalEvalMv_conformalLeft`,
  `PaperLib.ConformalSuperalgebra.isEvenConformalUnary_smul_mk`,
  `PaperLib.ConformalSuperalgebra.isEvenConformalUnary_partialOp`,
  `PaperLib.ConformalSuperalgebra.IsConformalSuperalgebra.isOrdinaryConformalDerivation_partialOp`.

## References

- V. G. Kac, *Vertex Algebras for Beginners*, AMS University Lecture Series 10, 1998,
  DOI `10.1090/ulect/010`.
- A. D'Andrea and V. G. Kac, *Structure theory of finite conformal algebras*, Selecta Math. (N.S.)
  4 (1998), 377–418, DOI `10.1007/s000290050036`.
- D. Fattori and V. G. Kac, *Classification of finite simple Lie conformal superalgebras*, J.
  Algebra 258 (2002), 23–59, DOI `10.1016/s0021-8693(02)00504-5`.
-/

public section
noncomputable section

open scoped TensorProduct
open Polynomial

namespace PaperLib.ConformalSuperalgebra

/-! ### Translation operators, coefficient extraction, and divided-power `n`-th products -/

section PartialOp
variable (R L : Type*) [CommRing R] [AddCommGroup L] [Module R[X] L]

/-- The translation operator `∂ : L →ₗ[R[X]] L` acting as scalar multiplication by `X : R[X]`. -/
@[expose] def partialOp : L →ₗ[R[X]] L where
  toFun a := (Polynomial.X : R[X]) • a
  map_add' a b := smul_add Polynomial.X a b
  map_smul' _ _ := by simp [smul_smul, mul_comm]
theorem partialOp_def : partialOp R L =
    { toFun := fun a ↦ (Polynomial.X : R[X]) • a
      map_add' := fun a b ↦ smul_add Polynomial.X a b
      map_smul' := fun _ _ ↦ by simp [smul_smul, mul_comm] } := rfl
@[simp, grind =] theorem partialOp_apply (a : L) : partialOp R L a = (Polynomial.X : R[X]) • a :=
  rfl
end PartialOp

section PartialPoly
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Extension `1 ⊗ ∂` of `partialOp R L` to `R[X] ⊗[R] L`. -/
@[expose] def partialPoly : (R[X] ⊗[R] L) →ₗ[R] (R[X] ⊗[R] L) :=
  LinearMap.lTensor R[X] ((partialOp R L).restrictScalars R)
theorem partialPoly_def :
    partialPoly (R := R) (L := L) = LinearMap.lTensor R[X] ((partialOp R L).restrictScalars R) :=
  rfl
@[simp, grind =] theorem partialPoly_tmul (p : R[X]) (a : L) :
    partialPoly (p ⊗ₜ[R] a) = p ⊗ₜ[R] partialOp R L a := rfl
/-- `partialPoly` commutes with `R[X]`-scalar multiplication in the spectral variable `λ`. -/
theorem partialPoly_smul (q : R[X]) (F : R[X] ⊗[R] L) :
    partialPoly (q • F) = q • partialPoly F :=
  TensorProduct.inductionOn F (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
end PartialPoly

section ConformalCoeff
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Coefficient extraction `p ⊗ₜ[R] a ↦ p.coeff n • a` on `R[X] ⊗[R] L`. -/
@[expose] def conformalCoeff (n : ℕ) : (R[X] ⊗[R] L) →ₗ[R] L :=
  TensorProduct.lift ((LinearMap.lsmul R L).comp (Polynomial.lcoeff R n))
theorem conformalCoeff_def (n : ℕ) : conformalCoeff (R := R) (L := L) n =
    TensorProduct.lift ((LinearMap.lsmul R L).comp (Polynomial.lcoeff R n)) := rfl
@[simp, grind =] theorem conformalCoeff_tmul (n : ℕ) (p : R[X]) (a : L) :
    conformalCoeff n (p ⊗ₜ[R] a) = p.coeff n • a := rfl

/-- Coefficient extraction on a monomial pure tensor `(X ^ n) ⊗ₜ[R] a`. -/
theorem conformalCoeff_X_pow_tmul (n m : ℕ) (a : L) :
    conformalCoeff m (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a) = if m = n then a else 0 := by
  rw [conformalCoeff_tmul, Polynomial.coeff_X_pow]; split_ifs <;> simp

/-- Coefficient extraction commutes with `LinearMap.lTensor R[X] f`. -/
theorem conformalCoeff_lTensor {M : Type*} [AddCommGroup M] [Module R M]
    (f : L →ₗ[R] M) (n : ℕ) (F : R[X] ⊗[R] L) :
    conformalCoeff n (LinearMap.lTensor R[X] f F) = f (conformalCoeff n F) :=
  TensorProduct.inductionOn F (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp [hx, hy])

/-- Zeroth coefficient of `X • F` vanishes. -/
@[simp, grind =] theorem conformalCoeff_zero_X_smul (F : R[X] ⊗[R] L) :
    conformalCoeff 0 ((Polynomial.X : R[X]) • F) = 0 :=
  TensorProduct.inductionOn F (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

/-- `(n + 1)`-st coefficient of `X • F` equals `conformalCoeff n F`. -/
@[simp, grind =] theorem conformalCoeff_succ_X_smul (n : ℕ) (F : R[X] ⊗[R] L) :
    conformalCoeff (n + 1) ((Polynomial.X : R[X]) • F) = conformalCoeff n F :=
  TensorProduct.inductionOn F
    (fun p _ ↦ by simp [TensorProduct.smul_tmul', mul_comm Polynomial.X p])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

private lemma exists_conformal_eq_sum_range_ge (F : R[X] ⊗[R] L) :
    ∃ N : ℕ, ∀ M ≥ N, F = ∑ n ∈ Finset.range M,
      ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] conformalCoeff n F := by
  refine TensorProduct.inductionOn F (fun p a ↦ ⟨p.natDegree + 1, fun M hM ↦ ?_⟩)
    (fun x y hx hy ↦ ?_)
  · have hp : p = ∑ n ∈ Finset.range M, p.coeff n • (Polynomial.X : R[X]) ^ n := by
      simpa [Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def, Polynomial.algebraMap_eq]
        using p.as_sum_range' M (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hM)
    conv_lhs => rw [hp]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [TensorProduct.smul_tmul, conformalCoeff_tmul]
  · rcases hx with ⟨N₁, h₁⟩; rcases hy with ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
    conv_lhs => rw [h₁ M ((le_max_left _ _).trans hM), h₂ M ((le_max_right _ _).trans hM)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_add, TensorProduct.tmul_add]

/-- Two elements of `R[X] ⊗[R] L` are equal when all their `λ`-coefficients agree. -/
theorem conformalExt {F G : R[X] ⊗[R] L}
    (h : ∀ n : ℕ, conformalCoeff n F = conformalCoeff n G) : F = G := by
  rcases exists_conformal_eq_sum_range_ge F with ⟨N₁, h₁⟩
  rcases exists_conformal_eq_sum_range_ge G with ⟨N₂, h₂⟩
  rw [h₁ (max N₁ N₂) (le_max_left _ _), h₂ (max N₁ N₂) (le_max_right _ _)]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]

/-- Two elements of `R[X] ⊗[R] L` coincide iff all their `λ`-coefficients coincide. -/
theorem conformalExt_iff {F G : R[X] ⊗[R] L} :
    F = G ↔ ∀ n : ℕ, conformalCoeff n F = conformalCoeff n G :=
  ⟨fun h _ ↦ h ▸ rfl, conformalExt⟩

/-- Every element of `R[X] ⊗[R] L` has vanishing `λ`-coefficients above some degree bound `N`. -/
theorem eventually_conformalCoeff_eq_zero (F : R[X] ⊗[R] L) :
    ∃ N : ℕ, ∀ n ≥ N, conformalCoeff n F = 0 := by
  rcases exists_conformal_eq_sum_range_ge F with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hN N le_rfl, map_sum]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [conformalCoeff_X_pow_tmul,
      ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hn))]

/-- Monomial expansion of `F : R[X] ⊗[R] L` up to any bound `N` above which `conformalCoeff` is
zero. -/
theorem conformal_eq_sum {F : R[X] ⊗[R] L} {N : ℕ} (hN : ∀ n ≥ N, conformalCoeff n F = 0) :
    F = ∑ n ∈ Finset.range N, ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] conformalCoeff n F := by
  refine conformalExt fun m ↦ ?_
  rw [map_sum]
  by_cases hm : m < N
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by rw [conformalCoeff_X_pow_tmul, ite_eq_right hkm.symm])
      (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm'),
      conformalCoeff_X_pow_tmul, ite_eq_left rfl]
  · rw [hN m (Nat.le_of_not_lt hm), Finset.sum_eq_zero fun k hk ↦ ?_]
    have hlt := Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_not_lt hm)
    rw [conformalCoeff_X_pow_tmul, ite_eq_right (Nat.ne_of_gt hlt)]

/-- Every `F : R[X] ⊗[R] L` admits a finite expansion in `(X ^ n) ⊗ₜ[R] conformalCoeff n F`. -/
theorem exists_conformal_eq_sum (F : R[X] ⊗[R] L) :
    ∃ N : ℕ, F = ∑ n ∈ Finset.range N, ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] conformalCoeff n F := by
  rcases eventually_conformalCoeff_eq_zero F with ⟨N, hN⟩; exact ⟨N, conformal_eq_sum hN⟩

/-- Evaluation `λ ↦ 0` on `R[X] ⊗[R] L`, defined as `conformalCoeff 0`. -/
@[expose] def conformalEvalZero : (R[X] ⊗[R] L) →ₗ[R] L := conformalCoeff 0
theorem conformalEvalZero_def : conformalEvalZero (R := R) (L := L) = conformalCoeff 0 := rfl
@[simp, grind =] theorem conformalEvalZero_tmul (p : R[X]) (a : L) :
    conformalEvalZero (p ⊗ₜ[R] a) = p.eval 0 • a := by
  rw [conformalEvalZero_def, conformalCoeff_tmul, Polynomial.coeff_zero_eq_eval_zero]

/-- Divided-power `n`-th conformal product `(a, b) ↦ n! • conformalCoeff n (op a b)`. -/
@[expose]
def conformalNthProduct (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (n : ℕ) : L →ₗ[R] L →ₗ[R] L where
  toFun a := ((Nat.factorial n : R) • conformalCoeff n).comp (op a)
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [smul_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]
theorem conformalNthProduct_def (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (n : ℕ) :
    conformalNthProduct op n =
      { toFun := fun a ↦ ((Nat.factorial n : R) • conformalCoeff n).comp (op a)
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] } :=
  rfl
@[simp, grind =] theorem conformalNthProduct_apply
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (n : ℕ) (a b : L) :
    conformalNthProduct op n a b = (Nat.factorial n : R) • conformalCoeff n (op a b) := rfl
/-- The `0`-th conformal product coincides with evaluation at `λ = 0`. -/
theorem conformalNthProduct_zero (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (a b : L) :
    conformalNthProduct op 0 a b = conformalEvalZero (op a b) := by
  rw [conformalNthProduct_apply, Nat.factorial_zero, Nat.cast_one, one_smul, conformalEvalZero_def]
end ConformalCoeff

section ConformalCoeffPartial
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Extracting the `n`-th `λ`-coefficient commutes with `partialPoly` via `partialOp R L`. -/
@[simp, grind =] theorem conformalCoeff_partialPoly (n : ℕ) (F : R[X] ⊗[R] L) :
    conformalCoeff n (partialPoly F) = partialOp R L (conformalCoeff n F) := by
  rw [partialPoly_def, conformalCoeff_lTensor, LinearMap.coe_restrictScalars, partialOp_apply]
end ConformalCoeffPartial

/-! ### Multivariate conformal operator calculus -/

section ConformalExtend
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- `MvPolynomial σ R`-linear extension `p ⊗ₜ[R] a ↦ p • ψ a` of `ψ : L →ₗ[R] (R[σ] ⊗[R] L)`. -/
@[expose] def conformalExtend {σ : Type*} (ψ : L →ₗ[R] (MvPolynomial σ R ⊗[R] L)) :
    (MvPolynomial σ R ⊗[R] L) →ₗ[R] (MvPolynomial σ R ⊗[R] L) :=
  TensorProduct.lift
    { toFun := fun p ↦ (Algebra.lsmul R R (MvPolynomial σ R ⊗[R] L) p).comp ψ
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
theorem conformalExtend_def {σ : Type*} (ψ : L →ₗ[R] (MvPolynomial σ R ⊗[R] L)) :
    conformalExtend ψ = TensorProduct.lift
      { toFun := fun p ↦ (Algebra.lsmul R R (MvPolynomial σ R ⊗[R] L) p).comp ψ
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := rfl
@[simp, grind =] theorem conformalExtend_tmul {σ : Type*} (ψ : L →ₗ[R] (MvPolynomial σ R ⊗[R] L))
    (p : MvPolynomial σ R) (a : L) : conformalExtend ψ (p ⊗ₜ[R] a) = p • ψ a := rfl
/-- `conformalExtend ψ` is `MvPolynomial σ R`-linear. -/
theorem conformalExtend_smul {σ : Type*} (ψ : L →ₗ[R] (MvPolynomial σ R ⊗[R] L))
    (p : MvPolynomial σ R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalExtend ψ (p • z) = p • conformalExtend ψ z :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [TensorProduct.smul_tmul', mul_smul])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
end ConformalExtend

section PolyCalculus
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Canonical `R`-algebra homomorphism `MvPolynomial (Option σ) R →ₐ[R] End_R(R[σ] ⊗[R] L)` sending
`X none` to `1 ⊗ ∂` and `X (some i)` to multiplication by `X i` on `MvPolynomial σ R`. -/
@[expose] def conformalAct {σ : Type*} :
    MvPolynomial (Option σ) R →ₐ[R] Module.End R (MvPolynomial σ R ⊗[R] L) :=
  (Polynomial.eval₂AlgHom (Algebra.lsmul R R (MvPolynomial σ R ⊗[R] L))
    (LinearMap.lTensor (MvPolynomial σ R) ((partialOp R L).restrictScalars R))
    (fun p ↦ (commute_iff_eq _ _).mpr (TensorProduct.ext' fun q a ↦ by
      simp [Algebra.lsmul_apply, TensorProduct.smul_tmul']))).comp
    (MvPolynomial.optionEquivLeft R σ).toAlgHom
theorem conformalAct_def {σ : Type*} : conformalAct (R := R) (L := L) (σ := σ) =
    (Polynomial.eval₂AlgHom (Algebra.lsmul R R (MvPolynomial σ R ⊗[R] L))
      (LinearMap.lTensor (MvPolynomial σ R) ((partialOp R L).restrictScalars R))
      (fun p ↦ (commute_iff_eq _ _).mpr (TensorProduct.ext' fun q a ↦ by
        simp [Algebra.lsmul_apply, TensorProduct.smul_tmul']))).comp
      (MvPolynomial.optionEquivLeft R σ).toAlgHom := rfl

@[simp, grind =] theorem conformalAct_X_none {σ : Type*} :
    conformalAct (R := R) (L := L) (MvPolynomial.X (none : Option σ)) =
      LinearMap.lTensor (MvPolynomial σ R) ((partialOp R L).restrictScalars R) := by
  simp [conformalAct_def]

@[simp, grind =] theorem conformalAct_X_some {σ : Type*} (i : σ) :
    conformalAct (R := R) (L := L) (MvPolynomial.X (some i)) =
      LinearMap.rTensor L (LinearMap.mulLeft R (MvPolynomial.X i)) := by
  simp only [conformalAct_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
  exact TensorProduct.ext' fun q a ↦ by simp [Algebra.lsmul_apply, TensorProduct.smul_tmul']

/-- `conformalAct` maps scalar constants `C r` to `algebraMap R (Module.End R _) r`. -/
@[grind =] theorem conformalAct_C {σ : Type*} (r : R) :
    conformalAct (R := R) (L := L) (MvPolynomial.C r : MvPolynomial (Option σ) R) =
      algebraMap R (Module.End R (MvPolynomial σ R ⊗[R] L)) r :=
  (conformalAct (R := R) (L := L) (σ := σ)).commutes r

/-- Multiplicativity of `conformalAct`. -/
theorem conformalAct_mul {σ : Type*} (P Q : MvPolynomial (Option σ) R) :
    conformalAct (R := R) (L := L) (P * Q) = conformalAct P * conformalAct Q :=
  map_mul conformalAct P Q
/-- Additivity of `conformalAct`. -/
theorem conformalAct_add {σ : Type*} (P Q : MvPolynomial (Option σ) R) :
    conformalAct (R := R) (L := L) (P + Q) = conformalAct P + conformalAct Q :=
  map_add conformalAct P Q
/-- `conformalAct` preserves `1`. -/
theorem conformalAct_one {σ : Type*} :
    conformalAct (R := R) (L := L) (1 : MvPolynomial (Option σ) R) = 1 := map_one conformalAct
/-- `conformalAct` preserves `0`. -/
theorem conformalAct_zero {σ : Type*} :
    conformalAct (R := R) (L := L) (0 : MvPolynomial (Option σ) R) = 0 := map_zero conformalAct
/-- Action of `conformalAct (X none)` on `p ⊗ₜ[R] a`. -/
theorem conformalAct_tmul_X_none {σ : Type*} (p : MvPolynomial σ R) (a : L) :
    conformalAct (MvPolynomial.X (none : Option σ)) (p ⊗ₜ[R] a) = p ⊗ₜ[R] partialOp R L a := by
  simp
/-- Action of `conformalAct (X (some i))` on `p ⊗ₜ[R] a`. -/
theorem conformalAct_tmul_X_some {σ : Type*} (i : σ) (p : MvPolynomial σ R) (a : L) :
    conformalAct (MvPolynomial.X (some i)) (p ⊗ₜ[R] a) = (MvPolynomial.X i * p) ⊗ₜ[R] a := by simp

/-- Any two operators in the image of `conformalAct` commute. -/
theorem conformalAct_comm {σ : Type*} (P Q : MvPolynomial (Option σ) R)
    (z : MvPolynomial σ R ⊗[R] L) :
    conformalAct P (conformalAct Q z) = conformalAct Q (conformalAct P z) := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

private lemma conformalAct_C_apply {σ : Type*} (r : R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalAct (MvPolynomial.C r) z = r • z := by
  rw [conformalAct_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]; rfl

/-- `conformalAct P` is `MvPolynomial σ R`-linear on `MvPolynomial σ R ⊗[R] L`. -/
theorem conformalAct_smul_mvPolynomial {σ : Type*} (P : MvPolynomial (Option σ) R)
    (q : MvPolynomial σ R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalAct P (q • z) = q • conformalAct P z := by
  have hX : ∀ (o : Option σ) (w : MvPolynomial σ R ⊗[R] L),
      conformalAct (MvPolynomial.X o) (q • w) = q • conformalAct (MvPolynomial.X o) w := fun o w ↦
    TensorProduct.inductionOn w (fun _ _ ↦ by cases o <;> simp [TensorProduct.smul_tmul',
      mul_left_comm]) (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
  induction P using MvPolynomial.induction_on generalizing z with
  | C r => rw [conformalAct_C_apply, conformalAct_C_apply, smul_comm]
  | add P₁ P₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | mul_X Q o ih => rw [map_mul, mul_apply_eq_comp, hX, ih, ← mul_apply_eq_comp, ← map_mul]

/-- Spectral variable substitution `p(λ) ⊗ₜ[R] a ↦ p(s) • (1 ⊗ₜ[R] a)` along `s`. -/
@[expose] def conformalSubst {σ : Type*} (s : MvPolynomial (Option σ) R) :
    (R[X] ⊗[R] L) →ₗ[R] (MvPolynomial σ R ⊗[R] L) :=
  TensorProduct.lift
    { toFun := fun p ↦ (conformalAct (Polynomial.aeval s p)).comp
        (TensorProduct.mk R (MvPolynomial σ R) L 1)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
theorem conformalSubst_def {σ : Type*} (s : MvPolynomial (Option σ) R) :
    conformalSubst (L := L) s = TensorProduct.lift
      { toFun := fun p ↦ (conformalAct (Polynomial.aeval s p)).comp
          (TensorProduct.mk R (MvPolynomial σ R) L 1)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := rfl
@[simp, grind =] theorem conformalSubst_tmul {σ : Type*} (s : MvPolynomial (Option σ) R)
    (p : R[X]) (a : L) :
    conformalSubst s (p ⊗ₜ[R] a) = conformalAct (Polynomial.aeval s p) (1 ⊗ₜ[R] a) := rfl
/-- Substituting `s` into `1 ⊗ₜ[R] a` yields `1 ⊗ₜ[R] a`. -/
theorem conformalSubst_one_tmul {σ : Type*} (s : MvPolynomial (Option σ) R) (a : L) :
    conformalSubst s ((1 : R[X]) ⊗ₜ[R] a) = 1 ⊗ₜ[R] a := by simp
/-- Substituting `s` into `X ⊗ₜ[R] a` yields `conformalAct s (1 ⊗ₜ[R] a)`. -/
theorem conformalSubst_X_tmul {σ : Type*} (s : MvPolynomial (Option σ) R) (a : L) :
    conformalSubst s ((Polynomial.X : R[X]) ⊗ₜ[R] a) = conformalAct s (1 ⊗ₜ[R] a) := by simp

/-- `conformalSubst s` intertwines `R[X]`-scalar multiplication with `conformalAct (aeval s q)`. -/
theorem conformalSubst_smul_poly {σ : Type*} (s : MvPolynomial (Option σ) R) (q : R[X])
    (F : R[X] ⊗[R] L) :
    conformalSubst s (q • F) = conformalAct (Polynomial.aeval s q) (conformalSubst s F) :=
  TensorProduct.inductionOn F (fun _ _ ↦ by simp [TensorProduct.smul_tmul', map_mul])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

/-- `conformalSubst s` intertwines `partialPoly` with `conformalAct (X none)`. -/
theorem conformalSubst_partialPoly {σ : Type*} (s : MvPolynomial (Option σ) R) (F : R[X] ⊗[R] L) :
    conformalSubst s (partialPoly F) = conformalAct (MvPolynomial.X none) (conformalSubst s F) :=
  TensorProduct.inductionOn F
    (fun _ _ ↦ by rw [partialPoly_tmul, conformalSubst_tmul, conformalSubst_tmul,
      ← conformalAct_tmul_X_none, conformalAct_comm])
    (fun _ _ hx hy ↦ by simp [hx, hy])

/-- `conformalSubst s` commutes with `LinearMap.lTensor` along any `R[X]`-linear map `D`. -/
theorem conformalSubst_lTensor {σ : Type*} (s : MvPolynomial (Option σ) R) (D : L →ₗ[R[X]] L)
    (F : R[X] ⊗[R] L) :
    conformalSubst s (LinearMap.lTensor R[X] (D.restrictScalars R) F) =
      LinearMap.lTensor (MvPolynomial σ R) (D.restrictScalars R) (conformalSubst s F) := by
  have hX : ∀ (o : Option σ) (w : MvPolynomial σ R ⊗[R] L),
      conformalAct (MvPolynomial.X o) (LinearMap.lTensor (MvPolynomial σ R) (D.restrictScalars R) w)
        = LinearMap.lTensor (MvPolynomial σ R) (D.restrictScalars R)
            (conformalAct (MvPolynomial.X o) w) := fun o w ↦
    TensorProduct.inductionOn w (fun _ _ ↦ by cases o <;> simp) (fun _ _ hx hy ↦ by simp [hx, hy])
  have hact : ∀ (P : MvPolynomial (Option σ) R) (z : MvPolynomial σ R ⊗[R] L),
      conformalAct P (LinearMap.lTensor (MvPolynomial σ R) (D.restrictScalars R) z) =
        LinearMap.lTensor (MvPolynomial σ R) (D.restrictScalars R) (conformalAct P z) := by
    intro P z
    induction P using MvPolynomial.induction_on generalizing z with
    | C r => rw [conformalAct_C_apply, conformalAct_C_apply, map_smul]
    | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X Q o ih =>
      rw [map_mul, mul_apply_eq_comp, hX, ih, ← mul_apply_eq_comp (conformalAct Q), ← map_mul]
  exact TensorProduct.inductionOn F (fun _ _ ↦ by simp [← hact]) (fun _ _ hx hy ↦ by simp [hx, hy])

/-- The involutive conformal substitution `λ ↦ -∂ - λ` on `R[X] ⊗[R] L`. -/
@[expose] def conformalNegSub : (R[X] ⊗[R] L) →ₗ[R] (R[X] ⊗[R] L) :=
  TensorProduct.lift
    { toFun := fun (p : R[X]) ↦
        (Polynomial.aeval (-partialPoly - Algebra.lsmul R R (R[X] ⊗[R] L) (Polynomial.X : R[X]) :
          Module.End R (R[X] ⊗[R] L)) p).comp (TensorProduct.mk R R[X] L 1)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
theorem conformalNegSub_def : conformalNegSub (R := R) (L := L) = TensorProduct.lift
    { toFun := fun (p : R[X]) ↦
        (Polynomial.aeval (-partialPoly - Algebra.lsmul R R (R[X] ⊗[R] L) (Polynomial.X : R[X]) :
          Module.End R (R[X] ⊗[R] L)) p).comp (TensorProduct.mk R R[X] L 1)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp } := rfl
/-- Evaluation of `conformalNegSub` on `p ⊗ₜ[R] a`. -/
theorem conformalNegSub_tmul (p : R[X]) (a : L) :
    conformalNegSub (p ⊗ₜ[R] a) =
      Polynomial.aeval (-partialPoly - Algebra.lsmul R R (R[X] ⊗[R] L) (Polynomial.X : R[X]) :
        Module.End R (R[X] ⊗[R] L)) p (1 ⊗ₜ[R] a) := rfl
@[simp, grind =] theorem conformalNegSub_one_tmul (a : L) :
    conformalNegSub ((1 : R[X]) ⊗ₜ[R] a) = 1 ⊗ₜ[R] a := by simp [conformalNegSub_tmul]

/-- Action of `conformalNegSub` on `X ⊗ₜ[R] a`. -/
theorem conformalNegSub_X_tmul (a : L) :
    conformalNegSub ((Polynomial.X : R[X]) ⊗ₜ[R] a) =
      -(partialPoly (1 ⊗ₜ[R] a) + (Polynomial.X : R[X]) ⊗ₜ[R] a) := by
  rw [conformalNegSub_tmul, Polynomial.aeval_X, LinearMap.sub_apply, LinearMap.neg_apply,
    Algebra.lsmul_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, neg_add]; rfl

/-- `conformalNegSub` commutes with `partialPoly`. -/
theorem conformalNegSub_partialPoly (F : R[X] ⊗[R] L) :
    conformalNegSub (partialPoly F) = partialPoly (conformalNegSub F) := by
  let E : Module.End R (R[X] ⊗[R] L) :=
    -partialPoly - Algebra.lsmul R R (R[X] ⊗[R] L) (Polynomial.X : R[X])
  have hcomm : Commute (partialPoly (R := R) (L := L)) E :=
    (commute_iff_eq _ _).mpr (LinearMap.ext fun _ ↦ by simp [E, Algebra.lsmul_apply,
      partialPoly_smul])
  have haeval : ∀ p : R[X], Commute (partialPoly (R := R) (L := L)) (Polynomial.aeval E p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (hcomm.pow_right n).smul_right r
  refine TensorProduct.inductionOn F (fun p a ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
  rw [partialPoly_tmul, conformalNegSub_tmul, conformalNegSub_tmul]
  have h1 : (1 : R[X]) ⊗ₜ[R] partialOp R L a = partialPoly (1 ⊗ₜ[R] a) := rfl
  rw [h1, ← mul_apply_eq_comp, (haeval p).symm.eq, mul_apply_eq_comp]

/-- Action of `conformalNegSub` on `X • F`. -/
theorem conformalNegSub_smul_X (F : R[X] ⊗[R] L) :
    conformalNegSub ((Polynomial.X : R[X]) • F) =
      -partialPoly (conformalNegSub F) - (Polynomial.X : R[X]) • conformalNegSub F :=
  TensorProduct.inductionOn F
    (fun _ _ ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, conformalNegSub_tmul, map_mul, mul_apply_eq_comp,
        Polynomial.aeval_X, ← conformalNegSub_tmul]; rfl)
    (fun _ _ hx hy ↦ by simp only [smul_add, map_add, hx, hy]; abel)

private lemma conformalNegSub_X_pow_tmul_involutive (n : ℕ) (a : L) :
    conformalNegSub (conformalNegSub (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a)) =
      ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : ((Polynomial.X : R[X]) ^ (n + 1)) ⊗ₜ[R] a =
        (Polynomial.X : R[X]) • (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, pow_succ']
    rw [hpow, conformalNegSub_smul_X, map_sub, map_neg, conformalNegSub_partialPoly,
      conformalNegSub_smul_X, ih]; abel

/-- `conformalNegSub` is an involution on `R[X] ⊗[R] L`. -/
@[simp, grind =] theorem conformalNegSub_conformalNegSub (F : R[X] ⊗[R] L) :
    conformalNegSub (conformalNegSub F) = F := by
  rcases exists_conformal_eq_sum F with ⟨N, hF⟩
  conv_lhs => rw [hF]
  conv_rhs => rw [hF]
  simp only [map_sum, conformalNegSub_X_pow_tmul_involutive]

private lemma conformalSubst_conformalNegSub_X_pow {σ : Type*} (s : MvPolynomial (Option σ) R)
    (n : ℕ) (a : L) :
    conformalSubst s (conformalNegSub (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a)) =
      conformalSubst (-MvPolynomial.X none - s) (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : ((Polynomial.X : R[X]) ^ (n + 1)) ⊗ₜ[R] a =
        (Polynomial.X : R[X]) • (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, pow_succ']
    rw [hpow, conformalNegSub_smul_X, map_sub, map_neg, conformalSubst_partialPoly,
      conformalSubst_smul_poly, Polynomial.aeval_X, ih, conformalSubst_smul_poly,
      Polynomial.aeval_X, sub_eq_add_neg (-MvPolynomial.X none) s, map_add, map_neg, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.neg_apply, sub_eq_add_neg]

/-- Substituting `s` after `conformalNegSub` equals substituting `-X none - s`. -/
theorem conformalSubst_conformalNegSub {σ : Type*} (s : MvPolynomial (Option σ) R)
    (F : R[X] ⊗[R] L) :
    conformalSubst s (conformalNegSub F) = conformalSubst (-MvPolynomial.X none - s) F := by
  rcases exists_conformal_eq_sum F with ⟨N, hF⟩
  conv_lhs => rw [hF]
  conv_rhs => rw [hF]
  simp only [map_sum, conformalSubst_conformalNegSub_X_pow]

/-- Master semilinearity identity for `conformalExtend ψ` with respect to `conformalAct`. -/
theorem conformalExtend_conformalAct {σ : Type*} {ψ : L →ₗ[R] (MvPolynomial σ R ⊗[R] L)}
    {d : MvPolynomial (Option σ) R} (hψ : ∀ a : L, ψ (partialOp R L a) = conformalAct d (ψ a))
    (P : MvPolynomial (Option σ) R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalExtend ψ (conformalAct P z) =
      conformalAct (MvPolynomial.aeval (fun o ↦ o.elim d (fun i ↦ MvPolynomial.X (some i))) P)
        (conformalExtend ψ z) := by
  have hX : ∀ (o : Option σ) (w : MvPolynomial σ R ⊗[R] L),
      conformalExtend ψ (conformalAct (MvPolynomial.X o) w) =
        conformalAct (o.elim d (fun i ↦ MvPolynomial.X (some i))) (conformalExtend ψ w) :=
    fun o w ↦ TensorProduct.inductionOn w (fun p a ↦ by
      cases o with
      | none =>
        rw [conformalAct_tmul_X_none, conformalExtend_tmul, hψ a, Option.elim_none,
          ← conformalAct_smul_mvPolynomial, ← conformalExtend_tmul]
      | some i =>
        rw [conformalAct_tmul_X_some, conformalExtend_tmul, Option.elim_some, conformalExtend_tmul]
        have hsmul : ∀ u : MvPolynomial σ R ⊗[R] L,
            conformalAct (MvPolynomial.X (some i)) u = MvPolynomial.X i • u := fun u ↦
          TensorProduct.inductionOn u
            (fun _ _ ↦ by rw [conformalAct_tmul_X_some, ← smul_eq_mul, ← TensorProduct.smul_tmul'])
            (fun _ _ hu hv ↦ by rw [map_add, hu, hv, smul_add])
        rw [hsmul, mul_smul]) (fun _ _ hx hy ↦ by simp [hx, hy])
  induction P using MvPolynomial.induction_on generalizing z with
  | C r => rw [conformalAct_C_apply, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
      conformalAct_C_apply, map_smul]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X Q o ih =>
    rw [map_mul, mul_apply_eq_comp, ih, hX, ← mul_apply_eq_comp, ← map_mul,
      map_mul (MvPolynomial.aeval _), MvPolynomial.aeval_X]

/-- Left-nested conformal extension `(p ⊗ₜ u, c) ↦ p • conformalSubst s (op u c)`. -/
@[expose]
def conformalLeft {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (s : MvPolynomial (Option σ) R) :
    (MvPolynomial σ R ⊗[R] L) →ₗ[R] L →ₗ[R] (MvPolynomial σ R ⊗[R] L) :=
  LinearMap.flip
    { toFun := fun c ↦ conformalExtend ((conformalSubst s).comp (op.flip c))
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_add]
      map_smul' := fun r _ ↦ TensorProduct.ext' fun p _ ↦ by
        simp only [conformalExtend_tmul, LinearMap.comp_apply, LinearMap.flip_apply, map_smul,
          RingHom.id_apply, LinearMap.smul_apply]; exact smul_comm p r _ }
theorem conformalLeft_def {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) (A : MvPolynomial σ R ⊗[R] L) (c : L) :
    conformalLeft op s A c = conformalExtend ((conformalSubst s).comp (op.flip c)) A := rfl
@[simp, grind =] theorem conformalLeft_tmul {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) (p : MvPolynomial σ R) (u c : L) :
    conformalLeft op s (p ⊗ₜ[R] u) c = p • conformalSubst s (op u c) := rfl
/-- `conformalLeft op s` is `MvPolynomial σ R`-linear in its left tensor argument. -/
theorem conformalLeft_smul {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) (p : MvPolynomial σ R) (A : MvPolynomial σ R ⊗[R] L) (c : L) :
    conformalLeft op s (p • A) c = p • conformalLeft op s A c := conformalExtend_smul _ p A

/-- Right-nested conformal extension `(a, p ⊗ₜ w) ↦ p • conformalSubst s (op a w)`. -/
@[expose] def conformalRight {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) :
    L →ₗ[R] (MvPolynomial σ R ⊗[R] L) →ₗ[R] (MvPolynomial σ R ⊗[R] L) where
  toFun a := conformalExtend ((conformalSubst s).comp (op a))
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [smul_add]
  map_smul' r _ := TensorProduct.ext' fun p _ ↦ by
    simp only [conformalExtend_tmul, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      RingHom.id_apply]; exact smul_comm p r _
theorem conformalRight_def {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) (a : L) (B : MvPolynomial σ R ⊗[R] L) :
    conformalRight op s a B = conformalExtend ((conformalSubst s).comp (op a)) B := rfl
@[simp, grind =] theorem conformalRight_tmul {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) (a : L) (p : MvPolynomial σ R) (w : L) :
    conformalRight op s a (p ⊗ₜ[R] w) = p • conformalSubst s (op a w) := rfl
/-- `conformalRight op s a` is `MvPolynomial σ R`-linear in its right tensor argument. -/
theorem conformalRight_smul {σ : Type*} (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (s : MvPolynomial (Option σ) R) (a : L) (p : MvPolynomial σ R) (B : MvPolynomial σ R ⊗[R] L) :
    conformalRight op s a (p • B) = p • conformalRight op s a B := conformalExtend_smul _ p B

/-- Multivariate spectral specialization `(R[σ] ⊗[R] L) →ₗ[R] (R[τ] ⊗[R] L)` along
`f : σ → MvPolynomial (Option τ) R`. -/
@[expose] def conformalEvalMv {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R) :
    (MvPolynomial σ R ⊗[R] L) →ₗ[R] (MvPolynomial τ R ⊗[R] L) :=
  TensorProduct.lift
    { toFun := fun p ↦ (conformalAct (MvPolynomial.aeval f p)).comp
        (TensorProduct.mk R (MvPolynomial τ R) L 1)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
theorem conformalEvalMv_def {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R) :
    conformalEvalMv (L := L) f = TensorProduct.lift
      { toFun := fun p ↦ (conformalAct (MvPolynomial.aeval f p)).comp
          (TensorProduct.mk R (MvPolynomial τ R) L 1)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := rfl
@[simp, grind =] theorem conformalEvalMv_tmul {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R)
    (p : MvPolynomial σ R) (a : L) :
    conformalEvalMv f (p ⊗ₜ[R] a) = conformalAct (MvPolynomial.aeval f p) (1 ⊗ₜ[R] a) := rfl

/-- `conformalEvalMv f` intertwines `MvPolynomial σ R`-scalar multiplication with `conformalAct`. -/
theorem conformalEvalMv_smul {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R)
    (q : MvPolynomial σ R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalEvalMv f (q • z) = conformalAct (MvPolynomial.aeval f q) (conformalEvalMv f z) :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [TensorProduct.smul_tmul', map_mul])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

/-- `conformalEvalMv f` intertwines `conformalAct P` with `conformalAct` along
`o ↦ o.elim (X none) f`. -/
theorem conformalEvalMv_conformalAct {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R)
    (P : MvPolynomial (Option σ) R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalEvalMv f (conformalAct P z) =
      conformalAct (MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none) f) P)
        (conformalEvalMv f z) := by
  have hX : ∀ (o : Option σ) (w : MvPolynomial σ R ⊗[R] L),
      conformalEvalMv f (conformalAct (MvPolynomial.X o) w) =
        conformalAct (o.elim (MvPolynomial.X none) f) (conformalEvalMv f w) :=
    fun o w ↦ TensorProduct.inductionOn w (fun p a ↦ by
      cases o with
      | none =>
        rw [conformalAct_tmul_X_none, conformalEvalMv_tmul, Option.elim_none,
          ← conformalAct_tmul_X_none, conformalAct_comm, conformalEvalMv_tmul]
      | some i =>
        rw [conformalAct_tmul_X_some, Option.elim_some, conformalEvalMv_tmul, map_mul,
          MvPolynomial.aeval_X, map_mul, mul_apply_eq_comp, conformalEvalMv_tmul])
      (fun _ _ hx hy ↦ by simp [hx, hy])
  induction P using MvPolynomial.induction_on generalizing z with
  | C r => rw [conformalAct_C_apply, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
      conformalAct_C_apply, map_smul]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X Q o ih =>
    rw [map_mul, mul_apply_eq_comp, ih, hX, ← mul_apply_eq_comp, ← map_mul,
      map_mul (MvPolynomial.aeval _), MvPolynomial.aeval_X]

/-- Specializing `conformalSubst s F` along `conformalEvalMv f` substitutes `o ↦ o.elim (X none) f`
into `s`. -/
theorem conformalEvalMv_conformalSubst {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R)
    (s : MvPolynomial (Option σ) R) (F : R[X] ⊗[R] L) :
    conformalEvalMv f (conformalSubst s F) =
      conformalSubst (MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none) f) s) F :=
  TensorProduct.inductionOn F (fun _ a ↦ by
    have h1 : (1 : Module.End R (MvPolynomial τ R ⊗[R] L)) (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] a := rfl
    rw [conformalSubst_tmul, conformalEvalMv_conformalAct, conformalEvalMv_tmul, map_one,
      conformalAct_one, h1, ← Polynomial.aeval_algHom_apply, conformalSubst_tmul])
    (fun _ _ hx hy ↦ by simp [hx, hy])

private lemma conformalRight_conformalSubst_tmul {σ : Type*}
    {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L,
      op₁ x (partialOp R L y) = partialPoly (op₁ x y) + (Polynomial.X : R[X]) • op₁ x y)
    (u s : MvPolynomial (Option σ) R) (a : L) (p : R[X]) (w : L) :
    conformalRight op₁ u a (conformalSubst s (p ⊗ₜ[R] w)) =
      conformalAct (Polynomial.aeval (MvPolynomial.aeval
        (fun o ↦ o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i))) s) p)
        (conformalSubst u (op₁ a w)) := by
  have hψ : ∀ y : L, ((conformalSubst u).comp (op₁ a)) (partialOp R L y) =
      conformalAct (MvPolynomial.X none + u) (((conformalSubst u).comp (op₁ a)) y) := fun y ↦ by
    simp only [LinearMap.comp_apply, hop₁ a y, map_add, conformalSubst_partialPoly,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.add_apply]
  rw [conformalRight_def, conformalSubst_tmul, conformalExtend_conformalAct hψ,
    conformalExtend_tmul, one_smul, LinearMap.comp_apply, Polynomial.aeval_algHom_apply]
private lemma conformalLeft_conformalSubst_tmul {σ : Type*}
    {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L, op₁ (partialOp R L x) y = -((Polynomial.X : R[X]) • op₁ x y))
    (t s : MvPolynomial (Option σ) R) (p : R[X]) (w c : L) :
    conformalLeft op₁ t (conformalSubst s (p ⊗ₜ[R] w)) c =
      conformalAct (Polynomial.aeval (MvPolynomial.aeval
        (fun o ↦ o.elim (-t) (fun i ↦ MvPolynomial.X (some i))) s) p)
        (conformalSubst t (op₁ w c)) := by
  have hψ : ∀ x : L, ((conformalSubst t).comp (op₁.flip c)) (partialOp R L x) =
      conformalAct (-t) (((conformalSubst t).comp (op₁.flip c)) x) := fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, hop₁ x c, map_neg,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.neg_apply]
  rw [conformalLeft_def, conformalSubst_tmul, conformalExtend_conformalAct hψ,
    conformalExtend_tmul, one_smul, LinearMap.comp_apply, LinearMap.flip_apply,
    Polynomial.aeval_algHom_apply]
/-- For right-sesquilinear `op₁`, `conformalRight op₁ u a (conformalSubst s F)` depends on `s`
only through its image under `none ↦ X none + u`, `some i ↦ X (some i)`. -/
theorem conformalRight_conformalSubst_congr {σ : Type*} {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L,
      op₁ x (partialOp R L y) = partialPoly (op₁ x y) + (Polynomial.X : R[X]) • op₁ x y)
    (u : MvPolynomial (Option σ) R) {s₁ s₂ : MvPolynomial (Option σ) R}
    (hs : MvPolynomial.aeval
        (fun o ↦ o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i))) s₁ =
      MvPolynomial.aeval
        (fun o ↦ o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i))) s₂)
    (a : L) (F : R[X] ⊗[R] L) :
    conformalRight op₁ u a (conformalSubst s₁ F) = conformalRight op₁ u a (conformalSubst s₂ F) :=
  TensorProduct.inductionOn F (fun _ _ ↦ by
    rw [conformalRight_conformalSubst_tmul hop₁, conformalRight_conformalSubst_tmul hop₁, hs])
    (fun _ _ hx hy ↦ by simp [hx, hy])
/-- For left-sesquilinear `op₁`, `conformalLeft op₁ t (conformalSubst s F) c` depends on `s`
only through its image under `none ↦ -t`, `some i ↦ X (some i)`. -/
theorem conformalLeft_conformalSubst_congr {σ : Type*} {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L, op₁ (partialOp R L x) y = -((Polynomial.X : R[X]) • op₁ x y))
    (t : MvPolynomial (Option σ) R) {s₁ s₂ : MvPolynomial (Option σ) R}
    (hs : MvPolynomial.aeval (fun o ↦ o.elim (-t) (fun i ↦ MvPolynomial.X (some i))) s₁ =
      MvPolynomial.aeval (fun o ↦ o.elim (-t) (fun i ↦ MvPolynomial.X (some i))) s₂)
    (F : R[X] ⊗[R] L) (c : L) :
    conformalLeft op₁ t (conformalSubst s₁ F) c = conformalLeft op₁ t (conformalSubst s₂ F) c :=
  TensorProduct.inductionOn F (fun _ _ ↦ by
    rw [conformalLeft_conformalSubst_tmul hop₁, conformalLeft_conformalSubst_tmul hop₁, hs])
    (fun _ _ hx hy ↦ by simp [hx, hy])
/-- Specialization of `conformalEvalMv f` on `conformalRight op₁ u a (conformalSubst s F)` for
right-sesquilinear `op₁` and arbitrary `F : R[X] ⊗[R] L`. -/
theorem conformalEvalMv_conformalRight_conformalSubst {σ τ : Type*}
    (f : σ → MvPolynomial (Option τ) R) {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L,
      op₁ x (partialOp R L y) = partialPoly (op₁ x y) + (Polynomial.X : R[X]) • op₁ x y)
    (u s : MvPolynomial (Option σ) R) {u' s' : MvPolynomial (Option τ) R}
    (hu' : MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none) f) u = u')
    (hs' : MvPolynomial.aeval
        (fun o ↦ o.elim (MvPolynomial.X none + u') (fun j ↦ MvPolynomial.X (some j))) s' =
      MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none + u') f) s)
    (a : L) (F : R[X] ⊗[R] L) :
    conformalEvalMv f (conformalRight op₁ u a (conformalSubst s F)) =
      conformalRight op₁ u' a (conformalSubst s' F) :=
  TensorProduct.inductionOn F (fun _ _ ↦ by
    have hg : (fun (o : Option σ) ↦ MvPolynomial.aeval
          (fun (p : Option σ) ↦ p.elim (MvPolynomial.X none) f)
          (o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i)))) =
        (fun o ↦ o.elim (MvPolynomial.X none + u') f) := by
      funext o; cases o <;> simp [hu']
    rw [conformalRight_conformalSubst_tmul hop₁, conformalEvalMv_conformalAct,
      conformalEvalMv_conformalSubst, hu', ← Polynomial.aeval_algHom_apply,
      MvPolynomial.comp_aeval_apply, hg, ← hs', conformalRight_conformalSubst_tmul hop₁])
    (fun _ _ hx hy ↦ by simp [hx, hy])
/-- Specialization of `conformalEvalMv f` on `conformalRight op₁ u a (conformalSubst s (op₂ b c))`
for right-sesquilinear `op₁`. -/
theorem conformalEvalMv_conformalRight {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R)
    {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L,
      op₁ x (partialOp R L y) = partialPoly (op₁ x y) + (Polynomial.X : R[X]) • op₁ x y)
    (op₂ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (u s : MvPolynomial (Option σ) R)
    {u' s' : MvPolynomial (Option τ) R}
    (hu' : MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none) f) u = u')
    (hs' : MvPolynomial.aeval
        (fun o ↦ o.elim (MvPolynomial.X none + u') (fun j ↦ MvPolynomial.X (some j))) s' =
      MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none + u') f) s)
    (a b c : L) :
    conformalEvalMv f (conformalRight op₁ u a (conformalSubst s (op₂ b c))) =
      conformalRight op₁ u' a (conformalSubst s' (op₂ b c)) :=
  conformalEvalMv_conformalRight_conformalSubst f hop₁ u s hu' hs' a (op₂ b c)
/-- Specialization of `conformalEvalMv f` on `conformalLeft op₁ t (conformalSubst s F) c` for
left-sesquilinear `op₁` and arbitrary `F : R[X] ⊗[R] L`. -/
theorem conformalEvalMv_conformalLeft_conformalSubst {σ τ : Type*}
    (f : σ → MvPolynomial (Option τ) R) {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L, op₁ (partialOp R L x) y = -((Polynomial.X : R[X]) • op₁ x y))
    (t s : MvPolynomial (Option σ) R) {t' s' : MvPolynomial (Option τ) R}
    (ht' : MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none) f) t = t')
    (hs' : MvPolynomial.aeval (fun o ↦ o.elim (-t') (fun j ↦ MvPolynomial.X (some j))) s' =
      MvPolynomial.aeval (fun o ↦ o.elim (-t') f) s)
    (F : R[X] ⊗[R] L) (c : L) :
    conformalEvalMv f (conformalLeft op₁ t (conformalSubst s F) c) =
      conformalLeft op₁ t' (conformalSubst s' F) c :=
  TensorProduct.inductionOn F (fun _ _ ↦ by
    have hg : (fun (o : Option σ) ↦ MvPolynomial.aeval
          (fun (p : Option σ) ↦ p.elim (MvPolynomial.X none) f)
          (o.elim (-t) (fun i ↦ MvPolynomial.X (some i)))) =
        (fun o ↦ o.elim (-t') f) := by
      funext o; cases o <;> simp [ht']
    rw [conformalLeft_conformalSubst_tmul hop₁, conformalEvalMv_conformalAct,
      conformalEvalMv_conformalSubst, ht', ← Polynomial.aeval_algHom_apply,
      MvPolynomial.comp_aeval_apply, hg, ← hs', conformalLeft_conformalSubst_tmul hop₁])
    (fun _ _ hx hy ↦ by simp [hx, hy])

/-- Specialization of `conformalEvalMv f` on `conformalLeft op₁ t (conformalSubst s (op₂ a b)) c`
for left-sesquilinear `op₁`. -/
theorem conformalEvalMv_conformalLeft {σ τ : Type*} (f : σ → MvPolynomial (Option τ) R)
    {op₁ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (hop₁ : ∀ x y : L, op₁ (partialOp R L x) y = -((Polynomial.X : R[X]) • op₁ x y))
    (op₂ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (t s : MvPolynomial (Option σ) R)
    {t' s' : MvPolynomial (Option τ) R}
    (ht' : MvPolynomial.aeval (fun o ↦ o.elim (MvPolynomial.X none) f) t = t')
    (hs' : MvPolynomial.aeval (fun o ↦ o.elim (-t') (fun j ↦ MvPolynomial.X (some j))) s' =
      MvPolynomial.aeval (fun o ↦ o.elim (-t') f) s)
    (a b c : L) :
    conformalEvalMv f (conformalLeft op₁ t (conformalSubst s (op₂ a b)) c) =
      conformalLeft op₁ t' (conformalSubst s' (op₂ a b)) c :=
  conformalEvalMv_conformalLeft_conformalSubst f hop₁ t s ht' hs' (op₂ a b) c

end PolyCalculus

/-! ### Conformal superalgebras, commutativity, skew-symmetry, and algebraic varieties -/

section EvenConformal
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]

/-- A binary `λ`-operation `op` is even with respect to `ℒ` if all `λ`-coefficients of `op a b` lie
in `ℒ (i + j)` whenever `a ∈ ℒ i` and `b ∈ ℒ j`. -/
@[expose]
def IsEvenConformal (ℒ : ZMod 2 → Submodule R[X] L) (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄, a ∈ ℒ i → b ∈ ℒ j → ∀ n : ℕ, conformalCoeff n (op a b) ∈ ℒ (i + j)
theorem isEvenConformal_def (ℒ : ZMod 2 → Submodule R[X] L) (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsEvenConformal ℒ op = (∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄,
      a ∈ ℒ i → b ∈ ℒ j → ∀ n : ℕ, conformalCoeff n (op a b) ∈ ℒ (i + j)) := rfl
@[grind =] theorem isEvenConformal_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsEvenConformal ℒ op ↔ ∀ (i j : ZMod 2) (a b : L),
      a ∈ ℒ i → b ∈ ℒ j → ∀ n : ℕ, conformalCoeff n (op a b) ∈ ℒ (i + j) :=
  ⟨fun h _ _ _ _ ha hb n ↦ h ha hb n, fun h _ _ _ _ ha hb n ↦ h _ _ _ _ ha hb n⟩
/-- Membership of the `n`-th `λ`-coefficient for an even conformal binary operation. -/
theorem IsEvenConformal.coeff_mem {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsEvenConformal ℒ op)
    {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (n : ℕ) :
    conformalCoeff n (op a b) ∈ ℒ (i + j) := h ha hb n
/-- Membership of `conformalEvalZero (op a b)` for an even conformal binary operation. -/
theorem IsEvenConformal.evalZero_mem {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsEvenConformal ℒ op)
    {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    conformalEvalZero (op a b) ∈ ℒ (i + j) := h ha hb 0
/-- Membership of `conformalNthProduct op n a b` for an even conformal binary operation. -/
theorem IsEvenConformal.nthProduct_mem {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsEvenConformal ℒ op)
    {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (n : ℕ) :
    conformalNthProduct op n a b ∈ ℒ (i + j) := by
  rw [conformalNthProduct_apply, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (h ha hb n) _

/-- A unary `λ`-operator `φ` is even with respect to `ℒ` if `conformalCoeff n (φ a) ∈ ℒ i` for all
`a ∈ ℒ i`. -/
@[expose]
def IsEvenConformalUnary (ℒ : ZMod 2 → Submodule R[X] L) (φ : L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  ∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ i
theorem isEvenConformalUnary_def (ℒ : ZMod 2 → Submodule R[X] L) (φ : L →ₗ[R] (R[X] ⊗[R] L)) :
    IsEvenConformalUnary ℒ φ =
      (∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ i) := rfl
@[grind =] theorem isEvenConformalUnary_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {φ : L →ₗ[R] (R[X] ⊗[R] L)} :
    IsEvenConformalUnary ℒ φ ↔
      ∀ (i : ZMod 2) (a : L), a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ i :=
  ⟨fun h _ _ ha n ↦ h ha n, fun h _ _ ha n ↦ h _ _ ha n⟩
/-- Coefficient membership for `IsEvenConformalUnary`. -/
theorem IsEvenConformalUnary.coeff_mem {ℒ : ZMod 2 → Submodule R[X] L}
    {φ : L →ₗ[R] (R[X] ⊗[R] L)} (h : IsEvenConformalUnary ℒ φ) {i : ZMod 2} {a : L}
    (ha : a ∈ ℒ i) (n : ℕ) : conformalCoeff n (φ a) ∈ ℒ i := h ha n
/-- Tensoring a grading-preserving `R`-linear endomorphism on the left by `p : R[X]` yields a
parity-`0` unary conformal map. -/
theorem isEvenConformalUnary_smul_mk [IsScalarTower R R[X] L]
    (ℒ : ZMod 2 → Submodule R[X] L) (p : R[X]) {D : L →ₗ[R] L}
    (hD : ∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → D a ∈ ℒ i) :
    IsEvenConformalUnary ℒ ((TensorProduct.mk R R[X] L p).comp D) := fun _ _ ha n ↦ by
  simpa [conformalCoeff_tmul] using Submodule.smul_of_tower_mem (ℒ _) (p.coeff n) (hD ha)
/-- The translation map `a ↦ (1 : R[X]) ⊗ₜ[R] ∂ a` is a parity-`0` unary conformal map on every
`ZMod 2`-graded `R[X]`-module. -/
theorem isEvenConformalUnary_partialOp [IsScalarTower R R[X] L]
    (ℒ : ZMod 2 → Submodule R[X] L) :
    IsEvenConformalUnary ℒ
      ((TensorProduct.mk R R[X] L 1).comp ((partialOp R L).restrictScalars R)) :=
  isEvenConformalUnary_smul_mk ℒ 1 fun _ _ ha ↦ (ℒ _).smul_mem Polynomial.X ha
end EvenConformal

section Predicates
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Characterization of `IsEvenConformal ℒ op` via `lTensor R[X]` of `Superalgebra.proj ℒ`. -/
theorem isEvenConformal_iff_lTensor_proj {ℒ : ZMod 2 → Submodule R[X] L}
    [DirectSum.Decomposition ℒ] {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsEvenConformal ℒ op ↔ ∀ (i j : ZMod 2) (a b : L), a ∈ ℒ i → b ∈ ℒ j →
      LinearMap.lTensor R[X] ((Superalgebra.proj ℒ (i + j)).restrictScalars R) (op a b) =
        op a b := by
  rw [isEvenConformal_iff]
  refine forall₄_congr fun i j a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [conformalExt_iff]
  exact forall_congr' fun _ ↦ by
    rw [conformalCoeff_lTensor, LinearMap.coe_restrictScalars, Superalgebra.mem_iff_proj_eq_self]
/-- On homogeneous inputs, `LinearMap.lTensor R[X] (proj ℒ (i + j))` fixes `op a b`. -/
theorem IsEvenConformal.lTensor_proj_eq_self {ℒ : ZMod 2 → Submodule R[X] L}
    [DirectSum.Decomposition ℒ] {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsEvenConformal ℒ op)
    {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    LinearMap.lTensor R[X] ((Superalgebra.proj ℒ (i + j)).restrictScalars R) (op a b) = op a b :=
  isEvenConformal_iff_lTensor_proj.mp h i j a b ha hb

variable (R) in
/-- Conformal sesquilinearity `(∂a)_λ b = -λ (a_λ b)` and `a_λ (∂b) = (∂ + λ) (a_λ b)`. -/
@[expose] def IsConformalSesquilinear (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  (∀ a b : L, op (partialOp R L a) b = -((Polynomial.X : R[X]) • op a b)) ∧
    (∀ a b : L, op a (partialOp R L b) = partialPoly (op a b) + (Polynomial.X : R[X]) • op a b)
theorem isConformalSesquilinear_def (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsConformalSesquilinear R op =
      ((∀ a b : L, op (partialOp R L a) b = -((Polynomial.X : R[X]) • op a b)) ∧
        (∀ a b : L, op a (partialOp R L b) =
          partialPoly (op a b) + (Polynomial.X : R[X]) • op a b)) := rfl
@[grind =] theorem isConformalSesquilinear_iff {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsConformalSesquilinear R op ↔
      (∀ a b : L, op (partialOp R L a) b = -((Polynomial.X : R[X]) • op a b)) ∧
        (∀ a b : L, op a (partialOp R L b) =
          partialPoly (op a b) + (Polynomial.X : R[X]) • op a b) := Iff.rfl
/-- `(L, ℒ, op)` is a conformal superalgebra if `op` is even and conformal sesquilinear. -/
@[expose] def IsConformalSuperalgebra (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsEvenConformal ℒ op ∧ IsConformalSesquilinear R op
theorem isConformalSuperalgebra_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsConformalSuperalgebra ℒ op = (IsEvenConformal ℒ op ∧ IsConformalSesquilinear R op) := rfl
@[simp, grind =] theorem isConformalSuperalgebra_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsConformalSuperalgebra ℒ op ↔ IsEvenConformal ℒ op ∧ IsConformalSesquilinear R op := Iff.rfl

/-- Koszul conformal commutativity `a ∘_λ b = (-1)^{ij} b ∘_{-∂ - λ} a` for `a ∈ ℒ i`, `b ∈ ℒ j`. -/
@[expose] def IsCommutativeConformal (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄,
    a ∈ ℒ i → b ∈ ℒ j → op a b = Superalgebra.koszulSign i j • conformalNegSub (op b a)
theorem isCommutativeConformal_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsCommutativeConformal ℒ op = (∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄,
      a ∈ ℒ i → b ∈ ℒ j → op a b = Superalgebra.koszulSign i j • conformalNegSub (op b a)) := rfl
@[grind =] theorem isCommutativeConformal_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsCommutativeConformal ℒ op ↔ ∀ (i j : ZMod 2) (a b : L),
      a ∈ ℒ i → b ∈ ℒ j → op a b = Superalgebra.koszulSign i j • conformalNegSub (op b a) :=
  ⟨fun h _ _ _ _ ha hb ↦ h ha hb, fun h _ _ _ _ ha hb ↦ h _ _ _ _ ha hb⟩

/-- Koszul conformal skew-symmetry `[a_λ b] = -(-1)^{ij} [b_{-∂ - λ} a]` for homogeneous inputs. -/
@[expose] def IsSkewSymmConformal (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄,
    a ∈ ℒ i → b ∈ ℒ j → br a b = -(Superalgebra.koszulSign i j • conformalNegSub (br b a))
theorem isSkewSymmConformal_def (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsSkewSymmConformal ℒ br = (∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄,
      a ∈ ℒ i → b ∈ ℒ j → br a b = -(Superalgebra.koszulSign i j • conformalNegSub (br b a))) := rfl
@[grind =] theorem isSkewSymmConformal_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsSkewSymmConformal ℒ br ↔ ∀ (i j : ZMod 2) (a b : L),
      a ∈ ℒ i → b ∈ ℒ j → br a b = -(Superalgebra.koszulSign i j • conformalNegSub (br b a)) :=
  ⟨fun h _ _ _ _ ha hb ↦ h ha hb, fun h _ _ _ _ ha hb ↦ h _ _ _ _ ha hb⟩

variable (R) in
/-- Conformal associativity `a ∘_λ (b ∘_μ c) = (a ∘_λ b) ∘_{λ + μ} c` in `R[Fin 2] ⊗[R] L`. -/
@[expose] def IsAssociativeConformal (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  ∀ a b c : L, conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
      (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
    conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
      (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c
theorem isAssociativeConformal_def (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsAssociativeConformal R op = (∀ a b c : L,
      conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
        conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c) := rfl
@[grind =] theorem isAssociativeConformal_iff {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsAssociativeConformal R op ↔ ∀ a b c : L,
      conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
        conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c := Iff.rfl

/-- Associative conformal superalgebra predicate: conformal superalgebra + associativity. -/
@[expose] def IsAssociativeConformalSuperalgebra (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsConformalSuperalgebra ℒ op ∧ IsAssociativeConformal R op
theorem isAssociativeConformalSuperalgebra_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : IsAssociativeConformalSuperalgebra ℒ op =
      (IsConformalSuperalgebra ℒ op ∧ IsAssociativeConformal R op) := rfl
@[simp, grind =] theorem isAssociativeConformalSuperalgebra_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} : IsAssociativeConformalSuperalgebra ℒ op ↔
      IsConformalSuperalgebra ℒ op ∧ IsAssociativeConformal R op := Iff.rfl

/-- Commutative associative conformal superalgebra predicate. -/
@[expose] def IsCommAssocConformalSuperalgebra (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsAssociativeConformalSuperalgebra ℒ op ∧ IsCommutativeConformal ℒ op
theorem isCommAssocConformalSuperalgebra_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : IsCommAssocConformalSuperalgebra ℒ op =
      (IsAssociativeConformalSuperalgebra ℒ op ∧ IsCommutativeConformal ℒ op) := rfl
@[simp, grind =] theorem isCommAssocConformalSuperalgebra_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} : IsCommAssocConformalSuperalgebra ℒ op ↔
      IsAssociativeConformalSuperalgebra ℒ op ∧ IsCommutativeConformal ℒ op := Iff.rfl

/-- Graded conformal Jacobi identity
`[a_λ [b_μ c]] = [[a_λ b]_{λ + μ} c] + (-1)^{ij} [b_μ [a_λ c]]` for `a ∈ ℒ i`, `b ∈ ℒ j`. -/
@[expose] def IsJacobiConformal (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄ (c : L), a ∈ ℒ i → b ∈ ℒ j →
    conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
      conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
        Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c))
theorem isJacobiConformal_def (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsJacobiConformal ℒ br = (∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄ (c : L), a ∈ ℒ i → b ∈ ℒ j →
      conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
        conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
          Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c))) := rfl
@[grind =] theorem isJacobiConformal_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsJacobiConformal ℒ br ↔ ∀ (i j : ZMod 2) (a b c : L), a ∈ ℒ i → b ∈ ℒ j →
      conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
        conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
          Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c)) :=
  ⟨fun h _ _ _ _ c ha hb ↦ h c ha hb, fun h _ _ _ _ c ha hb ↦ h _ _ _ _ c ha hb⟩

/-- Lie conformal superalgebra predicate: conformal superalgebra + skew-symmetry + Jacobi. -/
@[expose] def IsLieConformalSuperalgebra (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsConformalSuperalgebra ℒ br ∧ IsSkewSymmConformal ℒ br ∧ IsJacobiConformal ℒ br
theorem isLieConformalSuperalgebra_def (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsLieConformalSuperalgebra ℒ br =
      (IsConformalSuperalgebra ℒ br ∧ IsSkewSymmConformal ℒ br ∧ IsJacobiConformal ℒ br) := rfl
@[grind =] theorem isLieConformalSuperalgebra_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsLieConformalSuperalgebra ℒ br ↔
      IsConformalSuperalgebra ℒ br ∧ IsSkewSymmConformal ℒ br ∧ IsJacobiConformal ℒ br := Iff.rfl

/-- Hom-Lie conformal superalgebra predicate on `(L, ℒ, br, α)` with `α : L →ₗ[R[X]] L`. -/
@[expose] def IsHomLieConformalSuperalgebra (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (α : L →ₗ[R[X]] L) : Prop :=
  (∀ (i : ZMod 2) (a : L), a ∈ ℒ i → α a ∈ ℒ i) ∧ IsConformalSuperalgebra ℒ br ∧
    IsSkewSymmConformal ℒ br ∧ ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄ (c : L), a ∈ ℒ i → b ∈ ℒ j →
      conformalRight br (MvPolynomial.X (some (0 : Fin 2))) (α a)
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
        conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) (α c) +
          Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) (α b)
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c))
theorem isHomLieConformalSuperalgebra_def (ℒ : ZMod 2 → Submodule R[X] L)
    (br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (α : L →ₗ[R[X]] L) :
    IsHomLieConformalSuperalgebra ℒ br α =
      ((∀ (i : ZMod 2) (a : L), a ∈ ℒ i → α a ∈ ℒ i) ∧ IsConformalSuperalgebra ℒ br ∧
        IsSkewSymmConformal ℒ br ∧ ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄ (c : L), a ∈ ℒ i → b ∈ ℒ j →
          conformalRight br (MvPolynomial.X (some (0 : Fin 2))) (α a)
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
            conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) (α c) +
              Superalgebra.koszulSign i j •
                conformalRight br (MvPolynomial.X (some (1 : Fin 2))) (α b)
                  (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c))) := rfl
@[grind =] theorem isHomLieConformalSuperalgebra_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} {α : L →ₗ[R[X]] L} :
    IsHomLieConformalSuperalgebra ℒ br α ↔
      (∀ (i : ZMod 2) (a : L), a ∈ ℒ i → α a ∈ ℒ i) ∧ IsConformalSuperalgebra ℒ br ∧
        IsSkewSymmConformal ℒ br ∧ ∀ (i j : ZMod 2) (a b c : L), a ∈ ℒ i → b ∈ ℒ j →
          conformalRight br (MvPolynomial.X (some (0 : Fin 2))) (α a)
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
            conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) (α c) +
              Superalgebra.koszulSign i j •
                conformalRight br (MvPolynomial.X (some (1 : Fin 2))) (α b)
                  (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c)) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, fun _ _ _ _ c ha hb ↦ h₄ c ha hb⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, fun _ _ _ _ c ha hb ↦ h₄ _ _ _ _ c ha hb⟩⟩

/-- Left-symmetric (pre-Lie) conformal superalgebra predicate. -/
@[expose] def IsLeftSymmetricConformal (ℒ : ZMod 2 → Submodule R[X] L)
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsConformalSuperalgebra ℒ star ∧ ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄ (c : L), a ∈ ℒ i → b ∈ ℒ j →
    conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c -
      conformalRight star (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b c)) =
    Superalgebra.koszulSign i j •
      (conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b a)) c -
        conformalRight star (MvPolynomial.X (some (1 : Fin 2))) b
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c)))
theorem isLeftSymmetricConformal_def (ℒ : ZMod 2 → Submodule R[X] L)
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsLeftSymmetricConformal ℒ star =
      (IsConformalSuperalgebra ℒ star ∧ ∀ ⦃i j : ZMod 2⦄ ⦃a b : L⦄ (c : L), a ∈ ℒ i → b ∈ ℒ j →
        conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c -
          conformalRight star (MvPolynomial.X (some (0 : Fin 2))) a
            (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b c)) =
        Superalgebra.koszulSign i j •
          (conformalLeft star
              (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b a)) c -
            conformalRight star (MvPolynomial.X (some (1 : Fin 2))) b
              (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c)))) := rfl
@[grind =] theorem isLeftSymmetricConformal_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsLeftSymmetricConformal ℒ star ↔
      IsConformalSuperalgebra ℒ star ∧ ∀ (i j : ZMod 2) (a b c : L), a ∈ ℒ i → b ∈ ℒ j →
        conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c -
          conformalRight star (MvPolynomial.X (some (0 : Fin 2))) a
            (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b c)) =
        Superalgebra.koszulSign i j •
          (conformalLeft star
              (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b a)) c -
            conformalRight star (MvPolynomial.X (some (1 : Fin 2))) b
              (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c))) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ c ha hb ↦ h₂ c ha hb⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ c ha hb ↦ h₂ _ _ _ _ c ha hb⟩⟩

/-- (Left) Novikov conformal superalgebra predicate. -/
@[expose] def IsNovikovConformal (ℒ : ZMod 2 → Submodule R[X] L)
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsLeftSymmetricConformal ℒ star ∧ ∀ (a : L) ⦃j k : ZMod 2⦄ ⦃b c : L⦄, b ∈ ℒ j → c ∈ ℒ k →
    conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c =
      Superalgebra.koszulSign j k •
        conformalLeft star (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c)) b
theorem isNovikovConformal_def (ℒ : ZMod 2 → Submodule R[X] L)
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    IsNovikovConformal ℒ star =
      (IsLeftSymmetricConformal ℒ star ∧ ∀ (a : L) ⦃j k : ZMod 2⦄ ⦃b c : L⦄, b ∈ ℒ j → c ∈ ℒ k →
        conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c =
          Superalgebra.koszulSign j k •
            conformalLeft star (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2)))
              (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c)) b) := rfl
@[grind =] theorem isNovikovConformal_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} :
    IsNovikovConformal ℒ star ↔
      IsLeftSymmetricConformal ℒ star ∧ ∀ (j k : ZMod 2) (a b c : L), b ∈ ℒ j → c ∈ ℒ k →
        conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c =
          Superalgebra.koszulSign j k •
            conformalLeft star (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2)))
              (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c)) b :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ a _ _ hb hc ↦ h₂ a hb hc⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun a _ _ _ _ hb hc ↦ h₂ _ _ a _ _ hb hc⟩⟩

section PredDot
variable {ℒ : ZMod 2 → Submodule R[X] L} {op br star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
  {α : L →ₗ[R[X]] L}

/-- Left sesquilinearity `(∂a)_λ b = -λ (a_λ b)`. -/
theorem IsConformalSesquilinear.partialOp_left (h : IsConformalSesquilinear R op) (a b : L) :
    op (partialOp R L a) b = -((Polynomial.X : R[X]) • op a b) := h.1 a b
/-- Right sesquilinearity `a_λ (∂b) = (∂ + λ) (a_λ b)`. -/
theorem IsConformalSesquilinear.partialOp_right (h : IsConformalSesquilinear R op) (a b : L) :
    op a (partialOp R L b) = partialPoly (op a b) + (Polynomial.X : R[X]) • op a b := h.2 a b
/-- Translation derivation identity `∂(a_λ b) = (∂a)_λ b + a_λ (∂b)` for sesquilinear `op`. -/
theorem IsConformalSesquilinear.partialPoly_op (h : IsConformalSesquilinear R op) (a b : L) :
    partialPoly (op a b) = op (partialOp R L a) b + op a (partialOp R L b) := by
  rw [h.partialOp_left, h.partialOp_right]; abel
/-- Evenness of a conformal superalgebra operation. -/
theorem IsConformalSuperalgebra.isEven (h : IsConformalSuperalgebra ℒ op) : IsEvenConformal ℒ op :=
  h.1
/-- Sesquilinearity of a conformal superalgebra operation. -/
theorem IsConformalSuperalgebra.sesquilinear (h : IsConformalSuperalgebra ℒ op) :
    IsConformalSesquilinear R op := h.2
/-- Left sesquilinearity for `IsConformalSuperalgebra`. -/
theorem IsConformalSuperalgebra.partialOp_left (h : IsConformalSuperalgebra ℒ op) (a b : L) :
    op (partialOp R L a) b = -((Polynomial.X : R[X]) • op a b) := h.2.partialOp_left a b
/-- Right sesquilinearity for `IsConformalSuperalgebra`. -/
theorem IsConformalSuperalgebra.partialOp_right (h : IsConformalSuperalgebra ℒ op) (a b : L) :
    op a (partialOp R L b) = partialPoly (op a b) + (Polynomial.X : R[X]) • op a b :=
  h.2.partialOp_right a b
/-- Apply Koszul conformal commutativity to homogeneous elements. -/
theorem IsCommutativeConformal.comm (h : IsCommutativeConformal ℒ op) {i j : ZMod 2} {a b : L}
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) : op a b = Superalgebra.koszulSign i j • conformalNegSub (op b a)
  := h ha hb
/-- Apply Koszul conformal skew-symmetry to homogeneous elements. -/
theorem IsSkewSymmConformal.skew (h : IsSkewSymmConformal ℒ br) {i j : ZMod 2} {a b : L}
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    br a b = -(Superalgebra.koszulSign i j • conformalNegSub (br b a)) := h ha hb
/-- Apply conformal associativity to `a, b, c : L`. -/
theorem IsAssociativeConformal.assoc (h : IsAssociativeConformal R op) (a b c : L) :
    conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
      conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c := h a b c
/-- Underlying conformal superalgebra of `IsAssociativeConformalSuperalgebra`. -/
theorem IsAssociativeConformalSuperalgebra.toConformalSuperalgebra
    (h : IsAssociativeConformalSuperalgebra ℒ op) : IsConformalSuperalgebra ℒ op := h.1
/-- Associativity of `IsAssociativeConformalSuperalgebra`. -/
theorem IsAssociativeConformalSuperalgebra.isAssociative
    (h : IsAssociativeConformalSuperalgebra ℒ op) : IsAssociativeConformal R op := h.2
/-- Apply associativity for `IsAssociativeConformalSuperalgebra`. -/
theorem IsAssociativeConformalSuperalgebra.assoc
    (h : IsAssociativeConformalSuperalgebra ℒ op) (a b c : L) :
    conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
      conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c := h.2 a b c
/-- Underlying associative conformal superalgebra of `IsCommAssocConformalSuperalgebra`. -/
theorem IsCommAssocConformalSuperalgebra.toAssociative (h : IsCommAssocConformalSuperalgebra ℒ op) :
    IsAssociativeConformalSuperalgebra ℒ op := h.1
/-- Underlying conformal superalgebra of `IsCommAssocConformalSuperalgebra`. -/
theorem IsCommAssocConformalSuperalgebra.toConformalSuperalgebra
    (h : IsCommAssocConformalSuperalgebra ℒ op) : IsConformalSuperalgebra ℒ op := h.1.1
/-- Commutativity of `IsCommAssocConformalSuperalgebra`. -/
theorem IsCommAssocConformalSuperalgebra.isCommutative (h : IsCommAssocConformalSuperalgebra ℒ op) :
    IsCommutativeConformal ℒ op := h.2
/-- Apply Koszul commutativity for `IsCommAssocConformalSuperalgebra`. -/
theorem IsCommAssocConformalSuperalgebra.comm (h : IsCommAssocConformalSuperalgebra ℒ op)
    {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    op a b = Superalgebra.koszulSign i j • conformalNegSub (op b a) := h.2 ha hb
/-- Apply the conformal Jacobi identity to homogeneous `a ∈ ℒ i`, `b ∈ ℒ j`, and arbitrary `c`. -/
theorem IsJacobiConformal.jacobi (h : IsJacobiConformal ℒ br) {i j : ZMod 2} {a b : L} (c : L)
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
      conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
        Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c)) := h c ha hb
/-- Underlying conformal superalgebra of `IsLieConformalSuperalgebra`. -/
theorem IsLieConformalSuperalgebra.toConformalSuperalgebra (h : IsLieConformalSuperalgebra ℒ br) :
    IsConformalSuperalgebra ℒ br := h.1
/-- Skew-symmetry of `IsLieConformalSuperalgebra`. -/
theorem IsLieConformalSuperalgebra.isSkewSymm (h : IsLieConformalSuperalgebra ℒ br) :
    IsSkewSymmConformal ℒ br := h.2.1
/-- Conformal Jacobi identity of `IsLieConformalSuperalgebra`. -/
theorem IsLieConformalSuperalgebra.isJacobi (h : IsLieConformalSuperalgebra ℒ br) :
    IsJacobiConformal ℒ br := h.2.2
/-- Apply conformal skew-symmetry for `IsLieConformalSuperalgebra`. -/
theorem IsLieConformalSuperalgebra.skew (h : IsLieConformalSuperalgebra ℒ br) {i j : ZMod 2}
    {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    br a b = -(Superalgebra.koszulSign i j • conformalNegSub (br b a)) := h.2.1 ha hb
/-- Apply the conformal Jacobi identity for `IsLieConformalSuperalgebra`. -/
theorem IsLieConformalSuperalgebra.jacobi (h : IsLieConformalSuperalgebra ℒ br) {i j : ZMod 2}
    {a b : L} (c : L) (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
      conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
        Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c)) := h.2.2 c ha hb
/-- Parity preservation of `α` in `IsHomLieConformalSuperalgebra`. -/
theorem IsHomLieConformalSuperalgebra.map_mem (h : IsHomLieConformalSuperalgebra ℒ br α)
    {i : ZMod 2} {a : L} (ha : a ∈ ℒ i) : α a ∈ ℒ i := h.1 i a ha
/-- Underlying conformal superalgebra of `IsHomLieConformalSuperalgebra`. -/
theorem IsHomLieConformalSuperalgebra.toConformalSuperalgebra
    (h : IsHomLieConformalSuperalgebra ℒ br α) : IsConformalSuperalgebra ℒ br := h.2.1
/-- Skew-symmetry of `IsHomLieConformalSuperalgebra`. -/
theorem IsHomLieConformalSuperalgebra.isSkewSymm (h : IsHomLieConformalSuperalgebra ℒ br α) :
    IsSkewSymmConformal ℒ br := h.2.2.1
/-- Conformal Hom-Jacobi identity of `IsHomLieConformalSuperalgebra`. -/
theorem IsHomLieConformalSuperalgebra.homJacobi (h : IsHomLieConformalSuperalgebra ℒ br α)
    {i j : ZMod 2} {a b : L} (c : L) (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    conformalRight br (MvPolynomial.X (some (0 : Fin 2))) (α a)
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
      conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) (α c) +
        Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) (α b)
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c)) := h.2.2.2 c ha hb
/-- Underlying conformal superalgebra of `IsLeftSymmetricConformal`. -/
theorem IsLeftSymmetricConformal.toConformalSuperalgebra (h : IsLeftSymmetricConformal ℒ star) :
    IsConformalSuperalgebra ℒ star := h.1
/-- Left-symmetry identity of `IsLeftSymmetricConformal`. -/
theorem IsLeftSymmetricConformal.left_symm (h : IsLeftSymmetricConformal ℒ star) {i j : ZMod 2}
    {a b : L} (c : L) (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c -
      conformalRight star (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b c)) =
    Superalgebra.koszulSign i j •
      (conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (star b a)) c -
        conformalRight star (MvPolynomial.X (some (1 : Fin 2))) b
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c))) := h.2 c ha hb
/-- Underlying left-symmetric conformal superalgebra of `IsNovikovConformal`. -/
theorem IsNovikovConformal.toLeftSymmetric (h : IsNovikovConformal ℒ star) :
    IsLeftSymmetricConformal ℒ star := h.1
/-- Underlying conformal superalgebra of `IsNovikovConformal`. -/
theorem IsNovikovConformal.toConformalSuperalgebra (h : IsNovikovConformal ℒ star) :
    IsConformalSuperalgebra ℒ star := h.1.1
/-- Right-commutativity `(a *_λ b) *_{λ + μ} c = (-1)^{jk} (a *_λ c) *_{-∂ - μ} b`. -/
theorem IsNovikovConformal.right_comm (h : IsNovikovConformal ℒ star) (a : L) {j k : ZMod 2}
    {b c : L} (hb : b ∈ ℒ j) (hc : c ∈ ℒ k) :
    conformalLeft star (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a b)) c =
      Superalgebra.koszulSign j k •
        conformalLeft star (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (star a c)) b := h.2 a hb hc
end PredDot
end Predicates

/-! ### Conformal linear maps, conformal `δ`-derivations, and ordinary conformal derivations -/

section ConformalLinearMap
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

variable (R) in
/-- A unary `R`-linear map `φ : L →ₗ[R] (R[X] ⊗[R] M)` is conformal linear if
`φ(∂a) = (∂ + λ) φ(a)` for all `a : L`. -/
@[expose] def IsConformalLinearMap (φ : L →ₗ[R] (R[X] ⊗[R] M)) : Prop :=
  ∀ a : L, φ (partialOp R L a) = partialPoly (φ a) + (Polynomial.X : R[X]) • φ a
theorem isConformalLinearMap_def (φ : L →ₗ[R] (R[X] ⊗[R] M)) :
    IsConformalLinearMap R φ =
      (∀ a : L, φ (partialOp R L a) = partialPoly (φ a) + (Polynomial.X : R[X]) • φ a) := rfl
@[grind =] theorem isConformalLinearMap_iff {φ : L →ₗ[R] (R[X] ⊗[R] M)} :
    IsConformalLinearMap R φ ↔
      ∀ a : L, φ (partialOp R L a) = partialPoly (φ a) + (Polynomial.X : R[X]) • φ a := Iff.rfl
/-- Apply the conformal linear map translation law `φ(∂a) = (∂ + λ) φ(a)`. -/
theorem IsConformalLinearMap.map_partialOp {φ : L →ₗ[R] (R[X] ⊗[R] M)}
    (h : IsConformalLinearMap R φ) (a : L) :
    φ (partialOp R L a) = partialPoly (φ a) + (Polynomial.X : R[X]) • φ a := h a
end ConformalLinearMap

section Derivations
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Conformal `δ`-derivation of parity `d : ZMod 2` and weight `δ : R` with respect to `op`. -/
@[expose] def IsConformalDeltaDerivation (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (d : ZMod 2) (δ : R) (φ : L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  (∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ (i + d)) ∧
    IsConformalLinearMap R φ ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
      conformalExtend ((conformalSubst (MvPolynomial.X (some (0 : Fin 2)))).comp φ)
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op x y)) =
        δ • (conformalLeft op
            (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ x)) y +
          Superalgebra.koszulSign d i • conformalRight op (MvPolynomial.X (some (1 : Fin 2))) x
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ y)))
theorem isConformalDeltaDerivation_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (d : ZMod 2) (δ : R) (φ : L →ₗ[R] (R[X] ⊗[R] L)) :
    IsConformalDeltaDerivation ℒ op d δ φ =
      ((∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ (i + d)) ∧
        IsConformalLinearMap R φ ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
          conformalExtend ((conformalSubst (MvPolynomial.X (some (0 : Fin 2)))).comp φ)
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op x y)) =
            δ • (conformalLeft op
                (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ x)) y +
              Superalgebra.koszulSign d i • conformalRight op (MvPolynomial.X (some (1 : Fin 2))) x
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ y)))) := rfl
@[grind =] theorem isConformalDeltaDerivation_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} {d : ZMod 2} {δ : R} {φ : L →ₗ[R] (R[X] ⊗[R] L)} :
    IsConformalDeltaDerivation ℒ op d δ φ ↔
      (∀ (i : ZMod 2) (a : L), a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ (i + d)) ∧
        IsConformalLinearMap R φ ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
          conformalExtend ((conformalSubst (MvPolynomial.X (some (0 : Fin 2)))).comp φ)
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op x y)) =
            δ • (conformalLeft op
                (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ x)) y +
              Superalgebra.koszulSign d i • conformalRight op (MvPolynomial.X (some (1 : Fin 2))) x
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ y))) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun _ _ ha n ↦ h₁ ha n, h₂, fun _ _ y hx ↦ h₃ y hx⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun _ _ ha n ↦ h₁ _ _ ha n, h₂, fun _ _ y hx ↦ h₃ _ _ y hx⟩⟩

/-- Conformal derivation of parity `d : ZMod 2`: a conformal `1`-derivation. -/
@[expose] def IsConformalDerivation (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (d : ZMod 2) (φ : L →ₗ[R] (R[X] ⊗[R] L)) : Prop :=
  IsConformalDeltaDerivation ℒ op d 1 φ
theorem isConformalDerivation_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (d : ZMod 2) (φ : L →ₗ[R] (R[X] ⊗[R] L)) :
    IsConformalDerivation ℒ op d φ = IsConformalDeltaDerivation ℒ op d 1 φ := rfl
@[grind =] theorem isConformalDerivation_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} {d : ZMod 2} {φ : L →ₗ[R] (R[X] ⊗[R] L)} :
    IsConformalDerivation ℒ op d φ ↔
      (∀ (i : ZMod 2) (a : L), a ∈ ℒ i → ∀ n : ℕ, conformalCoeff n (φ a) ∈ ℒ (i + d)) ∧
        IsConformalLinearMap R φ ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
          conformalExtend ((conformalSubst (MvPolynomial.X (some (0 : Fin 2)))).comp φ)
              (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op x y)) =
            conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ x)) y +
              Superalgebra.koszulSign d i • conformalRight op (MvPolynomial.X (some (1 : Fin 2))) x
                (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ y)) := by
  simp [isConformalDerivation_def, isConformalDeltaDerivation_iff]

/-- Ordinary conformal derivation of parity `d : ZMod 2`: an `R[X]`-linear endomorphism
`D : L →ₗ[R[X]] L` of parity `d` satisfying the graded Leibniz rule on `op`. -/
@[expose] def IsOrdinaryConformalDerivation (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (d : ZMod 2) (D : L →ₗ[R[X]] L) : Prop :=
  (∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → D a ∈ ℒ (i + d)) ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
      LinearMap.lTensor R[X] (D.restrictScalars R) (op x y) =
        op (D x) y + Superalgebra.koszulSign d i • op x (D y)
theorem isOrdinaryConformalDerivation_def (ℒ : ZMod 2 → Submodule R[X] L)
    (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) (d : ZMod 2) (D : L →ₗ[R[X]] L) :
    IsOrdinaryConformalDerivation ℒ op d D =
      ((∀ ⦃i : ZMod 2⦄ ⦃a : L⦄, a ∈ ℒ i → D a ∈ ℒ (i + d)) ∧
        ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
          LinearMap.lTensor R[X] (D.restrictScalars R) (op x y) =
            op (D x) y + Superalgebra.koszulSign d i • op x (D y)) := rfl
@[grind =] theorem isOrdinaryConformalDerivation_iff {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} {d : ZMod 2} {D : L →ₗ[R[X]] L} :
    IsOrdinaryConformalDerivation ℒ op d D ↔
      (∀ (i : ZMod 2) (a : L), a ∈ ℒ i → D a ∈ ℒ (i + d)) ∧
        ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
          LinearMap.lTensor R[X] (D.restrictScalars R) (op x y) =
            op (D x) y + Superalgebra.koszulSign d i • op x (D y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ ha ↦ h₁ ha, fun _ _ y hx ↦ h₂ y hx⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ ha ↦ h₁ _ _ ha, fun _ _ y hx ↦ h₂ _ _ y hx⟩⟩

section DerivDot
variable {ℒ : ZMod 2 → Submodule R[X] L} {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} {d : ZMod 2}
  {δ : R} {φ : L →ₗ[R] (R[X] ⊗[R] L)} {D : L →ₗ[R[X]] L}

/-- Coefficient parity shift of `IsConformalDeltaDerivation`. -/
theorem IsConformalDeltaDerivation.coeff_mem (h : IsConformalDeltaDerivation ℒ op d δ φ)
    {i : ZMod 2} {a : L} (ha : a ∈ ℒ i) (n : ℕ) : conformalCoeff n (φ a) ∈ ℒ (i + d) := h.1 ha n
/-- Conformal linearity of `IsConformalDeltaDerivation`. -/
theorem IsConformalDeltaDerivation.isConformalLinearMap
    (h : IsConformalDeltaDerivation ℒ op d δ φ) : IsConformalLinearMap R φ := h.2.1
/-- Graded conformal `δ`-Leibniz rule for `IsConformalDeltaDerivation`. -/
theorem IsConformalDeltaDerivation.leibniz (h : IsConformalDeltaDerivation ℒ op d δ φ)
    {i : ZMod 2} {x : L} (y : L) (hx : x ∈ ℒ i) :
    conformalExtend ((conformalSubst (MvPolynomial.X (some (0 : Fin 2)))).comp φ)
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op x y)) =
      δ • (conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ x)) y +
        Superalgebra.koszulSign d i • conformalRight op (MvPolynomial.X (some (1 : Fin 2))) x
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ y))) := h.2.2 y hx
/-- Graded conformal Leibniz rule for `IsConformalDerivation`. -/
theorem IsConformalDerivation.leibniz (h : IsConformalDerivation ℒ op d φ) {i : ZMod 2} {x : L}
    (y : L) (hx : x ∈ ℒ i) :
    conformalExtend ((conformalSubst (MvPolynomial.X (some (0 : Fin 2)))).comp φ)
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op x y)) =
      conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ x)) y +
        Superalgebra.koszulSign d i • conformalRight op (MvPolynomial.X (some (1 : Fin 2))) x
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (φ y)) := by
  simpa using IsConformalDeltaDerivation.leibniz h y hx
/-- Parity shift `D(ℒ i) ⊆ ℒ (i + d)` for `IsOrdinaryConformalDerivation`. -/
theorem IsOrdinaryConformalDerivation.map_mem (h : IsOrdinaryConformalDerivation ℒ op d D)
    {i : ZMod 2} {a : L} (ha : a ∈ ℒ i) : D a ∈ ℒ (i + d) := h.1 ha
/-- Graded Leibniz rule on `R[X] ⊗[R] L` for `IsOrdinaryConformalDerivation`. -/
theorem IsOrdinaryConformalDerivation.leibniz (h : IsOrdinaryConformalDerivation ℒ op d D)
    {i : ZMod 2} {x : L} (y : L) (hx : x ∈ ℒ i) :
    LinearMap.lTensor R[X] (D.restrictScalars R) (op x y) =
      op (D x) y + Superalgebra.koszulSign d i • op x (D y) := h.2 y hx

/-- Graded Leibniz rule after spectral substitution `conformalSubst s` for an ordinary conformal
derivation `D`. -/
theorem IsOrdinaryConformalDerivation.lTensor_conformalSubst {σ : Type*}
    (h : IsOrdinaryConformalDerivation ℒ op d D) (s : MvPolynomial (Option σ) R)
    {i : ZMod 2} {x : L} (y : L) (hx : x ∈ ℒ i) :
    LinearMap.lTensor (MvPolynomial σ R) (D.restrictScalars R) (conformalSubst s (op x y)) =
      conformalSubst s (op (D x) y) +
        Superalgebra.koszulSign d i • conformalSubst s (op x (D y)) := by
  rw [← conformalSubst_lTensor, h.leibniz y hx, map_add]
  rcases Int.units_eq_one_or (Superalgebra.koszulSign d i) with hsgn | hsgn <;> simp [hsgn]

/-- In every conformal superalgebra, `partialOp R L` is an even ordinary conformal derivation. -/
theorem IsConformalSuperalgebra.isOrdinaryConformalDerivation_partialOp
    (h : IsConformalSuperalgebra ℒ op) : IsOrdinaryConformalDerivation ℒ op 0 (partialOp R L) := by
  rw [isOrdinaryConformalDerivation_iff]
  refine ⟨fun i a ha ↦ ?_, fun i x y _ ↦ ?_⟩
  · rw [add_zero, partialOp_apply]; exact Submodule.smul_mem (ℒ i) Polynomial.X ha
  · rw [Superalgebra.koszulSign_zero_left, one_smul, ← partialPoly_def]
    exact h.2.partialPoly_op x y
end DerivDot

end Derivations

end PaperLib.ConformalSuperalgebra
