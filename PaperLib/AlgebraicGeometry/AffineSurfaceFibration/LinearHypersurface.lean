module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.TameCoordinate
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Linear Hypersurfaces and Planar Linearizability

## Main declarations
- `PaperLib.MvPolynomial.linearHypersurface`: linear hypersurface polynomial `α(X) Y + f(Z) + h(X)`.
- `PaperLib.MvPolynomial.monomialFactorProd`: product `∏ i, X_i^{r_i} a_i(X_i)`.
- `PaperLib.MvPolynomial.monomialLinearHypersurface`: monomial linear hypersurface.
- `PaperLib.MvPolynomial.IsLinearizable`, `PaperLib.MvPolynomial.IsCoprimeLinearizable`: planar
  linearizability and coprime linearizability predicates in `R[X_0, X_1]`.
- `PaperLib.MvPolynomial.IsLinearizable.isCoprimeLinearizable_of_irreducible`: irreducibility
  upgrade from linearizable to coprime linearizable over any field.
- `PaperLib.MvPolynomial.isCoordinate_of_algEquiv_aeval_add_units_mul_X`,
  `PaperLib.MvPolynomial.isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map`: coordinate
  recognition criteria.
- `PaperLib.MvPolynomial.IsCoprimeLinearizable.isCoordinate_of_quotient_baseChange`,
  `PaperLib.MvPolynomial.IsCoprimeLinearizable.isPolynomialAlgebra_adjoin_of_quotient_baseChange`:
  Russell–Sathaye coprime-linear coordinate bridges.
- `PaperLib.MvPolynomial.irreducible_of_isPolynomialAlgebra_quotient_linearHypersurface`,
  `PaperLib.MvPolynomial.irreducible_map_of_isPolynomialAlgebra_quotient_linearHypersurface`:
  unconditional quotient irreducibility for polynomial-algebra linear hypersurface quotients.
- `PaperLib.MvPolynomial.monomialLinearHypersurfaceQuotientAlgEquiv`: index-type reindexing for
  monomial linear hypersurface quotients.

## References
- P. Russell and A. Sathaye, *On finding and cancelling variables in k[X, Y, Z]*, J. Algebra
  (1979).
- N. Gupta, *On the cancellation problem for the affine space A^3 in characteristic p*, Invent.
  Math. (2013); *On the family of affine threefolds*, Compos. Math. (2014).
- G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Springer (2017).
- A. van den Essen, S. Kuroda, and A. J. Crachiola, *Polynomial Automorphisms and the Jacobian
  Conjecture*, Springer (2021).
-/

public section
open scoped TensorProduct
namespace PaperLib.MvPolynomial
open _root_.MvPolynomial

/-! ### 1. Linear hypersurfaces, monomial-factor products, and planar linearizability -/
section Definitions
private lemma map_polynomial_aeval {R S σ : Type*} [CommSemiring R] [CommSemiring S] (ψ : R →+* S)
    (p : MvPolynomial σ R) (P : Polynomial R) :
    map ψ (Polynomial.aeval p P) = Polynomial.aeval (map ψ p) (P.map ψ) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, Polynomial.map_add, ih₁, ih₂]
  | monomial n r => simp [← Polynomial.C_mul_X_pow_eq_monomial, algebraMap_eq]
section LinearHypersurface
variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
/-- The *linear hypersurface polynomial* `α(X) Y + f(Z) + h(X)` in `R[X_σ, Y, Z_τ]`. -/
@[expose] noncomputable def linearHypersurface (α : MvPolynomial σ R) (f : MvPolynomial τ R)
    (h : MvPolynomial σ R) : MvPolynomial (σ ⊕ Unit ⊕ τ) R :=
  rename Sum.inl α * X (Sum.inr (Sum.inl ())) + rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl h

/-- Definitional unfolding of `PaperLib.MvPolynomial.linearHypersurface`. -/
theorem linearHypersurface_def (α : MvPolynomial σ R) (f : MvPolynomial τ R)
    (h : MvPolynomial σ R) : linearHypersurface α f h = rename Sum.inl α *
      X (Sum.inr (Sum.inl ())) + rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl h := rfl

@[simp, grind =] theorem aeval_linearHypersurface [Algebra R S] (v : σ ⊕ Unit ⊕ τ → S)
    (α : MvPolynomial σ R) (f : MvPolynomial τ R) (h : MvPolynomial σ R) :
    aeval v (linearHypersurface α f h) = aeval (v ∘ Sum.inl) α * v (Sum.inr (Sum.inl ())) +
      aeval (v ∘ Sum.inr ∘ Sum.inr) f + aeval (v ∘ Sum.inl) h := by
  simp only [linearHypersurface_def, map_add, map_mul, aeval_rename, aeval_X]

@[simp, grind =] theorem map_linearHypersurface (ψ : R →+* S) (α : MvPolynomial σ R)
    (f : MvPolynomial τ R) (h : MvPolynomial σ R) :
    map ψ (linearHypersurface α f h) = linearHypersurface (map ψ α) (map ψ f) (map ψ h) := by
  simp only [linearHypersurface_def, map_add, map_mul, map_rename, map_X]

/-- When `α = 0`, `PaperLib.MvPolynomial.linearHypersurface` reduces to `f(Z) + h(X)`. -/
@[simp, grind =] theorem linearHypersurface_zero_left (f : MvPolynomial τ R)
    (h : MvPolynomial σ R) : linearHypersurface (0 : MvPolynomial σ R) f h =
      rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl h := by
  simp [linearHypersurface_def]

private lemma pderiv_rename_eq_zero {ι κ : Type*} (g : ι → κ) (k : κ)
    (hg : ∀ i : ι, g i ≠ k) (p : MvPolynomial ι R) : pderiv k (rename g p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  rcases Finset.mem_image.mp (vars_rename _ _ hmem) with ⟨i, _, hi⟩
  exact hg i hi

/-- Formal partial derivative of `linearHypersurface` with respect to `Z_j`. -/
@[simp, grind =] theorem pderiv_inr_inr_linearHypersurface (α : MvPolynomial σ R)
    (f : MvPolynomial τ R) (h : MvPolynomial σ R) (j : τ) :
    pderiv (Sum.inr (Sum.inr j)) (linearHypersurface α f h) =
      rename (Sum.inr ∘ Sum.inr) (pderiv j f) := by
  have hren : pderiv (Sum.inr (Sum.inr j) : σ ⊕ Unit ⊕ τ) (rename (Sum.inr ∘ Sum.inr) f) =
      rename (Sum.inr ∘ Sum.inr) (pderiv j f) :=
    pderiv_rename (Sum.inr_injective.comp Sum.inr_injective) j f
  rw [linearHypersurface_def, map_add, map_add, (pderiv _).leibniz,
    pderiv_rename_eq_zero Sum.inl _ (fun _ ↦ Sum.inl_ne_inr),
    pderiv_rename_eq_zero Sum.inl _ (fun _ ↦ Sum.inl_ne_inr), hren]
  simp

/-- Formal partial derivative of `PaperLib.MvPolynomial.linearHypersurface` with respect to `Y`. -/
@[simp, grind =] theorem pderiv_inr_inl_linearHypersurface (α : MvPolynomial σ R)
    (f : MvPolynomial τ R) (h : MvPolynomial σ R) :
    pderiv (Sum.inr (Sum.inl ())) (linearHypersurface α f h) = rename Sum.inl α := by
  rw [linearHypersurface_def, map_add, map_add, (pderiv _).leibniz,
    pderiv_rename_eq_zero Sum.inl _ (fun _ ↦ Sum.inl_ne_inr),
    pderiv_rename_eq_zero Sum.inl _ (fun _ ↦ Sum.inl_ne_inr),
    pderiv_rename_eq_zero (Sum.inr ∘ Sum.inr) _ (fun _ h0 ↦ Sum.inr_ne_inl (Sum.inr.inj h0))]
  simp
end LinearHypersurface
section MonomialHypersurface
variable {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]
/-- The *monomial-factor product* `∏ i : σ, X_i^{r_i} a_i(X_i)` in `R[X_σ]`. -/
@[expose] noncomputable def monomialFactorProd (r : σ → ℕ) (a : σ → Polynomial R) :
    MvPolynomial σ R :=
  ∏ i : σ, X i ^ r i * Polynomial.aeval (X i) (a i)

/-- Definitional unfolding of `PaperLib.MvPolynomial.monomialFactorProd`. -/
theorem monomialFactorProd_def (r : σ → ℕ) (a : σ → Polynomial R) :
    monomialFactorProd r a = ∏ i : σ, X i ^ r i * Polynomial.aeval (X i) (a i) := rfl

/-- Over an empty index type `σ`, `PaperLib.MvPolynomial.monomialFactorProd` equals `1`. -/
@[simp, grind =] theorem monomialFactorProd_isEmpty [IsEmpty σ] (r : σ → ℕ)
    (a : σ → Polynomial R) : monomialFactorProd r a = 1 := by simp [monomialFactorProd_def]

/-- If `a i₁ = 0` for some `i₁ : σ`, then `monomialFactorProd r a = 0`. -/
theorem monomialFactorProd_eq_zero_of_apply_eq_zero (r : σ → ℕ) {a : σ → Polynomial R} {i₁ : σ}
    (ha : a i₁ = 0) : monomialFactorProd r a = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [ha])

@[simp, grind =] theorem monomialFactorProd_zero_one :
    monomialFactorProd (0 : σ → ℕ) (1 : σ → Polynomial R) = 1 := by simp [monomialFactorProd_def]

@[simp, grind =] theorem aeval_monomialFactorProd [Algebra R S] (v : σ → S) (r : σ → ℕ)
    (a : σ → Polynomial R) :
    aeval v (monomialFactorProd r a) = ∏ i : σ, v i ^ r i * Polynomial.aeval (v i) (a i) := by
  rw [monomialFactorProd_def, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [map_mul, map_pow, aeval_X, ← Polynomial.aeval_algHom_apply, aeval_X]

@[simp, grind =] theorem map_monomialFactorProd (ψ : R →+* S) (r : σ → ℕ) (a : σ → Polynomial R) :
    map ψ (monomialFactorProd r a) = monomialFactorProd r (fun i ↦ (a i).map ψ) := by
  rw [monomialFactorProd_def, monomialFactorProd_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_mul, map_pow, map_X, map_polynomial_aeval, map_X]

/-- The *monomial linear hypersurface* `(∏ i, X_i^{r_i} a_i(X_i)) Y + f(Z_0, Z_1) + X_{i₀}`. -/
@[expose] noncomputable def monomialLinearHypersurface (r : σ → ℕ) (a : σ → Polynomial R)
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R :=
  linearHypersurface (monomialFactorProd r a) f (X i₀)

/-- Definitional unfolding of `PaperLib.MvPolynomial.monomialLinearHypersurface`. -/
theorem monomialLinearHypersurface_def (r : σ → ℕ) (a : σ → Polynomial R)
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) : monomialLinearHypersurface r a f i₀ =
      linearHypersurface (monomialFactorProd r a) f (X i₀) := rfl

@[simp, grind =] theorem aeval_monomialLinearHypersurface [Algebra R S] (v : σ ⊕ Unit ⊕ Fin 2 → S)
    (r : σ → ℕ) (a : σ → Polynomial R) (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    aeval v (monomialLinearHypersurface r a f i₀) =
      (∏ i : σ, v (Sum.inl i) ^ r i * Polynomial.aeval (v (Sum.inl i)) (a i)) *
        v (Sum.inr (Sum.inl ())) + aeval (v ∘ Sum.inr ∘ Sum.inr) f + v (Sum.inl i₀) := by
  simp [monomialLinearHypersurface_def]

@[simp, grind =] theorem map_monomialLinearHypersurface (ψ : R →+* S) (r : σ → ℕ)
    (a : σ → Polynomial R) (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    map ψ (monomialLinearHypersurface r a f i₀) =
      monomialLinearHypersurface r (fun i ↦ (a i).map ψ) (map ψ f) i₀ := by
  simp [monomialLinearHypersurface_def]

/-- If `a i₁ = 0` for some `i₁ : σ`, then `monomialLinearHypersurface r a f i₀` reduces to
`f(Z) + X_{i₀}`. -/
theorem monomialLinearHypersurface_eq_of_apply_eq_zero (r : σ → ℕ) {a : σ → Polynomial R}
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) {i₁ : σ} (ha : a i₁ = 0) :
    monomialLinearHypersurface r a f i₀ =
      rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl (X i₀) := by
  rw [monomialLinearHypersurface_def, monomialFactorProd_eq_zero_of_apply_eq_zero r ha,
    linearHypersurface_zero_left]

/-- When `r = 0` and `a = 1`, `monomialLinearHypersurface` reduces to `Y + f(Z) + X_{i₀}`. -/
@[simp, grind =] theorem monomialLinearHypersurface_zero_one (f : MvPolynomial (Fin 2) R)
    (i₀ : σ) :
    monomialLinearHypersurface (0 : σ → ℕ) (1 : σ → Polynomial R) f i₀ =
      X (Sum.inr (Sum.inl ())) + rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl (X i₀) := by
  rw [monomialLinearHypersurface_def, monomialFactorProd_zero_one, linearHypersurface_def,
    map_one, one_mul]
end MonomialHypersurface
/-- Over an integral domain `R`, `monomialFactorProd r a = 0` iff `a i = 0` for some `i : σ`. -/
theorem monomialFactorProd_eq_zero_iff {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ]
    (r : σ → ℕ) (a : σ → Polynomial R) : monomialFactorProd r a = 0 ↔ ∃ i : σ, a i = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ monomialFactorProd_eq_zero_of_apply_eq_zero r hi⟩
  rw [monomialFactorProd_def, Finset.prod_eq_zero_iff] at h0; rcases h0 with ⟨i, _, hi⟩
  exact ⟨i, aeval_injective_of_isCoordinate (isCoordinate_X i)
    (((mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (X_ne_zero i))).trans (map_zero _).symm)⟩

private lemma monomialFactorProd_ne_zero {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ]
    (r : σ → ℕ) {a : σ → Polynomial R} (ha : ∀ i, a i ≠ 0) : monomialFactorProd r a ≠ 0 :=
  mt (monomialFactorProd_eq_zero_iff r a).mp (not_exists.mpr ha)

/-- A polynomial `f ∈ R[X_0, X_1]` is *linearizable over `R`* if `φ f = a₀(X_0) + a₁(X_0) X_1` with
`a₁ ≠ 0`. -/
@[expose] def IsLinearizable {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin 2) R) : Prop :=
  ∃ (φ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) (a₀ a₁ : Polynomial R),
    a₁ ≠ 0 ∧ φ f = Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1

@[grind =] theorem isLinearizable_iff {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) : IsLinearizable f ↔
      ∃ (φ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) (a₀ a₁ : Polynomial R),
        a₁ ≠ 0 ∧ φ f = Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1 := Iff.rfl

/-- A polynomial `f ∈ R[X_0, X_1]` is *coprime linearizable* over `R` if `φ f = a₀(X_0) +
a₁(X_0) X_1` with `a₁ ≠ 0` and `IsCoprime a₀ a₁`. -/
@[expose] def IsCoprimeLinearizable {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) : Prop :=
  ∃ (φ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) (a₀ a₁ : Polynomial R),
    a₁ ≠ 0 ∧ IsCoprime a₀ a₁ ∧ φ f = Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1

@[grind =] theorem isCoprimeLinearizable_iff {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) : IsCoprimeLinearizable f ↔ ∃ (φ : MvPolynomial (Fin 2) R ≃ₐ[R]
      MvPolynomial (Fin 2) R) (a₀ a₁ : Polynomial R), a₁ ≠ 0 ∧ IsCoprime a₀ a₁ ∧
        φ f = Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1 := Iff.rfl

/-- Every coprime linearizable bivariate polynomial over `R` is linearizable over `R`. -/
theorem IsCoprimeLinearizable.isLinearizable {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin 2) R} (hf : IsCoprimeLinearizable f) : IsLinearizable f := by
  rcases hf with ⟨φ, a₀, a₁, ha₁, _, hφ⟩; exact ⟨φ, a₀, a₁, ha₁, hφ⟩
end Definitions

/-! ### 2. Linearizability upgrades, quadratic non-linearizability, and Jacobian smoothness -/
section UpgradesAndJacobianSmoothness
section SemiringInvariance
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
/-- Images of linearizable polynomials under automorphisms of `R[X_0, X_1]` are linearizable. -/
theorem IsLinearizable.algEquiv {f : MvPolynomial (Fin 2) R} (hf : IsLinearizable f)
    (σ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) : IsLinearizable (σ f) := by
  rcases hf with ⟨φ, a₀, a₁, ha₁, h⟩; exact ⟨σ.symm.trans φ, a₀, a₁, ha₁, by simpa using h⟩

/-- Invariance of `PaperLib.MvPolynomial.IsLinearizable` under `Aut_R(R[X_0, X_1])`. -/
theorem isLinearizable_algEquiv_iff (σ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
    (f : MvPolynomial (Fin 2) R) : IsLinearizable (σ f) ↔ IsLinearizable f :=
  ⟨fun h ↦ σ.symm_apply_apply f ▸ IsLinearizable.algEquiv h σ.symm,
    fun h ↦ IsLinearizable.algEquiv h σ⟩

/-- Images of coprime linearizable polynomials under automorphisms of `R[X_0, X_1]`. -/
theorem IsCoprimeLinearizable.algEquiv {f : MvPolynomial (Fin 2) R} (hf : IsCoprimeLinearizable f)
    (σ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) :
    IsCoprimeLinearizable (σ f) := by
  rcases hf with ⟨φ, a₀, a₁, ha₁, hc, h⟩
  exact ⟨σ.symm.trans φ, a₀, a₁, ha₁, hc, by simpa using h⟩

/-- Invariance of `PaperLib.MvPolynomial.IsCoprimeLinearizable` under `Aut_R(R[X_0, X_1])`. -/
theorem isCoprimeLinearizable_algEquiv_iff (σ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
    (f : MvPolynomial (Fin 2) R) : IsCoprimeLinearizable (σ f) ↔ IsCoprimeLinearizable f :=
  ⟨fun h ↦ σ.symm_apply_apply f ▸ IsCoprimeLinearizable.algEquiv h σ.symm,
    fun h ↦ IsCoprimeLinearizable.algEquiv h σ⟩

/-- Every coordinate of `R[X_0, X_1]` over a nontrivial commutative semiring `R` is coprime
linearizable. -/
theorem IsCoordinate.isCoprimeLinearizable [Nontrivial R] {f : MvPolynomial (Fin 2) R}
    (hf : f.IsCoordinate) : IsCoprimeLinearizable f :=
  let ⟨e, he⟩ := (isCoordinate_iff_exists_apply_X (1 : Fin 2) f).mp hf
  he ▸ ⟨e.symm, 0, 1, one_ne_zero, ⟨0, 1, by simp⟩, by simp⟩

/-- Every coordinate of `R[X_0, X_1]` over a nontrivial commutative semiring `R` is
linearizable. -/
theorem IsCoordinate.isLinearizable [Nontrivial R] {f : MvPolynomial (Fin 2) R}
    (hf : f.IsCoordinate) : IsLinearizable f :=
  IsCoprimeLinearizable.isLinearizable (IsCoordinate.isCoprimeLinearizable hf)

/-- Every standard indeterminate `X i ∈ R[X_0, X_1]` over a nontrivial semiring is coprime
linearizable over `R`. -/
theorem isCoprimeLinearizable_X [Nontrivial R] (i : Fin 2) :
    IsCoprimeLinearizable (X i : MvPolynomial (Fin 2) R) :=
  IsCoordinate.isCoprimeLinearizable (isCoordinate_X i)

/-- Every standard indeterminate `X i ∈ R[X_0, X_1]` over a nontrivial semiring is linearizable
over `R`. -/
theorem isLinearizable_X [Nontrivial R] (i : Fin 2) :
    IsLinearizable (X i : MvPolynomial (Fin 2) R) :=
  IsCoprimeLinearizable.isLinearizable (isCoprimeLinearizable_X i)

/-- Scalar extension of `PaperLib.MvPolynomial.IsLinearizable` along any injective ring
homomorphism `ψ : R →+* S`. -/
theorem IsLinearizable.map {f : MvPolynomial (Fin 2) R} (hf : IsLinearizable f) (ψ : R →+* S)
    (hψ : Function.Injective ψ) : IsLinearizable (_root_.MvPolynomial.map ψ f) := by
  rcases hf with ⟨φ, a₀, a₁, ha₁, hφ⟩
  refine ⟨algEquivMap ψ φ, a₀.map ψ, a₁.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr ha₁, ?_⟩
  simp only [algEquivMap_map, hφ, _root_.map_add, _root_.map_mul, map_polynomial_aeval, map_X]
end SemiringInvariance
/-- Over `ℚ`, the sum of squares `X 0 ^ 2 + X 1 ^ 2` is not linearizable in `ℚ[X_0, X_1]`. -/
theorem not_isLinearizable_X_zero_sq_add_X_one_sq :
    ¬ IsLinearizable (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  rintro ⟨φ, a₀, a₁, ha₁, hφ⟩; rw [map_add, map_pow, map_pow] at hφ
  obtain ⟨q₀, hq₀⟩ := Infinite.exists_notMem_finset a₁.roots.toFinset
  have hval : a₁.eval q₀ ≠ 0 := fun h0 ↦ hq₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
    ha₁).mpr h0))
  let q₁ : ℚ := (-1 - a₀.eval q₀) / a₁.eval q₀; have hev := congr_arg (eval ![q₀, q₁]) hφ
  simp only [eval_add, eval_mul, eval_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval] at hev
  have hmul : a₁.eval q₀ * q₁ = -1 - a₀.eval q₀ := mul_div_cancel₀ _ hval; nlinarith

private lemma irreducible_map_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x : A} (hx : Irreducible x) :
    Irreducible (e x) :=
  ⟨fun hu ↦ hx.not_isUnit (e.symm_apply_apply x ▸ hu.map e.symm.toRingEquiv.toRingHom),
    fun b₁ b₂ hmul ↦ (hx.isUnit_or_isUnit (e.injective (by rw [hmul, map_mul]; simp))).imp
      (fun h ↦ e.apply_symm_apply b₁ ▸ h.map e.toRingEquiv.toRingHom)
      (fun h ↦ e.apply_symm_apply b₂ ▸ h.map e.toRingEquiv.toRingHom)⟩

private lemma aeval_X_zero_proj {R : Type*} [CommSemiring R] (P : Polynomial R) :
    aeval ![Polynomial.X, 0] (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) R) P) = P := by
  simp [← Polynomial.aeval_algHom_apply]

private lemma pderiv_one_aeval_add_mul_X_one {R : Type*} [CommSemiring R] (b₀ b₁ : Polynomial R) :
    pderiv (1 : Fin 2) (Polynomial.aeval (X 0) b₀ +
      Polynomial.aeval (X 0) b₁ * X 1 : MvPolynomial (Fin 2) R) = Polynomial.aeval (X 0) b₁ := by
  simp [Derivation.leibniz, Derivation.map_aeval, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

private lemma eq_C_of_isUnit {K σ : Type*} [Field K] {p : MvPolynomial σ K} (hu : IsUnit p) :
    ∃ c : K, p = C c := by
  rcases hu with ⟨u, rfl⟩
  have hdeg := congr_arg totalDegree (Units.mul_inv u)
  rw [totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹), totalDegree_one] at hdeg
  exact ⟨(u : MvPolynomial σ K).coeff 0,
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hdeg)⟩

private lemma isUnit_of_isUnit_map {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    {g : MvPolynomial σ K} (hu : IsUnit (_root_.MvPolynomial.map (algebraMap K L) g)) :
    IsUnit g := by
  obtain ⟨c, hc⟩ := eq_C_of_isUnit hu
  have hc_val : constantCoeff (_root_.MvPolynomial.map (algebraMap K L) g) = c := by
    rw [hc, constantCoeff_C]
  have h1 : _root_.MvPolynomial.map (algebraMap K L) (C (constantCoeff g) : MvPolynomial σ K) =
      C c := by
    rw [map_C, ← hc_val, constantCoeff_map]
  have hg_eq : g = C (constantCoeff g) :=
    _root_.MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective (hc.trans h1.symm)
  have hg0 : constantCoeff g ≠ 0 := fun h0 ↦ hu.ne_zero (by rw [hc, ← h1, h0, C_0, map_zero])
  exact hg_eq ▸ (isUnit_iff_ne_zero.mpr hg0).map C

/-- Over any field `K`, every irreducible `K`-linearizable `f ∈ K[X_0, X_1]` is coprime
linearizable over `K`. -/
theorem IsLinearizable.isCoprimeLinearizable_of_irreducible {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : IsLinearizable f) (hirr : Irreducible f) :
    IsCoprimeLinearizable f := by
  classical
  rcases hf with ⟨φ, a₀, a₁, ha₁, hφ⟩
  have hirr_g : Irreducible (φ f) := irreducible_map_algEquiv φ hirr
  set d := EuclideanDomain.gcd a₀ a₁
  obtain ⟨b₀, hb₀⟩ : d ∣ a₀ := EuclideanDomain.gcd_dvd_left a₀ a₁
  obtain ⟨b₁, hb₁⟩ : d ∣ a₁ := EuclideanDomain.gcd_dvd_right a₀ a₁
  have hb₁_ne : b₁ ≠ 0 := fun h0 ↦ ha₁ (by simp [hb₁, h0])
  let ev₀ : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K := Polynomial.aeval (X 0)
  have hfac : φ f = ev₀ d * (ev₀ b₀ + ev₀ b₁ * X 1) := by
    dsimp only [ev₀]; rw [hφ, hb₀, hb₁, map_mul, map_mul]; ring
  have hnot_unit : ¬ IsUnit (ev₀ b₀ + ev₀ b₁ * X 1) := fun hu ↦ by
    obtain ⟨r, hr⟩ := eq_C_of_isUnit hu
    have hp := congr_arg (pderiv (R := K) (1 : Fin 2)) hr; dsimp only [ev₀] at hp
    rw [pderiv_C, pderiv_one_aeval_add_mul_X_one (R := K)] at hp
    exact hb₁_ne ((aeval_X_zero_proj b₁).symm.trans (by rw [hp, map_zero]))
  obtain ⟨u, hu⟩ := aeval_X_zero_proj d ▸ ((hirr_g.isUnit_or_isUnit hfac).resolve_right
    hnot_unit).map (aeval ![Polynomial.X, 0]).toRingHom; dsimp only [d] at hu
  refine ⟨φ, a₀, a₁, ha₁,
    ⟨↑u⁻¹ * EuclideanDomain.gcdA a₀ a₁, ↑u⁻¹ * EuclideanDomain.gcdB a₀ a₁, ?_⟩, hφ⟩
  calc (↑u⁻¹ * EuclideanDomain.gcdA a₀ a₁) * a₀ + (↑u⁻¹ * EuclideanDomain.gcdB a₀ a₁) * a₁
      = ↑u⁻¹ * (a₀ * EuclideanDomain.gcdA a₀ a₁ + a₁ * EuclideanDomain.gcdB a₀ a₁) := by ring
    _ = 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab a₀ a₁, ← hu, Units.inv_mul]

/-- Over any field `K` and extension `L / K`, every `K`-linearizable `f` that remains irreducible
over `L` is coprime linearizable over `K`. -/
theorem IsLinearizable.isCoprimeLinearizable_of_irreducible_map {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : MvPolynomial (Fin 2) K} (hf : IsLinearizable f)
    (hirr : Irreducible (_root_.MvPolynomial.map (algebraMap K L) f)) : IsCoprimeLinearizable f :=
  IsLinearizable.isCoprimeLinearizable_of_irreducible hf
    ⟨fun hu ↦ hirr.not_isUnit (hu.map (_root_.MvPolynomial.map (algebraMap K L))),
      fun g₁ g₂ hg ↦ (hirr.isUnit_or_isUnit (by rw [hg, map_mul])).imp
        isUnit_of_isUnit_map isUnit_of_isUnit_map⟩

/-- Over any field `K`, every `K`-linearizable `f` that remains irreducible over
`AlgebraicClosure K` is coprime linearizable over `K`. -/
theorem IsLinearizable.isCoprimeLinearizable_of_irreducible_algebraicClosure {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : IsLinearizable f)
    (hirr : Irreducible (_root_.MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)) :
    IsCoprimeLinearizable f :=
  IsLinearizable.isCoprimeLinearizable_of_irreducible_map hf hirr

/-- Over an algebraically closed field `K`, every irreducible linearizable bivariate polynomial
is coprime linearizable over `K`. -/
theorem IsLinearizable.isCoprimeLinearizable_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} (hf : IsLinearizable f) (hirr : Irreducible f) :
    IsCoprimeLinearizable f := by
  have hroot : ∃ x : K, (Polynomial.X : Polynomial K).IsRoot x :=
    IsAlgClosed.exists_root _ (by simp)
  exact IsLinearizable.isCoprimeLinearizable_of_irreducible hf hirr

/-- Over any commutative ring `R`, any coprime linearizable `f ∈ R[X_0, X_1]` satisfies
`(f, ∂_0 f, ∂_1 f) = R[X_0, X_1]`. -/
theorem IsCoprimeLinearizable.span_self_pderiv_eq_top {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} (hf : IsCoprimeLinearizable f) :
    Ideal.span {f, pderiv 0 f, pderiv 1 f} = ⊤ := by
  rcases hf with ⟨φ, a₀, a₁, _, ⟨u, v, huv⟩, hφ⟩
  let ev₀ : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R := Polynomial.aeval (X 0)
  have h1_g : ev₀ u * φ f + (ev₀ v - ev₀ u * X 1) * pderiv 1 (φ f) = 1 := by
    have heq : ev₀ (u * a₀ + v * a₁) = 1 := by rw [huv, map_one]
    rw [hφ, pderiv_one_aeval_add_mul_X_one (R := R), ← heq]; simp only [ev₀, map_add, map_mul]; ring
  have h1 := congr_arg φ.symm h1_g; simp only [map_one, map_add, map_mul, φ.symm_apply_apply] at h1
  have hchain := congr_arg φ.symm (pderiv_algHom φ.toAlgHom (1 : Fin 2) f)
  simp only [AlgEquiv.coe_toAlgHom, Fin.sum_univ_two, map_add, map_mul, φ.symm_apply_apply]
    at hchain; rw [hchain] at h1
  let I := Ideal.span ({f, pderiv 0 f, pderiv 1 f} : Set (MvPolynomial (Fin 2) R))
  have hmem : φ.symm (ev₀ u) * f + φ.symm (ev₀ v - ev₀ u * X 1) *
      (pderiv 0 f * φ.symm (pderiv 1 (φ (X 0))) + pderiv 1 f * φ.symm (pderiv 1 (φ (X 1)))) ∈ I :=
    Ideal.add_mem I (Ideal.mul_mem_left I _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left I _ (Ideal.add_mem I (Ideal.mul_mem_right _ I (Ideal.subset_span
        (by simp))) (Ideal.mul_mem_right _ I (Ideal.subset_span (by simp)))))
  rw [h1] at hmem; exact (Ideal.eq_top_iff_one I).mpr hmem

/-- Over a commutative ring `R`, no coprime linearizable `f ∈ R[X_0, X_1]` has a singular zero at
any `S`-point `x : Fin 2 → S` over a nontrivial commutative `R`-algebra `S`. -/
theorem IsCoprimeLinearizable.not_aeval_eq_zero_and_pderiv_eq_zero {R S : Type*} [CommRing R]
    [CommSemiring S] [Nontrivial S] [Algebra R S] {f : MvPolynomial (Fin 2) R}
    (hf : IsCoprimeLinearizable f) (x : Fin 2 → S) :
    ¬ (aeval x f = 0 ∧ aeval x (pderiv 0 f) = 0 ∧ aeval x (pderiv 1 f) = 0) := by
  rintro ⟨hf0, hp0, hp1⟩
  have hker : Ideal.span {f, pderiv 0 f, pderiv 1 f} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin 2) R →ₐ[R] S).toRingHom := by
    rw [Ideal.span_le]; rintro p (rfl | rfl | rfl) <;> assumption
  exact one_ne_zero ((map_one (aeval x)).symm.trans
    (hker ((IsCoprimeLinearizable.span_self_pderiv_eq_top hf).symm ▸ Submodule.mem_top)))

/-- Over any nontrivial commutative ring `R`, `X 0 ^ 2 - X 1 ^ 3` is not coprime linearizable. -/
theorem not_isCoprimeLinearizable_X_zero_sq_sub_X_one_cube {R : Type*} [CommRing R]
    [Nontrivial R] : ¬ IsCoprimeLinearizable (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R) :=
  fun hf ↦ IsCoprimeLinearizable.not_aeval_eq_zero_and_pderiv_eq_zero hf (0 : Fin 2 → R)
    ⟨by simp, by simp [pow_two, pow_three, Derivation.leibniz],
      by simp [pow_two, pow_three, Derivation.leibniz]⟩
end UpgradesAndJacobianSmoothness

/-! ### 3. Russell–Sathaye coprime-linear bridge and unconditional coordinate converses -/
section CoordinateBridgesAndConverses
private lemma aeval_X_zero_mem_adjoin_compl {K : Type*} [CommSemiring K] (P : Polynomial K) :
    Polynomial.aeval (X (0 : Fin 2)) P ∈ Algebra.adjoin K
      ((X : Fin 2 → MvPolynomial (Fin 2) K) '' ({(1 : Fin 2)}ᶜ : Set (Fin 2))) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r)
      (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by decide : (0 : Fin 2) ≠ 1))) n)

private lemma isPolynomialAlgebra_adjoin_of_isCoordinate {R σ : Type*} [CommRing R] [Fintype σ]
    {f : MvPolynomial σ R} (hf : f.IsCoordinate) :
    Algebra.IsPolynomialAlgebra (Algebra.adjoin R ({f} : Set (MvPolynomial σ R)))
      (Fintype.card σ - 1) (MvPolynomial σ R) := by
  rcases hf with ⟨i₀, e, rfl⟩
  refine Algebra.isPolynomialAlgebra_adjoin_singleton_of_algEquiv e.symm _ ?_
  rw [e.symm_apply_apply, show (X i₀ : MvPolynomial σ R) = ((1 : Rˣ) : R) • X i₀ + 0 by simp]
  exact isPolynomialAlgebra_adjoin_units_smul_X_add i₀ (1 : Rˣ) (by simp)

/-- Over a commutative ring `R`, any `f ∈ R[X_0, X_1]` satisfying
`e f = a₀(X_0) + C (u : R) * X 1` for some `e ∈ Aut_R(R[X_0, X_1])` and `u : Rˣ` is a
coordinate of `R[X_0, X_1]`. -/
theorem isCoordinate_of_algEquiv_aeval_add_units_mul_X {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} (e : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
    (a₀ : Polynomial R) (u : Rˣ) (he : e f = Polynomial.aeval (X 0) a₀ + C (u : R) * X 1) :
    f.IsCoordinate := by
  refine ⟨1, (elementaryAut (1 : Fin 2) u (Polynomial.aeval (X 0) a₀)
    (aeval_X_zero_mem_adjoin_compl a₀)).trans e.symm, ?_⟩
  rw [AlgEquiv.trans_apply, elementaryAut_apply_X_self]
  exact e.injective (by rw [e.apply_symm_apply, he, add_comm])

/-- Over a field `K` and an algebraically closed extension `L / K`, if `f ∈ K[u]` for a coordinate
`u` of `K[X_0, X_1]` and `f` remains irreducible in `L[X_0, X_1]`, then `f` is a coordinate of
`K[X_0, X_1]`. -/
theorem isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map {K L : Type*} [Field K]
    [Field L] [IsAlgClosed L] [Algebra K L] {u f : MvPolynomial (Fin 2) K}
    (hu : u.IsCoordinate) (hf_mem : f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)))
    (hirr : Irreducible (_root_.MvPolynomial.map (algebraMap K L) f)) : f.IsCoordinate := by
  obtain ⟨e, he⟩ := (isCoordinate_iff_exists_apply_X (0 : Fin 2) u).mp hu
  obtain ⟨P, hP⟩ := (SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval K u) f).mp hf_mem
  have hP_eq : e.symm f = Polynomial.aeval (X 0) P := by
    rw [← hP, ← he]; change e.symm (Polynomial.aeval (e (X 0)) P) = Polynomial.aeval (X 0) P
    rw [← Polynomial.aeval_algHom_apply, e.symm_apply_apply]
  let ψ := algebraMap K L
  have hirr_L :
      Irreducible (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) (P.map ψ)) := by
    have h1 : Irreducible (_root_.MvPolynomial.map ψ (e.symm f)) :=
      algEquivMap_map ψ e.symm f ▸ irreducible_map_algEquiv (algEquivMap ψ e.symm) hirr
    rwa [hP_eq, map_polynomial_aeval, map_X] at h1
  have hP_irr : Irreducible (P.map ψ) :=
    ⟨fun hu' ↦ hirr_L.not_isUnit (hu'.map (Polynomial.aeval (X 0)).toRingHom),
      fun Q₁ Q₂ hmul ↦ by
        rw [hmul, map_mul] at hirr_L; exact (hirr_L.isUnit_or_isUnit rfl).imp
          (fun h ↦ aeval_X_zero_proj Q₁ ▸ h.map (aeval ![Polynomial.X, 0]).toRingHom)
          (fun h ↦ aeval_X_zero_proj Q₂ ▸ h.map (aeval ![Polynomial.X, 0]).toRingHom)⟩
  have hP_deg : P.natDegree = 1 := (Polynomial.natDegree_map_eq_of_injective ψ.injective _).symm
    |>.trans (Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible L hP_irr))
  have hc1 : P.coeff 1 ≠ 0 := hP_deg ▸ Polynomial.leadingCoeff_ne_zero.mpr
    fun h0 ↦ by simp [h0] at hP_deg
  have hswC (r : K) : swapAut (0 : Fin 2) 1 (C r) = C r := by simp [← algebraMap_eq]
  refine isCoordinate_of_algEquiv_aeval_add_units_mul_X (e.symm.trans (swapAut 0 1))
    (Polynomial.C (P.coeff 0)) (Units.mk0 (P.coeff 1) hc1) ?_
  rw [AlgEquiv.trans_apply, hP_eq]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP_deg.le]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, hswC,
    swapAut_X_left, Units.val_mk0]; ring

/-- Russell–Sathaye coprime-linear coordinate theorem: if `f` is coprime linearizable over `K` and
`L[X_0, X_1] ⧸ (f_L) ≃_L L^{[1]}`, then `f` is a coordinate of `K[X_0, X_1]`. -/
theorem IsCoprimeLinearizable.isCoordinate_of_quotient_baseChange {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f)
    (hQ : Algebra.IsPolynomialAlgebra L 1
      (MvPolynomial (Fin 2) L ⧸ Ideal.span {_root_.MvPolynomial.map (algebraMap K L) f})) :
    f.IsCoordinate := by
  rcases hf with ⟨φ, a₀, a₁, _, ⟨u, v, huv⟩, hφ⟩
  let ψ := algebraMap K L; let gL := _root_.MvPolynomial.map ψ (φ f)
  let φL := algEquivMap ψ φ; let ev₀ : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L :=
    Polynomial.aeval (X 0)
  have hQ' : Algebra.IsPolynomialAlgebra L 1 (MvPolynomial (Fin 2) L ⧸ Ideal.span {gL}) :=
    hQ.of_algEquiv (Ideal.quotientEquivAlg _ _ φL (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congr_arg (fun p ↦ Ideal.span {p}) (algEquivMap_map ψ φ f).symm))
  have : IsDomain _ := hQ'.isDomain; let π := Ideal.Quotient.mkₐ L (Ideal.span {gL})
  have hgL_eq : gL = ev₀ (a₀.map ψ) + ev₀ (a₁.map ψ) * X 1 := by
    simp only [gL, ev₀, hφ, _root_.map_add, _root_.map_mul, map_polynomial_aeval, map_X]
  have hπgL : π gL = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hbez : π (ev₀ (a₁.map ψ)) * (π (ev₀ (v.map ψ)) - π (ev₀ (u.map ψ)) * π (X 1)) = 1 := by
    have hrel : π (ev₀ (a₀.map ψ)) + π (ev₀ (a₁.map ψ)) * π (X 1) = 0 := by
      simpa only [hgL_eq, map_add, map_mul] using hπgL
    have h1 := congr_arg (fun p ↦ π (ev₀ (p.map ψ))) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, map_add, map_mul,
      map_one] at h1; linear_combination h1 - π (ev₀ (u.map ψ)) * hrel
  have ha₁L_unit : IsUnit (π (ev₀ (a₁.map ψ))) := IsUnit.of_mul_eq_one _ hbez
  have ha₁L_ne : a₁.map ψ ≠ 0 := fun h0 ↦ by simp [h0] at ha₁L_unit
  obtain ⟨c, hc⟩ := hQ'.units_map_algebraMap_surjective ha₁L_unit.unit
  have hc_val : π (ev₀ (a₁.map ψ) - C (c : L)) = 0 := by
    have hval : algebraMap L _ (c : L) = π (ev₀ (a₁.map ψ)) :=
      (congr_arg Units.val hc).trans ha₁L_unit.unit_spec
    rw [map_sub, ← hval, ← algebraMap_eq, π.commutes, sub_self]
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc_val)
  let e₀ := finZeroPolynomialEquiv L 1
  have he₀ (P : Polynomial L) : e₀ (ev₀ P) = C P := by
    rw [← finZeroPolynomialEquiv_symm_C L 1 P, AlgEquiv.apply_symm_apply]
  have he₀_lhs : e₀ (ev₀ (a₁.map ψ) - C (c : L)) = C (a₁.map ψ - Polynomial.C (c : L)) := by
    rw [map_sub, he₀, finZeroPolynomialEquiv_C, map_sub]
  have he₀_gL_not_C : ∀ q, e₀ gL ≠ C q := fun q hq ↦ by
    have hp := congr_arg (pderiv (0 : Fin 1)) hq
    rw [hgL_eq, map_add, map_mul, he₀, he₀, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
      finZeroPolynomialEquiv_X_succ, pderiv_C] at hp
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at hp
    exact ha₁L_ne (C_injective (Fin 1) (Polynomial L) (hp.trans C_0.symm))
  have hH0 : H = 0 := by
    by_contra hH_ne
    have he₀_gL_ne : e₀ gL ≠ 0 := fun h0 ↦ he₀_gL_not_C 0 (h0.trans C_0.symm)
    have he₀H_ne : e₀ H ≠ 0 := fun h0 ↦ hH_ne (e₀.injective (h0.trans (map_zero _).symm))
    have hdeg := congr_arg totalDegree (congr_arg e₀ hH)
    rw [he₀_lhs, totalDegree_C, map_mul, totalDegree_mul_of_isDomain he₀_gL_ne he₀H_ne] at hdeg
    exact he₀_gL_not_C _
      (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hdeg.symm))
  rw [hH0, mul_zero] at hH; have ha₁L_eq : a₁.map ψ = Polynomial.C (c : L) := sub_eq_zero.mp
    (C_injective (Fin 1) (Polynomial L) ((he₀_lhs.symm.trans (congr_arg e₀ hH)).trans C_0.symm))
  have hc0_ne : a₁.coeff 0 ≠ 0 := fun h0 ↦ c.ne_zero (by simpa [h0] using
    (congr_arg (·.coeff 0) ha₁L_eq).symm)
  have ha₁_eq : a₁ = Polynomial.C (a₁.coeff 0) := by
    ext n; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact ψ.injective (by simpa [Polynomial.coeff_C_of_ne_zero hn] using
        (congr_arg (fun p : Polynomial L ↦ p.coeff n) ha₁L_eq))
  exact isCoordinate_of_algEquiv_aeval_add_units_mul_X φ a₀ (Units.mk0 (a₁.coeff 0) hc0_ne)
    (by rw [hφ, Units.val_mk0]; conv_lhs => rw [ha₁_eq]; simp [algebraMap_eq])

/-- Russell–Sathaye coprime-linear coordinate bridge: if `f` is coprime linearizable over `K` and
`L[X_0, X_1] ⧸ (f_L) ≃_L L^{[1]}`, then `K[X_0, X_1] ≃_{K[f]} K[f]^{[1]}`. -/
theorem IsCoprimeLinearizable.isPolynomialAlgebra_adjoin_of_quotient_baseChange {K L : Type*}
    [Field K] [Field L] [Algebra K L] {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f)
    (hQ : Algebra.IsPolynomialAlgebra L 1
      (MvPolynomial (Fin 2) L ⧸ Ideal.span {_root_.MvPolynomial.map (algebraMap K L) f})) :
    Algebra.IsPolynomialAlgebra (Algebra.adjoin K ({f} : Set (MvPolynomial (Fin 2) K))) 1
      (MvPolynomial (Fin 2) K) :=
  isPolynomialAlgebra_adjoin_of_isCoordinate
    (IsCoprimeLinearizable.isCoordinate_of_quotient_baseChange hf hQ)

/-- Over any commutative ring `R`, if `P(T) ↦ P(G)` is injective and `R[X_ι] ≃_{R[G]} R[G]^{[n]}`,
then `R[X_ι] ⧸ (G) ≃_R R^{[n]}`. -/
theorem isPolynomialAlgebra_quotient_of_adjoin {R ι : Type*} [CommRing R] {n : ℕ}
    {G : MvPolynomial ι R}
    (hG_inj : Function.Injective (Polynomial.aeval G : Polynomial R →ₐ[R] MvPolynomial ι R))
    (hG_poly : Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R ({G} : Set (MvPolynomial ι R))) n (MvPolynomial ι R)) :
    Algebra.IsPolynomialAlgebra R n (MvPolynomial ι R ⧸ Ideal.span {G}) := by
  rcases hG_poly with ⟨e_rel⟩; let SG := Algebra.adjoin R ({G} : Set (MvPolynomial ι R))
  let eSG : SG ≃ₐ[R] Polynomial R := ((AlgEquiv.ofInjective (Polynomial.aeval G) hG_inj).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval R G).symm)).symm
  have heSG_G : eSG ⟨G, Algebra.self_mem_adjoin_singleton R G⟩ = Polynomial.X :=
    eSG.symm.injective (by
      rw [AlgEquiv.symm_apply_apply]; exact Subtype.ext (Polynomial.aeval_X G).symm)
  let e := ((e_rel.restrictScalars R).trans (mapAlgEquiv (Fin n) eSG)).trans
    (finZeroPolynomialEquiv R n).symm
  have heG : e G = X 0 := by
    let gSub : SG := ⟨G, Algebra.self_mem_adjoin_singleton R G⟩
    have hcomm : e_rel G = C gSub := (e_rel.commutes gSub).trans (by rw [algebraMap_eq])
    change (finZeroPolynomialEquiv R n).symm (map eSG.toRingHom (e_rel G)) = X 0
    rw [hcomm, map_C, show eSG.toRingHom gSub = Polynomial.X from heSG_G,
      finZeroPolynomialEquiv_symm_C, Polynomial.aeval_X]
  obtain ⟨qEquiv₂⟩ := (isCoordinate_X (0 : Fin (n + 1)) (R := R)).nonempty_quotient_algEquiv
  exact ⟨(Ideal.quotientEquivAlg _ _ e (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congr_arg (fun p ↦ Ideal.span {p}) heG.symm)).trans qEquiv₂⟩

private lemma aeval_linearHypersurface_injective {R σ : Type*} [CommRing R] (α : MvPolynomial σ R)
    {f : MvPolynomial (Fin 2) R} (hf : f.IsCoordinate) (h : MvPolynomial σ R) :
    Function.Injective (Polynomial.aeval (linearHypersurface α f h) :
      Polynomial R →ₐ[R] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) := by
  let projZ : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    aeval (Sum.elim (Function.const σ 0) (Sum.elim (Function.const Unit 0) X))
  have hh : aeval (Function.const σ (0 : MvPolynomial (Fin 2) R)) h =
      C (eval (Function.const σ 0) h) :=
    RingHom.congr_fun (ringHom_ext' (f := (aeval (Function.const σ (0 : MvPolynomial (Fin 2) R)) :
        MvPolynomial σ R →ₐ[R] MvPolynomial (Fin 2) R).toRingHom)
      (g := C.comp (eval (Function.const σ 0))) (by ext; simp) (by intro; simp)) h
  have hinr : Sum.elim (Function.const σ 0) (Sum.elim (Function.const Unit 0) X) ∘
      Sum.inr ∘ Sum.inr = (X : Fin 2 → MvPolynomial (Fin 2) R) := by ext j; rfl
  have hproj : projZ (linearHypersurface α f h) = f + C (eval (Function.const σ 0) h) := by
    simp only [projZ, aeval_linearHypersurface, Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl,
      Function.const_apply, mul_zero, zero_add, hh, hinr, aeval_X_left_apply]
  exact fun P₁ P₂ hP ↦ (hproj ▸ aeval_injective_of_isCoordinate (hf.add_C _))
    (by simpa only [Polynomial.aeval_algHom_apply] using congr_arg projZ hP)
section FintypeConverses
variable {R σ : Type*} [CommRing R] [Fintype σ]
/-- Over a commutative ring `R` and finite `σ`, for any `α, h ∈ R[X_σ]` and coordinate `f ∈ R[Z_0,
Z_1]`, `R[X_σ, Y, Z_0, Z_1]` is a polynomial algebra in `|σ| + 2` variables over `R[G]`. -/
theorem isPolynomialAlgebra_adjoin_linearHypersurface (α : MvPolynomial σ R)
    {f : MvPolynomial (Fin 2) R} (hf : f.IsCoordinate) (h : MvPolynomial σ R) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R ({linearHypersurface α f h} : Set (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R)))
      (Fintype.card σ + 2) (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) := by
  let q : MvPolynomial (σ ⊕ Unit) R := rename Sum.inl α * X (Sum.inr ()) + rename Sum.inl h
  let eAssoc : MvPolynomial ((σ ⊕ Unit) ⊕ Fin 2) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R :=
    renameEquiv R (Equiv.sumAssoc σ Unit (Fin 2))
  have heq : eAssoc.symm (linearHypersurface α f h) = rename Sum.inr f + rename Sum.inl q := by
    apply eAssoc.injective; rw [eAssoc.apply_symm_apply]
    simp only [eAssoc, q, linearHypersurface_def, renameEquiv_apply, map_add, map_mul,
      rename_rename, rename_X]
    have h1 : ⇑(Equiv.sumAssoc σ Unit (Fin 2)) ∘ Sum.inr = Sum.inr ∘ Sum.inr := rfl
    have h2 : ⇑(Equiv.sumAssoc σ Unit (Fin 2)) ∘ (Sum.inl ∘ Sum.inl) =
        (Sum.inl : σ → σ ⊕ Unit ⊕ Fin 2) := rfl
    rw [h1, h2]; change _ = rename (Sum.inr ∘ Sum.inr) f +
      (rename Sum.inl α * X (Sum.inr (Sum.inl ())) + rename Sum.inl h); ring
  have hcard : Fintype.card (σ ⊕ Unit) + (Fintype.card (Fin 2) - 1) = Fintype.card σ + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  refine Algebra.isPolynomialAlgebra_adjoin_singleton_of_algEquiv eAssoc.symm
    (linearHypersurface α f h) ?_
  rw [heq, ← hcard]; exact isPolynomialAlgebra_adjoin_rename_inr_add_rename_inl q
    (aeval_injective_of_isCoordinate hf) (isPolynomialAlgebra_adjoin_of_isCoordinate hf)

/-- Over a commutative ring `R` and finite `σ`, for any `α, h ∈ R[X_σ]` and coordinate `f ∈ R[Z_0,
Z_1]`, `R[X_σ, Y, Z_0, Z_1] ⧸ (linearHypersurface α f h) ≃_R R^{[|σ|+2]}`. -/
theorem isPolynomialAlgebra_quotient_linearHypersurface (α : MvPolynomial σ R)
    {f : MvPolynomial (Fin 2) R} (hf : f.IsCoordinate) (h : MvPolynomial σ R) :
    Algebra.IsPolynomialAlgebra R (Fintype.card σ + 2)
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {linearHypersurface α f h}) :=
  isPolynomialAlgebra_quotient_of_adjoin (aeval_linearHypersurface_injective α hf h)
    (isPolynomialAlgebra_adjoin_linearHypersurface α hf h)
end FintypeConverses
/-- Over a commutative ring `R` and finite `σ`, for any `α, h ∈ R[X_σ]` and coordinate `f ∈ R[Z_0,
Z_1]`, `R[X_σ, Y, Z_0, Z_1] ⧸ (linearHypersurface α f h)` is Makar–Limanov trivial over `R`. -/
theorem isMakarLimanovTrivial_quotient_linearHypersurface {R σ : Type*} [CommRing R] [Finite σ]
    (α : MvPolynomial σ R) {f : MvPolynomial (Fin 2) R} (hf : f.IsCoordinate)
    (h : MvPolynomial σ R) :
    Algebra.IsMakarLimanovTrivial R
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {linearHypersurface α f h}) := by
  cases nonempty_fintype σ
  exact (isPolynomialAlgebra_quotient_linearHypersurface α hf h).isMakarLimanovTrivial
end CoordinateBridgesAndConverses

/-! ### 4. Unconditional quotient irreducibility and monomial hypersurface reindexing -/
section QuotientIrreducibility
private lemma isUnit_of_totalDegree_eq_zero {K σ : Type*} [Field K] {p : MvPolynomial σ K}
    (hp : p ≠ 0) (hdeg : p.totalDegree = 0) : IsUnit p := by
  have hpC := totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hpC]
  exact (isUnit_iff_ne_zero.mpr fun h0 ↦ hp (by rw [hpC, h0, C_0])).map C

private noncomputable abbrev LinearQuot {R σ : Type*} [CommRing R] (α : MvPolynomial σ R)
    (f : MvPolynomial (Fin 2) R) (h : MvPolynomial σ R) :=
  MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {linearHypersurface α f h}

private noncomputable abbrev linearQuotMk {R σ : Type*} [CommRing R] (α : MvPolynomial σ R)
    (f : MvPolynomial (Fin 2) R) (h : MvPolynomial σ R) :
    MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R →ₐ[R] LinearQuot α f h :=
  Ideal.Quotient.mkₐ R (Ideal.span {linearHypersurface α f h})

private noncomputable abbrev baseIncl (R σ : Type*) [CommSemiring R] :
    MvPolynomial (σ ⊕ Fin 2) R →ₐ[R] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R :=
  rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))

private lemma linearHypersurface_eq_baseIncl {R σ : Type*} [CommSemiring R]
    (α : MvPolynomial σ R) (f : MvPolynomial (Fin 2) R) (h : MvPolynomial σ R) :
    linearHypersurface α f h =
      baseIncl R σ (rename Sum.inl α) * X (Sum.inr (Sum.inl ())) +
        baseIncl R σ (rename Sum.inr f + rename Sum.inl h) := by
  have h1 (s : MvPolynomial σ R) : baseIncl R σ (rename Sum.inl s) = rename Sum.inl s := by
    rw [baseIncl, rename_rename]; rfl
  have h2 (s : MvPolynomial (Fin 2) R) : baseIncl R σ (rename Sum.inr s) =
      rename (Sum.inr ∘ Sum.inr) s := by rw [baseIncl, rename_rename]; rfl
  simp only [linearHypersurface_def, map_add, h1, h2, add_assoc]

private def yOptionEquiv (σ τ : Type*) : (σ ⊕ Unit ⊕ τ) ≃ Option (σ ⊕ τ) where
  toFun | Sum.inl i => some (Sum.inl i) | Sum.inr (Sum.inl ()) => none
        | Sum.inr (Sum.inr j) => some (Sum.inr j)
  invFun | none => Sum.inr (Sum.inl ()) | some (Sum.inl i) => Sum.inl i
         | some (Sum.inr j) => Sum.inr (Sum.inr j)
  left_inv x := by rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl
  right_inv o := by rcases o with _ | ⟨i | j⟩ <;> rfl

private noncomputable def yPolyAlgEquiv (R σ τ : Type*) [CommSemiring R] :
    MvPolynomial (σ ⊕ Unit ⊕ τ) R ≃ₐ[R] Polynomial (MvPolynomial (σ ⊕ τ) R) :=
  (renameEquiv R (yOptionEquiv σ τ)).trans (optionEquivLeft R (σ ⊕ τ))

private lemma yPolyAlgEquiv_Y (R σ τ : Type*) [CommSemiring R] :
    yPolyAlgEquiv R σ τ (X (Sum.inr (Sum.inl ()))) = Polynomial.X := by
  simp [yPolyAlgEquiv, yOptionEquiv]

private lemma yPolyAlgEquiv_baseIncl (R σ : Type*) [CommSemiring R]
    (p : MvPolynomial (σ ⊕ Fin 2) R) :
    yPolyAlgEquiv R σ (Fin 2) (baseIncl R σ p) = Polynomial.C p :=
  AlgHom.congr_fun (algHom_ext fun x ↦ by
    rcases x with i | j <;> simp [yPolyAlgEquiv, yOptionEquiv] :
      (yPolyAlgEquiv R σ (Fin 2)).toAlgHom.comp (baseIncl R σ) = Polynomial.CAlgHom) p

private lemma base_inj_linearQuot {K σ : Type*} [Field K] {α : MvPolynomial σ K} (hα : α ≠ 0)
    (f : MvPolynomial (Fin 2) K) (h : MvPolynomial σ K) :
    Function.Injective ((linearQuotMk α f h).comp (baseIncl K σ)) := by
  let G := linearHypersurface α f h; let eY := yPolyAlgEquiv K σ (Fin 2)
  let αB : MvPolynomial (σ ⊕ Fin 2) K := rename Sum.inl α
  let βB : MvPolynomial (σ ⊕ Fin 2) K := rename Sum.inr f + rename Sum.inl h
  have hαB_ne : αB ≠ 0 := fun h0 ↦ hα
    (rename_injective Sum.inl Sum.inl_injective (h0.trans (map_zero _).symm))
  have heYG : eY G = Polynomial.C αB * Polynomial.X + Polynomial.C βB := by
    dsimp only [G, eY]; rw [linearHypersurface_eq_baseIncl, map_add, map_mul,
      yPolyAlgEquiv_baseIncl, yPolyAlgEquiv_baseIncl, yPolyAlgEquiv_Y]
  intro p₁ p₂ hp; rw [← sub_eq_zero]
  have hmem : baseIncl K σ (p₁ - p₂) ∈ Ideal.span {G} := Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa only [AlgHom.comp_apply, map_sub, Ideal.Quotient.mkₐ_eq_mk, sub_eq_zero] using hp)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.mp hmem
  have heYG_c1 : (eY G).coeff 1 = αB := by simp [heYG]
  have heYG_ne : eY G ≠ 0 := fun h0 ↦ hαB_ne (by simpa [h0] using heYG_c1.symm)
  have heYG_deg : 1 ≤ (eY G).natDegree := Polynomial.le_natDegree_of_ne_zero (heYG_c1 ▸ hαB_ne)
  have hH0 : eY H = 0 := by
    by_contra hH_ne; have hd := congr_arg Polynomial.natDegree (congr_arg eY hH)
    dsimp only [eY] at hd; rw [yPolyAlgEquiv_baseIncl, Polynomial.natDegree_C, map_mul,
      Polynomial.natDegree_mul heYG_ne hH_ne] at hd; omega
  have hC' := congr_arg eY hH; dsimp only [eY] at hC'
  rw [yPolyAlgEquiv_baseIncl, map_mul, hH0, mul_zero] at hC'
  exact Polynomial.C_injective (hC'.trans Polynomial.C_0.symm)

private lemma exists_pow_mul_linearQuot {K σ : Type*} [Field K] (α : MvPolynomial σ K)
    (f : MvPolynomial (Fin 2) K) (h : MvPolynomial σ K) (b : LinearQuot α f h) :
    ∃ (N : ℕ) (P : MvPolynomial (σ ⊕ Fin 2) K),
      linearQuotMk α f h (rename Sum.inl α) ^ N * b = linearQuotMk α f h (baseIncl K σ P) := by
  let π := linearQuotMk α f h; obtain ⟨M, rfl⟩ := Ideal.Quotient.mk_surjective b
  let αB : MvPolynomial (σ ⊕ Fin 2) K := rename Sum.inl α
  let βB : MvPolynomial (σ ⊕ Fin 2) K := rename Sum.inr f + rename Sum.inl h
  have hα_eq : baseIncl K σ αB = rename Sum.inl α := by rw [baseIncl, rename_rename]; rfl
  change ∃ N P, π (rename Sum.inl α) ^ N * π M = π (baseIncl K σ P)
  rw [← hα_eq, ← (yPolyAlgEquiv K σ (Fin 2)).symm_apply_apply M]
  have hπY : π (baseIncl K σ αB) * π (X (Sum.inr (Sum.inl ()))) = π (baseIncl K σ (-βB)) := by
    have h0 : π (baseIncl K σ αB * X (Sum.inr (Sum.inl ())) + baseIncl K σ βB) = 0 :=
      linearHypersurface_eq_baseIncl α f h ▸
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_add, map_mul] at h0; rw [map_neg, map_neg]; linear_combination h0
  induction yPolyAlgEquiv K σ (Fin 2) M using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, P₁, h₁⟩; rcases ih₂ with ⟨N₂, P₂, h₂⟩
    refine ⟨N₁ + N₂, αB ^ N₂ * P₁ + αB ^ N₁ * P₂, ?_⟩; simp only [map_add, map_mul, map_pow]
    rw [pow_add]; linear_combination π (baseIncl K σ αB) ^ N₂ * h₁ + π (baseIncl K σ αB) ^ N₁ * h₂
  | monomial n c =>
    refine ⟨n, c * (-βB) ^ n, ?_⟩
    have hsym : (yPolyAlgEquiv K σ (Fin 2)).symm (Polynomial.monomial n c) =
        baseIncl K σ c * X (Sum.inr (Sum.inl ())) ^ n := (yPolyAlgEquiv K σ (Fin 2)).injective (by
      rw [AlgEquiv.apply_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        yPolyAlgEquiv_baseIncl, yPolyAlgEquiv_Y])
    rw [hsym, map_mul, map_pow, show π (baseIncl K σ αB) ^ n *
        (π (baseIncl K σ c) * π (X (Sum.inr (Sum.inl ()))) ^ n) =
      π (baseIncl K σ c) * (π (baseIncl K σ αB) * π (X (Sum.inr (Sum.inl ())))) ^ n by ring,
      hπY]; simp only [map_mul, map_pow]

private lemma eq_rename_inl_of_mul_eq_rename_inl {K σ : Type*} [Field K]
    {P₁ P₂ : MvPolynomial (σ ⊕ Fin 2) K} {q : MvPolynomial σ K} (hq : q ≠ 0)
    (hmul : P₁ * P₂ = rename Sum.inl q) :
    (∃ p₁, P₁ = rename Sum.inl p₁) ∧ (∃ p₂, P₂ = rename Sum.inl p₂) := by
  let eZ : MvPolynomial (σ ⊕ Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) (MvPolynomial σ K) :=
    (renameEquiv K (Equiv.sumComm σ (Fin 2))).trans (sumAlgEquiv K (Fin 2) σ)
  have heZ (s : MvPolynomial σ K) : eZ (rename Sum.inl s) = C s := by
    simpa [algebraMap_eq] using AlgHom.congr_fun (by ext i; simp [eZ] : eZ.toAlgHom.comp
      (rename Sum.inl) = IsScalarTower.toAlgHom K (MvPolynomial σ K) _) s
  have hq' : rename (Sum.inl : σ → σ ⊕ Fin 2) q ≠ 0 := fun h0 ↦
    hq (rename_injective Sum.inl Sum.inl_injective (h0.trans (map_zero _).symm))
  have h₁ : eZ P₁ ≠ 0 := fun h0 ↦ hq' (by
    rw [← hmul, show P₁ = 0 from eZ.injective (h0.trans (map_zero _).symm), zero_mul])
  have h₂ : eZ P₂ ≠ 0 := fun h0 ↦ hq' (by
    rw [← hmul, show P₂ = 0 from eZ.injective (h0.trans (map_zero _).symm), mul_zero])
  have hd : (eZ P₁).totalDegree + (eZ P₂).totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain h₁ h₂, ← map_mul, hmul, heZ, totalDegree_C]
  exact ⟨⟨(eZ P₁).coeff 0, eZ.injective ((totalDegree_eq_zero_iff_eq_C.mp (by omega)).trans
      (heZ _).symm)⟩, ⟨(eZ P₂).coeff 0, eZ.injective
      ((totalDegree_eq_zero_iff_eq_C.mp (by omega)).trans (heZ _).symm)⟩⟩

private lemma prime_dvd_of_quotient_eq {K σ : Type*} [Field K] {α : MvPolynomial σ K}
    {f : MvPolynomial (Fin 2) K} {h : MvPolynomial σ K} (hf_not_C : ∀ c, f ≠ C c)
    {p q : MvPolynomial σ K} (hp : Prime p) {d' : LinearQuot α f h}
    (heq : linearQuotMk α f h (rename Sum.inl p) * d' =
      linearQuotMk α f h (rename Sum.inl q)) : p ∣ q := by
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let S := MvPolynomial σ K ⧸ Ideal.span {p}
  let Φp : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K →ₐ[K] MvPolynomial (Fin 2) S :=
    aeval (Sum.elim (fun i ↦ C (Ideal.Quotient.mk (Ideal.span {p}) (X i)))
      (Sum.elim (Function.const Unit 0) X))
  have hΦ_inl : ∀ r : MvPolynomial σ K,
      Φp (rename Sum.inl r) = C (Ideal.Quotient.mk (Ideal.span {p}) r) := fun r ↦
    AlgHom.congr_fun (algHom_ext fun i ↦ by simp only [Φp, AlgHom.coe_comp, Function.comp_apply,
      rename_X, aeval_X, Sum.elim_inl, IsScalarTower.toAlgHom_apply, algebraMap_eq]; rfl :
      Φp.comp (rename Sum.inl) = (IsScalarTower.toAlgHom K S _).comp
        (Ideal.Quotient.mkₐ K (Ideal.span {p}))) r
  have hΦ_inr : Φp (rename (Sum.inr ∘ Sum.inr) f) = map (algebraMap K S) f :=
    AlgHom.congr_fun (algHom_ext fun j ↦ by simp [Φp] :
      Φp.comp (rename (Sum.inr ∘ Sum.inr)) = mapAlgHom (Algebra.ofId K S)) f
  have hmk_p : Ideal.Quotient.mk (Ideal.span {p}) p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span rfl)
  obtain ⟨M, rfl⟩ := Ideal.Quotient.mk_surjective d'
  obtain ⟨C₀, hC₀⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
    change linearQuotMk α f h (rename Sum.inl p * M - rename Sum.inl q) = 0
    rw [map_sub, map_mul]; exact sub_eq_zero.mpr heq))
  have hΦ_eq := congr_arg Φp (by linear_combination -hC₀ :
    rename Sum.inl q = linearHypersurface α f h * (-C₀) + rename Sum.inl p * M)
  have hΦ_Y : Φp (X (Sum.inr (Sum.inl ()))) = 0 := by simp [Φp]
  simp only [map_add, map_mul, linearHypersurface_def, hΦ_inl, hΦ_inr, hΦ_Y, hmk_p, C_0, mul_zero,
    zero_mul, zero_add, add_zero] at hΦ_eq
  let gh : MvPolynomial (Fin 2) S :=
    map (algebraMap K S) f + C (Ideal.Quotient.mk (Ideal.span {p}) h)
  have hgh_not_C : ∀ s, gh ≠ C s := fun s hs ↦ hf_not_C (f.coeff 0) <| by
    ext m; rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact (RingHom.injective (algebraMap K S)) (by
        simpa [gh, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map, coeff_C, hm.symm]
          using congr_arg (fun r ↦ r.coeff m) hs)
  have hC₀_zero : Φp (-C₀) = 0 := by
    by_contra hne; have hd := congr_arg totalDegree hΦ_eq
    have hgh_ne : gh ≠ 0 := fun h0 ↦ hgh_not_C 0 (h0.trans C_0.symm)
    rw [totalDegree_C, totalDegree_mul_of_isDomain hgh_ne hne] at hd; exact hgh_not_C (gh.coeff 0)
      (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hd.symm))
  rw [hC₀_zero, mul_zero] at hΦ_eq; exact Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (C_injective (Fin 2) S (hΦ_eq.trans C_0.symm)))

private lemma exists_eq_rename_inl_of_quotient_eq {K σ : Type*} [Field K] {α : MvPolynomial σ K}
    {f : MvPolynomial (Fin 2) K} {h : MvPolynomial σ K} [IsDomain (LinearQuot α f h)]
    (hf_not_C : ∀ c, f ≠ C c)
    (hπ_inl_ne : ∀ {s : MvPolynomial σ K}, s ≠ 0 → linearQuotMk α f h (rename Sum.inl s) ≠ 0)
    {q p : MvPolynomial σ K} (hq_ne : q ≠ 0) {d : LinearQuot α f h}
    (heq : linearQuotMk α f h (rename Sum.inl q) * d =
      linearQuotMk α f h (rename Sum.inl p)) :
    ∃ p' : MvPolynomial σ K, d = linearQuotMk α f h (rename Sum.inl p') := by
  have hdvd : q ∣ p := by
    induction q using UniqueFactorizationMonoid.induction_on_prime generalizing p d with
    | h₁ => exact absurd rfl hq_ne
    | h₂ u hu => exact hu.dvd
    | h₃ q' r hq'_ne hr ih =>
      obtain ⟨p₁, rfl⟩ := prime_dvd_of_quotient_eq hf_not_C hr
        (d' := linearQuotMk α f h (rename Sum.inl q') * d)
        (by rw [← mul_assoc, ← map_mul, ← map_mul]; exact heq)
      have hcanc : linearQuotMk α f h (rename Sum.inl q') * d =
          linearQuotMk α f h (rename Sum.inl p₁) := mul_left_cancel₀ (hπ_inl_ne hr.ne_zero)
        (by rw [← mul_assoc, ← map_mul, ← map_mul, heq, map_mul, map_mul])
      exact (ih hq'_ne hcanc).imp fun p₂ hp₂ ↦ by rw [hp₂, mul_assoc]
  obtain ⟨p', rfl⟩ := hdvd
  exact ⟨p', mul_left_cancel₀ (hπ_inl_ne hq_ne) (by rw [heq, map_mul, map_mul])⟩

/-- Unconditional quotient irreducibility: over a field `K`, if `α ≠ 0`, `X i₀ ∣ α`, and
`K[X_σ, Y, Z_0, Z_1] ⧸ (linearHypersurface α f (X i₀)) ≃_K K^{[d]}`, then `f` is irreducible in
`K[Z_0, Z_1]`. -/
theorem irreducible_of_isPolynomialAlgebra_quotient_linearHypersurface {K σ : Type*}
    [Field K] {i₀ : σ} {d : ℕ} {α : MvPolynomial σ K} {f : MvPolynomial (Fin 2) K}
    (hα_ne : α ≠ 0) (hdvd : X i₀ ∣ α)
    (hQ : Algebra.IsPolynomialAlgebra K d (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {linearHypersurface α f (X i₀)})) : Irreducible f := by
  classical
  have := hQ.isDomain; have := hQ.uniqueFactorizationMonoid
  let π := linearQuotMk α f (X i₀); let ιB := baseIncl K σ
  let zIncl : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K :=
    rename (Sum.inr ∘ Sum.inr)
  have hιB_inl (s : MvPolynomial σ K) : ιB (rename Sum.inl s) = rename Sum.inl s := by
    dsimp only [ιB, baseIncl]; rw [rename_rename]; rfl
  have hinj_B : Function.Injective (π.comp ιB) := base_inj_linearQuot hα_ne f (X i₀)
  have hπ_inl_ne : ∀ {s : MvPolynomial σ K}, s ≠ 0 → π (rename Sum.inl s) ≠ 0 := fun {s} hs h0 ↦
    hs (rename_injective Sum.inl Sum.inl_injective ((hinj_B
      ((by simpa only [AlgHom.comp_apply, hιB_inl] using h0 : (π.comp ιB) (rename Sum.inl s) =
        0).trans (map_zero _).symm)).trans (map_zero _).symm))
  obtain ⟨Q₀, hprod_fac⟩ := hdvd
  let qP : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K := 1 + rename Sum.inl Q₀ * X (Sum.inr (Sum.inl ()))
  have hG_qP : linearHypersurface α f (X i₀) = X (Sum.inl i₀) * qP + zIncl f := by
    simp only [qP, zIncl, linearHypersurface_def, hprod_fac, map_mul, rename_X]; ring
  have hπ_rel : π (X (Sum.inl i₀)) * (-π qP) = π (zIncl f) := by
    have h0 : π (X (Sum.inl i₀) * qP + zIncl f) = 0 := hG_qP ▸ Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span rfl); rw [map_add, map_mul] at h0; linear_combination -h0
  have hπX_ne : π (X (Sum.inl i₀)) ≠ 0 := by simpa only [rename_X] using hπ_inl_ne (X_ne_zero i₀)
  have hf_not_C : ∀ c : K, f ≠ C c := fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · have hrel0 := hπ_rel.trans ((congr_arg (π.comp zIncl) (hc.trans C_0)).trans (map_zero _))
      have hqP0 : π qP = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hrel0).resolve_left hπX_ne)
      obtain ⟨C₀, hC₀⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqP0)
      rw [hG_qP] at hC₀; have hev := congr_arg (eval 0) hC₀; simp [qP, zIncl, hc] at hev
    · have hu : IsUnit (π (X (Sum.inl i₀)) * (-π qP)) :=
        hπ_rel.symm ▸ hc ▸ ((isUnit_iff_ne_zero.mpr hc0).map C).map (π.comp zIncl).toRingHom
      obtain ⟨u, hu'⟩ := hQ.units_map_algebraMap_surjective (isUnit_of_mul_isUnit_left hu).unit
      have hval : algebraMap K _ (u : K) = π (X (Sum.inl i₀)) :=
        (congr_arg Units.val hu').trans (isUnit_of_mul_isUnit_left hu).unit_spec
      have hXC : X (Sum.inl i₀) = (C (u : K) : MvPolynomial (σ ⊕ Fin 2) K) := hinj_B (by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, ← algebraMap_eq, ιB.commutes, π.commutes, hval]
        simp [ιB, baseIncl])
      exact u.ne_zero (by simpa using (congr_arg (eval 0) hXC).symm)
  have hf_nu : ¬ IsUnit f := fun huf ↦ by
    obtain ⟨c, hc⟩ := eq_C_of_isUnit huf; exact hf_not_C c hc
  refine ⟨hf_nu, fun f₁ f₂ hmul ↦ ?_⟩
  have hf_prod_π : π (zIncl f) = π (zIncl f₁) * π (zIncl f₂) := by simp [hmul]
  obtain ⟨d₁, d₂, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hd_mul⟩ := exists_dvd_and_dvd_of_dvd_mul
    (⟨-π qP, hf_prod_π.symm.trans hπ_rel.symm⟩ : π (X (Sum.inl i₀)) ∣ π (zIncl f₁) * π (zIncl f₂))
  have hqP_mul : π qP = (-c₁) * c₂ := by
    have hprod := hπ_rel.trans hf_prod_π; rw [hd_mul, hc₁, hc₂] at hprod
    exact mul_left_cancel₀ (hd_mul ▸ hπX_ne) (by linear_combination -hprod)
  obtain ⟨N₁, P₁, hP₁⟩ := exists_pow_mul_linearQuot α f (X i₀) d₁
  obtain ⟨N₂, P₂, hP₂⟩ := exists_pow_mul_linearQuot α f (X i₀) d₂
  let barP := linearQuotMk α f (X i₀) (rename Sum.inl α)
  have hP_prod : P₁ * P₂ = rename Sum.inl (α ^ (N₁ + N₂) * X i₀) := hinj_B (by
    simp only [AlgHom.comp_apply, map_mul, map_pow, hιB_inl, ιB, baseIncl, rename_X, Sum.elim_inl]
    dsimp only [π, ιB] at hP₁ hP₂ ⊢
    rw [← hP₁, ← hP₂, show barP ^ N₁ * d₁ * (barP ^ N₂ * d₂) =
      (barP ^ N₁ * barP ^ N₂) * (d₁ * d₂) by ring, ← pow_add, hd_mul])
  obtain ⟨⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩ := eq_rename_inl_of_mul_eq_rename_inl
    (mul_ne_zero (pow_ne_zero _ hα_ne) (X_ne_zero i₀)) hP_prod
  rw [hιB_inl] at hP₁ hP₂
  obtain ⟨p₁', hd₁_eq⟩ := exists_eq_rename_inl_of_quotient_eq (p := p₁) hf_not_C hπ_inl_ne
    (pow_ne_zero N₁ hα_ne) (by rw [map_pow, map_pow]; exact hP₁)
  obtain ⟨p₂', hd₂_eq⟩ := exists_eq_rename_inl_of_quotient_eq (p := p₂) hf_not_C hπ_inl_ne
    (pow_ne_zero N₂ hα_ne) (by rw [map_pow, map_pow]; exact hP₂)
  have hp'_mul : p₁' * p₂' = X i₀ := rename_injective Sum.inl Sum.inl_injective (hinj_B (by
    simp only [AlgHom.comp_apply, map_mul, hιB_inl, ιB, baseIncl, rename_X, Sum.elim_inl]
    rw [← hd₁_eq, ← hd₂_eq, hd_mul]))
  have hp₁'_ne : p₁' ≠ 0 := left_ne_zero_of_mul (hp'_mul ▸ X_ne_zero i₀)
  have hp₂'_ne : p₂' ≠ 0 := right_ne_zero_of_mul (hp'_mul ▸ X_ne_zero i₀)
  have hp'_deg : p₁'.totalDegree + p₂'.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain hp₁'_ne hp₂'_ne, hp'_mul, totalDegree_X]
  let projZ : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (Sum.elim (Function.const σ 0) (Sum.elim (Function.const Unit 0) X))
  have hinr : Sum.elim (Function.const σ 0) (Sum.elim (Function.const Unit 0) X) ∘
      Sum.inr ∘ Sum.inr = (X : Fin 2 → MvPolynomial (Fin 2) K) := by ext j; rfl
  have hunit_of_isUnit : ∀ {g₁ g₂ : MvPolynomial (Fin 2) K} {d c c' : LinearQuot α f (X i₀)},
      f = g₁ * g₂ → IsUnit d → π (zIncl g₁) = d * c → π qP = c * c' → IsUnit g₁ := by
    rintro g₁ g₂ d c c' hfg ⟨u, hu⟩ hgc hqP_eq
    have hb : π qP = π (zIncl g₁) * ((↑u⁻¹ : LinearQuot α f (X i₀)) * c') := by
      have hc' : c = ↑u⁻¹ * π (zIncl g₁) := by rw [hgc, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hqP_eq, hc']; ring
    obtain ⟨C₁, hC₁⟩ := Ideal.Quotient.mk_surjective ((↑u⁻¹ : LinearQuot α f (X i₀)) * c')
    obtain ⟨C₂, hC₂⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π qP - π (zIncl g₁) * Ideal.Quotient.mk _ C₁ = 0; rw [hC₁, hb, sub_self]))
    have hev := congr_arg projZ hC₂; have h1 : projZ qP = 1 := by simp [projZ, qP]
    have h2 : projZ (zIncl g₁) = g₁ := by
      dsimp only [projZ, zIncl]; rw [aeval_rename, hinr, aeval_X_left_apply]
    have h3 : projZ (linearHypersurface α f (X i₀)) = f := by
      simp only [projZ, aeval_linearHypersurface, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Function.const_apply, aeval_X, mul_zero, zero_add, add_zero, hinr, aeval_X_left_apply]
    rw [map_sub, map_mul, map_mul, h1, h2, h3, hfg] at hev
    exact IsUnit.of_mul_eq_one (projZ C₁ + g₂ * projZ C₂) (by linear_combination -hev)
  by_cases hp₁'_deg0 : p₁'.totalDegree = 0
  · exact Or.inl (hunit_of_isUnit hmul (hd₁_eq ▸ (isUnit_of_totalDegree_eq_zero hp₁'_ne
      hp₁'_deg0).map (π.comp (rename Sum.inl)).toRingHom) hc₁
      (hqP_mul.trans (by ring : (-c₁) * c₂ = c₁ * (-c₂))))
  · exact Or.inr (hunit_of_isUnit (mul_comm f₁ f₂ ▸ hmul) (hd₂_eq ▸
      (isUnit_of_totalDegree_eq_zero hp₂'_ne (by omega)).map
        (π.comp (rename Sum.inl)).toRingHom) hc₂ (hqP_mul.trans (mul_comm _ _)))

private noncomputable def tensorQuotientSpanAlgEquiv {K L ι : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (G : MvPolynomial ι K) : (L ⊗[K] (MvPolynomial ι K ⧸ Ideal.span {G})) ≃ₐ[L]
      (MvPolynomial ι L ⧸ Ideal.span {map (algebraMap K L) G}) :=
  (Algebra.TensorProduct.tensorQuotientEquiv L (MvPolynomial ι K) L (Ideal.span {G})).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv K L) (by
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
      exact congr_arg (fun p ↦ Ideal.span {p})
        ((algebraTensorAlgEquiv_tmul K L (1 : L) G).trans (one_smul _ _)).symm))

/-- Geometric quotient irreducibility: under the hypotheses of
`irreducible_of_isPolynomialAlgebra_quotient_linearHypersurface`, `f` remains irreducible over
every field extension `L / K`. -/
theorem irreducible_map_of_isPolynomialAlgebra_quotient_linearHypersurface {K L σ : Type*}
    [Field K] [Field L] [Algebra K L] {i₀ : σ} {d : ℕ} {α : MvPolynomial σ K}
    {f : MvPolynomial (Fin 2) K} (hα_ne : α ≠ 0) (hdvd : X i₀ ∣ α)
    (hQ : Algebra.IsPolynomialAlgebra K d (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {linearHypersurface α f (X i₀)})) :
    Irreducible (_root_.MvPolynomial.map (algebraMap K L) f) := by
  let ψ := algebraMap K L; have hQL : Algebra.IsPolynomialAlgebra L d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) L ⧸
        Ideal.span {map ψ (linearHypersurface α f (X i₀))}) :=
    (hQ.baseChange L).of_algEquiv (tensorQuotientSpanAlgEquiv (linearHypersurface α f (X i₀)))
  rw [map_linearHypersurface, map_X] at hQL
  have hαL_ne : _root_.MvPolynomial.map ψ α ≠ 0 := fun h0 ↦ hα_ne
    (_root_.MvPolynomial.map_injective ψ ψ.injective (h0.trans (map_zero _).symm))
  have hdvdL : X i₀ ∣ _root_.MvPolynomial.map ψ α := by
    rcases hdvd with ⟨Q₀, hQ₀⟩; exact ⟨_root_.MvPolynomial.map ψ Q₀, by rw [hQ₀, map_mul, map_X]⟩
  exact irreducible_of_isPolynomialAlgebra_quotient_linearHypersurface hαL_ne hdvdL hQL
section MonomialHypersurfaceQuotient
private lemma X_dvd_monomialFactorProd {R σ : Type*} [CommSemiring R] [Fintype σ] {i₀ : σ}
    {r : σ → ℕ} (hr : 1 ≤ r i₀) (a : σ → Polynomial R) : X i₀ ∣ monomialFactorProd r a :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))

/-- Unconditional quotient irreducibility for monomial linear hypersurfaces: over a field `K` and
finite `σ`, if `1 ≤ r i₀`, `∀ i, a i ≠ 0`, and `K[X_σ, Y, Z_0, Z_1] ⧸ (G) ≃_K K^{[d]}`, then
`f` is irreducible in `K[Z_0, Z_1]`. -/
theorem irreducible_of_isPolynomialAlgebra_quotient_monomialLinearHypersurface {K σ : Type*}
    [Field K] [Fintype σ] {i₀ : σ} {d : ℕ} {r : σ → ℕ} {a : σ → Polynomial K}
    {f : MvPolynomial (Fin 2) K} (hr : 1 ≤ r i₀) (ha : ∀ i, a i ≠ 0)
    (hQ : Algebra.IsPolynomialAlgebra K d (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) : Irreducible f :=
  irreducible_of_isPolynomialAlgebra_quotient_linearHypersurface
    (monomialFactorProd_ne_zero r ha) (X_dvd_monomialFactorProd hr a) hQ

/-- Geometric quotient irreducibility for monomial linear hypersurfaces: under the hypotheses of
`irreducible_of_isPolynomialAlgebra_quotient_monomialLinearHypersurface`, `f` remains irreducible
over every field extension `L / K`. -/
theorem irreducible_map_of_isPolynomialAlgebra_quotient_monomialLinearHypersurface {K L σ : Type*}
    [Field K] [Field L] [Algebra K L] [Fintype σ] {i₀ : σ} {d : ℕ} {r : σ → ℕ}
    {a : σ → Polynomial K} {f : MvPolynomial (Fin 2) K} (hr : 1 ≤ r i₀) (ha : ∀ i, a i ≠ 0)
    (hQ : Algebra.IsPolynomialAlgebra K d (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    Irreducible (_root_.MvPolynomial.map (algebraMap K L) f) :=
  irreducible_map_of_isPolynomialAlgebra_quotient_linearHypersurface
    (monomialFactorProd_ne_zero r ha) (X_dvd_monomialFactorProd hr a) hQ

/-- Reindexing `R`-algebra equivalence on monomial linear hypersurface quotients along a bijection
`e : σ ≃ τ` between finite index types. -/
@[expose] noncomputable def monomialLinearHypersurfaceQuotientAlgEquiv {R σ τ : Type*} [CommRing R]
    [Fintype σ] [Fintype τ] (e : σ ≃ τ) (r : σ → ℕ) (a : σ → Polynomial R)
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {monomialLinearHypersurface r a f i₀}) ≃ₐ[R]
      (MvPolynomial (τ ⊕ Unit ⊕ Fin 2) R ⧸
        Ideal.span {monomialLinearHypersurface (r ∘ e.symm) (a ∘ e.symm) f (e i₀)}) :=
  Ideal.quotientEquivAlg _ _ (renameEquiv R (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2)))) (by
    let eSum : (σ ⊕ Unit ⊕ Fin 2) ≃ (τ ⊕ Unit ⊕ Fin 2) :=
      Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2))
    have hprod : rename e (monomialFactorProd r a) =
        monomialFactorProd (r ∘ e.symm) (a ∘ e.symm) := by
      rw [monomialFactorProd_def, monomialFactorProd_def, map_prod,
        ← Equiv.prod_comp e.symm fun i ↦ (rename e) (X i ^ r i * Polynomial.aeval (X i) (a i))]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [Function.comp_apply, map_mul, map_pow, rename_X, e.apply_symm_apply]; congr 1
      exact ((Polynomial.aeval_algHom_apply (rename e) _ _).symm.trans (by simp)).trans rfl
    have hG : renameEquiv R eSum (monomialLinearHypersurface r a f i₀) =
        monomialLinearHypersurface (r ∘ e.symm) (a ∘ e.symm) f (e i₀) := by
      simp only [monomialLinearHypersurface_def, linearHypersurface_def, renameEquiv_apply,
        map_add, map_mul, rename_rename, rename_X]
      have h1 : ⇑eSum ∘ Sum.inl = Sum.inl ∘ ⇑e := by ext i; rfl
      have h2 : ⇑eSum ∘ (Sum.inr ∘ Sum.inr) = Sum.inr ∘ Sum.inr := by ext j; rfl
      rw [h1, h2, ← rename_rename, hprod]; rfl
    rw [Ideal.map_span, Set.image_singleton]; exact congr_arg (fun p ↦ Ideal.span {p}) hG.symm)

/-- Definitional characterization of `monomialLinearHypersurfaceQuotientAlgEquiv` on the
canonical quotient homomorphism. -/
theorem monomialLinearHypersurfaceQuotientAlgEquiv_def {R σ τ : Type*} [CommRing R]
    [Fintype σ] [Fintype τ] (e : σ ≃ τ) (r : σ → ℕ) (a : σ → Polynomial R)
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    (monomialLinearHypersurfaceQuotientAlgEquiv e r a f i₀).toAlgHom.comp
        (Ideal.Quotient.mkₐ R (Ideal.span {monomialLinearHypersurface r a f i₀})) =
      (Ideal.Quotient.mkₐ R
          (Ideal.span {monomialLinearHypersurface (r ∘ e.symm) (a ∘ e.symm) f (e i₀)})).comp
        (rename (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2)))) :=
  AlgHom.ext fun _ ↦ rfl

/-- Action of `monomialLinearHypersurfaceQuotientAlgEquiv` on quotient classes. -/
@[simp, grind =] theorem monomialLinearHypersurfaceQuotientAlgEquiv_mk {R σ τ : Type*} [CommRing R]
    [Fintype σ] [Fintype τ] (e : σ ≃ τ) (r : σ → ℕ) (a : σ → Polynomial R)
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) (p : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) :
    monomialLinearHypersurfaceQuotientAlgEquiv e r a f i₀
        (Ideal.Quotient.mk (Ideal.span {monomialLinearHypersurface r a f i₀}) p) =
      Ideal.Quotient.mk
        (Ideal.span {monomialLinearHypersurface (r ∘ e.symm) (a ∘ e.symm) f (e i₀)})
        (rename (Equiv.sumCongr e (Equiv.refl (Unit ⊕ Fin 2))) p) := rfl

/-- Action of `(monomialLinearHypersurfaceQuotientAlgEquiv ...).symm` on quotient classes. -/
@[simp, grind =] theorem monomialLinearHypersurfaceQuotientAlgEquiv_symm_mk {R σ τ : Type*}
    [CommRing R] [Fintype σ] [Fintype τ] (e : σ ≃ τ) (r : σ → ℕ) (a : σ → Polynomial R)
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) (q : MvPolynomial (τ ⊕ Unit ⊕ Fin 2) R) :
    (monomialLinearHypersurfaceQuotientAlgEquiv e r a f i₀).symm
        (Ideal.Quotient.mk
          (Ideal.span {monomialLinearHypersurface (r ∘ e.symm) (a ∘ e.symm) f (e i₀)}) q) =
      Ideal.Quotient.mk (Ideal.span {monomialLinearHypersurface r a f i₀})
        (rename (Equiv.sumCongr e.symm (Equiv.refl (Unit ⊕ Fin 2))) q) := rfl
end MonomialHypersurfaceQuotient
end QuotientIrreducibility

/-! ### 5. Non-degenerate `[Nontrivial]` witnesses -/
section Witnesses
/-- Non-degenerate positive witness for `PaperLib.MvPolynomial.IsLinearizable` on `ℚ[X_0, X_1]`. -/
theorem exists_nontrivial_isLinearizable :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      IsLinearizable f ∧ ¬ IsCoprimeLinearizable f := by
  refine ⟨ℚ, inferInstance, inferInstance, (X 0 ^ 2 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ),
    ⟨AlgEquiv.refl, Polynomial.X ^ 2, Polynomial.X, Polynomial.X_ne_zero, by simp⟩,
    fun hcop ↦ ?_⟩
  exact IsCoprimeLinearizable.not_aeval_eq_zero_and_pderiv_eq_zero hcop (0 : Fin 2 → ℚ)
    ⟨by simp, by simp [pow_two, Derivation.leibniz], by simp [pow_two, Derivation.leibniz]⟩

/-- Non-degenerate negative witness for `PaperLib.MvPolynomial.IsLinearizable` on `ℚ[X_0, X_1]`. -/
theorem exists_nontrivial_not_isLinearizable :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      f ≠ 0 ∧ ¬ IsLinearizable f :=
  ⟨ℚ, inferInstance, inferInstance, (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ),
    fun h0 ↦ by have hev := congr_arg (eval ![1, 0]) h0; norm_num at hev,
    not_isLinearizable_X_zero_sq_add_X_one_sq⟩

/-- Non-degenerate positive witness for `PaperLib.MvPolynomial.IsCoprimeLinearizable` on
`ℤ[X_0, X_1]`. -/
theorem exists_nontrivial_isCoprimeLinearizable :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      IsCoprimeLinearizable f :=
  ⟨ℤ, inferInstance, inferInstance, (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℤ),
    ⟨AlgEquiv.refl, Polynomial.X ^ 2, 1, one_ne_zero, ⟨0, 1, by simp⟩, by simp⟩⟩

/-- Non-degenerate negative witness for `PaperLib.MvPolynomial.IsCoprimeLinearizable` on
`ℤ[X_0, X_1]`. -/
theorem exists_nontrivial_not_isCoprimeLinearizable :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (f : MvPolynomial (Fin 2) R),
      f ≠ 0 ∧ ¬ IsCoprimeLinearizable f :=
  ⟨ℤ, inferInstance, inferInstance, (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) ℤ),
    fun h0 ↦ by have hev := congr_arg (eval ![1, 0]) h0; norm_num at hev,
    not_isCoprimeLinearizable_X_zero_sq_sub_X_one_cube⟩
end Witnesses
end PaperLib.MvPolynomial
