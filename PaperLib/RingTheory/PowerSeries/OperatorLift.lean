module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Operator Lifting and Scalar Reparametrization of Noncommutative Power Series

This module develops two general constructions on univariate formal power series over modules
and possibly noncommutative algebras:

1. **Coefficientwise lifting of linear and bilinear maps**: for any `R`-linear map
   `f : M →ₗ[R] N`, `PowerSeries.liftLinear f : M⟦X⟧ →ₗ[R] N⟦X⟧` applies `f` degreewise, with
   bundled equivalence `PowerSeries.liftLinearEquiv` for `M ≃ₗ[R] N`. For any `R`-bilinear map
   `B : M →ₗ[R] N →ₗ[R] P` over a commutative semiring `R`,
   `PowerSeries.liftBilinear B : M⟦X⟧ →ₗ[R] N⟦X⟧ →ₗ[R] P⟦X⟧` forms the Cauchy-product pairing
   `(liftBilinear B F G)ₙ = ∑_{i+j=n} B Fᵢ Gⱼ`, specializing to power series multiplication
   when `B = LinearMap.mul R A` and satisfying functoriality with respect to `liftLinear` and
   associativity when `B` is associative.
2. **Scalar reparametrization of module-valued and noncommutative algebra power series**: for a
   scalar power series `q : R⟦X⟧` and a module-valued series `F : M⟦X⟧`,
   `PowerSeries.scalarSubst` defines `(scalarSubst q F)ₙ = ∑_{k ≤ n} coeff n (q ^ k) • Fₖ`.
   Because the coefficients of `q` lie in the commutative base `R`, `scalarSubst q` acts on
   formal power series over arbitrary noncommutative `R`-algebras `A` where Mathlib's
   `PowerSeries.subst` requires commutativity of `A`. When `constantCoeff q = 0`,
   `scalarSubst q` is natural with respect to `liftLinear`, `liftBilinear`, and
   `PowerSeries.map`, yields an `R`-algebra endomorphism `PowerSeries.scalarSubstAlgHom`,
   respects composition via `PowerSeries.subst`, preserves and reflects units and inverses, and
   upgrades to an `R`-algebra automorphism `PowerSeries.scalarSubstAlgEquiv` whenever
   `IsUnit (coeff 1 q)` via Mathlib's compositional inverse `PowerSeries.substInvOfIsUnit`.

## Main declarations

* `PowerSeries.moduleCoeff`, `PowerSeries.liftLinear`, `PowerSeries.liftLinearEquiv`,
  `PowerSeries.liftBilinear`.
* `PowerSeries.scalarSubst`, `PowerSeries.scalarSubstLinearMap`, `PowerSeries.scalarSubstAlgHom`,
  `PowerSeries.scalarSubstLinearEquiv`, `PowerSeries.scalarSubstAlgEquiv`.
* `PowerSeries.liftLinear_scalarSubst`, `PowerSeries.liftBilinear_scalarSubst`,
  `PowerSeries.map_scalarSubst`, `PowerSeries.scalarSubst_map_algebraMap`,
  `PowerSeries.scalarSubst_scalarSubst`, `PowerSeries.scalarSubstAlgHom_comp`,
  `PowerSeries.scalarSubst_eq_iff_eq_scalarSubst_substInvOfIsUnit`,
  `PowerSeries.isUnit_scalarSubst_iff`, `PowerSeries.scalarSubst_invOfUnit`,
  `PowerSeries.scalarSubst_ring_inverse`.
* `PowerSeries.exists_noncomm_scalarSubstAlgEquiv_witness`,
  `PowerSeries.scalarSubst_mul_counterexample_of_constantCoeff_ne_zero`,
  `PowerSeries.scalarSubst_X_counterexample_of_constantCoeff_ne_zero`.
-/

@[expose] public section

namespace PowerSeries

/-! ### Module-valued coefficients -/

section ModuleCoeff

variable (R : Type*) [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The `n`-th coefficient of a formal power series with values in an `R`-module `M`, bundled as
an `R`-linear map `M⟦X⟧ →ₗ[R] M`. When `M` is a semiring, this coincides definitionally with
`PowerSeries.coeff n`. -/
noncomputable def moduleCoeff (n : ℕ) : M⟦X⟧ →ₗ[R] M :=
  LinearMap.proj (Finsupp.single () n)

/-- Definitional expansion of `PowerSeries.moduleCoeff`. -/
theorem moduleCoeff_def (n : ℕ) (F : M⟦X⟧) :
    moduleCoeff R n F = F (Finsupp.single () n) := rfl

@[simp, grind =]
theorem moduleCoeff_mk (n : ℕ) (f : ℕ → M) :
    moduleCoeff R n (PowerSeries.mk f) = f n :=
  congr(f $Finsupp.single_eq_same)

/-- Two module-valued formal power series are equal if all their `moduleCoeff` coefficients
agree. -/
theorem ext_moduleCoeff {F G : M⟦X⟧} (h : ∀ n, moduleCoeff R n F = moduleCoeff R n G) :
    F = G :=
  funext fun s ↦ by
    have hsingle : Finsupp.single () (s ()) = s := (Finsupp.unique_single s).symm
    simpa only [moduleCoeff_def, hsingle] using h (s ())

/-- When the coefficient carrier is a semiring, `PowerSeries.moduleCoeff` agrees with
`PowerSeries.coeff`. -/
theorem moduleCoeff_eq_coeff {A : Type*} [Semiring A] [Module R A] (n : ℕ) (F : A⟦X⟧) :
    moduleCoeff R n F = coeff n F := rfl

end ModuleCoeff

/-! ### Coefficientwise lifting of linear maps -/

section LiftLinear

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Coefficientwise lifting of an `R`-linear map `f : M →ₗ[R] N` to an `R`-linear map
`M⟦X⟧ →ₗ[R] N⟦X⟧`. -/
def liftLinear (f : M →ₗ[R] N) : M⟦X⟧ →ₗ[R] N⟦X⟧ where
  toFun F s := f (F s)
  map_add' F G := funext fun s ↦ map_add f (F s) (G s)
  map_smul' r F := funext fun s ↦ map_smul f r (F s)

/-- Definitional coefficient formula for `PowerSeries.liftLinear`. -/
theorem liftLinear_def (f : M →ₗ[R] N) (F : M⟦X⟧) :
    liftLinear f F = PowerSeries.mk fun n ↦ f (moduleCoeff R n F) :=
  ext_moduleCoeff R fun n ↦ by rw [moduleCoeff_mk]; rfl

@[simp, grind =]
theorem moduleCoeff_liftLinear (f : M →ₗ[R] N) (n : ℕ) (F : M⟦X⟧) :
    moduleCoeff R n (liftLinear f F) = f (moduleCoeff R n F) := rfl

/-- Lifting the identity linear map yields the identity on `M⟦X⟧`. -/
@[simp]
theorem liftLinear_id : liftLinear (LinearMap.id (R := R) (M := M)) = LinearMap.id :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `PowerSeries.liftLinear` preserves composition of linear maps. -/
theorem liftLinear_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    liftLinear (g.comp f) = (liftLinear g).comp (liftLinear f) :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

theorem liftLinear_comp_apply (g : N →ₗ[R] P) (f : M →ₗ[R] N) (F : M⟦X⟧) :
    liftLinear (g.comp f) F = liftLinear g (liftLinear f F) := rfl

@[simp]
theorem liftLinear_zero : liftLinear (0 : M →ₗ[R] N) = 0 :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `PowerSeries.liftLinear` is additive in the linear map. -/
theorem liftLinear_add (f g : M →ₗ[R] N) :
    liftLinear (f + g) = liftLinear f + liftLinear g :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `PowerSeries.liftLinear f` commutes with scalar multiplication by `r : R`. -/
theorem liftLinear_map_smul (f : M →ₗ[R] N) (r : R) (F : M⟦X⟧) :
    liftLinear f (r • F) = r • liftLinear f F :=
  map_smul (liftLinear f) r F

/-- If `f` is injective, then `PowerSeries.liftLinear f` is injective. -/
theorem liftLinear_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (liftLinear f) := fun _ _ h ↦
  ext_moduleCoeff R fun n ↦ hf <| congrArg (moduleCoeff R n) h

/-- If `f` is surjective, then `PowerSeries.liftLinear f` is surjective. -/
theorem liftLinear_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (liftLinear f) := fun G ↦ by
  choose g hg using fun n ↦ hf (moduleCoeff R n G)
  exact ⟨PowerSeries.mk g, ext_moduleCoeff R fun n ↦ by simp [hg]⟩

/-- Coefficientwise lifting of an `R`-linear equivalence `e : M ≃ₗ[R] N` to an `R`-linear
equivalence `M⟦X⟧ ≃ₗ[R] N⟦X⟧`. -/
def liftLinearEquiv (e : M ≃ₗ[R] N) : M⟦X⟧ ≃ₗ[R] N⟦X⟧ where
  toLinearMap := liftLinear e.toLinearMap
  invFun := liftLinear e.symm.toLinearMap
  left_inv _ := ext_moduleCoeff R fun _ ↦ by simp
  right_inv _ := ext_moduleCoeff R fun _ ↦ by simp

@[simp]
theorem liftLinearEquiv_toLinearMap (e : M ≃ₗ[R] N) :
    (liftLinearEquiv e).toLinearMap = liftLinear e.toLinearMap := rfl

@[simp]
theorem liftLinearEquiv_apply (e : M ≃ₗ[R] N) (F : M⟦X⟧) :
    liftLinearEquiv e F = liftLinear e.toLinearMap F := rfl

@[simp]
theorem liftLinearEquiv_symm (e : M ≃ₗ[R] N) :
    (liftLinearEquiv e).symm = liftLinearEquiv e.symm := rfl

@[simp]
theorem liftLinearEquiv_refl :
    liftLinearEquiv (LinearEquiv.refl R M) = LinearEquiv.refl R M⟦X⟧ :=
  LinearEquiv.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `PowerSeries.liftLinearEquiv` respects composition of linear equivalences. -/
theorem liftLinearEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    liftLinearEquiv (e₁.trans e₂) = (liftLinearEquiv e₁).trans (liftLinearEquiv e₂) :=
  LinearEquiv.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

end LiftLinear

section LiftLinearSemiring

variable {R A B : Type*} [Semiring R] [Semiring A] [Module R A] [Semiring B] [Module R B]

@[simp, grind =]
theorem coeff_liftLinear (f : A →ₗ[R] B) (n : ℕ) (F : A⟦X⟧) :
    coeff n (liftLinear f F) = f (coeff n F) := rfl

@[simp]
theorem constantCoeff_liftLinear (f : A →ₗ[R] B) (F : A⟦X⟧) :
    constantCoeff (liftLinear f F) = f (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  exact coeff_liftLinear f 0 F

@[simp]
theorem liftLinear_monomial (f : A →ₗ[R] B) (n : ℕ) (a : A) :
    liftLinear f (monomial n a) = monomial n (f a) := by
  ext m
  simp only [coeff_liftLinear, coeff_monomial]
  split_ifs <;> simp

/-- Lifting an `R`-linear map sends constant power series `C a` to `C (f a)`. -/
@[simp]
theorem liftLinear_C (f : A →ₗ[R] B) (a : A) : liftLinear f (C a) = C (f a) := by
  rw [← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply, liftLinear_monomial]

end LiftLinearSemiring

section LiftLinearComm

variable {R M N A B : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- `PowerSeries.liftLinear` is `R`-homogeneous in the linear map over a commutative semiring. -/
theorem liftLinear_smul (r : R) (f : M →ₗ[R] N) :
    liftLinear (r • f) = r • liftLinear f :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- For an `R`-algebra homomorphism `φ : A →ₐ[R] B`, lifting its underlying linear map agrees
with `PowerSeries.map φ.toRingHom`. -/
theorem liftLinear_algHom_toLinearMap (φ : A →ₐ[R] B) (F : A⟦X⟧) :
    liftLinear φ.toLinearMap F = PowerSeries.map φ.toRingHom F := by
  ext n; simp

end LiftLinearComm

/-! ### Cauchy-product lifting of bilinear maps -/

section LiftBilinear

variable {R M N P Q S T : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T]

/-- Cauchy-product lifting of an `R`-bilinear map `B : M →ₗ[R] N →ₗ[R] P` to
`M⟦X⟧ →ₗ[R] N⟦X⟧ →ₗ[R] P⟦X⟧`, given in degree `n` by
`∑ p ∈ Finset.antidiagonal n, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G)`. -/
noncomputable def liftBilinear (B : M →ₗ[R] N →ₗ[R] P) :
    M⟦X⟧ →ₗ[R] N⟦X⟧ →ₗ[R] P⟦X⟧ :=
  LinearMap.mk₂ R
    (fun F G ↦ PowerSeries.mk fun n ↦
      ∑ p ∈ Finset.antidiagonal n, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G))
    (fun _ _ _ ↦ ext_moduleCoeff R fun _ ↦ by
      simp only [moduleCoeff_mk, map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun _ _ _ ↦ ext_moduleCoeff R fun _ ↦ by
      simp only [moduleCoeff_mk, map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun _ _ _ ↦ ext_moduleCoeff R fun _ ↦ by
      simp only [moduleCoeff_mk, map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ ext_moduleCoeff R fun _ ↦ by
      simp only [moduleCoeff_mk, map_smul, Finset.smul_sum])

/-- Definitional Cauchy-product formula for `PowerSeries.liftBilinear`. -/
theorem liftBilinear_def (B : M →ₗ[R] N →ₗ[R] P) (F : M⟦X⟧) (G : N⟦X⟧) :
    liftBilinear B F G = PowerSeries.mk fun n ↦
      ∑ p ∈ Finset.antidiagonal n, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) := rfl

@[simp, grind =]
theorem moduleCoeff_liftBilinear (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ)
    (F : M⟦X⟧) (G : N⟦X⟧) :
    moduleCoeff R n (liftBilinear B F G) =
      ∑ p ∈ Finset.antidiagonal n, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) := by
  rw [liftBilinear_def, moduleCoeff_mk]

/-- Flipping the arguments of a bilinear map corresponds to swapping the inputs of
`PowerSeries.liftBilinear`. -/
theorem liftBilinear_flip (B : M →ₗ[R] N →ₗ[R] P) (F : M⟦X⟧) (G : N⟦X⟧) :
    liftBilinear B.flip G F = liftBilinear B F G := by
  refine ext_moduleCoeff R fun n ↦ ?_
  simp only [moduleCoeff_liftBilinear, LinearMap.flip_apply]
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)

/-- Naturality of `PowerSeries.liftBilinear` under precomposition on the left. -/
theorem liftBilinear_comp_left (B : M →ₗ[R] N →ₗ[R] P) (f : Q →ₗ[R] M)
    (F : Q⟦X⟧) (G : N⟦X⟧) :
    liftBilinear (B.comp f) F G = liftBilinear B (liftLinear f F) G :=
  ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftBilinear, LinearMap.comp_apply, moduleCoeff_liftLinear]

/-- Naturality of `PowerSeries.liftBilinear` under precomposition on the right. -/
theorem liftBilinear_comp_right (B : M →ₗ[R] N →ₗ[R] P) (g : Q →ₗ[R] N)
    (F : M⟦X⟧) (G : Q⟦X⟧) :
    liftBilinear (B.compl₂ g) F G = liftBilinear B F (liftLinear g G) :=
  ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftBilinear, LinearMap.compl₂_apply, moduleCoeff_liftLinear]

/-- Naturality of `PowerSeries.liftBilinear` under postcomposition by a linear map. -/
theorem liftLinear_liftBilinear (h : P →ₗ[R] Q) (B : M →ₗ[R] N →ₗ[R] P)
    (F : M⟦X⟧) (G : N⟦X⟧) :
    liftLinear h (liftBilinear B F G) = liftBilinear (B.compr₂ h) F G :=
  ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftLinear, moduleCoeff_liftBilinear, map_sum, LinearMap.compr₂_apply]

/-- Heterogeneous associativity of `PowerSeries.liftBilinear`: any pointwise associative identity
`B₂ (B₁ m n) q = B₄ m (B₃ n q)` lifts to the Cauchy products on formal power series. -/
theorem liftBilinear_assoc_of_assoc
    (B₁ : M →ₗ[R] N →ₗ[R] P) (B₂ : P →ₗ[R] Q →ₗ[R] T)
    (B₃ : N →ₗ[R] Q →ₗ[R] S) (B₄ : M →ₗ[R] S →ₗ[R] T)
    (hassoc : ∀ m n q, B₂ (B₁ m n) q = B₄ m (B₃ n q))
    (F : M⟦X⟧) (G : N⟦X⟧) (H : Q⟦X⟧) :
    liftBilinear B₂ (liftBilinear B₁ F G) H = liftBilinear B₄ F (liftBilinear B₃ G H) := by
  refine ext_moduleCoeff R fun n ↦ ?_
  simp only [moduleCoeff_liftBilinear, map_sum, LinearMap.sum_apply]
  trans ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
      B₄ (moduleCoeff R b.1 F) (B₃ (moduleCoeff R b.2 G) (moduleCoeff R a.2 H))
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hassoc _ _ _
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun y ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      exact Sigma.ext (Prod.ext hx.2 rfl) (heq_of_eq rfl)
    · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      exact Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)

/-- If an `R`-bilinear multiplication `B : M →ₗ[R] M →ₗ[R] M` is associative, then so is its
Cauchy-product lift `PowerSeries.liftBilinear B`. -/
theorem liftBilinear_assoc (B : M →ₗ[R] M →ₗ[R] M)
    (hassoc : ∀ x y z, B (B x y) z = B x (B y z)) (F G H : M⟦X⟧) :
    liftBilinear B (liftBilinear B F G) H = liftBilinear B F (liftBilinear B G H) :=
  liftBilinear_assoc_of_assoc B B B B hassoc F G H

end LiftBilinear

section LiftBilinearSemiring

variable {R A B C' M N P : Type*} [CommSemiring R]
  [Semiring A] [Module R A] [Semiring B] [Module R B] [Semiring C'] [Module R C']
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Pairing a constant power series on the left with `PowerSeries.liftBilinear` reduces to
coefficientwise application via `PowerSeries.liftLinear`. -/
@[simp]
theorem liftBilinear_C_left (f : A →ₗ[R] N →ₗ[R] P) (a : A) (G : N⟦X⟧) :
    liftBilinear f (C a) G = liftLinear (f a) G := by
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [moduleCoeff_liftBilinear, moduleCoeff_liftLinear, Finset.sum_eq_single (0, n)]
  · simp [moduleCoeff_eq_coeff]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
    simp [moduleCoeff_eq_coeff, coeff_C_of_ne_zero hi]
  · simp [Finset.mem_antidiagonal]

/-- Pairing a constant power series on the right with `PowerSeries.liftBilinear` reduces to
coefficientwise application of the flipped linear map. -/
@[simp]
theorem liftBilinear_C_right (f : M →ₗ[R] A →ₗ[R] P) (F : M⟦X⟧) (a : A) :
    liftBilinear f F (C a) = liftLinear (f.flip a) F := by
  rw [← liftBilinear_flip, liftBilinear_C_left]

@[simp, grind =]
theorem coeff_liftBilinear (f : A →ₗ[R] B →ₗ[R] C') (n : ℕ)
    (F : A⟦X⟧) (G : B⟦X⟧) :
    coeff n (liftBilinear f F G) =
      ∑ p ∈ Finset.antidiagonal n, f (coeff p.1 F) (coeff p.2 G) :=
  moduleCoeff_liftBilinear f n F G

@[simp]
theorem constantCoeff_liftBilinear (f : A →ₗ[R] B →ₗ[R] C') (F : A⟦X⟧) (G : B⟦X⟧) :
    constantCoeff (liftBilinear f F G) = f (constantCoeff F) (constantCoeff G) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftBilinear]; simp

/-- Pairing two constant series under `PowerSeries.liftBilinear` yields a constant series. -/
theorem liftBilinear_C_C (f : A →ₗ[R] B →ₗ[R] C') (a : A) (b : B) :
    liftBilinear f (C a) (C b) = C (f a b) := by
  rw [liftBilinear_C_left, liftLinear_C]

/-- For an `R`-algebra `A`, lifting the algebra multiplication `LinearMap.mul R A` reproduces
power series multiplication on `A⟦X⟧`. -/
@[simp]
theorem liftBilinear_mul {D : Type*} [Semiring D] [Algebra R D] (F G : D⟦X⟧) :
    liftBilinear (LinearMap.mul R D) F G = F * G := by
  ext n; simp [coeff_mul]

end LiftBilinearSemiring

/-! ### Scalar reparametrization of module-valued and noncommutative power series -/

section ScalarSubstBasic

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {q : R⟦X⟧}
    (hq : constantCoeff q = 0) {n k : ℕ} (h : n < k) :
    coeff n (q ^ k) = 0 :=
  coeff_of_lt_order n <|
    (Nat.cast_lt.mpr h).trans_le (le_order_pow_of_constantCoeff_eq_zero k hq)

variable {R M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Scalar reparametrization of a formal power series `F : M⟦X⟧` by a scalar series
`q : R⟦X⟧`, defined in degree `n` by
`∑ k ∈ Finset.range (n + 1), coeff n (q ^ k) • moduleCoeff R k F`. When `constantCoeff q = 0`,
this represents the formal substitution `F(q(X))` over arbitrary `R`-modules and noncommutative
`R`-algebras. -/
noncomputable def scalarSubst (q : R⟦X⟧) (F : M⟦X⟧) : M⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), coeff n (q ^ k) • moduleCoeff R k F

/-- Definitional coefficient formula for `PowerSeries.scalarSubst`. -/
theorem scalarSubst_def (q : R⟦X⟧) (F : M⟦X⟧) :
    scalarSubst q F = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), coeff n (q ^ k) • moduleCoeff R k F := rfl

@[simp, grind =]
theorem moduleCoeff_scalarSubst (q : R⟦X⟧) (F : M⟦X⟧) (n : ℕ) :
    moduleCoeff R n (scalarSubst q F) =
      ∑ k ∈ Finset.range (n + 1), coeff n (q ^ k) • moduleCoeff R k F :=
  moduleCoeff_mk R n _

/-- The degree-`0` coefficient of `PowerSeries.scalarSubst q F` equals that of `F`. -/
theorem moduleCoeff_zero_scalarSubst (q : R⟦X⟧) (F : M⟦X⟧) :
    moduleCoeff R 0 (scalarSubst q F) = moduleCoeff R 0 F := by simp

/-- Scalar reparametrization preserves the zero power series. -/
@[simp]
theorem scalarSubst_zero (q : R⟦X⟧) : scalarSubst q (0 : M⟦X⟧) = 0 :=
  ext_moduleCoeff R fun _ ↦ by simp

/-- Scalar reparametrization is additive in the outer power series. -/
theorem scalarSubst_add (q : R⟦X⟧) (F G : M⟦X⟧) :
    scalarSubst q (F + G) = scalarSubst q F + scalarSubst q G :=
  ext_moduleCoeff R fun _ ↦ by simp [smul_add, Finset.sum_add_distrib]

/-- Scalar reparametrization by the indeterminate `X` is the identity. -/
@[simp]
theorem scalarSubst_X_id (F : M⟦X⟧) : scalarSubst (X : R⟦X⟧) F = F := by
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [moduleCoeff_scalarSubst, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; simp [coeff_X_pow, Ne.symm hkn]
  · simp

/-- Naturality of `PowerSeries.scalarSubst` with respect to coefficientwise linear maps
`PowerSeries.liftLinear`. Holds unconditionally without assuming `constantCoeff q = 0`. -/
theorem liftLinear_scalarSubst (L : M →ₗ[R] N) (q : R⟦X⟧) (F : M⟦X⟧) :
    liftLinear L (scalarSubst q F) = scalarSubst q (liftLinear L F) :=
  ext_moduleCoeff R fun _ ↦ by simp [map_sum, map_smul]

end ScalarSubstBasic

section ScalarSubstGroup

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

theorem scalarSubst_neg (q : R⟦X⟧) (F : M⟦X⟧) : scalarSubst q (-F) = -scalarSubst q F :=
  ext_moduleCoeff R fun _ ↦ by simp

theorem scalarSubst_sub (q : R⟦X⟧) (F G : M⟦X⟧) :
    scalarSubst q (F - G) = scalarSubst q F - scalarSubst q G :=
  ext_moduleCoeff R fun _ ↦ by simp [smul_sub, Finset.sum_sub_distrib]

end ScalarSubstGroup

section ScalarSubstCommSemiring

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Scalar reparametrization commutes with scalar multiplication over a commutative semiring. -/
theorem scalarSubst_smul (q : R⟦X⟧) (r : R) (F : M⟦X⟧) :
    scalarSubst q (r • F) = r • scalarSubst q F :=
  ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_scalarSubst, map_smul, smul_comm _ r, Finset.smul_sum]

/-- Scalar reparametrization by `q : R⟦X⟧`, bundled as an `R`-linear endomorphism of `M⟦X⟧`. -/
noncomputable def scalarSubstLinearMap (q : R⟦X⟧) : M⟦X⟧ →ₗ[R] M⟦X⟧ where
  toFun := scalarSubst q
  map_add' := scalarSubst_add q
  map_smul' := scalarSubst_smul q

@[simp]
theorem scalarSubstLinearMap_apply (q : R⟦X⟧) (F : M⟦X⟧) :
    scalarSubstLinearMap q F = scalarSubst q F := rfl

@[simp]
theorem scalarSubstLinearMap_X :
    scalarSubstLinearMap (X : R⟦X⟧) (M := M) = LinearMap.id :=
  LinearMap.ext scalarSubst_X_id

/-- Naturality of `PowerSeries.scalarSubst` with respect to any lifted `R`-bilinear pairing
`PowerSeries.liftBilinear B`, assuming `constantCoeff q = 0`. -/
theorem liftBilinear_scalarSubst (B : M →ₗ[R] N →ₗ[R] P) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (F : M⟦X⟧) (G : N⟦X⟧) :
    liftBilinear B (scalarSubst q F) (scalarSubst q G) =
      scalarSubst q (liftBilinear B F G) := by
  refine ext_moduleCoeff R fun n ↦ ?_
  simp only [moduleCoeff_liftBilinear, moduleCoeff_scalarSubst, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_smul, Finset.smul_sum]
  have hrhs :
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m,
          coeff n (q ^ m) • B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) =
        ∑ r ∈ Finset.antidiagonal n, ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.antidiagonal m,
            (coeff r.1 (q ^ p.1) * coeff r.2 (q ^ p.2)) •
              B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, pow_add, coeff_mul, Finset.sum_smul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_antidiagonal] at hr
  let T : ℕ × ℕ → P := fun p ↦
    (coeff r.1 (q ^ p.1) * coeff r.2 (q ^ p.2)) • B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G)
  have hT_zero : ∀ p : ℕ × ℕ, r.1 < p.1 ∨ r.2 < p.2 → T p = 0 := by
    rintro ⟨k, l⟩ (h | h)
    · simp only [T, coeff_pow_eq_zero_of_lt hq (n := r.1) (k := k) h, zero_mul, zero_smul]
    · simp only [T, coeff_pow_eq_zero_of_lt hq (n := r.2) (k := l) h, mul_zero, zero_smul]
  have hlhs_swap :
      ∑ l ∈ Finset.range (r.2 + 1), ∑ k ∈ Finset.range (r.1 + 1),
          (coeff r.2 (q ^ l) * coeff r.1 (q ^ k)) • B (moduleCoeff R k F) (moduleCoeff R l G) =
        ∑ p ∈ Finset.range (r.1 + 1) ×ˢ Finset.range (r.2 + 1), T p := by
    rw [Finset.sum_comm, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [T, mul_comm]
  have h1 :
      ∑ p ∈ Finset.range (r.1 + 1) ×ˢ Finset.range (r.2 + 1), T p =
        ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), T p := by
    refine Finset.sum_subset ?_ ?_
    · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    · intro p _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      exact hT_zero p (by omega)
  have h2 :
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m, T p =
        ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), T p := by
    let S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 ≤ n)
    trans ∑ p ∈ S, T p
    · rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun x ↦ x.2) (fun p ↦ ⟨p.1 + p.2, p⟩)
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨m, ⟨k, l⟩⟩ hx
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
          Finset.mem_filter, Finset.mem_product] at hx ⊢
        omega
      · rintro ⟨k, l⟩ hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
        exact ⟨by omega, trivial⟩
      · rintro ⟨m, ⟨k, l⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        exact Sigma.ext hx.2 (heq_of_eq rfl)
      · intro _ _; rfl
    · refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      simp only [S, Finset.mem_filter, hp, true_and, not_le] at hnot
      exact hT_zero p (by omega)
  exact hlhs_swap.trans (h1.trans h2.symm)

end ScalarSubstCommSemiring

section ScalarSubstSemiring

variable {R A : Type*} [Semiring R] [Semiring A] [Module R A]

@[simp, grind =]
theorem coeff_scalarSubst (q : R⟦X⟧) (F : A⟦X⟧) (n : ℕ) :
    coeff n (scalarSubst q F) =
      ∑ k ∈ Finset.range (n + 1), coeff n (q ^ k) • coeff k F :=
  moduleCoeff_scalarSubst q F n

@[simp]
theorem constantCoeff_scalarSubst (q : R⟦X⟧) (F : A⟦X⟧) :
    constantCoeff (scalarSubst q F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  simp

/-- Scalar reparametrization fixes constant power series `C a`. -/
@[simp]
theorem scalarSubst_C (q : R⟦X⟧) (a : A) : scalarSubst q (C a) = C a := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_scalarSubst, coeff_succ_C]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp

/-- Scalar reparametrization fixes `1 : A⟦X⟧`. -/
@[simp]
theorem scalarSubst_one (q : R⟦X⟧) : scalarSubst q (1 : A⟦X⟧) = 1 := by
  simpa only [map_one] using scalarSubst_C q (1 : A)

/-- Scalar reparametrization preserves and reflects two-sided units in `B⟦X⟧`, because it
preserves the constant coefficient. -/
theorem isUnit_scalarSubst_iff {B : Type*} [Ring B] [Module R B] (q : R⟦X⟧) (F : B⟦X⟧) :
    IsUnit (scalarSubst q F) ↔ IsUnit F := by
  rw [isUnit_iff_constantCoeff, constantCoeff_scalarSubst, ← isUnit_iff_constantCoeff]

end ScalarSubstSemiring

section ScalarSubstAlgebra

variable {R A B : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Reparametrizing the indeterminate `X` by a scalar series `q` with zero constant term yields
the image of `q` in `A⟦X⟧`. -/
theorem scalarSubst_X {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    scalarSubst q (X : A⟦X⟧) = PowerSeries.map (algebraMap R A) q := by
  ext n
  cases n with
  | zero => simp [hq]
  | succ m =>
    rw [coeff_scalarSubst, coeff_map, Finset.sum_eq_single 1]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro k _ hk1; simp [coeff_X, hk1]
    · simp

/-- Scalar reparametrization by a series `q` with zero constant term is multiplicative on
`A⟦X⟧`, even when the `R`-algebra `A` is noncommutative. -/
theorem scalarSubst_mul {q : R⟦X⟧} (hq : constantCoeff q = 0) (F G : A⟦X⟧) :
    scalarSubst q (F * G) = scalarSubst q F * scalarSubst q G := by
  rw [← liftBilinear_mul (R := R), ← liftBilinear_scalarSubst _ hq, liftBilinear_mul]

/-- Scalar reparametrization by `q : R⟦X⟧` with `constantCoeff q = 0`, bundled as an `R`-algebra
endomorphism of `A⟦X⟧` for an arbitrary (possibly noncommutative) `R`-algebra `A`. -/
noncomputable def scalarSubstAlgHom (q : R⟦X⟧) (hq : constantCoeff q = 0) :
    A⟦X⟧ →ₐ[R] A⟦X⟧ where
  toFun := scalarSubst q
  map_one' := scalarSubst_one q
  map_mul' := scalarSubst_mul hq
  map_zero' := scalarSubst_zero q
  map_add' := scalarSubst_add q
  commutes' r := by rw [PowerSeries.algebraMap_apply, scalarSubst_C]

@[simp]
theorem scalarSubstAlgHom_apply (q : R⟦X⟧) (hq : constantCoeff q = 0) (F : A⟦X⟧) :
    scalarSubstAlgHom q hq F = scalarSubst q F := rfl

@[simp]
theorem scalarSubstAlgHom_toLinearMap (q : R⟦X⟧) (hq : constantCoeff q = 0) :
    (scalarSubstAlgHom (A := A) q hq).toLinearMap = scalarSubstLinearMap q := rfl

/-- Scalar reparametrization by a series with zero constant term preserves powers. -/
theorem scalarSubst_pow {q : R⟦X⟧} (hq : constantCoeff q = 0) (F : A⟦X⟧) (k : ℕ) :
    scalarSubst q (F ^ k) = (scalarSubst q F) ^ k :=
  map_pow (scalarSubstAlgHom q hq) F k

theorem scalarSubstAlgHom_X (q : R⟦X⟧) (hq : constantCoeff q = 0) :
    scalarSubstAlgHom q hq (X : A⟦X⟧) = PowerSeries.map (algebraMap R A) q :=
  scalarSubst_X hq

@[simp]
theorem scalarSubstAlgHom_X_id :
    scalarSubstAlgHom (A := A) (X : R⟦X⟧) constantCoeff_X = AlgHom.id R A⟦X⟧ :=
  AlgHom.ext scalarSubst_X_id

/-- Coefficientwise application of an `R`-algebra homomorphism commutes with `scalarSubst`. -/
theorem map_scalarSubst (φ : A →ₐ[R] B) (q : R⟦X⟧) (F : A⟦X⟧) :
    PowerSeries.map φ.toRingHom (scalarSubst q F) =
      scalarSubst q (PowerSeries.map φ.toRingHom F) := by
  simpa only [liftLinear_algHom_toLinearMap] using liftLinear_scalarSubst φ.toLinearMap q F

/-- Scalar reparametrization commutes with `PowerSeries.invOfUnit` over any `R`-algebra ring. -/
theorem scalarSubst_invOfUnit {C' : Type*} [Ring C'] [Algebra R C'] {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (F : C'⟦X⟧) (u : C'ˣ) (hF : constantCoeff F = u) :
    scalarSubst q (invOfUnit F u) = invOfUnit (scalarSubst q F) u := by
  have hqF : constantCoeff (scalarSubst q F) = u := by rw [constantCoeff_scalarSubst, hF]
  have hmul : scalarSubst q F * scalarSubst q (invOfUnit F u) = 1 := by
    rw [← scalarSubst_mul hq, mul_invOfUnit F u hF, scalarSubst_one]
  calc
    scalarSubst q (invOfUnit F u)
        = invOfUnit (scalarSubst q F) u * (scalarSubst q F * scalarSubst q (invOfUnit F u)) := by
          rw [← mul_assoc, invOfUnit_mul _ u hqF, one_mul]
    _ = invOfUnit (scalarSubst q F) u := by rw [hmul, mul_one]

/-- Scalar reparametrization commutes with the totalized ring inverse `Ring.inverse`. -/
theorem scalarSubst_ring_inverse {C' : Type*} [Ring C'] [Algebra R C'] {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (F : C'⟦X⟧) :
    scalarSubst q (Ring.inverse F) = Ring.inverse (scalarSubst q F) := by
  by_cases hF : IsUnit F
  · obtain ⟨u, rfl⟩ := hF
    rw [Ring.inverse_unit]
    obtain ⟨v, hv⟩ := (isUnit_scalarSubst_iff q (u : C'⟦X⟧)).mpr u.isUnit
    rw [← hv, Ring.inverse_unit]
    have hmul : (v : C'⟦X⟧) * scalarSubst q (↑u⁻¹ : C'⟦X⟧) = 1 := by
      rw [hv, ← scalarSubst_mul hq, Units.mul_inv, scalarSubst_one]
    calc
      scalarSubst q (↑u⁻¹ : C'⟦X⟧)
          = (↑v⁻¹ : C'⟦X⟧) * ((v : C'⟦X⟧) * scalarSubst q (↑u⁻¹ : C'⟦X⟧)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑v⁻¹ : C'⟦X⟧) := by rw [hmul, mul_one]
  · have hqF : ¬ IsUnit (scalarSubst q F) := by rwa [isUnit_scalarSubst_iff]
    rw [Ring.inverse_non_unit F hF, Ring.inverse_non_unit _ hqF, scalarSubst_zero]

end ScalarSubstAlgebra

/-! ### Composition and invertible scalar reparametrizations -/

section ScalarSubstComposition

variable {R M A : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [Semiring A] [Algebra R A]

/-- On the base commutative ring `R`, `PowerSeries.scalarSubst` coincides with Mathlib's
`PowerSeries.subst` whenever `constantCoeff q = 0`. -/
theorem scalarSubst_eq_subst {q : R⟦X⟧} (hq : constantCoeff q = 0) (f : R⟦X⟧) :
    scalarSubst q f = f.subst q := by
  ext n
  rw [coeff_scalarSubst, coeff_subst_eq_sum_range f hq n]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Scalar reparametrization on embedded scalar series `PowerSeries.map (algebraMap R A) f`
recovers Mathlib's scalar substitution `f.subst q`. -/
theorem scalarSubst_map_algebraMap {q : R⟦X⟧} (hq : constantCoeff q = 0) (f : R⟦X⟧) :
    scalarSubst q (PowerSeries.map (algebraMap R A) f) =
      PowerSeries.map (algebraMap R A) (f.subst q) := by
  ext n
  rw [coeff_scalarSubst, coeff_map, coeff_subst_eq_sum_range f hq n, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [coeff_map, Algebra.smul_def, ← map_mul, smul_eq_mul, mul_comm]

/-- Composition law for `PowerSeries.scalarSubst` on any `R`-module `M`: reparametrizing by `q`
and then by `p` agrees with reparametrizing by `q.subst p`. -/
theorem scalarSubst_scalarSubst {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) (F : M⟦X⟧) :
    scalarSubst p (scalarSubst q F) = scalarSubst (q.subst p) F := by
  refine ext_moduleCoeff R fun n ↦ ?_
  simp only [moduleCoeff_scalarSubst, Finset.smul_sum, smul_smul]
  have h1 :
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
          (coeff n (p ^ j) * coeff j (q ^ k)) • moduleCoeff R k F =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (coeff n (p ^ j) * coeff j (q ^ k)) • moduleCoeff R k F := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [coeff_pow_eq_zero_of_lt hq (by omega), mul_zero, zero_smul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [← subst_pow (.of_constantCoeff_zero' hp) q k, coeff_subst_eq_sum_range (q ^ k) hp n]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Composition of `PowerSeries.scalarSubstLinearMap`. -/
theorem scalarSubstLinearMap_comp {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) :
    (scalarSubstLinearMap (M := M) p).comp (scalarSubstLinearMap q) =
      scalarSubstLinearMap (q.subst p) :=
  LinearMap.ext (scalarSubst_scalarSubst hp hq)

/-- Composition of `PowerSeries.scalarSubstAlgHom`. -/
theorem scalarSubstAlgHom_comp {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) :
    (scalarSubstAlgHom (A := A) p hp).comp (scalarSubstAlgHom q hq) =
      scalarSubstAlgHom (q.subst p) (constantCoeff_subst_eq_zero hp q hq) :=
  AlgHom.ext (scalarSubst_scalarSubst hp hq)

/-- Invertible scalar reparametrization of module-valued power series `M⟦X⟧ ≃ₗ[R] M⟦X⟧`,
with explicit inverse given by `PowerSeries.substInvOfIsUnit`. -/
noncomputable def scalarSubstLinearEquiv (q : R⟦X⟧) (hq0 : constantCoeff q = 0)
    (hq1 : IsUnit (coeff 1 q)) : M⟦X⟧ ≃ₗ[R] M⟦X⟧ where
  toLinearMap := scalarSubstLinearMap q
  invFun := scalarSubst (q.substInvOfIsUnit hq1)
  left_inv F := by
    change scalarSubst (q.substInvOfIsUnit hq1) (scalarSubst q F) = F
    rw [scalarSubst_scalarSubst (constantCoeff_substInvOfIsUnit q hq1) hq0,
      subst_substInvOfIsUnit_right q hq0 hq1, scalarSubst_X_id]
  right_inv G := by
    change scalarSubst q (scalarSubst (q.substInvOfIsUnit hq1) G) = G
    rw [scalarSubst_scalarSubst hq0 (constantCoeff_substInvOfIsUnit q hq1),
      subst_substInvOfIsUnit_left q hq0 hq1, scalarSubst_X_id]

@[simp]
theorem scalarSubstLinearEquiv_apply (q : R⟦X⟧) (hq0 : constantCoeff q = 0)
    (hq1 : IsUnit (coeff 1 q)) (F : M⟦X⟧) :
    scalarSubstLinearEquiv q hq0 hq1 F = scalarSubst q F := rfl

@[simp]
theorem scalarSubstLinearEquiv_symm_apply (q : R⟦X⟧) (hq0 : constantCoeff q = 0)
    (hq1 : IsUnit (coeff 1 q)) (G : M⟦X⟧) :
    (scalarSubstLinearEquiv q hq0 hq1).symm G = scalarSubst (q.substInvOfIsUnit hq1) G := rfl

/-- Invertible scalar reparametrization of possibly noncommutative algebra power series
`A⟦X⟧ ≃ₐ[R] A⟦X⟧`, with explicit inverse given by `PowerSeries.substInvOfIsUnit`. -/
noncomputable def scalarSubstAlgEquiv (q : R⟦X⟧) (hq0 : constantCoeff q = 0)
    (hq1 : IsUnit (coeff 1 q)) : A⟦X⟧ ≃ₐ[R] A⟦X⟧ :=
  { scalarSubstAlgHom q hq0 with
    invFun := scalarSubst (q.substInvOfIsUnit hq1)
    left_inv := fun F ↦ by
      change scalarSubst (q.substInvOfIsUnit hq1) (scalarSubst q F) = F
      rw [scalarSubst_scalarSubst (constantCoeff_substInvOfIsUnit q hq1) hq0,
        subst_substInvOfIsUnit_right q hq0 hq1, scalarSubst_X_id]
    right_inv := fun G ↦ by
      change scalarSubst q (scalarSubst (q.substInvOfIsUnit hq1) G) = G
      rw [scalarSubst_scalarSubst hq0 (constantCoeff_substInvOfIsUnit q hq1),
        subst_substInvOfIsUnit_left q hq0 hq1, scalarSubst_X_id] }

@[simp]
theorem scalarSubstAlgEquiv_apply (q : R⟦X⟧) (hq0 : constantCoeff q = 0)
    (hq1 : IsUnit (coeff 1 q)) (F : A⟦X⟧) :
    scalarSubstAlgEquiv q hq0 hq1 F = scalarSubst q F := rfl

@[simp]
theorem scalarSubstAlgEquiv_symm_apply (q : R⟦X⟧) (hq0 : constantCoeff q = 0)
    (hq1 : IsUnit (coeff 1 q)) (G : A⟦X⟧) :
    (scalarSubstAlgEquiv q hq0 hq1).symm G = scalarSubst (q.substInvOfIsUnit hq1) G := rfl

/-- Solving a scalar reparametrization equation via the compositional inverse
`PowerSeries.substInvOfIsUnit`: `scalarSubst q F = G` iff `F = scalarSubst q⁻¹ G`. -/
theorem scalarSubst_eq_iff_eq_scalarSubst_substInvOfIsUnit {q : R⟦X⟧}
    (hq0 : constantCoeff q = 0) (hq1 : IsUnit (coeff 1 q)) {F G : M⟦X⟧} :
    scalarSubst q F = G ↔ F = scalarSubst (q.substInvOfIsUnit hq1) G :=
  (scalarSubstLinearEquiv (M := M) q hq0 hq1).toEquiv.eq_symm_apply.symm

end ScalarSubstComposition

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on the noncommutative algebra `Matrix (Fin 2) (Fin 2) ℤ`: for
`q = X + X ^ 2 : ℤ⟦X⟧`, `PowerSeries.scalarSubstAlgEquiv` defines a nontrivial `ℤ`-algebra
automorphism of `(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧` admitting two series whose images do not
commute. -/
theorem exists_noncomm_scalarSubstAlgEquiv_witness :
    ∃ (q : ℤ⟦X⟧) (hq0 : constantCoeff q = 0) (hq1 : IsUnit (coeff 1 q))
      (F G : (Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧),
      scalarSubstAlgEquiv q hq0 hq1 F ≠ F ∧
      scalarSubstAlgEquiv q hq0 hq1 F * scalarSubstAlgEquiv q hq0 hq1 G ≠
        scalarSubstAlgEquiv q hq0 hq1 G * scalarSubstAlgEquiv q hq0 hq1 F := by
  let q : ℤ⟦X⟧ := X + X ^ 2
  have hq0 : constantCoeff q = 0 := by simp [q]
  have hq1 : IsUnit (coeff 1 q) := by
    have hcoeff : coeff 1 q = 1 := by simp [q, coeff_X_pow]
    rw [hcoeff]; exact isUnit_one
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let F : (Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧ := C e01 * X
  let G : (Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧ := C e10 * X
  have hmul : ∀ a b : Matrix (Fin 2) (Fin 2) ℤ,
      C a * X * (C b * X) = C (a * b) * X ^ 2 := fun a b ↦ by
    calc
      C a * X * (C b * X) = C a * (X * C b) * X := by simp [mul_assoc]
      _ = C a * (C b * X) * X := by rw [X_mul]
      _ = C (a * b) * X ^ 2 := by simp [mul_assoc, sq]
  refine ⟨q, hq0, hq1, F, G, ?_, ?_⟩
  · intro heq
    have h2 := congrArg (fun H ↦ (coeff 2 H) 0 1) heq
    have hF : scalarSubst q F =
        C e01 * PowerSeries.map (algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ)) q := by
      rw [scalarSubst_mul hq0, scalarSubst_C, scalarSubst_X hq0]
    simp only [scalarSubstAlgEquiv_apply, hF, coeff_C_mul, coeff_map, F] at h2
    have hq2 : coeff 2 q = 1 := by simp [q, coeff_X, coeff_X_pow]
    have hX2 : coeff 2 (X : (Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧) = 0 := by rw [coeff_X]; simp
    rw [hq2, hX2, map_one, mul_one, mul_zero] at h2
    simp [e01] at h2
  · intro hcomm
    have h2 := congrArg (fun H ↦ (coeff 2 H) 0 0) hcomm
    simp only [scalarSubstAlgEquiv_apply, ← scalarSubst_mul hq0] at h2
    rw [hmul e01 e10, hmul e10 e01, scalarSubst_mul hq0, scalarSubst_mul hq0, scalarSubst_C,
      scalarSubst_C, scalarSubst_pow hq0, scalarSubst_X hq0, ← map_pow, coeff_C_mul,
      coeff_C_mul, coeff_map] at h2
    have hqsq2 : coeff 2 (q ^ 2) = 1 := by
      have hsq : q ^ 2 = X ^ 2 + 2 • X ^ 3 + X ^ 4 := by dsimp only [q]; ring
      rw [hsq]; simp [coeff_X_pow]
    rw [hqsq2, map_one, mul_one, mul_one] at h2
    have h01_10 : (e01 * e10) 0 0 = 1 := by simp [e01, e10, Matrix.mul_apply]
    have h10_01 : (e10 * e01) 0 0 = 0 := by simp [e01, e10, Matrix.mul_apply]
    omega

/-- Sharpness counterexample for `PowerSeries.scalarSubst_mul` and
`PowerSeries.liftBilinear_scalarSubst`: without `constantCoeff q = 0`, multiplicativity fails
already in `ℤ⟦X⟧` at `q = 1 + X ^ 2` and `F = G = X`. -/
theorem scalarSubst_mul_counterexample_of_constantCoeff_ne_zero :
    let q : ℤ⟦X⟧ := 1 + X ^ 2
    constantCoeff q ≠ 0 ∧
      scalarSubst q (X * X : ℤ⟦X⟧) ≠
        scalarSubst q (X : ℤ⟦X⟧) * scalarSubst q (X : ℤ⟦X⟧) := by
  intro q
  refine ⟨by simp [q], fun heq ↦ ?_⟩
  have h2 := congrArg (coeff 2) heq
  have hlhs : coeff 2 (scalarSubst q (X * X : ℤ⟦X⟧)) = 2 := by
    have hX2 : (X * X : ℤ⟦X⟧) = X ^ 2 := (sq X).symm
    rw [hX2, coeff_scalarSubst, Finset.sum_eq_single 2]
    · have hq2 : q ^ 2 = 1 + 2 • X ^ 2 + X ^ 4 := by dsimp only [q]; ring
      simp [hq2, coeff_X_pow]
    · intro k _ hk2; simp [coeff_X_pow, hk2]
    · simp
  have hrhs : coeff 2 (scalarSubst q (X : ℤ⟦X⟧) * scalarSubst q (X : ℤ⟦X⟧)) = 0 := by
    rw [coeff_mul]
    have h0 : coeff 0 (scalarSubst q (X : ℤ⟦X⟧)) = 0 := by simp
    have h1 : coeff 1 (scalarSubst q (X : ℤ⟦X⟧)) = 0 := by
      rw [coeff_scalarSubst, Finset.sum_range_succ, Finset.sum_range_one]
      simp [q, coeff_X_pow]
    have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h0, h1]
    ring
  omega

/-- Sharpness counterexample for `PowerSeries.scalarSubst_X`: when `constantCoeff q ≠ 0`,
`scalarSubst q X` differs from `PowerSeries.map (algebraMap ℤ ℤ) q` already at `q = 1`. -/
theorem scalarSubst_X_counterexample_of_constantCoeff_ne_zero :
    constantCoeff (1 : ℤ⟦X⟧) ≠ 0 ∧
      scalarSubst (1 : ℤ⟦X⟧) (X : ℤ⟦X⟧) ≠
        PowerSeries.map (algebraMap ℤ ℤ) (1 : ℤ⟦X⟧) := by
  refine ⟨by simp, fun heq ↦ ?_⟩
  have h0 := congrArg constantCoeff heq
  simp at h0

end Witnesses

end PowerSeries
