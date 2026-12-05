module

public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Sesquilinear Polynomial Pairings, Weight-`n` Residue Descent, and Euler–Lefschetz Constancy

Develops algebraic pairing infrastructure for meromorphic/polynomial flat connections over `K[X]`:
the polynomial sign involution `z ↦ -z`, signed-symmetric `σ`-sesquilinear pairings, weight-`n`
residue descent to the central fiber `M ⧸ (X) • M`, polynomial Euler ODE rigidity, Hard Lefschetz
primitive generation, and the graded Euler–Lefschetz pairing constancy, orthogonality, and Poincaré
proportionality theorem.

## Main declarations

- `Algebra.DModules.zSignInvolution`, `Algebra.DModules.coeff_zSignInvolution`,
  `Algebra.DModules.zSignInvolution_derivative`,
  `Algebra.DModules.X_mul_derivative_zSignInvolution`,
  `Algebra.DModules.X_sq_mul_derivative_zSignInvolution`: polynomial sign involution `X ↦ -X`.
- `Algebra.DModules.IsSignedSymm`, `Algebra.DModules.IsNonDegeneratePairing`,
  `Algebra.DModules.pullbackPairing`: signed-symmetric and non-degenerate `σ`-sesquilinear forms.
- `Algebra.DModules.residuePairing`, `Algebra.DModules.divXPowPairing`,
  `Algebra.DModules.fiberResiduePairing`,
  `Algebra.DModules.injective_fiberResiduePairing_of_isNonDegenerate`,
  `Algebra.DModules.bijective_fiberResiduePairing_of_isNonDegenerate`,
  `Algebra.DModules.isNonDegeneratePairing_of_constant_bijective`: weight-`n` residue descent and
  non-degeneracy transfer.
- `Algebra.DModules.coeff_X_mul_derivative`,
  `Algebra.DModules.eq_C_mul_X_pow_and_eq_zero_of_euler_eq`,
  `Algebra.DModules.eq_zero_of_X_pow_dvd_C_mul_X_pow_of_lt`: polynomial Euler ODE rigidity.
- `GradedAlgebra.exists_mul_eq_of_lt_two_mul`,
  `GradedAlgebra.surjective_lefschetzPredMap_of_lt_two_mul`,
  `GradedAlgebra.mem_iSup_pow_mul_kahlerPrimitive`,
  `GradedAlgebra.eq_iSup_pow_mul_kahlerPrimitive`,
  `GradedAlgebra.bijective_deg_of_satisfiesPoincareDuality`: Hard Lefschetz primitive generation.
- `Algebra.DModules.eq_C_mul_X_pow_and_mul_left_eq_mul_right`,
  `Algebra.DModules.eq_zero_of_add_lt`, `Algebra.DModules.eq_zero_of_lt_add`,
  `Algebra.DModules.eq_C_mul_X_pow_top`, `Algebra.DModules.eq_C_mul_X_pow_of_gradedAlgebra`,
  `Algebra.DModules.existsUnique_residue_eq_mul_poincare`,
  `Algebra.DModules.existsUnique_eq_C_mul_poincare_mul_X_pow`: graded Euler–Lefschetz constancy,
  orthogonality, and unique Poincaré proportionality.
- `Algebra.DModules.monomialSesquilinearPairing`, `Algebra.DModules.truncPolyResiduePairing`,
  `Algebra.DModules.constDegZeroPairing`, `Algebra.DModules.topDegQuadPairing`: `[Nontrivial]`
  witnesses and hypothesis-sharpness counterexamples.
-/

@[expose] public section

open scoped Polynomial

/-! ### 1. Polynomial Sign Involution `z ↦ -z` -/

namespace Algebra.DModules

section SignInvolution
variable (R : Type*) [CommRing R]

/-- The `R`-algebra involution `z ↦ -z` on `R[X]`, sending `Polynomial.X` to `-Polynomial.X`. -/
noncomputable def zSignInvolution : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (-Polynomial.X : R[X]))
    (Polynomial.aeval (-Polynomial.X : R[X])) (by ext; simp) (by ext; simp)

/-- Definitional formula for `zSignInvolution R`. -/
lemma zSignInvolution_def (p : R[X]) :
    zSignInvolution R p = Polynomial.aeval (-Polynomial.X : R[X]) p := rfl

/-- Evaluation of `(zSignInvolution R).toRingHom`. -/
lemma zSignInvolution_toRingHom_apply (p : R[X]) :
    (zSignInvolution R).toRingHom p = zSignInvolution R p := rfl

/-- Evaluation of `(zSignInvolution R).toRingEquiv`. -/
lemma zSignInvolution_toRingEquiv_apply (p : R[X]) :
    (zSignInvolution R).toRingEquiv p = zSignInvolution R p := rfl

/-- `zSignInvolution R` sends `Polynomial.X` to `-Polynomial.X`. -/
@[simp, grind =] lemma zSignInvolution_X :
    zSignInvolution R Polynomial.X = -Polynomial.X := by simp [zSignInvolution_def]

/-- `zSignInvolution R` fixes constant polynomials. -/
@[simp, grind =] lemma zSignInvolution_C (r : R) :
    zSignInvolution R (Polynomial.C r) = Polynomial.C r := by simp [zSignInvolution_def]

/-- `zSignInvolution R` is an involution (`ι (ι p) = p`). -/
@[simp, grind =] lemma zSignInvolution_apply_apply (p : R[X]) :
    zSignInvolution R (zSignInvolution R p) = p := AlgEquiv.symm_apply_apply (zSignInvolution R) p

/-- The inverse of `zSignInvolution R` is itself. -/
@[simp] lemma zSignInvolution_symm : (zSignInvolution R).symm = zSignInvolution R := rfl

/-- `zSignInvolution R` sends `Polynomial.X ^ m` to `(-1) ^ m * Polynomial.X ^ m`. -/
lemma zSignInvolution_X_pow (m : ℕ) :
    zSignInvolution R (Polynomial.X ^ m) = (-1 : R[X]) ^ m * Polynomial.X ^ m := by
  rw [map_pow, zSignInvolution_X, neg_eq_neg_one_mul, mul_pow]

/-- `zSignInvolution R` scales each monomial `C a * X ^ m` by `(-1) ^ m`. -/
lemma zSignInvolution_C_mul_X_pow (a : R) (m : ℕ) :
    zSignInvolution R (Polynomial.C a * Polynomial.X ^ m) =
      Polynomial.C ((-1 : R) ^ m * a) * Polynomial.X ^ m := by
  rw [map_mul, zSignInvolution_C, zSignInvolution_X_pow, map_mul, map_pow, map_neg, map_one]; ring

/-- The `m`-th coefficient of `zSignInvolution R p` is `(-1) ^ m * p.coeff m`. -/
@[simp, grind =] lemma coeff_zSignInvolution (p : R[X]) (m : ℕ) :
    (zSignInvolution R p).coeff m = (-1 : R) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, zSignInvolution_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · simp

/-- `zSignInvolution R` anticommutes with formal differentiation: `(ι p)' = -ι (p')`. -/
theorem zSignInvolution_derivative (p : R[X]) :
    (zSignInvolution R p).derivative = -zSignInvolution R p.derivative := by
  ext m
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_neg, coeff_zSignInvolution, pow_succ]
  ring

/-- The Euler operator `X * d/dX` commutes with `zSignInvolution R`. -/
theorem X_mul_derivative_zSignInvolution (p : R[X]) :
    Polynomial.X * (zSignInvolution R p).derivative =
      zSignInvolution R (Polynomial.X * p.derivative) := by
  rw [zSignInvolution_derivative, map_mul, zSignInvolution_X]; ring

/-- The operator `X ^ 2 * d/dX` anticommutes with `zSignInvolution R`. -/
theorem X_sq_mul_derivative_zSignInvolution (p : R[X]) :
    Polynomial.X ^ 2 * (zSignInvolution R p).derivative =
      -zSignInvolution R (Polynomial.X ^ 2 * p.derivative) := by
  rw [zSignInvolution_derivative, map_mul, map_pow, zSignInvolution_X, neg_sq]; ring

end SignInvolution

/-! ### 2. Signed-Symmetric `σ`-Sesquilinear Pairings and Weight-`n` Residue Descent -/

section SesquilinearPairing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Weight-`w` signed symmetry `P x y = (-1) ^ w * σ (P y x)` for a `σ`-sesquilinear pairing. -/
def IsSignedSymm {σ : R ≃+* R} (w : ℕ) (P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R) : Prop :=
  ∀ x y : M, P x y = (-1 : R) ^ w * σ (P y x)

/-- Definitional equation for `IsSignedSymm`. -/
lemma isSignedSymm_def {σ : R ≃+* R} (w : ℕ) (P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R) :
    IsSignedSymm w P = ∀ x y : M, P x y = (-1 : R) ^ w * σ (P y x) := rfl

/-- Pointwise characterization of `IsSignedSymm`. -/
@[simp, grind =] lemma isSignedSymm_iff {σ : R ≃+* R} {w : ℕ}
    {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R} :
    IsSignedSymm w P ↔ ∀ x y : M, P x y = (-1 : R) ^ w * σ (P y x) := Iff.rfl

/-- Evaluation law for a weight-`w` signed-symmetric `σ`-sesquilinear pairing. -/
lemma IsSignedSymm.symm_eq {σ : R ≃+* R} {w : ℕ} {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R}
    (hP : IsSignedSymm w P) (x y : M) : P x y = (-1 : R) ^ w * σ (P y x) := hP x y

/-- For a signed-symmetric `σ`-sesquilinear pairing, `P x y = 0 ↔ P y x = 0`. -/
lemma IsSignedSymm.eq_zero_iff_symm {σ : R ≃+* R} {w : ℕ} {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R}
    (hP : IsSignedSymm w P) (x y : M) : P x y = 0 ↔ P y x = 0 := by
  have hunit : ∀ a : R, (-1 : R) ^ w * a = 0 ↔ a = 0 := fun a ↦
    ⟨fun h ↦ by simpa [← mul_assoc, ← mul_pow] using congrArg ((-1 : R) ^ w * ·) h,
     fun h ↦ by simp [h]⟩
  rw [hP x y, hunit, map_eq_zero_iff _ σ.injective]

/-- Non-degeneracy of a `σ`-sesquilinear pairing `P`: bijectivity of `M → (M →ₛₗ[σ] R)`. -/
def IsNonDegeneratePairing {σ : R ≃+* R} (P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R) : Prop :=
  Function.Bijective P

/-- Definitional equation for `IsNonDegeneratePairing`. -/
lemma isNonDegeneratePairing_def {σ : R ≃+* R} (P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R) :
    IsNonDegeneratePairing P = Function.Bijective P := rfl

/-- Characterization of `IsNonDegeneratePairing` by bijectivity. -/
@[simp, grind =] lemma isNonDegeneratePairing_iff {σ : R ≃+* R}
    {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R} :
    IsNonDegeneratePairing P ↔ Function.Bijective P := Iff.rfl

/-- Left non-degeneracy: `∀ y, P x y = 0` implies `x = 0`. -/
lemma IsNonDegeneratePairing.eq_zero_of_forall_right {σ : R ≃+* R}
    {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R} (hP : IsNonDegeneratePairing P) {x : M}
    (hx : ∀ y : M, P x y = 0) : x = 0 :=
  hP.1 <| LinearMap.ext fun y ↦ by rw [hx y, map_zero, LinearMap.zero_apply]

/-- Right non-degeneracy for a signed-symmetric non-degenerate pairing. -/
lemma IsNonDegeneratePairing.eq_zero_of_forall_left {σ : R ≃+* R} {w : ℕ}
    {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R} (hP : IsNonDegeneratePairing P) (hSym : IsSignedSymm w P)
    {y : M} (hy : ∀ x : M, P x y = 0) : y = 0 :=
  hP.eq_zero_of_forall_right fun x ↦ (hSym.eq_zero_iff_symm y x).mpr (hy x)

/-- Upgrade a non-degenerate `σ`-sesquilinear pairing to `M ≃ₗ[R] (M →ₛₗ[σ.toRingHom] R)`. -/
noncomputable def IsNonDegeneratePairing.toLinearEquiv {σ : R ≃+* R}
    {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R} (hP : IsNonDegeneratePairing P) :
    M ≃ₗ[R] (M →ₛₗ[σ.toRingHom] R) := LinearEquiv.ofBijective P hP

/-- Evaluation of `IsNonDegeneratePairing.toLinearEquiv`. -/
lemma IsNonDegeneratePairing.toLinearEquiv_apply {σ : R ≃+* R}
    {P : M →ₗ[R] M →ₛₗ[σ.toRingHom] R} (hP : IsNonDegeneratePairing P) (x y : M) :
    hP.toLinearEquiv x y = P x y := rfl

/-- Pullback of a `σ`-sesquilinear pairing `P` on `N` along `e : M ≃ₗ[R] N`. -/
def pullbackPairing {σ : R ≃+* R} (e : M ≃ₗ[R] N) (P : N →ₗ[R] N →ₛₗ[σ.toRingHom] R) :
    M →ₗ[R] M →ₛₗ[σ.toRingHom] R where
  toFun x := (P (e x)).comp e.toLinearMap
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change P (e (x₁ + x₂)) (e y) = P (e x₁) (e y) + P (e x₂) (e y)
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun y ↦ by
    change P (e (r • x)) (e y) = r * P (e x) (e y)
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Definitional formula for `pullbackPairing`. -/
lemma pullbackPairing_def {σ : R ≃+* R} (e : M ≃ₗ[R] N) (P : N →ₗ[R] N →ₛₗ[σ.toRingHom] R)
    (x : M) : pullbackPairing e P x = (P (e x)).comp e.toLinearMap := rfl

/-- Pointwise evaluation of `pullbackPairing`. -/
@[grind =] lemma pullbackPairing_apply {σ : R ≃+* R} (e : M ≃ₗ[R] N)
    (P : N →ₗ[R] N →ₛₗ[σ.toRingHom] R) (x y : M) :
    pullbackPairing e P x y = P (e x) (e y) := rfl

/-- Signed symmetry is invariant under pullback along a linear equivalence. -/
theorem isSignedSymm_pullbackPairing_iff {σ : R ≃+* R} {w : ℕ} (e : M ≃ₗ[R] N)
    (P : N →ₗ[R] N →ₛₗ[σ.toRingHom] R) :
    IsSignedSymm w (pullbackPairing e P) ↔ IsSignedSymm w P :=
  ⟨fun h x y ↦ by
    simpa only [pullbackPairing_apply, LinearEquiv.apply_symm_apply] using h (e.symm x) (e.symm y),
   fun h x y ↦ h (e x) (e y)⟩

/-- Non-degeneracy is invariant under pullback along a linear equivalence. -/
theorem isNonDegeneratePairing_pullbackPairing_iff {σ : R ≃+* R} (e : M ≃ₗ[R] N)
    (P : N →ₗ[R] N →ₛₗ[σ.toRingHom] R) :
    IsNonDegeneratePairing (pullbackPairing e P) ↔ IsNonDegeneratePairing P := by
  let post : (N →ₛₗ[σ.toRingHom] R) ≃ₗ[R] (M →ₛₗ[σ.toRingHom] R) :=
    { toFun := fun f ↦ f.comp e.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      invFun := fun g ↦ g.comp e.symm.toLinearMap
      left_inv := fun f ↦ LinearMap.ext fun y ↦ by change f (e (e.symm y)) = f y; simp
      right_inv := fun g ↦ LinearMap.ext fun x ↦ by change g (e.symm (e x)) = g x; simp }
  change Function.Bijective (post ∘ P ∘ e) ↔ Function.Bijective P
  exact ⟨fun h ↦
    (Function.Bijective.of_comp_iff P e.bijective).mp ((post.bijective.of_comp_iff' (P ∘ e)).mp h),
   fun h ↦ post.bijective.comp (h.comp e.bijective)⟩

end SesquilinearPairing

section DivXPow
variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K[X] M]

private lemma coeff_divX_iter (n : ℕ) (p : K[X]) (m : ℕ) :
    (Polynomial.divX^[n] p).coeff m = p.coeff (m + n) := by
  induction n generalizing p m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih, Nat.add_assoc, Nat.add_comm 1 n]

private lemma X_pow_mul_divX_iter {n : ℕ} {p : K[X]} (hdiv : Polynomial.X ^ n ∣ p) :
    Polynomial.X ^ n * Polynomial.divX^[n] p = p := by
  ext m; rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_divX_iter, Nat.sub_add_cancel h]
  · exact (Polynomial.X_pow_dvd_iff.mp hdiv m (Nat.lt_of_not_ge h)).symm

private lemma divX_iter_add (n : ℕ) (p q : K[X]) :
    Polynomial.divX^[n] (p + q) = Polynomial.divX^[n] p + Polynomial.divX^[n] q := by
  ext m; simp [coeff_divX_iter]

private lemma divX_iter_mul_of_X_pow_dvd {n : ℕ} {p : K[X]} (hdiv : Polynomial.X ^ n ∣ p)
    (r : K[X]) : Polynomial.divX^[n] (r * p) = r * Polynomial.divX^[n] p := by
  ext m; rw [coeff_divX_iter]
  conv_lhs => rw [← X_pow_mul_divX_iter hdiv, ← mul_assoc, mul_comm r, mul_assoc]
  rw [Polynomial.coeff_X_pow_mul']; simp

/-- Exact quotient pairing `divXPowPairing P n hdiv` dividing `P x y` by `X ^ n`. -/
noncomputable def divXPowPairing
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) :
    M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X] where
  toFun x :=
    { toFun := fun y ↦ Polynomial.divX^[n] (P x y)
      map_add' := fun _ _ ↦ by rw [map_add, divX_iter_add]
      map_smul' := fun r y ↦ by
        rw [map_smulₛₗ, smul_eq_mul, smul_eq_mul, divX_iter_mul_of_X_pow_dvd (hdiv x y)] }
  map_add' _ _ := LinearMap.ext fun y ↦ by
    change Polynomial.divX^[n] (P _ y) = Polynomial.divX^[n] (P _ y) + Polynomial.divX^[n] (P _ y)
    rw [map_add, LinearMap.add_apply, divX_iter_add]
  map_smul' r x := LinearMap.ext fun y ↦ by
    change Polynomial.divX^[n] (P (r • x) y) = r * Polynomial.divX^[n] (P x y)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, divX_iter_mul_of_X_pow_dvd (hdiv x y)]

/-- Pointwise evaluation of `divXPowPairing`. -/
@[grind =] lemma divXPowPairing_apply
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) (x y : M) :
    divXPowPairing P n hdiv x y = Polynomial.divX^[n] (P x y) := rfl

/-- Multiplying `divXPowPairing P n hdiv x y` by `X ^ n` recovers `P x y`. -/
lemma X_pow_mul_divXPowPairing
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) (x y : M) :
    Polynomial.X ^ n * divXPowPairing P n hdiv x y = P x y := X_pow_mul_divX_iter (hdiv x y)

end DivXPow

section PolynomialResidueDescent
variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Module K[X] M]
  [IsScalarTower K K[X] M]

/-- Weight-`n` `K`-bilinear residue pairing `(x, y) ↦ (P x y).coeff n`. -/
noncomputable def residuePairing
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ) : M →ₗ[K] M →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ (P x y).coeff n)
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, Polynomial.coeff_add])
    (fun c x y ↦ by
      have hc : c • x = Polynomial.C c • x := by rw [← algebraMap_smul K[X] c x]; rfl
      rw [hc, map_smul, LinearMap.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul, smul_eq_mul])
    (fun _ _ _ ↦ by rw [map_add, Polynomial.coeff_add])
    (fun c x y ↦ by
      have hc : c • y = Polynomial.C c • y := by rw [← algebraMap_smul K[X] c y]; rfl
      rw [hc, map_smulₛₗ, zSignInvolution_toRingHom_apply, zSignInvolution_C, smul_eq_mul,
        Polynomial.coeff_C_mul, smul_eq_mul])

/-- Definitional formula for `residuePairing`. -/
lemma residuePairing_def
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ) (x y : M) :
    residuePairing P n x y = (P x y).coeff n := rfl

/-- Pointwise evaluation of `residuePairing`. -/
@[simp, grind =] lemma residuePairing_apply
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ) (x y : M) :
    residuePairing P n x y = (P x y).coeff n := rfl

/-- The constant term of `divXPowPairing P n hdiv x y` equals `residuePairing P n x y`. -/
lemma coeff_zero_divXPowPairing
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) (x y : M) :
    (divXPowPairing P n hdiv x y).coeff 0 = residuePairing P n x y := by
  rw [divXPowPairing_apply, coeff_divX_iter, zero_add, residuePairing_apply]

/-- Left `X`-action annihilates `residuePairing P n` whenever `X ^ n ∣ P x y`. -/
lemma residuePairing_X_smul_left
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) {n : ℕ} {x y : M}
    (hdiv : Polynomial.X ^ n ∣ P x y) :
    residuePairing P n ((Polynomial.X : K[X]) • x) y = 0 := by
  rw [residuePairing_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hdvd : Polynomial.X ^ (n + 1) ∣ Polynomial.X * P x y := by
    rw [pow_succ']; exact mul_dvd_mul_left Polynomial.X hdiv
  exact Polynomial.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)

/-- Right `X`-action annihilates `residuePairing P n` whenever `X ^ n ∣ P x y`. -/
lemma residuePairing_X_smul_right
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) {n : ℕ} {x y : M}
    (hdiv : Polynomial.X ^ n ∣ P x y) :
    residuePairing P n x ((Polynomial.X : K[X]) • y) = 0 := by
  rw [residuePairing_apply, map_smulₛₗ, zSignInvolution_toRingHom_apply, zSignInvolution_X,
    smul_eq_mul, neg_mul, Polynomial.coeff_neg]
  have hdvd : Polynomial.X ^ (n + 1) ∣ Polynomial.X * P x y := by
    rw [pow_succ']; exact mul_dvd_mul_left Polynomial.X hdiv
  rw [Polynomial.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n), neg_zero]

/-- Weight-`n` signed symmetry induces symmetry of `residuePairing P n`. -/
theorem residuePairing_symm
    {P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]} {n : ℕ}
    (hSym : IsSignedSymm (σ := (zSignInvolution K).toRingEquiv) n P) (x y : M) :
    residuePairing P n x y = residuePairing P n y x := by
  rw [residuePairing_apply, residuePairing_apply, hSym x y, zSignInvolution_toRingEquiv_apply,
    show (-1 : K[X]) ^ n = Polynomial.C ((-1 : K) ^ n) by simp, Polynomial.coeff_C_mul,
    coeff_zSignInvolution, ← mul_assoc, ← mul_pow]
  simp

/-- For a constant-value pairing `P x y = C (g x y) * X ^ n`, `residuePairing P n = g`. -/
theorem residuePairing_eq_of_eq_C_mul_X_pow
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (g : M →ₗ[K] M →ₗ[K] K) (hconst : ∀ x y : M, P x y = Polynomial.C (g x y) * Polynomial.X ^ n) :
    residuePairing P n = g := by
  ext x y; rw [residuePairing_apply, hconst x y, Polynomial.coeff_C_mul_X_pow]; simp

/-- `(X) • M` lies in the left kernel of `residuePairing P n` when `∀ x y, X ^ n ∣ P x y`. -/
lemma span_X_smul_top_le_ker_residuePairing
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) {n : ℕ}
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) :
    (Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M)).restrictScalars K ≤
      LinearMap.ker (residuePairing P n) := by
  intro x hx
  change x ∈ Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M) at hx
  refine Submodule.smul_induction_on hx ?_ (fun _ _ hu hv ↦ (LinearMap.ker _).add_mem hu hv)
  intro _ hr m _
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
    rw [LinearMap.zero_apply, mul_smul]
    exact residuePairing_X_smul_left P (hdiv (q • m) y)

/-- `(X) • M` lies in the right kernel of `residuePairing P n` when `∀ x y, X ^ n ∣ P x y`. -/
lemma span_X_smul_top_le_ker_residuePairing_flip
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) {n : ℕ}
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) :
    (Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M)).restrictScalars K ≤
      LinearMap.ker (residuePairing P n).flip := by
  intro y hy
  change y ∈ Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M) at hy
  refine Submodule.smul_induction_on hy ?_ (fun _ _ hu hv ↦ (LinearMap.ker _).add_mem hu hv)
  intro _ hr m _
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by
    rw [LinearMap.flip_apply, LinearMap.zero_apply, mul_smul]
    exact residuePairing_X_smul_right P (hdiv x (q • m))

/-- Descent of `residuePairing P n` to the central fiber `M ⧸ (X) • M`. -/
noncomputable def fiberResiduePairing
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) :
    (M ⧸ (Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M))) →ₗ[K]
      (M ⧸ (Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M))) →ₗ[K] K :=
  let N : Submodule K[X] M := Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M)
  let e := Submodule.Quotient.restrictScalarsEquiv K N
  ((residuePairing P n).liftQ₂ (N.restrictScalars K) (N.restrictScalars K)
    (span_X_smul_top_le_ker_residuePairing P hdiv)
    (span_X_smul_top_le_ker_residuePairing_flip P hdiv)).compl₁₂ e.toLinearMap e.toLinearMap

/-- Pointwise evaluation of `fiberResiduePairing` on quotient classes. -/
@[simp, grind =] lemma fiberResiduePairing_apply
    (P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]) (n : ℕ)
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y) (x y : M) :
    fiberResiduePairing P n hdiv (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      residuePairing P n x y := rfl

/-- Weight-`n` signed symmetry induces symmetry of `fiberResiduePairing P n hdiv`. -/
theorem fiberResiduePairing_symm
    {P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]} {n : ℕ}
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y)
    (hSym : IsSignedSymm (σ := (zSignInvolution K).toRingEquiv) n P)
    (u v : M ⧸ (Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M))) :
    fiberResiduePairing P n hdiv u v = fiberResiduePairing P n hdiv v u := by
  induction u using Submodule.Quotient.induction_on with | _ x =>
  induction v using Submodule.Quotient.induction_on with | _ y =>
  exact residuePairing_symm hSym x y

/-- **Fiber Residue Injectivity**: non-degeneracy of `divXPowPairing P n hdiv` implies left
injectivity of `fiberResiduePairing P n hdiv` on `M ⧸ (X) • M`. -/
theorem injective_fiberResiduePairing_of_isNonDegenerate
    {P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]} {n : ℕ}
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y)
    (hnd : IsNonDegeneratePairing (σ := (zSignInvolution K).toRingEquiv)
      (divXPowPairing P n hdiv)) : Function.Injective (fiberResiduePairing P n hdiv) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  induction u using Submodule.Quotient.induction_on with | _ x =>
  have hx0 : ∀ y : M, Polynomial.X ∣ divXPowPairing P n hdiv x y := fun y ↦ by
    rw [Polynomial.X_dvd_iff, coeff_zero_divXPowPairing, ← fiberResiduePairing_apply P n hdiv, hu,
      LinearMap.zero_apply]
  let φ : M →ₛₗ[(zSignInvolution K).toRingHom] K[X] :=
    { toFun := fun y ↦ (divXPowPairing P n hdiv x y).divX
      map_add' := fun _ _ ↦ by rw [map_add, Polynomial.divX_add]
      map_smul' := fun r y ↦ by
        rw [map_smulₛₗ, smul_eq_mul, smul_eq_mul]
        simpa using divX_iter_mul_of_X_pow_dvd (n := 1) (by simpa using hx0 y)
          ((zSignInvolution K).toRingHom r) }
  obtain ⟨x', hx'⟩ := hnd.2 φ
  have hxeq : x = (Polynomial.X : K[X]) • x' := hnd.1 <| LinearMap.ext fun y ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx']
    change divXPowPairing P n hdiv x y = Polynomial.X * (divXPowPairing P n hdiv x y).divX
    simpa using (X_pow_mul_divX_iter (n := 1) (by simpa using hx0 y)).symm
  rw [Submodule.Quotient.mk_eq_zero, hxeq]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top

/-- **Fiber Residue Non-Degeneracy Transfer**: if `M` has a `K[X]`-basis `b` and
`divXPowPairing P n hdiv` is non-degenerate, then `fiberResiduePairing P n hdiv` is bijective. -/
theorem bijective_fiberResiduePairing_of_isNonDegenerate {ι : Type*}
    (b : Module.Basis ι K[X] M)
    {P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]} {n : ℕ}
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y)
    (hnd : IsNonDegeneratePairing (σ := (zSignInvolution K).toRingEquiv)
      (divXPowPairing P n hdiv)) : Function.Bijective (fiberResiduePairing P n hdiv) := by
  refine ⟨injective_fiberResiduePairing_of_isNonDegenerate hdiv hnd, fun ψ ↦ ?_⟩
  let N : Submodule K[X] M := Ideal.span {(Polynomial.X : K[X])} • (⊤ : Submodule K[X] M)
  let Φ : M →ₛₗ[(zSignInvolution K).toRingHom] K[X] :=
    { toFun := fun y ↦ (b.repr y).sum fun i c ↦
        zSignInvolution K c * Polynomial.C (ψ (Submodule.Quotient.mk (b i)))
      map_add' := fun _ _ ↦ by
        rw [map_add, Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp [map_add, add_mul])]
      map_smul' := fun r y ↦ by
        rw [map_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp), zSignInvolution_toRingHom_apply,
          smul_eq_mul, Finsupp.mul_sum]
        exact Finsupp.sum_congr fun i _ ↦ by simp only [smul_eq_mul, map_mul, mul_assoc] }
  obtain ⟨x, hx⟩ := hnd.2 Φ
  refine ⟨Submodule.Quotient.mk x, LinearMap.ext fun v ↦ ?_⟩
  induction v using Submodule.Quotient.induction_on with | _ y =>
  rw [fiberResiduePairing_apply, ← coeff_zero_divXPowPairing P n hdiv, hx]
  have hsum : (Φ y).coeff 0 = (b.repr y).sum fun i c ↦
      c.coeff 0 * ψ (Submodule.Quotient.mk (b i)) := by
    change (Polynomial.lcoeff K 0) ((b.repr y).sum fun i c ↦
      zSignInvolution K c * Polynomial.C (ψ (Submodule.Quotient.mk (b i)))) = _
    rw [Finsupp.sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum]
  conv_rhs =>
    rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
      ← Submodule.mkQ_apply N, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmk : (Submodule.mkQ N ((b.repr y i) • b i)) =
      ((b.repr y i).coeff 0) • (Submodule.Quotient.mk (b i) : M ⧸ N) := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add (b.repr y i), add_smul, map_add]
    have hzero : Submodule.mkQ N ((Polynomial.X * (b.repr y i).divX) • b i) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr <|
        Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) Submodule.mem_top
    rw [hzero, zero_add,
      show Polynomial.C ((b.repr y i).coeff 0) • b i = ((b.repr y i).coeff 0) • b i by
        rw [← algebraMap_smul K[X] ((b.repr y i).coeff 0) (b i)]; rfl]
    exact (Submodule.mkQ N).map_smul_of_tower ((b.repr y i).coeff 0) (b i)
  rw [hmk, map_smul, smul_eq_mul]

end PolynomialResidueDescent

section ConstantTransfer
variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K[X] M]

/-- **Constant-Value Non-Degeneracy Transfer**: on a finite free `K[X]`-module with basis `b`, if
`P (b i) (b j) = C (g i j) * X ^ n` for a two-sided invertible `K`-matrix `g`, then
`divXPowPairing P n hdiv` is non-degenerate. -/
theorem isNonDegeneratePairing_of_constant_bijective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K[X] M)
    {P : M →ₗ[K[X]] M →ₛₗ[(zSignInvolution K).toRingHom] K[X]} {n : ℕ}
    (hdiv : ∀ x y : M, Polynomial.X ^ n ∣ P x y)
    (g : ι → ι → K) (hconst : ∀ i j, P (b i) (b j) = Polynomial.C (g i j) * Polynomial.X ^ n)
    (gInv : ι → ι → K)
    (hleft : ∀ i j, ∑ k : ι, gInv i k * g k j = if i = j then 1 else 0)
    (hright : ∀ i j, ∑ k : ι, g i k * gInv k j = if i = j then 1 else 0) :
    IsNonDegeneratePairing (σ := (zSignInvolution K).toRingEquiv) (divXPowPairing P n hdiv) := by
  have hQbasis : ∀ i j, divXPowPairing P n hdiv (b i) (b j) = Polynomial.C (g i j) := fun i j ↦ by
    ext m; rw [divXPowPairing_apply, coeff_divX_iter, hconst i j, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C]; split_ifs <;> first | rfl | omega
  have hQeval : ∀ (x : M) (j : ι),
      divXPowPairing P n hdiv x (b j) = ∑ i : ι, b.repr x i * Polynomial.C (g i j) := fun x j ↦ by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hQbasis]
  refine ⟨fun x₁ x₂ hEq ↦ b.repr.injective <| Finsupp.ext fun i ↦ ?_, fun φ ↦ ?_⟩
  · have hcoeff : ∀ j, ∑ k : ι, b.repr x₁ k * Polynomial.C (g k j) =
        ∑ k : ι, b.repr x₂ k * Polynomial.C (g k j) := fun j ↦ by
      rw [← hQeval x₁ j, ← hQeval x₂ j, hEq]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ ↦
      congrArg (· * Polynomial.C (gInv j i)) (hcoeff j)
    have hcollapse : ∀ x : M,
        ∑ j : ι, (∑ k : ι, b.repr x k * Polynomial.C (g k j)) * Polynomial.C (gInv j i) =
          b.repr x i := fun x ↦ by
      simp_rw [Finset.sum_mul, mul_assoc, ← map_mul]; rw [Finset.sum_comm]
      trans ∑ k : ι, b.repr x k * Polynomial.C (∑ j : ι, g k j * gInv j i)
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_sum, Finset.mul_sum]
      · simp_rw [hright]; simp
    rwa [hcollapse x₁, hcollapse x₂] at hsum
  · refine ⟨∑ k : ι, (∑ j : ι, φ (b j) * Polynomial.C (gInv j k)) • b k, LinearMap.ext fun y ↦ ?_⟩
    conv_lhs => rw [← b.sum_repr y, map_sum]
    conv_rhs => rw [← b.sum_repr y, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smulₛₗ, map_smulₛₗ, smul_eq_mul, smul_eq_mul]; congr 1
    rw [map_sum (divXPowPairing P n hdiv), LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hQbasis, Finset.sum_mul, mul_assoc,
      ← map_mul]
    rw [Finset.sum_comm]
    trans ∑ j : ι, φ (b j) * Polynomial.C (∑ k : ι, gInv j k * g k i)
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sum, Finset.mul_sum]
    · simp_rw [hleft]; simp

end ConstantTransfer

/-! ### 3. Polynomial Euler ODE Lemmas -/

section EulerODE

/-- The `m`-th coefficient of `X * p.derivative` is `m * p.coeff m`. -/
@[simp] lemma coeff_X_mul_derivative {R : Type*} [Semiring R] (p : R[X]) (m : ℕ) :
    (Polynomial.X * p.derivative).coeff m = (m : R) * p.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ← Nat.cast_succ, Nat.cast_comm]

/-- **Polynomial Euler ODE Rigidity**: if `X * p' - d * p = C c * X ^ d` over a
characteristic-zero commutative ring without zero divisors, then `c = 0` and
`p = C (p.coeff d) * X ^ d`. -/
theorem eq_C_mul_X_pow_and_eq_zero_of_euler_eq {R : Type*} [CommRing R] [NoZeroDivisors R]
    [CharZero R] {p : R[X]} {d : ℕ} {c : R}
    (h : Polynomial.X * p.derivative - (d : R[X]) * p = Polynomial.C c * Polynomial.X ^ d) :
    c = 0 ∧ p = Polynomial.C (p.coeff d) * Polynomial.X ^ d := by
  have hcoeff : ∀ m : ℕ, ((m : R) - (d : R)) * p.coeff m = if m = d then c else 0 := fun m ↦ by
    have hm := congrArg (fun q : R[X] ↦ q.coeff m) h
    have hnat : ((d : R[X]) * p).coeff m = (d : R) * p.coeff m := by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_sub, coeff_X_mul_derivative, hnat, Polynomial.coeff_C_mul_X_pow] at hm
    simpa [sub_mul] using hm
  refine ⟨by simpa using (hcoeff d).symm, ?_⟩
  ext m; rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hmd
  · subst hmd; rfl
  · have hm := hcoeff m
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hmd), mul_eq_zero] at hm
    exact hm.resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hmd))

/-- If `X ^ n ∣ C a * X ^ d` with `d < n`, then `C a * X ^ d = 0`. -/
lemma eq_zero_of_X_pow_dvd_C_mul_X_pow_of_lt {R : Type*} [CommRing R] {n d : ℕ} {a : R}
    (hdiv : Polynomial.X ^ n ∣ Polynomial.C a * Polynomial.X ^ d) (hd : d < n) :
    Polynomial.C a * Polynomial.X ^ d = 0 := by
  have ha : a = 0 := by simpa using Polynomial.X_pow_dvd_iff.mp hdiv d hd
  simp [ha]

end EulerODE

end Algebra.DModules

/-! ### 4. Hard Lefschetz Primitive Decomposition on Graded Algebras -/

namespace GradedAlgebra

section HardLefschetzPrimitive
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (n : ℕ)

/-- **Lefschetz Step Surjectivity Above Half-Degree**: under Hard Lefschetz with `𝒜 k = ⊥` for
`k > n`, every `x ∈ 𝒜 k` with `n < 2 * k` factors as `x = ℓ * y` with `y ∈ 𝒜 (k - 1)`. -/
theorem exists_mul_eq_of_lt_two_mul (hvan : ∀ k, n < k → 𝒜 k = ⊥) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 n hℓ) {k : ℕ} (hk : n < 2 * k) {x : A} (hx : x ∈ 𝒜 k) :
    ∃ y ∈ 𝒜 (k - 1), x = ℓ * y := by
  by_cases hkn : n < k
  · rw [hvan k hkn, Submodule.mem_bot] at hx
    exact ⟨0, (𝒜 (k - 1)).zero_mem, by simp [hx]⟩
  · have hx' : x ∈ 𝒜 (n - (n - k)) := by rwa [Nat.sub_sub_self (not_lt.mp hkn)]
    obtain ⟨u, hu⟩ := (hHL (n - k) (by omega)).2 ⟨x, hx'⟩
    have hu_val : ℓ ^ (n - 2 * (n - k)) * u.1 = x := congrArg Subtype.val hu
    refine ⟨ℓ ^ (2 * k - n - 1) * u.1, ?_, ?_⟩
    · have hmem := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (2 * k - n - 1)) u.2
      rwa [show 2 * k - n - 1 + (n - k) = k - 1 by omega] at hmem
    · rw [← hu_val, show n - 2 * (n - k) = (2 * k - n - 1) + 1 by omega, pow_succ', mul_assoc]

/-- Surjectivity of `lefschetzPredMap 𝒜 hℓ _` above half-degree (`n < 2 * k`). -/
theorem surjective_lefschetzPredMap_of_lt_two_mul (hvan : ∀ k, n < k → 𝒜 k = ⊥) {ℓ : A}
    {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 n hℓ) {k : ℕ} (hk : n < 2 * k) :
    Function.Surjective (lefschetzPredMap 𝒜 hℓ (by omega : 1 ≤ k)) := fun x ↦ by
  obtain ⟨y, hy, hxy⟩ := exists_mul_eq_of_lt_two_mul 𝒜 n hvan hHL hk x.2
  exact ⟨⟨y, hy⟩, Subtype.ext hxy.symm⟩

/-- **Hard Lefschetz Primitive Generation**: every `y ∈ 𝒜 l` belongs to the span of shifted
primitive subspaces `ℓ ^ j * P_ℓ^{l - j}` with `j ≤ l` and `2 * (l - j) ≤ n`. -/
theorem mem_iSup_pow_mul_kahlerPrimitive (hvan : ∀ k, n < k → 𝒜 k = ⊥) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 n hℓ) :
    ∀ (l : ℕ) {y : A}, y ∈ 𝒜 l →
      y ∈ ⨆ (j : ℕ) (_ : j ≤ l) (_ : 2 * (l - j) ≤ n),
        (kahlerPrimitive 𝒜 n ℓ (l - j)).map
          ((LinearMap.mulLeft K (ℓ ^ j)).comp (𝒜 (l - j)).subtype) := by
  let S : ℕ → Submodule K A := fun l ↦
    ⨆ (j : ℕ) (_ : j ≤ l) (_ : 2 * (l - j) ≤ n),
      (kahlerPrimitive 𝒜 n ℓ (l - j)).map ((LinearMap.mulLeft K (ℓ ^ j)).comp (𝒜 (l - j)).subtype)
  have hshift : ∀ (l : ℕ) {z : A}, z ∈ S l → ℓ * z ∈ S (l + 1) := fun l z hz ↦
    (iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun hm ↦
      Submodule.map_le_iff_le_comap.mpr fun p hp ↦ by
        change ℓ * (ℓ ^ j * p.1) ∈ S (l + 1)
        rw [← mul_assoc, ← pow_succ']
        exact Submodule.mem_iSup_of_mem (j + 1) <|
          Submodule.mem_iSup_of_mem (Nat.succ_le_succ hj) <|
          Submodule.mem_iSup_of_mem (by simpa using hm)
            ⟨⟨p.1, by rw [Nat.succ_sub_succ_eq_sub]; exact p.2⟩,
              by simpa [Nat.succ_sub_succ_eq_sub] using hp, rfl⟩ :
      S l ≤ Submodule.comap (LinearMap.mulLeft K ℓ) (S (l + 1))) hz
  intro l
  induction l with
  | zero =>
    intro y hy
    refine Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem le_rfl <|
      Submodule.mem_iSup_of_mem (Nat.zero_le n) ⟨⟨y, hy⟩, ?_, by simp⟩
    rw [kahlerPrimitive_zero_eq_top 𝒜 n (hvan (n + 1) (Nat.lt_succ_self n)) hℓ]; trivial
  | succ l ih =>
    intro y hy
    by_cases hgt : n < 2 * (l + 1)
    · obtain ⟨y', hy', rfl⟩ := exists_mul_eq_of_lt_two_mul 𝒜 n hvan hHL hgt hy
      exact hshift l (ih hy')
    · have hle : 2 * (l + 1) ≤ n := not_lt.mp hgt
      have hcompl := isCompl_map_mul_kahlerPrimitive 𝒜 n hHL (Nat.succ_le_succ (Nat.zero_le l)) hle
      have hmem : (⟨y, hy⟩ : 𝒜 (l + 1)) ∈
          LinearMap.range (lefschetzPredMap 𝒜 hℓ (Nat.succ_le_succ (Nat.zero_le l))) ⊔
            kahlerPrimitive 𝒜 n ℓ (l + 1) := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨_, ⟨w, rfl⟩, p, hp, hsum⟩ := Submodule.mem_sup.mp hmem
      rw [show y = ℓ * w.1 + p.1 from (congrArg Subtype.val hsum).symm]
      exact Submodule.add_mem _ (hshift l (ih w.2)) <|
        Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem (Nat.zero_le _) <|
        Submodule.mem_iSup_of_mem (by simpa using hle) ⟨p, hp, by simp⟩

/-- **Hard Lefschetz Primitive Decomposition Equality**: `𝒜 l` equals the supremum of shifted
primitive subspaces `ℓ ^ j * P_ℓ^{l - j}` with `j ≤ l` and `2 * (l - j) ≤ n`. -/
theorem eq_iSup_pow_mul_kahlerPrimitive (hvan : ∀ k, n < k → 𝒜 k = ⊥) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 n hℓ) (l : ℕ) :
    𝒜 l = ⨆ (j : ℕ) (_ : j ≤ l) (_ : 2 * (l - j) ≤ n),
      (kahlerPrimitive 𝒜 n ℓ (l - j)).map
        ((LinearMap.mulLeft K (ℓ ^ j)).comp (𝒜 (l - j)).subtype) := by
  refine le_antisymm (fun _ hy ↦ mem_iSup_pow_mul_kahlerPrimitive 𝒜 n hvan hHL l hy) <|
    iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun _ ↦ ?_
  rintro _ ⟨p, _, rfl⟩
  have hmem := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ j) p.2
  rwa [Nat.add_sub_of_le hj] at hmem

/-- Under Poincaré duality on a nontrivial graded algebra with `𝒜 0 = K · 1`, the top-degree
orientation `deg : 𝒜 n →ₗ[K] K` is bijective. -/
theorem bijective_deg_of_satisfiesPoincareDuality [Nontrivial A]
    (h0 : 𝒜 0 = Submodule.span K {(1 : A)}) {deg : 𝒜 n →ₗ[K] K}
    (hPD : SatisfiesPoincareDuality 𝒜 n deg) : Function.Bijective deg := by
  have hbij0 := hPD 0 (Nat.zero_le n)
  let one0 : 𝒜 0 := ⟨1, SetLike.GradedOne.one_mem⟩
  have hP1 : poincarePairing 𝒜 n deg 0 (Nat.zero_le n) one0 = deg := by ext v; simp [one0]
  have hdeg_ne : deg ≠ 0 := fun h0deg ↦ one_ne_zero <| congrArg Subtype.val <| hbij0.1 <|
    show poincarePairing 𝒜 n deg 0 (Nat.zero_le n) one0 =
        poincarePairing 𝒜 n deg 0 (Nat.zero_le n) 0 by rw [hP1, h0deg, map_zero]
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
    classical
    let b := Module.Basis.ofVectorSpace K (𝒜 n)
    obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv0 (b.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
    obtain ⟨x, hx⟩ := hbij0.2 (b.coord i)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show x.1 ∈ Submodule.span K {(1 : A)} by
      rw [← h0]; exact x.2)
    have hφ_eq : b.coord i = c • deg := by
      rw [← hx, show x = c • one0 from Subtype.ext hc.symm, map_smul, hP1]
    exact hi (by change b.coord i v = 0; rw [hφ_eq, LinearMap.smul_apply, hv, smul_zero])
  · obtain ⟨v, hv⟩ : ∃ v : 𝒜 n, deg v ≠ 0 := by
      by_contra hall; push Not at hall; exact hdeg_ne (LinearMap.ext hall)
    exact ⟨(r * (deg v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv,
      mul_one]⟩

end HardLefschetzPrimitive

end GradedAlgebra

/-! ### 5. Graded Euler–Lefschetz Pairing Constancy, Orthogonality, and Proportionality -/

namespace Algebra.DModules

section GradedEulerStep
variable {K A : Type*} [CommRing K] [IsDomain K] [CharZero K] [CommRing A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜] {n : ℕ} {ℓ : A}

/-- **Graded Euler Homogeneity & Lefschetz Adjointness (Step 1)**: any `K`-bilinear polynomial
pairing satisfying the graded Euler equation takes monomial values
`P x y = C ((P x y).coeff (k + l)) * X ^ (k + l)` and satisfies `P (ℓ * x) y = P x (ℓ * y)`. -/
theorem eq_C_mul_X_pow_and_mul_left_eq_mul_right
    (hvan : ∀ k, n < k → 𝒜 k = ⊥) (hℓ : ℓ ∈ 𝒜 1) (P : A →ₗ[K] A →ₗ[K] K[X])
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y)) :
    ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      P x y = Polynomial.C ((P x y).coeff (k + l)) * Polynomial.X ^ (k + l) ∧
        P (ℓ * x) y = P x (ℓ * y) := by
  have hind : ∀ (t : ℕ) {k l : ℕ} {x y : A}, 2 * n + 1 ≤ k + l + t → x ∈ 𝒜 k → y ∈ 𝒜 l →
      P x y = Polynomial.C ((P x y).coeff (k + l)) * Polynomial.X ^ (k + l) ∧
        P (ℓ * x) y = P x (ℓ * y) := by
    intro t
    induction t with
    | zero =>
      intro k l x y hkl hx hy
      rcases (show n < k ∨ n < l by omega) with hk | hl
      · rw [hvan k hk, Submodule.mem_bot] at hx; subst hx; simp
      · rw [hvan l hl, Submodule.mem_bot] at hy; subst hy; simp
    | succ t ih =>
      intro k l x y hkl hx hy
      have hℓx : ℓ * x ∈ 𝒜 (k + 1) := by
        simpa [Nat.add_comm] using SetLike.GradedMul.mul_mem hℓ hx
      have hℓy : ℓ * y ∈ 𝒜 (l + 1) := by
        simpa [Nat.add_comm] using SetLike.GradedMul.mul_mem hℓ hy
      have h1' : P (ℓ * x) y =
          Polynomial.C ((P (ℓ * x) y).coeff (k + l + 1)) * Polynomial.X ^ (k + l + 1) := by
        simpa [Nat.add_right_comm] using (ih (k := k + 1) (l := l) (by omega) hℓx hy).1
      have h2' : P x (ℓ * y) =
          Polynomial.C ((P x (ℓ * y)).coeff (k + l + 1)) * Polynomial.X ^ (k + l + 1) := by
        simpa [Nat.add_assoc] using (ih (k := k) (l := l + 1) (by omega) hx hℓy).1
      let c : K := (P (ℓ * x) y).coeff (k + l + 1) - (P x (ℓ * y)).coeff (k + l + 1)
      have hdiff : P (ℓ * x) y - P x (ℓ * y) = Polynomial.C c * Polynomial.X ^ (k + l + 1) := by
        rw [h1', h2', ← sub_mul, ← map_sub]
      have hode : Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y =
          Polynomial.C c * Polynomial.X ^ (k + l) :=
        mul_left_cancel₀ Polynomial.X_ne_zero <| by
          rw [heuler hx hy, hdiff, pow_succ', ← mul_assoc, mul_comm (Polynomial.C c), mul_assoc]
      obtain ⟨hc0, hp⟩ := eq_C_mul_X_pow_and_eq_zero_of_euler_eq hode
      exact ⟨hp, sub_eq_zero.mp (by rw [hdiff, hc0, map_zero, zero_mul])⟩
  intro k l x y hx hy
  exact hind (2 * n + 1) (by omega) hx hy

/-- Iterated Lefschetz self-adjointness `P (ℓ ^ r * x) y = P x (ℓ ^ r * y)` on homogeneous
elements. -/
theorem pow_mul_left_eq_mul_right_of_euler
    (hvan : ∀ k, n < k → 𝒜 k = ⊥) (hℓ : ℓ ∈ 𝒜 1) (P : A →ₗ[K] A →ₗ[K] K[X])
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y)) :
    ∀ (r : ℕ) {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l → P (ℓ ^ r * x) y = P x (ℓ ^ r * y) := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _; simp
  | succ r ih =>
    intro k l x y hx hy
    have hrx : ℓ ^ r * x ∈ 𝒜 (r + k) := SetLike.GradedMul.mul_mem
      (by have h := SetLike.pow_mem_graded r hℓ; rwa [smul_eq_mul, mul_one] at h) hx
    have hℓy : ℓ * y ∈ 𝒜 (l + 1) := by
      simpa [Nat.add_comm] using SetLike.GradedMul.mul_mem hℓ hy
    conv_lhs => rw [pow_succ', mul_assoc]
    rw [(eq_C_mul_X_pow_and_mul_left_eq_mul_right hvan hℓ P heuler hrx hy).2,
      ih hx hℓy, ← mul_assoc, ← pow_succ]

/-- **Sub-Top-Degree Vanishing (Step 2)**: with `X ^ n ∣ P x y`, `P x y = 0` for `k + l < n`. -/
theorem eq_zero_of_add_lt
    (hvan : ∀ k, n < k → 𝒜 k = ⊥) (hℓ : ℓ ∈ 𝒜 1) (P : A →ₗ[K] A →ₗ[K] K[X])
    (hdiv : ∀ x y : A, Polynomial.X ^ n ∣ P x y)
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y))
    {k l : ℕ} (hkl : k + l < n) {x y : A} (hx : x ∈ 𝒜 k) (hy : y ∈ 𝒜 l) : P x y = 0 := by
  have hp := (eq_C_mul_X_pow_and_mul_left_eq_mul_right hvan hℓ P heuler hx hy).1
  rw [hp]; exact eq_zero_of_X_pow_dvd_C_mul_X_pow_of_lt (hp ▸ hdiv x y) hkl

end GradedEulerStep

section GradedEulerConstancy
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜] {n : ℕ} {ℓ : A}

/-- **Super-Top-Degree Vanishing via Hard Lefschetz (Step 3)**: under Hard Lefschetz and the graded
Euler equation (without `X ^ n`-divisibility or signed symmetry), `P x y = 0` for `n < k + l`. -/
theorem eq_zero_of_lt_add
    (hvan : ∀ k, n < k → 𝒜 k = ⊥) {hℓ : ℓ ∈ 𝒜 1}
    (hHL : GradedAlgebra.SatisfiesHardLefschetz 𝒜 n hℓ) (P : A →ₗ[K] A →ₗ[K] K[X])
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y))
    {k l : ℕ} (hkl : n < k + l) {x y : A} (hx : x ∈ 𝒜 k) (hy : y ∈ 𝒜 l) : P x y = 0 := by
  have hadj := pow_mul_left_eq_mul_right_of_euler hvan hℓ P heuler
  have hy_prim := GradedAlgebra.mem_iSup_pow_mul_kahlerPrimitive 𝒜 n hvan hHL l hy
  suffices hker : (⨆ (j : ℕ) (_ : j ≤ l) (_ : 2 * (l - j) ≤ n),
      (GradedAlgebra.kahlerPrimitive 𝒜 n ℓ (l - j)).map
        ((LinearMap.mulLeft K (ℓ ^ j)).comp (𝒜 (l - j)).subtype)) ≤ LinearMap.ker (P x) from
    hker hy_prim
  refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun hm ↦
    Submodule.map_le_iff_le_comap.mpr fun p hp ↦ ?_
  change P x (ℓ ^ j * p.1) = 0
  rw [← hadj j hx p.2]
  have hkj : ℓ ^ j * x ∈ 𝒜 (k + j) := by
    simpa [Nat.add_comm] using
      SetLike.GradedMul.mul_mem (GradedAlgebra.pow_mem_of_mem_one 𝒜 hℓ j) hx
  by_cases hgt : n < k + j
  · rw [hvan (k + j) hgt, Submodule.mem_bot] at hkj; rw [hkj, map_zero, LinearMap.zero_apply]
  · let r : ℕ := n - (k + j)
    have hkj' : ℓ ^ j * x ∈ 𝒜 (n - r) := by rwa [show n - r = k + j by omega]
    obtain ⟨u, hu⟩ := (hHL r (by omega)).2 ⟨ℓ ^ j * x, hkj'⟩
    have hu_val : ℓ ^ (n - 2 * r) * u.1 = ℓ ^ j * x := congrArg Subtype.val hu
    rw [← hu_val, hadj (n - 2 * r) u.2 p.2]
    have hp0 : ℓ ^ (n - 2 * (l - j) + 1) * p.1 = 0 :=
      (GradedAlgebra.mem_kahlerPrimitive_iff 𝒜 n).mp hp
    rw [show n - 2 * r = (n - 2 * r - (n - 2 * (l - j) + 1)) + (n - 2 * (l - j) + 1) by omega,
      pow_add, mul_assoc, hp0, mul_zero, map_zero]

/-- **Graded Orthogonality**: `P x y = 0` whenever `x ∈ 𝒜 k`, `y ∈ 𝒜 l`, and `k + l ≠ n`. -/
theorem eq_zero_of_add_ne
    (hvan : ∀ k, n < k → 𝒜 k = ⊥) {hℓ : ℓ ∈ 𝒜 1}
    (hHL : GradedAlgebra.SatisfiesHardLefschetz 𝒜 n hℓ) (P : A →ₗ[K] A →ₗ[K] K[X])
    (hdiv : ∀ x y : A, Polynomial.X ^ n ∣ P x y)
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y))
    {k l : ℕ} (hne : k + l ≠ n) {x y : A} (hx : x ∈ 𝒜 k) (hy : y ∈ 𝒜 l) : P x y = 0 :=
  (lt_or_gt_of_ne hne).elim (fun h ↦ eq_zero_of_add_lt hvan hℓ P hdiv heuler h hx hy)
    (fun h ↦ eq_zero_of_lt_add hvan hHL P heuler h hx hy)

/-- **Graded Euler–Lefschetz Pairing Constancy (Step 4)**: if `⨆ k, 𝒜 k = ⊤`, then
`P x y = C ((P x y).coeff n) * X ^ n` for all `x, y : A`. -/
theorem eq_C_mul_X_pow_top
    (hgen : (⨆ k : ℕ, 𝒜 k) = ⊤) (hvan : ∀ k, n < k → 𝒜 k = ⊥) {hℓ : ℓ ∈ 𝒜 1}
    (hHL : GradedAlgebra.SatisfiesHardLefschetz 𝒜 n hℓ) (P : A →ₗ[K] A →ₗ[K] K[X])
    (hdiv : ∀ x y : A, Polynomial.X ^ n ∣ P x y)
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y)) (x y : A) :
    P x y = Polynomial.C ((P x y).coeff n) * Polynomial.X ^ n := by
  let Q : A →ₗ[K] A →ₗ[K] K[X] :=
    LinearMap.mk₂ K (fun u v ↦ P u v - Polynomial.C ((P u v).coeff n) * Polynomial.X ^ n)
      (fun _ _ _ ↦ by simp [map_add, add_mul]; abel)
      (fun c u v ↦ by
        simp only [map_smul, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          map_mul, smul_sub]
        rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc])
      (fun _ _ _ ↦ by simp [map_add, add_mul]; abel)
      (fun c u v ↦ by
        simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, smul_sub]
        rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc])
  have hQ_homog : ∀ {k l : ℕ} {u v : A}, u ∈ 𝒜 k → v ∈ 𝒜 l → Q u v = 0 := by
    intro k l u v hu hv
    change P u v - Polynomial.C ((P u v).coeff n) * Polynomial.X ^ n = 0
    by_cases hkl : k + l = n
    · have hp := (eq_C_mul_X_pow_and_mul_left_eq_mul_right hvan hℓ P heuler hu hv).1
      rw [hkl] at hp; exact sub_eq_zero.mpr hp
    · simp [eq_zero_of_add_ne hvan hHL P hdiv heuler hkl hu hv]
  have hQ_zero : Q x y = 0 := by
    have hle_left : (⨆ k : ℕ, 𝒜 k) ≤ LinearMap.ker Q := iSup_le fun k u hu ↦
      LinearMap.mem_ker.mpr <| LinearMap.ext fun v ↦
        (iSup_le fun l w hw ↦ hQ_homog hu hw : (⨆ l : ℕ, 𝒜 l) ≤ LinearMap.ker (Q u))
          (by rw [hgen]; trivial)
    have hQx : Q x = 0 := hle_left (by rw [hgen]; trivial)
    rw [hQx, LinearMap.zero_apply]
  exact sub_eq_zero.mp hQ_zero

end GradedEulerConstancy

section GradedAlgebraConstancy
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [GradedAlgebra 𝒜] {n : ℕ} {ℓ : A}

/-- Convenience specialization of `eq_C_mul_X_pow_top` for an internal `[GradedAlgebra 𝒜]`. -/
theorem eq_C_mul_X_pow_of_gradedAlgebra
    (hvan : ∀ k, n < k → 𝒜 k = ⊥) {hℓ : ℓ ∈ 𝒜 1}
    (hHL : GradedAlgebra.SatisfiesHardLefschetz 𝒜 n hℓ) (P : A →ₗ[K] A →ₗ[K] K[X])
    (hdiv : ∀ x y : A, Polynomial.X ^ n ∣ P x y)
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y)) (x y : A) :
    P x y = Polynomial.C ((P x y).coeff n) * Polynomial.X ^ n :=
  eq_C_mul_X_pow_top
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).mp
      (DirectSum.Decomposition.isInternal 𝒜)).2
    hvan hHL P hdiv heuler x y

end GradedAlgebraConstancy

section PoincareProportionality
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜] {n : ℕ}

/-- Weight-`n` signed symmetry of a `K`-bilinear polynomial pairing implies symmetry of its
degree-`n` residue `(P x y).coeff n`. -/
theorem residue_symm_of_signedSymm {P : A →ₗ[K] A →ₗ[K] K[X]}
    (hsym : ∀ x y : A, P x y = (-1 : K[X]) ^ n * zSignInvolution K (P y x)) (x y : A) :
    (P x y).coeff n = (P y x).coeff n := by
  rw [hsym x y, show (-1 : K[X]) ^ n = Polynomial.C ((-1 : K) ^ n) by simp,
    Polynomial.coeff_C_mul, coeff_zSignInvolution, ← mul_assoc, ← mul_pow]; simp

/-- **Proportionality to the Poincaré Pairing (Step 5a)**: if `deg : 𝒜 n →ₗ[K] K` is bijective and
`P` is multiplication-adjoint, then there exists a unique `c : K` with
`(P x.1 y.1).coeff n = c * poincarePairing 𝒜 n deg k hk x y`. -/
theorem existsUnique_residue_eq_mul_poincare (P : A →ₗ[K] A →ₗ[K] K[X])
    (deg : 𝒜 n →ₗ[K] K) (hdeg : Function.Bijective deg)
    (hmul : ∀ a x y : A, P (a * x) y = P x (a * y)) :
    ∃! c : K, ∀ (k : ℕ) (hk : k ≤ n) (x : 𝒜 k) (y : 𝒜 (n - k)),
      (P x.1 y.1).coeff n = c * GradedAlgebra.poincarePairing 𝒜 n deg k hk x y := by
  let e : 𝒜 n ≃ₗ[K] K := LinearEquiv.ofBijective deg hdeg
  let v : 𝒜 n := e.symm 1
  have hv_deg : deg v = 1 := e.apply_symm_apply 1
  have hw_eq : ∀ w : 𝒜 n, w = deg w • v := fun w ↦ e.injective <| by
    change deg w = deg (deg w • v); rw [map_smul, smul_eq_mul, hv_deg, mul_one]
  refine ⟨(P 1 v.1).coeff n, fun k hk x y ↦ ?_, fun c' hc' ↦ ?_⟩
  · let w : 𝒜 n := ⟨x.1 * y.1, GradedAlgebra.mul_mem_top_of_le 𝒜 n hk x.2 y.2⟩
    have hxy : x.1 * y.1 = deg w • v.1 := congrArg Subtype.val (hw_eq w)
    have hP : P x.1 y.1 = deg w • P 1 v.1 := by
      rw [show P x.1 y.1 = P 1 (x.1 * y.1) by simpa using hmul x.1 1 y.1, hxy, map_smul]
    rw [hP, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_comm]; rfl
  · have h0 := hc' 0 (Nat.zero_le n) ⟨1, SetLike.GradedOne.one_mem⟩ v
    have hpoinc : GradedAlgebra.poincarePairing 𝒜 n deg 0 (Nat.zero_le n)
        ⟨1, SetLike.GradedOne.one_mem⟩ v = 1 := by
      rw [GradedAlgebra.poincarePairing_apply]; simpa using hv_deg
    rw [hpoinc, mul_one] at h0; exact h0.symm

/-- **Full Constancy and Poincaré Proportionality (Step 5b)**: there exists a unique `c : K` such
that `P x y = C (c * poincarePairing 𝒜 n deg k hk x y) * X ^ n` for all complementary pairs. -/
theorem existsUnique_eq_C_mul_poincare_mul_X_pow [CharZero K] {ℓ : A}
    (hgen : (⨆ k : ℕ, 𝒜 k) = ⊤) (hvan : ∀ k, n < k → 𝒜 k = ⊥) {hℓ : ℓ ∈ 𝒜 1}
    (hHL : GradedAlgebra.SatisfiesHardLefschetz 𝒜 n hℓ) (P : A →ₗ[K] A →ₗ[K] K[X])
    (hdiv : ∀ x y : A, Polynomial.X ^ n ∣ P x y)
    (heuler : ∀ {k l : ℕ} {x y : A}, x ∈ 𝒜 k → y ∈ 𝒜 l →
      Polynomial.X * (Polynomial.X * (P x y).derivative - ((k + l : ℕ) : K[X]) * P x y) =
        P (ℓ * x) y - P x (ℓ * y))
    (deg : 𝒜 n →ₗ[K] K) (hdeg : Function.Bijective deg)
    (hmul : ∀ a x y : A, P (a * x) y = P x (a * y)) :
    ∃! c : K, ∀ (k : ℕ) (hk : k ≤ n) (x : 𝒜 k) (y : 𝒜 (n - k)),
      P x.1 y.1 =
        Polynomial.C (c * GradedAlgebra.poincarePairing 𝒜 n deg k hk x y) * Polynomial.X ^ n := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_residue_eq_mul_poincare P deg hdeg hmul
  refine ⟨c, fun k hk x y ↦ ?_, fun c' hc' ↦ huniq c' fun k hk x y ↦ ?_⟩
  · rw [eq_C_mul_X_pow_top hgen hvan hHL P hdiv heuler x.1 y.1, hc k hk x y]
  · have hcoeff := congrArg (fun p : K[X] ↦ p.coeff n) (hc' k hk x y)
    rw [Polynomial.coeff_C_mul_X_pow] at hcoeff; simpa using hcoeff

end PoincareProportionality

/-! ### 6. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma X_mul_derivative_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    Polynomial.X * (Polynomial.C a * Polynomial.X ^ d).derivative =
      ((d : ℕ) : R[X]) * (Polynomial.C a * Polynomial.X ^ d) := by
  ext m
  rw [coeff_X_mul_derivative, Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hm
  · subst hm; rfl
  · simp

/-- Standard weight-`n` `zSignInvolution K`-sesquilinear pairing `(p, q) ↦ p * ι(q) * X ^ n` on
the rank-`1` free `K[X]`-module `K[X]`. -/
noncomputable def monomialSesquilinearPairing (K : Type*) [CommRing K] (n : ℕ) :
    K[X] →ₗ[K[X]] K[X] →ₛₗ[(zSignInvolution K).toRingHom] K[X] where
  toFun p :=
    { toFun := fun q ↦ p * zSignInvolution K q * Polynomial.X ^ n
      map_add' := fun _ _ ↦ by simp [map_add, mul_add, add_mul]
      map_smul' := fun _ _ ↦ by
        simp only [zSignInvolution_toRingHom_apply, smul_eq_mul, map_mul]; ring }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    change (p₁ + p₂) * zSignInvolution K q * Polynomial.X ^ n =
      p₁ * zSignInvolution K q * Polynomial.X ^ n + p₂ * zSignInvolution K q * Polynomial.X ^ n
    ring
  map_smul' r p := LinearMap.ext fun q ↦ by
    change (r * p) * zSignInvolution K q * Polynomial.X ^ n =
      r * (p * zSignInvolution K q * Polynomial.X ^ n)
    ring

/-- Pointwise evaluation of `monomialSesquilinearPairing`. -/
lemma monomialSesquilinearPairing_apply (K : Type*) [CommRing K] (n : ℕ) (p q : K[X]) :
    monomialSesquilinearPairing K n p q = p * zSignInvolution K q * Polynomial.X ^ n := rfl

/-- `monomialSesquilinearPairing K n` is signed-symmetric of weight `n`. -/
theorem isSignedSymm_monomialSesquilinearPairing (K : Type*) [CommRing K] (n : ℕ) :
    IsSignedSymm (σ := (zSignInvolution K).toRingEquiv) n (monomialSesquilinearPairing K n) := by
  intro p q
  rw [monomialSesquilinearPairing_apply, zSignInvolution_toRingEquiv_apply,
    monomialSesquilinearPairing_apply, map_mul, map_mul, zSignInvolution_apply_apply,
    zSignInvolution_X_pow]
  have h1 : ((-1 : K[X]) ^ n) * ((-1 : K[X]) ^ n) = 1 := by rw [← mul_pow]; simp
  calc
    p * zSignInvolution K q * Polynomial.X ^ n
        = ((-1 : K[X]) ^ n * (-1 : K[X]) ^ n) * (p * zSignInvolution K q * Polynomial.X ^ n) := by
            rw [h1, one_mul]
    _ = (-1 : K[X]) ^ n * (zSignInvolution K q * p * ((-1 : K[X]) ^ n * Polynomial.X ^ n)) := by
            ring

/-- Every value of `monomialSesquilinearPairing K n` is divisible by `X ^ n`. -/
lemma X_pow_dvd_monomialSesquilinearPairing (K : Type*) [CommRing K] (n : ℕ) (p q : K[X]) :
    Polynomial.X ^ n ∣ monomialSesquilinearPairing K n p q := dvd_mul_left _ _

/-- `divXPowPairing` of `monomialSesquilinearPairing K n` is non-degenerate. -/
theorem isNonDegeneratePairing_divXPow_monomialSesquilinear (K : Type*) [CommRing K] (n : ℕ) :
    IsNonDegeneratePairing (σ := (zSignInvolution K).toRingEquiv)
      (divXPowPairing (monomialSesquilinearPairing K n) n
        (X_pow_dvd_monomialSesquilinearPairing K n)) := by
  have hdiv : ∀ p q : K[X],
      divXPowPairing (monomialSesquilinearPairing K n) n
        (X_pow_dvd_monomialSesquilinearPairing K n) p q = p * zSignInvolution K q := fun p q ↦ by
    ext m; rw [divXPowPairing_apply, coeff_divX_iter, monomialSesquilinearPairing_apply,
      mul_comm _ (Polynomial.X ^ n), Polynomial.coeff_X_pow_mul']; simp
  refine ⟨fun p₁ p₂ hEq ↦ ?_, fun φ ↦ ⟨φ 1, LinearMap.ext fun q ↦ ?_⟩⟩
  · have h1 := LinearMap.congr_fun hEq 1; rwa [hdiv, hdiv, map_one, mul_one, mul_one] at h1
  · rw [hdiv, show φ q = φ (q • (1 : K[X])) by rw [smul_eq_mul, mul_one], map_smulₛₗ,
      zSignInvolution_toRingHom_apply, smul_eq_mul, mul_comm]

/-- Non-vacuity and separation witnesses for `IsSignedSymm` and `IsNonDegeneratePairing` on
`ℚ[X]`. -/
theorem exists_rat_sesquilinear_witnesses :
    (IsSignedSymm (σ := (zSignInvolution ℚ).toRingEquiv) 1 (monomialSesquilinearPairing ℚ 1)) ∧
    (¬ IsSignedSymm (σ := (zSignInvolution ℚ).toRingEquiv) 0 (monomialSesquilinearPairing ℚ 1)) ∧
    (IsNonDegeneratePairing (σ := (zSignInvolution ℚ).toRingEquiv)
      (divXPowPairing (monomialSesquilinearPairing ℚ 1) 1
        (X_pow_dvd_monomialSesquilinearPairing ℚ 1))) ∧
    (¬ IsNonDegeneratePairing (σ := (zSignInvolution ℚ).toRingEquiv)
      (0 : ℚ[X] →ₗ[ℚ[X]] ℚ[X] →ₛₗ[(zSignInvolution ℚ).toRingHom] ℚ[X])) := by
  refine ⟨isSignedSymm_monomialSesquilinearPairing ℚ 1, ?_,
    isNonDegeneratePairing_divXPow_monomialSesquilinear ℚ 1, fun hnd ↦ zero_ne_one (hnd.1 rfl)⟩
  intro h0; have h1 := h0 1 1
  simp only [monomialSesquilinearPairing_apply, map_one, one_mul, pow_one, pow_zero,
    zSignInvolution_toRingEquiv_apply, zSignInvolution_X] at h1
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h1; norm_num at hcoeff

/-- Canonical Poincaré polynomial pairing `(x, y) ↦ C (coeff_d (x * y)) * X ^ d` on
`GradedAlgebra.TruncPoly K d`. -/
noncomputable def truncPolyResiduePairing (K : Type*) [Field K] (d : ℕ) :
    GradedAlgebra.TruncPoly K d →ₗ[K] GradedAlgebra.TruncPoly K d →ₗ[K] K[X] :=
  LinearMap.mk₂ K
    (fun x y ↦ Polynomial.C (GradedAlgebra.truncPolyCoeff K d d le_rfl (x * y)) * Polynomial.X ^ d)
    (fun _ _ _ ↦ by rw [add_mul, map_add, map_add, add_mul])
    (fun c x y ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul, map_mul, mul_assoc,
      ← Polynomial.smul_eq_C_mul])
    (fun _ _ _ ↦ by rw [mul_add, map_add, map_add, add_mul])
    (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul, map_mul, mul_assoc,
      ← Polynomial.smul_eq_C_mul])

/-- Pointwise evaluation of `truncPolyResiduePairing`. -/
@[simp, grind =] lemma truncPolyResiduePairing_apply (K : Type*) [Field K] (d : ℕ)
    (x y : GradedAlgebra.TruncPoly K d) :
    truncPolyResiduePairing K d x y =
      Polynomial.C (GradedAlgebra.truncPolyCoeff K d d le_rfl (x * y)) * Polynomial.X ^ d := rfl

private lemma truncPolyCoeff_eq_zero_of_mem_piece_ne {K : Type*} [Field K] {d m r : ℕ}
    (hr : r ≤ d) (hmr : m ≠ r) {z : GradedAlgebra.TruncPoly K d}
    (hz : z ∈ GradedAlgebra.truncPolyPiece K d m) :
    GradedAlgebra.truncPolyCoeff K d r hr z = 0 := by
  by_cases hmd : m ≤ d
  · obtain ⟨c, hc⟩ := (GradedAlgebra.truncPolyPieceEquiv K d m hmd).surjective ⟨z, hz⟩
    have hz_eq : z =
        (GradedAlgebra.truncPolyPieceEquiv K d m hmd c : GradedAlgebra.TruncPoly K d) :=
      (congrArg Subtype.val hc).symm
    rw [hz_eq, GradedAlgebra.coe_truncPolyPieceEquiv_apply, GradedAlgebra.truncPolyCoeff_mk,
      Polynomial.coeff_monomial_of_ne c hmr.symm]
  · rw [GradedAlgebra.truncPolyPiece_eq_bot_of_gt K d (not_le.mp hmd), Submodule.mem_bot] at hz
    rw [hz, map_zero]

/-- `truncPolyResiduePairing K d` satisfies `X ^ d`-divisibility, weight-`d` signed symmetry, the
graded Euler equation, multiplication-adjointness, and recovers the exact Poincaré pairing. -/
theorem truncPolyResiduePairing_spec (K : Type*) [Field K] (d : ℕ) :
    (∀ x y, Polynomial.X ^ d ∣ truncPolyResiduePairing K d x y) ∧
    (∀ x y, truncPolyResiduePairing K d x y =
      (-1 : K[X]) ^ d * zSignInvolution K (truncPolyResiduePairing K d y x)) ∧
    (∀ {k l : ℕ} {x y : GradedAlgebra.TruncPoly K d},
      x ∈ GradedAlgebra.truncPolyPiece K d k → y ∈ GradedAlgebra.truncPolyPiece K d l →
      Polynomial.X * (Polynomial.X * (truncPolyResiduePairing K d x y).derivative -
          ((k + l : ℕ) : K[X]) * truncPolyResiduePairing K d x y) =
        truncPolyResiduePairing K d (GradedAlgebra.truncPolyClass K d * x) y -
          truncPolyResiduePairing K d x (GradedAlgebra.truncPolyClass K d * y)) ∧
    (∀ a x y, truncPolyResiduePairing K d (a * x) y = truncPolyResiduePairing K d x (a * y)) ∧
    (∀ (k : ℕ) (hk : k ≤ d) (x : GradedAlgebra.truncPolyPiece K d k)
      (y : GradedAlgebra.truncPolyPiece K d (d - k)),
      (truncPolyResiduePairing K d x.1 y.1).coeff d =
        GradedAlgebra.poincarePairing (GradedAlgebra.truncPolyPiece K d) d
          (GradedAlgebra.truncPolyDeg K d) k hk x y) := by
  refine ⟨fun _ _ ↦ dvd_mul_left _ _, fun x y ↦ ?_, ?_, fun a x y ↦ ?_, fun k hk x y ↦ ?_⟩
  · rw [truncPolyResiduePairing_apply, truncPolyResiduePairing_apply, mul_comm y x,
      map_mul (zSignInvolution K), zSignInvolution_C, zSignInvolution_X_pow]
    have h1 : ((-1 : K[X]) ^ d) * ((-1 : K[X]) ^ d) = 1 := by rw [← mul_pow]; simp
    calc
      Polynomial.C _ * Polynomial.X ^ d
          = ((-1 : K[X]) ^ d * (-1 : K[X]) ^ d) * (Polynomial.C _ * Polynomial.X ^ d) := by
              rw [h1, one_mul]
      _ = (-1 : K[X]) ^ d * (Polynomial.C _ * ((-1 : K[X]) ^ d * Polynomial.X ^ d)) := by ring
  · intro k l x y hx hy
    have hrhs : truncPolyResiduePairing K d (GradedAlgebra.truncPolyClass K d * x) y -
        truncPolyResiduePairing K d x (GradedAlgebra.truncPolyClass K d * y) = 0 := by
      simp only [truncPolyResiduePairing_apply]
      rw [show GradedAlgebra.truncPolyClass K d * x * y =
          x * (GradedAlgebra.truncPolyClass K d * y) by ring, sub_self]
    rw [hrhs]
    by_cases hkl : k + l = d
    · rw [hkl, truncPolyResiduePairing_apply, X_mul_derivative_C_mul_X_pow, sub_self, mul_zero]
    · simp [truncPolyResiduePairing_apply,
        truncPolyCoeff_eq_zero_of_mem_piece_ne le_rfl hkl (SetLike.GradedMul.mul_mem hx hy)]
  · simp only [truncPolyResiduePairing_apply, show a * x * y = x * (a * y) by ring]
  · simp only [truncPolyResiduePairing_apply, Polynomial.coeff_C_mul_X_pow, ite_true,
      GradedAlgebra.poincarePairing_apply]; rfl

/-- Sharpness counterexample pairing `(x, y) ↦ C (coeff₀ x * coeff₀ y)` on `TruncPoly ℚ 2`
violating `X ^ 2`-divisibility while satisfying signed symmetry, Hard Lefschetz, and Euler ODE. -/
noncomputable def constDegZeroPairing :
    GradedAlgebra.TruncPoly ℚ 2 →ₗ[ℚ] GradedAlgebra.TruncPoly ℚ 2 →ₗ[ℚ] ℚ[X] :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ Polynomial.C
      (GradedAlgebra.truncPolyCoeff ℚ 2 0 (by omega) x *
        GradedAlgebra.truncPolyCoeff ℚ 2 0 (by omega) y))
    (fun _ _ _ ↦ by simp [map_add, add_mul])
    (fun c x y ↦ by
      simp only [map_smul, smul_eq_mul, mul_assoc, map_mul, ← Polynomial.smul_eq_C_mul])
    (fun _ _ _ ↦ by simp [map_add, mul_add])
    (fun c x y ↦ by
      simp only [map_smul, smul_eq_mul, mul_left_comm, map_mul, ← Polynomial.smul_eq_C_mul])

/-- Pointwise evaluation of `constDegZeroPairing`. -/
@[simp] lemma constDegZeroPairing_apply (x y : GradedAlgebra.TruncPoly ℚ 2) :
    constDegZeroPairing x y = Polynomial.C
      (GradedAlgebra.truncPolyCoeff ℚ 2 0 (by omega) x *
        GradedAlgebra.truncPolyCoeff ℚ 2 0 (by omega) y) := rfl

/-- **Divisibility Sharpness Counterexample**: `constDegZeroPairing` satisfies weight-`2` signed
symmetry and the graded Euler equation over `TruncPoly ℚ 2`, yet `constDegZeroPairing 1 1 = 1 ≠ 0`
despite `0 + 0 < 2`. -/
theorem constDegZeroPairing_sharpness :
    (∀ x y, constDegZeroPairing x y =
      (-1 : ℚ[X]) ^ 2 * zSignInvolution ℚ (constDegZeroPairing y x)) ∧
    (∀ {k l : ℕ} {x y : GradedAlgebra.TruncPoly ℚ 2},
      x ∈ GradedAlgebra.truncPolyPiece ℚ 2 k → y ∈ GradedAlgebra.truncPolyPiece ℚ 2 l →
      Polynomial.X * (Polynomial.X * (constDegZeroPairing x y).derivative -
          ((k + l : ℕ) : ℚ[X]) * constDegZeroPairing x y) =
        constDegZeroPairing (GradedAlgebra.truncPolyClass ℚ 2 * x) y -
          constDegZeroPairing x (GradedAlgebra.truncPolyClass ℚ 2 * y)) ∧
    (constDegZeroPairing 1 1 = 1 ∧ constDegZeroPairing 1 1 ≠ 0) ∧
    (¬ Polynomial.X ^ 2 ∣ constDegZeroPairing 1 1) := by
  have h11 : constDegZeroPairing 1 1 = 1 := by
    change Polynomial.C (GradedAlgebra.truncPolyCoeff ℚ 2 0 (by omega)
        (Ideal.Quotient.mk (GradedAlgebra.truncPolyIdeal ℚ 2) 1) *
      GradedAlgebra.truncPolyCoeff ℚ 2 0 (by omega)
        (Ideal.Quotient.mk (GradedAlgebra.truncPolyIdeal ℚ 2) 1)) = 1
    rw [GradedAlgebra.truncPolyCoeff_mk, AddMonoidAlgebra.coeff_one_zero, mul_one, map_one]
  refine ⟨fun x y ↦ ?_, ?_, ⟨h11, by rw [h11]; exact one_ne_zero⟩, ?_⟩
  · rw [constDegZeroPairing_apply, constDegZeroPairing_apply, zSignInvolution_C, neg_one_sq,
      one_mul, mul_comm]
  · intro k l x y hx hy
    have hℓx : GradedAlgebra.truncPolyClass ℚ 2 * x ∈ GradedAlgebra.truncPolyPiece ℚ 2 (k + 1) := by
      simpa [Nat.add_comm] using
        SetLike.GradedMul.mul_mem (GradedAlgebra.truncPolyClass_mem_one ℚ 2) hx
    have hℓy : GradedAlgebra.truncPolyClass ℚ 2 * y ∈ GradedAlgebra.truncPolyPiece ℚ 2 (l + 1) := by
      simpa [Nat.add_comm] using
        SetLike.GradedMul.mul_mem (GradedAlgebra.truncPolyClass_mem_one ℚ 2) hy
    have hr1 : constDegZeroPairing (GradedAlgebra.truncPolyClass ℚ 2 * x) y = 0 := by
      rw [constDegZeroPairing_apply,
        truncPolyCoeff_eq_zero_of_mem_piece_ne (by omega) (Nat.succ_ne_zero k) hℓx, zero_mul,
        map_zero]
    have hr2 : constDegZeroPairing x (GradedAlgebra.truncPolyClass ℚ 2 * y) = 0 := by
      rw [constDegZeroPairing_apply,
        truncPolyCoeff_eq_zero_of_mem_piece_ne (by omega) (Nat.succ_ne_zero l) hℓy, mul_zero,
        map_zero]
    rw [hr1, hr2, sub_zero]
    by_cases hkl : k = 0 ∧ l = 0
    · rcases hkl with ⟨rfl, rfl⟩
      rw [constDegZeroPairing_apply]; simp
    · have h0 : constDegZeroPairing x y = 0 := by
        rw [constDegZeroPairing_apply]
        by_cases hk : k = 0
        · rw [truncPolyCoeff_eq_zero_of_mem_piece_ne (by omega) (fun hl ↦ hkl ⟨hk, hl⟩) hy,
            mul_zero, map_zero]
        · rw [truncPolyCoeff_eq_zero_of_mem_piece_ne (by omega) hk hx, zero_mul, map_zero]
      simp [h0]
  · rw [h11, Polynomial.X_pow_dvd_iff]; intro h; have h0 := h 0 (by omega); norm_num at h0

/-- Sharpness counterexample pairing `(x, y) ↦ C (coeff₂ x * coeff₂ y) * X ^ 4` on `TruncPoly ℚ 2`
with `ℓ = 0`: satisfies `X ^ 2`-divisibility, signed symmetry, and Euler ODE, while failing Hard
Lefschetz and super-top-degree vanishing at `k = l = 2`. -/
noncomputable def topDegQuadPairing :
    GradedAlgebra.TruncPoly ℚ 2 →ₗ[ℚ] GradedAlgebra.TruncPoly ℚ 2 →ₗ[ℚ] ℚ[X] :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ Polynomial.C
      (GradedAlgebra.truncPolyCoeff ℚ 2 2 (by omega) x *
        GradedAlgebra.truncPolyCoeff ℚ 2 2 (by omega) y) * Polynomial.X ^ 4)
    (fun _ _ _ ↦ by simp [map_add, add_mul])
    (fun c x y ↦ by
      simp only [map_smul, smul_eq_mul, mul_assoc, map_mul]
      rw [← Polynomial.smul_eq_C_mul])
    (fun _ _ _ ↦ by simp [map_add, mul_add, add_mul])
    (fun c x y ↦ by
      simp only [map_smul, smul_eq_mul, mul_left_comm, map_mul]
      rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc])

/-- Pointwise evaluation of `topDegQuadPairing`. -/
@[simp] lemma topDegQuadPairing_apply (x y : GradedAlgebra.TruncPoly ℚ 2) :
    topDegQuadPairing x y = Polynomial.C
      (GradedAlgebra.truncPolyCoeff ℚ 2 2 (by omega) x *
        GradedAlgebra.truncPolyCoeff ℚ 2 2 (by omega) y) * Polynomial.X ^ 4 := rfl

/-- **Hard Lefschetz Sharpness Counterexample**: with `ℓ = 0`, `topDegQuadPairing` satisfies
`X ^ 2`-divisibility, weight-`2` signed symmetry, and the graded Euler equation, yet
`topDegQuadPairing (h ^ 2) (h ^ 2) = X ^ 4 ≠ 0` despite `2 + 2 > 2`. -/
theorem topDegQuadPairing_sharpness :
    (∀ x y, Polynomial.X ^ 2 ∣ topDegQuadPairing x y) ∧
    (∀ x y, topDegQuadPairing x y =
      (-1 : ℚ[X]) ^ 2 * zSignInvolution ℚ (topDegQuadPairing y x)) ∧
    (∀ {k l : ℕ} {x y : GradedAlgebra.TruncPoly ℚ 2},
      x ∈ GradedAlgebra.truncPolyPiece ℚ 2 k → y ∈ GradedAlgebra.truncPolyPiece ℚ 2 l →
      Polynomial.X * (Polynomial.X * (topDegQuadPairing x y).derivative -
          ((k + l : ℕ) : ℚ[X]) * topDegQuadPairing x y) =
        topDegQuadPairing (0 * x) y - topDegQuadPairing x (0 * y)) ∧
    (topDegQuadPairing (GradedAlgebra.truncPolyClass ℚ 2 ^ 2)
        (GradedAlgebra.truncPolyClass ℚ 2 ^ 2) = Polynomial.X ^ 4 ∧
      topDegQuadPairing (GradedAlgebra.truncPolyClass ℚ 2 ^ 2)
        (GradedAlgebra.truncPolyClass ℚ 2 ^ 2) ≠ 0) := by
  have h22 : topDegQuadPairing (GradedAlgebra.truncPolyClass ℚ 2 ^ 2)
      (GradedAlgebra.truncPolyClass ℚ 2 ^ 2) = Polynomial.X ^ 4 := by
    change Polynomial.C (GradedAlgebra.truncPolyCoeff ℚ 2 2 le_rfl
        (GradedAlgebra.truncPolyClass ℚ 2 ^ 2) *
      GradedAlgebra.truncPolyCoeff ℚ 2 2 le_rfl
        (GradedAlgebra.truncPolyClass ℚ 2 ^ 2)) * Polynomial.X ^ 4 = Polynomial.X ^ 4
    have hcoeff : GradedAlgebra.truncPolyCoeff ℚ 2 2 le_rfl
        (GradedAlgebra.truncPolyClass ℚ 2 ^ 2) = 1 := GradedAlgebra.truncPolyDeg_pow ℚ 2
    rw [hcoeff, mul_one, map_one, one_mul]
  refine ⟨fun _ _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _,
    fun x y ↦ ?_, ?_, ⟨h22, by rw [h22]; exact pow_ne_zero 4 Polynomial.X_ne_zero⟩⟩
  · change Polynomial.C _ * Polynomial.X ^ 4 =
      (-1 : ℚ[X]) ^ 2 * zSignInvolution ℚ (Polynomial.C _ * Polynomial.X ^ 4)
    rw [map_mul (zSignInvolution ℚ), zSignInvolution_C, zSignInvolution_X_pow, neg_one_sq,
      one_mul, show (-1 : ℚ[X]) ^ 4 = 1 by norm_num, one_mul,
      mul_comm (GradedAlgebra.truncPolyCoeff ℚ 2 2 _ y)]
  · intro k l x y hx hy
    simp only [zero_mul, map_zero, LinearMap.zero_apply, sub_self]
    by_cases hkl : k = 2 ∧ l = 2
    · rcases hkl with ⟨rfl, rfl⟩
      change Polynomial.X * (Polynomial.X * (Polynomial.C _ * Polynomial.X ^ 4).derivative -
        ((2 + 2 : ℕ) : ℚ[X]) * (Polynomial.C _ * Polynomial.X ^ 4)) = 0
      rw [X_mul_derivative_C_mul_X_pow, show (2 + 2 : ℕ) = 4 from rfl, sub_self, mul_zero]
    · have h0 : topDegQuadPairing x y = 0 := by
        change Polynomial.C _ * Polynomial.X ^ 4 = 0
        by_cases hk : k = 2
        · rw [truncPolyCoeff_eq_zero_of_mem_piece_ne le_rfl (fun hl ↦ hkl ⟨hk, hl⟩) hy,
            mul_zero, map_zero, zero_mul]
        · rw [truncPolyCoeff_eq_zero_of_mem_piece_ne le_rfl hk hx, zero_mul, map_zero, zero_mul]
      simp [h0]

end Witnesses

end Algebra.DModules
