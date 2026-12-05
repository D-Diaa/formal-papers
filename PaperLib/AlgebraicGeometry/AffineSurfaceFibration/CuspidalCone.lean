module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The Cuspidal Cubic and Hasse–Schmidt Trivialization of the Cuspidal Affine Cone

Arbitrary-characteristic algebra of the bivariate cuspidal cubic $X_0^2 - X_1^3 \in R[X_0, X_1]$
(`MvPolynomial.cuspidalCubic`) and the four-variable cuspidal affine cone
$W_0 W_1 + W_2^2 - W_3^3 = 0$ (`MvPolynomial.cuspidalConePoly`), culminating in Makar–Limanov
triviality of $R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ over every integral domain $R$.

## Main declarations

* `MvPolynomial.cuspidalCubic`, `MvPolynomial.map_cuspidalCubic`,
  `MvPolynomial.aeval_zero_cuspidalCubic`, `MvPolynomial.aeval_zero_pderiv_cuspidalCubic`,
  `MvPolynomial.ker_aeval_cube_sq_eq_span_cuspidalCubic`, `MvPolynomial.aeval_cube_sq_eq_zero_iff`,
  `MvPolynomial.cuspidalCubic_ne_zero`, `MvPolynomial.isPrime_span_cuspidalCubic`,
  `MvPolynomial.prime_cuspidalCubic`, `MvPolynomial.irreducible_cuspidalCubic`.
* `MvPolynomial.cuspidalConePoly`, `MvPolynomial.rename_swap_zero_one_cuspidalConePoly`,
  `MvPolynomial.cuspidalConeSwapAlgEquiv`, `MvPolynomial.cuspidalConeBaseAlgHom`,
  `MvPolynomial.exists_pow_mul_eq_cuspidalConeBaseAlgHom`.
* `MvPolynomial.cuspidalConeSqCoaction`, `MvPolynomial.cuspidalConeCubeCoaction`,
  `MvPolynomial.aeval_zero_comp_cuspidalConeSqCoaction`,
  `MvPolynomial.mapAlgHom_comp_cuspidalConeSqCoaction`,
  `MvPolynomial.aeval_zero_comp_cuspidalConeCubeCoaction`,
  `MvPolynomial.mapAlgHom_comp_cuspidalConeCubeCoaction`,
  `MvPolynomial.isLFI_ofPolyAlgHom_cuspidalConeSqCoaction`,
  `MvPolynomial.isLFI_ofPolyAlgHom_cuspidalConeCubeCoaction`.
* `MvPolynomial.cuspidalConeBaseAlgHom_injective`,
  `MvPolynomial.mem_nonZeroDivisors_mk_X_zero_cuspidalConePoly`,
  `MvPolynomial.isMakarLimanovTrivial_quotient_cuspidalConePoly`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. The bivariate cuspidal cubic in arbitrary characteristic -/

section CuspidalCubic
/-- The bivariate *cuspidal cubic* polynomial $X_0^2 - X_1^3 \in R[X_0, X_1]$ over a commutative
ring $R$. -/
noncomputable def cuspidalCubic (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 - X 1 ^ 3

/-- Definitional unfolding of `MvPolynomial.cuspidalCubic`. -/
theorem cuspidalCubic_def (R : Type*) [CommRing R] : cuspidalCubic R = X 0 ^ 2 - X 1 ^ 3 := rfl

/-- Scalar-ring functoriality of `MvPolynomial.cuspidalCubic` along any ring homomorphism. -/
@[simp, grind =] theorem map_cuspidalCubic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (cuspidalCubic R) = cuspidalCubic S := by simp [cuspidalCubic_def]

/-- Evaluation of `MvPolynomial.cuspidalCubic` at `v : Fin 2 → A` in a commutative `R`-algebra. -/
theorem aeval_cuspidalCubic {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (v : Fin 2 → A) :
    aeval v (cuspidalCubic R) = v 0 ^ 2 - v 1 ^ 3 := by simp [cuspidalCubic_def]

@[simp, grind =] theorem constantCoeff_cuspidalCubic (R : Type*) [CommRing R] :
    constantCoeff (cuspidalCubic R) = 0 := by simp [cuspidalCubic_def]

/-- `MvPolynomial.cuspidalCubic` vanishes at `(0, 0)` in any commutative `R`-algebra. -/
theorem aeval_zero_cuspidalCubic {R S : Type*} [CommRing R] [CommSemiring S] [Algebra R S] :
    aeval (0 : Fin 2 → S) (cuspidalCubic R) = 0 := by simp

/-- Partial derivative of `MvPolynomial.cuspidalCubic` with respect to $X_0$:
$\partial_0(X_0^2 - X_1^3) = 2 X_0$. -/
theorem pderiv_zero_cuspidalCubic (R : Type*) [CommRing R] :
    pderiv 0 (cuspidalCubic R) = 2 * X 0 := by
  have h2 : (X 0 ^ 2 : MvPolynomial (Fin 2) R) = X 0 * X 0 := sq (X 0)
  have h3 : (X 1 ^ 3 : MvPolynomial (Fin 2) R) = X 1 * (X 1 * X 1) := by ring
  rw [cuspidalCubic_def, h2, h3]; simp [Derivation.leibniz, two_mul]

/-- Partial derivative of `MvPolynomial.cuspidalCubic` with respect to $X_1$:
$\partial_1(X_0^2 - X_1^3) = -3 X_1^2$. -/
theorem pderiv_one_cuspidalCubic (R : Type*) [CommRing R] :
    pderiv 1 (cuspidalCubic R) = -3 * X 1 ^ 2 := by
  have h2 : (X 0 ^ 2 : MvPolynomial (Fin 2) R) = X 0 * X 0 := sq (X 0)
  have h3 : (X 1 ^ 3 : MvPolynomial (Fin 2) R) = X 1 * (X 1 * X 1) := by ring
  rw [cuspidalCubic_def, h2, h3]
  simp only [map_sub, Derivation.leibniz, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
  ring

@[simp, grind =] theorem constantCoeff_pderiv_cuspidalCubic (R : Type*) [CommRing R] (k : Fin 2) :
    constantCoeff (pderiv k (cuspidalCubic R)) = 0 := by
  fin_cases k
  · change constantCoeff (pderiv 0 (cuspidalCubic R)) = 0
    rw [pderiv_zero_cuspidalCubic]; simp
  · change constantCoeff (pderiv 1 (cuspidalCubic R)) = 0
    rw [pderiv_one_cuspidalCubic]; simp

/-- Both partial derivatives of `MvPolynomial.cuspidalCubic` vanish at `(0, 0)` in any commutative
`R`-algebra. -/
theorem aeval_zero_pderiv_cuspidalCubic {R S : Type*} [CommRing R] [CommSemiring S]
    [Algebra R S] (k : Fin 2) : aeval (0 : Fin 2 → S) (pderiv k (cuspidalCubic R)) = 0 := by simp

private lemma exists_mod_cuspidalCubic {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    ∃ p₀ p₁ : Polynomial R,
      P - (Polynomial.aeval (X 1) p₀ + Polynomial.aeval (X 1) p₁ * X 0) ∈
        Ideal.span {cuspidalCubic R} := by
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {cuspidalCubic R}
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨Polynomial.C r, 0, ?_⟩
    have h0 : C r - (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) (Polynomial.C r) +
        Polynomial.aeval (X 1) (0 : Polynomial R) * X 0) = 0 := by simp [algebraMap_eq]
    exact h0 ▸ I.zero_mem
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₀, p₁, hp⟩; rcases ih₂ with ⟨q₀, q₁, hq⟩
    refine ⟨p₀ + q₀, p₁ + q₁, ?_⟩
    have hsum : (P₁ + P₂) -
        (Polynomial.aeval (X 1) (p₀ + q₀) + Polynomial.aeval (X 1) (p₁ + q₁) * X 0) =
        (P₁ - (Polynomial.aeval (X 1) p₀ + Polynomial.aeval (X 1) p₁ * X 0)) +
          (P₂ - (Polynomial.aeval (X 1) q₀ + Polynomial.aeval (X 1) q₁ * X 0)) := by
      simp only [map_add]; ring
    exact hsum ▸ I.add_mem hp hq
  | mul_X P i ih =>
    rcases ih with ⟨p₀, p₁, hp⟩
    fin_cases i <;> dsimp only
    · refine ⟨p₁ * Polynomial.X ^ 3, p₀, ?_⟩
      have hmul : P * X 0 -
          (Polynomial.aeval (X 1) (p₁ * Polynomial.X ^ 3) + Polynomial.aeval (X 1) p₀ * X 0) =
          (P - (Polynomial.aeval (X 1) p₀ + Polynomial.aeval (X 1) p₁ * X 0)) * X 0 +
            Polynomial.aeval (X 1) p₁ * cuspidalCubic R := by
        simp only [map_mul, map_pow, Polynomial.aeval_X, cuspidalCubic_def]; ring
      exact hmul ▸ I.add_mem (I.mul_mem_right (X 0) hp)
        (I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _)))
    · refine ⟨p₀ * Polynomial.X, p₁ * Polynomial.X, ?_⟩
      have hmul : P * X 1 -
          (Polynomial.aeval (X 1) (p₀ * Polynomial.X) +
            Polynomial.aeval (X 1) (p₁ * Polynomial.X) * X 0) =
          (P - (Polynomial.aeval (X 1) p₀ + Polynomial.aeval (X 1) p₁ * X 0)) * X 1 := by
        simp only [map_mul, Polynomial.aeval_X]; ring
      exact hmul ▸ I.mul_mem_right (X 1) hp

private lemma aeval_X_sq_monomial {R : Type*} [CommRing R] (m : ℕ) (a : R) :
    Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) (Polynomial.monomial m a) =
      Polynomial.monomial (2 * m) a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.algebraMap_eq, Polynomial.aeval_X, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma coeff_two_mul_aeval_X_sq {R : Type*} [CommRing R] (p : Polynomial R) (k : ℕ) :
    (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) p).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial m a =>
    rw [aeval_X_sq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hmk : m = k <;> simp [hmk]

private lemma coeff_two_mul_add_one_aeval_X_sq {R : Type*} [CommRing R] (p : Polynomial R)
    (k : ℕ) :
    (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) p).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial m a =>
    rw [aeval_X_sq_monomial, Polynomial.coeff_monomial_apply, ite_eq_right_iff]; omega

private lemma coeff_two_mul_aeval_X_sq_mul_X_cube {R : Type*} [CommRing R] (p : Polynomial R)
    (k : ℕ) :
    (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) p *
      Polynomial.X ^ 3).coeff (2 * k) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, add_mul, ih₁, ih₂]
  | monomial m a =>
    rw [aeval_X_sq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply, ite_eq_right_iff]
    omega

/-- Over every commutative ring $R$, the kernel of the $R$-algebra parameterization
$R[X_0, X_1] \to R[T]$ sending $X_0 \mapsto T^3$ and $X_1 \mapsto T^2$ equals the principal ideal
$(X_0^2 - X_1^3)$ generated by `MvPolynomial.cuspidalCubic R`. -/
theorem ker_aeval_cube_sq_eq_span_cuspidalCubic (R : Type*) [CommRing R] :
    RingHom.ker (aeval ![Polynomial.X ^ 3, Polynomial.X ^ 2] :
      MvPolynomial (Fin 2) R →ₐ[R] Polynomial R).toRingHom =
      Ideal.span {cuspidalCubic R} := by
  let ψ : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R := aeval ![Polynomial.X ^ 3, Polynomial.X ^ 2]
  have hspan_le : Ideal.span {cuspidalCubic R} ≤ RingHom.ker ψ.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change ψ (cuspidalCubic R) = 0
    rw [aeval_cuspidalCubic]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine le_antisymm (fun P hP ↦ ?_) hspan_le
  rcases exists_mod_cuspidalCubic P with ⟨p₀, p₁, hmod⟩
  have hψ_mod : ψ (P - (Polynomial.aeval (X 1) p₀ + Polynomial.aeval (X 1) p₁ * X 0)) = 0 :=
    hspan_le hmod
  have hψ_P : ψ P = 0 := hP
  have hψ_comp : ψ.comp (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R)) =
      Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) :=
    Polynomial.algHom_ext (by simp [ψ])
  have hrel : Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) p₀ +
      Polynomial.aeval (Polynomial.X ^ 2 : Polynomial R) p₁ * Polynomial.X ^ 3 = 0 := by
    have hsub : ψ (Polynomial.aeval (X 1) p₀ + Polynomial.aeval (X 1) p₁ * X 0) = 0 := by
      rw [map_sub, hψ_P, zero_sub, neg_eq_zero] at hψ_mod; exact hψ_mod
    simpa only [map_add, map_mul, ← AlgHom.comp_apply, hψ_comp, ψ, aeval_X,
      Matrix.cons_val_zero] using hsub
  have hp₀ : p₀ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    change p₀.coeff k = 0
    simpa [coeff_two_mul_aeval_X_sq, coeff_two_mul_aeval_X_sq_mul_X_cube] using
      congr_arg (fun q : Polynomial R ↦ q.coeff (2 * k)) hrel
  have hp₁ : p₁ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    change p₁.coeff k = 0
    have hodd : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
    have hc := congr_arg (fun q : Polynomial R ↦ q.coeff (2 * k + 3)) hrel
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X_pow,
      coeff_two_mul_aeval_X_sq, hodd, coeff_two_mul_add_one_aeval_X_sq, zero_add] at hc
    exact hc
  simpa [hp₀, hp₁] using hmod

/-- Over every commutative ring $R$, $P \in R[X_0, X_1]$ vanishes under
$X_0 \mapsto T^3, X_1 \mapsto T^2$ if and only if $X_0^2 - X_1^3 \mid P$. -/
theorem aeval_cube_sq_eq_zero_iff {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R} :
    aeval (![Polynomial.X ^ 3, Polynomial.X ^ 2] : Fin 2 → Polynomial R) P = 0 ↔
      cuspidalCubic R ∣ P := by
  rw [← Ideal.mem_span_singleton, ← ker_aeval_cube_sq_eq_span_cuspidalCubic R]; rfl

/-- Over any nontrivial commutative ring $R$, `MvPolynomial.cuspidalCubic R` is nonzero. -/
theorem cuspidalCubic_ne_zero {R : Type*} [CommRing R] [Nontrivial R] : cuspidalCubic R ≠ 0 := by
  intro h0; have hev := congr_arg (aeval ![(1 : R), 0]) h0; simp [cuspidalCubic_def] at hev

/-- Over any integral domain $R$ of arbitrary characteristic, `(Ideal.span {cuspidalCubic R})` is
prime in `MvPolynomial (Fin 2) R`. -/
theorem isPrime_span_cuspidalCubic {R : Type*} [CommRing R] [IsDomain R] :
    (Ideal.span {cuspidalCubic R}).IsPrime := by
  rw [← ker_aeval_cube_sq_eq_span_cuspidalCubic R]; exact RingHom.ker_isPrime _

/-- Over any integral domain $R$ of arbitrary characteristic, `MvPolynomial.cuspidalCubic R` is a
prime element of `MvPolynomial (Fin 2) R`. -/
theorem prime_cuspidalCubic {R : Type*} [CommRing R] [IsDomain R] : Prime (cuspidalCubic R) :=
  (Ideal.span_singleton_prime cuspidalCubic_ne_zero).mp isPrime_span_cuspidalCubic

/-- Over any integral domain $R$ of arbitrary characteristic, `MvPolynomial.cuspidalCubic R` is
irreducible in `MvPolynomial (Fin 2) R`. -/
theorem irreducible_cuspidalCubic {R : Type*} [CommRing R] [IsDomain R] :
    Irreducible (cuspidalCubic R) := prime_cuspidalCubic.irreducible

end CuspidalCubic

/-! ### 2. The cuspidal affine cone and its Hasse–Schmidt polynomial coactions -/

section CuspidalCone
/-- The four-variable *cuspidal affine cone* polynomial
$W_0 W_1 + W_2^2 - W_3^3 \in R[W_0, W_1, W_2, W_3]$ over a commutative ring $R$. -/
noncomputable def cuspidalConePoly (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  X 0 * X 1 + X 2 ^ 2 - X 3 ^ 3

/-- Definitional unfolding of `MvPolynomial.cuspidalConePoly`. -/
theorem cuspidalConePoly_def (R : Type*) [CommRing R] :
    cuspidalConePoly R = X 0 * X 1 + X 2 ^ 2 - X 3 ^ 3 := rfl

/-- Scalar-ring functoriality of `MvPolynomial.cuspidalConePoly` along any ring homomorphism. -/
@[simp, grind =] theorem map_cuspidalConePoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : map φ (cuspidalConePoly R) = cuspidalConePoly S := by
  simp [cuspidalConePoly_def]

/-- Evaluation of `MvPolynomial.cuspidalConePoly` at `v : Fin 4 → A` over $R$. -/
theorem aeval_cuspidalConePoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (v : Fin 4 → A) : aeval v (cuspidalConePoly R) = v 0 * v 1 + v 2 ^ 2 - v 3 ^ 3 := by
  simp [cuspidalConePoly_def]

@[simp, grind =] theorem constantCoeff_cuspidalConePoly (R : Type*) [CommRing R] :
    constantCoeff (cuspidalConePoly R) = 0 := by simp [cuspidalConePoly_def]

/-- `MvPolynomial.cuspidalConePoly` vanishes at `(0, 0, 0, 0)` in any commutative `R`-algebra. -/
theorem aeval_zero_cuspidalConePoly {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A] :
    aeval (0 : Fin 4 → A) (cuspidalConePoly R) = 0 := by simp

/-- Symmetry of `MvPolynomial.cuspidalConePoly` under swapping $W_0 \leftrightarrow W_1$. -/
@[simp, grind =] theorem rename_swap_zero_one_cuspidalConePoly {R : Type*} [CommRing R] :
    rename (Equiv.swap 0 1) (cuspidalConePoly R) = cuspidalConePoly R := by
  simp only [cuspidalConePoly_def, map_sub, map_add, map_mul, map_pow, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
  ring

/-- Over any nontrivial commutative ring $R$, `MvPolynomial.cuspidalConePoly R` is nonzero. -/
theorem cuspidalConePoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    cuspidalConePoly R ≠ 0 := by
  intro h0; have hev := congr_arg (aeval ![(0 : R), 0, 1, 0]) h0; simp [cuspidalConePoly_def] at hev

private lemma mk_cuspidalConePoly_relation {R : Type*} [CommRing R] :
    Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0) *
        Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1) +
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2) ^ 2 -
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3) ^ 3 = 0 := by
  rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_sub, ← cuspidalConePoly_def]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private lemma lift_cuspidalConeQuot_cond {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (φ : MvPolynomial (Fin 4) R →ₐ[R] B) (hφ : φ (cuspidalConePoly R) = 0)
    (a : MvPolynomial (Fin 4) R) (ha : a ∈ Ideal.span {cuspidalConePoly R}) : φ a = 0 := by
  rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩; rw [map_mul, hφ, zero_mul]

private lemma cuspidalConeQuot_algHom_ext {R B : Type*} [CommRing R] [Semiring B] [Algebra R B]
    {f g : (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R] B}
    (h0 : f (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) =
      g (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)))
    (h1 : f (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) =
      g (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)))
    (h2 : f (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) =
      g (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)))
    (h3 : f (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) =
      g (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3))) : f = g := by
  have hcomp : f.comp (Ideal.Quotient.mkₐ R (Ideal.span {cuspidalConePoly R})) =
      g.comp (Ideal.Quotient.mkₐ R (Ideal.span {cuspidalConePoly R})) :=
    algHom_ext fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3]
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; exact AlgHom.congr_fun hcomp p

/-- Over any nontrivial commutative ring $R$, the cuspidal cone coordinate algebra
$R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ is nontrivial. -/
instance instNontrivialQuotientCuspidalConePoly {R : Type*} [CommRing R] [Nontrivial R] :
    Nontrivial (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) := by
  let ev₀ : (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R] R :=
    Ideal.Quotient.liftₐ (Ideal.span {cuspidalConePoly R}) (aeval (0 : Fin 4 → R))
      (lift_cuspidalConeQuot_cond _ (aeval_zero_cuspidalConePoly (A := R)))
  exact ev₀.toRingHom.domain_nontrivial

/-- The involutive $R$-algebra automorphism of $R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$
exchanging $w_0 \leftrightarrow w_1$ and fixing $w_2, w_3$. -/
noncomputable def cuspidalConeSwapAlgEquiv (R : Type*) [CommRing R] :
    (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) ≃ₐ[R]
      (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) :=
  let I := Ideal.span {cuspidalConePoly R}
  let s : (MvPolynomial (Fin 4) R ⧸ I) →ₐ[R] (MvPolynomial (Fin 4) R ⧸ I) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R I).comp (rename (Equiv.swap 0 1)))
      (fun a ha ↦ by
        rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
        rw [map_mul, AlgHom.comp_apply, rename_swap_zero_one_cuspidalConePoly,
          Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])
  have hs : s.comp s = AlgHom.id R (MvPolynomial (Fin 4) R ⧸ I) := by
    have hcomp : (s.comp s).comp (Ideal.Quotient.mkₐ R I) =
        (AlgHom.id R _).comp (Ideal.Quotient.mkₐ R I) :=
      algHom_ext fun i ↦ by
        change Ideal.Quotient.mk I (rename (Equiv.swap 0 1) (rename (Equiv.swap 0 1) (X i))) =
          Ideal.Quotient.mk I (X i)
        simp [Equiv.swap_apply_self]
    ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; exact AlgHom.congr_fun hcomp p
  AlgEquiv.ofAlgHom s s hs hs

/-- Definitional characterization of `MvPolynomial.cuspidalConeSwapAlgEquiv` on residue classes. -/
theorem cuspidalConeSwapAlgEquiv_def (R : Type*) [CommRing R] (P : MvPolynomial (Fin 4) R) :
    cuspidalConeSwapAlgEquiv R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) P) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (rename (Equiv.swap 0 1) P) := rfl

@[simp, grind =] theorem cuspidalConeSwapAlgEquiv_mk {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 4) R) :
    cuspidalConeSwapAlgEquiv R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) P) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (rename (Equiv.swap 0 1) P) := rfl

@[simp, grind =] theorem cuspidalConeSwapAlgEquiv_symm (R : Type*) [CommRing R] :
    (cuspidalConeSwapAlgEquiv R).symm = cuspidalConeSwapAlgEquiv R := rfl

@[simp, grind =] theorem cuspidalConeSwapAlgEquiv_apply_apply {R : Type*} [CommRing R]
    (b : MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) :
    cuspidalConeSwapAlgEquiv R (cuspidalConeSwapAlgEquiv R b) = b :=
  (cuspidalConeSwapAlgEquiv R).symm_apply_apply b

/-- The canonical $R$-algebra homomorphism $R[U_0, U_2, U_3] \to C_R$ sending
$(U_0, U_2, U_3) \mapsto (w_0, w_2, w_3)$ inside
$C_R = R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$. -/
noncomputable def cuspidalConeBaseAlgHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R} :=
  (Ideal.Quotient.mkₐ R (Ideal.span {cuspidalConePoly R})).comp (rename ![0, 2, 3])

/-- Definitional unfolding of `MvPolynomial.cuspidalConeBaseAlgHom`. -/
theorem cuspidalConeBaseAlgHom_def (R : Type*) [CommRing R] :
    cuspidalConeBaseAlgHom R =
      (Ideal.Quotient.mkₐ R (Ideal.span {cuspidalConePoly R})).comp (rename ![0, 2, 3]) := rfl

@[simp, grind =] theorem cuspidalConeBaseAlgHom_X_zero {R : Type*} [CommRing R] :
    cuspidalConeBaseAlgHom R (X 0) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0) := by
  simp [cuspidalConeBaseAlgHom_def]

@[simp, grind =] theorem cuspidalConeBaseAlgHom_X_one {R : Type*} [CommRing R] :
    cuspidalConeBaseAlgHom R (X 1) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2) := by
  simp [cuspidalConeBaseAlgHom_def]

@[simp, grind =] theorem cuspidalConeBaseAlgHom_X_two {R : Type*} [CommRing R] :
    cuspidalConeBaseAlgHom R (X 2) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3) := by
  simp [cuspidalConeBaseAlgHom_def]

/-- Clearing $w_0^N$-denominators in $C_R = R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ over
any commutative ring $R$: every element $b \in C_R$ satisfies $w_0^N b \in R[w_0, w_2, w_3]$ for
some $N \in \mathbb{N}$. -/
theorem exists_pow_mul_eq_cuspidalConeBaseAlgHom {R : Type*} [CommRing R]
    (b : MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) :
    ∃ (N : ℕ) (Q : MvPolynomial (Fin 3) R),
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0) ^ N * b =
        cuspidalConeBaseAlgHom R Q := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
  let I := Ideal.span {cuspidalConePoly R}
  let w : Fin 4 → MvPolynomial (Fin 4) R ⧸ I := fun i ↦ Ideal.Quotient.mk I (X i)
  have hw01 : w 0 * w 1 = cuspidalConeBaseAlgHom R (X 2 ^ 3 - X 1 ^ 2) := by
    have hrel : w 0 * w 1 + w 2 ^ 2 - w 3 ^ 3 = 0 := mk_cuspidalConePoly_relation
    simp only [map_sub, map_pow, cuspidalConeBaseAlgHom_X_one, cuspidalConeBaseAlgHom_X_two]
    linear_combination hrel
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, C r, ?_⟩
    rw [pow_zero, one_mul, ← algebraMap_eq, ← algebraMap_eq]
    exact (AlgHom.commutes (cuspidalConeBaseAlgHom R) r).symm
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, Q₁, h₁⟩; rcases ih₂ with ⟨N₂, Q₂, h₂⟩
    refine ⟨N₁ + N₂, X 0 ^ N₂ * Q₁ + X 0 ^ N₁ * Q₂, ?_⟩
    calc w 0 ^ (N₁ + N₂) * Ideal.Quotient.mk I (P₁ + P₂)
        = w 0 ^ N₂ * (w 0 ^ N₁ * Ideal.Quotient.mk I P₁) +
            w 0 ^ N₁ * (w 0 ^ N₂ * Ideal.Quotient.mk I P₂) := by rw [map_add]; ring
      _ = cuspidalConeBaseAlgHom R (X 0 ^ N₂ * Q₁ + X 0 ^ N₁ * Q₂) := by
          rw [h₁, h₂]; simp [w, I]
  | mul_X P i ih =>
    rcases ih with ⟨N, Q, hQ⟩
    fin_cases i <;> dsimp only
    · refine ⟨N, Q * X 0, ?_⟩
      change w 0 ^ N * Ideal.Quotient.mk I (P * X 0) = cuspidalConeBaseAlgHom R (Q * X 0)
      rw [map_mul, ← mul_assoc, hQ, map_mul, cuspidalConeBaseAlgHom_X_zero]
    · refine ⟨N + 1, Q * (X 2 ^ 3 - X 1 ^ 2), ?_⟩
      change w 0 ^ (N + 1) * Ideal.Quotient.mk I (P * X 1) =
        cuspidalConeBaseAlgHom R (Q * (X 2 ^ 3 - X 1 ^ 2))
      calc w 0 ^ (N + 1) * Ideal.Quotient.mk I (P * X 1)
          = (w 0 ^ N * Ideal.Quotient.mk I P) * (w 0 * w 1) := by rw [map_mul]; ring
        _ = cuspidalConeBaseAlgHom R (Q * (X 2 ^ 3 - X 1 ^ 2)) := by rw [hQ, hw01, map_mul]
    · refine ⟨N, Q * X 1, ?_⟩
      change w 0 ^ N * Ideal.Quotient.mk I (P * X 2) = cuspidalConeBaseAlgHom R (Q * X 1)
      rw [map_mul, ← mul_assoc, hQ, map_mul, cuspidalConeBaseAlgHom_X_one]
    · refine ⟨N, Q * X 2, ?_⟩
      change w 0 ^ N * Ideal.Quotient.mk I (P * X 3) = cuspidalConeBaseAlgHom R (Q * X 2)
      rw [map_mul, ← mul_assoc, hQ, map_mul, cuspidalConeBaseAlgHom_X_two]

/-- The quadratic division-free Hasse–Schmidt polynomial coaction $\Phi_2 \colon C_R \to C_R[T]$
on $C_R = R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ over any commutative ring $R$,
sending $(w_0, w_1, w_2, w_3) \mapsto (w_0,\, w_1 - 2 w_2 T - w_0 T^2,\, w_2 + w_0 T,\, w_3)$. -/
noncomputable def cuspidalConeSqCoaction (R : Type*) [CommRing R] :
    (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R]
      Polynomial (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) :=
  let I := Ideal.span {cuspidalConePoly R}
  let w : Fin 4 → MvPolynomial (Fin 4) R ⧸ I := fun i ↦ Ideal.Quotient.mk I (X i)
  let v : Fin 4 → Polynomial (MvPolynomial (Fin 4) R ⧸ I) :=
    ![Polynomial.C (w 0),
      Polynomial.C (w 1) - 2 * Polynomial.C (w 2) * Polynomial.X -
        Polynomial.C (w 0) * Polynomial.X ^ 2,
      Polynomial.C (w 2) + Polynomial.C (w 0) * Polynomial.X, Polynomial.C (w 3)]
  Ideal.Quotient.liftₐ I (aeval v) fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
    have hrel : w 0 * w 1 + w 2 ^ 2 - w 3 ^ 3 = 0 := by
      dsimp only [w]
      rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_sub, ← cuspidalConePoly_def]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hpoly : ∀ (A : Type _) [CommRing A] (a₀ a₁ a₂ a₃ : A),
        Polynomial.C a₀ * (Polynomial.C a₁ - 2 * Polynomial.C a₂ * Polynomial.X -
            Polynomial.C a₀ * Polynomial.X ^ 2) +
          (Polynomial.C a₂ + Polynomial.C a₀ * Polynomial.X) ^ 2 - Polynomial.C a₃ ^ 3 =
          Polynomial.C (a₀ * a₁ + a₂ ^ 2 - a₃ ^ 3) := fun A _ a₀ a₁ a₂ a₃ ↦ by
      simp only [map_sub, map_add, map_mul, map_pow]; ring
    have hv : aeval v (cuspidalConePoly R) = Polynomial.C (w 0 * w 1 + w 2 ^ 2 - w 3 ^ 3) := by
      rw [aeval_cuspidalConePoly v]
      exact hpoly _ (w 0) (w 1) (w 2) (w 3)
    rw [map_mul, hv, hrel, map_zero, zero_mul]

/-- Definitional evaluation of `MvPolynomial.cuspidalConeSqCoaction` on residue classes. -/
theorem cuspidalConeSqCoaction_def (R : Type*) [CommRing R] (P : MvPolynomial (Fin 4) R) :
    cuspidalConeSqCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) P) =
      aeval ![Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)),
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) -
          2 * Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) *
            Polynomial.X -
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
            Polynomial.X ^ 2,
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) +
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) * Polynomial.X,
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3))] P := rfl

@[simp, grind =] theorem cuspidalConeSqCoaction_mk_X_zero {R : Type*} [CommRing R] :
    cuspidalConeSqCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) := by
  simp [cuspidalConeSqCoaction_def]

@[simp, grind =] theorem cuspidalConeSqCoaction_mk_X_one {R : Type*} [CommRing R] :
    cuspidalConeSqCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) -
        2 * Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) *
          Polynomial.X -
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
          Polynomial.X ^ 2 := by simp [cuspidalConeSqCoaction_def]

@[simp, grind =] theorem cuspidalConeSqCoaction_mk_X_two {R : Type*} [CommRing R] :
    cuspidalConeSqCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) +
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
          Polynomial.X := by simp [cuspidalConeSqCoaction_def]

@[simp, grind =] theorem cuspidalConeSqCoaction_mk_X_three {R : Type*} [CommRing R] :
    cuspidalConeSqCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) := by
  simp [cuspidalConeSqCoaction_def]

/-- Counit normalization $\mathrm{ev}_0 \circ \Phi_2 = \mathrm{id}_{C_R}$ for
`MvPolynomial.cuspidalConeSqCoaction` over every commutative ring $R$. -/
theorem aeval_zero_comp_cuspidalConeSqCoaction (R : Type*) [CommRing R] :
    ((Polynomial.aeval
      (0 : MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R})).restrictScalars R).comp
        (cuspidalConeSqCoaction R) =
      AlgHom.id R (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) := by
  refine cuspidalConeQuot_algHom_ext (by simp) (by simp) (by simp) (by simp)

private lemma mapAlgHom_apply_linear_shift {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Φ : A →ₐ[R] Polynomial A) {w₀ w : A} (h0 : Φ w₀ = Polynomial.C w₀)
    (hw : Φ w = Polynomial.C w + Polynomial.C w₀ * Polynomial.X) :
    (Polynomial.mapAlgHom Φ) (Φ w) = Algebra.polyComulAlgHom (R := R) (Φ w) := by
  rw [hw, Polynomial.coe_mapAlgHom]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    RingHom.coe_coe, h0, hw, map_add, map_mul, Algebra.polyComulAlgHom_C,
    Algebra.polyComulAlgHom_X]
  ring

private lemma mapAlgHom_apply_sq_shift {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Φ : A →ₐ[R] Polynomial A) {w₀ w₁ w₂ : A} (h0 : Φ w₀ = Polynomial.C w₀)
    (h1 : Φ w₁ = Polynomial.C w₁ - 2 * Polynomial.C w₂ * Polynomial.X -
      Polynomial.C w₀ * Polynomial.X ^ 2)
    (h2 : Φ w₂ = Polynomial.C w₂ + Polynomial.C w₀ * Polynomial.X) :
    (Polynomial.mapAlgHom Φ) (Φ w₁) = Algebra.polyComulAlgHom (R := R) (Φ w₁) := by
  rw [h1, Polynomial.coe_mapAlgHom]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_C, Polynomial.map_X, RingHom.coe_coe, h0, h1, h2, map_sub, map_mul, map_pow,
    map_ofNat, Algebra.polyComulAlgHom_C, Algebra.polyComulAlgHom_X, Polynomial.C_add]
  ring

/-- Coassociativity $(\mathrm{map}\,\Phi_2) \circ \Phi_2 = \Delta \circ \Phi_2$ for
`MvPolynomial.cuspidalConeSqCoaction` over every commutative ring $R$. -/
theorem mapAlgHom_comp_cuspidalConeSqCoaction (R : Type*) [CommRing R] :
    (Polynomial.mapAlgHom (cuspidalConeSqCoaction R)).comp (cuspidalConeSqCoaction R) =
      (Algebra.polyComulAlgHom (R := R)).comp (cuspidalConeSqCoaction R) :=
  cuspidalConeQuot_algHom_ext (by simp)
    (mapAlgHom_apply_sq_shift _ cuspidalConeSqCoaction_mk_X_zero cuspidalConeSqCoaction_mk_X_one
      cuspidalConeSqCoaction_mk_X_two)
    (mapAlgHom_apply_linear_shift _ cuspidalConeSqCoaction_mk_X_zero
      cuspidalConeSqCoaction_mk_X_two)
    (by simp)

/-- Over every commutative ring $R$, the higher derivation induced by
`MvPolynomial.cuspidalConeSqCoaction R` is locally finite iterative (LFI). -/
theorem isLFI_ofPolyAlgHom_cuspidalConeSqCoaction (R : Type*) [CommRing R] :
    (Algebra.HigherDerivation.ofPolyAlgHom (cuspidalConeSqCoaction R)).IsLFI :=
  ⟨Algebra.HigherDerivation.isNormalized_ofPolyAlgHom _
      (aeval_zero_comp_cuspidalConeSqCoaction R),
    Algebra.HigherDerivation.isLocallyFinite_ofPolyAlgHom _,
    Algebra.HigherDerivation.isIterative_ofPolyAlgHom _
      (mapAlgHom_comp_cuspidalConeSqCoaction R)⟩

/-- The cubic division-free Hasse–Schmidt polynomial coaction $\Phi_3 \colon C_R \to C_R[T]$ on
$C_R = R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ over any commutative ring $R$, sending
$(w_0, w_1, w_2, w_3) \mapsto (w_0,\, w_1 + 3 w_3^2 T + 3 w_0 w_3 T^2 + w_0^2 T^3,\, w_2,\,
w_3 + w_0 T)$. -/
noncomputable def cuspidalConeCubeCoaction (R : Type*) [CommRing R] :
    (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R]
      Polynomial (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) :=
  let I := Ideal.span {cuspidalConePoly R}
  let w : Fin 4 → MvPolynomial (Fin 4) R ⧸ I := fun i ↦ Ideal.Quotient.mk I (X i)
  let v : Fin 4 → Polynomial (MvPolynomial (Fin 4) R ⧸ I) :=
    ![Polynomial.C (w 0),
      Polynomial.C (w 1) + 3 * Polynomial.C (w 3) ^ 2 * Polynomial.X +
        3 * Polynomial.C (w 0) * Polynomial.C (w 3) * Polynomial.X ^ 2 +
        Polynomial.C (w 0) ^ 2 * Polynomial.X ^ 3,
      Polynomial.C (w 2), Polynomial.C (w 3) + Polynomial.C (w 0) * Polynomial.X]
  Ideal.Quotient.liftₐ I (aeval v) fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
    have hrel : w 0 * w 1 + w 2 ^ 2 - w 3 ^ 3 = 0 := by
      dsimp only [w]
      rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_sub, ← cuspidalConePoly_def]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hpoly : ∀ (A : Type _) [CommRing A] (a₀ a₁ a₂ a₃ : A),
        Polynomial.C a₀ * (Polynomial.C a₁ + 3 * Polynomial.C a₃ ^ 2 * Polynomial.X +
            3 * Polynomial.C a₀ * Polynomial.C a₃ * Polynomial.X ^ 2 +
            Polynomial.C a₀ ^ 2 * Polynomial.X ^ 3) +
          Polynomial.C a₂ ^ 2 - (Polynomial.C a₃ + Polynomial.C a₀ * Polynomial.X) ^ 3 =
          Polynomial.C (a₀ * a₁ + a₂ ^ 2 - a₃ ^ 3) := fun A _ a₀ a₁ a₂ a₃ ↦ by
      simp only [map_sub, map_add, map_mul, map_pow]; ring
    have hv : aeval v (cuspidalConePoly R) = Polynomial.C (w 0 * w 1 + w 2 ^ 2 - w 3 ^ 3) := by
      rw [aeval_cuspidalConePoly v]
      exact hpoly _ (w 0) (w 1) (w 2) (w 3)
    rw [map_mul, hv, hrel, map_zero, zero_mul]

/-- Definitional evaluation of `MvPolynomial.cuspidalConeCubeCoaction` on residue classes. -/
theorem cuspidalConeCubeCoaction_def (R : Type*) [CommRing R] (P : MvPolynomial (Fin 4) R) :
    cuspidalConeCubeCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) P) =
      aeval ![Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)),
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) +
          3 * Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) ^ 2 *
            Polynomial.X +
          3 * Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
            Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) *
            Polynomial.X ^ 2 +
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) ^ 2 *
            Polynomial.X ^ 3,
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)),
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) +
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
            Polynomial.X] P := rfl

@[simp, grind =] theorem cuspidalConeCubeCoaction_mk_X_zero {R : Type*} [CommRing R] :
    cuspidalConeCubeCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) := by
  simp [cuspidalConeCubeCoaction_def]

@[simp, grind =] theorem cuspidalConeCubeCoaction_mk_X_one {R : Type*} [CommRing R] :
    cuspidalConeCubeCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) +
        3 * Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) ^ 2 *
          Polynomial.X +
        3 * Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) *
          Polynomial.X ^ 2 +
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) ^ 2 *
          Polynomial.X ^ 3 := by simp [cuspidalConeCubeCoaction_def]

@[simp, grind =] theorem cuspidalConeCubeCoaction_mk_X_two {R : Type*} [CommRing R] :
    cuspidalConeCubeCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) := by
  simp [cuspidalConeCubeCoaction_def]

@[simp, grind =] theorem cuspidalConeCubeCoaction_mk_X_three {R : Type*} [CommRing R] :
    cuspidalConeCubeCoaction R (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) +
        Polynomial.C (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) *
          Polynomial.X := by simp [cuspidalConeCubeCoaction_def]

/-- Counit normalization $\mathrm{ev}_0 \circ \Phi_3 = \mathrm{id}_{C_R}$ for
`MvPolynomial.cuspidalConeCubeCoaction` over every commutative ring $R$. -/
theorem aeval_zero_comp_cuspidalConeCubeCoaction (R : Type*) [CommRing R] :
    ((Polynomial.aeval
      (0 : MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R})).restrictScalars R).comp
        (cuspidalConeCubeCoaction R) =
      AlgHom.id R (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) := by
  refine cuspidalConeQuot_algHom_ext (by simp) (by simp) (by simp) (by simp)

private lemma mapAlgHom_apply_cube_shift {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Φ : A →ₐ[R] Polynomial A) {w₀ w₁ w₃ : A} (h0 : Φ w₀ = Polynomial.C w₀)
    (h1 : Φ w₁ = Polynomial.C w₁ + 3 * Polynomial.C w₃ ^ 2 * Polynomial.X +
      3 * Polynomial.C w₀ * Polynomial.C w₃ * Polynomial.X ^ 2 +
      Polynomial.C w₀ ^ 2 * Polynomial.X ^ 3)
    (h3 : Φ w₃ = Polynomial.C w₃ + Polynomial.C w₀ * Polynomial.X) :
    (Polynomial.mapAlgHom Φ) (Φ w₁) = Algebra.polyComulAlgHom (R := R) (Φ w₁) := by
  rw [h1, Polynomial.coe_mapAlgHom]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_C, Polynomial.map_X, RingHom.coe_coe, h0, h1, h3, map_add, map_mul, map_pow,
    map_ofNat, Algebra.polyComulAlgHom_C, Algebra.polyComulAlgHom_X]
  ring

/-- Coassociativity $(\mathrm{map}\,\Phi_3) \circ \Phi_3 = \Delta \circ \Phi_3$ for
`MvPolynomial.cuspidalConeCubeCoaction` over every commutative ring $R$. -/
theorem mapAlgHom_comp_cuspidalConeCubeCoaction (R : Type*) [CommRing R] :
    (Polynomial.mapAlgHom (cuspidalConeCubeCoaction R)).comp (cuspidalConeCubeCoaction R) =
      (Algebra.polyComulAlgHom (R := R)).comp (cuspidalConeCubeCoaction R) :=
  cuspidalConeQuot_algHom_ext (by simp)
    (mapAlgHom_apply_cube_shift _ cuspidalConeCubeCoaction_mk_X_zero
      cuspidalConeCubeCoaction_mk_X_one cuspidalConeCubeCoaction_mk_X_three)
    (by simp)
    (mapAlgHom_apply_linear_shift _ cuspidalConeCubeCoaction_mk_X_zero
      cuspidalConeCubeCoaction_mk_X_three)

/-- Over every commutative ring $R$, the higher derivation induced by
`MvPolynomial.cuspidalConeCubeCoaction R` is locally finite iterative (LFI). -/
theorem isLFI_ofPolyAlgHom_cuspidalConeCubeCoaction (R : Type*) [CommRing R] :
    (Algebra.HigherDerivation.ofPolyAlgHom (cuspidalConeCubeCoaction R)).IsLFI :=
  ⟨Algebra.HigherDerivation.isNormalized_ofPolyAlgHom _
      (aeval_zero_comp_cuspidalConeCubeCoaction R),
    Algebra.HigherDerivation.isLocallyFinite_ofPolyAlgHom _,
    Algebra.HigherDerivation.isIterative_ofPolyAlgHom _
      (mapAlgHom_comp_cuspidalConeCubeCoaction R)⟩

/-! ### 3. Domain structure and Makar–Limanov triviality of the cuspidal cone -/
/-- Over every integral domain $R$ of arbitrary characteristic, the base polynomial homomorphism
`MvPolynomial.cuspidalConeBaseAlgHom R` ($R[U_0, U_2, U_3] \to C_R$) is injective. -/
theorem cuspidalConeBaseAlgHom_injective {R : Type*} [CommRing R] [IsDomain R] :
    Function.Injective (cuspidalConeBaseAlgHom R) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro Q hQ
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hQ) with ⟨H, hH⟩
  let split₁ : MvPolynomial (Fin 4) R →ₐ[R] Polynomial (MvPolynomial (Fin 3) R) :=
    aeval ![Polynomial.C (X 0), Polynomial.X, Polynomial.C (X 1), Polynomial.C (X 2)]
  have hsplit_base : split₁.comp (rename (![0, 2, 3] : Fin 3 → Fin 4)) =
      (Polynomial.CAlgHom : MvPolynomial (Fin 3) R →ₐ[MvPolynomial (Fin 3) R]
        Polynomial (MvPolynomial (Fin 3) R)).restrictScalars R :=
    algHom_ext fun k ↦ by fin_cases k <;> simp [split₁]
  have hLHS : split₁ (rename (![0, 2, 3] : Fin 3 → Fin 4) Q) = Polynomial.C Q :=
    AlgHom.congr_fun hsplit_base Q
  let g : Polynomial (MvPolynomial (Fin 3) R) :=
    Polynomial.C (X 0) * Polynomial.X + Polynomial.C (X 1 ^ 2 - X 2 ^ 3)
  have hsplit_cone : split₁ (cuspidalConePoly R) = g := by
    simp [split₁, g, cuspidalConePoly_def, add_sub_assoc]
  have hprod : Polynomial.C Q = g * split₁ H := by
    simpa [hLHS, map_mul, hsplit_cone] using congr_arg split₁ hH
  have hg_coeff1 : g.coeff 1 = X 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, add_zero]
  have hg_ne : g ≠ 0 := fun hg0 ↦
    X_ne_zero (0 : Fin 3) (R := R) (by simpa [hg0] using hg_coeff1.symm)
  have hg_deg : 1 ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero
    (hg_coeff1 ▸ X_ne_zero (0 : Fin 3) (R := R))
  by_cases hH0 : split₁ H = 0
  · rw [hH0, mul_zero] at hprod
    exact Polynomial.C_injective (hprod.trans Polynomial.C_0.symm)
  · exfalso
    have hdeg := congr_arg Polynomial.natDegree hprod
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hg_ne hH0] at hdeg; omega

private lemma X_zero_dvd_sub_killZero {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) :
    X 0 ∣ H - rename (![1, 2, 3] : Fin 3 → Fin 4) (aeval ![0, X 0, X 1, X 2] H) := by
  let φ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
    (rename (![1, 2, 3] : Fin 3 → Fin 4)).comp (aeval ![0, X 0, X 1, X 2])
  change X 0 ∣ H - φ H
  induction H using MvPolynomial.induction_on with
  | C r =>
    have hC : C r - φ (C r) = 0 := by simp [φ, ← algebraMap_eq]
    exact hC ▸ dvd_zero _
  | add H₁ H₂ ih₁ ih₂ =>
    have hadd : (H₁ + H₂) - φ (H₁ + H₂) = (H₁ - φ H₁) + (H₂ - φ H₂) := by rw [map_add]; ring
    exact hadd ▸ dvd_add ih₁ ih₂
  | mul_X H i ih =>
    have hφ0 : φ (X 0) = 0 := by simp [φ]
    have hφ_ne : ∀ j : Fin 4, j ≠ 0 → φ (X j) = X j := fun j hj ↦ by fin_cases j <;> simp_all [φ]
    by_cases hi : i = 0
    · subst hi
      have h0 : H * X 0 - φ (H * X 0) = X 0 * H := by
        rw [map_mul, hφ0, mul_zero, sub_zero, mul_comm]
      exact h0 ▸ dvd_mul_right _ _
    · have h1 : H * X i - φ (H * X i) = (H - φ H) * X i := by rw [map_mul, hφ_ne i hi]; ring
      exact h1 ▸ dvd_mul_of_dvd_left ih _

/-- Over every integral domain $R$ of arbitrary characteristic, the residue class
$w_0 = \overline{W_0}$ is a nonzerodivisor on
$R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$. -/
theorem mem_nonZeroDivisors_mk_X_zero_cuspidalConePoly {R : Type*} [CommRing R] [IsDomain R] :
    Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0) ∈
      nonZeroDivisors (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hb
  rcases hb with ⟨H, hH⟩
  let kill₀ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R := aeval ![0, X 0, X 1, X 2]
  have hkill_eq : (0 : MvPolynomial (Fin 3) R) = (X 1 ^ 2 - X 2 ^ 3) * kill₀ H := by
    simpa [kill₀, cuspidalConePoly_def] using congr_arg kill₀ hH
  have hcusp3_ne : (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) R) ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (aeval ![(0 : R), 1, 0]) h0; simp at hev
  have hkill_H : kill₀ H = 0 := (mul_eq_zero.mp hkill_eq.symm).resolve_left hcusp3_ne
  rcases (by simpa [kill₀, hkill_H] using X_zero_dvd_sub_killZero H : X 0 ∣ H) with ⟨H₀, rfl⟩
  have hP : P = cuspidalConePoly R * H₀ :=
    mul_left_cancel₀ (X_ne_zero (0 : Fin 4) (R := R)) (by linear_combination hH)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨H₀, hP⟩)

private noncomputable def shiftExp (j : Fin 3) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k : Fin 3 ↦
    if k = 0 then m 0 + m j else if k = j then 0 else m k

private lemma shiftExp_apply (j : Fin 3) (m : Fin 3 →₀ ℕ) (k : Fin 3) :
    shiftExp j m k = if k = 0 then m 0 + m j else if k = j then 0 else m k := by simp [shiftExp]

private lemma shiftExp_zero (j : Fin 3) : shiftExp j 0 = 0 := by ext k; simp [shiftExp_apply]

private lemma shiftExp_add (j : Fin 3) (m₁ m₂ : Fin 3 →₀ ℕ) :
    shiftExp j (m₁ + m₂) = shiftExp j m₁ + shiftExp j m₂ := by
  ext k; simp only [shiftExp_apply, Finsupp.coe_add, Pi.add_apply]; split_ifs <;> omega

private lemma shiftExp_single {j : Fin 3} (hj : j ≠ 0) (i : Fin 3) (n : ℕ) :
    shiftExp j (Finsupp.single i n) = Finsupp.single (if i = j then 0 else i) n := by
  ext k; fin_cases j <;> fin_cases i <;> fin_cases k <;> simp_all [shiftExp_apply]

private lemma eq_of_apply_eq_of_shiftExp_eq {j : Fin 3} {m d : Fin 3 →₀ ℕ}
    (hmj : m j = d j) (hs : shiftExp j m = shiftExp j d) : m = d := by
  ext k
  by_cases hkj : k = j
  · exact hkj ▸ hmj
  · by_cases hk0 : k = 0
    · subst hk0
      have h0 := DFunLike.congr_fun hs 0
      simp only [shiftExp_apply, ↓reduceIte, hmj] at h0; omega
    · simpa [shiftExp_apply, hk0, hkj] using DFunLike.congr_fun hs k

private lemma aeval_shiftZero_monomial {R : Type*} [CommRing R] {j : Fin 3} (hj : j ≠ 0)
    (m : Fin 3 →₀ ℕ) (c : R) :
    aeval (fun k : Fin 3 ↦
        if k = j then Polynomial.C (X 0 : MvPolynomial (Fin 3) R) * Polynomial.X
        else Polynomial.C (X k)) (monomial m c) =
      Polynomial.monomial (m j) (monomial (shiftExp j m) c) := by
  let φ : MvPolynomial (Fin 3) R →ₐ[R] Polynomial (MvPolynomial (Fin 3) R) :=
    aeval fun k : Fin 3 ↦
      if k = j then Polynomial.C (X 0 : MvPolynomial (Fin 3) R) * Polynomial.X
      else Polynomial.C (X k)
  have h1 : ∀ n : Fin 3 →₀ ℕ,
      φ (monomial n 1) = Polynomial.monomial (n j) (monomial (shiftExp j n) 1) := by
    intro n
    induction n using Finsupp.induction_linear with
    | zero => simp [φ, shiftExp_zero]
    | add n₁ n₂ ih₁ ih₂ =>
      rw [← one_mul (1 : R), ← monomial_mul_monomial, map_mul, ih₁, ih₂,
        Polynomial.monomial_mul_monomial, monomial_mul_monomial, one_mul, Finsupp.coe_add,
        Pi.add_apply, shiftExp_add]
    | single i k =>
      by_cases hij : i = j
      · subst hij
        rw [← X_pow_eq_monomial, map_pow]
        simp only [φ, aeval_X, ↓reduceIte, mul_pow, ← Polynomial.C_pow, X_pow_eq_monomial,
          Polynomial.C_mul_X_pow_eq_monomial, Finsupp.single_eq_same, shiftExp_single hj]
      · rw [← X_pow_eq_monomial, map_pow, show φ (X i) = Polynomial.C (X i) by simp [φ, hij],
          ← Polynomial.C_pow, X_pow_eq_monomial, ← Polynomial.monomial_zero_left]
        simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij), shiftExp_single hj]
  have hsc : monomial m c = C c * monomial m 1 := by simp [C_mul_monomial]
  rw [hsc, map_mul, aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, h1 m,
    Polynomial.C_mul_monomial, C_mul_monomial, mul_one]

private lemma coeff_eq_zero_of_linear_shift_invariant {R : Type*} [CommRing R] {j : Fin 3}
    (hj : j ≠ 0) {Q : MvPolynomial (Fin 3) R}
    (hQ : aeval (fun k : Fin 3 ↦
        if k = j then Polynomial.C (X j : MvPolynomial (Fin 3) R) +
          Polynomial.C (X 0) * Polynomial.X
        else Polynomial.C (X k)) Q = Polynomial.C Q)
    {d : Fin 3 →₀ ℕ} (hdj : d j ≠ 0) : Q.coeff d = 0 := by
  let kill_j : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
    aeval fun k : Fin 3 ↦ if k = j then 0 else X k
  let φ : MvPolynomial (Fin 3) R →ₐ[R] Polynomial (MvPolynomial (Fin 3) R) :=
    aeval fun k : Fin 3 ↦
      if k = j then Polynomial.C (X 0 : MvPolynomial (Fin 3) R) * Polynomial.X
      else Polynomial.C (X k)
  have hcomp : (Polynomial.mapAlgHom kill_j).comp (aeval fun k : Fin 3 ↦
      if k = j then Polynomial.C (X j : MvPolynomial (Fin 3) R) +
        Polynomial.C (X 0) * Polynomial.X
      else Polynomial.C (X k)) = φ :=
    algHom_ext fun k ↦ by by_cases hkj : k = j <;> simp [kill_j, φ, hkj, hj.symm]
  have hφQ : φ Q = Polynomial.C (kill_j Q) := by
    simpa [← AlgHom.comp_apply, hcomp] using congr_arg (Polynomial.mapAlgHom kill_j) hQ
  have hLHS : ∀ P : MvPolynomial (Fin 3) R,
      ((φ P).coeff (d j)).coeff (shiftExp j d) = P.coeff d := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial m c =>
      have hm_eq : φ (monomial m c) = Polynomial.monomial (m j) (monomial (shiftExp j m) c) :=
        aeval_shiftZero_monomial hj m c
      rw [hm_eq, Polynomial.coeff_monomial_apply]
      by_cases hmj : m j = d j
      · simp only [hmj, ↓reduceIte, coeff_monomial]
        by_cases hmd : m = d
        · subst hmd; simp
        · rw [ite_eq_right hmd, ite_eq_right fun hs ↦ hmd (eq_of_apply_eq_of_shiftExp_eq hmj hs)]
      · have hmd : m ≠ d := fun h ↦ hmj (h ▸ rfl)
        simp [hmj, coeff_monomial, hmd]
  have hc := congr_arg (fun q : Polynomial (MvPolynomial (Fin 3) R) ↦
    (q.coeff (d j)).coeff (shiftExp j d)) hφQ
  rw [hLHS Q, Polynomial.coeff_C_of_ne_zero hdj] at hc
  simpa using hc

private lemma coeff_aeval_X_zero_zero_zero {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (d : Fin 3 →₀ ℕ) :
    (aeval ![(X 0 : MvPolynomial (Fin 3) R), 0, 0] P).coeff d =
      if d 1 = 0 ∧ d 2 = 0 then P.coeff d else 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    by_cases hd : d 1 = 0 ∧ d 2 = 0 <;> simp [map_add, hd, ih₁, ih₂]
  | monomial m c =>
    by_cases hm : m 1 = 0 ∧ m 2 = 0
    · have hm_eq : m = Finsupp.single 0 (m 0) := by ext k; fin_cases k <;> simp [hm.1, hm.2]
      rw [hm_eq, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
        Matrix.cons_val_zero, algebraMap_eq, C_mul_X_pow_eq_monomial]
      split_ifs with hd
      · rfl
      · have hne : Finsupp.single (0 : Fin 3) (m 0) ≠ d := fun h ↦ hd (by rw [← h]; simp)
        rw [coeff_monomial, ite_eq_right hne]
    · rw [not_and_or] at hm
      have hprod0 : (m.prod fun i k ↦ (![(X 0 : MvPolynomial (Fin 3) R), 0, 0] i) ^ k) = 0 := by
        rcases hm with h1 | h2
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h1) (by simp [zero_pow h1])
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h2) (by simp [zero_pow h2])
      rw [aeval_monomial, hprod0, mul_zero]
      split_ifs with hd
      · have hne : m ≠ d := fun hmd ↦ hm.elim (fun h1 ↦ h1 (hmd ▸ hd.1)) (fun h2 ↦ h2 (hmd ▸ hd.2))
        simp [coeff_monomial, hne]
      · simp

private lemma exists_eq_aeval_mk_X_zero_of_mem_makarLimanovSubalgebra {R : Type*} [CommRing R]
    [IsDomain R] {b : MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}}
    (hb : b ∈ Algebra.makarLimanovSubalgebra R
      (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R})) :
    ∃ P₀ : Polynomial R,
      b = Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) P₀ := by
  let w₀ : MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R} :=
    Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)
  have hΦ₂_b : cuspidalConeSqCoaction R b = Polynomial.C b :=
    Algebra.apply_eq_C_of_mem_makarLimanovSubalgebra (cuspidalConeSqCoaction R)
      (aeval_zero_comp_cuspidalConeSqCoaction R) (mapAlgHom_comp_cuspidalConeSqCoaction R) hb
  have hΦ₃_b : cuspidalConeCubeCoaction R b = Polynomial.C b :=
    Algebra.apply_eq_C_of_mem_makarLimanovSubalgebra (cuspidalConeCubeCoaction R)
      (aeval_zero_comp_cuspidalConeCubeCoaction R) (mapAlgHom_comp_cuspidalConeCubeCoaction R) hb
  rcases exists_pow_mul_eq_cuspidalConeBaseAlgHom b with ⟨N, Q, hNQ⟩
  let ψ (j : Fin 3) : MvPolynomial (Fin 3) R →ₐ[R] Polynomial (MvPolynomial (Fin 3) R) :=
    aeval fun k : Fin 3 ↦
      if k = j then Polynomial.C (X j : MvPolynomial (Fin 3) R) + Polynomial.C (X 0) * Polynomial.X
      else Polynomial.C (X k)
  have hpull {Φ : (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R]
        Polynomial (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R})} {j : Fin 3}
      (hcomm : Φ.comp (cuspidalConeBaseAlgHom R) =
        (Polynomial.mapAlgHom (cuspidalConeBaseAlgHom R)).comp (ψ j))
      (hw₀ : Φ w₀ = Polynomial.C w₀) (hΦb : Φ b = Polynomial.C b) : ψ j Q = Polynomial.C Q := by
    apply Polynomial.map_injective _ cuspidalConeBaseAlgHom_injective
    calc Polynomial.map (cuspidalConeBaseAlgHom R).toRingHom (ψ j Q)
        = Φ (w₀ ^ N * b) := by rw [hNQ]; exact (AlgHom.congr_fun hcomm Q).symm
      _ = Polynomial.C (w₀ ^ N * b) := by
          rw [map_mul, map_pow, hw₀, hΦb, ← Polynomial.C_pow, ← Polynomial.C_mul]
      _ = Polynomial.map (cuspidalConeBaseAlgHom R).toRingHom (Polynomial.C Q) := by
          rw [hNQ, Polynomial.map_C]; rfl
  have hψ₁Q : ψ 1 Q = Polynomial.C Q := hpull
    (algHom_ext fun k ↦ by fin_cases k <;> simp [ψ]) cuspidalConeSqCoaction_mk_X_zero hΦ₂_b
  have hψ₂Q : ψ 2 Q = Polynomial.C Q := hpull
    (algHom_ext fun k ↦ by fin_cases k <;> simp [ψ]) cuspidalConeCubeCoaction_mk_X_zero hΦ₃_b
  let P_init : Polynomial R := aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial R) Q
  have hQ_eq : Q = Polynomial.aeval (X (0 : Fin 3)) P_init := by
    have hcomp : ((Polynomial.aeval (X (0 : Fin 3) : MvPolynomial (Fin 3) R)).comp
        (aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial R))) = aeval ![X 0, 0, 0] :=
      algHom_ext fun k ↦ by fin_cases k <;> simp
    have hP_eval : Polynomial.aeval (X (0 : Fin 3)) P_init = aeval ![X 0, 0, 0] Q :=
      AlgHom.congr_fun hcomp Q
    rw [hP_eval]
    ext d; rw [coeff_aeval_X_zero_zero_zero]
    split_ifs with hd
    · rfl
    · rw [not_and_or] at hd
      rcases hd with hd1 | hd2
      · exact coeff_eq_zero_of_linear_shift_invariant (by decide : (1 : Fin 3) ≠ 0) hψ₁Q hd1
      · exact coeff_eq_zero_of_linear_shift_invariant (by decide : (2 : Fin 3) ≠ 0) hψ₂Q hd2
  have hw_pow : w₀ ^ N * b = Polynomial.aeval w₀ P_init := by
    rw [hNQ, hQ_eq]
    exact AlgHom.congr_fun
      (Polynomial.algHom_ext (by simp [w₀]) :
        (cuspidalConeBaseAlgHom R).comp (Polynomial.aeval (X 0)) = Polynomial.aeval w₀) P_init
  let ev₀ : (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R] R :=
    Ideal.Quotient.liftₐ (Ideal.span {cuspidalConePoly R}) (aeval (0 : Fin 4 → R))
      (lift_cuspidalConeQuot_cond _ (aeval_zero_cuspidalConePoly (A := R)))
  have hev₀_w₀ : ev₀ w₀ = 0 := by change aeval (0 : Fin 4 → R) (X 0) = 0; simp
  have hcancel : ∀ (k : ℕ) (P : Polynomial R),
      w₀ ^ k * b = Polynomial.aeval w₀ P → ∃ P₀ : Polynomial R, b = Polynomial.aeval w₀ P₀ := by
    intro k
    induction k with
    | zero => intro P hP; exact ⟨P, by simpa using hP⟩
    | succ k ih =>
      intro P hP
      have hcomp : ev₀.comp (Polynomial.aeval w₀) = Polynomial.aeval (0 : R) :=
        Polynomial.algHom_ext (by simp [hev₀_w₀])
      have hcoeff0 : P.coeff 0 = 0 := by
        have hev := AlgHom.congr_fun hcomp P
        rw [AlgHom.comp_apply, ← hP, map_mul, map_pow, hev₀_w₀, zero_pow (by omega), zero_mul,
          Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero] at hev
        exact hev.symm
      rcases Polynomial.X_dvd_iff.mpr hcoeff0 with ⟨P', rfl⟩
      have hmul_eq : (w₀ ^ k * b - Polynomial.aeval w₀ P') * w₀ = 0 := by
        calc (w₀ ^ k * b - Polynomial.aeval w₀ P') * w₀
            = w₀ ^ (k + 1) * b - Polynomial.aeval w₀ (Polynomial.X * P') := by
              rw [map_mul, Polynomial.aeval_X]; ring
          _ = 0 := sub_eq_zero.mpr hP
      exact ih P' (sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp
        mem_nonZeroDivisors_mk_X_zero_cuspidalConePoly) _ hmul_eq))
  exact hcancel N P_init hw_pow

/-- Over every integral domain $R$ of arbitrary characteristic, the cuspidal affine cone quotient
$R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ is unconditionally Makar–Limanov trivial over
$R$. -/
theorem isMakarLimanovTrivial_quotient_cuspidalConePoly (R : Type*) [CommRing R] [IsDomain R] :
    Algebra.IsMakarLimanovTrivial R
      (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) := by
  rw [Algebra.isMakarLimanovTrivial_iff, eq_bot_iff]
  intro b hb
  rcases exists_eq_aeval_mk_X_zero_of_mem_makarLimanovSubalgebra hb with ⟨P₀, hP₀⟩
  have hb_swap : cuspidalConeSwapAlgEquiv R b ∈
      Algebra.makarLimanovSubalgebra R
        (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) := by
    rw [← (cuspidalConeSwapAlgEquiv R).map_makarLimanovSubalgebra]
    exact Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩
  rcases exists_eq_aeval_mk_X_zero_of_mem_makarLimanovSubalgebra hb_swap with ⟨Q₀, hQ₀⟩
  have hb_w1 : b = Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) Q₀ := by
    have hcomp : ((cuspidalConeSwapAlgEquiv R :
        (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R] _).comp
          (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)))) =
        Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) :=
      Polynomial.algHom_ext (by simp)
    calc b = cuspidalConeSwapAlgEquiv R (cuspidalConeSwapAlgEquiv R b) :=
          (cuspidalConeSwapAlgEquiv_apply_apply b).symm
      _ = cuspidalConeSwapAlgEquiv R
            (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) Q₀) := by
          rw [hQ₀]
      _ = Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) Q₀ :=
          AlgHom.congr_fun hcomp Q₀
  let evAxis : (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) →ₐ[R] Polynomial R :=
    Ideal.Quotient.liftₐ (Ideal.span {cuspidalConePoly R})
      (aeval (![Polynomial.X, 0, 0, 0] : Fin 4 → Polynomial R))
      (lift_cuspidalConeQuot_cond _ (by simp [cuspidalConePoly_def]))
  have haxis0 : evAxis.comp
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0))) =
      AlgHom.id R (Polynomial R) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, Polynomial.aeval_X, AlgHom.id_apply]
      change aeval (![Polynomial.X, 0, 0, 0] : Fin 4 → Polynomial R) (X 0) = Polynomial.X; simp)
  have haxis1 : evAxis.comp
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1))) =
      Polynomial.CAlgHom.comp (Polynomial.aeval (0 : R)) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, Polynomial.aeval_X]
      change aeval (![Polynomial.X, 0, 0, 0] : Fin 4 → Polynomial R) (X 1) = _; simp)
  have hP₀_const : P₀ = Polynomial.C (Polynomial.aeval (0 : R) Q₀) := by
    calc P₀ = evAxis (Polynomial.aeval
          (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) P₀) :=
          (AlgHom.congr_fun haxis0 P₀).symm
      _ = evAxis (Polynomial.aeval
          (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) Q₀) := by rw [← hP₀, hb_w1]
      _ = Polynomial.C (Polynomial.aeval (0 : R) Q₀) := AlgHom.congr_fun haxis1 Q₀
  rw [hP₀, hP₀_const, Polynomial.aeval_C]
  exact Subalgebra.algebraMap_mem ⊥ _

end CuspidalCone

end MvPolynomial
