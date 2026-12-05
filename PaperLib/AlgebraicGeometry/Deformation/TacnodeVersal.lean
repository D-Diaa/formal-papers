module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Caporaso–Harris Versal Deformations of $m$-Tacnodes, Discriminant Bijection, and Jet Filtrations

Commutative-algebraic versal deformation theory of planar $m$-tacnode ($A_{2m-1}$) singularities
(Caporaso–Harris, 1998) over a commutative ring $R$: depressed unfolding $(\nu_\alpha, b_\beta,
\Delta_{\alpha,\beta}, F_{\alpha,\beta})$ and Jacobian singular-point criterion; the
Caporaso–Harris discriminant bijection onto `DepressedMonicPoly R (2 * m)` for $2 \in R^\times$;
the $m$-plane slice $H_p$, coprime factorization, quasi-homogeneous rescaling, parity involution,
and unibranch $A_{m-1}$ parabola; the jet tangency filtration $W_r$; and rational witnesses for
$m = 2, 3$ and the $m = 5$ quintic Shabat polynomial.

## Main declarations

* `TauCeti.Deformation.tacnodeNuPoly`, `tacnodeBetaPoly`, `tacnodeDiscriminant`,
  `tacnodeVersalMvPoly`, `four_mul_tacnodeVersalMvPoly`, `IsTacnodeSingularPoint`,
  `isTacnodeSingularPoint_iff_discriminant`, `exists_isTacnodeSingularPoint_iff`.
* `TauCeti.Deformation.DepressedMonicPoly`, `tacnodeInverseAlpha`, `tacnodeDiscriminantEquiv`.
* `TauCeti.Deformation.tacnodeSliceBeta`, `tacnodeDiscriminant_slice_eq_mul`,
  `isCoprime_tacnodeNuPoly_sub_add`, `rootMultiplicity_tacnodeDiscriminant_slice`,
  `tacnodeNuPoly_comp_C_mul_X`, `tacnodeDiscriminant_slice_comp_C_mul_X`,
  `tacnodeNuPoly_comp_neg_X`, `tacnodeConstAlpha`, `tacnodeDiscriminant_unibranch_parabola_pos`,
  `unibranch_parabola_of_tacnodeNuPoly_sub_eq_pow`.
* `TauCeti.Deformation.tacnodeBetaVanishSubspace`, `tacnodeBetaVanishSubspaceLinearEquiv`,
  `finrank_tacnodeBetaVanishSubspace`, `tacnodeBetaVanishSubspace_strictMono`.
* `TauCeti.Deformation.shabatQuinticAlpha`, `tacnodeDiscriminant_shabatQuintic`,
  `rootMultiplicity_tacnodeDiscriminant_shabatQuintic_one`,
  `rootMultiplicity_tacnodeDiscriminant_shabatQuintic_neg_one`,
  `separable_shabatQuintic_quartic_cofactor`.
-/

@[expose] public section

namespace TauCeti.Deformation

open Polynomial

section VersalUnfolding
variable {R : Type*} [CommRing R]
/-- Depressed monic polynomial $\nu_\alpha(z) = z^m + \sum_{i=0}^{m-2} \alpha_i z^i \in R[X]$. -/
noncomputable def tacnodeNuPoly (m : ℕ) (α : Fin (m - 1) → R) : R[X] :=
  X ^ m + ∑ i : Fin (m - 1), C (α i) * X ^ (i : ℕ)

theorem tacnodeNuPoly_def (m : ℕ) (α : Fin (m - 1) → R) :
    tacnodeNuPoly m α = X ^ m + ∑ i : Fin (m - 1), C (α i) * X ^ (i : ℕ) := rfl

/-- Remainder polynomial $b_\beta(z) = \sum_{i=0}^{m-1} \beta_i z^i \in R[X]$ of degree $< m$. -/
noncomputable def tacnodeBetaPoly (m : ℕ) (β : Fin m → R) : R[X] :=
  ∑ i : Fin m, C (β i) * X ^ (i : ℕ)

theorem tacnodeBetaPoly_def (m : ℕ) (β : Fin m → R) :
    tacnodeBetaPoly m β = ∑ i : Fin m, C (β i) * X ^ (i : ℕ) := rfl

/-- Discriminant polynomial $\Delta_{\alpha,\beta}(z) = \nu_\alpha(z)^2 - 4 b_\beta(z)$. -/
noncomputable def tacnodeDiscriminant (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) : R[X] :=
  tacnodeNuPoly m α ^ 2 - 4 * tacnodeBetaPoly m β

theorem tacnodeDiscriminant_def (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) :
    tacnodeDiscriminant m α β = tacnodeNuPoly m α ^ 2 - 4 * tacnodeBetaPoly m β := rfl

@[simp, grind =] theorem coeff_tacnodeBetaPoly (m : ℕ) (β : Fin m → R) (k : ℕ) :
    (tacnodeBetaPoly m β).coeff k = if hk : k < m then β ⟨k, hk⟩ else 0 := by
  have hsum : (tacnodeBetaPoly m β).coeff k = ∑ i : Fin m, (C (β i) * X ^ (i : ℕ)).coeff k :=
    map_sum (lcoeff R k) _ _
  rw [hsum]
  by_cases hk : k < m
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩
      (fun i _ hi ↦ by simp [coeff_C_mul, coeff_X_pow, Ne.symm fun h ↦ hi (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [coeff_C_mul]
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [coeff_C_mul, coeff_X_pow, show k ≠ i.1 by have := i.isLt; omega]

/-- Exact coefficient formula for `tacnodeNuPoly m α`. -/
theorem coeff_tacnodeNuPoly (m : ℕ) (α : Fin (m - 1) → R) (k : ℕ) :
    (tacnodeNuPoly m α).coeff k =
      (if k = m then 1 else 0) + if hk : k < m - 1 then α ⟨k, hk⟩ else 0 := by
  have hsum : (∑ i : Fin (m - 1), C (α i) * X ^ (i : ℕ)).coeff k =
      if hk : k < m - 1 then α ⟨k, hk⟩ else 0 := coeff_tacnodeBetaPoly (m - 1) α k
  rw [tacnodeNuPoly_def, coeff_add, coeff_X_pow, hsum]

@[simp, grind =] theorem coeff_tacnodeNuPoly_of_lt {m k : ℕ} (α : Fin (m - 1) → R)
    (hk : k < m - 1) : (tacnodeNuPoly m α).coeff k = α ⟨k, hk⟩ := by
  rw [coeff_tacnodeNuPoly]; simp [hk, show k ≠ m by omega]

@[simp, grind =] theorem coeff_tacnodeNuPoly_pred {m : ℕ} (hm : 1 ≤ m) (α : Fin (m - 1) → R) :
    (tacnodeNuPoly m α).coeff (m - 1) = 0 := by
  rw [coeff_tacnodeNuPoly]; simp [show m - 1 ≠ m by omega]

@[simp, grind =] theorem coeff_tacnodeNuPoly_self (m : ℕ) (α : Fin (m - 1) → R) :
    (tacnodeNuPoly m α).coeff m = 1 := by
  rw [coeff_tacnodeNuPoly]; simp [show ¬(m < m - 1) by omega]

/-- All coefficients of `tacnodeNuPoly m α` above degree $m$ vanish. -/
theorem coeff_tacnodeNuPoly_of_gt {m k : ℕ} (α : Fin (m - 1) → R) (hk : m < k) :
    (tacnodeNuPoly m α).coeff k = 0 := by
  rw [coeff_tacnodeNuPoly]; simp [show k ≠ m by omega, show ¬(k < m - 1) by omega]

private lemma polyAeval_eq_eval (z : R) (p : R[X]) : Polynomial.aeval z p = p.eval z := by
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

@[simp, grind =] theorem aeval_tacnodeBetaPoly {A : Type*} [CommRing A] [Algebra R A]
    (m : ℕ) (β : Fin m → R) (a : A) : Polynomial.aeval a (tacnodeBetaPoly m β) =
      ∑ i : Fin m, algebraMap R A (β i) * a ^ (i : ℕ) := by simp [tacnodeBetaPoly_def]

@[simp, grind =] theorem eval_tacnodeBetaPoly (m : ℕ) (β : Fin m → R) (z : R) :
    (tacnodeBetaPoly m β).eval z = ∑ i : Fin m, β i * z ^ (i : ℕ) := by
  rw [← polyAeval_eq_eval, aeval_tacnodeBetaPoly]; rfl

@[simp, grind =] theorem aeval_tacnodeNuPoly {A : Type*} [CommRing A] [Algebra R A]
    (m : ℕ) (α : Fin (m - 1) → R) (a : A) : Polynomial.aeval a (tacnodeNuPoly m α) =
      a ^ m + ∑ i : Fin (m - 1), algebraMap R A (α i) * a ^ (i : ℕ) := by simp [tacnodeNuPoly_def]

@[simp, grind =] theorem eval_tacnodeNuPoly (m : ℕ) (α : Fin (m - 1) → R) (z : R) :
    (tacnodeNuPoly m α).eval z = z ^ m + ∑ i : Fin (m - 1), α i * z ^ (i : ℕ) := by
  rw [← polyAeval_eq_eval, aeval_tacnodeNuPoly]; rfl

@[simp, grind =] theorem aeval_tacnodeDiscriminant {A : Type*} [CommRing A] [Algebra R A]
    (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) (a : A) :
    Polynomial.aeval a (tacnodeDiscriminant m α β) =
      Polynomial.aeval a (tacnodeNuPoly m α) ^ 2 -
        4 * Polynomial.aeval a (tacnodeBetaPoly m β) := by
  rw [tacnodeDiscriminant_def, map_sub, map_pow, map_mul, map_ofNat]

@[simp, grind =] theorem eval_tacnodeDiscriminant (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R)
    (z : R) : (tacnodeDiscriminant m α β).eval z =
      (tacnodeNuPoly m α).eval z ^ 2 - 4 * (tacnodeBetaPoly m β).eval z := by
  simp [tacnodeDiscriminant_def]

/-- The degree of `tacnodeBetaPoly m β` is strictly less than $m$. -/
theorem degree_tacnodeBetaPoly_lt (m : ℕ) (β : Fin m → R) :
    (tacnodeBetaPoly m β).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro k hk; simp [show ¬(k < m) by omega]

/-- For $1 \le m$, `(tacnodeBetaPoly m β).natDegree < m`. -/
theorem natDegree_tacnodeBetaPoly_lt {m : ℕ} (hm : 1 ≤ m) (β : Fin m → R) :
    (tacnodeBetaPoly m β).natDegree < m := by
  by_cases h0 : tacnodeBetaPoly m β = 0
  · rw [h0, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h0).mpr (degree_tacnodeBetaPoly_lt m β)

/-- Over a nontrivial commutative ring $R$, `(tacnodeNuPoly m α).natDegree = m`. -/
@[simp, grind =] theorem natDegree_tacnodeNuPoly [Nontrivial R] (m : ℕ) (α : Fin (m - 1) → R) :
    (tacnodeNuPoly m α).natDegree = m :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_tacnodeNuPoly_of_gt α hk)
    (le_natDegree_of_ne_zero (by rw [coeff_tacnodeNuPoly_self]; exact one_ne_zero))

/-- For every $m \in \mathbb{N}$ and $\alpha$, `tacnodeNuPoly m α` is monic. -/
theorem monic_tacnodeNuPoly (m : ℕ) (α : Fin (m - 1) → R) : (tacnodeNuPoly m α).Monic := by
  nontriviality R; rw [Monic, leadingCoeff, natDegree_tacnodeNuPoly, coeff_tacnodeNuPoly_self]

private lemma coeff_tacnodeDiscriminant_of_ge {m k : ℕ} (α : Fin (m - 1) → R) (β : Fin m → R)
    (hk : m ≤ k) : (tacnodeDiscriminant m α β).coeff k = ((tacnodeNuPoly m α) ^ 2).coeff k := by
  rw [tacnodeDiscriminant_def, coeff_sub, coeff_ofNat_mul, coeff_tacnodeBetaPoly]
  simp [show ¬(k < m) by omega]

/-- All coefficients of `tacnodeDiscriminant m α β` above degree $2 m$ vanish. -/
theorem coeff_tacnodeDiscriminant_of_gt {m k : ℕ} (α : Fin (m - 1) → R) (β : Fin m → R)
    (hk : 2 * m < k) : (tacnodeDiscriminant m α β).coeff k = 0 := by
  rw [coeff_tacnodeDiscriminant_of_ge α β (by omega), sq, coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : m < p.1
  · rw [coeff_tacnodeNuPoly_of_gt α h1, zero_mul]
  · rw [coeff_tacnodeNuPoly_of_gt (k := p.2) α (by omega), mul_zero]

@[simp, grind =] theorem coeff_tacnodeDiscriminant_self (m : ℕ) (α : Fin (m - 1) → R)
    (β : Fin m → R) : (tacnodeDiscriminant m α β).coeff (2 * m) = 1 := by
  rw [coeff_tacnodeDiscriminant_of_ge α β (by omega), sq, coeff_mul, Finset.sum_eq_single (m, m)]
  · rw [coeff_tacnodeNuPoly_self, one_mul]
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : m < p.1
    · rw [coeff_tacnodeNuPoly_of_gt α h1, zero_mul]
    · have h2 : m < p.2 := by by_contra h; exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_tacnodeNuPoly_of_gt α h2, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-- For $1 \le m$, the $(2 m - 1)$-st coefficient of `tacnodeDiscriminant m α β` vanishes. -/
@[simp, grind =] theorem coeff_tacnodeDiscriminant_pred {m : ℕ} (hm : 1 ≤ m)
    (α : Fin (m - 1) → R) (β : Fin m → R) :
    (tacnodeDiscriminant m α β).coeff (2 * m - 1) = 0 := by
  rw [coeff_tacnodeDiscriminant_of_ge α β (by omega), sq, coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : m < p.1
  · rw [coeff_tacnodeNuPoly_of_gt α h1, zero_mul]
  · by_cases h2 : m < p.2
    · rw [coeff_tacnodeNuPoly_of_gt α h2, mul_zero]
    · by_cases h1eq : p.1 = m
      · rw [show p.2 = m - 1 by omega, coeff_tacnodeNuPoly_pred hm, mul_zero]
      · rw [show p.1 = m - 1 by omega, coeff_tacnodeNuPoly_pred hm, zero_mul]

/-- Over a nontrivial commutative ring $R$, `(tacnodeDiscriminant m α β).natDegree = 2 * m`. -/
@[simp, grind =] theorem natDegree_tacnodeDiscriminant [Nontrivial R] (m : ℕ)
    (α : Fin (m - 1) → R) (β : Fin m → R) : (tacnodeDiscriminant m α β).natDegree = 2 * m :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_tacnodeDiscriminant_of_gt α β hk)
    (le_natDegree_of_ne_zero (by rw [coeff_tacnodeDiscriminant_self]; exact one_ne_zero))

/-- For every $m \in \mathbb{N}$ and $(\alpha, \beta)$, `tacnodeDiscriminant m α β` is monic. -/
theorem monic_tacnodeDiscriminant (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) :
    (tacnodeDiscriminant m α β).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_tacnodeDiscriminant, coeff_tacnodeDiscriminant_self]

/-- Bivariate unfolding $F_{\alpha,\beta}(z, y) = y^2 + \nu_\alpha(z) y + b_\beta(z)$. -/
noncomputable def tacnodeVersalMvPoly (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1 ^ 2 + Polynomial.aeval (MvPolynomial.X 0) (tacnodeNuPoly m α) *
    MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) (tacnodeBetaPoly m β)

theorem tacnodeVersalMvPoly_def (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) :
    tacnodeVersalMvPoly m α β =
      MvPolynomial.X 1 ^ 2 + Polynomial.aeval (MvPolynomial.X 0) (tacnodeNuPoly m α) *
        MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) (tacnodeBetaPoly m β) := rfl

private lemma mvAeval_polyAeval_X_zero {A : Type*} [CommRing A] [Algebra R A]
    (f : Fin 2 → A) (p : R[X]) :
    MvPolynomial.aeval f (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R)
      p) = Polynomial.aeval (f 0) p :=
  Polynomial.induction_on' p (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) fun _ _ ↦ by
    rw [← C_mul_X_pow_eq_monomial (R := R)]; simp

private lemma eval_polyAeval_X_zero (v : Fin 2 → R) (p : R[X]) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R)
      p) = p.eval (v 0) := by
  rw [← MvPolynomial.aeval_eq_eval, mvAeval_polyAeval_X_zero, polyAeval_eq_eval]

@[simp, grind =] theorem aeval_tacnodeVersalMvPoly {A : Type*} [CommRing A] [Algebra R A]
    (f : Fin 2 → A) (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) :
    MvPolynomial.aeval f (tacnodeVersalMvPoly m α β) =
      f 1 ^ 2 + Polynomial.aeval (f 0) (tacnodeNuPoly m α) * f 1 +
        Polynomial.aeval (f 0) (tacnodeBetaPoly m β) := by
  rw [tacnodeVersalMvPoly_def, map_add, map_add, map_pow, map_mul, MvPolynomial.aeval_X,
    mvAeval_polyAeval_X_zero, mvAeval_polyAeval_X_zero]

@[simp, grind =] theorem eval_tacnodeVersalMvPoly (v : Fin 2 → R) (m : ℕ) (α : Fin (m - 1) → R)
    (β : Fin m → R) : MvPolynomial.eval v (tacnodeVersalMvPoly m α β) =
      v 1 ^ 2 + (tacnodeNuPoly m α).eval (v 0) * v 1 + (tacnodeBetaPoly m β).eval (v 0) := by
  rw [tacnodeVersalMvPoly_def, map_add, map_add, map_pow, map_mul, MvPolynomial.eval_X,
    eval_polyAeval_X_zero, eval_polyAeval_X_zero]

/-- Completing-the-square identity $4 F_{\alpha,\beta} = (2 y + \nu_\alpha)^2 - \Delta$. -/
theorem four_mul_tacnodeVersalMvPoly (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) :
    4 * tacnodeVersalMvPoly m α β =
      (2 * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) (tacnodeNuPoly m α)) ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0) (tacnodeDiscriminant m α β) := by
  rw [tacnodeVersalMvPoly_def, tacnodeDiscriminant_def]
  simp only [map_sub, map_pow, map_mul, map_ofNat]; ring

private lemma pderiv_zero_aeval_X_zero (p : R[X]) :
    MvPolynomial.pderiv (0 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) p) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R)
        (Polynomial.derivative p) :=
  Polynomial.induction_on' p (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) fun n _ ↦ by
    rw [← C_mul_X_pow_eq_monomial (R := R), derivative_C_mul_X_pow]
    cases n with | zero => simp | succ _ => simp [map_mul, map_pow]; ring

private lemma pderiv_one_aeval_X_zero (p : R[X]) :
    MvPolynomial.pderiv (1 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) p) = 0 :=
  Polynomial.induction_on' p (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) fun _ _ ↦ by
    rw [← C_mul_X_pow_eq_monomial (R := R)]; simp

/-- Formal partial derivative $\partial_z F_{\alpha,\beta} = \nu_\alpha'(z) y + b_\beta'(z)$. -/
@[simp, grind =] theorem pderiv_tacnodeVersalMvPoly_zero (m : ℕ) (α : Fin (m - 1) → R)
    (β : Fin m → R) : MvPolynomial.pderiv 0 (tacnodeVersalMvPoly m α β) =
      Polynomial.aeval (MvPolynomial.X 0) (Polynomial.derivative (tacnodeNuPoly m α)) *
        MvPolynomial.X 1 +
      Polynomial.aeval (MvPolynomial.X 0) (Polynomial.derivative (tacnodeBetaPoly m β)) := by
  rw [tacnodeVersalMvPoly_def, map_add, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_zero_aeval_X_zero,
    pderiv_zero_aeval_X_zero]; ring

/-- Formal partial derivative $\partial_y F_{\alpha,\beta} = 2 y + \nu_\alpha(z)$. -/
@[simp, grind =] theorem pderiv_tacnodeVersalMvPoly_one (m : ℕ) (α : Fin (m - 1) → R)
    (β : Fin m → R) : MvPolynomial.pderiv 1 (tacnodeVersalMvPoly m α β) =
      2 * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) (tacnodeNuPoly m α) := by
  rw [tacnodeVersalMvPoly_def, map_add, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    MvPolynomial.pderiv_X_self, pderiv_one_aeval_X_zero, pderiv_one_aeval_X_zero]; simp [add_comm]

/-- Fiberwise Jacobian singular-point predicate on $(z_0, y_0) \in R^2$ for $F_{\alpha,\beta}$. -/
def IsTacnodeSingularPoint (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R) (z₀ y₀ : R) : Prop :=
  MvPolynomial.eval ![z₀, y₀] (tacnodeVersalMvPoly m α β) = 0 ∧
    MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 0 (tacnodeVersalMvPoly m α β)) = 0 ∧
    MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 1 (tacnodeVersalMvPoly m α β)) = 0

@[grind =] theorem isTacnodeSingularPoint_iff (m : ℕ) (α : Fin (m - 1) → R) (β : Fin m → R)
    (z₀ y₀ : R) : IsTacnodeSingularPoint m α β z₀ y₀ ↔
      MvPolynomial.eval ![z₀, y₀] (tacnodeVersalMvPoly m α β) = 0 ∧
      MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 0 (tacnodeVersalMvPoly m α β)) = 0 ∧
      MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 1 (tacnodeVersalMvPoly m α β)) = 0 :=
  Iff.rfl

/-- Over any commutative ring $R$ with $2 \in R^\times$, $(z_0, y_0) \in R^2$ is a Jacobian
singular point of $F_{\alpha,\beta} = 0$ iff $2 y_0 = -\nu_\alpha(z_0)$ and $z_0$ is a multiple
root of $\Delta_{\alpha,\beta}$. -/
theorem isTacnodeSingularPoint_iff_discriminant (h2 : IsUnit (2 : R)) (m : ℕ)
    (α : Fin (m - 1) → R) (β : Fin m → R) (z₀ y₀ : R) :
    IsTacnodeSingularPoint m α β z₀ y₀ ↔ 2 * y₀ = -(tacnodeNuPoly m α).eval z₀ ∧
      (tacnodeDiscriminant m α β).eval z₀ = 0 ∧
      (Polynomial.derivative (tacnodeDiscriminant m α β)).eval z₀ = 0 := by
  have h4 : IsUnit (4 : R) := by rw [show (4 : R) = 2 * 2 by norm_num]; exact h2.mul h2
  have hdDisc : (Polynomial.derivative (tacnodeDiscriminant m α β)).eval z₀ =
      2 * (tacnodeNuPoly m α).eval z₀ * (Polynomial.derivative (tacnodeNuPoly m α)).eval z₀ -
        4 * (Polynomial.derivative (tacnodeBetaPoly m β)).eval z₀ := by
    rw [tacnodeDiscriminant_def, derivative_sub, derivative_pow, derivative_mul, derivative_ofNat]
    simp [mul_assoc, mul_left_comm]
  rw [isTacnodeSingularPoint_iff, eval_tacnodeVersalMvPoly, pderiv_tacnodeVersalMvPoly_zero,
    pderiv_tacnodeVersalMvPoly_one, map_add, map_mul, MvPolynomial.eval_X, eval_polyAeval_X_zero,
    eval_polyAeval_X_zero, map_add, map_mul, map_ofNat, MvPolynomial.eval_X, eval_polyAeval_X_zero,
    eval_tacnodeDiscriminant, hdDisc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨hf, hdz, hdy⟩ ↦ ⟨by linear_combination hdy,
      by linear_combination -4 * hf + (2 * y₀ + (tacnodeNuPoly m α).eval z₀) * hdy,
      by linear_combination -4 * hdz +
        2 * (Polynomial.derivative (tacnodeNuPoly m α)).eval z₀ * hdy⟩, fun ⟨hy, hΔ, hdΔ⟩ ↦ ?_⟩
  have hdy : 2 * y₀ + (tacnodeNuPoly m α).eval z₀ = 0 := by linear_combination hy
  exact ⟨h4.mul_left_cancel (by rw [mul_zero]; linear_combination -hΔ +
      (2 * y₀ + (tacnodeNuPoly m α).eval z₀) * hdy),
    h4.mul_left_cancel (by rw [mul_zero]; linear_combination -hdΔ +
      2 * (Polynomial.derivative (tacnodeNuPoly m α)).eval z₀ * hdy), hdy⟩

/-- Over any commutative ring $R$ with $2 \in R^\times$, $z_0 \in R$ lifts to a Jacobian singular
point $(z_0, y_0)$ iff $\Delta_{\alpha,\beta}(z_0) = \Delta_{\alpha,\beta}'(z_0) = 0$. -/
theorem exists_isTacnodeSingularPoint_iff (h2 : IsUnit (2 : R)) (m : ℕ)
    (α : Fin (m - 1) → R) (β : Fin m → R) (z₀ : R) :
    (∃ y₀ : R, IsTacnodeSingularPoint m α β z₀ y₀) ↔ (tacnodeDiscriminant m α β).eval z₀ = 0 ∧
      (Polynomial.derivative (tacnodeDiscriminant m α β)).eval z₀ = 0 := by
  simp only [isTacnodeSingularPoint_iff_discriminant h2]
  refine ⟨fun ⟨_, _, hΔ, hdΔ⟩ ↦ ⟨hΔ, hdΔ⟩, fun ⟨hΔ, hdΔ⟩ ↦
    ⟨-(↑h2.unit⁻¹ : R) * (tacnodeNuPoly m α).eval z₀, ?_, hΔ, hdΔ⟩⟩
  rw [show 2 * (-(↑h2.unit⁻¹ : R) * (tacnodeNuPoly m α).eval z₀) =
      -((2 * (↑h2.unit⁻¹ : R)) * (tacnodeNuPoly m α).eval z₀) by ring, h2.mul_val_inv, one_mul]

end VersalUnfolding

section DiscriminantBijection
/-- Depressed monic polynomials of exact degree $d$ over $R$:
$[z^d]P = 1$, $[z^{d-1}]P = 0$, and $[z^k]P = 0$ for all $k > d$. -/
abbrev DepressedMonicPoly (R : Type*) [CommRing R] (d : ℕ) : Type _ :=
  {P : R[X] // P.coeff d = 1 ∧ P.coeff (d - 1) = 0 ∧ ∀ k, d < k → P.coeff k = 0}
variable {R : Type*} [CommRing R]
/-- Over a nontrivial ring $R$, every element of `DepressedMonicPoly R d` has `natDegree = d`. -/
theorem DepressedMonicPoly.natDegree [Nontrivial R] {d : ℕ} (P : DepressedMonicPoly R d) :
    P.1.natDegree = d :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ P.2.2.2 k hk)
    (le_natDegree_of_ne_zero (by rw [P.2.1]; exact one_ne_zero))

/-- Every element of `DepressedMonicPoly R d` is monic. -/
theorem DepressedMonicPoly.monic {d : ℕ} (P : DepressedMonicPoly R d) : P.1.Monic := by
  nontriviality R; rw [Monic, leadingCoeff, P.natDegree, P.2.1]

/-- Over a nontrivial ring $R$, `DepressedMonicPoly R d` matches `Monic ∧ natDegree = d` with
vanishing $(d - 1)$-st coefficient. -/
theorem mem_depressedMonicPoly_iff_monic_natDegree [Nontrivial R] {d : ℕ} (P : R[X]) :
    (P.coeff d = 1 ∧ P.coeff (d - 1) = 0 ∧ ∀ k, d < k → P.coeff k = 0) ↔
      P.Monic ∧ P.natDegree = d ∧ P.coeff (d - 1) = 0 :=
  ⟨fun ⟨hd, hpred, hgt⟩ ↦ let Q : DepressedMonicPoly R d := ⟨P, hd, hpred, hgt⟩
    ⟨Q.monic, Q.natDegree, hpred⟩, fun ⟨hmon, hdeg, hpred⟩ ↦
    ⟨by rw [← hdeg]; exact hmon.leadingCoeff, hpred,
      fun _ hk ↦ coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk)⟩⟩

/-- Descending recursion recovering $\alpha_{m - 2 - t}$ from $P \in R[X]$ via `inv2`. -/
noncomputable def tacnodeInverseAlpha (m : ℕ) (inv2 : R) (P : R[X]) (t : ℕ) : R :=
  inv2 * (P.coeff (2 * m - 2 - t) - ∑ j : Fin (t - 1),
    tacnodeInverseAlpha m inv2 P j.1 * tacnodeInverseAlpha m inv2 P (t - 2 - j.1))
termination_by t
decreasing_by all_goals (have := j.isLt; omega)

theorem tacnodeInverseAlpha_def (m : ℕ) (inv2 : R) (P : R[X]) (t : ℕ) :
    tacnodeInverseAlpha m inv2 P t = inv2 * (P.coeff (2 * m - 2 - t) - ∑ j : Fin (t - 1),
      tacnodeInverseAlpha m inv2 P j.1 * tacnodeInverseAlpha m inv2 P (t - 2 - j.1)) := by
  rw [tacnodeInverseAlpha]

private lemma coeff_tacnodeNuPoly_sq_sub (m : ℕ) (α : Fin (m - 1) → R) {t : ℕ}
    (ht : t < m - 1) : ((tacnodeNuPoly m α) ^ 2).coeff (2 * m - 2 - t) =
      2 * α ⟨m - 2 - t, by omega⟩ + ∑ j : Fin (t - 1),
        α ⟨m - 2 - j.1, by have := j.isLt; omega⟩ *
          α ⟨m - 2 - (t - 2 - j.1), by have := j.isLt; omega⟩ := by
  rw [sq, coeff_mul]
  let f := fun p : ℕ × ℕ ↦ (tacnodeNuPoly m α).coeff p.1 * (tacnodeNuPoly m α).coeff p.2
  let A := Finset.antidiagonal (2 * m - 2 - t)
  let S := (A.erase (m, m - 2 - t)).erase (m - 2 - t, m)
  have h1 := Finset.add_sum_erase A f
    ((Finset.mem_antidiagonal (a := (m, m - 2 - t))).mpr (by omega))
  have h2 := Finset.add_sum_erase (A.erase (m, m - 2 - t)) f (Finset.mem_erase.mpr
    ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp only at this; omega,
      (Finset.mem_antidiagonal (a := (m - 2 - t, m))).mpr (by omega)⟩)
  change ∑ p ∈ A, f p = _; rw [← h1, ← h2, ← add_assoc]; dsimp only [f]
  rw [coeff_tacnodeNuPoly_self, coeff_tacnodeNuPoly_of_lt α (by omega),
    show 1 * α ⟨m - 2 - t, by omega⟩ + α ⟨m - 2 - t, by omega⟩ * 1 =
      2 * α ⟨m - 2 - t, by omega⟩ by ring]; congr 1
  have hlt : ∀ p ∈ S, f p ≠ 0 → p.1 < m - 1 ∧ p.2 < m - 1 ∧ p.1 + p.2 = 2 * m - 2 - t := by
    intro p hp hnz; simp only [S, A, Finset.mem_erase, Finset.mem_antidiagonal] at hp
    have hside : ∀ k : ℕ, k ≠ m → (tacnodeNuPoly m α).coeff k ≠ 0 → k < m - 1 := fun k _ h0 ↦ by
      by_contra h; push Not at h
      exact h0 (if hgt : m < k then coeff_tacnodeNuPoly_of_gt α hgt
        else by rw [show k = m - 1 by omega]; exact coeff_tacnodeNuPoly_pred (by omega) α)
    exact ⟨hside p.1 (fun h ↦ hp.2.1 (Prod.ext h (by omega))) (left_ne_zero_of_mul hnz),
      hside p.2 (fun h ↦ hp.1 (Prod.ext (by omega) h)) (right_ne_zero_of_mul hnz), hp.2.2⟩
  refine Finset.sum_bij_ne_zero (fun p hp hnz ↦ ⟨m - 2 - p.1, by have := hlt p hp hnz; omega⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ hnz₁ p₂ hp₂ hnz₂ heq ↦ by
      have := hlt p₁ hp₁ hnz₁; have := hlt p₂ hp₂ hnz₂
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Prod.ext (by omega) (by omega))
    (fun j _ hnz ↦ by
      have hj := j.isLt
      refine ⟨(m - 2 - j.1, m - 2 - (t - 2 - j.1)), ?_, by
        dsimp only [f]
        rw [coeff_tacnodeNuPoly_of_lt α (by omega), coeff_tacnodeNuPoly_of_lt α (by omega)]
        exact hnz, by ext; dsimp only; omega⟩
      simp only [A, Finset.mem_erase, Finset.mem_antidiagonal]
      exact ⟨fun h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega,
        fun h ↦ by have := congrArg Prod.fst h; dsimp only at this; omega, by omega⟩)
    (fun p hp hnz ↦ by
      have ⟨h1lt, h2lt, _⟩ := hlt p hp hnz
      dsimp only [f]; rw [coeff_tacnodeNuPoly_of_lt α h1lt, coeff_tacnodeNuPoly_of_lt α h2lt]
      congr 1 <;> congr 1 <;> (ext; dsimp only; omega))

/-- **Caporaso–Harris Discriminant Bijection**: over any commutative ring $R$ with $2 \in R^\times$
and $1 \le m$, $(\alpha, \beta) \mapsto \Delta_{\alpha,\beta}$ is a bijection onto
`DepressedMonicPoly R (2 * m)`. -/
noncomputable def tacnodeDiscriminantEquiv (m : ℕ) (hm : 1 ≤ m) (h2 : IsUnit (2 : R)) :
    ((Fin (m - 1) → R) × (Fin m → R)) ≃ DepressedMonicPoly R (2 * m) :=
  let inv2 : R := ↑h2.unit⁻¹; let inv4 : R := inv2 * inv2
  have h2mul : (2 : R) * inv2 = 1 := h2.mul_val_inv
  have h4mul : (4 : R) * inv4 = 1 := by
    rw [show (4 : R) * inv4 = (2 * inv2) * (2 * inv2) by dsimp only [inv4]; ring, h2mul, one_mul]
  { toFun := fun p ↦ ⟨tacnodeDiscriminant m p.1 p.2, coeff_tacnodeDiscriminant_self m p.1 p.2,
      coeff_tacnodeDiscriminant_pred hm p.1 p.2,
      fun _ hk ↦ coeff_tacnodeDiscriminant_of_gt p.1 p.2 hk⟩
    invFun := fun P ↦
      let α : Fin (m - 1) → R := fun i ↦ tacnodeInverseAlpha m inv2 P.1 (m - 2 - i.1)
      (α, fun k ↦ inv4 * (((tacnodeNuPoly m α) ^ 2).coeff k.1 - P.1.coeff k.1))
    left_inv := fun ⟨α, β⟩ ↦ by
      have hα_rev : ∀ t (ht : t < m - 1),
          tacnodeInverseAlpha m inv2 (tacnodeDiscriminant m α β) t = α ⟨m - 2 - t, by omega⟩ :=
        fun t ↦ Nat.strong_induction_on t fun t ih ht ↦ by
          rw [tacnodeInverseAlpha_def, coeff_tacnodeDiscriminant_of_ge α β (by omega),
            coeff_tacnodeNuPoly_sq_sub m α ht,
            Finset.sum_congr rfl fun j _ ↦ by
              have := j.isLt
              rw [← ih j.1 (by omega) (by omega), ← ih (t - 2 - j.1) (by omega) (by omega)],
            add_sub_cancel_right, ← mul_assoc, h2.val_inv_mul, one_mul]
      have hα : (fun i : Fin (m - 1) ↦
          tacnodeInverseAlpha m inv2 (tacnodeDiscriminant m α β) (m - 2 - i.1)) = α :=
        funext fun i ↦ by
          have := i.isLt; rw [hα_rev (m - 2 - i.1) (by omega)]; congr 1; ext; dsimp only; omega
      refine Prod.ext hα (funext fun k ↦ ?_); dsimp only
      rw [hα, tacnodeDiscriminant_def, coeff_sub, coeff_ofNat_mul, coeff_tacnodeBetaPoly]
      simp only [k.isLt, ↓reduceDIte, sub_sub_cancel, ← mul_assoc, mul_comm inv4 4, h4mul, one_mul]
    right_inv := fun P ↦ by
      let α : Fin (m - 1) → R := fun i ↦ tacnodeInverseAlpha m inv2 P.1 (m - 2 - i.1)
      let β : Fin m → R := fun k ↦ inv4 * (((tacnodeNuPoly m α) ^ 2).coeff k.1 - P.1.coeff k.1)
      apply Subtype.ext; change tacnodeDiscriminant m α β = P.1; ext k
      by_cases hgt : 2 * m < k
      · rw [coeff_tacnodeDiscriminant_of_gt α β hgt, P.2.2.2 k hgt]
      · by_cases heq : k = 2 * m
        · rw [heq, coeff_tacnodeDiscriminant_self, P.2.1]
        · by_cases hpred : k = 2 * m - 1
          · rw [hpred, coeff_tacnodeDiscriminant_pred hm, P.2.2.1]
          · by_cases hlt : k < m
            · rw [tacnodeDiscriminant_def, coeff_sub, coeff_ofNat_mul, coeff_tacnodeBetaPoly]
              simp only [hlt, ↓reduceDIte]; dsimp only [β]
              rw [← mul_assoc, h4mul, one_mul, sub_sub_cancel]
            · let t := 2 * m - 2 - k; have ht : t < m - 1 := by omega
              have hα_at : ∀ s (hs : s < m - 1),
                  α ⟨m - 2 - s, by omega⟩ = tacnodeInverseAlpha m inv2 P.1 s :=
                fun s _ ↦ by dsimp only [α]; congr 1; omega
              rw [show k = 2 * m - 2 - t by omega,
                coeff_tacnodeDiscriminant_of_ge α β (by omega), coeff_tacnodeNuPoly_sq_sub m α ht,
                hα_at t ht, Finset.sum_congr rfl fun j _ ↦ by
                  have := j.isLt; rw [hα_at j.1 (by omega), hα_at (t - 2 - j.1) (by omega)],
                tacnodeInverseAlpha_def, ← mul_assoc, h2mul, one_mul, sub_add_cancel] }

@[simp, grind =] theorem tacnodeDiscriminantEquiv_apply (m : ℕ) (hm : 1 ≤ m)
    (h2 : IsUnit (2 : R)) (p : (Fin (m - 1) → R) × (Fin m → R)) :
    (tacnodeDiscriminantEquiv m hm h2 p).1 = tacnodeDiscriminant m p.1 p.2 := rfl

@[simp, grind =] theorem tacnodeDiscriminant_symm_apply (m : ℕ) (hm : 1 ≤ m)
    (h2 : IsUnit (2 : R)) (P : DepressedMonicPoly R (2 * m)) :
    tacnodeDiscriminant m ((tacnodeDiscriminantEquiv m hm h2).symm P).1
      ((tacnodeDiscriminantEquiv m hm h2).symm P).2 = P.1 :=
  congrArg Subtype.val ((tacnodeDiscriminantEquiv m hm h2).apply_symm_apply P)

end DiscriminantBijection

section SliceScalingParityParabola
variable {R : Type*} [CommRing R]
/-- The $m$-plane slice vector $\beta = (\beta_0, 0, \dots, 0) \in R^m$ cutting out $H_p$. -/
def tacnodeSliceBeta (m : ℕ) (β₀ : R) : Fin m → R := fun i ↦ if i.1 = 0 then β₀ else 0

theorem tacnodeSliceBeta_def (m : ℕ) (β₀ : R) :
    tacnodeSliceBeta m β₀ = fun i ↦ if i.1 = 0 then β₀ else 0 := rfl

@[simp, grind =] theorem tacnodeSliceBeta_apply (m : ℕ) (β₀ : R) (i : Fin m) :
    tacnodeSliceBeta m β₀ i = if i.1 = 0 then β₀ else 0 := rfl

@[simp, grind =] theorem tacnodeBetaPoly_tacnodeSliceBeta {m : ℕ} (hm : 1 ≤ m) (β₀ : R) :
    tacnodeBetaPoly m (tacnodeSliceBeta m β₀) = C β₀ := by
  ext k; rw [coeff_tacnodeBetaPoly, coeff_C]
  by_cases hk0 : k = 0
  · subst hk0; simp [show 0 < m by omega]
  · split_ifs <;> simp_all

/-- Slice discriminant factorization $\Delta = (\nu_\alpha - 2\gamma)(\nu_\alpha + 2\gamma)$. -/
theorem tacnodeDiscriminant_slice_eq_mul {m : ℕ} (hm : 1 ≤ m) (α : Fin (m - 1) → R) (γ : R) :
    tacnodeDiscriminant m α (tacnodeSliceBeta m (γ ^ 2)) =
      (tacnodeNuPoly m α - C (2 * γ)) * (tacnodeNuPoly m α + C (2 * γ)) := by
  rw [tacnodeDiscriminant_def, tacnodeBetaPoly_tacnodeSliceBeta hm, map_pow, map_mul, map_ofNat]
  ring

/-- Whenever $2, \gamma \in R^\times$, $\nu_\alpha \mp 2\gamma$ are coprime in $R[X]$. -/
theorem isCoprime_tacnodeNuPoly_sub_add (h2 : IsUnit (2 : R)) {γ : R} (hγ : IsUnit γ)
    (m : ℕ) (α : Fin (m - 1) → R) :
    IsCoprime (tacnodeNuPoly m α - C (2 * γ)) (tacnodeNuPoly m α + C (2 * γ)) := by
  have h4γ : IsUnit (4 * γ) := by rw [show (4 : R) = 2 * 2 by norm_num]; exact (h2.mul h2).mul hγ
  refine ⟨-C (↑h4γ.unit⁻¹ : R), C (↑h4γ.unit⁻¹ : R), ?_⟩
  rw [show -C (↑h4γ.unit⁻¹ : R) * (tacnodeNuPoly m α - C (2 * γ)) +
      C (↑h4γ.unit⁻¹ : R) * (tacnodeNuPoly m α + C (2 * γ)) =
      C ((↑h4γ.unit⁻¹ : R) * (4 * γ)) by simp only [map_mul, map_ofNat]; ring,
    h4γ.val_inv_mul, map_one]

/-- Quasi-homogeneous rescaling of `tacnodeNuPoly`: substituting $z = u w$ pulls out $u^m$. -/
theorem tacnodeNuPoly_comp_C_mul_X (m : ℕ) (u : R) (c : Fin (m - 1) → R) :
    (tacnodeNuPoly m (fun i ↦ u ^ (m - i.1) * c i)).comp (C u * X) =
      C (u ^ m) * tacnodeNuPoly m c := by
  rw [tacnodeNuPoly_def, tacnodeNuPoly_def, add_comp, pow_comp, X_comp, sum_comp, mul_add,
    Finset.mul_sum, mul_pow, map_pow]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, map_mul, map_pow]
  have hpow : (C u : R[X]) ^ (m - i.1) * (C u : R[X]) ^ i.1 = (C u : R[X]) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  linear_combination (C (c i) * X ^ i.1) * hpow

/-- Quasi-homogeneous rescaling of the slice discriminant when $4 \beta_0 = u^{2 m}$. -/
theorem tacnodeDiscriminant_slice_comp_C_mul_X {m : ℕ} (hm : 1 ≤ m) (u β₀ : R)
    (hβ : 4 * β₀ = u ^ (2 * m)) (c : Fin (m - 1) → R) :
    (tacnodeDiscriminant m (fun i ↦ u ^ (m - i.1) * c i) (tacnodeSliceBeta m β₀)).comp
        (C u * X) = C (u ^ (2 * m)) * (tacnodeNuPoly m c ^ 2 - 1) := by
  rw [tacnodeDiscriminant_def, tacnodeBetaPoly_tacnodeSliceBeta hm, sub_comp, pow_comp,
    tacnodeNuPoly_comp_C_mul_X, mul_comp, ofNat_comp, C_comp, mul_pow, ← map_pow, ← pow_mul,
    mul_comm m 2]
  change C (u ^ (2 * m)) * tacnodeNuPoly m c ^ 2 - (4 : R[X]) * C β₀ = _
  rw [show (4 : R[X]) * C β₀ = C (u ^ (2 * m)) by rw [← map_ofNat C 4, ← map_mul, hβ]]; ring

/-- Parity involution $z \mapsto -z$ on `tacnodeNuPoly m α`. -/
theorem tacnodeNuPoly_comp_neg_X (m : ℕ) (α : Fin (m - 1) → R) :
    (tacnodeNuPoly m α).comp (-X) =
      (-1 : R[X]) ^ m * tacnodeNuPoly m (fun i ↦ (-1 : R) ^ (m - i.1) * α i) := by
  have h := tacnodeNuPoly_comp_C_mul_X m (-1 : R) (fun i ↦ (-1 : R) ^ (m - i.1) * α i)
  have hα : (fun i : Fin (m - 1) ↦ (-1 : R) ^ (m - i.1) * ((-1 : R) ^ (m - i.1) * α i)) = α :=
    funext fun i ↦ by rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hα, map_neg, map_one, neg_one_mul, map_pow, map_neg, map_one] at h; exact h

/-- When $m$ is odd, $z \mapsto -z$ interchanges $\nu_\alpha \mp 1$ up to sign. -/
theorem tacnodeNuPoly_sub_add_one_comp_neg_X_of_odd {m : ℕ} (hm : Odd m) (α : Fin (m - 1) → R) :
    (tacnodeNuPoly m α - 1).comp (-X) =
        -(tacnodeNuPoly m (fun i ↦ (-1 : R) ^ (m - i.1) * α i) + 1) ∧
      (tacnodeNuPoly m α + 1).comp (-X) =
        -(tacnodeNuPoly m (fun i ↦ (-1 : R) ^ (m - i.1) * α i) - 1) :=
  ⟨by rw [sub_comp, one_comp, tacnodeNuPoly_comp_neg_X, hm.neg_one_pow]; ring,
   by rw [add_comp, one_comp, tacnodeNuPoly_comp_neg_X, hm.neg_one_pow]; ring⟩

/-- When $m$ is even, $z \mapsto -z$ preserves $\nu_\alpha \mp 1$ up to $\alpha \mapsto \alpha'$. -/
theorem tacnodeNuPoly_sub_add_one_comp_neg_X_of_even {m : ℕ} (hm : Even m) (α : Fin (m - 1) → R) :
    (tacnodeNuPoly m α - 1).comp (-X) =
        tacnodeNuPoly m (fun i ↦ (-1 : R) ^ (m - i.1) * α i) - 1 ∧
      (tacnodeNuPoly m α + 1).comp (-X) =
        tacnodeNuPoly m (fun i ↦ (-1 : R) ^ (m - i.1) * α i) + 1 :=
  ⟨by rw [sub_comp, one_comp, tacnodeNuPoly_comp_neg_X, hm.neg_one_pow, one_mul],
   by rw [add_comp, one_comp, tacnodeNuPoly_comp_neg_X, hm.neg_one_pow, one_mul]⟩

/-- Constant-only vector $(\alpha_0, 0, \dots, 0) \in R^{m-1}$ for the $A_{m-1}$ parabola. -/
def tacnodeConstAlpha (m : ℕ) (α₀ : R) : Fin (m - 1) → R := fun i ↦ if i.1 = 0 then α₀ else 0

theorem tacnodeConstAlpha_def (m : ℕ) (α₀ : R) :
    tacnodeConstAlpha m α₀ = fun i ↦ if i.1 = 0 then α₀ else 0 := rfl

@[simp, grind =] theorem tacnodeConstAlpha_apply (m : ℕ) (α₀ : R) (i : Fin (m - 1)) :
    tacnodeConstAlpha m α₀ i = if i.1 = 0 then α₀ else 0 := rfl

@[simp, grind =] theorem tacnodeNuPoly_tacnodeConstAlpha {m : ℕ} (hm : 2 ≤ m) (α₀ : R) :
    tacnodeNuPoly m (tacnodeConstAlpha m α₀) = X ^ m + C α₀ := by
  rw [tacnodeNuPoly_def]; congr 1; exact tacnodeBetaPoly_tacnodeSliceBeta (m := m - 1) (by omega) α₀

/-- Unibranch $A_{m-1}$ parabola (positive branch): $\Delta = X^m (X^m + 4\gamma)$. -/
theorem tacnodeDiscriminant_unibranch_parabola_pos {m : ℕ} (hm : 2 ≤ m) (γ : R) :
    tacnodeDiscriminant m (tacnodeConstAlpha m (2 * γ)) (tacnodeSliceBeta m (γ ^ 2)) =
      X ^ m * (X ^ m + C (4 * γ)) := by
  rw [tacnodeDiscriminant_slice_eq_mul (by omega), tacnodeNuPoly_tacnodeConstAlpha hm,
    show C (4 * γ) = C (2 * γ) + C (2 * γ) by rw [← map_add]; congr 1; ring]; ring

/-- Unibranch $A_{m-1}$ parabola (negative branch): $\Delta = X^m (X^m - 4\gamma)$. -/
theorem tacnodeDiscriminant_unibranch_parabola_neg {m : ℕ} (hm : 2 ≤ m) (γ : R) :
    tacnodeDiscriminant m (tacnodeConstAlpha m (-(2 * γ))) (tacnodeSliceBeta m (γ ^ 2)) =
      X ^ m * (X ^ m - C (4 * γ)) := by
  rw [tacnodeDiscriminant_slice_eq_mul (by omega), tacnodeNuPoly_tacnodeConstAlpha hm, map_neg,
    show C (4 * γ) = C (2 * γ) + C (2 * γ) by rw [← map_add]; congr 1; ring]; ring

private lemma coeff_X_sub_C_pow_pred {m : ℕ} (hm : 1 ≤ m) (lam : R) :
    ((X - C lam) ^ m).coeff (m - 1) = -((m : R) * lam) := by
  rw [show (X - C lam : R[X]) = X + C (-lam) by rw [map_neg, sub_eq_add_neg], add_pow]
  have hsum : (∑ k ∈ Finset.range (m + 1), X ^ k * C (-lam) ^ (m - k) *
      (m.choose k : R[X])).coeff (m - 1) = ∑ k ∈ Finset.range (m + 1),
        (C ((m.choose k : R) * (-lam) ^ (m - k)) * X ^ k).coeff (m - 1) := by
    change (lcoeff R (m - 1)) _ = _; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show X ^ k * C (-lam) ^ (m - k) * (m.choose k : R[X]) =
        C ((m.choose k : R) * (-lam) ^ (m - k)) * X ^ k by rw [map_mul, map_pow, map_natCast]; ring]
      rfl
  rw [hsum, Finset.sum_eq_single (m - 1)
    (fun k _ hne ↦ by rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  rw [coeff_C_mul, coeff_X_pow_self, mul_one, show m - (m - 1) = 1 by omega, pow_one,
    Nat.choose_symm_of_eq_add (show m = (m - 1) + 1 by omega), Nat.choose_one_right]; ring

/-- Converse characterization of a pure $m$-th power shift: for $2 \le m$ with $(m : R) \in
R^\times$, $\nu_\alpha(z) - c = (z - \lambda)^m$ forces $\lambda = 0$ and
`α = tacnodeConstAlpha m c`. -/
theorem eq_zero_and_tacnodeConstAlpha_of_sub_C_eq_pow {m : ℕ} (hm : 2 ≤ m)
    (hm_unit : IsUnit (m : R)) {α : Fin (m - 1) → R} {c lam : R}
    (hpow : tacnodeNuPoly m α - C c = (X - C lam) ^ m) : lam = 0 ∧ α = tacnodeConstAlpha m c := by
  have hpred := congrArg (fun p : R[X] ↦ p.coeff (m - 1)) hpow
  rw [coeff_sub, coeff_tacnodeNuPoly_pred (by omega), coeff_C, ite_eq_right (by omega), sub_zero,
    coeff_X_sub_C_pow_pred (by omega)] at hpred
  have hlam : lam = 0 := hm_unit.mul_left_cancel (by rw [mul_zero]; linear_combination hpred)
  refine ⟨hlam, ?_⟩; subst hlam; simp only [map_zero, sub_zero] at hpow
  funext i; rw [tacnodeConstAlpha_apply]
  have hi := congrArg (fun p : R[X] ↦ p.coeff i.1) (eq_add_of_sub_eq hpow)
  rw [coeff_tacnodeNuPoly_of_lt α i.isLt, coeff_add, coeff_X_pow, ite_eq_right (by omega),
    zero_add, coeff_C] at hi; exact hi

/-- Characterization of the unibranch $A_{m-1}$ parabola: for $2 \le m$ with $(m : R) \in R^\times$,
$\nu_\alpha(z) - 2\gamma = (z - \lambda)^m$ forces $\lambda = 0$, $\alpha_0 = 2\gamma$,
$\alpha_i = 0$ ($i \ge 1$), and $\alpha_0^2 = 4 \gamma^2$. -/
theorem unibranch_parabola_of_tacnodeNuPoly_sub_eq_pow {m : ℕ} (hm : 2 ≤ m)
    (hm_unit : IsUnit (m : R)) {α : Fin (m - 1) → R} {γ lam : R}
    (hpow : tacnodeNuPoly m α - C (2 * γ) = (X - C lam) ^ m) :
    lam = 0 ∧ α ⟨0, by omega⟩ = 2 * γ ∧ (∀ i : Fin (m - 1), 0 < i.1 → α i = 0) ∧
      α ⟨0, by omega⟩ ^ 2 = 4 * γ ^ 2 := by
  obtain ⟨hlam, hα⟩ := eq_zero_and_tacnodeConstAlpha_of_sub_C_eq_pow hm hm_unit hpow
  refine ⟨hlam, by rw [hα, tacnodeConstAlpha_apply]; simp,
    fun i hi ↦ by rw [hα, tacnodeConstAlpha_apply, ite_eq_right (by omega)],
    by rw [hα, tacnodeConstAlpha_apply]; simp; ring⟩

end SliceScalingParityParabola

section SliceDomainMultiplicity
variable {R : Type*} [CommRing R] [IsDomain R]
/-- Over a domain $R$ with $2, \gamma \ne 0$, $\nu_\alpha \mp 2\gamma$ share no root in $R$. -/
theorem not_isRoot_tacnodeNuPoly_sub_and_add (h2 : (2 : R) ≠ 0) {γ : R} (hγ : γ ≠ 0) (m : ℕ)
    (α : Fin (m - 1) → R) (z₀ : R) :
    ¬ ((tacnodeNuPoly m α - C (2 * γ)).IsRoot z₀ ∧ (tacnodeNuPoly m α + C (2 * γ)).IsRoot z₀) := by
  rintro ⟨hsub, hadd⟩
  rw [IsRoot.def, eval_sub, eval_C] at hsub; rw [IsRoot.def, eval_add, eval_C] at hadd
  rcases mul_eq_zero.mp (by linear_combination hadd - hsub : 2 * (2 * γ) = 0) with h | h
  · exact h2 h
  · rcases mul_eq_zero.mp h with h | h <;> [exact h2 h; exact hγ h]

/-- Over a domain $R$ with $1 \le m$, the slice discriminant root multiplicity at $z_0$ equals
the sum of the root multiplicities of $\nu_\alpha \mp 2\gamma$. -/
theorem rootMultiplicity_tacnodeDiscriminant_slice {m : ℕ} (hm : 1 ≤ m) (α : Fin (m - 1) → R)
    (γ z₀ : R) : (tacnodeDiscriminant m α (tacnodeSliceBeta m (γ ^ 2))).rootMultiplicity z₀ =
      (tacnodeNuPoly m α - C (2 * γ)).rootMultiplicity z₀ +
        (tacnodeNuPoly m α + C (2 * γ)).rootMultiplicity z₀ := by
  rw [tacnodeDiscriminant_slice_eq_mul hm]
  exact Polynomial.rootMultiplicity_mul (by
    rw [← tacnodeDiscriminant_slice_eq_mul hm]
    exact (monic_tacnodeDiscriminant m α (tacnodeSliceBeta m (γ ^ 2))).ne_zero)

/-- Over a domain $R$ with $2, \gamma \ne 0$, at least one of $\nu_\alpha \mp 2\gamma$ has root
multiplicity $0$ at $z_0$. -/
theorem rootMultiplicity_tacnodeNuPoly_sub_eq_zero_or_add_eq_zero (h2 : (2 : R) ≠ 0) {γ : R}
    (hγ : γ ≠ 0) (m : ℕ) (α : Fin (m - 1) → R) (z₀ : R) :
    (tacnodeNuPoly m α - C (2 * γ)).rootMultiplicity z₀ = 0 ∨
      (tacnodeNuPoly m α + C (2 * γ)).rootMultiplicity z₀ = 0 := by
  by_contra h; push Not at h
  exact not_isRoot_tacnodeNuPoly_sub_and_add h2 hγ m α z₀
    ⟨(Polynomial.rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero h.1)).2,
     (Polynomial.rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero h.2)).2⟩

private lemma rootMultiplicity_X_pow_mul_add_C_zero {m : ℕ} (hm : 1 ≤ m) {c : R} (hc : c ≠ 0) :
    ((X ^ m : R[X]) * (X ^ m + C c)).rootMultiplicity 0 = m := by
  have hev : (X ^ m + C c : R[X]).eval 0 = c := by
    rw [eval_add, eval_pow, eval_X, eval_C, zero_pow (by omega), zero_add]
  have hne : (X ^ m : R[X]) * (X ^ m + C c) ≠ 0 :=
    mul_ne_zero (pow_ne_zero m X_ne_zero) fun h ↦ hc (by rw [← hev, h, eval_zero])
  rw [Polynomial.rootMultiplicity_mul hne,
    show (X ^ m : R[X]).rootMultiplicity 0 = m by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : R) m,
    Polynomial.rootMultiplicity_eq_zero (by rw [IsRoot.def, hev]; exact hc), add_zero]

/-- Positive-branch $A_{m-1}$ parabola discriminant has root multiplicity $m$ at $0$. -/
theorem rootMultiplicity_tacnodeDiscriminant_unibranch_parabola_pos {m : ℕ} (hm : 2 ≤ m) {γ : R}
    (hγ : 4 * γ ≠ 0) : (tacnodeDiscriminant m (tacnodeConstAlpha m (2 * γ))
        (tacnodeSliceBeta m (γ ^ 2))).rootMultiplicity 0 = m := by
  rw [tacnodeDiscriminant_unibranch_parabola_pos hm]
  exact rootMultiplicity_X_pow_mul_add_C_zero (by omega) hγ

/-- Negative-branch $A_{m-1}$ parabola discriminant has root multiplicity $m$ at $0$. -/
theorem rootMultiplicity_tacnodeDiscriminant_unibranch_parabola_neg {m : ℕ} (hm : 2 ≤ m) {γ : R}
    (hγ : 4 * γ ≠ 0) : (tacnodeDiscriminant m (tacnodeConstAlpha m (-(2 * γ)))
        (tacnodeSliceBeta m (γ ^ 2))).rootMultiplicity 0 = m := by
  rw [tacnodeDiscriminant_unibranch_parabola_neg hm,
    show (X ^ m : R[X]) - C (4 * γ) = X ^ m + C (-(4 * γ)) by rw [map_neg, sub_eq_add_neg]]
  exact rootMultiplicity_X_pow_mul_add_C_zero (by omega) (neg_ne_zero.mpr hγ)

end SliceDomainMultiplicity

section JetTangencyFiltration
variable {R : Type*} [CommRing R]
/-- The $r$-th jet tangency filtration submodule
$W_r = \{(\alpha, \beta) \mid \forall i \ge r,\; \beta_i = 0\}$ of $R^{m-1} \times R^m$. -/
def tacnodeBetaVanishSubspace (m r : ℕ) : Submodule R ((Fin (m - 1) → R) × (Fin m → R)) where
  carrier := {p | ∀ i : Fin m, r ≤ i.1 → p.2 i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i hi := by simp [ha i hi]

@[simp, grind =] theorem mem_tacnodeBetaVanishSubspace (m r : ℕ)
    (p : (Fin (m - 1) → R) × (Fin m → R)) :
    p ∈ tacnodeBetaVanishSubspace (R := R) m r ↔ ∀ i : Fin m, r ≤ i.1 → p.2 i = 0 := Iff.rfl

/-- Explicit $R$-linear equivalence $W_r \simeq_R R^{m-1} \times R^{\min(r, m)}$. -/
def tacnodeBetaVanishSubspaceLinearEquiv (m r : ℕ) :
    tacnodeBetaVanishSubspace (R := R) m r ≃ₗ[R] (Fin (m - 1) → R) × (Fin (min r m) → R) where
  toFun p := (p.1.1, fun i ↦ p.1.2 ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_right r m)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨(q.1, fun i ↦ if hi : i.1 < r then q.2 ⟨i.1, lt_min hi i.isLt⟩ else 0),
    fun i hi ↦ by simp [not_lt.mpr hi]⟩
  left_inv p := Subtype.ext (Prod.ext rfl (funext fun i ↦ by
    by_cases hi : i.1 < r <;> [simp [hi]; simp [hi, p.2 i (not_lt.mp hi)]]))
  right_inv q := Prod.ext rfl (funext fun i ↦ by simp [lt_of_lt_of_le i.isLt (Nat.min_le_left r m)])

@[simp, grind =] theorem tacnodeBetaVanishSubspaceLinearEquiv_apply (m r : ℕ)
    (p : tacnodeBetaVanishSubspace (R := R) m r) : tacnodeBetaVanishSubspaceLinearEquiv m r p =
      (p.1.1, fun i ↦ p.1.2 ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_right r m)⟩) := rfl

/-- Monotonicity of the jet tangency filtration: $r_1 \le r_2 \implies W_{r_1} \le W_{r_2}$. -/
theorem tacnodeBetaVanishSubspace_mono {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    tacnodeBetaVanishSubspace (R := R) m r₁ ≤ tacnodeBetaVanishSubspace m r₂ :=
  fun _ hp i hi ↦ hp i (h.trans hi)

/-- Identification of $r = 0$ ($V_{1^m}$): membership in $W_0$ is equivalent to $\beta = 0$. -/
theorem mem_tacnodeBetaVanishSubspace_zero (m : ℕ) (p : (Fin (m - 1) → R) × (Fin m → R)) :
    p ∈ tacnodeBetaVanishSubspace (R := R) m 0 ↔ p.2 = 0 := by simp [funext_iff]

/-- Identification of $r = 1$ ($H_p$): for $1 \le m$, $p \in W_1 \iff \exists \beta_0,
p_2 = \mathrm{tacnodeSliceBeta}\,m\,\beta_0$. -/
theorem mem_tacnodeBetaVanishSubspace_one {m : ℕ} (hm : 1 ≤ m)
    (p : (Fin (m - 1) → R) × (Fin m → R)) :
    p ∈ tacnodeBetaVanishSubspace (R := R) m 1 ↔ ∃ β₀ : R, p.2 = tacnodeSliceBeta m β₀ := by
  rw [mem_tacnodeBetaVanishSubspace]
  refine ⟨fun hp ↦ ⟨p.2 ⟨0, by omega⟩, funext fun i ↦ ?_⟩,
    fun ⟨β₀, hβ⟩ i hi ↦ by rw [hβ, tacnodeSliceBeta_apply, ite_eq_right (by omega)]⟩
  rw [tacnodeSliceBeta_apply]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]; rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
  · simp only [hi, ↓reduceIte]; exact hp i (by omega)

/-- Identification of $r = m$ (full $T^1$): $W_m = \top$. -/
@[simp, grind =] theorem tacnodeBetaVanishSubspace_self (m : ℕ) :
    tacnodeBetaVanishSubspace (R := R) m m = ⊤ := by
  ext p; simp only [mem_tacnodeBetaVanishSubspace, Submodule.mem_top, iff_true]
  exact fun i hi ↦ absurd hi (not_le.mpr i.isLt)

/-- Over any nontrivial commutative ring $R$, $W_r$ is strictly increasing on $0 \le r \le m$. -/
theorem tacnodeBetaVanishSubspace_strictMono [Nontrivial R] {m r₁ r₂ : ℕ} (h₁ : r₁ < r₂)
    (h₂ : r₂ ≤ m) : tacnodeBetaVanishSubspace (R := R) m r₁ < tacnodeBetaVanishSubspace m r₂ := by
  refine lt_of_le_of_ne (tacnodeBetaVanishSubspace_mono (le_of_lt h₁)) fun heq ↦ ?_
  let p : (Fin (m - 1) → R) × (Fin m → R) := (0, fun i ↦ if i.1 = r₁ then 1 else 0)
  have hp2 : p ∈ tacnodeBetaVanishSubspace (R := R) m r₂ := fun i hi ↦ by
    dsimp only [p]; rw [ite_eq_right (by omega)]
  have h10 := (heq.symm ▸ hp2 : p ∈ tacnodeBetaVanishSubspace (R := R) m r₁) ⟨r₁, by omega⟩ le_rfl
  dsimp only [p] at h10; simp only [↓reduceIte] at h10; exact one_ne_zero h10

/-- Over any nontrivial commutative ring $R$, the rank of $W_r$ is $(m - 1) + \min(r, m)$. -/
theorem finrank_tacnodeBetaVanishSubspace [Nontrivial R] (m r : ℕ) :
    Module.finrank R (tacnodeBetaVanishSubspace (R := R) m r) = (m - 1) + min r m := by
  rw [(tacnodeBetaVanishSubspaceLinearEquiv m r).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]

/-- Dimension of $W_0 = V_{1^m}$ is $m - 1$. -/
theorem finrank_tacnodeBetaVanishSubspace_zero [Nontrivial R] (m : ℕ) :
    Module.finrank R (tacnodeBetaVanishSubspace (R := R) m 0) = m - 1 := by
  rw [finrank_tacnodeBetaVanishSubspace, Nat.zero_min, add_zero]

/-- For $1 \le m$, the dimension of $W_1 = H_p$ is $m$. -/
theorem finrank_tacnodeBetaVanishSubspace_one [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank R (tacnodeBetaVanishSubspace (R := R) m 1) = m := by
  rw [finrank_tacnodeBetaVanishSubspace, min_eq_left hm]; omega

/-- For $1 \le m$, the dimension of $W_m = T^1$ is $2 m - 1 = \tau(A_{2m-1})$. -/
theorem finrank_tacnodeBetaVanishSubspace_self [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank R (tacnodeBetaVanishSubspace (R := R) m m) = 2 * m - 1 := by
  rw [finrank_tacnodeBetaVanishSubspace, min_self]; omega

end JetTangencyFiltration

section RationalWitnesses
/-- Simple tacnode ($m = 2$, $A_3$) witness over $\mathbb{Q}$: $\dim T^1 = 3$, $\dim H_p = 2$. -/
theorem finrank_tacnode_A3_rat :
    Module.finrank ℚ (tacnodeBetaVanishSubspace (R := ℚ) 2 2) = 3 ∧
      Module.finrank ℚ (tacnodeBetaVanishSubspace (R := ℚ) 2 1) = 2 :=
  ⟨finrank_tacnodeBetaVanishSubspace_self (R := ℚ) (m := 2) (by omega),
   finrank_tacnodeBetaVanishSubspace_one (R := ℚ) (m := 2) (by omega)⟩

/-- Positive and negative singular-point witnesses for $m = 2$ ($A_3$) over $\mathbb{Q}$. -/
theorem tacnode_A3_singular_and_smooth_rat :
    IsTacnodeSingularPoint (R := ℚ) 2 (fun _ ↦ 0) (fun _ ↦ 0) 0 0 ∧
      ¬ IsTacnodeSingularPoint (R := ℚ) 2 (fun _ ↦ 0) (tacnodeSliceBeta 2 1) 0 0 := by
  have h2 : IsUnit (2 : ℚ) := by norm_num
  rw [isTacnodeSingularPoint_iff_discriminant h2, isTacnodeSingularPoint_iff_discriminant h2]
  refine ⟨⟨by simp, by simp, ?_⟩, fun ⟨_, hΔ, _⟩ ↦ ?_⟩
  · rw [tacnodeDiscriminant_def, tacnodeNuPoly_def, tacnodeBetaPoly_def]; simp [derivative_pow]
  · rw [eval_tacnodeDiscriminant, tacnodeBetaPoly_tacnodeSliceBeta (by omega)] at hΔ; simp at hΔ

/-- $A_5$-tacnode ($m = 3$) witness over $\mathbb{Q}$: $\dim T^1 = 5$ and $\dim H_p = 3$. -/
theorem finrank_tacnode_A5_rat :
    Module.finrank ℚ (tacnodeBetaVanishSubspace (R := ℚ) 3 3) = 5 ∧
      Module.finrank ℚ (tacnodeBetaVanishSubspace (R := ℚ) 3 1) = 3 :=
  ⟨finrank_tacnodeBetaVanishSubspace_self (R := ℚ) (m := 3) (by omega),
   finrank_tacnodeBetaVanishSubspace_one (R := ℚ) (m := 3) (by omega)⟩

/-- Parameter vector $\alpha = (0, 5, 0, -10/3)$ for the quintic Shabat polynomial ($m = 5$). -/
def shabatQuinticAlpha : Fin 4 → ℚ := ![0, 5, 0, -10 / 3]

theorem shabatQuinticAlpha_def : shabatQuinticAlpha = ![0, 5, 0, -10 / 3] := rfl

private lemma rat_C_mul_inv (n : ℕ) (hn : (n : ℚ) ≠ 0) : (n : ℚ[X]) * C ((n : ℚ)⁻¹) = 1 := by
  rw [← map_natCast C n, ← map_mul, mul_inv_cancel₀ hn, map_one]

/-- Explicit polynomial expansion $P(w) = w^5 - \frac{10}{3} w^3 + 5 w$. -/
theorem tacnodeNuPoly_shabatQuintic :
    tacnodeNuPoly 5 shabatQuinticAlpha = X ^ 5 - C (10 / 3 : ℚ) * X ^ 3 + C 5 * X := by
  rw [tacnodeNuPoly_def, Fin.sum_univ_four, show shabatQuinticAlpha 0 = 0 from rfl,
    show shabatQuinticAlpha 1 = 5 from rfl, show shabatQuinticAlpha 2 = 0 from rfl,
    show shabatQuinticAlpha 3 = -10 / 3 from rfl,
    show C (-10 / 3 : ℚ) = -C (10 / 3 : ℚ) by rw [← map_neg]; ring_nf]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, pow_zero,
    pow_one, map_zero, zero_mul, zero_add]; ring

/-- Minus-branch factorization $P(w) - \frac{8}{3} = (w - 1)^3 (w^2 + 3 w + \frac{8}{3})$. -/
theorem tacnodeNuPoly_shabatQuintic_sub :
    tacnodeNuPoly 5 shabatQuinticAlpha - C (2 * (4 / 3 : ℚ)) =
      (X - C 1) ^ 3 * (X ^ 2 + C 3 * X + C (8 / 3 : ℚ)) := by
  rw [tacnodeNuPoly_shabatQuintic, show (2 * (4 / 3 : ℚ)) = 8 / 3 by norm_num]
  simp only [div_eq_mul_inv, map_mul, map_ofNat, map_one]
  linear_combination (-6 * X ^ 3 + 8 * X ^ 2 - 8 * X) * rat_C_mul_inv 3 (by norm_num)

/-- Plus-branch factorization $P(w) + \frac{8}{3} = (w + 1)^3 (w^2 - 3 w + \frac{8}{3})$. -/
theorem tacnodeNuPoly_shabatQuintic_add :
    tacnodeNuPoly 5 shabatQuinticAlpha + C (2 * (4 / 3 : ℚ)) =
      (X + C 1) ^ 3 * (X ^ 2 - C 3 * X + C (8 / 3 : ℚ)) := by
  rw [tacnodeNuPoly_shabatQuintic, show (2 * (4 / 3 : ℚ)) = 8 / 3 by norm_num]
  simp only [div_eq_mul_inv, map_mul, map_ofNat, map_one]
  linear_combination (-6 * X ^ 3 - 8 * X ^ 2 - 8 * X) * rat_C_mul_inv 3 (by norm_num)

/-- Complete discriminant factorization for the quintic Shabat witness ($m = 5$, $\gamma = 4/3$). -/
theorem tacnodeDiscriminant_shabatQuintic :
    tacnodeDiscriminant 5 shabatQuinticAlpha (tacnodeSliceBeta 5 ((4 / 3 : ℚ) ^ 2)) =
      (X - C 1) ^ 3 * (X + C 1) ^ 3 *
        ((X ^ 2 + C 3 * X + C (8 / 3 : ℚ)) * (X ^ 2 - C 3 * X + C (8 / 3 : ℚ))) := by
  rw [tacnodeDiscriminant_slice_eq_mul (by omega), tacnodeNuPoly_shabatQuintic_sub,
    tacnodeNuPoly_shabatQuintic_add]; ring

private lemma rootMultiplicity_cube_mul_of_ne (a : ℚ) {q : ℚ[X]} (hq : q.eval a ≠ 0) :
    ((X - C a) ^ 3 * q).rootMultiplicity a = 3 := by
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 (X_sub_C_ne_zero a))
      fun h ↦ hq (by rw [h, eval_zero])),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero (by rw [IsRoot.def]; exact hq), add_zero]

/-- The quintic Shabat discriminant has root multiplicity $3$ at $w = 1$. -/
theorem rootMultiplicity_tacnodeDiscriminant_shabatQuintic_one :
    (tacnodeDiscriminant 5 shabatQuinticAlpha
        (tacnodeSliceBeta 5 ((4 / 3 : ℚ) ^ 2))).rootMultiplicity 1 = 3 := by
  rw [rootMultiplicity_tacnodeDiscriminant_slice (by omega), tacnodeNuPoly_shabatQuintic_sub,
    tacnodeNuPoly_shabatQuintic_add, rootMultiplicity_cube_mul_of_ne 1 (by norm_num),
    Polynomial.rootMultiplicity_eq_zero (by rw [IsRoot.def]; norm_num), add_zero]

/-- The quintic Shabat discriminant has root multiplicity $3$ at $w = -1$. -/
theorem rootMultiplicity_tacnodeDiscriminant_shabatQuintic_neg_one :
    (tacnodeDiscriminant 5 shabatQuinticAlpha
        (tacnodeSliceBeta 5 ((4 / 3 : ℚ) ^ 2))).rootMultiplicity (-1) = 3 := by
  rw [rootMultiplicity_tacnodeDiscriminant_slice (by omega), tacnodeNuPoly_shabatQuintic_sub,
    tacnodeNuPoly_shabatQuintic_add,
    show (X + C 1 : ℚ[X]) = X - C (-1) by rw [map_neg, sub_neg_eq_add],
    Polynomial.rootMultiplicity_eq_zero (by rw [IsRoot.def]; norm_num),
    rootMultiplicity_cube_mul_of_ne (-1) (by norm_num), zero_add]

private lemma separable_shabat_quad (s : ℚ) (hs : s ^ 2 = 9) :
    Polynomial.Separable (X ^ 2 + C s * X + C (8 / 3 : ℚ)) := by
  rw [Polynomial.Separable, show Polynomial.derivative (X ^ 2 + C s * X + C (8 / 3 : ℚ)) =
    C 2 * X + C s by simp [derivative_pow, map_ofNat]]
  refine ⟨C (12 / 5 : ℚ), -(C (6 / 5 : ℚ) * X + C (3 / 5 * s : ℚ)), ?_⟩
  have hcs : C s ^ 2 = 9 := by rw [← map_pow, hs, map_ofNat]
  simp only [div_eq_mul_inv, map_mul, map_ofNat]
  linear_combination 32 * C (5⁻¹ : ℚ) * rat_C_mul_inv 3 (by norm_num) +
    rat_C_mul_inv 5 (by norm_num) - 3 * C (5⁻¹ : ℚ) * hcs

/-- The degree-$4$ cofactor $(w^2 + 3 w + \frac{8}{3})(w^2 - 3 w + \frac{8}{3})$ of the quintic
Shabat discriminant is separable over $\mathbb{Q}$ and nonvanishing at $w = \pm 1$. -/
theorem separable_shabatQuintic_quartic_cofactor :
    Polynomial.Separable
        ((X ^ 2 + C 3 * X + C (8 / 3 : ℚ)) * (X ^ 2 - C 3 * X + C (8 / 3 : ℚ))) ∧
      ((X ^ 2 + C 3 * X + C (8 / 3 : ℚ)) * (X ^ 2 - C 3 * X + C (8 / 3 : ℚ))).eval 1 ≠ 0 ∧
      ((X ^ 2 + C 3 * X + C (8 / 3 : ℚ)) * (X ^ 2 - C 3 * X + C (8 / 3 : ℚ))).eval (-1) ≠ 0 := by
  let p : ℚ[X] := X ^ 2 + C 3 * X + C (8 / 3 : ℚ)
  let q : ℚ[X] := X ^ 2 - C 3 * X + C (8 / 3 : ℚ)
  have hsep_p : Polynomial.Separable p := separable_shabat_quad 3 (by norm_num)
  have hsep_q : Polynomial.Separable q := by
    simpa [q, map_neg, sub_eq_add_neg] using separable_shabat_quad (-3) (by norm_num)
  have hcop : IsCoprime p q := by
    refine ⟨C (3 / 16 : ℚ) - C (1 / 16 : ℚ) * X, C (3 / 16 : ℚ) + C (1 / 16 : ℚ) * X, ?_⟩
    dsimp only [p, q]; simp only [div_eq_mul_inv, map_mul, map_ofNat, one_mul]
    linear_combination 16 * C (16⁻¹ : ℚ) * rat_C_mul_inv 3 (by norm_num) +
      rat_C_mul_inv 16 (by norm_num)
  exact ⟨hsep_p.mul hsep_q hcop, by change (p * q).eval 1 ≠ 0; dsimp only [p, q]; norm_num,
    by change (p * q).eval (-1) ≠ 0; dsimp only [p, q]; norm_num⟩

end RationalWitnesses

end TauCeti.Deformation
