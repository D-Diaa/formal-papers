/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Binary Homogeneous Polynomial Representations of GL₂ × GL₁ and Invariant Pairings

This module constructs the degree-$\kappa$ bivariate homogeneous polynomial module
$\mathcal{L}_\kappa(R)$, its right-row matrix and $\mathrm{GL}_2(R) \times R^\times$ representations
$\rho_\kappa$, $\rho_{(k_1, \kappa, k_3)}$, and $\rho_{(k_1, \kappa, k_3)}^\vee$, the normalized
contragredient binomial pairing $\ell_\kappa$, and the diagonal invariant tensor identity
$\ell_\kappa\bigl((X \otimes Y' - Y \otimes X')^\kappa\bigr) = \kappa + 1$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BinaryHomogeneousRep.HomogPoly`, `PaperLib.BinaryHomogeneousRep.monomial`,
  `PaperLib.BinaryHomogeneousRep.eval`, `PaperLib.BinaryHomogeneousRep.linearFormPow`: the free
  $R$-module of degree-$\kappa$ homogeneous polynomials in $(X, Y)$, monomial basis
  $X^j Y^{\kappa - j}$, two-variable evaluation, and $\kappa$-th powers $(a X + b Y)^\kappa$.
* `PaperLib.BinaryHomogeneousRep.matAct`, `PaperLib.BinaryHomogeneousRep.rhoKappa`,
  `PaperLib.BinaryHomogeneousRep.symplecticJ2`, `PaperLib.BinaryHomogeneousRep.naturalInvolution`,
  `PaperLib.BinaryHomogeneousRep.rhoWeight`, `PaperLib.BinaryHomogeneousRep.rhoWeightDual`:
  right-row action $(P, M) \mapsto P((X, Y) M)$, $\mathrm{GL}_2(R)$-representation $\rho_\kappa$,
  standard symplectic matrix $J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$, symplectic
  involution $P^\natural(X, Y) = P(-Y, X)$, and twisted contragredient $\mathrm{GL}_2(R) \times
  R^\times$ actions.
* `PaperLib.BinaryHomogeneousRep.binomPairing`: normalized alternating binomial pairing
  $\ell_\kappa(X^j Y^{\kappa - j}, X'^i Y'^{\kappa - i}) = (-1)^i \binom{\kappa}{i}^{-1}
  \delta_{i + j, \kappa}$ over any commutative $\mathbb{Q}$-algebra $R$.

## Main results

* `PaperLib.BinaryHomogeneousRep.eval_matAct`, `PaperLib.BinaryHomogeneousRep.matAct_one`,
  `PaperLib.BinaryHomogeneousRep.matAct_mul`,
  `PaperLib.BinaryHomogeneousRep.matAct_linearFormPow`,
  `PaperLib.BinaryHomogeneousRep.matAct_smul`: functoriality and evaluation formulas for the
  right-row action of $M_2(R)$.
* `PaperLib.BinaryHomogeneousRep.symplecticJ2_conj_eq_det_smul_transpose_inv`: exact $2 \times 2$
  adjugate identity $J \alpha (-J) = (\det \alpha) \cdot {}^t \alpha^{-1}$ for
  $\alpha \in \mathrm{GL}_2(R)$.
* `PaperLib.BinaryHomogeneousRep.binomPairing_linearFormPow`,
  `PaperLib.BinaryHomogeneousRep.binomPairing_matAct`,
  `PaperLib.BinaryHomogeneousRep.binomPairing_rhoWeight_invariant`,
  `PaperLib.BinaryHomogeneousRep.binomPairing_diagInvariantSum`: exact pairing of $\kappa$-th
  powers of linear forms, determinant covariance $\ell_\kappa(\rho_\kappa(M) P, \rho_\kappa(M) Q) =
  (\det M)^\kappa \ell_\kappa(P, Q)$, contragredient $\mathrm{GL}_2(R) \times R^\times$-invariance,
  and contraction of the diagonal invariant tensor to $\kappa + 1$.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, Vol. 129, Springer, 2004 (orig. 1991), doi:10.1007/978-1-4612-0979-9, MR1153249.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Graduate Texts in
  Mathematics, Vol. 255, Springer, 2009, doi:10.1007/978-0-387-79852-3.
* H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, 1947 (orig. 1939), doi:10.1515/9781400883905.

## Tags

representation theory, binary forms, symmetric power, general linear group, contragredient pairing
-/

public section

namespace PaperLib.BinaryHomogeneousRep

/-! ### Degree-$\kappa$ Homogeneous Bivariate Polynomials and Matrix Actions -/

/-- The free $R$-module $\mathcal{L}_\kappa(R)$ of homogeneous polynomials
$P(X, Y) = \sum_{j = 0}^\kappa P(j) X^j Y^{\kappa - j}$ of degree $\kappa \in \mathbb{N}$,
represented in its monomial coordinate basis indexed by `Fin (κ + 1)`. -/
abbrev HomogPoly (κ : ℕ) (R : Type*) : Type _ := Fin (κ + 1) → R

/-- The $j$-th basis monomial $X^j Y^{\kappa - j} \in \mathcal{L}_\kappa(R)$. -/
@[expose]
def monomial (κ : ℕ) (R : Type*) [CommRing R] (j : Fin (κ + 1)) : HomogPoly κ R :=
  Pi.single j 1

@[simp]
theorem monomial_apply_self {R : Type*} [CommRing R] (κ : ℕ) (j : Fin (κ + 1)) :
    monomial κ R j j = 1 :=
  Pi.single_eq_same j 1

theorem monomial_apply_of_ne {R : Type*} [CommRing R] (κ : ℕ) {i j : Fin (κ + 1)} (h : i ≠ j) :
    monomial κ R j i = 0 :=
  Pi.single_eq_of_ne h 1

/-- Expansion of any $P \in \mathcal{L}_\kappa(R)$ in the monomial basis. -/
theorem eq_sum_smul_monomial {R : Type*} [CommRing R] {κ : ℕ} (P : HomogPoly κ R) :
    P = ∑ j : Fin (κ + 1), P j • monomial κ R j := by
  ext m
  simp [Finset.sum_apply, monomial, Pi.single_apply]

/-- Evaluates $P \in \mathcal{L}_\kappa(R)$ at $(x, y) \in R \times R$. -/
@[expose]
def eval {R : Type*} [CommRing R] {κ : ℕ} (P : HomogPoly κ R) (x y : R) : R :=
  ∑ j : Fin (κ + 1), P j * x ^ (j : ℕ) * y ^ (κ - (j : ℕ))

/-- Definitional unfolding of `PaperLib.BinaryHomogeneousRep.eval`. -/
theorem eval_def {R : Type*} [CommRing R] {κ : ℕ} (P : HomogPoly κ R) (x y : R) :
    eval P x y = ∑ j : Fin (κ + 1), P j * x ^ (j : ℕ) * y ^ (κ - (j : ℕ)) :=
  rfl

@[simp]
theorem eval_zero {R : Type*} [CommRing R] (κ : ℕ) (x y : R) :
    eval (0 : HomogPoly κ R) x y = 0 := by
  simp [eval_def]

@[simp]
theorem eval_add {R : Type*} [CommRing R] {κ : ℕ} (P Q : HomogPoly κ R) (x y : R) :
    eval (P + Q) x y = eval P x y + eval Q x y := by
  simp [eval_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem eval_smul {R : Type*} [CommRing R] {κ : ℕ} (c : R) (P : HomogPoly κ R) (x y : R) :
    eval (c • P) x y = c * eval P x y := by
  simp [eval_def, Finset.mul_sum, mul_assoc]

@[simp]
theorem eval_sum {ι R : Type*} [CommRing R] {κ : ℕ} (s : Finset ι)
    (F : ι → HomogPoly κ R) (x y : R) :
    eval (∑ u ∈ s, F u) x y = ∑ u ∈ s, eval (F u) x y := by
  simp only [eval_def, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

@[simp]
theorem eval_monomial {R : Type*} [CommRing R] {κ : ℕ} (j : Fin (κ + 1)) (x y : R) :
    eval (monomial κ R j) x y = x ^ (j : ℕ) * y ^ (κ - (j : ℕ)) := by
  rw [eval_def, Finset.sum_eq_single j]
  · simp [monomial]
  · intro i _ hij
    simp [monomial_apply_of_ne κ hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Degree-$\kappa$ homogeneity $P(t x, t y) = t^\kappa P(x, y)$. -/
theorem eval_smul_vars {R : Type*} [CommRing R] {κ : ℕ} (P : HomogPoly κ R) (t x y : R) :
    eval P (t * x) (t * y) = t ^ κ * eval P x y := by
  rw [eval_def, eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) + (κ - (j : ℕ)) = κ := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)
  calc P j * (t * x) ^ (j : ℕ) * (t * y) ^ (κ - (j : ℕ))
      = P j * (t ^ (j : ℕ) * t ^ (κ - (j : ℕ))) * (x ^ (j : ℕ) * y ^ (κ - (j : ℕ))) := by
          rw [mul_pow, mul_pow]
          ring
    _ = t ^ κ * (P j * x ^ (j : ℕ) * y ^ (κ - (j : ℕ))) := by
          rw [← pow_add, hj]
          ring

/-- The $\kappa$-th power $(a X + b Y)^\kappa \in \mathcal{L}_\kappa(R)$ of a binary linear form. -/
@[expose]
def linearFormPow {R : Type*} [CommRing R] (κ : ℕ) (a b : R) : HomogPoly κ R :=
  fun j ↦ (Nat.choose κ j : R) * a ^ (j : ℕ) * b ^ (κ - (j : ℕ))

theorem linearFormPow_apply {R : Type*} [CommRing R] (κ : ℕ) (a b : R) (j : Fin (κ + 1)) :
    linearFormPow κ a b j = (Nat.choose κ j : R) * a ^ (j : ℕ) * b ^ (κ - (j : ℕ)) :=
  rfl

/-- Evaluating `linearFormPow κ a b` at $(x, y)$ gives $(a x + b y)^\kappa$. -/
theorem eval_linearFormPow {R : Type*} [CommRing R] (κ : ℕ) (a b x y : R) :
    eval (linearFormPow κ a b) x y = (a * x + b * y) ^ κ := by
  rw [eval_def, add_pow, ← Fin.sum_univ_eq_sum_range (fun m ↦
    (a * x) ^ m * (b * y) ^ (κ - m) * (Nat.choose κ m : R)) (κ + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [linearFormPow_apply, mul_pow, mul_pow]
  ring

/-! ### Homogeneous Multiplication and Generic Polynomial Determination -/

private def polyMul {R : Type*} [CommRing R] {m n : ℕ}
    (P : HomogPoly m R) (Q : HomogPoly n R) : HomogPoly (m + n) R :=
  fun k ↦ ∑ ab ∈ Finset.univ.filter
    (fun ab : Fin (m + 1) × Fin (n + 1) ↦ (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ)),
    P ab.1 * Q ab.2

private lemma eval_polyMul {R : Type*} [CommRing R] {m n : ℕ}
    (P : HomogPoly m R) (Q : HomogPoly n R) (x y : R) :
    eval (polyMul P Q) x y = eval P x y * eval Q x y := by
  rw [eval_def, eval_def, eval_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let idx : Fin (m + 1) × Fin (n + 1) → Fin (m + n + 1) :=
    fun ab ↦ ⟨(ab.1 : ℕ) + (ab.2 : ℕ), by omega⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))))
    (t := (Finset.univ : Finset (Fin (m + n + 1))))
    (g := idx)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ab : Fin (m + 1) × Fin (n + 1) ↦
      (P ab.1 * x ^ (ab.1 : ℕ) * y ^ (m - (ab.1 : ℕ))) *
        (Q ab.2 * x ^ (ab.2 : ℕ) * y ^ (n - (ab.2 : ℕ))))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [polyMul, Finset.sum_mul]
  have hfilt :
      Finset.univ.filter
          (fun ab : Fin (m + 1) × Fin (n + 1) ↦ (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ)) =
        Finset.univ.filter (fun ab ↦ idx ab = k) := by
    ext ab
    simp [idx, Fin.ext_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hsum : (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ) := by
    exact congrArg Fin.val (Finset.mem_filter.mp hab).2
  have hsub : m + n - ((ab.1 : ℕ) + (ab.2 : ℕ)) = (m - (ab.1 : ℕ)) + (n - (ab.2 : ℕ)) := by
    omega
  rw [← hsum, hsub, pow_add, pow_add]
  ring

private def castDeg {R : Type*} {m n : ℕ} (h : m = n) (P : HomogPoly m R) : HomogPoly n R :=
  fun k ↦ P ⟨(k : ℕ), by omega⟩

private lemma eval_castDeg {R : Type*} [CommRing R] {m n : ℕ} (h : m = n)
    (P : HomogPoly m R) (x y : R) :
    eval (castDeg h P) x y = eval P x y := by
  subst h
  rfl

private lemma coeff_finset_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma coeff_eval_generic {R : Type*} [CommRing R] {κ : ℕ}
    (Q : HomogPoly κ R) (k : Fin (κ + 1)) :
    (eval (fun j ↦ Polynomial.C (Q j)) Polynomial.X (1 : Polynomial R)).coeff (k : ℕ) = Q k := by
  simp only [eval_def, one_pow, mul_one]
  rw [coeff_finset_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
    simp [hne]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma eq_of_eval_generic {R : Type*} [CommRing R] {κ : ℕ} {Q₁ Q₂ : HomogPoly κ R}
    (h : eval (fun j ↦ Polynomial.C (Q₁ j)) Polynomial.X (1 : Polynomial R) =
      eval (fun j ↦ Polynomial.C (Q₂ j)) Polynomial.X (1 : Polynomial R)) :
    Q₁ = Q₂ := by
  ext k
  rw [← coeff_eval_generic Q₁ k, ← coeff_eval_generic Q₂ k, h]

/-- Right-row linear action $(\rho_\kappa(M) P)(X, Y) = P((X, Y) M)$ of a $2 \times 2$ matrix
$M \in M_2(R)$ on $\mathcal{L}_\kappa(R)$. -/
def matAct {R : Type*} [CommRing R] (κ : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    HomogPoly κ R →ₗ[R] HomogPoly κ R where
  toFun P :=
    ∑ j : Fin (κ + 1),
      P j • castDeg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2))
        (polyMul (linearFormPow (j : ℕ) (M 0 0) (M 1 0))
          (linearFormPow (κ - (j : ℕ)) (M 0 1) (M 1 1)))
  map_add' P Q := by
    ext k
    simp [Finset.sum_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c P := by
    ext k
    simp [Finset.sum_apply, Finset.mul_sum, mul_assoc]

private lemma matAct_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (κ : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (P : HomogPoly κ R) :
    (fun k ↦ f (matAct κ M P k)) = matAct κ (M.map f) (fun j ↦ f (P j)) := by
  ext k
  simp only [matAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, castDeg, polyMul, linearFormPow_apply, Matrix.map_apply, map_sum, map_mul,
    map_pow, map_natCast]

/-- Evaluation formula
$(\rho_\kappa(M) P)(x, y) = P(M_{00} x + M_{10} y,\, M_{01} x + M_{11} y)$. -/
theorem eval_matAct {R : Type*} [CommRing R] {κ : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) (P : HomogPoly κ R) (x y : R) :
    eval (matAct κ M P) x y = eval P (M 0 0 * x + M 1 0 * y) (M 0 1 * x + M 1 1 * y) := by
  change eval (∑ j : Fin (κ + 1), P j • castDeg _ (polyMul _ _)) x y = _
  rw [eval_sum, eval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_smul, eval_castDeg, eval_polyMul, eval_linearFormPow, eval_linearFormPow, mul_assoc]

@[simp]
theorem matAct_one {R : Type*} [CommRing R] (κ : ℕ) :
    matAct κ (1 : Matrix (Fin 2) (Fin 2) R) = LinearMap.id := by
  apply LinearMap.ext
  intro P
  apply eq_of_eval_generic
  rw [matAct_map_ringHom Polynomial.C]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) R).map Polynomial.C = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [h1, eval_matAct]
  simp

theorem matAct_mul {R : Type*} [CommRing R] (κ : ℕ)
    (M N : Matrix (Fin 2) (Fin 2) R) :
    matAct κ (M * N) = (matAct κ M).comp (matAct κ N) := by
  apply LinearMap.ext
  intro P
  apply eq_of_eval_generic
  simp only [LinearMap.comp_apply]
  rw [matAct_map_ringHom Polynomial.C, matAct_map_ringHom Polynomial.C,
    matAct_map_ringHom Polynomial.C]
  have hMN : (M * N).map Polynomial.C = M.map Polynomial.C * N.map Polynomial.C := by
    ext a b
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hMN, eval_matAct, eval_matAct, eval_matAct]
  congr 1 <;> (simp only [Fin.isValue, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]; ring)

theorem matAct_mul_apply {R : Type*} [CommRing R] (κ : ℕ)
    (M N : Matrix (Fin 2) (Fin 2) R) (P : HomogPoly κ R) :
    matAct κ (M * N) P = matAct κ M (matAct κ N P) := by
  rw [matAct_mul, LinearMap.comp_apply]

/-- Action of $M \in M_2(R)$ on the $\kappa$-th power $(a X + b Y)^\kappa$. -/
theorem matAct_linearFormPow {R : Type*} [CommRing R] (κ : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) (a b : R) :
    matAct κ M (linearFormPow κ a b) =
      linearFormPow κ (a * M 0 0 + b * M 0 1) (a * M 1 0 + b * M 1 1) := by
  apply eq_of_eval_generic
  rw [matAct_map_ringHom Polynomial.C]
  have hlin : ∀ u v : R,
      (fun j ↦ Polynomial.C (linearFormPow κ u v j)) =
        linearFormPow κ (Polynomial.C u) (Polynomial.C v) := by
    intro u v
    ext j
    simp [linearFormPow_apply]
  rw [hlin, hlin, eval_matAct, eval_linearFormPow, eval_linearFormPow]
  simp only [Matrix.map_apply, map_add, map_mul]
  ring

/-- Scalar-matrix homogeneity $\rho_\kappa(c \cdot M) P = c^\kappa \cdot \rho_\kappa(M) P$. -/
theorem matAct_smul {R : Type*} [CommRing R] (κ : ℕ) (c : R)
    (M : Matrix (Fin 2) (Fin 2) R) (P : HomogPoly κ R) :
    matAct κ (c • M) P = c ^ κ • matAct κ M P := by
  apply eq_of_eval_generic
  have hrhs : (fun j ↦ Polynomial.C ((c ^ κ • matAct κ M P) j)) =
      (Polynomial.C c ^ κ) • (fun j ↦ Polynomial.C (matAct κ M P j)) := by
    ext j
    simp
  rw [matAct_map_ringHom Polynomial.C, hrhs, eval_smul, matAct_map_ringHom Polynomial.C,
    eval_matAct, eval_matAct]
  have h1 : (c • M).map Polynomial.C 0 0 * Polynomial.X +
      (c • M).map Polynomial.C 1 0 * 1 =
      Polynomial.C c *
        (M.map Polynomial.C 0 0 * Polynomial.X + M.map Polynomial.C 1 0 * 1) := by
    simp only [Fin.isValue, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, mul_one]
    ring
  have h2 : (c • M).map Polynomial.C 0 1 * Polynomial.X +
      (c • M).map Polynomial.C 1 1 * 1 =
      Polynomial.C c *
        (M.map Polynomial.C 0 1 * Polynomial.X + M.map Polynomial.C 1 1 * 1) := by
    simp only [Fin.isValue, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, mul_one]
    ring
  rw [h1, h2, eval_smul_vars]

private lemma matAct_units_mul_inv {R : Type*} [CommRing R] (κ : ℕ) (g : GL (Fin 2) R) :
    (matAct κ (g : Matrix (Fin 2) (Fin 2) R)).comp
      (matAct κ ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) = LinearMap.id := by
  rw [← matAct_mul, Units.mul_inv, matAct_one]

private lemma matAct_units_inv_mul {R : Type*} [CommRing R] (κ : ℕ) (g : GL (Fin 2) R) :
    (matAct κ ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).comp
      (matAct κ (g : Matrix (Fin 2) (Fin 2) R)) = LinearMap.id := by
  rw [← matAct_mul, Units.inv_mul, matAct_one]

/-- Group representation $\rho_\kappa : \mathrm{GL}_2(R) \to^*
\mathrm{End}_R(\mathcal{L}_\kappa(R))^\times$. -/
def rhoKappa {R : Type*} [CommRing R] (κ : ℕ) :
    GL (Fin 2) R →* (HomogPoly κ R ≃ₗ[R] HomogPoly κ R) where
  toFun g := LinearEquiv.ofLinearMap
    (matAct κ (g : Matrix (Fin 2) (Fin 2) R))
    (matAct κ ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))
    (matAct_units_mul_inv κ g)
    (matAct_units_inv_mul κ g)
  map_one' := LinearEquiv.toLinearMap_injective (matAct_one κ)
  map_mul' g h := LinearEquiv.toLinearMap_injective
    (matAct_mul κ (g : Matrix (Fin 2) (Fin 2) R) (h : Matrix (Fin 2) (Fin 2) R))

@[simp]
theorem rhoKappa_toLinearMap {R : Type*} [CommRing R] (κ : ℕ) (g : GL (Fin 2) R) :
    (rhoKappa κ g : HomogPoly κ R →ₗ[R] HomogPoly κ R) =
      matAct κ (g : Matrix (Fin 2) (Fin 2) R) := by
  rfl

@[simp]
theorem rhoKappa_apply {R : Type*} [CommRing R] (κ : ℕ) (g : GL (Fin 2) R)
    (P : HomogPoly κ R) :
    rhoKappa κ g P = matAct κ (g : Matrix (Fin 2) (Fin 2) R) P := by
  rfl

@[simp]
theorem rhoKappa_symm_apply {R : Type*} [CommRing R] (κ : ℕ) (g : GL (Fin 2) R)
    (P : HomogPoly κ R) :
    (rhoKappa κ g).symm P = matAct κ ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) P := by
  rfl

/-- Standard $2 \times 2$ symplectic matrix $J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
@[expose]
def symplecticJ2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

@[simp]
theorem symplecticJ2_zero_zero (R : Type*) [CommRing R] : symplecticJ2 R 0 0 = 0 := rfl

@[simp]
theorem symplecticJ2_zero_one (R : Type*) [CommRing R] : symplecticJ2 R 0 1 = 1 := rfl

@[simp]
theorem symplecticJ2_one_zero (R : Type*) [CommRing R] : symplecticJ2 R 1 0 = -1 := rfl

@[simp]
theorem symplecticJ2_one_one (R : Type*) [CommRing R] : symplecticJ2 R 1 1 = 0 := rfl

theorem symplecticJ2_mul_self (R : Type*) [CommRing R] :
    symplecticJ2 R * symplecticJ2 R = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem symplecticJ2_transpose (R : Type*) [CommRing R] :
    (symplecticJ2 R).transpose = -symplecticJ2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem det_symplecticJ2 (R : Type*) [CommRing R] : (symplecticJ2 R).det = 1 := by
  simp [Matrix.det_fin_two]

/-- For every $2 \times 2$ matrix $M$, $J M (-J) = {}^t \mathrm{adj}(M)$. -/
theorem symplecticJ2_conj_eq_adjugate_transpose {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    symplecticJ2 R * M * (-symplecticJ2 R) = M.adjugate.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

/-- Exact $2 \times 2$ adjugate identity $J \alpha (-J) = (\det \alpha) \cdot {}^t \alpha^{-1}$
for $\alpha \in \mathrm{GL}_2(R)$. -/
theorem symplecticJ2_conj_eq_det_smul_transpose_inv {R : Type*} [CommRing R]
    (α : GL (Fin 2) R) :
    symplecticJ2 R * (α : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R) =
      ((α : Matrix (Fin 2) (Fin 2) R).det : R) •
        (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose := by
  have hmul :
      (α : Matrix (Fin 2) (Fin 2) R).adjugate.transpose *
          (α : Matrix (Fin 2) (Fin 2) R).transpose =
        ((α : Matrix (Fin 2) (Fin 2) R).det : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]
  have hinv_t : (α : Matrix (Fin 2) (Fin 2) R).transpose *
      (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  calc symplecticJ2 R * (α : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R)
      = (α : Matrix (Fin 2) (Fin 2) R).adjugate.transpose :=
          symplecticJ2_conj_eq_adjugate_transpose _
    _ = (α : Matrix (Fin 2) (Fin 2) R).adjugate.transpose *
          ((α : Matrix (Fin 2) (Fin 2) R).transpose *
            (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose) := by
          rw [hinv_t, Matrix.mul_one]
    _ = ((α : Matrix (Fin 2) (Fin 2) R).adjugate.transpose *
          (α : Matrix (Fin 2) (Fin 2) R).transpose) *
          (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose :=
          (Matrix.mul_assoc _ _ _).symm
    _ = ((α : Matrix (Fin 2) (Fin 2) R).det : R) •
          (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose := by
          rw [hmul, Matrix.smul_mul, Matrix.one_mul]

/-- Symplectic involution $P^\natural(X, Y) = \rho_\kappa(J) P(X, Y) = P(-Y, X)$ on
$\mathcal{L}_\kappa(R)$. -/
@[expose]
def naturalInvolution {R : Type*} [CommRing R] (κ : ℕ) :
    HomogPoly κ R →ₗ[R] HomogPoly κ R :=
  matAct κ (symplecticJ2 R)

theorem naturalInvolution_apply {R : Type*} [CommRing R] (κ : ℕ) (P : HomogPoly κ R) :
    naturalInvolution κ P = matAct κ (symplecticJ2 R) P :=
  rfl

@[simp]
theorem eval_naturalInvolution {R : Type*} [CommRing R] {κ : ℕ}
    (P : HomogPoly κ R) (x y : R) :
    eval (naturalInvolution κ P) x y = eval P (-y) x := by
  rw [naturalInvolution_apply, eval_matAct]
  simp

theorem naturalInvolution_comp_naturalInvolution {R : Type*} [CommRing R] (κ : ℕ) :
    (naturalInvolution κ).comp (naturalInvolution κ) =
      (-1 : R) ^ κ • (LinearMap.id : HomogPoly κ R →ₗ[R] HomogPoly κ R) := by
  apply LinearMap.ext
  intro P
  have hneg1 :
      (-1 : Matrix (Fin 2) (Fin 2) R) = ((-1 : R) • (1 : Matrix (Fin 2) (Fin 2) R)) := by
    rw [neg_smul (1 : R) (1 : Matrix (Fin 2) (Fin 2) R), one_smul]
  have hact : matAct κ (symplecticJ2 R * symplecticJ2 R) P = (-1 : R) ^ κ • P := by
    rw [symplecticJ2_mul_self, hneg1, matAct_smul, matAct_one, LinearMap.id_apply]
  rw [LinearMap.comp_apply, naturalInvolution_apply, naturalInvolution_apply,
    ← matAct_mul_apply, hact, LinearMap.smul_apply, LinearMap.id_apply]

/-- Algebraic representation
$\rho_{(k_1, \kappa, k_3)}(\alpha, \beta) = (\det \alpha)^{-k_1} \rho_{\kappa}({}^t \alpha^{-1})
\beta^{k_3}$ of $\mathrm{GL}_2(R) \times R^\times$ on $\mathcal{L}_{\kappa}(R)$. -/
@[expose]
def rhoWeight {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ)
    (α : GL (Fin 2) R) (β : Rˣ) : HomogPoly κ R →ₗ[R] HomogPoly κ R :=
  (((α.det ^ (-k₁) : Rˣ) : R) * ((β ^ k₃ : Rˣ) : R)) •
    matAct κ (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose

theorem rhoWeight_apply {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ)
    (α : GL (Fin 2) R) (β : Rˣ) (P : HomogPoly κ R) :
    rhoWeight k₁ κ k₃ α β P =
      (((α.det ^ (-k₁) : Rˣ) : R) * ((β ^ k₃ : Rˣ) : R)) •
        matAct κ (((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose P :=
  rfl

@[simp]
theorem rhoWeight_one {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ) :
    rhoWeight (R := R) k₁ κ k₃ 1 1 = LinearMap.id := by
  simp [rhoWeight]

theorem rhoWeight_mul {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ)
    (α₁ α₂ : GL (Fin 2) R) (β₁ β₂ : Rˣ) :
    rhoWeight k₁ κ k₃ (α₁ * α₂) (β₁ * β₂) =
      (rhoWeight k₁ κ k₃ α₁ β₁).comp (rhoWeight k₁ κ k₃ α₂ β₂) := by
  apply LinearMap.ext
  intro P
  have hmul_mat :
      ((((α₁ * α₂)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose =
        (((α₁⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose *
          (((α₂⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose := by
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  have hscal :
      (((α₁ * α₂).det ^ (-k₁) : Rˣ) : R) * (((β₁ * β₂) ^ k₃ : Rˣ) : R) =
        (((α₁.det ^ (-k₁) : Rˣ) : R) * ((β₁ ^ k₃ : Rˣ) : R)) *
          (((α₂.det ^ (-k₁) : Rˣ) : R) * ((β₂ ^ k₃ : Rˣ) : R)) := by
    simp only [map_mul, mul_zpow, Units.val_mul]
    ring
  simp only [LinearMap.comp_apply, rhoWeight_apply, hmul_mat, matAct_mul_apply, map_smul,
    smul_smul, hscal]
  congr 1
  ring

/-- Dual algebraic representation
$\rho_{(k_1, \kappa, k_3)}^\vee(\alpha, \beta) =
  (\det \alpha)^{k_1} \rho_{\kappa}(J \alpha J^{-1}) \beta^{-k_3}$ on
$\mathcal{L}_{\kappa}(R)$. -/
@[expose]
def rhoWeightDual {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ)
    (α : GL (Fin 2) R) (β : Rˣ) : HomogPoly κ R →ₗ[R] HomogPoly κ R :=
  (((α.det ^ k₁ : Rˣ) : R) * ((β ^ (-k₃) : Rˣ) : R)) •
    matAct κ (symplecticJ2 R * (α : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R))

theorem rhoWeightDual_apply {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ)
    (α : GL (Fin 2) R) (β : Rˣ) (P : HomogPoly κ R) :
    rhoWeightDual k₁ κ k₃ α β P =
      (((α.det ^ k₁ : Rˣ) : R) * ((β ^ (-k₃) : Rˣ) : R)) •
        matAct κ (symplecticJ2 R * (α : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R)) P :=
  rfl

@[simp]
theorem rhoWeightDual_one {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ) :
    rhoWeightDual (R := R) k₁ κ k₃ 1 1 = LinearMap.id := by
  have hJ : symplecticJ2 R * ((1 : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R) =
      1 := by
    rw [Units.val_one, Matrix.mul_one, Matrix.mul_neg, symplecticJ2_mul_self, neg_neg]
  rw [rhoWeightDual, hJ, map_one, one_zpow, one_zpow, Units.val_one, mul_one, one_smul, matAct_one]

theorem rhoWeightDual_mul {R : Type*} [CommRing R] (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ)
    (α₁ α₂ : GL (Fin 2) R) (β₁ β₂ : Rˣ) :
    rhoWeightDual k₁ κ k₃ (α₁ * α₂) (β₁ * β₂) =
      (rhoWeightDual k₁ κ k₃ α₁ β₁).comp (rhoWeightDual k₁ κ k₃ α₂ β₂) := by
  apply LinearMap.ext
  intro P
  have hmul_mat :
      symplecticJ2 R * ((α₁ * α₂ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (-symplecticJ2 R) =
        (symplecticJ2 R * (α₁ : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R)) *
          (symplecticJ2 R * (α₂ : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R)) := by
    have hJJ : (-symplecticJ2 R) * symplecticJ2 R = 1 := by
      rw [Matrix.neg_mul, symplecticJ2_mul_self, neg_neg]
    calc symplecticJ2 R * ((α₁ * α₂ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
            (-symplecticJ2 R)
        = symplecticJ2 R * ((α₁ : Matrix (Fin 2) (Fin 2) R) *
            (((-symplecticJ2 R) * symplecticJ2 R) * (α₂ : Matrix (Fin 2) (Fin 2) R))) *
            (-symplecticJ2 R) := by
            rw [hJJ, Matrix.one_mul, Units.val_mul]
      _ = (symplecticJ2 R * (α₁ : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R)) *
            (symplecticJ2 R * (α₂ : Matrix (Fin 2) (Fin 2) R) * (-symplecticJ2 R)) := by
            simp only [Matrix.mul_assoc]
  have hscal :
      (((α₁ * α₂).det ^ k₁ : Rˣ) : R) * (((β₁ * β₂) ^ (-k₃) : Rˣ) : R) =
        (((α₁.det ^ k₁ : Rˣ) : R) * ((β₁ ^ (-k₃) : Rˣ) : R)) *
          (((α₂.det ^ k₁ : Rˣ) : R) * ((β₂ ^ (-k₃) : Rˣ) : R)) := by
    simp only [map_mul, mul_zpow, Units.val_mul]
    ring
  simp only [LinearMap.comp_apply, rhoWeightDual_apply, hmul_mat, matAct_mul_apply, map_smul,
    smul_smul, hscal]
  congr 1
  ring

/-! ### Normalized Binomial Pairing and Contragredient Invariance -/

/-- Normalized alternating binomial pairing
$\ell_\kappa(P, Q) = \sum_{i = 0}^\kappa (-1)^i \binom{\kappa}{i}^{-1} P(\kappa - i) Q(i)$ on
$\mathcal{L}_\kappa(R)$ over any $\mathbb{Q}$-algebra $R$. -/
@[expose]
def binomPairing {R : Type*} [CommRing R] [Algebra ℚ R] (κ : ℕ)
    (P Q : HomogPoly κ R) : R :=
  ∑ i : Fin (κ + 1),
    (-1 : R) ^ (i : ℕ) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹) *
      P ⟨κ - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le κ i)⟩ * Q i

/-- Definitional unfolding of `PaperLib.BinaryHomogeneousRep.binomPairing`. -/
theorem binomPairing_def {R : Type*} [CommRing R] [Algebra ℚ R] (κ : ℕ)
    (P Q : HomogPoly κ R) :
    binomPairing κ P Q =
      ∑ i : Fin (κ + 1),
        (-1 : R) ^ (i : ℕ) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹) *
          P ⟨κ - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le κ i)⟩ * Q i :=
  rfl

/-- Monomial pairing formula
$\ell_\kappa(X^j Y^{\kappa - j}, X'^i Y'^{\kappa - i}) = (-1)^i \binom{\kappa}{i}^{-1}
\delta_{i + j, \kappa}$. -/
theorem binomPairing_monomial {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (j i : Fin (κ + 1)) :
    binomPairing κ (monomial κ R j) (monomial κ R i) =
      if (i : ℕ) + (j : ℕ) = κ then
        (-1 : R) ^ (i : ℕ) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹)
      else 0 := by
  rw [binomPairing_def, Finset.sum_eq_single i]
  · simp only [monomial_apply_self, mul_one]
    by_cases hsum : (i : ℕ) + (j : ℕ) = κ
    · have hj_eq : (⟨κ - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le κ i)⟩ : Fin (κ + 1)) = j := by
        ext
        dsimp
        omega
      simp [hsum, hj_eq]
    · have hj_ne : (⟨κ - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le κ i)⟩ : Fin (κ + 1)) ≠ j := by
        intro heq
        apply hsum
        have hi_le : (i : ℕ) ≤ κ := Nat.lt_succ_iff.mp i.2
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      simp [hsum, monomial_apply_of_ne κ hj_ne]
  · intro m _ hmi
    simp [monomial_apply_of_ne κ hmi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

@[simp]
theorem binomPairing_add_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (P₁ P₂ Q : HomogPoly κ R) :
    binomPairing κ (P₁ + P₂) Q = binomPairing κ P₁ Q + binomPairing κ P₂ Q := by
  simp only [binomPairing_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem binomPairing_add_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (P Q₁ Q₂ : HomogPoly κ R) :
    binomPairing κ P (Q₁ + Q₂) = binomPairing κ P Q₁ + binomPairing κ P Q₂ := by
  simp only [binomPairing_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem binomPairing_smul_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (c : R) (P Q : HomogPoly κ R) :
    binomPairing κ (c • P) Q = c * binomPairing κ P Q := by
  simp only [binomPairing_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem binomPairing_smul_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (c : R) (P Q : HomogPoly κ R) :
    binomPairing κ P (c • Q) = c * binomPairing κ P Q := by
  simp only [binomPairing_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem binomPairing_sum_left {ι R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (s : Finset ι) (A : ι → HomogPoly κ R) (B : HomogPoly κ R) :
    binomPairing κ (∑ u ∈ s, A u) B = ∑ u ∈ s, binomPairing κ (A u) B := by
  simp only [binomPairing_def, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

@[simp]
theorem binomPairing_sum_right {ι R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (A : HomogPoly κ R) (s : Finset ι) (B : ι → HomogPoly κ R) :
    binomPairing κ A (∑ v ∈ s, B v) = ∑ v ∈ s, binomPairing κ A (B v) := by
  simp only [binomPairing_def, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact pairing of $\kappa$-th powers of linear forms:
$\ell_\kappa\bigl((a X + b Y)^\kappa, (c X' + d Y')^\kappa\bigr) = (a d - b c)^\kappa$. -/
theorem binomPairing_linearFormPow {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (a b c d : R) :
    binomPairing κ (linearFormPow κ a b) (linearFormPow κ c d) = (a * d - b * c) ^ κ := by
  have hpow : (a * d - b * c) ^ κ = (-(b * c) + a * d) ^ κ := by ring
  rw [binomPairing_def, hpow, add_pow,
    ← Fin.sum_univ_eq_sum_range (fun i ↦
      (-(b * c)) ^ i * (a * d) ^ (κ - i) * (Nat.choose κ i : R)) (κ + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_le : (i : ℕ) ≤ κ := Nat.lt_succ_iff.mp i.2
  have hsub : κ - (κ - (i : ℕ)) = (i : ℕ) := Nat.sub_sub_self hi_le
  have hchoose_symm : Nat.choose κ (κ - (i : ℕ)) = Nat.choose κ (i : ℕ) :=
    Nat.choose_symm hi_le
  have hchoose_ne : (Nat.choose κ (i : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hi_le).ne'
  have hinv_cancel :
      algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹) * (Nat.choose κ (i : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hchoose_ne, map_one]
  simp only [linearFormPow_apply, hsub, hchoose_symm]
  calc (-1 : R) ^ (i : ℕ) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹) *
          ((Nat.choose κ (i : ℕ) : R) * a ^ (κ - (i : ℕ)) * b ^ (i : ℕ)) *
          ((Nat.choose κ (i : ℕ) : R) * c ^ (i : ℕ) * d ^ (κ - (i : ℕ)))
      = (algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹) * (Nat.choose κ (i : ℕ) : R)) *
          ((-1 : R) ^ (i : ℕ) * b ^ (i : ℕ) * c ^ (i : ℕ)) *
          (a ^ (κ - (i : ℕ)) * d ^ (κ - (i : ℕ))) * (Nat.choose κ (i : ℕ) : R) := by ring
    _ = (-(b * c)) ^ (i : ℕ) * (a * d) ^ (κ - (i : ℕ)) * (Nat.choose κ (i : ℕ) : R) := by
          rw [hinv_cancel, one_mul, ← mul_pow, ← mul_pow, ← mul_pow]
          ring

private lemma coeff_double_binomSum {R : Type*} [CommRing R] (κ : ℕ) (j i : Fin (κ + 1))
    (F : Fin (κ + 1) → Fin (κ + 1) → R) :
    ((∑ u : Fin (κ + 1), ∑ v : Fin (κ + 1),
        (Polynomial.C (Polynomial.C (Nat.choose κ u : R)) * Polynomial.C Polynomial.X ^ (u : ℕ)) *
          ((Polynomial.C (Polynomial.C (Nat.choose κ v : R)) * Polynomial.X ^ (v : ℕ)) *
            Polynomial.C (Polynomial.C (F u v)))).coeff (i : ℕ)).coeff (j : ℕ) =
      (Nat.choose κ j : R) * (Nat.choose κ i : R) * F j i := by
  have hdouble_term : ∀ (c₁ c₂ d : R) (u v : ℕ),
      (Polynomial.C (Polynomial.C c₁) *
          (Polynomial.C Polynomial.X : Polynomial (Polynomial R)) ^ u) *
        ((Polynomial.C (Polynomial.C c₂) * Polynomial.X ^ v) * Polynomial.C (Polynomial.C d)) =
        Polynomial.C (Polynomial.C (c₁ * c₂ * d) * Polynomial.X ^ u) * Polynomial.X ^ v := by
    intro c₁ c₂ d u v
    calc Polynomial.C (Polynomial.C c₁) *
            (Polynomial.C Polynomial.X : Polynomial (Polynomial R)) ^ u *
            (Polynomial.C (Polynomial.C c₂) * Polynomial.X ^ v * Polynomial.C (Polynomial.C d))
        = (Polynomial.C (Polynomial.C c₁) * Polynomial.C (Polynomial.C c₂) *
            Polynomial.C (Polynomial.C d) *
            (Polynomial.C Polynomial.X : Polynomial (Polynomial R)) ^ u) *
            Polynomial.X ^ v := by ring
      _ = Polynomial.C (Polynomial.C (c₁ * c₂ * d) * Polynomial.X ^ u) * Polynomial.X ^ v := by
            simp only [← Polynomial.C_pow, ← Polynomial.C_mul]
  simp only [coeff_finset_sum]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [hdouble_term, Polynomial.coeff_C_mul_X_pow]
      simp only [↓reduceIte, Polynomial.coeff_C_mul_X_pow]
    · intro v _ hvi
      have hne : ¬((i : ℕ) = (v : ℕ)) := fun h ↦ hvi (Fin.ext h.symm)
      rw [hdouble_term, Polynomial.coeff_C_mul_X_pow]
      simp only [hne, ↓reduceIte, Polynomial.coeff_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · intro u _ huj
    rw [Finset.sum_eq_zero]
    intro v _
    rw [hdouble_term, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hvi
    · have hne : ¬((j : ℕ) = (u : ℕ)) := fun h ↦ huj (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul_X_pow]
      simp only [hne, ↓reduceIte]
    · exact Polynomial.coeff_zero _
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma binomPairing_matAct_monomial {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (j i : Fin (κ + 1)) :
    binomPairing κ (matAct κ M (monomial κ R j)) (matAct κ M (monomial κ R i)) =
      M.det ^ κ * binomPairing κ (monomial κ R j) (monomial κ R i) := by
  let S := Polynomial (Polynomial R)
  let ι : R →+* S := Polynomial.C.comp Polynomial.C
  let _ : Algebra ℚ S := RingHom.toAlgebra (ι.comp (algebraMap ℚ R))
  have hscalar : ∀ q : ℚ, algebraMap ℚ S q = ι (algebraMap ℚ R q) := fun _ ↦ rfl
  let aS : S := Polynomial.C Polynomial.X
  let cS : S := Polynomial.X
  let MS : Matrix (Fin 2) (Fin 2) S := M.map ι
  -- Step 1: Evaluate `binomPairing_linearFormPow` on `(aS * X + Y)^κ` and `(cS * X + Y)^κ`.
  have hgen :=
    binomPairing_linearFormPow (R := S) κ (aS * MS 0 0 + 1 * MS 0 1)
      (aS * MS 1 0 + 1 * MS 1 1) (cS * MS 0 0 + 1 * MS 0 1) (cS * MS 1 0 + 1 * MS 1 1)
  rw [← matAct_linearFormPow κ MS aS 1, ← matAct_linearFormPow κ MS cS 1] at hgen
  have hdet_factor :
      ((aS * MS 0 0 + 1 * MS 0 1) * (cS * MS 1 0 + 1 * MS 1 1) -
        (aS * MS 1 0 + 1 * MS 1 1) * (cS * MS 0 0 + 1 * MS 0 1)) =
        ι M.det * (aS * 1 - 1 * cS) := by
    simp only [MS, Matrix.map_apply, Matrix.det_fin_two, map_sub, map_mul]
    ring
  rw [hdet_factor, mul_pow, ← binomPairing_linearFormPow (R := S) κ aS 1 cS 1] at hgen
  -- Step 2: Expand both sides in the monomial basis of `HomogPoly κ S`.
  have hlin_a : linearFormPow κ aS 1 =
      ∑ u : Fin (κ + 1), (ι (Nat.choose κ u : R) * aS ^ (u : ℕ)) • monomial κ S u := by
    ext m
    simp [Finset.sum_apply, monomial, Pi.single_apply, linearFormPow_apply]
  have hlin_c : linearFormPow κ cS 1 =
      ∑ v : Fin (κ + 1), (ι (Nat.choose κ v : R) * cS ^ (v : ℕ)) • monomial κ S v := by
    ext m
    simp [Finset.sum_apply, monomial, Pi.single_apply, linearFormPow_apply]
  have hmon_map : ∀ u : Fin (κ + 1), (fun m ↦ ι (monomial κ R u m)) = monomial κ S u := by
    intro u
    ext m
    by_cases hmu : m = u
    · subst hmu
      simp [monomial]
    · simp [monomial, Pi.single_eq_of_ne hmu]
  have hact_mon : ∀ u : Fin (κ + 1),
      matAct κ MS (monomial κ S u) = fun m ↦ ι (matAct κ M (monomial κ R u) m) := by
    intro u
    rw [← hmon_map u, ← matAct_map_ringHom ι κ M (monomial κ R u)]
  have hpair_base : ∀ P' Q' : HomogPoly κ R,
      binomPairing (R := S) κ (fun m ↦ ι (P' m)) (fun m ↦ ι (Q' m)) =
        ι (binomPairing κ P' Q') := by
    intro P' Q'
    simp only [binomPairing_def, hscalar, map_sum, map_mul, map_pow, map_neg, map_one]
  rw [hlin_a] at hgen
  simp only [map_sum, map_smul, binomPairing_sum_left, binomPairing_smul_left] at hgen
  simp_rw [hlin_c, map_sum, map_smul, binomPairing_sum_right, binomPairing_smul_right,
    Finset.mul_sum] at hgen
  have hlhs_eq :
      (∑ u : Fin (κ + 1), ∑ v : Fin (κ + 1),
        (ι (Nat.choose κ u : R) * aS ^ (u : ℕ)) *
          ((ι (Nat.choose κ v : R) * cS ^ (v : ℕ)) *
            binomPairing κ (matAct κ MS (monomial κ S u)) (matAct κ MS (monomial κ S v)))) =
      (∑ u : Fin (κ + 1), ∑ v : Fin (κ + 1),
        (ι (Nat.choose κ u : R) * aS ^ (u : ℕ)) *
          ((ι (Nat.choose κ v : R) * cS ^ (v : ℕ)) *
            ι (binomPairing κ (matAct κ M (monomial κ R u)) (matAct κ M (monomial κ R v))))) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hact_mon u, hact_mon v, hpair_base]
  have hrhs_eq :
      (∑ u : Fin (κ + 1), ∑ v : Fin (κ + 1),
        ι M.det ^ κ *
          ((ι (Nat.choose κ u : R) * aS ^ (u : ℕ)) *
            ((ι (Nat.choose κ v : R) * cS ^ (v : ℕ)) *
              binomPairing κ (monomial κ S u) (monomial κ S v)))) =
      (∑ u : Fin (κ + 1), ∑ v : Fin (κ + 1),
        (ι (Nat.choose κ u : R) * aS ^ (u : ℕ)) *
          ((ι (Nat.choose κ v : R) * cS ^ (v : ℕ)) *
            ι (M.det ^ κ * binomPairing κ (monomial κ R u) (monomial κ R v)))) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hmon_map u, ← hmon_map v, hpair_base, map_mul, map_pow]
    ring
  rw [hlhs_eq, hrhs_eq] at hgen
  -- Step 3: Extract the `(i, j)`-th coefficient and cancel the invertible binomial integers in `R`.
  have hext := congrArg (fun p : S ↦ (p.coeff (i : ℕ)).coeff (j : ℕ)) hgen
  dsimp only [ι, aS, cS, RingHom.comp_apply] at hext
  rw [coeff_double_binomSum (R := R) κ j i, coeff_double_binomSum (R := R) κ j i] at hext
  have hj_ne : (Nat.choose κ (j : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)).ne'
  have hi_ne : (Nat.choose κ (i : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp i.2)).ne'
  have hprod_inv :
      algebraMap ℚ R (((Nat.choose κ j : ℚ) * (Nat.choose κ i : ℚ))⁻¹) *
        ((Nat.choose κ j : R) * (Nat.choose κ i : R)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul,
      inv_mul_cancel₀ (mul_ne_zero hj_ne hi_ne), map_one]
  calc binomPairing κ (matAct κ M (monomial κ R j)) (matAct κ M (monomial κ R i))
      = algebraMap ℚ R (((Nat.choose κ j : ℚ) * (Nat.choose κ i : ℚ))⁻¹) *
          ((Nat.choose κ j : R) * (Nat.choose κ i : R) *
            binomPairing κ (matAct κ M (monomial κ R j)) (matAct κ M (monomial κ R i))) := by
          rw [← mul_assoc, hprod_inv, one_mul]
    _ = algebraMap ℚ R (((Nat.choose κ j : ℚ) * (Nat.choose κ i : ℚ))⁻¹) *
          ((Nat.choose κ j : R) * (Nat.choose κ i : R) *
            (M.det ^ κ * binomPairing κ (monomial κ R j) (monomial κ R i))) := by rw [hext]
    _ = M.det ^ κ * binomPairing κ (monomial κ R j) (monomial κ R i) := by
          rw [← mul_assoc, hprod_inv, one_mul]

/-- Determinant covariance
$\ell_\kappa(\rho_\kappa(M) P, \rho_\kappa(M) Q) = (\det M)^\kappa \, \ell_\kappa(P, Q)$ for every
$M \in M_2(R)$ and $P, Q \in \mathcal{L}_\kappa(R)$. -/
theorem binomPairing_matAct {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (P Q : HomogPoly κ R) :
    binomPairing κ (matAct κ M P) (matAct κ M Q) = M.det ^ κ * binomPairing κ P Q := by
  conv_lhs => rw [eq_sum_smul_monomial P, eq_sum_smul_monomial Q]
  conv_rhs => rw [eq_sum_smul_monomial P, eq_sum_smul_monomial Q]
  simp only [map_sum, map_smul, binomPairing_sum_left, binomPairing_sum_right,
    binomPairing_smul_left, binomPairing_smul_right, binomPairing_matAct_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Invariance of $\ell_\kappa$ under the symplectic involution $P \mapsto P^\natural$. -/
@[simp]
theorem binomPairing_naturalInvolution {R : Type*} [CommRing R] [Algebra ℚ R]
    (κ : ℕ) (P Q : HomogPoly κ R) :
    binomPairing κ (naturalInvolution κ P) (naturalInvolution κ Q) = binomPairing κ P Q := by
  rw [naturalInvolution_apply, naturalInvolution_apply, binomPairing_matAct, det_symplecticJ2,
    one_pow, one_mul]

/-- Exact $\mathrm{GL}_2(R) \times R^\times$-invariance
$\ell_\kappa(\rho_{(k_1, \kappa, k_3)}(\alpha, \beta) P,\,
  \rho_{(k_1, \kappa, k_3)}^\vee(\alpha, \beta) Q) = \ell_\kappa(P, Q)$. -/
theorem binomPairing_rhoWeight_invariant {R : Type*} [CommRing R] [Algebra ℚ R]
    (k₁ : ℤ) (κ : ℕ) (k₃ : ℤ) (α : GL (Fin 2) R) (β : Rˣ) (P Q : HomogPoly κ R) :
    binomPairing κ (rhoWeight k₁ κ k₃ α β P) (rhoWeightDual k₁ κ k₃ α β Q) =
      binomPairing κ P Q := by
  rw [rhoWeight_apply, rhoWeightDual_apply,
    binomPairing_smul_left, binomPairing_smul_right,
    symplecticJ2_conj_eq_det_smul_transpose_inv, matAct_smul, binomPairing_smul_right,
    binomPairing_matAct]
  have hk1 : ((α.det ^ (-k₁) : Rˣ) : R) * ((α.det ^ k₁ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one]
  have hk3 : ((β ^ k₃ : Rˣ) : R) * ((β ^ (-k₃) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one]
  have hdet_inv : (α : Matrix (Fin 2) (Fin 2) R).det *
      ((((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose).det = 1 := by
    rw [Matrix.det_transpose, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hpow_inv :
      ((α : Matrix (Fin 2) (Fin 2) R).det : R) ^ κ *
        ((((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose.det ^ κ) = 1 := by
    rw [← mul_pow, hdet_inv, one_pow]
  calc (((α.det ^ (-k₁) : Rˣ) : R) * ((β ^ k₃ : Rˣ) : R)) *
          ((((α.det ^ k₁ : Rˣ) : R) * ((β ^ (-k₃) : Rˣ) : R)) *
            (((α : Matrix (Fin 2) (Fin 2) R).det : R) ^ κ *
              ((((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose.det ^ κ *
                binomPairing κ P Q)))
      = (((α.det ^ (-k₁) : Rˣ) : R) * ((α.det ^ k₁ : Rˣ) : R)) *
          (((β ^ k₃ : Rˣ) : R) * ((β ^ (-k₃) : Rˣ) : R)) *
          (((α : Matrix (Fin 2) (Fin 2) R).det : R) ^ κ *
            ((((α⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).transpose.det ^ κ)) *
          binomPairing κ P Q := by ring
    _ = binomPairing κ P Q := by rw [hk1, hk3, hpow_inv]; ring

/-- Pairing contraction of the $\mathrm{GL}_2$-invariant diagonal tensor
$\mathbf{P}_\kappa = (X \otimes Y' - Y \otimes X')^\kappa =
  \sum_{i = 0}^\kappa (-1)^i \binom{\kappa}{i}
    (X^{\kappa - i} Y^i) \otimes (X'^i Y'^{\kappa - i})$
equals $\dim \mathcal{L}_\kappa = \kappa + 1$. -/
theorem binomPairing_diagInvariantSum {R : Type*} [CommRing R] [Algebra ℚ R] (κ : ℕ) :
    (∑ i : Fin (κ + 1),
      (-1 : R) ^ (i : ℕ) * (Nat.choose κ (i : ℕ) : R) *
        binomPairing κ
          (monomial κ R ⟨κ - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le κ i)⟩)
          (monomial κ R i)) = (κ + 1 : R) := by
  have hterm : ∀ i : Fin (κ + 1),
      (-1 : R) ^ (i : ℕ) * (Nat.choose κ (i : ℕ) : R) *
        binomPairing κ
          (monomial κ R ⟨κ - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le κ i)⟩)
          (monomial κ R i) = 1 := by
    intro i
    have hi_le : (i : ℕ) ≤ κ := Nat.lt_succ_iff.mp i.2
    have hsum : (i : ℕ) + (κ - (i : ℕ)) = κ := Nat.add_sub_of_le hi_le
    rw [binomPairing_monomial, ite_eq_left_iff.mpr fun h ↦ False.elim (h hsum)]
    have hne : (Nat.choose κ (i : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hi_le).ne'
    have hinv :
        (Nat.choose κ (i : ℕ) : R) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hne, map_one]
    have hsign : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : R) ^ (i : ℕ) * (Nat.choose κ (i : ℕ) : R) *
            ((-1 : R) ^ (i : ℕ) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹))
        = ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ)) *
            ((Nat.choose κ (i : ℕ) : R) * algebraMap ℚ R ((Nat.choose κ (i : ℕ) : ℚ)⁻¹)) := by
            ring
      _ = 1 := by rw [hsign, hinv, mul_one]
  simp_rw [hterm]
  simp

section Examples

/- Non-vacuity example: in degree `2` over `ℚ`, the pairing values on monomial pairs `(X Y, X Y)`
and `(Y², X²)` are `-1/2` and `1`, while the diagonal trace contracts to `3`. -/
example :
    binomPairing 2 (monomial 2 ℚ 1) (monomial 2 ℚ 1) = (-1 / 2 : ℚ) ∧
      binomPairing 2 (monomial 2 ℚ 0) (monomial 2 ℚ 2) = (1 : ℚ) ∧
      (∑ i : Fin 3, (-1 : ℚ) ^ (i : ℕ) * (Nat.choose 2 (i : ℕ) : ℚ) *
        binomPairing 2 (monomial 2 ℚ ⟨2 - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le 2 i)⟩)
          (monomial 2 ℚ i)) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [binomPairing_monomial]
    norm_num
  · rw [binomPairing_monomial]
    norm_num
  · rw [binomPairing_diagInvariantSum]
    norm_num

end Examples

end PaperLib.BinaryHomogeneousRep
