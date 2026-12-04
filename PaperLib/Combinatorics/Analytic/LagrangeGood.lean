module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Good's Multivariate Lagrange Inversion and Arborescent Lagrange Inversion

This module develops multivariate implicit tree power series $T_i(X) = X_i \Phi_i(T(X))$ over
arbitrary commutative rings, Good's multivariate Lagrange inversion theorem via Jacobian
determinants and cofactor divergence identities over commutative $\mathbb{Q}$-algebras, directed
rooted arborescences on $\{0, \dots, m\}$, the directed matrix-tree determinant formula, and the
arborescent multivariate Lagrange inversion formula.

## Main declarations

- `MvPowerSeries.implicitTreeSeries`, `MvPowerSeries.constantCoeff_implicitTreeSeries`,
  `MvPowerSeries.hasSubst_implicitTreeSeries`, `MvPowerSeries.implicitTreeSeries_eq_X_mul_subst`,
  `MvPowerSeries.eq_implicitTreeSeries_iff`, `MvPowerSeries.existsUnique_implicitTreeSeries`,
  `MvPowerSeries.map_implicitTreeSeries`, `MvPowerSeries.map_implicitTreeSeries_apply`:
  existence, uniqueness, and functoriality for multivariate implicit tree power series.
- `MvPowerSeries.goodLagrangeJacobian`, `MvPowerSeries.goodLagrangeJacobian_def`,
  `MvPowerSeries.goodLagrangeJacobian_apply`, `MvPowerSeries.coeff_subst_implicitTreeSeries`:
  Good's multivariate Lagrange inversion theorem.
- `Combinatorics.DirectedArborescence`, `Combinatorics.DirectedArborescence.path`,
  `Combinatorics.DirectedArborescence.path_parent`, `Combinatorics.treeDerivative`,
  `Combinatorics.treeDerivative_def`, `Combinatorics.treeDerivative_path`,
  `Combinatorics.det_directedLaplacian_eq_sum_arborescence`:
  directed rooted arborescences, tree differential operators, and the directed matrix-tree theorem.
- `MvPowerSeries.mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence`,
  `MvPowerSeries.coeff_subst_implicitTreeSeries_finOne`,
  `Combinatorics.card_directedArborescence_two`,
  `MvPowerSeries.mul_coeff_subst_implicitTreeSeries_finTwo`:
  arborescent multivariate Lagrange inversion and concrete low-dimensional witnesses.
-/

public section

open scoped BigOperators Matrix

namespace MvPowerSeries

/-! ### Multivariate implicit tree power series -/

section ImplicitTree

variable {R : Type*} [CommRing R] {m : ℕ}

private theorem degree_eq_zero_iff {σ : Type*} (a : σ →₀ ℕ) :
    Finsupp.degree a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hi : i ∈ a.support
  · have hle : a i ≤ Finsupp.degree a := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  · exact Finsupp.notMem_support_iff.mp hi

private theorem one_le_degree_of_ne_zero {σ : Type*} {a : σ →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.degree a := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ha
  exact (Nat.one_le_iff_ne_zero.mpr hj).trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))

private theorem sub_single_degree_le {σ : Type*} {α : σ →₀ ℕ} {i : σ}
    {d : ℕ} (hi : α i ≠ 0) (hα : Finsupp.degree α ≤ d + 1) :
    Finsupp.degree (α - Finsupp.single i 1) ≤ d := by
  classical
  have hadd := congrArg Finsupp.degree
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)))
  rw [map_add Finsupp.degree, Finsupp.degree_single] at hadd; omega

private theorem coeff_X_mul {σ : Type*} (i : σ) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (X i * f) = if α i = 0 then 0 else coeff (α - Finsupp.single i 1) f := by
  classical
  rw [X_def, coeff_monomial_mul]; by_cases hi : α i = 0
  · simp [hi, show ¬ Finsupp.single i 1 ≤ α from fun h ↦ by have := h i; simp [hi] at this]
  · simp [hi, Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)]

private theorem coeff_pow_eq_zero_of_degree_lt {T : Fin m → MvPowerSeries (Fin m) R}
    (hT : ∀ i, constantCoeff (T i) = 0) (i : Fin m) :
    ∀ (r : ℕ) (β : Fin m →₀ ℕ), Finsupp.degree β < r → coeff β (T i ^ r) = 0
  | 0, _, hβ => by omega
  | r + 1, β, hβ => by
    classical
    rw [pow_succ', coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add Finsupp.degree] at hdeg; by_cases hu0 : uv.1 = 0
    · rw [hu0, coeff_zero_eq_constantCoeff_apply, hT i, zero_mul]
    · have hu1 := one_le_degree_of_ne_zero hu0
      rw [coeff_pow_eq_zero_of_degree_lt hT i r uv.2 (by omega), mul_zero]

private theorem coeff_pow_same_eq_of_degree_le {T₁ T₂ : Fin m → MvPowerSeries (Fin m) R}
    (hT₁ : ∀ i, constantCoeff (T₁ i) = 0) (hT₂ : ∀ i, constantCoeff (T₂ i) = 0)
    {d : ℕ} (h : ∀ i, ∀ γ : Fin m →₀ ℕ, Finsupp.degree γ ≤ d → coeff γ (T₁ i) = coeff γ (T₂ i))
    (i : Fin m) :
    ∀ (k : ℕ) (β : Fin m →₀ ℕ), Finsupp.degree β ≤ d →
      coeff β (T₁ i ^ k) = coeff β (T₂ i ^ k)
  | 0, _, _ => by simp
  | k + 1, β, hβ => by
    classical
    rw [pow_succ', pow_succ', coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)
    rw [map_add Finsupp.degree] at hdeg; by_cases ha0 : ab.1 = 0
    · rw [ha0, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hT₁ i, hT₂ i, zero_mul, zero_mul]
    · have ha1 := one_le_degree_of_ne_zero ha0
      rcases lt_or_ge (Finsupp.degree ab.2) k with hlt | hge
      · rw [coeff_pow_eq_zero_of_degree_lt hT₁ i k ab.2 hlt,
          coeff_pow_eq_zero_of_degree_lt hT₂ i k ab.2 hlt, mul_zero, mul_zero]
      · rw [h i ab.1 (by omega), coeff_pow_same_eq_of_degree_le hT₁ hT₂ h i k ab.2 (by omega)]

private theorem coeff_prod_eq_of_degree_le {T₁ T₂ : Fin m → MvPowerSeries (Fin m) R}
    (hT₁ : ∀ i, constantCoeff (T₁ i) = 0) (hT₂ : ∀ i, constantCoeff (T₂ i) = 0)
    {d : ℕ} (h : ∀ i, ∀ γ : Fin m →₀ ℕ, Finsupp.degree γ ≤ d → coeff γ (T₁ i) = coeff γ (T₂ i))
    (e : Fin m →₀ ℕ) :
    ∀ α : Fin m →₀ ℕ, Finsupp.degree α ≤ d →
      coeff α (e.prod fun i k ↦ T₁ i ^ k) = coeff α (e.prod fun i k ↦ T₂ i ^ k) := by
  classical
  induction e using Finsupp.induction with
  | zero => intro α _; simp
  | single_add i k e _ _ ih =>
    have hmul : ∀ T : Fin m → MvPowerSeries (Fin m) R,
        ((Finsupp.single i k + e).prod fun j c ↦ T j ^ c) =
          T i ^ k * (e.prod fun j c ↦ T j ^ c) := fun T ↦ by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact congrArg (· * _) (Finsupp.prod_single_index (pow_zero _))
    intro α hα; rw [hmul, hmul, coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add Finsupp.degree] at hdeg
    rw [coeff_pow_same_eq_of_degree_le hT₁ hT₂ h i k uv.1 (by omega), ih uv.2 (by omega)]

private theorem coeff_subst_eq_of_degree_le (φ : MvPowerSeries (Fin m) R)
    {T₁ T₂ : Fin m → MvPowerSeries (Fin m) R}
    (hT₁ : ∀ i, constantCoeff (T₁ i) = 0) (hT₂ : ∀ i, constantCoeff (T₂ i) = 0)
    {d : ℕ} (h : ∀ i, ∀ γ : Fin m →₀ ℕ, Finsupp.degree γ ≤ d → coeff γ (T₁ i) = coeff γ (T₂ i))
    {α : Fin m →₀ ℕ} (hα : Finsupp.degree α ≤ d) :
    coeff α (φ.subst T₁) = coeff α (φ.subst T₂) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hT₁),
    coeff_subst (hasSubst_of_constantCoeff_zero hT₂)]
  exact finsum_congr fun e ↦ congrArg (coeff e φ • ·) (coeff_prod_eq_of_degree_le hT₁ hT₂ h e α hα)

private noncomputable def implicitTreeApprox (Φ : Fin m → MvPowerSeries (Fin m) R) :
    ℕ → (Fin m → MvPolynomial (Fin m) R)
  | 0 => 0
  | d + 1 => fun i ↦
    (X i * (Φ i).subst fun j ↦ (implicitTreeApprox Φ d j : MvPowerSeries (Fin m) R)).truncTotal
      (d + 2)

private theorem constantCoeff_implicitTreeApprox (Φ : Fin m → MvPowerSeries (Fin m) R)
    (d : ℕ) (i : Fin m) :
    constantCoeff ((implicitTreeApprox Φ d i : MvPowerSeries (Fin m) R)) = 0 := by
  cases d with
  | zero => simp [implicitTreeApprox]
  | succ d =>
    rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, implicitTreeApprox,
      coeff_truncTotal _ (by simp), coeff_X_mul]; simp

private theorem coeff_implicitTreeApprox_of_le (Φ : Fin m → MvPowerSeries (Fin m) R)
    {k d : ℕ} (hkd : k ≤ d) {α : Fin m →₀ ℕ} (hα : Finsupp.degree α ≤ k) (i : Fin m) :
    (implicitTreeApprox Φ d i).coeff α = (implicitTreeApprox Φ k i).coeff α := by
  induction d generalizing k α i with
  | zero => cases Nat.eq_zero_of_le_zero hkd; rfl
  | succ d ih =>
    rcases eq_or_lt_of_le hkd with rfl | hlt
    · rfl
    · refine Eq.trans ?_ (ih (by omega) hα i)
      rcases eq_or_ne α 0 with rfl | hα0
      · simp only [← MvPolynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_implicitTreeApprox]
      · have hα_pos := one_le_degree_of_ne_zero hα0
        cases d with
        | zero => omega
        | succ d' =>
          simp only [implicitTreeApprox]
          rw [coeff_truncTotal _ (by omega), coeff_truncTotal _ (by omega),
            coeff_X_mul, coeff_X_mul]
          split_ifs with hi
          · rfl
          · exact coeff_subst_eq_of_degree_le (Φ i)
              (constantCoeff_implicitTreeApprox Φ (d' + 1)) (constantCoeff_implicitTreeApprox Φ d')
              (fun j γ hγ ↦ by rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe]
                               exact ih (Nat.le_succ _) hγ j)
              (sub_single_degree_le (d := d') hi (by omega))

/-- The multivariate implicit tree power series family $T_\Phi = (T_0, \dots, T_{m-1})$ attached
to $\Phi = (\Phi_0, \dots, \Phi_{m-1})$ over any commutative ring $R$, satisfying $T_i(0) = 0$
and $T_i(X) = X_i \cdot \Phi_i(T(X))$ for every $i \in \mathrm{Fin}\, m$. -/
noncomputable def implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) :
    Fin m → MvPowerSeries (Fin m) R :=
  fun i α ↦ (implicitTreeApprox Φ (Finsupp.degree α) i).coeff α

/-- The constant coefficient of each component `MvPowerSeries.implicitTreeSeries Φ i` is `0`. -/
@[simp, grind =]
theorem constantCoeff_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) :
    constantCoeff (implicitTreeSeries Φ i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change (implicitTreeApprox Φ (Finsupp.degree (0 : Fin m →₀ ℕ)) i).coeff 0 = 0
  simp [implicitTreeApprox]

/-- Because every component of `implicitTreeSeries Φ` has zero constant term, it may be
substituted into arbitrary multivariate formal power series over $R$. -/
theorem hasSubst_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) :
    HasSubst (implicitTreeSeries Φ) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_implicitTreeSeries Φ)

/-- Each component of `MvPowerSeries.implicitTreeSeries Φ` satisfies the multivariate implicit
functional equation $T_i(X) = X_i \cdot \Phi_i(T(X))$. -/
theorem implicitTreeSeries_eq_X_mul_subst (Φ : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) :
    implicitTreeSeries Φ i = X i * (Φ i).subst (implicitTreeSeries Φ) := by
  ext α; rcases eq_or_ne α 0 with rfl | hα0
  · simp [coeff_zero_eq_constantCoeff]
  · have hα_pos := one_le_degree_of_ne_zero hα0
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Finsupp.degree α ≠ 0)
    change (implicitTreeApprox Φ (Finsupp.degree α) i).coeff α = _
    rw [hd, implicitTreeApprox, coeff_truncTotal _ (by omega), coeff_X_mul, coeff_X_mul]
    split_ifs with hi
    · rfl
    · refine coeff_subst_eq_of_degree_le (Φ i) (constantCoeff_implicitTreeApprox Φ d)
        (constantCoeff_implicitTreeSeries Φ)
        (fun j γ hγ ↦ by
          rw [MvPolynomial.coeff_coe]; exact coeff_implicitTreeApprox_of_le Φ hγ le_rfl j)
        (sub_single_degree_le (d := d) hi (by omega))

/-- **Uniqueness characterization of multivariate implicit tree series.** Over any commutative
ring $R$, a family $T : \mathrm{Fin}\, m \to R\llbracket X_0, \dots, X_{m-1} \rrbracket$ equals
`implicitTreeSeries Φ` if and only if $T_i = X_i \cdot \Phi_i(T)$ for all $i \in \mathrm{Fin}\, m$.
-/
theorem eq_implicitTreeSeries_iff (Φ : Fin m → MvPowerSeries (Fin m) R)
    {T : Fin m → MvPowerSeries (Fin m) R} :
    T = implicitTreeSeries Φ ↔ ∀ i, T i = X i * (Φ i).subst T := by
  refine ⟨fun h i ↦ h ▸ implicitTreeSeries_eq_X_mul_subst Φ i, fun hT ↦ ?_⟩
  have hT0 : ∀ i, constantCoeff (T i) = 0 := fun i ↦ by
    rw [hT i, map_mul, constantCoeff_X, zero_mul]
  funext i; ext α
  suffices h : ∀ d : ℕ, ∀ (j : Fin m) (β : Fin m →₀ ℕ), Finsupp.degree β ≤ d →
      coeff β (T j) = coeff β (implicitTreeSeries Φ j) from h (Finsupp.degree α) i α le_rfl
  intro d; induction d with
  | zero =>
    intro j β hβ; have hβ0 : β = 0 := (degree_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβ)
    subst hβ0; simp [coeff_zero_eq_constantCoeff, hT0]
  | succ d ih =>
    intro j β hβ; rcases eq_or_ne β 0 with rfl | hβ0
    · simp [coeff_zero_eq_constantCoeff, hT0]
    · rw [hT j, implicitTreeSeries_eq_X_mul_subst Φ j, coeff_X_mul, coeff_X_mul]
      split_ifs with hj
      · rfl
      · exact coeff_subst_eq_of_degree_le (Φ j) hT0 (constantCoeff_implicitTreeSeries Φ)
          (fun l γ hγ ↦ ih l γ hγ) (sub_single_degree_le hj hβ)

/-- **Existence and uniqueness for multivariate implicit tree systems.** Over any commutative ring
$R$ and for any family $\Phi : \mathrm{Fin}\, m \to R\llbracket X_0, \dots, X_{m-1} \rrbracket$,
there exists a unique family $T$ satisfying $T_i = X_i \cdot \Phi_i(T)$ for all $i$. -/
theorem existsUnique_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) :
    ∃! T : Fin m → MvPowerSeries (Fin m) R, ∀ i, T i = X i * (Φ i).subst T :=
  ⟨implicitTreeSeries Φ, (eq_implicitTreeSeries_iff Φ).mp rfl,
    fun _ h ↦ (eq_implicitTreeSeries_iff Φ).mpr h⟩

/-- Applying a ring homomorphism to coefficients commutes with `MvPowerSeries.implicitTreeSeries`.
-/
theorem map_implicitTreeSeries {S : Type*} [CommRing S] (f : R →+* S)
    (Φ : Fin m → MvPowerSeries (Fin m) R) :
    (fun i ↦ (implicitTreeSeries Φ i).map f) = implicitTreeSeries (fun i ↦ (Φ i).map f) := by
  rw [eq_implicitTreeSeries_iff]; intro i
  rw [implicitTreeSeries_eq_X_mul_subst Φ i, map_mul, map_X,
    map_subst (hasSubst_implicitTreeSeries Φ)]

/-- Componentwise compatibility of `MvPowerSeries.implicitTreeSeries` with coefficient ring
homomorphisms. -/
@[simp]
theorem map_implicitTreeSeries_apply {S : Type*} [CommRing S] (f : R →+* S)
    (Φ : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) :
    (implicitTreeSeries Φ i).map f = implicitTreeSeries (fun j ↦ (Φ j).map f) i :=
  congrFun (map_implicitTreeSeries f Φ) i

end ImplicitTree

/-! ### Good's Multivariate Lagrange Inversion Theorem -/

section GoodLagrange

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The Jacobian-type matrix $K(\Phi)_{i, j} := \delta_{i, j} - X_i \Phi_i(X)^{-1}
\frac{\partial \Phi_i}{\partial X_j}$ appearing in Good's multivariate Lagrange inversion
formula. -/
@[expose] noncomputable def goodLagrangeJacobian (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) -
      X i * ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val * pderiv j (Φ i)

/-- Definitional unfolding of `MvPowerSeries.goodLagrangeJacobian`. -/
theorem goodLagrangeJacobian_def (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    goodLagrangeJacobian Φ hΦ = Matrix.of fun i j ↦
      (if i = j then 1 else 0) -
        X i * ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val * pderiv j (Φ i) := rfl

/-- Entrywise evaluation of `MvPowerSeries.goodLagrangeJacobian`. -/
@[simp, grind =]
theorem goodLagrangeJacobian_apply (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i j : Fin m) :
    goodLagrangeJacobian Φ hΦ i j =
      (if i = j then 1 else 0) -
        X i * ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val * pderiv j (Φ i) := rfl

private noncomputable def phiUnitInv (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) : MvPowerSeries (Fin m) R :=
  ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val

private theorem phiUnitInv_mul_self (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) :
    phiUnitInv Φ hΦ i * Φ i = 1 := by
  have h := congrArg Units.val (inv_mul_cancel (isUnit_iff_constantCoeff.2 (hΦ i)).unit)
  rwa [Units.val_mul, Units.val_one, IsUnit.unit_spec] at h

private theorem self_mul_phiUnitInv (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) :
    Φ i * phiUnitInv Φ hΦ i = 1 := by rw [mul_comm, phiUnitInv_mul_self]

private noncomputable def lagrangeCoord (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) : MvPowerSeries (Fin m) R :=
  X i * phiUnitInv Φ hΦ i

private theorem hasSubst_lagrangeCoord (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) : HasSubst (lagrangeCoord Φ hΦ) :=
  hasSubst_of_constantCoeff_zero (fun i ↦ by simp [lagrangeCoord])

private theorem lagrangeCoord_mul_self (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) :
    lagrangeCoord Φ hΦ i * Φ i = X i := by
  rw [lagrangeCoord, mul_assoc, phiUnitInv_mul_self, mul_one]

private theorem subst_lagrangeCoord_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    (fun i ↦ (implicitTreeSeries Φ i).subst (lagrangeCoord Φ hΦ)) = X := by
  classical
  let u := lagrangeCoord Φ hΦ
  have hu0 : ∀ i, constantCoeff (u i) = 0 := fun i ↦ by simp [u, lagrangeCoord]
  have hS0 : ∀ i, constantCoeff ((implicitTreeSeries Φ i).subst u) = 0 := fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply,
      coeff_subst_eq_of_degree_le (implicitTreeSeries Φ i) (T₂ := X) hu0
        (fun _ ↦ constantCoeff_X _) (d := 0) (fun j γ hγ ↦ by
          have hγ0 : γ = 0 := (degree_eq_zero_iff γ).mp (Nat.eq_zero_of_le_zero hγ)
          subst hγ0; simp [coeff_zero_eq_constantCoeff, hu0]) (by simp),
      subst_self, id_eq, coeff_zero_eq_constantCoeff_apply, constantCoeff_implicitTreeSeries]
  funext i; ext α
  suffices h : ∀ d : ℕ, ∀ (j : Fin m) (β : Fin m →₀ ℕ), Finsupp.degree β ≤ d →
      coeff β ((implicitTreeSeries Φ j).subst u) = coeff β (X j) from
    h (Finsupp.degree α) i α le_rfl
  intro d; induction d with
  | zero =>
    intro j β hβ; have hβ0 : β = 0 := (degree_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβ)
    subst hβ0; simp [coeff_zero_eq_constantCoeff, hS0]
  | succ d ih =>
    intro j β hβ
    rw [implicitTreeSeries_eq_X_mul_subst Φ j, subst_mul (hasSubst_lagrangeCoord Φ hΦ),
      subst_X (hasSubst_lagrangeCoord Φ hΦ),
      subst_comp_subst_apply (hasSubst_implicitTreeSeries Φ) (hasSubst_lagrangeCoord Φ hΦ),
      coeff_mul, ← lagrangeCoord_mul_self Φ hΦ j, coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add Finsupp.degree] at hdeg; by_cases huv1 : uv.1 = 0
    · rw [huv1, coeff_zero_eq_constantCoeff_apply, hu0, zero_mul, zero_mul]
    · have h1 := one_le_degree_of_ne_zero huv1; congr 1
      rw [coeff_subst_eq_of_degree_le (Φ j) hS0 (fun _ ↦ by simp)
        (fun l γ hγ ↦ ih l γ (by omega)) (by omega), subst_self, id_eq]

private theorem subst_lagrangeCoord_subst_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (F : MvPowerSeries (Fin m) R) :
    (F.subst (implicitTreeSeries Φ)).subst (lagrangeCoord Φ hΦ) = F := by
  rw [subst_comp_subst_apply (hasSubst_implicitTreeSeries Φ) (hasSubst_lagrangeCoord Φ hΦ),
    subst_lagrangeCoord_implicitTreeSeries, subst_self, id_eq]

private noncomputable def lagrangeCoordJac (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) :=
  Matrix.of fun i j ↦ pderiv j (lagrangeCoord Φ hΦ i)

private theorem pderiv_phiUnitInv (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i j : Fin m) :
    pderiv j (phiUnitInv Φ hΦ i) = -(phiUnitInv Φ hΦ i ^ 2 * pderiv j (Φ i)) := by
  have h1 : pderiv j (Φ i * phiUnitInv Φ hΦ i) = 0 := by rw [self_mul_phiUnitInv, pderiv_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (phiUnitInv Φ hΦ i * ·) h1
  simp only [mul_add, mul_zero, ← mul_assoc, phiUnitInv_mul_self, one_mul, ← sq] at h2
  exact eq_neg_of_add_eq_zero_left h2

private theorem lagrangeCoordJac_eq_diagonal_mul (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    lagrangeCoordJac Φ hΦ = Matrix.diagonal (phiUnitInv Φ hΦ) * goodLagrangeJacobian Φ hΦ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [lagrangeCoordJac, lagrangeCoord, Matrix.of_apply, Matrix.diagonal_mul,
    goodLagrangeJacobian_apply, Derivation.leibniz, smul_eq_mul, pderiv_phiUnitInv]
  dsimp only [phiUnitInv]
  by_cases hij : i = j
  · subst hij; rw [pderiv_X_self]; simp only [↓reduceIte]; ring
  · rw [pderiv_X_of_ne hij]; simp only [hij, ↓reduceIte]; ring

private theorem det_lagrangeCoordJac (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    (lagrangeCoordJac Φ hΦ).det =
      (∏ i : Fin m, phiUnitInv Φ hΦ i) * (goodLagrangeJacobian Φ hΦ).det := by
  rw [lagrangeCoordJac_eq_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal]

private theorem pderiv_comm {σ : Type*} (i j : σ) (f : MvPowerSeries σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext α
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm, mul_assoc, mul_assoc]
  congr 1; by_cases hij : i = j
  · subst hij; rfl
  · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hij, Ne.symm hij,
      ↓reduceIte, add_zero]; ring

private theorem pderiv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : Fin m)
    (f : ι → MvPowerSeries (Fin m) R) :
    pderiv j (∏ a ∈ s, f a) = ∑ b ∈ s, pderiv j (f b) * ∏ a ∈ s.erase b, f a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_insert hx, Finset.erase_insert hx, add_comm]
    congr 1
    · exact mul_comm _ _
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbx : b ≠ x := fun h ↦ hx (h ▸ hb)
      rw [Finset.erase_insert_of_ne hbx.symm,
        Finset.prod_insert (fun h ↦ hx (Finset.mem_of_mem_erase h))]; ring

private theorem sum_pderiv_adjugate_eq_zero [Algebra ℚ R]
    (A : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R))
    (hA : ∀ i j l, pderiv l (A i j) = pderiv j (A i l)) (r : Fin m) :
    ∑ j : Fin m, pderiv j (A.adjugate j r) = 0 := by
  classical
  have hadj : ∀ j : Fin m, A.adjugate j r =
      ∑ σ : Equiv.Perm (Fin m),
        if σ r = j then (Equiv.Perm.sign σ : ℤ) • ∏ a ∈ Finset.univ.erase r, A a (σ a) else 0 := by
    intro j; rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Matrix.transpose_apply,
      Matrix.updateRow_self, Pi.single_apply, eq_comm, Units.smul_def]
    split_ifs with hsr
    · simp only [one_mul]; congr 1
      exact Finset.prod_congr rfl fun a ha ↦ by
        rw [Matrix.transpose_apply, Matrix.updateRow_ne (Finset.ne_of_mem_erase ha)]
    · simp
  simp_rw [hadj, map_sum]; rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (∑ j : Fin m, pderiv j
        (if σ r = j then (Equiv.Perm.sign σ : ℤ) • ∏ a ∈ Finset.univ.erase r, A a (σ a) else 0)) =
      (Equiv.Perm.sign σ : ℤ) • ∑ b ∈ Finset.univ.erase r,
        pderiv (σ r) (A b (σ b)) * ∏ a ∈ (Finset.univ.erase r).erase b, A a (σ a) := by
    intro σ; rw [Finset.sum_eq_single (σ r)]
    · simp only [↓reduceIte, map_zsmul, pderiv_prod]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun σ _ ↦ (hterm σ).trans Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hbr : b ≠ r := Finset.ne_of_mem_erase hb
  let sw : Equiv.Perm (Fin m) := Equiv.swap r b
  let F : Equiv.Perm (Fin m) → MvPowerSeries (Fin m) R := fun σ ↦
    (Equiv.Perm.sign σ : ℤ) •
      (pderiv (σ r) (A b (σ b)) * ∏ a ∈ (Finset.univ.erase r).erase b, A a (σ a))
  have hinv : ∀ σ : Equiv.Perm (Fin m), F (σ * sw) = -F σ := fun σ ↦ by
    have hprod_eq : (∏ a ∈ (Finset.univ.erase r).erase b, A a (σ ((Equiv.swap r b) a))) =
        ∏ a ∈ (Finset.univ.erase r).erase b, A a (σ a) := Finset.prod_congr rfl fun a ha ↦ by
      simp [Equiv.swap_apply_of_ne_of_ne
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)]
    simp only [F, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hbr.symm, mul_neg_one, Units.val_neg,
      neg_smul, Equiv.Perm.coe_mul, Function.comp_apply, sw, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hA b (σ r) (σ b)]
    rw [hprod_eq]
  have hsum_eq : ∑ σ : Equiv.Perm (Fin m), F σ = -∑ σ : Equiv.Perm (Fin m), F σ := by
    nth_rw 1 [← Fintype.sum_bijective (· * sw) (Group.mulRight_bijective sw) _ F (fun _ ↦ rfl)]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ hinv σ
  have hhalf := congrArg (C (algebraMap ℚ R (1 / 2 : ℚ)) * ·)
    (show (2 : MvPowerSeries (Fin m) R) * ∑ σ, F σ = 0 by
      rw [two_mul]; nth_rw 1 [hsum_eq]; exact neg_add_cancel _)
  have htwo : C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : MvPowerSeries (Fin m) R) = 1 := by
    rw [show (2 : MvPowerSeries (Fin m) R) = C (algebraMap ℚ R 2) by simp only [map_ofNat],
      ← map_mul, ← map_mul]; norm_num
  rwa [← mul_assoc, htwo, one_mul, mul_zero] at hhalf

private theorem coeff_X_mul_pderiv_sub (B : MvPowerSeries (Fin m) R) (α : Fin m →₀ ℕ)
    (j : Fin m) :
    coeff (α + Finsupp.single j 1) (X j * pderiv j B - C ((α j + 1 : ℕ) : R) * B) = 0 := by
  rw [map_sub, coeff_X_mul, ite_eq_right_iff.mpr (by simp), add_tsub_cancel_right,
    coeff_pderiv, coeff_C_mul]; push_cast; ring

private theorem coeff_prod_X_mul {s : Finset (Fin m)} (f : MvPowerSeries (Fin m) R)
    (α : Fin m →₀ ℕ) :
    coeff (α + ∑ i ∈ s, Finsupp.single i 1) ((∏ i ∈ s, X i) * f) = coeff α f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, mul_assoc, ← add_assoc, coeff_X_mul,
      ite_eq_right_iff.mpr (by simp), add_right_comm, add_tsub_cancel_right, ih]

private theorem coeff_ortho_aux [Algebra ℚ R] (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (k n : Fin m →₀ ℕ) (r : Fin m) :
    ((k r : R) - (n r : R)) *
      coeff n ((∏ i : Fin m, (lagrangeCoord Φ hΦ i ^ k i * Φ i ^ (n i + 1))) *
        (lagrangeCoordJac Φ hΦ).det) = 0 := by
  classical
  let u := lagrangeCoord Φ hΦ; let J := lagrangeCoordJac Φ hΦ
  let ones : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hones_sum : (∑ i : Fin m, Finsupp.single i 1) = ones := by
    refine Finsupp.ext fun i ↦ ?_
    have hsum : ∀ s : Finset (Fin m),
        (∑ j ∈ s, Finsupp.single j (1 : ℕ)) i = if i ∈ s then 1 else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
        by_cases hia : a = i
        · subst hia; simp [ha]
        · simp [hia, Ne.symm hia]
    rw [hsum]; simp [ones]
  let k' := k + ones; let n' := n + ones
  let W : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) → MvPowerSeries (Fin m) R :=
    fun a b ↦ ∏ i : Fin m, (u i ^ a i * Φ i ^ (b i + 1))
  have hXW : (∏ i : Fin m, X i) * W k n = W k' n' := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc X i * (u i ^ k i * Φ i ^ (n i + 1))
        = (u i * Φ i) * (u i ^ k i * Φ i ^ (n i + 1)) := by rw [lagrangeCoord_mul_self]
      _ = u i ^ k' i * Φ i ^ (n' i + 1) := by
          simp only [k', n', ones, Finsupp.coe_add, Pi.add_apply,
            Finsupp.equivFunOnFinite_symm_apply_apply, pow_succ']; ring
  rw [show coeff n (W k n * J.det) = coeff n' (W k' n' * J.det) by
    nth_rw 1 [show n' = n + ∑ i ∈ Finset.univ, Finsupp.single i 1 by rw [hones_sum]]
    rw [← coeff_prod_X_mul (W k n * J.det) n, ← mul_assoc, hXW]]
  let kt := k + Finsupp.single r 1
  let P : Fin m → MvPowerSeries (Fin m) R := fun l ↦ u l ^ kt l * Φ l ^ (n l + 1)
  let Xhat : Fin m → MvPowerSeries (Fin m) R := fun j ↦ ∏ i ∈ Finset.univ.erase j, X i
  have hXhat_mul : ∀ j : Fin m, Xhat j * X j = ∏ i : Fin m, X i := fun j ↦ by
    rw [mul_comm, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h0 : ∑ j : Fin m, coeff n' (Xhat j * (X j * pderiv j (W kt n * J.adjugate j r) -
      C ((n j + 1 : ℕ) : R) * (W kt n * J.adjugate j r))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show n' = (n + Finsupp.single j 1) + ∑ i ∈ Finset.univ.erase j, Finsupp.single i 1 by
      dsimp only [n']; rw [← hones_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← add_assoc], coeff_prod_X_mul, coeff_X_mul_pderiv_sub]
  have hfactor : ∀ (l j : Fin m), X l * pderiv j (P l) =
      C (if l = j then ((n l + 1 : ℕ) : R) else 0) * P l +
        C ((kt l : R) - (n l : R) - 1) * (u l ^ kt l * Φ l ^ (n l + 2)) * J l j := by
    intro l j
    have hu_phi : pderiv j (u l) * Φ l + u l * pderiv j (Φ l) = if l = j then 1 else 0 := by
      have h1 : pderiv j (u l * Φ l) = pderiv j (X l) := by rw [lagrangeCoord_mul_self]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (Φ l)] at h1
      by_cases hlj : l = j
      · subst hlj; rw [pderiv_X_self] at h1; simp only [↓reduceIte]; exact h1
      · rw [pderiv_X_of_ne hlj] at h1; simp only [hlj, ↓reduceIte]; exact h1
    have hmul_pderiv : (u l * Φ l) * pderiv j (P l) =
        C ((kt l : R)) * P l * pderiv j (u l) * Φ l +
          C ((n l + 1 : ℕ) : R) * P l * (u l * pderiv j (Φ l)) := by
      dsimp only [P]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_pow, pderiv_pow,
        ← map_natCast C, ← map_natCast C]
      cases hktl : kt l with
      | zero => simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul, Nat.add_sub_cancel]; ring
      | succ d => simp only [Nat.add_sub_cancel]; rw [pow_succ' (u l) d]; ring
    rw [← lagrangeCoord_mul_self Φ hΦ l, hmul_pderiv, eq_sub_of_add_eq' hu_phi]
    change _ = _ + _ * pderiv j (u l); dsimp only [P]
    by_cases hlj : l = j
    · subst hlj; simp only [↓reduceIte, map_one, map_sub, map_add, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (Φ l) (n l + 1)]; ring
    · simp only [hlj, ↓reduceIte, map_zero, map_sub, map_add, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (Φ l) (n l + 1)]; ring
  have hexpand :
      (∑ j : Fin m, Xhat j * (X j * pderiv j (W kt n * J.adjugate j r) -
        C ((n j + 1 : ℕ) : R) * (W kt n * J.adjugate j r))) =
      ((k r : R) - (n r : R)) • (W k' n' * J.det) := by
    have hdiv : ∑ j : Fin m, pderiv j (J.adjugate j r) = 0 :=
      sum_pderiv_adjugate_eq_zero J (fun i j l ↦ pderiv_comm l j (u i)) r
    have hstep1 : ∀ j : Fin m,
        Xhat j * (X j * pderiv j (W kt n * J.adjugate j r) -
          C ((n j + 1 : ℕ) : R) * (W kt n * J.adjugate j r)) =
        (∏ i : Fin m, X i) * W kt n * pderiv j (J.adjugate j r) +
          (∑ l : Fin m, C ((kt l : R) - (n l : R) - 1) *
            (Xhat l * (u l ^ kt l * Φ l ^ (n l + 2)) * ∏ i ∈ Finset.univ.erase l, P i) *
            J l j) * J.adjugate j r := fun j ↦ by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_prod, mul_sub, ← mul_assoc,
        hXhat_mul j, mul_add, ← mul_assoc, Finset.mul_sum, add_sub_assoc]
      refine congrArg ((∏ i : Fin m, X i) * W kt n * pderiv j (J.adjugate j r) + ·) ?_
      have hrew : ∀ l : Fin m,
          Xhat j * (X j * (pderiv j (P l) * ∏ i ∈ Finset.univ.erase l, P i)) =
          Xhat l * (C (if l = j then ((n l + 1 : ℕ) : R) else 0) * P l) *
            ∏ i ∈ Finset.univ.erase l, P i +
          C ((kt l : R) - (n l : R) - 1) *
            (Xhat l * (u l ^ kt l * Φ l ^ (n l + 2)) * ∏ i ∈ Finset.univ.erase l, P i) *
            J l j := fun l ↦ by
        calc Xhat j * (X j * (pderiv j (P l) * ∏ i ∈ Finset.univ.erase l, P i))
            = (Xhat l * X l) * pderiv j (P l) * ∏ i ∈ Finset.univ.erase l, P i := by
              rw [← mul_assoc (Xhat j), hXhat_mul j, ← hXhat_mul l]; ring
          _ = _ := by rw [mul_assoc (Xhat l), hfactor l j]; ring
      have hfac_adj : (∏ i : Fin m, X i) *
          (∑ l : Fin m, J.adjugate j r *
            (pderiv j (P l) * ∏ i ∈ Finset.univ.erase l, P i)) =
          (∑ l : Fin m, Xhat j * (X j *
            (pderiv j (P l) * ∏ i ∈ Finset.univ.erase l, P i))) * J.adjugate j r := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← hXhat_mul j]; ring
      change (∏ i : Fin m, X i) * (∑ l : Fin m, J.adjugate j r *
        (pderiv j (P l) * ∏ i ∈ Finset.univ.erase l, P i)) - _ = _
      rw [hfac_adj, Finset.sum_congr rfl fun l _ ↦ hrew l, Finset.sum_add_distrib]
      have hdiag : (∑ l : Fin m, Xhat l * (C (if l = j then ((n l + 1 : ℕ) : R) else 0) * P l) *
          ∏ i ∈ Finset.univ.erase l, P i) = C ((n j + 1 : ℕ) : R) * Xhat j * W kt n := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, W, P]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
        · intro l _ hlj; simp [hlj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag]; ring
    simp_rw [hstep1, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, zero_add,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmul_adj : ∀ l : Fin m,
        ∑ j : Fin m, C ((kt l : R) - (n l : R) - 1) *
          (Xhat l * (u l ^ kt l * Φ l ^ (n l + 2)) * ∏ i ∈ Finset.univ.erase l, P i) *
          J l j * J.adjugate j r =
        if l = r then ((k r : R) - (n r : R)) • (W k' n' * J.det) else 0 := fun l ↦ by
      have hadj_r : ∑ j : Fin m, J l j * J.adjugate j r = if l = r then J.det else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Matrix.mul_adjugate J) l) r
      simp_rw [mul_assoc _ (J l _), ← Finset.mul_sum, hadj_r]; by_cases hlr : l = r
      · subst hlr; simp only [↓reduceIte]
        have hWr : Xhat l * (u l ^ kt l * Φ l ^ (n l + 2)) *
            ∏ i ∈ Finset.univ.erase l, P i = W k' n' := by
          simp only [Xhat, W, P]
          rw [show (∏ i ∈ Finset.univ.erase l, X i) * (u l ^ kt l * Φ l ^ (n l + 2)) *
                ∏ i ∈ Finset.univ.erase l, (u i ^ kt i * Φ i ^ (n i + 1)) =
              (u l ^ kt l * Φ l ^ (n l + 2)) *
                ∏ i ∈ Finset.univ.erase l, (X i * (u i ^ kt i * Φ i ^ (n i + 1))) by
              rw [Finset.prod_mul_distrib (f := fun x ↦ X x)
                (g := fun x ↦ u x ^ kt x * Φ x ^ (n x + 1))]; ring,
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ u i ^ k' i * Φ i ^ (n' i + 1))
              (Finset.mem_univ l)]
          refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi ↦ ?_)
          · simp only [kt, k', n', ones, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.equivFunOnFinite_symm_apply_apply]
          · have hil : i ≠ l := Finset.ne_of_mem_erase hi
            calc X i * (u i ^ kt i * Φ i ^ (n i + 1))
                = (u i * Φ i) * (u i ^ kt i * Φ i ^ (n i + 1)) := by rw [lagrangeCoord_mul_self]
              _ = u i ^ k' i * Φ i ^ (n' i + 1) := by
                  simp only [kt, k', n', ones, Finsupp.coe_add, Pi.add_apply,
                    Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.single_apply, hil.symm,
                    ↓reduceIte, add_zero, pow_succ']; ring
        have hcoeff_l : ((kt l : R) - (n l : R) - 1) = (k l : R) - (n l : R) := by
          simp only [kt, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.cast_add,
            Nat.cast_one]; ring
        rw [hWr, hcoeff_l, smul_eq_C_mul, mul_assoc]
      · simp [hlr]
    simp only [hmul_adj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hres := congrArg (coeff n') hexpand
  rw [map_sum, h0, map_smul, smul_eq_mul] at hres; exact hres.symm

private theorem coeff_ortho [Algebra ℚ R] (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (k n : Fin m →₀ ℕ) :
    coeff n ((∏ i : Fin m, (lagrangeCoord Φ hΦ i ^ k i * Φ i ^ (n i + 1))) *
      (lagrangeCoordJac Φ hΦ).det) = if k = n then 1 else 0 := by
  classical
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte]
    have hprod : (∏ i : Fin m, (lagrangeCoord Φ hΦ i ^ k i * Φ i ^ (k i + 1))) *
        (lagrangeCoordJac Φ hΦ).det =
        (∏ i : Fin m, X i ^ k i) * (goodLagrangeJacobian Φ hΦ).det := by
      rw [det_lagrangeCoordJac, ← mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (· * (goodLagrangeJacobian Φ hΦ).det) (Finset.prod_congr rfl fun i _ ↦ ?_)
      calc lagrangeCoord Φ hΦ i ^ k i * Φ i ^ (k i + 1) * phiUnitInv Φ hΦ i
          = (lagrangeCoord Φ hΦ i * Φ i) ^ k i * (Φ i * phiUnitInv Φ hΦ i) := by
              rw [mul_pow, pow_succ]; ring
        _ = X i ^ k i := by rw [lagrangeCoord_mul_self, self_mul_phiUnitInv, mul_one]
    have hXpow : (∏ i : Fin m, X i ^ k i : MvPowerSeries (Fin m) R) = monomial k 1 := by
      clear hprod; nth_rw 2 [← Finsupp.univ_sum_single k]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, X_pow_eq, monomial_mul_monomial,
          one_mul]
    rw [hprod, hXpow, coeff_monomial_mul]
    simp only [le_rfl, ↓reduceIte, tsub_self, one_mul, coeff_zero_eq_constantCoeff_apply]
    have hmat : constantCoeff.mapMatrix (goodLagrangeJacobian Φ hΦ) =
        (1 : Matrix (Fin m) (Fin m) R) := by
      ext i j; simp [Matrix.map_apply, goodLagrangeJacobian, Matrix.one_apply]
    rw [RingHom.map_det, hmat, Matrix.det_one]
  · simp only [hkn, ↓reduceIte]
    obtain ⟨r, hr⟩ : ∃ r : Fin m, k r ≠ n r := by
      by_contra hall; push Not at hall; exact hkn (Finsupp.ext hall)
    have hdiff_ne : ((k r : ℚ) - (n r : ℚ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hr)
    have h0 := coeff_ortho_aux Φ hΦ k n r
    rw [show ((k r : R) - (n r : R)) = algebraMap ℚ R ((k r : ℚ) - (n r : ℚ)) by simp] at h0
    have hinv := congrArg (algebraMap ℚ R (((k r : ℚ) - (n r : ℚ))⁻¹) * ·) h0
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff_ne, map_one, one_mul, mul_zero] at hinv

/-- **Good's Multivariate Lagrange Inversion Theorem (Good 1960).** Over any commutative
$\mathbb{Q}$-algebra $R$, if $\Phi = (\Phi_0, \dots, \Phi_{m-1})$ has unit constant terms and
$T_\Phi = \mathrm{implicitTreeSeries}\,\Phi$ solves $T_i(X) = X_i \Phi_i(T(X))$, then for
every $F \in R\llbracket X_0, \dots, X_{m-1} \rrbracket$ and every $n \in \mathbb{N}^m$,
$$[X^n] F(T_\Phi(X)) = [X^n]\Bigl(F(X) \det K(\Phi) \prod_{i=0}^{m-1} \Phi_i(X)^{n_i}\Bigr).$$ -/
theorem coeff_subst_implicitTreeSeries [Algebra ℚ R] (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (F : MvPowerSeries (Fin m) R) (n : Fin m →₀ ℕ) :
    coeff n (F.subst (implicitTreeSeries Φ)) =
      coeff n (F * (goodLagrangeJacobian Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i)) := by
  classical
  let u := lagrangeCoord Φ hΦ; let H := F.subst (implicitTreeSeries Φ)
  let M : MvPowerSeries (Fin m) R := (lagrangeCoordJac Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i + 1)
  have hM_eq : M = (goodLagrangeJacobian Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i) := by
    simp only [M]; rw [det_lagrangeCoordJac, mul_comm (∏ _ : Fin m, phiUnitInv Φ hΦ _), mul_assoc,
      ← Finset.prod_mul_distrib]
    refine congrArg ((goodLagrangeJacobian Φ hΦ).det * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [pow_succ', ← mul_assoc, phiUnitInv_mul_self, one_mul]
  have hsupp : ∀ a ∈ Finset.antidiagonal n,
      coeff a.1 (H.subst u) =
        ∑ k ∈ Finset.Iic n, coeff k H * coeff a.1 (k.prod fun i c ↦ u i ^ c) := by
    intro a ha
    have ha_le : a.1 ≤ n := fun i ↦ by
      have h := congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp ha)) i
      simp at h; omega
    rw [coeff_subst (hasSubst_lagrangeCoord Φ hΦ),
      finsum_eq_sum_of_support_subset _ (s := Finset.Iic n)]
    · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
    · intro k hk; simp only [Function.mem_support, ne_eq, Finset.coe_Iic, Set.mem_Iic] at hk ⊢
      by_contra hnot
      obtain ⟨i, hi⟩ : ∃ i : Fin m, n i < k i := by
        by_contra hall; push Not at hall; exact hnot hall
      have hdiv : X i ^ k i ∣ (k.prod fun j c ↦ u j ^ c) := by
        rw [Finsupp.prod,
          ← Finset.mul_prod_erase k.support _
            (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hi))),
          show u i ^ k i = X i ^ k i * phiUnitInv Φ hΦ i ^ k i by simp [u, lagrangeCoord, mul_pow]]
        exact ⟨phiUnitInv Φ hΦ i ^ k i * ∏ j ∈ k.support.erase i, u j ^ k j, by ring⟩
      rcases hdiv with ⟨Q, hQ⟩
      have hzero : coeff a.1 (k.prod fun j c ↦ u j ^ c) = 0 := by
        rw [hQ, X_pow_eq, coeff_monomial_mul, ite_eq_right_iff.mpr]
        intro hle; have := hle i; have hai := ha_le i; simp at this; omega
      exact hk (by rw [hzero, smul_zero])
  rw [mul_assoc F, ← hM_eq, ← subst_lagrangeCoord_subst_implicitTreeSeries Φ hΦ F, coeff_mul,
    Finset.sum_congr rfl fun a ha ↦ by rw [hsupp a ha, Finset.sum_mul], Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Iic n,
      (∑ x ∈ Finset.antidiagonal n,
        coeff k H * coeff x.1 (k.prod fun i c ↦ u i ^ c) * coeff x.2 M) =
        coeff k H * coeff n ((k.prod fun i c ↦ u i ^ c) * M) := fun k _ ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, coeff_mul]
  rw [Finset.sum_congr rfl hinner]
  have hprod_eq : ∀ k : Fin m →₀ ℕ, (k.prod fun i c ↦ u i ^ c) * M =
      (∏ i : Fin m, (u i ^ k i * Φ i ^ (n i + 1))) * (lagrangeCoordJac Φ hΦ).det := fun k ↦ by
    have hkprod : (k.prod fun i c ↦ u i ^ c) = ∏ i : Fin m, u i ^ k i :=
      Finsupp.prod_of_support_subset k (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
    simp only [M, hkprod]; rw [mul_comm (∏ i : Fin m, u i ^ k i), mul_assoc,
      ← Finset.prod_mul_distrib, mul_comm (lagrangeCoordJac Φ hΦ).det]
    exact congrArg (· * (lagrangeCoordJac Φ hΦ).det) (Finset.prod_congr rfl fun i _ ↦ by ring)
  simp only [hprod_eq, u, coeff_ortho Φ hΦ]
  rw [Finset.sum_eq_single n]
  · simp only [↓reduceIte, mul_one]; dsimp only [H, u]
    exact congrArg (fun G ↦ coeff n (G.subst (implicitTreeSeries Φ)))
      (subst_lagrangeCoord_subst_implicitTreeSeries Φ hΦ F)
  · intro k _ hkn; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), mul_zero]
  · intro hn_mem; exact absurd (Finset.mem_Iic.mpr le_rfl) hn_mem

end GoodLagrange

end MvPowerSeries

/-! ### Directed Arborescences, Tree Derivatives, and Arborescent Lagrange Inversion -/

namespace Combinatorics

/-- A directed rooted arborescence on vertex set $\{0, 1, \dots, m\}$ rooted at $0$, represented by
the parent function `parent : Fin m → Fin (m + 1)` assigning each non-root vertex `i.val + 1`
(`i : Fin m`) to its parent `parent i` such that iterating the parent map reaches `0` within `m`
steps. -/
@[ext]
structure DirectedArborescence (m : ℕ) where
  /-- Parent vertex in `{0, 1, ..., m}` of each non-root vertex `i.val + 1`. -/
  parent : Fin m → Fin (m + 1)
  /-- Acyclicity: repeated traversal of `parent` from `i.val + 1` reaches `0` in at most `m`
  steps. -/
  acyclic : ∀ i : Fin m, ∃ k ≤ m,
    (Nat.iterate (fun v : Fin (m + 1) ↦
      if hv : v.val = 0 then 0 else parent ⟨v.val - 1, by omega⟩) k ⟨i.val + 1, by omega⟩) = 0

/-- Decidable equality for `DirectedArborescence m`. -/
instance instDecidableEqDirectedArborescence (m : ℕ) : DecidableEq (DirectedArborescence m) :=
  fun T₁ T₂ ↦ if h : T₁.parent = T₂.parent then isTrue (DirectedArborescence.ext h)
    else isFalse fun h' ↦ h (congrArg DirectedArborescence.parent h')

/-- Fintype instance for `DirectedArborescence m`. -/
instance instFintypeDirectedArborescence (m : ℕ) : Fintype (DirectedArborescence m) :=
  Fintype.ofEquiv
    { p : Fin m → Fin (m + 1) // ∀ i : Fin m, ∃ k ≤ m,
      (Nat.iterate (fun v : Fin (m + 1) ↦
        if hv : v.val = 0 then 0 else p ⟨v.val - 1, by omega⟩) k ⟨i.val + 1, by omega⟩) = 0 }
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun T ↦ ⟨T.parent, T.acyclic⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The canonical directed path arborescence $m \to m - 1 \to \dots \to 1 \to 0$ on
$\{0, 1, \dots, m\}$. -/
def DirectedArborescence.path (m : ℕ) : DirectedArborescence m where
  parent i := ⟨i.val, by omega⟩
  acyclic i := by
    let step : Fin (m + 1) → Fin (m + 1) := fun v ↦
      if hv : v.val = 0 then 0 else ⟨v.val - 1, by omega⟩
    have hiter : ∀ (k : ℕ) (v : Fin (m + 1)), (Nat.iterate step k v).val = v.val - k := fun k ↦ by
      induction k with
      | zero => intro v; simp
      | succ k ih => intro v; rw [Function.iterate_succ_apply, ih]; dsimp only [step]
                     split_ifs with hv <;> simp <;> omega
    refine ⟨i.val + 1, by omega, Fin.ext ?_⟩; rw [hiter]; simp

/-- The parent map of `Combinatorics.DirectedArborescence.path m` sends `i` (`i.val + 1`) to
`⟨i.val, _⟩`. -/
@[simp, grind =]
theorem DirectedArborescence.path_parent (m : ℕ) (i : Fin m) :
    (DirectedArborescence.path m).parent i = ⟨i.val, by omega⟩ := by
  simp [DirectedArborescence.path]

/-- The tree differential operator $\mathcal{D}_T(f_0, f_1, \dots, f_m) :=
\prod_{j=0}^m \Bigl(\prod_{i : \mathrm{parent}(i) = j} \frac{\partial}{\partial X_i}\Bigr) f_j$
associated to a parent map `parent : Fin m → Fin (m + 1)`. -/
@[expose] noncomputable def treeDerivative {R : Type*} [CommRing R] (m : ℕ)
    (parent : Fin m → Fin (m + 1)) (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) R :=
  ∏ j : Fin (m + 1),
    (Finset.univ.filter fun i : Fin m ↦ parent i = j).toList.foldr
      (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j)

/-- Definitional unfolding of `Combinatorics.treeDerivative`. -/
theorem treeDerivative_def {R : Type*} [CommRing R] (m : ℕ)
    (parent : Fin m → Fin (m + 1)) (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    treeDerivative m parent f =
      ∏ j : Fin (m + 1),
        (Finset.univ.filter fun i : Fin m ↦ parent i = j).toList.foldr
          (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j) := rfl

private theorem foldr_pderiv_singleton {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m) (g : MvPowerSeries (Fin m) R) :
    ({x} : Finset (Fin m)).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) g =
      MvPowerSeries.pderiv x g := by simp

private theorem foldr_pderiv_empty {R : Type*} [CommRing R] {m : ℕ}
    (g : MvPowerSeries (Fin m) R) :
    (∅ : Finset (Fin m)).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) g = g := by simp

private theorem iterate_le_of_exists_eq_zero {α : Type*} [Fintype α] [Zero α]
    (step : α → α) (x : α) (hex : ∃ n, Nat.iterate step n x = 0) :
    ∃ k < Fintype.card α, Nat.iterate step k x = 0 := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩; by_contra hge
  have hnotinj : ¬ Set.InjOn (fun r : ℕ ↦ Nat.iterate step r x)
      (Finset.range (Fintype.card α + 1)) := fun hinj ↦ by
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_univ
      ((Finset.range (Fintype.card α + 1)).image (fun r ↦ Nat.iterate step r x))
    rw [Finset.card_range] at hcard; omega
  simp only [Set.InjOn, Finset.coe_range, Set.mem_Iio, not_forall] at hnotinj
  obtain ⟨r₁, hr₁, r₂, hr₂, heq, hne⟩ := hnotinj
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ hr₂ r₁ hr₁ heq.symm (Ne.symm hne) (by omega)
  have hper : ∀ t : ℕ, Nat.iterate step (r₁ + t) x = Nat.iterate step (r₂ + t) x := fun t ↦ by
    rw [Nat.add_comm r₁ t, Function.iterate_add_apply, heq,
      ← Function.iterate_add_apply, Nat.add_comm t r₂]
  have hk_lt := hper (Nat.find hex - r₂)
  rw [Nat.add_sub_cancel' (by omega), Nat.find_spec hex] at hk_lt
  exact Nat.find_min hex (by omega) hk_lt

/-- Evaluation of `Combinatorics.treeDerivative` on the directed path arborescence
$m \to m - 1 \to \dots \to 1 \to 0$. -/
theorem treeDerivative_path {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    treeDerivative m (DirectedArborescence.path m).parent f =
      MvPowerSeries.pderiv ⟨0, hm⟩ (f 0) *
        (∏ k : Fin (m - 1),
          MvPowerSeries.pderiv ⟨k.val + 1, by omega⟩ (f ⟨k.val + 1, by omega⟩)) *
        f ⟨m, Nat.lt_succ_self m⟩ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [treeDerivative_def, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have h0 : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (DirectedArborescence.path (m' + 1)).parent i = Fin.castSucc 0) = {⟨0, hm⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirectedArborescence.path_parent,
      Finset.mem_singleton, Fin.ext_iff]
    rfl
  have hlast : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (DirectedArborescence.path (m' + 1)).parent i = Fin.last (m' + 1)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      DirectedArborescence.path_parent, Fin.ext_iff, Fin.val_last]; omega
  rw [h0, foldr_pderiv_singleton, hlast, foldr_pderiv_empty]; congr 1; congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (DirectedArborescence.path (m' + 1)).parent i = (k.succ).castSucc) =
      {⟨k.val + 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirectedArborescence.path_parent,
      Finset.mem_singleton, Fin.ext_iff]
    rfl
  rw [hk, foldr_pderiv_singleton]; rfl

/-- **Directed Matrix-Tree Theorem (Bender–Richmond / Tutte).** Over any commutative ring $A$, the
determinant of the $m \times m$ grounded outgoing Laplacian $L_{i, j} = \delta_{i, j}
\sum_{k=0}^m w_{i, k} - w_{i, j + 1}$ equals the weight sum over all $0$-rooted directed
arborescences on $\{0, 1, \dots, m\}$. -/
theorem det_directedLaplacian_eq_sum_arborescence {A : Type*} [CommRing A] {m : ℕ}
    (w : Fin m → Fin (m + 1) → A) :
    (Matrix.of fun i j : Fin m ↦
      if i = j then (∑ k : Fin (m + 1), w i k) - w i ⟨i.val + 1, by omega⟩
      else -w i ⟨j.val + 1, by omega⟩).det =
      ∑ T : DirectedArborescence m, ∏ i : Fin m, w i (T.parent i) := by
  classical
  let V := Fin (m + 1); let E := Fin m × Fin (m + 1)
  let G : DirectedMultigraph V E := { src := fun e ↦ ⟨e.1.val + 1, by omega⟩, tgt := fun e ↦ e.2 }
  let wt : E → A := fun e ↦ w e.1 e.2
  let eV : Fin m ≃ {v : V // v ≠ 0} :=
    { toFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
      invFun := fun v ↦ ⟨v.1.val - 1, by have hv := Fin.val_ne_of_ne v.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have hv := Fin.val_ne_of_ne v.2
        simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hv)])) }
  have hmat :
      (Matrix.of fun i j : Fin m ↦
        if i = j then (∑ k : Fin (m + 1), w i k) - w i ⟨i.val + 1, by omega⟩
        else -w i ⟨j.val + 1, by omega⟩) =
      ((G.outLaplacianMatrix wt).submatrix (fun x : {v : V // v ≠ 0} ↦ x.1)
        (fun x : {v : V // v ≠ 0} ↦ x.1)).submatrix eV eV := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, DirectedMultigraph.outLaplacianMatrix_apply]
    have hout : G.outEdges (eV i).1 = Finset.univ.image (fun k : Fin (m + 1) ↦ (i, k)) := by
      ext ⟨a, k⟩
      simp only [DirectedMultigraph.mem_outEdges, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ha ↦ ⟨k, Prod.ext (Fin.ext ?_) rfl⟩, ?_⟩
      · dsimp only [G, eV, Equiv.coe_fn_mk] at ha
        exact (Nat.add_right_cancel (n := a.val) (k := i.val) (m := 1) (congrArg Fin.val ha)).symm
      · rintro ⟨_, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    have hfilt : (G.outEdges (eV i).1).filter (fun e ↦ G.tgt e = (eV j).1) =
        {(i, ⟨j.val + 1, by omega⟩)} := by
      ext ⟨a, k⟩
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, Finset.mem_singleton]
      refine ⟨fun ⟨ha, hk⟩ ↦ ?_, fun h ↦ ?_⟩
      · dsimp only [G, eV, Equiv.coe_fn_mk] at ha hk
        exact Prod.ext
          (Fin.ext (Nat.add_right_cancel (n := a.val) (k := i.val) (m := 1) (congrArg Fin.val ha)))
          (Fin.ext (congrArg Fin.val hk))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, rfl⟩
    rw [hfilt, Finset.sum_singleton, hout, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    by_cases hij : i = j
    · subst hij; simp [eV, wt]
    · simp [hij, show (eV i).1 ≠ (eV j).1 from fun h ↦ hij (eV.injective (Subtype.ext h)), wt]
  rw [hmat, Matrix.det_submatrix_equiv_self eV,
    G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum wt 0,
    DirectedMultigraph.arborescenceWeightSum_def]
  have hsum_choice : (∑ T ∈ Finset.univ.filter (G.IsInArborescence 0), ∏ e ∈ T, wt e) =
      ∑ φ : { φ : {v : V // v ≠ 0} → E // G.IsAcyclicChoice 0 φ },
        ∏ v : {v : V // v ≠ 0}, wt (φ.1 v) := by
    symm; refine Finset.sum_bij (fun φ _ ↦ ((G.inArborescenceEquivAcyclicChoice 0).symm φ).1)
      (fun φ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((G.inArborescenceEquivAcyclicChoice 0).symm φ).2⟩)
      (fun _ _ _ _ h ↦ (G.inArborescenceEquivAcyclicChoice 0).symm.injective (Subtype.ext h))
      (fun T hT ↦ ⟨(G.inArborescenceEquivAcyclicChoice 0) ⟨T, (Finset.mem_filter.mp hT).2⟩,
        Finset.mem_univ _,
        congrArg Subtype.val ((G.inArborescenceEquivAcyclicChoice 0).symm_apply_apply _)⟩)
      (fun φ _ ↦ ?_)
    rw [G.inArborescenceEquivAcyclicChoice_symm_coe]
    exact (Finset.prod_image fun v₁ _ v₂ _ h ↦
      Subtype.ext ((φ.2.1 v₁).symm.trans ((congrArg G.src h).trans (φ.2.1 v₂)))).symm
  rw [hsum_choice]
  let stepOf : (Fin m → Fin (m + 1)) → V → V := fun p u ↦
    if hv : u.val = 0 then 0 else p ⟨u.val - 1, by omega⟩
  let eChoice : DirectedArborescence m ≃
      { φ : {v : V // v ≠ 0} → E // G.IsAcyclicChoice 0 φ } :=
    { toFun := fun T ↦ ⟨fun v ↦ (eV.symm v, T.parent (eV.symm v)),
        ⟨fun v ↦ by
          have hv : v.1.val ≠ 0 := Fin.val_ne_of_ne v.2
          refine Fin.ext ?_; simp only [G, eV, Equiv.coe_fn_symm_mk]; omega, fun v ↦ by
          obtain ⟨k, _, hk⟩ := T.acyclic (eV.symm v)
          have hreach : ∀ (n : ℕ) (x : V), Relation.ReflTransGen
              (fun a b ↦ ∃ hv : a ≠ 0, G.tgt (eV.symm ⟨a, hv⟩, T.parent (eV.symm ⟨a, hv⟩)) = b)
              x (Nat.iterate (stepOf T.parent) n x) := fun n ↦ by
            induction n with
            | zero => intro x; exact Relation.ReflTransGen.refl
            | succ n ih =>
              intro x; rw [Function.iterate_succ_apply']
              rcases eq_or_ne (Nat.iterate (stepOf T.parent) n x) 0 with hxn | hxn
              · have h := ih x
                rw [hxn, show stepOf T.parent 0 = 0 by simp [stepOf]]; rwa [hxn] at h
              · refine (ih x).tail ⟨hxn, ?_⟩
                dsimp only [stepOf]; split_ifs with hv
                · exact absurd (Fin.ext hv) hxn
                · simp only [G, eV, Equiv.coe_fn_symm_mk]
          have hk' : Nat.iterate (stepOf T.parent) k v.1 = 0 := by
            convert hk using 2; exact (congrArg Subtype.val (eV.apply_symm_apply v)).symm
          have hr := hreach k v.1; rw [hk'] at hr; exact hr⟩⟩
      invFun := fun φ ↦
        { parent := fun i ↦ (φ.1 (eV i)).2
          acyclic := fun i ↦ by
            have hex : ∃ n : ℕ, Nat.iterate (stepOf fun j ↦ (φ.1 (eV j)).2) n (eV i).1 = 0 := by
              suffices ∀ y : V, Relation.ReflTransGen
                  (fun a b ↦ ∃ hv : a ≠ 0, G.tgt (φ.1 ⟨a, hv⟩) = b) y 0 →
                  ∃ n : ℕ, Nat.iterate (stepOf fun j ↦ (φ.1 (eV j)).2) n y = 0 from
                this (eV i).1 (φ.2.2 (eV i))
              intro y hy; induction hy using Relation.ReflTransGen.head_induction_on with
              | refl => exact ⟨0, rfl⟩
              | @head a b hab _ ih =>
                obtain ⟨ha, hb⟩ := hab; obtain ⟨n, hn⟩ := ih
                have ha0 : a.val ≠ 0 := Fin.val_ne_of_ne ha
                have heq : eV ⟨a.val - 1, by omega⟩ = ⟨a, ha⟩ :=
                  Subtype.ext (Fin.ext (by simp [eV]; omega))
                refine ⟨n + 1, ?_⟩; rw [Function.iterate_succ_apply]
                have hstep : (stepOf fun j ↦ (φ.1 (eV j)).2) a = G.tgt (φ.1 ⟨a, ha⟩) := by
                  dsimp only [stepOf]; simp only [ha0, ↓reduceDIte, heq]; rfl
                rw [hstep, hb]; exact hn
            obtain ⟨k, hk_lt, hk0⟩ := iterate_le_of_exists_eq_zero _ (eV i).1 hex
            simp only [Fintype.card_fin, V] at hk_lt; exact ⟨k, by omega, hk0⟩ }
      left_inv := fun _ ↦ DirectedArborescence.ext (funext fun _ ↦ by simp [eV])
      right_inv := fun φ ↦ Subtype.ext (funext fun v ↦ by
        have hsrc : (φ.1 v).1 = eV.symm v := by
          have := congrArg Fin.val (φ.2.1 v); simp only [G, eV] at this ⊢; ext; simp; omega
        dsimp only; rw [eV.apply_symm_apply v, ← hsrc]) }
  symm; refine Fintype.sum_equiv eChoice _ _ fun T ↦ ?_
  refine Fintype.prod_equiv eV _ _ fun i ↦ ?_
  dsimp [eChoice, wt]; rw [eV.symm_apply_apply]

/-- The number of rooted directed arborescences on $\{0, 1, 2\}$ rooted at $0$ is $3$ (the star
with both children attached to $0$, and the two paths $2 \to 1 \to 0$ and $1 \to 2 \to 0$). -/
theorem card_directedArborescence_two : Fintype.card (DirectedArborescence 2) = 3 := by decide

end Combinatorics

/-! ### Arborescent Multivariate Lagrange Inversion and Concrete Witnesses -/

namespace MvPowerSeries

variable {R : Type*} [CommRing R] {m : ℕ}

section ArborescentLagrange

private noncomputable def xPderivFold (s : Finset (Fin m)) (g : MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) R :=
  s.toList.foldr (fun i acc ↦ X i * pderiv i acc) g

private theorem xPderiv_comm (i j : Fin m) (g : MvPowerSeries (Fin m) R) :
    X i * pderiv i (X j * pderiv j g) = X j * pderiv j (X i * pderiv i g) := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    pderiv_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [pderiv_X_of_ne (Ne.symm hij), pderiv_X_of_ne hij]; ring

private theorem foldr_toList_insert {α : Type*} (f : Fin m → α → α)
    (hcomm : ∀ i j x, f i (f j x) = f j (f i x)) {x : Fin m} {s : Finset (Fin m)} (hx : x ∉ s)
    (g : α) : (insert x s).toList.foldr f g = f x (s.toList.foldr f g) := by
  have hfold : ∀ {l₁ l₂ : List (Fin m)}, l₁.Perm l₂ → l₁.foldr f g = l₂.foldr f g := fun hp ↦ by
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons, ih]
    | swap a b _ => simp only [List.foldr_cons]; exact hcomm b a _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [hfold (Finset.toList_insert hx), List.foldr_cons]

private theorem xPderivFold_empty (g : MvPowerSeries (Fin m) R) :
    xPderivFold (∅ : Finset (Fin m)) g = g := by simp [xPderivFold]

private theorem xPderivFold_insert {x : Fin m} {s : Finset (Fin m)} (hx : x ∉ s)
    (g : MvPowerSeries (Fin m) R) :
    xPderivFold (insert x s) g = X x * pderiv x (xPderivFold s g) :=
  foldr_toList_insert _ xPderiv_comm hx g

private theorem xPderivFold_xPderiv_comm (s : Finset (Fin m)) (x : Fin m)
    (g : MvPowerSeries (Fin m) R) :
    xPderivFold s (X x * pderiv x g) = X x * pderiv x (xPderivFold s g) := by
  classical
  induction s using Finset.induction with
  | empty => simp [xPderivFold_empty]
  | @insert y s hy ih => rw [xPderivFold_insert hy, xPderivFold_insert hy, ih, xPderiv_comm]

private noncomputable def pderivFold (s : Finset (Fin m)) (g : MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) R :=
  s.toList.foldr (fun i acc ↦ pderiv i acc) g

private theorem pderivFold_empty (g : MvPowerSeries (Fin m) R) :
    pderivFold (∅ : Finset (Fin m)) g = g := by simp [pderivFold]

private theorem pderivFold_insert {x : Fin m} {s : Finset (Fin m)} (hx : x ∉ s)
    (g : MvPowerSeries (Fin m) R) :
    pderivFold (insert x s) g = pderiv x (pderivFold s g) :=
  foldr_toList_insert _ pderiv_comm hx g

private theorem xPderivFold_eq_prod_X_mul_pderivFold (s : Finset (Fin m))
    (g : MvPowerSeries (Fin m) R) :
    xPderivFold s g = (∏ i ∈ s, X i) * pderivFold s g := by
  classical
  induction s using Finset.induction with
  | empty => simp [xPderivFold_empty, pderivFold_empty]
  | @insert x s hx ih =>
    rw [xPderivFold_insert hx, Finset.prod_insert hx, pderivFold_insert hx, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hzero : pderiv x (∏ i ∈ s, X i) = (0 : MvPowerSeries (Fin m) R) := by
      clear ih
      induction s using Finset.induction with
      | empty => simp
      | @insert y s hy ihs =>
        rw [Finset.prod_insert hy, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          pderiv_X_of_ne (fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h.symm))),
          ihs (fun h ↦ hx (Finset.mem_insert_of_mem h))]; simp
    rw [hzero]; simp; ring

private theorem coeff_X_mul_pderiv_eq_mul_coeff (B : MvPowerSeries (Fin m) R)
    (n : Fin m →₀ ℕ) (i : Fin m) :
    coeff n (X i * pderiv i B) = (n i : R) * coeff n B := by
  rw [coeff_X_mul]; split_ifs with hi
  · simp [hi]
  · rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)),
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), Nat.cast_one, sub_add_cancel, mul_comm]

private theorem coeff_xPderivFold (s : Finset (Fin m)) (g : MvPowerSeries (Fin m) R)
    (β : Fin m →₀ ℕ) :
    coeff β (xPderivFold s g) = (∏ i ∈ s, (β i : R)) * coeff β g := by
  classical
  induction s using Finset.induction with
  | empty => simp [xPderivFold_empty]
  | @insert x s hx ih =>
    rw [xPderivFold_insert hx, Finset.prod_insert hx, coeff_X_mul_pderiv_eq_mul_coeff, ih,
      mul_assoc]

private theorem coeff_finset_prod_fin (r : ℕ) (f : Fin r → MvPowerSeries (Fin m) R)
    (n : Fin m →₀ ℕ) :
    coeff n (∏ k : Fin r, f k) =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Iic n).filter
          (fun α : Fin r → (Fin m →₀ ℕ) ↦ ∑ k : Fin r, α k = n),
        ∏ k : Fin r, coeff (α k) (f k) := by
  classical
  induction r generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_one]
    by_cases hn : n = 0
    · subst hn; rw [Finset.sum_eq_single (fun i : Fin 0 ↦ i.elim0)]
      · simp
      · intro α _ hα; exact absurd (funext fun i ↦ i.elim0) hα
      · intro hm; exact absurd (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ i.elim0, by simp⟩) hm
    · simp only [hn, ↓reduceIte]; refine (Finset.sum_eq_zero fun α hα ↦ ?_).symm
      rw [Finset.mem_filter] at hα
      exact absurd (hα.2.symm.trans (Finset.sum_empty : (∑ k : Fin 0, α k) = 0)) hn
  | succ r ih =>
    rw [Fin.prod_univ_succ, coeff_mul]; simp_rw [ih, Finset.mul_sum]
    rw [(Finset.sum_sigma _ _ fun p : Σ _ : (Fin m →₀ ℕ) × (Fin m →₀ ℕ), Fin r → (Fin m →₀ ℕ) ↦
      coeff p.1.1 (f 0) * ∏ k : Fin r, coeff (p.2 k) (f k.succ)).symm]
    refine Finset.sum_bij (fun x _ ↦ Fin.cons x.1.1 x.2) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun x _ ↦ by rw [Fin.prod_univ_succ]; rfl)
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_Iic] at hx ⊢
      refine ⟨Fin.cases (fun i ↦ ?_) (fun j i ↦ ?_),
        by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp [hx.2.2, hx.1]⟩
      · simp only [Fin.cons_zero]
        have h := congrFun (congrArg DFunLike.coe hx.1) i; simp at h; omega
      · simp only [Fin.cons_succ]
        have h1 := hx.2.1 j i; have h2 := congrFun (congrArg DFunLike.coe hx.1) i
        simp at h1 h2; omega
    · have h0 : x₁.1.1 = x₂.1.1 := by simpa using congrFun heq 0
      have hs : x₁.2 = x₂.2 := funext fun j ↦ by simpa using congrFun heq j.succ
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hx₁ hx₂
      exact Sigma.ext (Prod.ext h0 (by rw [← hx₁.2.2, ← hx₂.2.2, hs])) (heq_of_eq hs)
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hα
      refine ⟨⟨(α 0, ∑ k : Fin r, α k.succ), fun k ↦ α k.succ⟩, ?_,
        funext (Fin.cases rfl fun _ ↦ rfl)⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_Iic]
      exact ⟨by simpa [Fin.sum_univ_succ] using hα.2,
        ⟨fun k ↦ Finset.single_le_sum (f := fun k : Fin r ↦ α k.succ)
          (fun _ _ ↦ zero_le) (Finset.mem_univ k), trivial⟩⟩

private theorem coeff_arborescentDet_eq_sum_arborescence
    (n : Fin m →₀ ℕ) (g : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    coeff n (g 0 * (Matrix.of fun i j : Fin m ↦
      (if i = j then C ((n i : ℕ) : R) * g i.succ else 0) - X i * pderiv j (g i.succ)).det) =
      coeff n ((∏ i : Fin m, X i) *
        ∑ T : Combinatorics.DirectedArborescence m, Combinatorics.treeDerivative m T.parent g) := by
  classical
  let S_n := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Iic n).filter
    (fun α : Fin (m + 1) → (Fin m →₀ ℕ) ↦ ∑ k : Fin (m + 1), α k = n)
  let M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) := Matrix.of fun i j : Fin m ↦
    (if i = j then C ((n i : ℕ) : R) * g i.succ else 0) - X i * pderiv j (g i.succ)
  have htree_prod : ∀ T : Combinatorics.DirectedArborescence m,
      (∏ i : Fin m, X i) * Combinatorics.treeDerivative m T.parent g =
        ∏ j : Fin (m + 1),
          xPderivFold (Finset.univ.filter fun i : Fin m ↦ T.parent i = j) (g j) := fun T ↦ by
    simp_rw [xPderivFold_eq_prod_X_mul_pderivFold, Finset.prod_mul_distrib]
    rw [Combinatorics.treeDerivative_def,
      Finset.prod_fiberwise_of_maps_to (g := T.parent) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]; rfl
  have hrhs : coeff n ((∏ i : Fin m, X i) *
      ∑ T : Combinatorics.DirectedArborescence m, Combinatorics.treeDerivative m T.parent g) =
      ∑ T : Combinatorics.DirectedArborescence m, ∑ α ∈ S_n,
        (∏ k : Fin (m + 1), coeff (α k) (g k)) * ∏ i : Fin m, (α (T.parent i) i : R) := by
    rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [htree_prod T, coeff_finset_prod_fin]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [coeff_xPderivFold, Finset.prod_mul_distrib]
    rw [mul_comm (∏ k : Fin (m + 1), coeff (α k) (g k))]; congr 1
    have hfib : (∏ j : Fin (m + 1),
        ∏ i ∈ Finset.univ.filter fun i : Fin m ↦ T.parent i = j, (α j i : R)) =
        ∏ j : Fin (m + 1),
          ∏ i ∈ Finset.univ.filter fun i : Fin m ↦ T.parent i = j, (α (T.parent i) i : R) :=
      Finset.prod_congr rfl fun j _ ↦
        Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hfib]
    exact Finset.prod_fiberwise_of_maps_to (g := T.parent) (t := Finset.univ)
      (f := fun i : Fin m ↦ (α (T.parent i) i : R)) (fun _ _ ↦ Finset.mem_univ _)
  have hlhs_perm : ∀ σ : Equiv.Perm (Fin m),
      coeff n (g 0 * ∏ i : Fin m, M i (σ i)) =
        ∑ α ∈ S_n, (∏ k : Fin (m + 1), coeff (α k) (g k)) *
          ∏ i : Fin m, ((if i = σ i then (n i : R) else 0) - (α i.succ (σ i) : R)) := fun σ ↦ by
    let Fσ : Fin (m + 1) → MvPowerSeries (Fin m) R := Fin.cons (g 0) (fun i ↦ M i (σ i))
    have hprodF : g 0 * ∏ i : Fin m, M i (σ i) = ∏ k : Fin (m + 1), Fσ k := by
      rw [Fin.prod_univ_succ]; rfl
    rw [hprodF, coeff_finset_prod_fin]
    let GoodB (β : Fin (m + 1) → (Fin m →₀ ℕ)) : Prop := ∀ i : Fin m, i ≠ σ i → β i.succ i ≠ 0
    let GoodA (α : Fin (m + 1) → (Fin m →₀ ℕ)) : Prop := ∀ i : Fin m, i ≠ σ i → α i.succ (σ i) ≠ 0
    rw [← Finset.sum_filter_add_sum_filter_not S_n GoodB,
      ← Finset.sum_filter_add_sum_filter_not S_n GoodA]
    have hB0 : ∑ β ∈ S_n.filter (fun β ↦ ¬ GoodB β), ∏ k : Fin (m + 1), coeff (β k) (Fσ k) = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      simp only [Finset.mem_filter, GoodB, not_forall] at hβ; obtain ⟨i, hi, hbi⟩ := hβ.2
      refine Finset.prod_eq_zero (Finset.mem_univ i.succ) ?_; simp [Fσ, M, hi, coeff_X_mul, hbi]
    have hA0 : ∑ α ∈ S_n.filter (fun α ↦ ¬ GoodA α),
        (∏ k : Fin (m + 1), coeff (α k) (g k)) *
          ∏ i : Fin m, ((if i = σ i then (n i : R) else 0) - (α i.succ (σ i) : R)) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      simp only [Finset.mem_filter, GoodA, not_forall] at hα; obtain ⟨i, hi, hai⟩ := hα.2
      push Not at hai; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hai]), mul_zero]
    rw [hB0, hA0, add_zero, add_zero]
    let shift (β : Fin (m + 1) → (Fin m →₀ ℕ)) : Fin (m + 1) → (Fin m →₀ ℕ) :=
      Fin.cons (β 0) (fun i ↦ if i = σ i then β i.succ
        else β i.succ - Finsupp.single i 1 + Finsupp.single (σ i) 1)
    let unshift (α : Fin (m + 1) → (Fin m →₀ ℕ)) : Fin (m + 1) → (Fin m →₀ ℕ) :=
      Fin.cons (α 0) (fun i ↦ if i = σ i then α i.succ
        else α i.succ + Finsupp.single i 1 - Finsupp.single (σ i) 1)
    have hrel : ∀ β : Fin (m + 1) → (Fin m →₀ ℕ), GoodB β → ∀ i : Fin m,
        shift β i.succ + Finsupp.single i 1 = β i.succ + Finsupp.single (σ i) 1 := fun β hB i ↦ by
      dsimp only [shift]; rw [Fin.cons_succ]; split_ifs with hi
      · rw [← hi]
      · rw [add_right_comm, tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hB i hi)))]
    refine Finset.sum_bij (fun β _ ↦ shift β) (fun β hβ ↦ ?_) (fun β₁ hβ₁ β₂ hβ₂ heq ↦ ?_)
      (fun α hα ↦ ?_) (fun β hβ ↦ ?_)
    · simp only [Finset.mem_filter, S_n, Fintype.mem_piFinset, Finset.mem_Iic] at hβ ⊢
      have hsum_eq : ∑ k : Fin (m + 1), shift β k = n := by
        have h1 : (∑ k : Fin (m + 1), shift β k) + ∑ i : Fin m, Finsupp.single i 1 =
            (∑ k : Fin (m + 1), β k) + ∑ i : Fin m, Finsupp.single (σ i) 1 := by
          simp only [Fin.sum_univ_succ, shift, Fin.cons_zero, add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hrel β hβ.2 i
        rwa [Equiv.sum_comp σ (fun i : Fin m ↦ Finsupp.single i 1), add_left_inj, hβ.1.2] at h1
      refine ⟨⟨fun k ↦ hsum_eq ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k),
        hsum_eq⟩, fun i hi ↦ ?_⟩; simp [shift, hi]
    · simp only [Finset.mem_filter] at hβ₁ hβ₂
      refine funext (Fin.cases (congrFun heq 0) fun i ↦ ?_)
      have h1 := hrel β₁ hβ₁.2 i; have h2 := hrel β₂ hβ₂.2 i
      rw [congrFun heq i.succ, h2] at h1; exact (add_right_cancel h1).symm
    · simp only [Finset.mem_filter, S_n, Fintype.mem_piFinset, Finset.mem_Iic] at hα ⊢
      have hrelA : ∀ i : Fin m,
          unshift α i.succ + Finsupp.single (σ i) 1 = α i.succ + Finsupp.single i 1 := fun i ↦ by
        dsimp only [unshift]; rw [Fin.cons_succ]; split_ifs with hi
        · rw [← hi]
        · exact tsub_add_cancel_of_le (le_add_of_le_of_nonneg
            (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hα.2 i hi))) zero_le)
      have hsum_eq : ∑ k : Fin (m + 1), unshift α k = n := by
        have h1 : (∑ k : Fin (m + 1), unshift α k) + ∑ i : Fin m, Finsupp.single (σ i) 1 =
            (∑ k : Fin (m + 1), α k) + ∑ i : Fin m, Finsupp.single i 1 := by
          simp only [Fin.sum_univ_succ, unshift, Fin.cons_zero, add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hrelA i
        rwa [Equiv.sum_comp σ (fun i : Fin m ↦ Finsupp.single i 1), add_left_inj, hα.1.2] at h1
      have hgood : GoodB (unshift α) := fun i hi ↦ by
        simp only [unshift, Fin.cons_succ, hi, ↓reduceIte, Finsupp.coe_tsub, Finsupp.coe_add,
          Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi]; omega
      exact ⟨unshift α, ⟨⟨fun k ↦ hsum_eq ▸ Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ k), hsum_eq⟩, hgood⟩, funext (Fin.cases rfl fun i ↦
          add_right_cancel ((hrel (unshift α) hgood i).trans (hrelA i)))⟩
    · simp only [Finset.mem_filter] at hβ
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (coeff (β 0) (g 0) * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      simp only [Fσ, M, shift, Matrix.of_apply, Fin.cons_succ]
      by_cases hi : i = σ i
      · rw [← hi]; simp only [↓reduceIte, map_sub, coeff_C_mul, coeff_X_mul_pderiv_eq_mul_coeff]
        ring
      · simp only [hi, ↓reduceIte, zero_sub, map_neg, coeff_X_mul, hβ.2 i hi, coeff_pderiv,
          Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hi), tsub_zero, Nat.cast_add, Nat.cast_one]
        ring
  change coeff n (g 0 * M.det) = _
  rw [← Matrix.det_transpose M, Matrix.det_apply, Finset.mul_sum, map_sum]
  have hlhs_sum : (∑ σ : Equiv.Perm (Fin m),
      coeff n (g 0 * ((Equiv.Perm.sign σ) • ∏ i : Fin m, M.transpose (σ i) i))) =
      ∑ σ : Equiv.Perm (Fin m), ∑ α ∈ S_n,
        (Equiv.Perm.sign σ : R) * ((∏ k : Fin (m + 1), coeff (α k) (g k)) *
          ∏ i : Fin m, ((if i = σ i then (n i : R) else 0) - (α i.succ (σ i) : R))) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, mul_smul_comm (Equiv.Perm.sign σ : ℤ) (g 0),
        ← Int.cast_smul_eq_zsmul R (Equiv.Perm.sign σ : ℤ), smul_eq_C_mul, coeff_C_mul,
        show (∏ i : Fin m, M.transpose (σ i) i) = ∏ i : Fin m, M i (σ i) from rfl,
        hlhs_perm, Finset.mul_sum]
  rw [hlhs_sum, Finset.sum_comm (s := Finset.univ) (t := S_n), hrhs,
    Finset.sum_comm (s := Finset.univ) (t := S_n)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [S_n, Finset.mem_filter] at hα
  have hlap := Combinatorics.det_directedLaplacian_eq_sum_arborescence
    (fun (i : Fin m) (k : Fin (m + 1)) ↦ (α k i : R))
  have hrow_sum : ∀ i : Fin m, (∑ k : Fin (m + 1), (α k i : R)) = (n i : R) := fun i ↦ by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (by simpa using congrFun (congrArg DFunLike.coe hα.2) i)
  have hN_eq : (Matrix.of fun i j : Fin m ↦
      (if i = j then (n i : R) else 0) - (α i.succ j : R)) =
      (Matrix.of fun i j : Fin m ↦
        if i = j then (∑ k : Fin (m + 1), (α k i : R)) - (α ⟨i.val + 1, by omega⟩ i : R)
        else -(α ⟨j.val + 1, by omega⟩ i : R)).transpose := by
    refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.of_apply, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hrow_sum i]; rfl
    · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte, zero_sub]; rfl
  rw [← Finset.mul_sum, ← hlap, ← Matrix.det_transpose, ← hN_eq,
    ← Matrix.det_transpose (Matrix.of _), Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]; exact mul_left_comm _ _ _

end ArborescentLagrange

/-- **Arborescent Multivariate Lagrange Inversion Theorem (Bender–Richmond 1998;
Bousquet–Chauve–Labelle–Leroux 2003).** Over any commutative $\mathbb{Q}$-algebra $R$, if
$\Phi = (\Phi_0, \dots, \Phi_{m-1})$ has unit constant terms and $n \in \mathbb{N}^m$ has
$n_i \ge 1$ for every $i$, then
$$\Bigl(\prod_{i=0}^{m-1} n_i\Bigr) [X^n] F(T_\Phi(X)) =
[X^{n - \mathbf{1}}] \sum_{T}
  \mathcal{D}_T\bigl(F, \Phi_0^{n_0}, \dots, \Phi_{m-1}^{n_{m-1}}\bigr),$$
where the sum ranges over all $0$-rooted directed arborescences $T$ on $\{0, 1, \dots, m\}$. -/
theorem mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence
    [Algebra ℚ R] (Φ : Fin m → MvPowerSeries (Fin m) R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries (Fin m) R) (n : Fin m →₀ ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    (∏ i : Fin m, (n i : R)) * coeff n (F.subst (implicitTreeSeries Φ)) =
      coeff (n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (∑ T : Combinatorics.DirectedArborescence m,
          Combinatorics.treeDerivative m T.parent (Fin.cons F (fun i ↦ Φ i ^ (n i)))) := by
  classical
  let g : Fin (m + 1) → MvPowerSeries (Fin m) R := Fin.cons F (fun i ↦ Φ i ^ (n i))
  let M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) := Matrix.of fun i j : Fin m ↦
    (if i = j then C ((n i : ℕ) : R) * g i.succ else 0) - X i * pderiv j (g i.succ)
  have hmat_eq : (∏ i : Fin m, Φ i ^ (n i)) * (∏ i : Fin m, C ((n i : ℕ) : R)) *
      (goodLagrangeJacobian Φ hΦ).det = M.det := by
    rw [← Matrix.det_diagonal, ← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_mul]
    congr 1; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_assoc]
    change (((Matrix.diagonal (fun i ↦ Φ i ^ (n i)) *
      (Matrix.diagonal (fun i ↦ C ((n i : ℕ) : R)) * goodLagrangeJacobian Φ hΦ)) :
        Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R)) i j) = _
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul]; dsimp only [M, Matrix.of_apply]
    rw [goodLagrangeJacobian_apply, show g i.succ = Φ i ^ (n i) from rfl, pderiv_pow, map_natCast]
    have hpow : ∀ l : Fin m, Φ i ^ (n i) * (phiUnitInv Φ hΦ i * pderiv l (Φ i)) =
        Φ i ^ (n i - 1) * pderiv l (Φ i) := fun l ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hn i))
      rw [hd, Nat.succ_sub_one, pow_succ', mul_comm (Φ i) (Φ i ^ d),
        mul_assoc (Φ i ^ d), ← mul_assoc (Φ i), self_mul_phiUnitInv, one_mul]
    have hoff : Φ i ^ (n i) * ((n i : MvPowerSeries (Fin m) R) *
        (X i * phiUnitInv Φ hΦ i * pderiv j (Φ i))) =
        X i * ((n i : MvPowerSeries (Fin m) R) * Φ i ^ (n i - 1) * pderiv j (Φ i)) := by
      calc _ = X i * ((n i : MvPowerSeries (Fin m) R) *
              (Φ i ^ (n i) * (phiUnitInv Φ hΦ i * pderiv j (Φ i)))) := by ring
        _ = _ := by rw [hpow]; ring
    change Φ i ^ (n i) * ((n i : MvPowerSeries (Fin m) R) *
      ((if i = j then 1 else 0) - X i * phiUnitInv Φ hΦ i * pderiv j (Φ i))) = _
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_sub, ← hoff]; ring
    · simp only [hij, ↓reduceIte, mul_sub, mul_zero, ← hoff]
  rw [coeff_subst_implicitTreeSeries Φ hΦ F n, ← coeff_C_mul,
    show C (∏ i : Fin m, (n i : R)) *
        (F * (goodLagrangeJacobian Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i)) = g 0 * M.det by
      rw [map_prod, ← hmat_eq]; change _ = F * _; ring,
    coeff_arborescentDet_eq_sum_arborescence n g]
  have hn_eq : n = (n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) +
      ∑ i ∈ Finset.univ, Finsupp.single i 1 := Finsupp.ext fun i ↦ by
    have hi := hn i; simp [Finsupp.single_apply]; omega
  rw [congrArg (fun α ↦ coeff α ((∏ i : Fin m, X i) *
      ∑ T : Combinatorics.DirectedArborescence m, Combinatorics.treeDerivative m T.parent g)) hn_eq,
    coeff_prod_X_mul (s := Finset.univ)]

/-- **One-variable specialization ($m = 1$) of multivariate Lagrange inversion.** Over any
commutative $\mathbb{Q}$-algebra $R$, for $\Phi_0 \in R\llbracket X_0 \rrbracket$ with unit
constant coefficient and $k \in \mathbb{N}$,
$$(k + 1) [X_0^{k+1}] F(T_{\Phi_0}(X_0)) = [X_0^k]\Bigl(\frac{\partial F}{\partial X_0}
\Phi_0(X_0)^{k+1}\Bigr).$$ -/
theorem coeff_subst_implicitTreeSeries_finOne
    [Algebra ℚ R] (Φ : Fin 1 → MvPowerSeries (Fin 1) R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries (Fin 1) R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * coeff (Finsupp.single 0 (k + 1)) (F.subst (implicitTreeSeries Φ)) =
      coeff (Finsupp.single 0 k) (pderiv 0 F * Φ 0 ^ (k + 1)) := by
  let n : Fin 1 →₀ ℕ := Finsupp.single 0 (k + 1)
  have h := mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence Φ hΦ F n
    (fun i ↦ by fin_cases i; simp [n])
  have hsub : n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) = Finsupp.single 0 k :=
    Finsupp.ext fun i ↦ by fin_cases i; simp [n]
  rw [show (∏ i : Fin 1, (n i : R)) = ((k + 1 : ℕ) : R) by simp [n], hsub,
    Finset.sum_eq_single (Combinatorics.DirectedArborescence.path 1)] at h
  · have hpath := Combinatorics.treeDerivative_path (m := 1) Nat.one_pos
      (Fin.cons F (fun i ↦ Φ i ^ (n i)))
    simp only [Fin.cons_zero, show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = Fin.succ 0 by rfl,
      Fin.cons_succ] at hpath
    rw [hpath] at h; simpa [n] using h
  · intro T _ hT; exfalso; apply hT
    refine Combinatorics.DirectedArborescence.ext (funext fun i ↦ ?_); fin_cases i
    obtain ⟨r, hr, h0⟩ := T.acyclic 0
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp at h0; simpa using h0
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- **Two-variable arborescent Lagrange inversion ($m = 2$).** Over any commutative
$\mathbb{Q}$-algebra $R$, for $\Phi_0, \Phi_1 \in R\llbracket X_0, X_1 \rrbracket$ with unit
constant terms and $n_0, n_1 \ge 1$,
$$n_0 n_1 [X_0^{n_0} X_1^{n_1}] F(T_\Phi) = [X_0^{n_0 - 1} X_1^{n_1 - 1}] \Bigl(
\frac{\partial^2 F}{\partial X_0 \partial X_1} \Phi_0^{n_0} \Phi_1^{n_1} +
\frac{\partial F}{\partial X_0} \frac{\partial(\Phi_0^{n_0})}{\partial X_1} \Phi_1^{n_1} +
\frac{\partial F}{\partial X_1} \Phi_0^{n_0} \frac{\partial(\Phi_1^{n_1})}{\partial X_0}\Bigr).$$
-/
theorem mul_coeff_subst_implicitTreeSeries_finTwo
    [Algebra ℚ R] (Φ : Fin 2 → MvPowerSeries (Fin 2) R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries (Fin 2) R) (n : Fin 2 →₀ ℕ) (hn : ∀ i : Fin 2, 1 ≤ n i) :
    (n 0 : R) * (n 1 : R) * coeff n (F.subst (implicitTreeSeries Φ)) =
      coeff (n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (pderiv 0 (pderiv 1 F) * Φ 0 ^ (n 0) * Φ 1 ^ (n 1) +
          pderiv 0 F * pderiv 1 (Φ 0 ^ (n 0)) * Φ 1 ^ (n 1) +
          pderiv 1 F * Φ 0 ^ (n 0) * pderiv 0 (Φ 1 ^ (n 1))) := by
  have h := mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence Φ hΦ F n hn
  rw [Fin.prod_univ_two] at h; rw [h]; congr 1
  let T_star : Combinatorics.DirectedArborescence 2 :=
    { parent := ![0, 0], acyclic := fun i ↦ ⟨1, by omega, by fin_cases i <;> decide⟩ }
  let T_path : Combinatorics.DirectedArborescence 2 := Combinatorics.DirectedArborescence.path 2
  let T_rev : Combinatorics.DirectedArborescence 2 :=
    { parent := ![2, 0], acyclic := fun i ↦ ⟨2, by omega, by fin_cases i <;> decide⟩ }
  have hall : (Finset.univ : Finset (Combinatorics.DirectedArborescence 2)) =
      {T_star, T_path, T_rev} := by decide
  rw [hall, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  let g : Fin 3 → MvPowerSeries (Fin 2) R := Fin.cons F (fun i ↦ Φ i ^ (n i))
  have hT_star : Combinatorics.treeDerivative 2 T_star.parent g =
      pderiv 0 (pderiv 1 F) * Φ 0 ^ (n 0) * Φ 1 ^ (n 1) := by
    rw [Combinatorics.treeDerivative_def, Fin.prod_univ_three,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_star.parent i = 0) = {0, 1} by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_star.parent i = 1) = ∅ by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_star.parent i = 2) = ∅ by decide]
    change pderivFold (insert (0 : Fin 2) (insert (1 : Fin 2) ∅)) (g 0) * pderivFold ∅ (g 1) *
      pderivFold ∅ (g 2) = _
    rw [pderivFold_insert (by decide), pderivFold_insert (by decide), pderivFold_empty,
      pderivFold_empty, pderivFold_empty]; rfl
  have hT_path : Combinatorics.treeDerivative 2 T_path.parent g =
      pderiv 0 F * pderiv 1 (Φ 0 ^ (n 0)) * Φ 1 ^ (n 1) := by
    rw [Combinatorics.treeDerivative_path (m := 2) (by omega) g, Fin.prod_univ_one]; rfl
  have hT_rev : Combinatorics.treeDerivative 2 T_rev.parent g = pderiv 1 F * Φ 0 ^ (n 0) *
      pderiv 0 (Φ 1 ^ (n 1)) := by
    rw [Combinatorics.treeDerivative_def, Fin.prod_univ_three,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_rev.parent i = 0) = {1} by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_rev.parent i = 1) = ∅ by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_rev.parent i = 2) = {0} by decide,
      Combinatorics.foldr_pderiv_singleton, Combinatorics.foldr_pderiv_empty,
      Combinatorics.foldr_pderiv_singleton]; rfl
  rw [hT_star, hT_path, hT_rev]; ring
end MvPowerSeries
