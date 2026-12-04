/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelWeylModule

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Siegel-Parabolic Lie-Algebra Cohomology $H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, V_{2m - 1, 0})$

Infinitesimal action of $\mathfrak{u}_{P_{\mathrm{Si}}}(R) \subset \mathfrak{sp}_4(R)$ on
`SiegelSymPow R d`, Chevalley--Eilenberg complex $0 \to C^0 \to C^1 \to C^2 \to C^3 \to 0$ on
`AlternatingMap`, explicit $M_{P_{\mathrm{Si}}}$-equivariant Kostant isomorphism
$H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, \mathrm{Sym}^d(R^4)) \simeq_R \mathrm{Sym}^{d + 2}(R^2)$
over commutative $\mathbb{Q}$-algebras (under standard Lean axioms), $0$-hypothesis ground
realizations at $m = 1, 2$, and drop-one sharpness refutations.

## References

* C. Chevalley and S. Eilenberg, *Cohomology Theory of Lie Groups and Lie Algebras*,
  Trans. Amer. Math. Soc. **63** (1948), 85--124, doi:10.2307/1990637.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Grad. Texts in Math. **129**,
  Springer, New York, 2004, doi:10.1007/978-1-4612-0979-9.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Stud. Adv. Math. **38**,
  Cambridge Univ. Press, Cambridge, 1994, doi:10.1017/cbo9781139644136.
-/

public section

open Matrix MvPolynomial
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold
private lemma mvp_coeff_add {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := map_add (lcoeff R m) p q
private lemma mvp_coeff_sub {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := map_sub (lcoeff R m) p q
private lemma mvp_coeff_zero {σ R : Type*} [CommRing R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := map_zero (lcoeff R m)
private lemma basis_eval3 {R : Type*} [CommRing R] :
    (siegelUnipBasis (R := R) 0).1 0 2 = 1 ∧ (siegelUnipBasis (R := R) 0).1 0 3 = 0 ∧
    (siegelUnipBasis (R := R) 0).1 1 3 = 0 ∧ (siegelUnipBasis (R := R) 1).1 0 2 = 0 ∧
    (siegelUnipBasis (R := R) 1).1 0 3 = 1 ∧ (siegelUnipBasis (R := R) 1).1 1 3 = 0 ∧
    (siegelUnipBasis (R := R) 2).1 0 2 = 0 ∧ (siegelUnipBasis (R := R) 2).1 0 3 = 0 ∧
    (siegelUnipBasis (R := R) 2).1 1 3 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma pderiv_X_01_23 {R : Type*} [CommRing R] :
    pderiv (2 : Fin 4) (X 0 : MvPolynomial (Fin 4) R) = 0 ∧
    pderiv (2 : Fin 4) (X 1 : MvPolynomial (Fin 4) R) = 0 ∧
    pderiv (3 : Fin 4) (X 0 : MvPolynomial (Fin 4) R) = 0 ∧
    pderiv (3 : Fin 4) (X 1 : MvPolynomial (Fin 4) R) = 0 :=
  ⟨pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide),
   pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)⟩
private lemma upd2_eval {α : Type*} [DecidableEq (Fin 2)] (v : Fin 2 → α) (x : α) :
    (Function.update v 0 x 0 = x ∧ Function.update v 0 x 1 = v 1) ∧
    (Function.update v 1 x 0 = v 0 ∧ Function.update v 1 x 1 = x) :=
  ⟨⟨Function.update_self 0 x v, Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v⟩,
   ⟨Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v, Function.update_self 1 x v⟩⟩
private lemma upd3_eval {α : Type*} [DecidableEq (Fin 3)] (v : Fin 3 → α) (x : α) :
    (Function.update v 0 x 0 = x ∧ Function.update v 0 x 1 = v 1 ∧ Function.update v 0 x 2 = v 2) ∧
    (Function.update v 1 x 0 = v 0 ∧ Function.update v 1 x 1 = x ∧ Function.update v 1 x 2 = v 2) ∧
    (Function.update v 2 x 0 = v 0 ∧ Function.update v 2 x 1 = v 1 ∧ Function.update v 2 x 2 = x) :=
  ⟨⟨Function.update_self 0 x v, Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v,
    Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v⟩,
   ⟨Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v, Function.update_self 1 x v,
    Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v⟩,
   ⟨Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v,
    Function.update_of_ne (Fin.ne_of_val_ne (by decide)) x v, Function.update_self 2 x v⟩⟩
private lemma fs_add_sub_cancel (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    m + Finsupp.single i 1 - Finsupp.single i 1 = m := Finsupp.ext fun l ↦ by
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : i = l <;> simp [h]
private lemma fs_sub_add_cancel {m : Fin 4 →₀ ℕ} {i : Fin 4} (hi : m i ≠ 0) :
    m - Finsupp.single i 1 + Finsupp.single i 1 = m := Finsupp.ext fun l ↦ by
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : i = l; · subst h; simp; omega
  · simp [h]
private lemma fs_add_sub_comm (m : Fin 4 →₀ ℕ) {i j : Fin 4} (hij : i ≠ j) :
    m + Finsupp.single i 1 - Finsupp.single j 1 =
      m - Finsupp.single j 1 + Finsupp.single i 1 := Finsupp.ext fun l ↦ by
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hi : i = l <;> by_cases hj : j = l
  · subst hi; exact absurd hj.symm hij
  all_goals simp [hi, hj]

/-! ### 1. Infinitesimal Lie-Algebra Action of $\mathfrak{u}_{P_{\mathrm{Si}}}$ on
$\mathrm{Sym}^d(R^4)$ -/

section SiegelUnipAction
/-- Infinitesimal matrix derivation $D_M(P) = \sum_{i, j} M_{j, i} X_j \partial_i P$ on
`MvPolynomial (Fin 4) R`, the derivative at $I_4$ of `siegelMatAlgHom`. -/
@[expose] noncomputable def siegelDerivPoly {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) R where
  toFun P := ∑ i : Fin 4, ∑ j : Fin 4, C (M j i) * X j * pderiv i P
  map_add' _ _ := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r P := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [(pderiv i).map_smul r P, Algebra.smul_def, Algebra.smul_def, algebraMap_eq]; ring
private lemma siegelDerivPoly_mul {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (P Q : MvPolynomial (Fin 4) R) :
    siegelDerivPoly M (P * Q) = siegelDerivPoly M P * Q + P * siegelDerivPoly M Q := by
  simp only [siegelDerivPoly, LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma siegelDerivPoly_X {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (k : Fin 4) : siegelDerivPoly M (X k) = ∑ j : Fin 4, C (M j k) * X j := by
  dsimp only [siegelDerivPoly, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_eq_single k]
  · simp
  · exact fun _ _ hik ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [pderiv_X_of_ne hik.symm, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- `siegelDerivPoly M` preserves homogeneous degree `d`. -/
theorem siegelDerivPoly_isHomogeneous {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    {d : ℕ} {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous d) :
    (siegelDerivPoly M P).IsHomogeneous d := by
  dsimp only [siegelDerivPoly, LinearMap.coe_mk, AddHom.coe_mk]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  cases d with
  | zero => rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
            rw [hP, pderiv_C, mul_zero]; exact isHomogeneous_zero _ _ _
  | succ n => simpa only [Nat.add_sub_cancel, add_comm 1 n] using
      ((isHomogeneous_X R j).C_mul (M j i)).mul (IsHomogeneous.pderiv (i := i) hP)

/-- Restricted infinitesimal action of `U : siegelUnipLie R` on `SiegelSymPow R d`. -/
@[expose] noncomputable def siegelUnipDeriv {R : Type*} [CommRing R] {d : ℕ} (U : siegelUnipLie R) :
    Module.End R (SiegelSymPow R d) where
  toFun P := ⟨siegelDerivPoly U.1 P.1, siegelDerivPoly_isHomogeneous U.1 P.2⟩
  map_add' P Q := Subtype.ext (map_add (siegelDerivPoly U.1) P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul (siegelDerivPoly U.1) r P.1)
/-- Explicit formula for `siegelUnipDeriv` on `siegelUnipLieMat b00 b01 b11`. -/
theorem siegelUnipDeriv_apply_mat {R : Type*} [CommRing R] {d : ℕ} (b00 b01 b11 : R)
    (P : SiegelSymPow R d) :
    (siegelUnipDeriv ⟨siegelUnipLieMat b00 b01 b11, ⟨b00, b01, b11, rfl⟩⟩ P).1 =
      C b00 * (X 0 * pderiv 2 P.1) + C b01 * (X 0 * pderiv 3 P.1 + X 1 * pderiv 2 P.1) +
      C b11 * (X 1 * pderiv 3 P.1) := by
  change ∑ i : Fin 4, ∑ j : Fin 4, C (siegelUnipLieMat b00 b01 b11 j i) * X j * pderiv i P.1 = _
  rw [(siegelUnipLie_basis_api b00 b01 b11).1]
  simp only [Fin.sum_univ_four, of_apply, cons_val_zero, cons_val_one, cons_val_two,
    cons_val_three, head_cons, tail_cons, map_zero, zero_mul, add_zero, zero_add]; ring
/-- Bundled $R$-linear Lie representation $\mathfrak{u}_{P_{\mathrm{Si}}}(R) \to_R
\mathrm{End}_R(\mathrm{Sym}^d(R^4))$. -/
@[expose] noncomputable def siegelUnipRep (R : Type*) [CommRing R] (d : ℕ) :
    siegelUnipLie R →ₗ[R] Module.End R (SiegelSymPow R d) where
  toFun U := siegelUnipDeriv U
  map_add' U V := LinearMap.ext fun P ↦ Subtype.ext <| by
    change siegelDerivPoly (U.1 + V.1) P.1 = siegelDerivPoly U.1 P.1 + siegelDerivPoly V.1 P.1
    simp only [siegelDerivPoly, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, map_add,
      add_mul, Finset.sum_add_distrib]
  map_smul' r U := LinearMap.ext fun P ↦ Subtype.ext <| by
    change siegelDerivPoly (r • U.1) P.1 = r • siegelDerivPoly U.1 P.1
    dsimp only [siegelDerivPoly, LinearMap.coe_mk, AddHom.coe_mk]; simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, algebraMap_eq]; ring
/-- **Abelian Lie Action**: `siegelUnipDeriv U` and `siegelUnipDeriv V` commute on
`SiegelSymPow R d` for all $U, V \in \mathfrak{u}_{P_{\mathrm{Si}}}(R)$. -/
theorem siegelUnipDeriv_comm {R : Type*} [CommRing R] {d : ℕ}
    (U V : siegelUnipLie R) (P : SiegelSymPow R d) :
    siegelUnipDeriv U (siegelUnipDeriv V P) = siegelUnipDeriv V (siegelUnipDeriv U P) := by
  rcases U with ⟨_, a0, a1, a2, rfl⟩; rcases V with ⟨_, b0, b1, b2, rfl⟩; apply Subtype.ext
  rw [siegelUnipDeriv_apply_mat, siegelUnipDeriv_apply_mat, siegelUnipDeriv_apply_mat,
    siegelUnipDeriv_apply_mat]
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_X_01_23, zero_mul, zero_add,
    pderiv_comm (2 : Fin 4) 3 P.1]; ring
/-- **Levi Equivariance of the Infinitesimal Action**:
$m(A, \nu) \cdot (U \cdot P) = (\mathrm{Ad}(m(A, \nu))(U)) \cdot (m(A, \nu) \cdot P)$. -/
theorem siegelUnipDeriv_equivariant {R : Type*} [CommRing R] {d : ℕ}
    (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (U : siegelUnipLie R) (P : SiegelSymPow R d) :
    siegelSymPowAct (siegelLeviGL A ν).1 (siegelUnipDeriv U P) =
      siegelUnipDeriv (siegelLeviAd A ν U) (siegelSymPowAct (siegelLeviGL A ν).1 P) := by
  apply Subtype.ext; set g := siegelLeviGL A ν
  change siegelMatAlgHom g.1 (siegelDerivPoly U.1 P.1) =
    siegelDerivPoly (g.1 * U.1 * (g⁻¹).1) (siegelMatAlgHom g.1 P.1)
  induction P.1 using MvPolynomial.induction_on with
  | C _ => simp [siegelDerivPoly]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X _ k hp =>
    rw [siegelDerivPoly_mul, map_add, map_mul, map_mul, hp, map_mul, siegelDerivPoly_mul]
    congr 1; congr 1; rw [siegelDerivPoly_X]; simp only [siegelMatAlgHom_X_and_C, map_sum, map_mul]
    have hmul : (g.1 * U.1 * (g⁻¹).1) * g.1 = g.1 * U.1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        show (g⁻¹).1 * g.1 = 1 from congrArg Units.val (inv_mul_cancel g), Matrix.mul_one]
    have hL : ∑ j : Fin 4, C (U.1 j k) * ∑ l : Fin 4, C (g.1 l j) * X l =
        ∑ l : Fin 4, C ((g.1 * U.1) l k) * X l := by
      simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
    have hR : ∑ m : Fin 4, siegelDerivPoly (g.1 * U.1 * (g⁻¹).1) (C (g.1 m k) * X m) =
        ∑ l : Fin 4, C ((g.1 * U.1) l k) * X l := by
      have ht : ∀ m : Fin 4, siegelDerivPoly (g.1 * U.1 * (g⁻¹).1) (C (g.1 m k) * X m) =
          ∑ l : Fin 4, C ((g.1 * U.1 * (g⁻¹).1) l m * g.1 m k) * X l := fun m ↦ by
        rw [siegelDerivPoly_mul, show siegelDerivPoly _ (C _) = 0 from by simp [siegelDerivPoly],
          zero_mul, zero_add, siegelDerivPoly_X, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
      simp_rw [ht]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      conv_rhs => rw [← hmul]; rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    rw [hL, hR]
end SiegelUnipAction

/-! ### 2. Chevalley--Eilenberg Cochain Complex and $M_{P_{\mathrm{Si}}}$-Action -/

section ChevalleyEilenberg
/-- Degree-`q` Chevalley--Eilenberg cochains $C^q(\mathfrak{u}_{P_{\mathrm{Si}}},
\mathrm{Sym}^d(R^4)) = \mathrm{Alt}_R^q(\mathfrak{u}_{P_{\mathrm{Si}}}, \mathrm{Sym}^d(R^4))$. -/
abbrev SiegelCECochain (R : Type*) [CommRing R] (d q : ℕ) : Type _ :=
  (siegelUnipLie R) [⋀^Fin q]→ₗ[R] (SiegelSymPow R d)

/-- Pointwise linearity and alternating laws for `Fin 1` and `Fin 2` alternating maps. -/
theorem siegelAlt_laws {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    (∀ (f : M [⋀^Fin 1]→ₗ[R] N) (x y : M), f ![x + y] = f ![x] + f ![y]) ∧
    (∀ (f : M [⋀^Fin 1]→ₗ[R] N) (r : R) (x : M), f ![r • x] = r • f ![x]) ∧
    (∀ (g : M [⋀^Fin 2]→ₗ[R] N) (x₁ x₂ y : M), g ![x₁ + x₂, y] = g ![x₁, y] + g ![x₂, y]) ∧
    (∀ (g : M [⋀^Fin 2]→ₗ[R] N) (x y₁ y₂ : M), g ![x, y₁ + y₂] = g ![x, y₁] + g ![x, y₂]) ∧
    (∀ (g : M [⋀^Fin 2]→ₗ[R] N) (r : R) (x y : M), g ![r • x, y] = r • g ![x, y]) ∧
    (∀ (g : M [⋀^Fin 2]→ₗ[R] N) (r : R) (x y : M), g ![x, r • y] = r • g ![x, y]) ∧
    (∀ (g : M [⋀^Fin 2]→ₗ[R] N) (x : M), g ![x, x] = 0) ∧
    (∀ (g : M [⋀^Fin 2]→ₗ[R] N) (x y : M), g ![y, x] = -g ![x, y]) := by
  have u1 : ∀ a z : M, Function.update ![a] 0 z = ![z] := fun _ _ ↦ by ext j; fin_cases j; simp
  have u2 : (∀ a b z : M, Function.update ![a, b] 0 z = ![z, b]) ∧
      (∀ a b z : M, Function.update ![a, b] 1 z = ![a, z]) :=
    ⟨fun _ _ _ ↦ by ext j; fin_cases j <;> simp, fun _ _ _ ↦ by ext j; fin_cases j <;> simp⟩
  refine ⟨fun f x y ↦ by simpa only [u1] using f.map_update_add ![x] 0 x y,
    fun f r x ↦ by simpa only [u1] using f.map_update_smul ![x] 0 r x,
    fun g x₁ x₂ y ↦ by simpa only [u2.1] using g.map_update_add ![x₁, y] 0 x₁ x₂,
    fun g x y₁ y₂ ↦ by simpa only [u2.2] using g.map_update_add ![x, y₁] 1 y₁ y₂,
    fun g r x y ↦ by simpa only [u2.1] using g.map_update_smul ![x, y] 0 r x,
    fun g r x y ↦ by simpa only [u2.2] using g.map_update_smul ![x, y] 1 r y,
    fun g x ↦ g.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide), fun g x y ↦ by
      have h := g.map_swap ![x, y] (i := 0) (j := 1) (by decide)
      rwa [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] from by
        ext j; fin_cases j <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]] at h⟩
private lemma unipDeriv_lin {R : Type*} [CommRing R] {d : ℕ} :
    (∀ (a b : siegelUnipLie R) (z : SiegelSymPow R d),
      siegelUnipDeriv (a + b) z = siegelUnipDeriv a z + siegelUnipDeriv b z) ∧
    (∀ (r : R) (a : siegelUnipLie R) (z : SiegelSymPow R d),
      siegelUnipDeriv (r • a) z = r • siegelUnipDeriv a z) :=
  ⟨fun a b z ↦ LinearMap.congr_fun ((siegelUnipRep R d).map_add a b) z,
   fun r a z ↦ LinearMap.congr_fun ((siegelUnipRep R d).map_smul r a) z⟩

/-- Chevalley--Eilenberg differential $d^0 : C^0 \to C^1$, $(d^0 \omega)(U) = U \cdot \omega()$. -/
@[expose] noncomputable def siegelCEDiff0 {R : Type*} [CommRing R] {d : ℕ} :
    SiegelCECochain R d 0 →ₗ[R] SiegelCECochain R d 1 where
  toFun ω :=
    { toFun := fun v ↦ siegelUnipDeriv (v 0) (ω ![])
      map_update_add' := fun _ i x y ↦ match i with
        | 0 => by simp only [Function.update_self]; exact unipDeriv_lin.1 x y (ω ![])
      map_update_smul' := fun _ i r x ↦ match i with
        | 0 => by simp only [Function.update_self]; exact unipDeriv_lin.2 r x (ω ![])
      map_eq_zero_of_eq' := fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij }
  map_add' ω₁ ω₂ := AlternatingMap.ext fun v ↦ map_add (siegelUnipDeriv (v 0)) (ω₁ ![]) (ω₂ ![])
  map_smul' r ω := AlternatingMap.ext fun v ↦ map_smul (siegelUnipDeriv (v 0)) r (ω ![])
/-- Chevalley--Eilenberg differential $d^1 : C^1 \to C^2$. -/
@[expose] noncomputable def siegelCEDiff1 {R : Type*} [CommRing R] {d : ℕ} :
    SiegelCECochain R d 1 →ₗ[R] SiegelCECochain R d 2 where
  toFun ω :=
    { toFun := fun v ↦ siegelUnipDeriv (v 0) (ω ![v 1]) - siegelUnipDeriv (v 1) (ω ![v 0])
      map_update_add' := fun _ i _ _ ↦ match i with
        | 0 | 1 => by simp only [upd2_eval, siegelAlt_laws.1, map_add, unipDeriv_lin.1]; abel
      map_update_smul' := fun _ i _ _ ↦ match i with
        | 0 | 1 => by simp only [upd2_eval, siegelAlt_laws.2.1, map_smul, unipDeriv_lin.2,
            RingHom.id_apply, smul_sub]
      map_eq_zero_of_eq' := fun _ i j heq hij ↦ match i, j with
        | 0, 0 | 1, 1 => absurd rfl hij | 0, 1 | 1, 0 => by rw [heq, sub_self] }
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply, map_add]; abel
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, map_smul,
      RingHom.id_apply, smul_sub]
/-- Chevalley--Eilenberg differential $d^2 : C^2 \to C^3$. -/
@[expose] noncomputable def siegelCEDiff2 {R : Type*} [CommRing R] {d : ℕ} :
    SiegelCECochain R d 2 →ₗ[R] SiegelCECochain R d 3 where
  toFun ω :=
    { toFun := fun v ↦ siegelUnipDeriv (v 0) (ω ![v 1, v 2]) -
        siegelUnipDeriv (v 1) (ω ![v 0, v 2]) + siegelUnipDeriv (v 2) (ω ![v 0, v 1])
      map_update_add' := fun _ i _ _ ↦ match i with
        | 0 => by simp only [upd3_eval, siegelAlt_laws.2.2.1, map_add, unipDeriv_lin.1]; abel
        | 1 => by simp only [upd3_eval, siegelAlt_laws.2.2.1, siegelAlt_laws.2.2.2.1, map_add,
            unipDeriv_lin.1]; abel
        | 2 => by simp only [upd3_eval, siegelAlt_laws.2.2.2.1, map_add, unipDeriv_lin.1]; abel
      map_update_smul' := fun _ i _ _ ↦ match i with
        | 0 => by simp only [upd3_eval, siegelAlt_laws.2.2.2.2.1, map_smul, unipDeriv_lin.2,
            RingHom.id_apply, smul_add, smul_sub]
        | 1 => by simp only [upd3_eval, siegelAlt_laws.2.2.2.2.1, siegelAlt_laws.2.2.2.2.2.1,
            map_smul, unipDeriv_lin.2, RingHom.id_apply, smul_add, smul_sub]
        | 2 => by simp only [upd3_eval, siegelAlt_laws.2.2.2.2.2.1, map_smul, unipDeriv_lin.2,
            RingHom.id_apply, smul_add, smul_sub]
      map_eq_zero_of_eq' := fun _ i j heq hij ↦ match i, j with
        | 0, 0 | 1, 1 | 2, 2 => absurd rfl hij
        | 0, 1 | 1, 0 => by rw [heq, siegelAlt_laws.2.2.2.2.2.2.1, map_zero, sub_self, add_zero]
        | 0, 2 | 2, 0 => by rw [heq, siegelAlt_laws.2.2.2.2.2.2.1, map_zero, sub_zero,
            siegelAlt_laws.2.2.2.2.2.2.2, map_neg, neg_add_cancel]
        | 1, 2 | 2, 1 => by rw [heq, siegelAlt_laws.2.2.2.2.2.2.1, map_zero, zero_sub,
            neg_add_cancel] }
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply, map_add]; abel
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, map_smul,
      RingHom.id_apply, smul_add, smul_sub]
private lemma ceDiff_apply {R : Type*} [CommRing R] {d : ℕ} :
    (∀ (ω : SiegelCECochain R d 0) (v : Fin 1 → siegelUnipLie R),
      siegelCEDiff0 ω v = siegelUnipDeriv (v 0) (ω ![])) ∧
    (∀ (ω : SiegelCECochain R d 1) (v : Fin 2 → siegelUnipLie R),
      siegelCEDiff1 ω v = siegelUnipDeriv (v 0) (ω ![v 1]) - siegelUnipDeriv (v 1) (ω ![v 0])) ∧
    (∀ (ω : SiegelCECochain R d 2) (v : Fin 3 → siegelUnipLie R),
      siegelCEDiff2 ω v = siegelUnipDeriv (v 0) (ω ![v 1, v 2]) -
        siegelUnipDeriv (v 1) (ω ![v 0, v 2]) + siegelUnipDeriv (v 2) (ω ![v 0, v 1])) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Chevalley--Eilenberg Identities**: $d^1 \circ d^0 = 0$ and $d^2 \circ d^1 = 0$. -/
theorem siegelCEDiff_comp_zero (R : Type*) [CommRing R] (d : ℕ) :
    (siegelCEDiff1 (R := R) (d := d)).comp siegelCEDiff0 = 0 ∧
    (siegelCEDiff2 (R := R) (d := d)).comp siegelCEDiff1 = 0 :=
  ⟨LinearMap.ext fun ω ↦ AlternatingMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply, ceDiff_apply.2.1,
      ceDiff_apply.1, cons_val_zero]; rw [siegelUnipDeriv_comm (v 0) (v 1), sub_self],
   LinearMap.ext fun ω ↦ AlternatingMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply, ceDiff_apply.2.2,
      ceDiff_apply.2.1, cons_val_zero, cons_val_one, map_sub]
    rw [siegelUnipDeriv_comm (v 1) (v 0), siegelUnipDeriv_comm (v 2) (v 0),
      siegelUnipDeriv_comm (v 2) (v 1)]; abel⟩

/-- Siegel Levi action of $m(A, \nu) \in M_{P_{\mathrm{Si}}}(R)$ on `q`-cochains. -/
@[expose] noncomputable def siegelCEAct {R : Type*} [CommRing R] {d q : ℕ}
    (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) :
    SiegelCECochain R d q →ₗ[R] SiegelCECochain R d q where
  toFun ω := (siegelSymPowAct (siegelLeviGL A ν).1).compAlternatingMap
      (ω.compLinearMap (siegelLeviAd A⁻¹ ν⁻¹))
  map_add' _ _ := AlternatingMap.ext fun _ ↦ map_add (siegelSymPowAct _) _ _
  map_smul' r _ := AlternatingMap.ext fun _ ↦ map_smul (siegelSymPowAct _) r _
private lemma ceAct_apply {R : Type*} [CommRing R] {d q : ℕ}
    (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (ω : SiegelCECochain R d q)
    (v : Fin q → siegelUnipLie R) : siegelCEAct A ν ω v =
      siegelSymPowAct (siegelLeviGL A ν).1 (ω fun i ↦ siegelLeviAd A⁻¹ ν⁻¹ (v i)) := rfl

/-- **Levi Action Laws and Equivariance of $d^0, d^1, d^2$**. -/
theorem siegelCEAct_props {R : Type*} [CommRing R] {d : ℕ} :
    (∀ {q : ℕ} (A B : GeneralLinearGroup (Fin 2) R) (ν₁ ν₂ : Rˣ) (ω : SiegelCECochain R d q),
      siegelCEAct (A * B) (ν₁ * ν₂) ω = siegelCEAct A ν₁ (siegelCEAct B ν₂ ω)) ∧
    (∀ {q : ℕ} (ω : SiegelCECochain R d q),
      siegelCEAct (1 : GeneralLinearGroup (Fin 2) R) 1 ω = ω) ∧
    (∀ (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (ω : SiegelCECochain R d 0),
      siegelCEDiff0 (siegelCEAct A ν ω) = siegelCEAct A ν (siegelCEDiff0 ω)) ∧
    (∀ (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (ω : SiegelCECochain R d 1),
      siegelCEDiff1 (siegelCEAct A ν ω) = siegelCEAct A ν (siegelCEDiff1 ω)) ∧
    (∀ (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (ω : SiegelCECochain R d 2),
      siegelCEDiff2 (siegelCEAct A ν ω) = siegelCEAct A ν (siegelCEDiff2 ω)) := by
  have hStep : ∀ (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (U : siegelUnipLie R)
      (P : SiegelSymPow R d), siegelUnipDeriv U (siegelSymPowAct (siegelLeviGL A ν).1 P) =
        siegelSymPowAct (siegelLeviGL A ν).1 (siegelUnipDeriv (siegelLeviAd A⁻¹ ν⁻¹ U) P) :=
    fun A ν U P ↦ by
      rw [siegelUnipDeriv_equivariant A ν (siegelLeviAd A⁻¹ ν⁻¹ U) P,
        ← siegelLeviAd_mul_and_one.1, mul_inv_cancel, mul_inv_cancel, siegelLeviAd_mul_and_one.2]
  have h1 : ∀ (f : siegelUnipLie R → siegelUnipLie R) (x : siegelUnipLie R),
      (fun i : Fin 1 ↦ f (![x] i)) = ![f x] := fun _ _ ↦ by ext i; fin_cases i; rfl
  have h2 : ∀ (f : siegelUnipLie R → siegelUnipLie R) (x y : siegelUnipLie R),
      (fun i : Fin 2 ↦ f (![x, y] i)) = ![f x, f y] := fun _ _ _ ↦ by ext i; fin_cases i <;> rfl
  refine ⟨fun A B ν₁ ν₂ ω ↦ AlternatingMap.ext fun v ↦ ?_,
    fun ω ↦ AlternatingMap.ext fun v ↦ ?_, fun A ν ω ↦ AlternatingMap.ext fun v ↦ ?_,
    fun A ν ω ↦ AlternatingMap.ext fun v ↦ ?_, fun A ν ω ↦ AlternatingMap.ext fun v ↦ ?_⟩
  · simp only [ceAct_apply, siegelLeviGL_props.1, Units.val_mul, _root_.mul_inv_rev,
      siegelSymPowAct_mul]
    exact congrArg (siegelSymPowAct _ ∘ siegelSymPowAct _) <| congrArg ω <| funext fun i ↦
      siegelLeviAd_mul_and_one.1 B⁻¹ A⁻¹ ν₂⁻¹ ν₁⁻¹ (v i)
  · simp only [ceAct_apply, siegelLeviGL_props.2.1, Units.val_one, inv_one, siegelSymPowAct_one]
    exact congrArg ω <| funext fun i ↦ siegelLeviAd_mul_and_one.2 (v i)
  · simp only [ceDiff_apply.1, ceAct_apply, hStep]
    exact congrArg (siegelSymPowAct _ ∘ siegelUnipDeriv _) <| congrArg ω <| funext fun i ↦
      Fin.elim0 i
  · simp only [ceDiff_apply.2.1, ceAct_apply, h1, hStep, map_sub]
  · simp only [ceDiff_apply.2.2, ceAct_apply, h2, hStep, map_add, map_sub]

/-- Space of $2$-cocycles $Z^2(\mathfrak{u}_{P_{\mathrm{Si}}}, \mathrm{Sym}^d(R^4)) = \ker d^2$. -/
@[expose] noncomputable def siegelZ2 (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (SiegelCECochain R d 2) := LinearMap.ker (siegelCEDiff2 (R := R) (d := d))
/-- Direct `AddCommGroup` instance on `siegelZ2 R d` avoiding deep nested synthesis. -/
noncomputable instance instAddCommGroupSiegelZ2 (R : Type*) [CommRing R] (d : ℕ) :
    AddCommGroup (siegelZ2 R d) :=
  let _ : AddCommGroup (SiegelCECochain R d 2) := inferInstance; Submodule.addCommGroup _
/-- Direct `Module` instance on `siegelZ2 R d` avoiding deep nested synthesis. -/
noncomputable instance instModuleSiegelZ2 (R : Type*) [CommRing R] (d : ℕ) :
    Module R (siegelZ2 R d) :=
  let _ : AddCommGroup (SiegelCECochain R d 2) := inferInstance; Submodule.module _
/-- Submodule of $2$-coboundaries $B^2 \le Z^2$. -/
@[expose] noncomputable def siegelB2 (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (siegelZ2 R d) :=
  (LinearMap.range (siegelCEDiff1 (R := R) (d := d))).comap (siegelZ2 R d).subtype
/-- Second Lie-algebra cohomology $H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, \mathrm{Sym}^d(R^4))$. -/
abbrev SiegelLieH2 (R : Type*) [CommRing R] (d : ℕ) : Type _ := (siegelZ2 R d) ⧸ (siegelB2 R d)
/-- Induced $M_{P_{\mathrm{Si}}}$-action on $H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, V_d)$. -/
@[expose] noncomputable def siegelH2Act {R : Type*} [CommRing R] {d : ℕ}
    (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) : SiegelLieH2 R d →ₗ[R] SiegelLieH2 R d :=
  Submodule.mapQ (siegelB2 R d) (siegelB2 R d)
    { toFun := fun z ↦ ⟨siegelCEAct A ν z.1, by
        change siegelCEDiff2 (siegelCEAct A ν z.1) = 0
        rw [siegelCEAct_props.2.2.2.2, show siegelCEDiff2 z.1 = 0 from z.2, map_zero]⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add (siegelCEAct A ν) z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (map_smul (siegelCEAct A ν) r z.1) }
    (fun z ⟨φ, hφ⟩ ↦ ⟨siegelCEAct A ν φ, by
      change siegelCEDiff1 (siegelCEAct A ν φ) = siegelCEAct A ν z.1
      rw [siegelCEAct_props.2.2.2.1, hφ]; rfl⟩)

/-- Group-action laws for `siegelH2Act` on $H^2$. -/
theorem siegelH2Act_mul_and_one {R : Type*} [CommRing R] {d : ℕ} :
    (∀ (A B : GeneralLinearGroup (Fin 2) R) (ν₁ ν₂ : Rˣ) (c : SiegelLieH2 R d),
      siegelH2Act (A * B) (ν₁ * ν₂) c = siegelH2Act A ν₁ (siegelH2Act B ν₂ c)) ∧
    (∀ c : SiegelLieH2 R d, siegelH2Act (1 : GeneralLinearGroup (Fin 2) R) 1 c = c) := by
  refine ⟨fun A B ν₁ ν₂ c ↦ ?_, fun c ↦ ?_⟩ <;>
    induction c using Submodule.Quotient.induction_on with
    | H z =>
      dsimp only [siegelH2Act, Submodule.mapQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (Submodule.Quotient.mk (p := siegelB2 R d)) <| Subtype.ext <| by
        first | exact siegelCEAct_props.1 A B ν₁ ν₂ z.1 | exact siegelCEAct_props.2.1 z.1
end ChevalleyEilenberg

/-! ### 3. Explicit $M_{P_{\mathrm{Si}}}$-Equivariant Kostant Isomorphism
$H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, \mathrm{Sym}^d(R^4)) \simeq_R \mathrm{Sym}^{d + 2}(R^2)$ -/

section KostantH2Isomorphism
/-- Evaluation $\pi_0 : R[X_0,\dots,X_3] \to_R R[Y_0, Y_1]$ via $(0, 0, -Y_1, Y_0)$. -/
@[expose] noncomputable def siegelProj2 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 2) R := aeval ![0, 0, -X 1, X 0]

/-- Section $\iota_0 : R[Y_0, Y_1] \to_R R[X_0, \dots, X_3]$, $(Y_0, Y_1) \mapsto (X_3, -X_2)$. -/
@[expose] noncomputable def siegelLift2 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 4) R := aeval ![X 3, -X 2]

/-- Right-inverse identity $\pi_0(\iota_0(F)) = F$. -/
@[simp] theorem siegelProj2_lift2 {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) :
    siegelProj2 R (siegelLift2 R F) = F :=
  AlgHom.congr_fun (show (siegelProj2 R).comp (siegelLift2 R) =
    AlgHom.id R (MvPolynomial (Fin 2) R) from
      algHom_ext fun i ↦ by fin_cases i <;> simp [siegelProj2, siegelLift2]) F

/-- `siegelProj2` preserves homogeneous degree `d`. -/
theorem siegelProj2_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous d) :
    (siegelProj2 R P).IsHomogeneous d := by
  dsimp only [siegelProj2]; simpa only [one_mul] using hP.aeval
    (g := ![0, 0, -(X 1 : MvPolynomial (Fin 2) R), X 0]) fun i ↦ match i with
      | 0 | 1 => isHomogeneous_zero _ _ _ | 2 => (isHomogeneous_X R 1).neg
      | 3 => isHomogeneous_X R 0

/-- `siegelLift2` preserves homogeneous degree `d`. -/
theorem siegelLift2_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous d) :
    (siegelLift2 R F).IsHomogeneous d := by
  dsimp only [siegelLift2]; simpa only [one_mul] using hF.aeval
    (g := ![(X 3 : MvPolynomial (Fin 4) R), -X 2]) fun i ↦ match i with
      | 0 => isHomogeneous_X R 3 | 1 => (isHomogeneous_X R 2).neg

/-- Partial-derivative intertwining of `siegelProj2` and `siegelLift2`. -/
theorem siegelProj2_and_lift2_pderiv {R : Type*} [CommRing R] :
    (∀ P : MvPolynomial (Fin 4) R,
      siegelProj2 R (pderiv 3 P) = pderiv 0 (siegelProj2 R P) ∧
      siegelProj2 R (pderiv 2 P) = -pderiv 1 (siegelProj2 R P)) ∧
    (∀ F : MvPolynomial (Fin 2) R,
      pderiv 3 (siegelLift2 R F) = siegelLift2 R (pderiv 0 F) ∧
      pderiv 2 (siegelLift2 R F) = -siegelLift2 R (pderiv 1 F)) := by
  refine ⟨fun P ↦ ?_, fun F ↦ ?_⟩
  · induction P using MvPolynomial.induction_on with
    | C _ => simp [siegelProj2]
    | add _ _ hp hq => exact ⟨by simp [map_add, hp.1, hq.1], by simp [map_add, hp.2, hq.2]; ring⟩
    | mul_X _ k hp =>
      exact ⟨by simp only [pderiv_mul, map_add, map_mul, hp.1]; fin_cases k <;> simp [siegelProj2],
        by simp only [pderiv_mul, map_add, map_mul, hp.2]; fin_cases k <;> simp [siegelProj2]; ring⟩
  · induction F using MvPolynomial.induction_on with
    | C _ => simp [siegelLift2]
    | add _ _ hp hq => exact ⟨by simp [map_add, hp.1, hq.1], by simp [map_add, hp.2, hq.2]; ring⟩
    | mul_X _ k hp =>
      exact ⟨by simp only [pderiv_mul, map_add, map_mul, hp.1]; fin_cases k <;> simp [siegelLift2],
        by simp only [pderiv_mul, map_add, map_mul, hp.2]; fin_cases k <;> simp [siegelLift2]; ring⟩

/-- Vanishing of `siegelProj2` on the image of `siegelUnipDeriv`. -/
@[simp] theorem siegelProj2_unipDeriv {R : Type*} [CommRing R] {d : ℕ}
    (U : siegelUnipLie R) (P : SiegelSymPow R d) : siegelProj2 R (siegelUnipDeriv U P).1 = 0 := by
  rcases U with ⟨_, b00, b01, b11, rfl⟩; rw [siegelUnipDeriv_apply_mat]; simp [siegelProj2]
private lemma monomial4_eq_C_mul_pows {R : Type*} [CommRing R] (e : Fin 4 →₀ ℕ) (r : R) :
    monomial e r = C r * X 0 ^ e 0 * X 1 ^ e 1 * X 2 ^ e 2 * X 3 ^ e 3 := by
  simp only [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one]
  exact congrArg (fun f ↦ monomial f r) (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
private lemma coeff_eq_zero_of_siegelProj2_eq_zero {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 4) R} (hP : siegelProj2 R P = 0)
    (e : Fin 4 →₀ ℕ) (h0 : e 0 = 0) (h1 : e 1 = 0) : P.coeff e = 0 := by
  have hcoeff : ∀ Q : MvPolynomial (Fin 4) R,
      (siegelProj2 R Q).coeff (siegelMonom2 (e 3) (e 2)) = (-1 : R) ^ (e 2) * Q.coeff e := fun Q ↦
    Q.induction_on' (fun m r ↦ by
      conv_lhs => rw [monomial4_eq_C_mul_pows m r]
      simp only [map_mul, map_pow, siegelProj2, aeval_C, aeval_X, algebraMap_eq, cons_val_zero,
        cons_val_one, cons_val_two, head_cons, tail_cons, cons_val_three]
      by_cases hm01 : m 0 = 0 ∧ m 1 = 0
      · simp only [hm01.1, hm01.2, pow_zero, mul_one,
          show (-X 1 : MvPolynomial (Fin 2) R) = C (-1 : R) * X 1 from by simp, mul_pow, ← C_pow]
        have hm : C r * (C ((-1 : R) ^ m 2) * X 1 ^ m 2) * X 0 ^ m 3 =
            monomial (siegelMonom2 (m 3) (m 2)) ((-1 : R) ^ m 2 * r) := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_comm (C r), mul_assoc,
            C_mul_monomial, monomial_mul_monomial, mul_one, siegelMonom2_eq, add_comm]; ring_nf
        have hiff : siegelMonom2 (m 3) (m 2) = siegelMonom2 (e 3) (e 2) ↔ m = e :=
          ⟨fun h ↦ Finsupp.ext fun i ↦ match i with
            | 0 => hm01.1.trans h0.symm | 1 => hm01.2.trans h1.symm
            | 2 => by simpa [(siegelMonom2_apply _ _).2] using congrArg (· 1) h
            | 3 => by simpa [(siegelMonom2_apply _ _).1] using congrArg (· 0) h,
            by rintro rfl; rfl⟩
        rw [hm, coeff_monomial, coeff_monomial]
        by_cases hme : m = e; · subst hme; simp
        · simp [mt hiff.mp hme, hme]
      · rw [coeff_monomial]; simp only [show m ≠ e from fun h ↦ hm01 ⟨h ▸ h0, h ▸ h1⟩, ↓reduceIte,
          mul_zero]
        by_cases hm0 : m 0 = 0; · simp [zero_pow fun hm1 ↦ hm01 ⟨hm0, hm1⟩]
        · simp [zero_pow hm0])
      (fun _ _ hp hq ↦ by rw [map_add, mvp_coeff_add, mvp_coeff_add, hp, hq, mul_add])
  have hc := hcoeff P; rw [hP, mvp_coeff_zero] at hc
  simpa only [mul_zero, ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow] using
    congrArg (fun x : R ↦ (-1 : R) ^ (e 2) * x) hc.symm
private lemma alt2_basis_decomp {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (ω : (siegelUnipLie R) [⋀^Fin 2]→ₗ[R] N) (U V : siegelUnipLie R) :
    ω ![U, V] =
      (U.1 0 3 * V.1 1 3 - U.1 1 3 * V.1 0 3) • ω ![siegelUnipBasis 1, siegelUnipBasis 2] +
      (U.1 1 3 * V.1 0 2 - U.1 0 2 * V.1 1 3) • ω ![siegelUnipBasis 2, siegelUnipBasis 0] +
      (U.1 0 2 * V.1 0 3 - U.1 0 3 * V.1 0 2) • ω ![siegelUnipBasis 0, siegelUnipBasis 1] := by
  have hdec : ∀ Z : siegelUnipLie R, Z = Z.1 0 2 • siegelUnipBasis 0 + Z.1 0 3 • siegelUnipBasis 1 +
      Z.1 1 3 • siegelUnipBasis 2 := by
    rintro ⟨_, a0, a1, a2, rfl⟩; apply Subtype.ext; have api := siegelUnipLie_basis_api (R := R)
    rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, (api 0 0 0).2.1, (api 0 0 0).2.2.1,
      (api 0 0 0).2.2.2.1]
    change siegelUnipLieMat a0 a1 a2 = siegelUnipLieMat a0 a1 a2 0 2 • siegelUnipLieMat 1 0 0 +
      siegelUnipLieMat a0 a1 a2 0 3 • siegelUnipLieMat 0 1 0 +
      siegelUnipLieMat a0 a1 a2 1 3 • siegelUnipLieMat 0 0 1
    rw [(api a0 a1 a2).1, (api 1 0 0).1, (api 0 1 0).1, (api 0 0 1).1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  conv_lhs => rw [hdec U, hdec V]
  simp only [siegelAlt_laws.2.2.1, siegelAlt_laws.2.2.2.1, siegelAlt_laws.2.2.2.2.1,
    siegelAlt_laws.2.2.2.2.2.1, siegelAlt_laws.2.2.2.2.2.2.1, smul_zero, add_zero, zero_add,
    siegelAlt_laws.2.2.2.2.2.2.2 ω (siegelUnipBasis 0) (siegelUnipBasis 1),
    siegelAlt_laws.2.2.2.2.2.2.2 ω (siegelUnipBasis 1) (siegelUnipBasis 2),
    siegelAlt_laws.2.2.2.2.2.2.2 ω (siegelUnipBasis 2) (siegelUnipBasis 0),
    smul_neg, sub_smul]; module
private lemma alt1_mk_basis {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (f0 f1 f2 : N) : ∃ φ : (siegelUnipLie R) [⋀^Fin 1]→ₗ[R] N,
      φ ![siegelUnipBasis 0] = f0 ∧ φ ![siegelUnipBasis 1] = f1 ∧ φ ![siegelUnipBasis 2] = f2 :=
  ⟨{ toFun := fun v ↦ (v 0).1 0 2 • f0 + (v 0).1 0 3 • f1 + (v 0).1 1 3 • f2
     map_update_add' := fun _ i _ _ ↦ match i with
       | 0 => by simp only [Function.update_self, Submodule.coe_add, Matrix.add_apply, add_smul]
                 abel
     map_update_smul' := fun _ i _ _ ↦ match i with
       | 0 => by simp only [Function.update_self, Submodule.coe_smul, Matrix.smul_apply,
           smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
     map_eq_zero_of_eq' := fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij },
   by simp [basis_eval3 (R := R)], by simp [basis_eval3 (R := R)], by simp [basis_eval3 (R := R)]⟩
private lemma alt2_ext_basis {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {ω₁ ω₂ : (siegelUnipLie R) [⋀^Fin 2]→ₗ[R] N}
    (h0 : ω₁ ![siegelUnipBasis 1, siegelUnipBasis 2] = ω₂ ![siegelUnipBasis 1, siegelUnipBasis 2])
    (h1 : ω₁ ![siegelUnipBasis 2, siegelUnipBasis 0] = ω₂ ![siegelUnipBasis 2, siegelUnipBasis 0])
    (h2 : ω₁ ![siegelUnipBasis 0, siegelUnipBasis 1] = ω₂ ![siegelUnipBasis 0, siegelUnipBasis 1]) :
    ω₁ = ω₂ := AlternatingMap.ext fun v ↦ by
  rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl,
    alt2_basis_decomp ω₁, alt2_basis_decomp ω₂, h0, h1, h2]

/-- Explicit cocycle equation characterizing `siegelCEDiff2 ω = 0` on the standard basis
$(E_0, E_1, E_2)$ of $\mathfrak{u}_{P_{\mathrm{Si}}}(R)$. -/
theorem siegelCEDiff2_eq_zero_iff {R : Type*} [CommRing R] {d : ℕ} (ω : SiegelCECochain R d 2) :
    siegelCEDiff2 ω = 0 ↔
      X 0 * pderiv 2 (ω ![siegelUnipBasis 1, siegelUnipBasis 2]).1 +
      (X 0 * pderiv 3 (ω ![siegelUnipBasis 2, siegelUnipBasis 0]).1 +
        X 1 * pderiv 2 (ω ![siegelUnipBasis 2, siegelUnipBasis 0]).1) +
      X 1 * pderiv 3 (ω ![siegelUnipBasis 0, siegelUnipBasis 1]).1 = 0 := by
  have heval : (siegelCEDiff2 ω ![siegelUnipBasis 0, siegelUnipBasis 1, siegelUnipBasis 2]).1 =
      X 0 * pderiv 2 (ω ![siegelUnipBasis 1, siegelUnipBasis 2]).1 +
      (X 0 * pderiv 3 (ω ![siegelUnipBasis 2, siegelUnipBasis 0]).1 +
        X 1 * pderiv 2 (ω ![siegelUnipBasis 2, siegelUnipBasis 0]).1) +
      X 1 * pderiv 3 (ω ![siegelUnipBasis 0, siegelUnipBasis 1]).1 := by
    rw [ceDiff_apply.2.2]; simp only [Submodule.coe_add, Submodule.coe_sub, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons]
    rw [siegelAlt_laws.2.2.2.2.2.2.2 ω (siegelUnipBasis 2) (siegelUnipBasis 0), map_neg,
      Submodule.coe_neg, sub_neg_eq_add]
    have api := siegelUnipLie_basis_api (R := R) 0 0 0
    rw [api.2.1, api.2.2.1, api.2.2.2.1, siegelUnipDeriv_apply_mat, siegelUnipDeriv_apply_mat,
      siegelUnipDeriv_apply_mat]
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]
  refine ⟨fun h ↦ by rw [← heval, h]; rfl, fun h ↦ ?_⟩
  let b := Module.Basis.ofEquivFun (siegelUnipLieEquivFin3 R)
  have hb : ∀ i : Fin 3, b i = siegelUnipBasis i := fun i ↦ by
    apply (siegelUnipLieEquivFin3 R).injective; ext j
    rw [show siegelUnipLieEquivFin3 R (b i) j = b.repr (b i) j from rfl, b.repr_self,
      Finsupp.single_apply]
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => simp only [↓reduceIte]; rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
  have h012 : siegelCEDiff2 ω b = 0 := by
    rw [show (b : Fin 3 → siegelUnipLie R) = ![siegelUnipBasis 0, siegelUnipBasis 1,
      siegelUnipBasis 2] from by ext t; fin_cases t <;> simp [hb]]
    exact Subtype.ext (heval.trans h)
  apply b.ext_alternating; intro v hv
  have hp := (siegelCEDiff2 ω).map_perm b
    (Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv))
  rw [h012, smul_zero] at hp; exact hp

/-- Explicit $2$-cocycle constructor $\Psi : \mathrm{Sym}^{d + 2}(R^2) \to_R Z^2$. -/
@[expose] noncomputable def siegelSymPow2ToZ2 (R : Type*) [CommRing R] (d : ℕ) :
    SiegelSymPow2 R (d + 2) →ₗ[R] siegelZ2 R d where
  toFun F :=
    let mkG := fun (i j : Fin 2) ↦ (⟨siegelLift2 R (pderiv i (pderiv j F.1)),
      siegelLift2_isHomogeneous (IsHomogeneous.pderiv (IsHomogeneous.pderiv F.2))⟩ :
      SiegelSymPow R d)
    ⟨{ toFun := fun v ↦
        ((v 0).1 0 3 * (v 1).1 1 3 - (v 0).1 1 3 * (v 1).1 0 3) • mkG 0 0 +
        ((v 0).1 1 3 * (v 1).1 0 2 - (v 0).1 0 2 * (v 1).1 1 3) • mkG 0 1 +
        ((v 0).1 0 2 * (v 1).1 0 3 - (v 0).1 0 3 * (v 1).1 0 2) • mkG 1 1
       map_update_add' := fun _ i _ _ ↦ match i with
         | 0 | 1 => by simp only [upd2_eval, Submodule.coe_add, Matrix.add_apply]; module
       map_update_smul' := fun _ i _ _ ↦ match i with
         | 0 | 1 => by simp only [upd2_eval, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
             RingHom.id_apply]; module
       map_eq_zero_of_eq' := fun _ i j heq hij ↦ match i, j with
         | 0, 0 | 1, 1 => absurd rfl hij | 0, 1 | 1, 0 => by rw [heq]; simp [mul_comm] }, by
      rw [siegelZ2, LinearMap.mem_ker, siegelCEDiff2_eq_zero_iff]
      simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, cons_val_zero, cons_val_one,
        basis_eval3 (R := R), mul_one, mul_zero, sub_zero, sub_self, one_smul, zero_smul, add_zero,
        zero_add]; dsimp only [mkG]
      rw [(siegelProj2_and_lift2_pderiv.2 _).2, (siegelProj2_and_lift2_pderiv.2 _).1,
        (siegelProj2_and_lift2_pderiv.2 _).2, (siegelProj2_and_lift2_pderiv.2 _).1,
        pderiv_comm 1 0 (pderiv 0 F.1), pderiv_comm 1 0 F.1, pderiv_comm 1 0 (pderiv 1 F.1)]; ring⟩
  map_add' _ _ := Subtype.ext <| AlternatingMap.ext fun _ ↦ Subtype.ext <| by
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, Submodule.coe_add, add_apply,
      Submodule.coe_smul_of_tower, map_add, smul_add]; abel
  map_smul' _ _ := Subtype.ext <| AlternatingMap.ext fun _ ↦ Subtype.ext <| by
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, Submodule.coe_add,
      Submodule.coe_smul_of_tower, smul_apply, RingHom.id_apply, Algebra.smul_def, algebraMap_eq,
      pderiv_C_mul, map_mul, siegelLift2, aeval_C]; ring
private lemma siegelSymPow2ToZ2_basis {R : Type*} [CommRing R] (d : ℕ)
    (F : SiegelSymPow2 R (d + 2)) :
    ((siegelSymPow2ToZ2 R d F).1 ![siegelUnipBasis 1, siegelUnipBasis 2]).1 =
      siegelLift2 R (pderiv 0 (pderiv 0 F.1)) ∧
    ((siegelSymPow2ToZ2 R d F).1 ![siegelUnipBasis 2, siegelUnipBasis 0]).1 =
      siegelLift2 R (pderiv 0 (pderiv 1 F.1)) ∧
    ((siegelSymPow2ToZ2 R d F).1 ![siegelUnipBasis 0, siegelUnipBasis 1]).1 =
      siegelLift2 R (pderiv 1 (pderiv 1 F.1)) :=
  ⟨by simp [siegelSymPow2ToZ2, basis_eval3 (R := R)],
   by simp [siegelSymPow2ToZ2, basis_eval3 (R := R)],
   by simp [siegelSymPow2ToZ2, basis_eval3 (R := R)]⟩

/-- Cocycle-level forward projection $Z^2 \to_R \mathrm{Sym}^{d + 2}(R^2)$. -/
@[expose] noncomputable def siegelZ2ToSymPow2 (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    siegelZ2 R d →ₗ[R] SiegelSymPow2 R (d + 2) where
  toFun z :=
    let c : ℚ := (((d + 2) * (d + 1) : ℕ) : ℚ)⁻¹
    let g0 := siegelProj2 R (z.1 ![siegelUnipBasis 1, siegelUnipBasis 2]).1
    let g1 := siegelProj2 R (z.1 ![siegelUnipBasis 2, siegelUnipBasis 0]).1
    let g2 := siegelProj2 R (z.1 ![siegelUnipBasis 0, siegelUnipBasis 1]).1
    ⟨c • (X 0 ^ 2 * g0 + 2 * X 0 * X 1 * g1 + X 1 ^ 2 * g2), by
      have hm : ∀ {p q : MvPolynomial (Fin 2) R}, p.IsHomogeneous 2 → q.IsHomogeneous d →
          (p * q).IsHomogeneous (d + 2) := fun hp hq ↦ by simpa only [add_comm 2 d] using hp.mul hq
      have h01 : (2 * X 0 * X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
        rw [show (2 : MvPolynomial (Fin 2) R) * X 0 * X 1 = C (2 : R) * (X 0 * X 1) from by
          simp [map_ofNat]; ring]; exact ((isHomogeneous_X R 0).mul (isHomogeneous_X R 1)).C_mul 2
      have hx : ∀ i : Fin 2, (X i ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := fun i ↦ by
        simpa only [one_mul] using (isHomogeneous_X R i).pow 2
      rw [mem_homogeneousSubmodule, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Fin 2) R), algebraMap_eq]
      exact (((hm (hx 0) (siegelProj2_isHomogeneous (z.1 _).2)).add
        (hm h01 (siegelProj2_isHomogeneous (z.1 _).2))).add
        (hm (hx 1) (siegelProj2_isHomogeneous (z.1 _).2))).C_mul (algebraMap ℚ R c)⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Submodule.coe_add, add_apply, map_add, mul_add, smul_add]; ring
  map_smul' _ _ := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, smul_apply, RingHom.id_apply, map_smul (siegelProj2 R)]
    simp only [Algebra.smul_def, algebraMap_eq]; ring

/-- Forward $R$-linear cohomology map $\Phi : H^2 \to_R \mathrm{Sym}^{d + 2}(R^2)$. -/
@[expose] noncomputable def siegelH2ToSymPow2 (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    SiegelLieH2 R d →ₗ[R] SiegelSymPow2 R (d + 2) :=
  Submodule.liftQ (siegelB2 R d) (siegelZ2ToSymPow2 R d) (by
    rintro z ⟨φ, hφ⟩; rw [LinearMap.mem_ker]; apply Subtype.ext
    have hz : ∀ i j : Fin 3, siegelProj2 R (z.1 ![siegelUnipBasis i, siegelUnipBasis j]).1 = 0 :=
      fun i j ↦ by
        rw [show z.1 = siegelCEDiff1 φ from hφ.symm, ceDiff_apply.2.1, Submodule.coe_sub, map_sub,
          siegelProj2_unipDeriv, siegelProj2_unipDeriv, sub_self]
    change ((((d + 2) * (d + 1) : ℕ) : ℚ)⁻¹ : ℚ) • _ = (0 : MvPolynomial (Fin 2) R)
    rw [hz 1 2, hz 2 0, hz 0 1]; simp)
private lemma euler_fin2 {R : Type*} [CommRing R] {n : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous n) : X 0 * pderiv 0 F + X 1 * pderiv 1 F = (n : R) • F := by
  rw [Nat.cast_smul_eq_nsmul]; simpa only [Fin.sum_univ_two] using hF.sum_X_mul_pderiv
private lemma q_inv_nat_smul {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : n ≠ 0)
    (P : MvPolynomial (Fin 2) R) : (((n : ℚ)⁻¹ : ℚ) • ((n : R) • P)) = P := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
    show (algebraMap ℚ (MvPolynomial (Fin 2) R) (n : ℚ)⁻¹) *
        (algebraMap R (MvPolynomial (Fin 2) R) (n : R)) = 1 from by
      rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Fin 2) R),
        ← map_natCast (algebraMap ℚ R) n, ← map_mul, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one, map_one], one_mul]

/-- Right-inverse identity $\Phi([\Psi(F)]) = F$ via Euler's homogeneous identity. -/
@[simp] theorem siegelH2ToSymPow2_right_inv {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ)
    (F : SiegelSymPow2 R (d + 2)) :
    siegelH2ToSymPow2 R d (Submodule.Quotient.mk (siegelSymPow2ToZ2 R d F)) = F := by
  apply Subtype.ext; have hb := siegelSymPow2ToZ2_basis d F
  have h1 : X 0 * (X 0 * pderiv 0 (pderiv 0 F.1) + X 1 * pderiv 1 (pderiv 0 F.1)) +
      X 1 * (X 0 * pderiv 0 (pderiv 1 F.1) + X 1 * pderiv 1 (pderiv 1 F.1)) =
      (((d + 2) * (d + 1) : ℕ) : R) • F.1 := by
    rw [euler_fin2 (IsHomogeneous.pderiv F.2), euler_fin2 (IsHomogeneous.pderiv F.2), mul_smul_comm,
      mul_smul_comm, ← smul_add, euler_fin2 F.2, smul_smul, show d + 2 - 1 = d + 1 from rfl,
      Nat.cast_mul, mul_comm]
  rw [← pderiv_comm 0 1 F.1] at h1
  change ((((d + 2) * (d + 1) : ℕ) : ℚ)⁻¹ : ℚ) • _ = F.1
  rw [hb.1, hb.2.1, hb.2.2, siegelProj2_lift2, siegelProj2_lift2, siegelProj2_lift2,
    show X 0 ^ 2 * pderiv 0 (pderiv 0 F.1) + 2 * X 0 * X 1 * pderiv 0 (pderiv 1 F.1) +
        X 1 ^ 2 * pderiv 1 (pderiv 1 F.1) =
      (((d + 2) * (d + 1) : ℕ) : R) • F.1 from by linear_combination h1]
  exact q_inv_nat_smul (by positivity) F.1
private lemma coeff_filter_monomial_sum {R : Type*} [CommRing R]
    (S : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → Fin 4 →₀ ℕ) (c : (Fin 4 →₀ ℕ) → R)
    (m e₀ : Fin 4 →₀ ℕ) (huniq : ∀ e ∈ S, f e = m ↔ e = e₀) :
    (∑ e ∈ S, monomial (f e) (c e)).coeff m = if e₀ ∈ S then c e₀ else 0 := by
  rw [coeff_sum]; by_cases hmem : e₀ ∈ S
  · simp only [hmem, ↓reduceIte]; rw [Finset.sum_eq_single e₀]
    · simp [(huniq e₀ hmem).mpr rfl]
    · exact fun e he hne ↦ by simp [coeff_monomial, mt (huniq e he).mp hne]
    · exact fun h ↦ absurd hmem h
  · simp only [hmem, ↓reduceIte]; exact Finset.sum_eq_zero fun e he ↦ by
      have hne : f e ≠ m := fun h ↦ hmem ((huniq e he).mp h ▸ he); simp [coeff_monomial, hne]
private lemma q_inv_mul_nat_cast {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : n ≠ 0)
    (r : R) : (((n : ℚ)⁻¹ : ℚ) • r) * (n : R) = r := by
  rw [Algebra.smul_def, mul_comm _ r, mul_assoc, ← map_natCast (algebraMap ℚ R) n, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one, mul_one]
private lemma X_mul_eq_zero_imp {R : Type*} [CommRing R] (i : Fin 4) {P : MvPolynomial (Fin 4) R}
    (h : X i * P = 0) : P = 0 := MvPolynomial.ext _ _ fun m ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 4) R ↦ p.coeff (m + Finsupp.single i 1)) h
  rw [mvp_coeff_zero, coeff_X_mul'] at hc
  simpa [show i ∈ (m + Finsupp.single i 1).support by rw [Finsupp.mem_support_iff]; simp,
    fs_add_sub_cancel m i] using hc
private noncomputable def divVar4 {R : Type*} [CommRing R] (i : Fin 4)
    (S : Finset (Fin 4 →₀ ℕ)) (c : (Fin 4 →₀ ℕ) → R) : MvPolynomial (Fin 4) R :=
  ∑ e ∈ S, monomial (e - Finsupp.single i 1) (c e)
private lemma divVar4_props {R : Type*} [CommRing R] (i : Fin 4) {d' : ℕ}
    (S : Finset (Fin 4 →₀ ℕ)) (c : (Fin 4 →₀ ℕ) → R)
    (hS : ∀ e ∈ S, 0 < e i ∧ e.degree = d' + 1) :
    (divVar4 i S c).IsHomogeneous d' ∧
    ∀ m : Fin 4 →₀ ℕ, (X i * divVar4 i S c).coeff m = if m ∈ S then c m else 0 := by
  refine ⟨IsHomogeneous.sum _ _ _ fun e he ↦ isHomogeneous_monomial _
    (by have ⟨hi, hd⟩ := hS e he; rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hd ⊢
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        fin_cases i <;> simp at hi ⊢ <;> omega), fun m ↦ ?_⟩
  rw [coeff_X_mul']; by_cases hm : m i = 0
  · simp [show i ∉ m.support from fun h ↦ absurd hm (Finsupp.mem_support_iff.mp h),
      show m ∉ S from fun h ↦ by have := (hS m h).1; omega]
  · simp only [Finsupp.mem_support_iff.mpr hm, ↓reduceIte, divVar4]
    exact coeff_filter_monomial_sum S (fun e ↦ e - Finsupp.single i 1) c
      (m - Finsupp.single i 1) m fun e he ↦ ⟨fun h ↦ Finsupp.ext fun k ↦ by
        have hei := (hS e he).1; have hk := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) h
        simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hk
        by_cases hki : i = k; · subst hki; simp at hk; omega
        · simpa [hki] using hk, by rintro rfl; rfl⟩
private lemma exists_X_mul_of_coeff_zero {R : Type*} [CommRing R] (i : Fin 4) {d' : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous (d' + 1))
    (h0 : ∀ m : Fin 4 →₀ ℕ, m i = 0 → P.coeff m = 0) :
    ∃ Q : MvPolynomial (Fin 4) R, Q.IsHomogeneous d' ∧ X i * Q = P := by
  have hD := divVar4_props i P.support (fun e ↦ P.coeff e) fun e he ↦
    ⟨Nat.pos_of_ne_zero fun h ↦ (mem_support_iff.mp he) (h0 e h),
      by by_contra hn; exact (mem_support_iff.mp he) (hP.coeff_eq_zero hn)⟩
  refine ⟨divVar4 i P.support (fun e ↦ P.coeff e), hD.1, MvPolynomial.ext _ _ fun m ↦ ?_⟩
  rw [hD.2]; by_cases hm : m ∈ P.support; · simp [hm]
  · simp [hm, notMem_support_iff.mp hm]
private noncomputable def integVar4 {R : Type*} [CommRing R] [Algebra ℚ R]
    (i : Fin 4) (P : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  ∑ e ∈ P.support, monomial (e + Finsupp.single i 1) ((((e i + 1 : ℕ) : ℚ)⁻¹ : ℚ) • P.coeff e)
private lemma integVar4_props {R : Type*} [CommRing R] [Algebra ℚ R]
    (i : Fin 4) {d : ℕ} {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous d) :
    (integVar4 i P).IsHomogeneous (d + 1) ∧ pderiv i (integVar4 i P) = P := by
  refine ⟨IsHomogeneous.sum _ _ _ fun e he ↦ isHomogeneous_monomial _
    (by have hdeg : e.degree = d := by
          by_contra hn; exact (mem_support_iff.mp he) (hP.coeff_eq_zero hn)
        rw [map_add, hdeg, Finsupp.degree_single]), MvPolynomial.ext _ _ fun m ↦ ?_⟩
  rw [coeff_pderiv, integVar4,
    coeff_filter_monomial_sum P.support (fun e ↦ e + Finsupp.single i 1)
      (fun e ↦ (((e i + 1 : ℕ) : ℚ)⁻¹ : ℚ) • P.coeff e) (m + Finsupp.single i 1) m
      (fun _ _ ↦ add_left_inj (Finsupp.single i 1))]
  by_cases hm : m ∈ P.support
  · simp only [hm, ↓reduceIte]; simpa only [Nat.cast_add, Nat.cast_one] using
      q_inv_mul_nat_cast (Nat.add_one_ne_zero (m i)) (P.coeff m)
  · simp only [hm, ↓reduceIte, zero_mul]; exact (notMem_support_iff.mp hm).symm
private lemma elim_boundary {R : Type*} [CommRing R] [Algebra ℚ R]
    (i j a b : Fin 4) (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hab : a ≠ b)
    {d : ℕ} {h k : MvPolynomial (Fin 4) R} (hh : h.IsHomogeneous d)
    (hh0 : ∀ e : Fin 4 →₀ ℕ, e i = 0 → e j = 0 → h.coeff e = 0)
    (hcoc : X i * pderiv a h + X j * pderiv b k = 0) :
    ∃ df : MvPolynomial (Fin 4) R, df.IsHomogeneous d ∧ pderiv a df = 0 ∧
      ∀ m : Fin 4 →₀ ℕ, m j = 0 → (h - X i * pderiv b df).coeff m = 0 := by
  let S := h.support.filter fun e ↦ e j = 0 ∧ e a = 0
  let df : MvPolynomial (Fin 4) R := ∑ e ∈ S,
    monomial (e - Finsupp.single i 1 + Finsupp.single b 1)
      ((((e b + 1 : ℕ) : ℚ)⁻¹ : ℚ) • h.coeff e)
  have hS : ∀ e ∈ S, 0 < e i ∧ e a = 0 ∧ e.degree = d := fun e he ↦ by
    rw [Finset.mem_filter] at he
    exact ⟨by by_contra hn; exact (mem_support_iff.mp he.1) (hh0 e (by omega) he.2.1), he.2.2,
      by by_contra hn; exact (mem_support_iff.mp he.1) (hh.coeff_eq_zero hn)⟩
  refine ⟨df, IsHomogeneous.sum _ _ _ fun e he ↦ isHomogeneous_monomial _
    (by have ⟨hi, _, hd⟩ := hS e he; rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hd ⊢
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        fin_cases i <;> fin_cases b <;> simp at hib hi ⊢ <;> omega),
    MvPolynomial.ext _ _ fun m ↦ ?_, fun m hmj ↦ ?_⟩
  · rw [coeff_pderiv, mvp_coeff_zero, coeff_sum, Finset.sum_eq_zero, zero_mul]
    exact fun e he ↦ by
      have hne : e - Finsupp.single i 1 + Finsupp.single b 1 ≠ m + Finsupp.single a 1 := fun eq ↦ by
        have ha := congrArg (fun f : Fin 4 →₀ ℕ ↦ f a) eq
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hia, hab.symm,
          ↓reduceIte, (hS e he).2.1] at ha; omega
      simp [coeff_monomial, hne]
  · have hcoeff : (X i * pderiv b df).coeff m = if m ∈ S then h.coeff m else 0 := by
      rw [coeff_X_mul']; by_cases hm : m i = 0
      · simp [show i ∉ m.support from fun hn ↦ absurd hm (Finsupp.mem_support_iff.mp hn),
          show m ∉ S from fun hn ↦ by have := (hS m hn).1; omega]
      · simp only [Finsupp.mem_support_iff.mpr hm, ↓reduceIte, coeff_pderiv]
        rw [coeff_filter_monomial_sum S (fun e ↦ e - Finsupp.single i 1 + Finsupp.single b 1)
          (fun e ↦ (((e b + 1 : ℕ) : ℚ)⁻¹ : ℚ) • h.coeff e)
          (m - Finsupp.single i 1 + Finsupp.single b 1) m fun e he ↦ ⟨fun eq ↦ Finsupp.ext fun l ↦
            by have hei := (hS e he).1; have hl := congrArg (fun f : Fin 4 →₀ ℕ ↦ f l) eq
               simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hl
               by_cases hli : i = l; · subst hli; simp at hl; omega
               · by_cases hlb : b = l; · subst hlb; simp [hli] at hl; omega
                 · simpa [hli, hlb] using hl, by rintro rfl; rfl⟩,
          show (m - Finsupp.single i 1 : Fin 4 →₀ ℕ) b = m b by simp [hib]]
        by_cases hms : m ∈ S
        · simp only [hms, ↓reduceIte]; simpa only [Nat.cast_add, Nat.cast_one] using
            q_inv_mul_nat_cast (Nat.add_one_ne_zero (m b)) (h.coeff m)
        · simp [hms]
    rw [mvp_coeff_sub, hcoeff]; by_cases hma : m a = 0
    · by_cases hms : m ∈ h.support; · simp [S, hms, hmj, hma]
      · simp [S, hms, notMem_support_iff.mp hms]
    · simp only [S, Finset.mem_filter, hma, and_false, ↓reduceIte, sub_zero]
      set m0 : Fin 4 →₀ ℕ := m + Finsupp.single i 1 - Finsupp.single a 1
      have hce := congrArg (fun p : MvPolynomial (Fin 4) R ↦ p.coeff m0) hcoc
      have hn : (m - Finsupp.single a 1 : Fin 4 →₀ ℕ) a + 1 = m a := by simp; omega
      rw [mvp_coeff_zero, mvp_coeff_add, coeff_X_mul', coeff_X_mul'] at hce
      simp only [show i ∈ m0.support by rw [Finsupp.mem_support_iff]; simp [m0, hia.symm],
        show j ∉ m0.support by rw [Finsupp.notMem_support_iff]; simp [m0, hij, hja.symm, hmj],
        ↓reduceIte, add_zero, coeff_pderiv, show m0 - Finsupp.single i 1 = m - Finsupp.single a 1 by
          dsimp only [m0]; rw [fs_add_sub_comm m hia, fs_add_sub_cancel],
        fs_sub_add_cancel hma, show ((m - Finsupp.single a 1 : Fin 4 →₀ ℕ) a : R) + 1 = (m a : R) by
          rw [← hn, Nat.cast_add, Nat.cast_one]] at hce
      have h' := congrArg (fun r : R ↦ (((m a : ℚ)⁻¹ : ℚ) • r)) hce
      rw [smul_zero, ← smul_mul_assoc, q_inv_mul_nat_cast hma] at h'; exact h'
private lemma poincare_step {R : Type*} [CommRing R] [Algebra ℚ R]
    (i j : Fin 4) (hij : i ≠ j) {U W : MvPolynomial (Fin 4) R}
    (hrel : pderiv i U = pderiv j W) :
    let S := X i * W + X j * U
    let f := ∑ e ∈ S.support, monomial e ((((e i + e j : ℕ) : ℚ)⁻¹ : ℚ) • S.coeff e)
    pderiv i f = W := by
  intro S f; apply MvPolynomial.ext; intro m; rw [coeff_pderiv]
  set mi : Fin 4 →₀ ℕ := m + Finsupp.single i 1
  have hf : f.coeff mi = (((m i + 1 + m j : ℕ) : ℚ)⁻¹ : ℚ) • S.coeff mi := by
    have hc := coeff_filter_monomial_sum S.support id
      (fun e ↦ (((e i + e j : ℕ) : ℚ)⁻¹ : ℚ) • S.coeff e) mi mi (fun _ _ ↦ Iff.rfl)
    change (∑ e ∈ S.support, monomial (id e) _).coeff mi = _
    rw [hc, show mi i + mi j = m i + 1 + m j by simp [mi, hij]]
    by_cases hs : mi ∈ S.support; · simp [hs]
    · simp [hs, notMem_support_iff.mp hs]
  have hS : S.coeff mi * ((m i : R) + 1) = W.coeff m * ((m i + 1 + m j : ℕ) : R) := by
    rw [show S = X i * W + X j * U from rfl, mvp_coeff_add, coeff_X_mul', coeff_X_mul']
    simp only [show i ∈ mi.support by rw [Finsupp.mem_support_iff]; simp [mi],
      ↓reduceIte, show mi - Finsupp.single i 1 = m from fs_add_sub_cancel m i]
    by_cases hmj : m j = 0
    · simp only [show j ∉ mi.support by rw [Finsupp.notMem_support_iff]; simp [mi, hij, hmj],
        ↓reduceIte, add_zero, hmj]; push_cast; ring
    · simp only [show j ∈ mi.support by rw [Finsupp.mem_support_iff]; simp [mi, hij, hmj],
        ↓reduceIte]
      have hn : (m - Finsupp.single j 1 : Fin 4 →₀ ℕ) j + 1 = m j := by simp; omega
      have hc := congrArg (fun p : MvPolynomial (Fin 4) R ↦ p.coeff (m - Finsupp.single j 1)) hrel
      rw [coeff_pderiv, coeff_pderiv,
        show m - Finsupp.single j 1 + Finsupp.single i 1 = mi - Finsupp.single j 1 from
          (fs_add_sub_comm m hij).symm, fs_sub_add_cancel hmj,
        show (m - Finsupp.single j 1 : Fin 4 →₀ ℕ) i = m i by simp [hij.symm],
        show ((m - Finsupp.single j 1 : Fin 4 →₀ ℕ) j : R) + 1 = (m j : R) by
          rw [← hn, Nat.cast_add, Nat.cast_one]] at hc
      rw [add_mul, hc]; push_cast; ring
  rw [hf, smul_mul_assoc, hS, ← smul_mul_assoc, q_inv_mul_nat_cast (by omega)]
private lemma siegel_coboundary_of_proj2_zero {R : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}
    (z : siegelZ2 R d)
    (hp0 : siegelProj2 R (z.1 ![siegelUnipBasis 1, siegelUnipBasis 2]).1 = 0)
    (hp1 : siegelProj2 R (z.1 ![siegelUnipBasis 2, siegelUnipBasis 0]).1 = 0)
    (hp2 : siegelProj2 R (z.1 ![siegelUnipBasis 0, siegelUnipBasis 1]).1 = 0) :
    z ∈ siegelB2 R d := by
  set g0 := (z.1 ![siegelUnipBasis 1, siegelUnipBasis 2]).1
  set g1 := (z.1 ![siegelUnipBasis 2, siegelUnipBasis 0]).1
  set g2 := (z.1 ![siegelUnipBasis 0, siegelUnipBasis 1]).1
  have hz_eq :
      X 0 * pderiv 2 g0 + (X 0 * pderiv 3 g1 + X 1 * pderiv 2 g1) + X 1 * pderiv 3 g2 = 0 :=
    (siegelCEDiff2_eq_zero_iff z.1).mp z.2
  cases d with
  | zero =>
    have hz0 : ∀ {P : MvPolynomial (Fin 4) R}, P.IsHomogeneous 0 → siegelProj2 R P = 0 → P = 0 :=
      fun hP hp ↦ MvPolynomial.ext _ _ fun e ↦ by
        rw [mvp_coeff_zero]; by_cases hd : e.degree = 0
        · rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hd
          exact coeff_eq_zero_of_siegelProj2_eq_zero hp e (by omega) (by omega)
        · exact hP.coeff_eq_zero hd
    refine ⟨0, ?_⟩; rw [map_zero]
    exact alt2_ext_basis (Subtype.ext (hz0 (z.1 _).2 hp0).symm)
      (Subtype.ext (hz0 (z.1 _).2 hp1).symm) (Subtype.ext (hz0 (z.1 _).2 hp2).symm)
  | succ d' =>
    have hdegS : ∀ {P : MvPolynomial (Fin 4) R}, P.IsHomogeneous (d' + 1) →
        ∀ e ∈ P.support, e.degree = d' + 1 := fun hP _ he ↦ by
      by_contra hn; exact (mem_support_iff.mp he) (hP.coeff_eq_zero hn)
    have hXp : ∀ (i j : Fin 4) {P : MvPolynomial (Fin 4) R}, P.IsHomogeneous (d' + 1) →
        (X i * pderiv j P).IsHomogeneous (d' + 1) := fun i j _ hP ↦ by
      simpa only [Nat.add_sub_cancel, add_comm 1 d'] using
        (isHomogeneous_X R i).mul (IsHomogeneous.pderiv (i := j) hP)
    let SA := g1.support.filter fun e ↦ 0 < e 1
    let SB := g1.support.filter fun e ↦ e 1 = 0 ∧ 0 < e 0
    have hA := divVar4_props 1 SA (fun e ↦ g1.coeff e) fun e he ↦
      ⟨(Finset.mem_filter.mp he).2, hdegS (z.1 _).2 e (Finset.mem_filter.mp he).1⟩
    have hB := divVar4_props 0 SB (fun e ↦ -g1.coeff e) fun e he ↦
      ⟨(Finset.mem_filter.mp he).2.2, hdegS (z.1 _).2 e (Finset.mem_filter.mp he).1⟩
    have hg1_split : X 1 * divVar4 1 SA (fun e ↦ g1.coeff e) -
        X 0 * divVar4 0 SB (fun e ↦ -g1.coeff e) = g1 := MvPolynomial.ext _ _ fun m ↦ by
      rw [mvp_coeff_sub, hA.2, hB.2]; by_cases hms : m ∈ g1.support
      · by_cases hm1 : 0 < m 1; · simp [SA, SB, hms, hm1, Nat.pos_iff_ne_zero.mp hm1]
        · have hm0 : 0 < m 0 := by
            by_contra hn; exact (mem_support_iff.mp hms)
              (coeff_eq_zero_of_siegelProj2_eq_zero hp1 m (by omega) (by omega))
          simp [SA, SB, hms, show m 1 = 0 from by omega, hm0]
      · simp [SA, SB, hms, notMem_support_iff.mp hms]
    let f0_1 := integVar4 3 (divVar4 1 SA (fun e ↦ g1.coeff e))
    let f2_1 := integVar4 2 (divVar4 0 SB (fun e ↦ -g1.coeff e))
    have hf0 := integVar4_props 3 hA.1; have hf2 := integVar4_props 2 hB.1
    let h0 := g0 - (X 0 * pderiv 3 f2_1 + X 1 * pderiv 2 f2_1)
    let h2 := g2 + (X 0 * pderiv 3 f0_1 + X 1 * pderiv 2 f0_1)
    have hh0_hom : h0.IsHomogeneous (d' + 1) := (z.1 _).2.sub ((hXp 0 3 hf2.1).add (hXp 1 2 hf2.1))
    have hh2_hom : h2.IsHomogeneous (d' + 1) := (z.1 _).2.add ((hXp 0 3 hf0.1).add (hXp 1 2 hf0.1))
    have hcoc1 : X 0 * pderiv 2 h0 + X 1 * pderiv 3 h2 = 0 := by
      have hd := congrArg (fun p ↦ X 0 * pderiv 3 p + X 1 * pderiv 2 p)
        (show X 1 * pderiv 3 f0_1 - X 0 * pderiv 2 f2_1 = g1 from by rw [hf0.2, hf2.2, hg1_split])
      simp only [h0, h2, map_add, map_sub, pderiv_mul, pderiv_X_01_23, zero_mul, zero_add] at hd ⊢
      rw [pderiv_comm 2 3 f0_1] at hd; rw [pderiv_comm 2 3 f2_1]; linear_combination hz_eq + hd
    obtain ⟨df2, hdf2_hom, hdf2_d2, hh0'_div1⟩ := elim_boundary 0 1 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) hh0_hom (fun e h0' h1' ↦
        coeff_eq_zero_of_siegelProj2_eq_zero (by dsimp [h0]; rw [map_sub, hp0]; simp [siegelProj2])
          e h0' h1') hcoc1
    obtain ⟨df0, hdf0_hom, hdf0_d3, hh2'_div0⟩ := elim_boundary 1 0 3 2 (by decide) (by decide)
      (by decide) (by decide) (by decide) hh2_hom (fun e h1' h0' ↦
        coeff_eq_zero_of_siegelProj2_eq_zero (by dsimp [h2]; rw [map_add, hp2]; simp [siegelProj2])
          e h0' h1') (by rw [add_comm]; exact hcoc1)
    obtain ⟨Uneg, hUneg_hom, hUneg_eq⟩ := exists_X_mul_of_coeff_zero 1
      (hh0_hom.sub (hXp 0 3 hdf2_hom)) hh0'_div1
    obtain ⟨W, hW_hom, hW_eq⟩ := exists_X_mul_of_coeff_zero 0
      (hh2_hom.sub (hXp 1 2 hdf0_hom)) hh2'_div0
    set U := -Uneg
    have hU_eq : -X 1 * U = h0 - X 0 * pderiv 3 df2 := by
      dsimp only [U]; rw [mul_neg, neg_mul, neg_neg, hUneg_eq]
    have hcoc2 : pderiv 2 U = pderiv 3 W := by
      have hdrop : ∀ (i a b : Fin 4) (h p : MvPolynomial (Fin 4) R), i ≠ a → pderiv a p = 0 →
          pderiv a (h - X i * pderiv b p) = pderiv a h := fun i a b h p hia hp ↦ by
        rw [map_sub, pderiv_mul, pderiv_X_of_ne hia, zero_mul, zero_add, pderiv_comm a b p, hp,
          map_zero, mul_zero, sub_zero]
      have hstep : X 0 * pderiv 2 (-X 1 * U) + X 1 * pderiv 3 (X 0 * W) = 0 := by
        rw [hU_eq, hW_eq, hdrop 0 2 3 h0 df2 (by decide) hdf2_d2,
          hdrop 1 3 2 h2 df0 (by decide) hdf0_d3]; exact hcoc1
      simp only [neg_mul, map_neg, pderiv_mul, pderiv_X_01_23, zero_mul, zero_add] at hstep
      exact (sub_eq_zero.mp <| X_mul_eq_zero_imp 1 <| X_mul_eq_zero_imp 0 <| by
        linear_combination hstep).symm
    let S := X 2 * W + X 3 * U
    have hS_hom : S.IsHomogeneous (d' + 1) :=
      (show (X 2 * W).IsHomogeneous (d' + 1) by
        simpa only [add_comm 1 d'] using (isHomogeneous_X R 2).mul hW_hom).add
      (show (X 3 * U).IsHomogeneous (d' + 1) by
        simpa only [add_comm 1 d'] using (isHomogeneous_X R 3).mul hUneg_hom.neg)
    let f1 : MvPolynomial (Fin 4) R :=
      ∑ e ∈ S.support, monomial e ((((e 2 + e 3 : ℕ) : ℚ)⁻¹ : ℚ) • S.coeff e)
    have hf1_hom : f1.IsHomogeneous (d' + 1) :=
      IsHomogeneous.sum _ _ _ fun e he ↦ isHomogeneous_monomial _ (hdegS hS_hom e he)
    have hf1_d2 : pderiv 2 f1 = W := poincare_step 2 3 (by decide) hcoc2
    have hf1_d3 : pderiv 3 f1 = U := by
      have : f1 = ∑ e ∈ (X 3 * U + X 2 * W).support, monomial e
          ((((e 3 + e 2 : ℕ) : ℚ)⁻¹ : ℚ) • (X 3 * U + X 2 * W).coeff e) := by
        simp_rw [show X 3 * U + X 2 * W = S from add_comm _ _, add_comm (_ : ℕ) (_ : ℕ)]; rfl
      rw [this]; exact poincare_step 3 2 (by decide) hcoc2.symm
    obtain ⟨φ, hφ0, hφ1, hφ2⟩ := alt1_mk_basis (R := R)
      (⟨f0_1 - df0, hf0.1.sub hdf0_hom⟩ : SiegelSymPow R (d' + 1))
      ⟨f1, hf1_hom⟩ ⟨f2_1 + df2, hf2.1.add hdf2_hom⟩
    have api := siegelUnipLie_basis_api (R := R) 0 0 0
    refine ⟨φ, alt2_ext_basis (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)⟩ <;>
      (rw [ceDiff_apply.2.1, Submodule.coe_sub]; simp only [cons_val_zero, cons_val_one])
    · change _ = g0; rw [hφ1, hφ2, api.2.2.1, api.2.2.2.1, siegelUnipDeriv_apply_mat,
        siegelUnipDeriv_apply_mat]
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, map_add,
        hdf2_d2, hf1_d3]; linear_combination hU_eq
    · change _ = g1; rw [hφ0, hφ2, api.2.1, api.2.2.2.1, siegelUnipDeriv_apply_mat,
        siegelUnipDeriv_apply_mat]
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, map_add, map_sub,
        hdf0_d3, hdf2_d2, sub_zero]; rw [hf0.2, hf2.2]; exact hg1_split
    · change _ = g2; rw [hφ0, hφ1, api.2.1, api.2.2.1, siegelUnipDeriv_apply_mat,
        siegelUnipDeriv_apply_mat]
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, map_sub,
        hdf0_d3, hf1_d2, sub_zero]; linear_combination hW_eq

/-- Left-inverse identity $[\Psi(\Phi(c))] = c$ via Euler's identity and coboundary solver. -/
@[simp] theorem siegelH2ToSymPow2_left_inv {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ)
    (c : SiegelLieH2 R d) :
    Submodule.Quotient.mk (siegelSymPow2ToZ2 R d (siegelH2ToSymPow2 R d c)) = c := by
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    rw [Submodule.Quotient.eq]
    set g0 := siegelProj2 R (z.1 ![siegelUnipBasis 1, siegelUnipBasis 2]).1
    set g1 := siegelProj2 R (z.1 ![siegelUnipBasis 2, siegelUnipBasis 0]).1
    set g2 := siegelProj2 R (z.1 ![siegelUnipBasis 0, siegelUnipBasis 1]).1
    have hg : g0.IsHomogeneous d ∧ g1.IsHomogeneous d ∧ g2.IsHomogeneous d :=
      ⟨siegelProj2_isHomogeneous (z.1 _).2, siegelProj2_isHomogeneous (z.1 _).2,
       siegelProj2_isHomogeneous (z.1 _).2⟩
    have hcoc := (siegelCEDiff2_eq_zero_iff z.1).mp z.2
    have hrel01 : pderiv 1 g0 = pderiv 0 g1 ∧ pderiv 1 g1 = pderiv 0 g2 := ⟨by
      have h := congrArg (fun p ↦ siegelProj2 R (pderiv 0 p)) hcoc
      simp only [map_zero, map_add, pderiv_mul, pderiv_X_self, one_mul,
        pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0), zero_mul, zero_add, map_mul,
        siegelProj2, aeval_X, cons_val_zero, cons_val_one, add_zero] at h
      change siegelProj2 R (pderiv 2 _) + siegelProj2 R (pderiv 3 _) = 0 at h
      rw [(siegelProj2_and_lift2_pderiv.1 _).2, (siegelProj2_and_lift2_pderiv.1 _).1] at h
      exact eq_of_sub_eq_zero (by linear_combination -h), by
      have h := congrArg (fun p ↦ siegelProj2 R (pderiv 1 p)) hcoc
      simp only [map_zero, map_add, pderiv_mul, pderiv_X_self, one_mul,
        pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1), zero_mul, zero_add, map_mul,
        siegelProj2, aeval_X, cons_val_zero, cons_val_one, add_zero] at h
      change siegelProj2 R (pderiv 2 _) + siegelProj2 R (pderiv 3 _) = 0 at h
      rw [(siegelProj2_and_lift2_pderiv.1 _).2, (siegelProj2_and_lift2_pderiv.1 _).1] at h
      exact eq_of_sub_eq_zero (by linear_combination -h)⟩
    set H : MvPolynomial (Fin 2) R := X 0 ^ 2 * g0 + 2 * X 0 * X 1 * g1 + X 1 ^ 2 * g2
    have hd2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) R) = 0 := fun i ↦ by
      rw [show (2 : MvPolynomial (Fin 2) R) = C 2 from (map_ofNat _ 2).symm, pderiv_C]
    have hH0 : pderiv 0 H = ((d + 2 : ℕ) : R) • (X 0 * g0 + X 1 * g1) := by
      have he0 := euler_fin2 hg.1; have he1 := euler_fin2 hg.2.1
      dsimp only [H]; simp only [map_add, pderiv_mul, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hd2 0, Algebra.smul_def, algebraMap_eq,
        Nat.cast_add, Nat.cast_ofNat, map_ofNat] at he0 he1 ⊢
      linear_combination X 0 * he0 + X 1 * he1 - X 0 * X 1 * hrel01.1 - X 1 ^ 2 * hrel01.2
    have hH1 : pderiv 1 H = ((d + 2 : ℕ) : R) • (X 0 * g1 + X 1 * g2) := by
      have he1 := euler_fin2 hg.2.1; have he2 := euler_fin2 hg.2.2
      dsimp only [H]; simp only [map_add, pderiv_mul, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hd2 1, Algebra.smul_def, algebraMap_eq,
        Nat.cast_add, Nat.cast_ofNat, map_ofNat] at he1 he2 ⊢
      linear_combination X 0 * he1 + X 1 * he2 + X 0 ^ 2 * hrel01.1 + X 0 * X 1 * hrel01.2
    have hstep_lin : ∀ (i j : Fin 2), i ≠ j → ∀ (p q : MvPolynomial (Fin 2) R),
        p.IsHomogeneous d → pderiv j p = pderiv i q →
        pderiv i (((d + 2 : ℕ) : R) • (X i * p + X j * q)) = (((d + 2) * (d + 1) : ℕ) : R) • p :=
      fun i j hij p q hp hrel ↦ by
        rw [(pderiv i).map_smul, map_add, pderiv_mul, pderiv_mul, pderiv_X_self,
          pderiv_X_of_ne hij.symm, one_mul, zero_mul, zero_add, ← hrel]
        have hsum : X i * pderiv i p + X j * pderiv j p = (d : R) • p := by
          have hep := euler_fin2 hp
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hep |
            (rw [add_comm]; exact hep)
        simp only [Algebra.smul_def, algebraMap_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat, map_mul, map_add, map_one, map_ofNat] at hsum ⊢
        linear_combination (C (d : R) + 2) * hsum
    have hsc : ∀ (i j : Fin 2) (g : MvPolynomial (Fin 2) R),
        pderiv i (pderiv j H) = (((d + 2) * (d + 1) : ℕ) : R) • g →
        pderiv i (pderiv j (siegelZ2ToSymPow2 R d z).1) = g := fun i j g h ↦ by
      change pderiv i (pderiv j ((((((d + 2) * (d + 1) : ℕ) : ℚ)⁻¹ : ℚ) • H))) = g
      rw [Derivation.map_smul_of_tower, Derivation.map_smul_of_tower, h]
      exact q_inv_nat_smul (by positivity) g
    set f := siegelSymPow2ToZ2 R d (siegelZ2ToSymPow2 R d z); set b := siegelUnipBasis (R := R)
    have hb := siegelSymPow2ToZ2_basis d (siegelZ2ToSymPow2 R d z)
    exact siegel_coboundary_of_proj2_zero _
      (by change siegelProj2 R ((f.1 ![b 1, b 2]).1 - (z.1 ![b 1, b 2]).1) = 0
          rw [map_sub, hb.1, siegelProj2_lift2,
            hsc 0 0 g0 (hH0 ▸ hstep_lin 0 1 (by decide) g0 g1 hg.1 hrel01.1)]; exact sub_self g0)
      (by change siegelProj2 R ((f.1 ![b 2, b 0]).1 - (z.1 ![b 2, b 0]).1) = 0
          rw [map_sub, hb.2.1, siegelProj2_lift2,
            hsc 0 1 g1 (hH1 ▸ hstep_lin 0 1 (by decide) g1 g2 hg.2.1 hrel01.2)]; exact sub_self g1)
      (by change siegelProj2 R ((f.1 ![b 0, b 1]).1 - (z.1 ![b 0, b 1]).1) = 0
          rw [map_sub, hb.2.2, siegelProj2_lift2, hsc 1 1 g2 (by
            rw [hH1, add_comm (X 0 * g1)]
            exact hstep_lin 1 0 (by decide) g2 g1 hg.2.2 hrel01.2.symm)]; exact sub_self g2)

/-- **Explicit Siegel-Parabolic Kostant $H^2$-Isomorphism**:
$H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, \mathrm{Sym}^d(R^4)) \simeq_R \mathrm{Sym}^{d + 2}(R^2)$. -/
@[expose] noncomputable def siegelH2EquivSymPow (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    SiegelLieH2 R d ≃ₗ[R] SiegelSymPow2 R (d + 2) :=
  LinearEquiv.ofLinearMap (siegelH2ToSymPow2 R d)
    ((Submodule.mkQ (siegelB2 R d)).comp (siegelSymPow2ToZ2 R d))
    (LinearMap.ext (siegelH2ToSymPow2_right_inv d)) (LinearMap.ext (siegelH2ToSymPow2_left_inv d))
private lemma gl2_inv_entries {R : Type*} [CommRing R] (A : GeneralLinearGroup (Fin 2) R) :
    (A⁻¹).1 0 0 = ((A.det⁻¹ : Rˣ) : R) * A.1 1 1 ∧
    (A⁻¹).1 0 1 = -(((A.det⁻¹ : Rˣ) : R) * A.1 0 1) ∧
    (A⁻¹).1 1 0 = -(((A.det⁻¹ : Rˣ) : R) * A.1 1 0) ∧
    (A⁻¹).1 1 1 = ((A.det⁻¹ : Rˣ) : R) * A.1 0 0 ∧
    ((A.det⁻¹ : Rˣ) : R) * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) = 1 := by
  set Δi : R := ((A.det⁻¹ : Rˣ) : R)
  have hdi : Δi * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) = 1 := by
    rw [← det_fin_two A.1]; exact Units.inv_mul A.det
  have hmul : A.1 * (A⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel A)
  have he : ∀ i j : Fin 2, A.1 i 0 * (A⁻¹).1 0 j + A.1 i 1 * (A⁻¹).1 1 j = (1 : Matrix _ _ R) i j :=
    fun i j ↦ by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul i) j
  have e00 := he 0 0; have e01 := he 0 1; have e10 := he 1 0; have e11 := he 1 1
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at e00 e01 e10 e11
  refine ⟨by linear_combination Δi * A.1 1 1 * e00 - Δi * A.1 0 1 * e10 - (A⁻¹).1 0 0 * hdi,
    by linear_combination Δi * A.1 1 1 * e01 - Δi * A.1 0 1 * e11 - (A⁻¹).1 0 1 * hdi,
    by linear_combination -Δi * A.1 1 0 * e00 + Δi * A.1 0 0 * e10 - (A⁻¹).1 1 0 * hdi,
    by linear_combination -Δi * A.1 1 0 * e01 + Δi * A.1 0 0 * e11 - (A⁻¹).1 1 1 * hdi, hdi⟩
private lemma siegelProj2_leviAct {R : Type*} [CommRing R] {d : ℕ}
    (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (P : SiegelSymPow R d) :
    siegelProj2 R (siegelSymPowAct (siegelLeviGL A ν).1 P).1 =
      (((ν : R) * ((A.det⁻¹ : Rˣ) : R)) ^ d) • siegelMat2AlgHom A.1 (siegelProj2 R P.1) := by
  set c : R := (ν : R) * ((A.det⁻¹ : Rˣ) : R); have hinv := gl2_inv_entries A
  have hgen : ∀ i : Fin 4, siegelProj2 R (siegelMatAlgHom (siegelLeviGL A ν).1 (X i)) =
      c • siegelMat2AlgHom A.1 (siegelProj2 R (X i)) := fun i ↦ by
    rw [(siegelMatAlgHom_X_and_C _).1, siegelLeviGL_val_entries]
    simp only [Fin.sum_univ_four, map_add, map_mul, siegelProj2, aeval_C, aeval_X, algebraMap_eq]
    match i with
    | 0 | 1 =>
      simp only [of_apply, cons_val_zero, cons_val_one, cons_val_two, cons_val_three, head_cons,
        tail_cons, map_zero, Algebra.smul_def, algebraMap_eq]; ring
    | 2 | 3 =>
      dsimp only [c]; simp only [of_apply, cons_val_zero, cons_val_one, cons_val_two,
        cons_val_three, head_cons, tail_cons, map_neg, (siegelMat2AlgHom_X_and_C A.1).1,
        Fin.sum_univ_two, Algebra.smul_def, algebraMap_eq, hinv.1, hinv.2.1, hinv.2.2.1,
        hinv.2.2.2.1, map_mul]; ring
  change siegelProj2 R (siegelMatAlgHom (siegelLeviGL A ν).1 P.1) = _
  rw [as_sum P.1]; simp only [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : e.degree = d := by by_contra hn; exact (mem_support_iff.mp he) (P.2.coeff_eq_zero hn)
  have hcd : (C c : MvPolynomial (Fin 2) R) ^ d =
      C c ^ e 0 * C c ^ e 1 * C c ^ e 2 * C c ^ e 3 := by
    have hd : d = e 0 + e 1 + e 2 + e 3 := by rw [← hdeg, Finsupp.degree_eq_sum, Fin.sum_univ_four]
    rw [hd, pow_add, pow_add, pow_add]
  have hC : siegelProj2 R (C (P.1.coeff e)) = C (P.1.coeff e) := aeval_C _ _
  rw [monomial4_eq_C_mul_pows e (P.1.coeff e)]
  simp only [map_mul, map_pow, hgen, (siegelMatAlgHom_X_and_C _).2, hC,
    (siegelMat2AlgHom_X_and_C _).2, Algebra.smul_def, algebraMap_eq, mul_pow]
  rw [hcd]; ring
private lemma leviAd_minors {R : Type*} [CommRing R] (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) :
    let t0 := (siegelLeviAd A⁻¹ ν⁻¹ (siegelUnipBasis 0)).1
    let t1 := (siegelLeviAd A⁻¹ ν⁻¹ (siegelUnipBasis 1)).1
    let t2 := (siegelLeviAd A⁻¹ ν⁻¹ (siegelUnipBasis 2)).1
    let s : R := (ν : R) ^ 2 * ((A.det⁻¹ : Rˣ) : R) ^ 3
    let a := A.1 0 0; let b := A.1 0 1; let c := A.1 1 0; let dA := A.1 1 1
    ((t1 0 3 * t2 1 3 - t1 1 3 * t2 0 3 = s * (a * a) ∧
      t1 1 3 * t2 0 2 - t1 0 2 * t2 1 3 = s * (2 * a * b) ∧
      t1 0 2 * t2 0 3 - t1 0 3 * t2 0 2 = s * (b * b)) ∧
     (t2 0 3 * t0 1 3 - t2 1 3 * t0 0 3 = s * (a * c) ∧
      t2 1 3 * t0 0 2 - t2 0 2 * t0 1 3 = s * (a * dA + b * c) ∧
      t2 0 2 * t0 0 3 - t2 0 3 * t0 0 2 = s * (b * dA)) ∧
     (t0 0 3 * t1 1 3 - t0 1 3 * t1 0 3 = s * (c * c) ∧
      t0 1 3 * t1 0 2 - t0 0 2 * t1 1 3 = s * (2 * c * dA) ∧
      t0 0 2 * t1 0 3 - t0 0 3 * t1 0 2 = s * (dA * dA))) := by
  intro t0 t1 t2 s a b c dA
  have hinv := gl2_inv_entries A; have api := siegelUnipLie_basis_api (R := R)
  have hT0 := siegelLeviAd_apply_mat A⁻¹ ν⁻¹ (1 : R) 0 0
  have hT1 := siegelLeviAd_apply_mat A⁻¹ ν⁻¹ (0 : R) 1 0
  have hT2 := siegelLeviAd_apply_mat A⁻¹ ν⁻¹ (0 : R) 0 1
  rw [show (((ν⁻¹)⁻¹ : Rˣ) : R) = (ν : R) by simp] at hT0 hT1 hT2; dsimp only [t0, t1, t2]
  rw [(api 0 0 0).2.1, (api 0 0 0).2.2.1, (api 0 0 0).2.2.2.1, hT0, hT1, hT2]
  simp only [(api _ _ _).2.2.2.2.1, (api _ _ _).2.2.2.2.2.1, (api _ _ _).2.2.2.2.2.2,
    hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1]
  have hdi := hinv.2.2.2.2
  exact ⟨⟨by linear_combination s * (a * a) * hdi, by linear_combination s * (2 * a * b) * hdi,
      by linear_combination s * (b * b) * hdi⟩,
    ⟨by linear_combination s * (a * c) * hdi, by linear_combination s * (a * dA + b * c) * hdi,
      by linear_combination s * (b * dA) * hdi⟩,
    ⟨by linear_combination s * (c * c) * hdi, by linear_combination s * (2 * c * dA) * hdi,
      by linear_combination s * (dA * dA) * hdi⟩⟩

/-- **Exact $M_{P_{\mathrm{Si}}}$-Equivariance of `siegelH2EquivSymPow`**:
$\Phi(m(A, \nu) \cdot c) = \nu^{d + 2} (\det A)^{-(d + 3)} \mathrm{Sym}^{d + 2}(A)(\Phi(c))$. -/
theorem siegelH2EquivSymPow_equivariant {R : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}
    (A : GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (c : SiegelLieH2 R d) :
    siegelH2EquivSymPow R d (siegelH2Act A ν c) =
      ((ν : R) ^ (d + 2) * ((A.det⁻¹ : Rˣ) : R) ^ (d + 3)) •
        siegelSymPow2Act A.1 (siegelH2EquivSymPow R d c) := by
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    apply Subtype.ext; set b := siegelUnipBasis (R := R); set T := siegelLeviAd A⁻¹ ν⁻¹
    set p0 := siegelProj2 R (z.1 ![b 1, b 2]).1; set p1 := siegelProj2 R (z.1 ![b 2, b 0]).1
    set p2 := siegelProj2 R (z.1 ![b 0, b 1]).1
    have hstep : ∀ i j : Fin 3,
        siegelProj2 R (siegelSymPowAct (siegelLeviGL A ν).1 (z.1 fun t ↦ T (![b i, b j] t))).1 =
        (((ν : R) * ((A.det⁻¹ : Rˣ) : R)) ^ d) • siegelMat2AlgHom A.1
          (C ((T (b i)).1 0 3 * (T (b j)).1 1 3 - (T (b i)).1 1 3 * (T (b j)).1 0 3) * p0 +
           C ((T (b i)).1 1 3 * (T (b j)).1 0 2 - (T (b i)).1 0 2 * (T (b j)).1 1 3) * p1 +
           C ((T (b i)).1 0 2 * (T (b j)).1 0 3 - (T (b i)).1 0 3 * (T (b j)).1 0 2) * p2) :=
      fun i j ↦ by
        rw [show (fun t : Fin 2 ↦ T (![b i, b j] t)) = ![T (b i), T (b j)] from by
            ext t; fin_cases t <;> rfl, siegelProj2_leviAct, alt2_basis_decomp z.1]
        congr 2; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_mul,
          Algebra.smul_def, algebraMap_eq, siegelProj2, aeval_C]; rfl
    have hqsmul : ∀ (q : ℚ) (F : MvPolynomial (Fin 2) R),
        siegelMat2AlgHom A.1 (q • F) = q • siegelMat2AlgHom A.1 F := fun q F ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Fin 2) R), AlgHom.commutes]
    change (((((d + 2) * (d + 1) : ℕ) : ℚ)⁻¹ : ℚ) •
        (X 0 ^ 2 * siegelProj2 R (siegelSymPowAct (siegelLeviGL A ν).1
            (z.1 fun t ↦ T (![b 1, b 2] t))).1 +
         2 * X 0 * X 1 * siegelProj2 R (siegelSymPowAct (siegelLeviGL A ν).1
            (z.1 fun t ↦ T (![b 2, b 0] t))).1 +
         X 1 ^ 2 * siegelProj2 R (siegelSymPowAct (siegelLeviGL A ν).1
            (z.1 fun t ↦ T (![b 0, b 1] t))).1)) =
      ((ν : R) ^ (d + 2) * ((A.det⁻¹ : Rˣ) : R) ^ (d + 3)) •
        siegelMat2AlgHom A.1 ((((((d + 2) * (d + 1) : ℕ) : ℚ)⁻¹ : ℚ) •
          (X 0 ^ 2 * p0 + 2 * X 0 * X 1 * p1 + X 1 ^ 2 * p2)))
    rw [hqsmul, smul_comm (((ν : R) ^ (d + 2) * ((A.det⁻¹ : Rˣ) : R) ^ (d + 3)))]; congr 1
    have hm := leviAd_minors A ν
    rw [hstep 1 2, hstep 2 0, hstep 0 1, hm.1.1, hm.1.2.1, hm.1.2.2, hm.2.1.1, hm.2.1.2.1,
      hm.2.1.2.2, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
    simp only [map_add, map_mul, map_pow, map_ofNat, (siegelMat2AlgHom_X_and_C A.1).1,
      (siegelMat2AlgHom_X_and_C A.1).2, Fin.sum_univ_two, Algebra.smul_def, algebraMap_eq,
      mul_pow, pow_add]; ring
private lemma gl2_neg_one_det_inv (R : Type*) [CommRing R] :
    ((-1 : GeneralLinearGroup (Fin 2) R).det⁻¹ : Rˣ) = 1 := by
  rw [inv_eq_one]; apply Units.ext; change (-1 : Matrix (Fin 2) (Fin 2) R).det = 1
  simp [det_fin_two]
private lemma unit_inv_pow_cancel {R : Type*} [CommRing R] (u : Rˣ) {a b c : ℕ} (h : a = c + b) :
    ((u⁻¹ : Rˣ) : R) ^ a * (u : R) ^ b = ((u⁻¹ : Rˣ) : R) ^ c := by
  rw [h, pow_add, mul_assoc, ← mul_pow, Units.inv_mul u, one_pow, mul_one]

/-- **Regular-Weight $(2m + 2, 3)$ Kostant $H^2$ Package**: isomorphism with
$\mathrm{Sym}^{2m + 1}(R^2)$, central $-I_2$ sign $-1$, and Satake torus eigenvalues
$t_1^{-1 - k} t_2^{k - (2m + 2)}$. -/
theorem siegelH2_regWeight_props {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} (hm : 1 ≤ m) :
    (Nonempty (SiegelLieH2 R (2 * m - 1) ≃ₗ[R] SiegelSymPow2 R (2 * m + 1))) ∧
    (∀ c : SiegelLieH2 R (2 * m - 1),
      siegelH2Act (-1 : GeneralLinearGroup (Fin 2) R) 1 c = -c) ∧
    (∀ (t₁ t₂ : Rˣ) (k : Fin (2 * m + 2)),
      let A : GeneralLinearGroup (Fin 2) R :=
        { val := diagonal ![(t₁ : R), (t₂ : R)]
          inv := diagonal ![((t₁⁻¹ : Rˣ) : R), ((t₂⁻¹ : Rˣ) : R)]
          val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
          inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
      let e_k : SiegelLieH2 R (2 * m - 1) :=
        (siegelH2EquivSymPow R (2 * m - 1)).symm
          ((siegelSymPow2CoordEquiv R (2 * m - 1 + 2)).symm (Pi.single ⟨k.1, by omega⟩ 1))
      siegelH2Act A 1 e_k =
        (((t₁⁻¹ : Rˣ) : R) ^ (1 + k.1) * ((t₂⁻¹ : Rˣ) : R) ^ (2 * m + 2 - k.1)) • e_k) := by
  have hd : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  have hd3 : 2 * m - 1 + 3 = 2 * m + 2 := by omega
  refine ⟨⟨hd ▸ siegelH2EquivSymPow R (2 * m - 1)⟩, fun c ↦ ?_, fun t₁ t₂ k ↦ ?_⟩
  · apply (siegelH2EquivSymPow R (2 * m - 1)).injective
    rw [siegelH2EquivSymPow_equivariant, map_neg, gl2_neg_one_det_inv, Units.val_one, one_pow,
      one_pow, mul_one, one_smul]
    change siegelSymPow2Act (-1 : Matrix (Fin 2) (Fin 2) R) _ = _
    have hp : (-1 : R) ^ (2 * m - 1 + 2) = -1 := by rw [hd, pow_succ, pow_mul]; norm_num
    rw [(siegelSymPow2Act_neg_one_and_diag (2 * m - 1 + 2)).1, hp]
    exact Subtype.ext (neg_one_smul R _)
  · intro A e_k; apply (siegelH2EquivSymPow R (2 * m - 1)).injective
    rw [siegelH2EquivSymPow_equivariant, map_smul]; dsimp only [e_k]
    rw [LinearEquiv.apply_symm_apply]
    have hdetA : ((A.det⁻¹ : Rˣ) : R) = ((t₁⁻¹ : Rˣ) : R) * ((t₂⁻¹ : Rˣ) : R) := by
      have hA : A.det = t₁ * t₂ := Units.ext <| by change (diagonal ![(t₁ : R), (t₂ : R)]).det = _
                                                   simp
      rw [hA, _root_.mul_inv_rev, Units.val_mul, mul_comm]
    rw [Units.val_one, one_pow, one_mul, hdetA,
      congrArg (fun n ↦ (((t₁⁻¹ : Rˣ) : R) * ((t₂⁻¹ : Rˣ) : R)) ^ n) hd3]
    change (((t₁⁻¹ : Rˣ) : R) * ((t₂⁻¹ : Rˣ) : R)) ^ (2 * m + 2) •
        siegelSymPow2Act (diagonal ![(t₁ : R), (t₂ : R)]) _ = _
    rw [(siegelSymPow2Act_neg_one_and_diag (2 * m - 1 + 2)).2, smul_smul]; congr 1
    have h1 := unit_inv_pow_cancel t₁ (a := 2 * m + 2) (b := 2 * m - 1 + 2 - k.1)
      (c := 1 + k.1) (by omega)
    have h2 := unit_inv_pow_cancel t₂ (a := 2 * m + 2) (b := k.1) (c := 2 * m + 2 - k.1) (by omega)
    rw [mul_pow]; linear_combination
      ((t₂⁻¹ : Rˣ) : R) ^ (2 * m + 2) * (t₂ : R) ^ k.1 * h1 + ((t₁⁻¹ : Rˣ) : R) ^ (1 + k.1) * h2

/-- Exact rank $\mathrm{finrank}_R\,H^2(\mathfrak{u}_{P_{\mathrm{Si}}}, V_{2m - 1, 0}) = 2m + 2$. -/
theorem siegelH2_regWeight_finrank (R : Type*) [CommRing R] [Algebra ℚ R]
    [StrongRankCondition R] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank R (SiegelLieH2 R (2 * m - 1)) = 2 * m + 2 := by
  rw [(siegelH2EquivSymPow R (2 * m - 1)).finrank_eq, siegelSymPow2_finrank]; omega
end KostantH2Isomorphism

/-! ### 4. Zero-Hypothesis Ground Realizations and Drop-One Sharpness -/

section GroundAndSharpness
private lemma siegelH2_basis0_ne_zero (d : ℕ) :
    (siegelH2EquivSymPow ℚ d).symm
      ((siegelSymPow2CoordEquiv ℚ (d + 2)).symm (Pi.single (0 : Fin (d + 2 + 1)) (1 : ℚ))) ≠ 0 :=
  fun hc ↦ by
    have h0 := congrArg (fun x ↦ siegelSymPow2CoordEquiv ℚ (d + 2) (siegelH2EquivSymPow ℚ d x) 0) hc
    simp at h0

/-- **Ground Realization at $m = 1$** ($V_{1, 0}$, $H^2 \simeq \mathrm{Sym}^3$, $\Gamma_B(3)$). -/
theorem siegelWeyl_ground_m1 :
    Module.finrank ℚ (SiegelWeylMod ℚ 1) = 4 ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 2) (bndCohomAlgWeight (bndCohomRegWeight 1)) =
      ![-1, -4] ∧ siegelKostantEllipticWeight (bndCohomRegWeight 1) 2 = 5 ∧
    Module.finrank ℚ (SiegelLieH2 ℚ 1) = 4 ∧
    (∃ c : SiegelLieH2 ℚ 1, c ≠ 0 ∧
      siegelH2Act (-1 : GeneralLinearGroup (Fin 2) ℚ) 1 c = -c) ∧
    (∀ (γ : Sp4Block ℤ), IsGammaBorelSiegel 3 γ → ∀ P ∈ siegelSymPowLattice ℤ ℚ 1,
      siegelSymPowAct ((sp4BlockToMat4 γ).map (Int.castRingHom ℚ)) P ∈
        siegelSymPowLattice ℤ ℚ 1) :=
  ⟨by rw [siegelWeylMod_finrank ℚ (le_rfl : 1 ≤ 1)]; decide,
   by simpa using (bndCohom_shiftedAct_siegel_regWeight 1).2.2.1, rfl,
   by simpa using siegelH2_regWeight_finrank ℚ (le_rfl : 1 ≤ 1),
   ⟨_, siegelH2_basis0_ne_zero 1, (siegelH2_regWeight_props (R := ℚ) (le_rfl : 1 ≤ 1)).2.1 _⟩,
   fun γ hγ ↦ (siegelSymPowLattice_stable_gammaBorel_and_deltaBorel ℤ ℚ 1).2.2 3 γ (Or.inl hγ)⟩

/-- **Ground Realization at $m = 2$** ($V_{3, 0}$, $\dim 20$, $H^2 \simeq \mathrm{Sym}^5$). -/
theorem siegelWeyl_ground_m2 :
    Module.finrank ℚ (SiegelWeylMod ℚ 2) = 20 ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 2) (bndCohomAlgWeight (bndCohomRegWeight 2)) =
      ![-1, -6] ∧ siegelKostantEllipticWeight (bndCohomRegWeight 2) 2 = 7 ∧
    Module.finrank ℚ (SiegelLieH2 ℚ 3) = 6 ∧
    (∃ c : SiegelLieH2 ℚ 3, c ≠ 0 ∧
      siegelH2Act (-1 : GeneralLinearGroup (Fin 2) ℚ) 1 c = -c) :=
  ⟨by rw [siegelWeylMod_finrank ℚ (by decide : 1 ≤ 2)]; decide,
   by simpa using (bndCohom_shiftedAct_siegel_regWeight 2).2.2.1, rfl,
   by simpa using siegelH2_regWeight_finrank ℚ (by decide : 1 ≤ 2),
   ⟨_, siegelH2_basis0_ne_zero 3, (siegelH2_regWeight_props (R := ℚ) (by decide : 1 ≤ 2)).2.1 _⟩⟩

/-- **Drop-One Sharpness Refutations**: $m = 0$ irregular weight and $d = 2k$ even parity. -/
theorem siegelWeyl_sharpness_m0_and_even_parity (k : ℕ) :
    ¬ ((bndCohomRegWeight 0).k2 ≤ (bndCohomRegWeight 0).k1) ∧
    bndCohomAlgWeight (bndCohomRegWeight 0) 0 < 0 ∧
    Module.finrank ℚ (SiegelWeylMod ℚ 0) ≠ Nat.choose (2 * 0 + 2) 3 ∧
    (∀ c : SiegelLieH2 ℚ (2 * k),
      siegelH2Act (-1 : GeneralLinearGroup (Fin 2) ℚ) 1 c = c) ∧
    (∃ c : SiegelLieH2 ℚ (2 * k), c ≠ 0 ∧
      siegelH2Act (-1 : GeneralLinearGroup (Fin 2) ℚ) 1 c ≠ -c) := by
  have heven : ∀ c : SiegelLieH2 ℚ (2 * k),
      siegelH2Act (-1 : GeneralLinearGroup (Fin 2) ℚ) 1 c = c := fun c ↦ by
    apply (siegelH2EquivSymPow ℚ (2 * k)).injective
    rw [siegelH2EquivSymPow_equivariant, gl2_neg_one_det_inv, Units.val_one, one_pow, one_pow,
      mul_one, one_smul]
    change siegelSymPow2Act (-1 : Matrix (Fin 2) (Fin 2) ℚ) _ = _
    have hp : (-1 : ℚ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) from by omega, pow_mul]; norm_num
    rw [(siegelSymPow2Act_neg_one_and_diag (2 * k + 2)).1, hp, one_smul]
  refine ⟨by decide, by decide, ?_, heven, ?_⟩
  · change Module.finrank ℚ (SiegelSymPow ℚ 0) ≠ Nat.choose 2 3
    rw [siegelSymPow_finrank]; decide
  · refine ⟨_, siegelH2_basis0_ne_zero (2 * k), ?_⟩; rw [heven]; intro hneg
    have h0 := congrArg (fun x : SiegelLieH2 ℚ (2 * k) ↦ (2⁻¹ : ℚ) • x)
      (add_eq_zero_iff_eq_neg.mpr hneg)
    rw [← two_smul ℚ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul,
      smul_zero] at h0; exact siegelH2_basis0_ne_zero (2 * k) h0
end GroundAndSharpness
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
