/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelThetaLift

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yoshida Theta Lift, Representation-Number Fourier Formula, Hecke Equivariance, and Cuspidality

Standalone textbook development of the Yoshida theta lift from pairs $(f, g)$ of automorphic forms
on a definite quaternion algebra $B$ (corresponding via Jacquet--Langlands to elliptic cusp forms)
to genus-$2$ Siegel modular forms of degree $2$, built solely over Mathlib and `SiegelThetaLift`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `yoshidaThetaQuatNorm`, `yoshidaThetaQuatQuadForm`, `yoshidaThetaQuatTwoSided`,
  `yoshidaThetaQuatIsometry`: reduced norm on a definite quaternion algebra
  $B = \mathbb{H}[R, a, 0, b]$, quaternary quadratic form, and orthogonal action of
  $B^\times \times B^\times$.
* `YoshidaThetaBrandtSpace`, `yoshidaThetaMass`, `yoshidaThetaBrandtInner`,
  `yoshidaThetaCuspSubspace`, `yoshidaThetaBrandtMat`, `yoshidaThetaBrandtOp`: Brandt ideal-class
  automorphic space, Eichler mass, Hermitian Brandt pairing, cuspidal subspace, and Brandt
  Hecke operators $B(n)$.
* `yoshidaThetaCoeff`, `yoshidaThetaToricPeriod`, `yoshidaThetaHeckeT`, `yoshidaThetaHeckeT1`,
  `yoshidaThetaEllipticEulerPoly`, `yoshidaThetaSpinorEulerPoly`,
  `yoshidaThetaPartialSpinorL`, `yoshidaThetaPartialEllipticL`: Yoshida Fourier coefficients,
  Waldspurger--Böcherer toric periods, $T(p)$ and $T_1(p^2)$ Hecke operators, and $L$-factors.

## Main results

* `yoshidaTheta_quatNorm_mul`, `yoshidaTheta_quatNorm_pos_of_ne_zero`,
  `yoshidaTheta_quatTwoSided_norm`: multiplicativity, positive definiteness, and similitude
  property of the quaternion reduced norm.
* `yoshidaTheta_brandtInner_self_pos_iff`, `yoshidaTheta_brandtOp_selfAdjoint`,
  `yoshidaTheta_brandtOp_eigenval_real`, `yoshidaTheta_brandtOp_ortho_of_ne_eigenval`:
  Hermitian positivity, self-adjointness of Brandt operators, reality of eigenvalues, and
  orthogonality of distinct eigenspaces.
* `yoshidaTheta_coeff_zero`, `yoshidaTheta_coeff_diagZero_eq_brandtInner`,
  `yoshidaTheta_cuspidal_of_ne_eigenval`, `yoshidaTheta_diag_noncuspidal_of_self`,
  `yoshidaTheta_coeff_toricPeriod_factor`: exact boundary/Siegel-$\Phi$ formula, cuspidality
  criterion when $f \neq g$, non-cuspidality sharpness for $f = g$, and Waldspurger--Böcherer
  period factorization.
* `yoshidaTheta_heckeT_eigen`, `yoshidaTheta_heckeT1_eigen`,
  `yoshidaTheta_spinorEulerPoly_factor`, `yoshidaTheta_partialSpinorL_factor`,
  `yoshidaTheta_spinorEulerPoly_palindromic`, `yoshidaTheta_ramanujan_preserved`: Hecke
  equivariance for $T(p)$ and $T_1(p^2)$, spinor $L$-factor factorization
  $L_{\mathrm{spin}}(s, Y(f, g)) = L(s, f) L(s, g)$, functional equation, and temperedness.
* `yoshidaTheta_ground_twoClass_cuspidal`, `yoshidaTheta_ground_spinor_factor_p2`: concrete
  zero-hypothesis ground realizations and sharpness checks.

## References

* H. Yoshida, *Siegel's modular forms and the arithmetic of quadratic forms*, Invent. Math.
  **60** (1980), 193--248, doi:10.1007/bf01390016.
* S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen II*, Math. Z.
  **189** (1985), 81--110, doi:10.1007/bf01246946.
* J.-L. Waldspurger, *Sur les valeurs de certaines fonctions $L$ automorphes en leur centre de
  symétrie*, Compositio Math. **54** (1985), 173--242.
* B. Roberts, *Global $L$-packets for $\mathrm{GSp}(2)$ and theta lifts*, Doc. Math. **6**
  (2001), 247--314, doi:10.4171/dm/104.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Definite Quaternion Algebras, Reduced Norm, and Orthogonal Action -/

section DefiniteQuaternion

variable {R : Type*} [CommRing R]

/-- Reduced norm $N(q) = q_0^2 - a q_1^2 - b q_2^2 + a b q_3^2$ on the quaternion algebra
$B = \mathbb{H}[R, a, 0, b]$ with $i^2 = a$, $j^2 = b$, $i j = -j i$. -/
@[expose]
def yoshidaThetaQuatNorm (a b : R) (q : QuaternionAlgebra R a 0 b) : R :=
  q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2

/-- Reduced norm coincides with $(q \bar{q})_{\mathrm{re}}$ on $\mathbb{H}[R, a, 0, b]$. -/
theorem yoshidaTheta_quatNorm_eq_re_mul_star (a b : R) (q : QuaternionAlgebra R a 0 b) :
    yoshidaThetaQuatNorm a b q = (q * star q).re := by
  simp only [yoshidaThetaQuatNorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- Conjugation invariance $N(\bar{q}) = N(q)$ of the quaternion reduced norm. -/
@[simp]
theorem yoshidaTheta_quatNorm_star (a b : R) (q : QuaternionAlgebra R a 0 b) :
    yoshidaThetaQuatNorm a b (star q) = yoshidaThetaQuatNorm a b q := by
  simp only [yoshidaThetaQuatNorm, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- **Exact Multiplicativity of the Quaternion Reduced Norm**:
$N(q_1 q_2) = N(q_1) N(q_2)$ over any commutative ring $R$. -/
@[simp]
theorem yoshidaTheta_quatNorm_mul (a b : R) (q₁ q₂ : QuaternionAlgebra R a 0 b) :
    yoshidaThetaQuatNorm a b (q₁ * q₂) =
      yoshidaThetaQuatNorm a b q₁ * yoshidaThetaQuatNorm a b q₂ := by
  simp only [yoshidaThetaQuatNorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

/-- Scaling law $N(r \cdot q) = r^2 N(q)$ for $r \in R$. -/
@[simp]
theorem yoshidaTheta_quatNorm_smul (a b r : R) (q : QuaternionAlgebra R a 0 b) :
    yoshidaThetaQuatNorm a b (r • q) = r ^ 2 * yoshidaThetaQuatNorm a b q := by
  simp only [yoshidaThetaQuatNorm, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul]
  ring

/-- Canonical quaternary `QuadraticForm R (QuaternionAlgebra R a 0 b)` induced by the reduced
norm $N$ on $\mathbb{H}[R, a, 0, b]$. -/
@[expose]
def yoshidaThetaQuatQuadForm (a b : R) : QuadraticForm R (QuaternionAlgebra R a 0 b) where
  toFun := yoshidaThetaQuatNorm a b
  toFun_smul r q := by
    rw [yoshidaTheta_quatNorm_smul, sq, smul_eq_mul]
  exists_companion' := by
    let B : QuaternionAlgebra R a 0 b →ₗ[R] QuaternionAlgebra R a 0 b →ₗ[R] R :=
      LinearMap.mk₂ R
        (fun x y ↦ 2 * (x.re * y.re - a * x.imI * y.imI - b * x.imJ * y.imJ +
          a * b * x.imK * y.imK))
        (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring)
    refine ⟨B, fun x y ↦ ?_⟩
    simp only [B, LinearMap.mk₂_apply, yoshidaThetaQuatNorm, QuaternionAlgebra.re_add,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]
    ring

/-- **Positive Definiteness of Definite Quaternion Norm**: over any linearly ordered commutative
ring $R$ with $a < 0$ and $b < 0$, $N(q) > 0$ for every nonzero $q \in \mathbb{H}[R, a, 0, b]$. -/
theorem yoshidaTheta_quatNorm_pos_of_ne_zero {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (ha : a < 0) (hb : b < 0)
    {q : QuaternionAlgebra K a 0 b} (hq : q ≠ 0) :
    0 < yoshidaThetaQuatNorm a b q := by
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have h1 : 0 ≤ q.re ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (-a) * q.imI ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
  have h3 : 0 ≤ (-b) * q.imJ ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
  have h4 : 0 ≤ (a * b) * q.imK ^ 2 := mul_nonneg hab.le (sq_nonneg _)
  have hne : q.re ≠ 0 ∨ q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (QuaternionAlgebra.ext hall.1 hall.2.1 hall.2.2.1 hall.2.2.2)
  have hrew : yoshidaThetaQuatNorm a b q =
      q.re ^ 2 + (-a) * q.imI ^ 2 + (-b) * q.imJ ^ 2 + (a * b) * q.imK ^ 2 := by
    simp only [yoshidaThetaQuatNorm]; ring
  rw [hrew]
  rcases hne with h | h | h | h
  · linarith [sq_pos_of_ne_zero h]
  · linarith [mul_pos (neg_pos.mpr ha) (sq_pos_of_ne_zero h)]
  · linarith [mul_pos (neg_pos.mpr hb) (sq_pos_of_ne_zero h)]
  · linarith [mul_pos hab (sq_pos_of_ne_zero h)]

/-- Two-sided action $(g_1, g_2) \cdot x = g_1 x g_2^{-1}$ of units
$g_1, g_2 \in \mathbb{H}[R, a, 0, b]^\times$ on the quaternary space $B$. -/
@[expose]
def yoshidaThetaQuatTwoSided (a b : R)
    (g₁ g₂ : (QuaternionAlgebra R a 0 b)ˣ) :
    QuaternionAlgebra R a 0 b ≃ₗ[R] QuaternionAlgebra R a 0 b where
  toFun x := (g₁ : QuaternionAlgebra R a 0 b) * x * (↑(g₂⁻¹) : QuaternionAlgebra R a 0 b)
  invFun x := (↑(g₁⁻¹) : QuaternionAlgebra R a 0 b) * x * (g₂ : QuaternionAlgebra R a 0 b)
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' r x := by simp [mul_assoc]
  left_inv x := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑(g₁⁻¹) : QuaternionAlgebra R a 0 b), Units.inv_mul, one_mul, Units.inv_mul,
      mul_one]
  right_inv x := by
    simp only [mul_assoc]
    rw [← mul_assoc (g₁ : QuaternionAlgebra R a 0 b), Units.mul_inv, one_mul, Units.mul_inv,
      mul_one]

/-- **Similitude Law for the Two-Sided Quaternion Action**:
$N(g_1 x g_2^{-1}) \cdot N(g_2) = N(g_1) \cdot N(x)$, so $(g_1, g_2) \in \mathrm{GSO}(B, N)$ with
similitude $N(g_1) / N(g_2)$. -/
theorem yoshidaTheta_quatTwoSided_norm (a b : R)
    (g₁ g₂ : (QuaternionAlgebra R a 0 b)ˣ) (x : QuaternionAlgebra R a 0 b) :
    yoshidaThetaQuatNorm a b (yoshidaThetaQuatTwoSided a b g₁ g₂ x) *
        yoshidaThetaQuatNorm a b g₂ =
      yoshidaThetaQuatNorm a b g₁ * yoshidaThetaQuatNorm a b x := by
  change yoshidaThetaQuatNorm a b
      ((g₁ : QuaternionAlgebra R a 0 b) * x * (↑(g₂⁻¹) : QuaternionAlgebra R a 0 b)) *
      yoshidaThetaQuatNorm a b g₂ = _
  rw [← yoshidaTheta_quatNorm_mul, mul_assoc, Units.inv_mul, mul_one, yoshidaTheta_quatNorm_mul]

/-- Orthogonal isometry $(g_1, g_2) \in \mathrm{O}(B, N)$ when $N(g_1) = N(g_2)$ over a field
$K$ with $N(g_2) \neq 0$. -/
@[expose]
def yoshidaThetaQuatIsometry {K : Type*} [Field K] (a b : K)
    (g₁ g₂ : (QuaternionAlgebra K a 0 b)ˣ)
    (heq : yoshidaThetaQuatNorm a b g₁ = yoshidaThetaQuatNorm a b g₂)
    (hne : yoshidaThetaQuatNorm a b g₂ ≠ 0) :
    (yoshidaThetaQuatQuadForm a b).IsometryEquiv (yoshidaThetaQuatQuadForm a b) where
  toLinearEquiv := yoshidaThetaQuatTwoSided a b g₁ g₂
  map_app' x := by
    have h := yoshidaTheta_quatTwoSided_norm a b g₁ g₂ x
    rw [heq, mul_comm (yoshidaThetaQuatNorm a b g₂)] at h
    exact mul_right_cancel₀ hne h

end DefiniteQuaternion

/-! ### 2. Brandt Ideal-Class Space, Inner Product, and Self-Adjoint Brandt Operators -/

section BrandtSpace

/-- Definite quaternion ideal-class system carrying unit-group orders $w_i > 0$ and symmetric
quaternary ideal-class lattices $L_{i, j}$ of rank $4 = 2 \cdot 2$ (modeling $I_i^{-1} I_j$). -/
structure YoshidaThetaBrandtSpace (ι : Type*) [Fintype ι] where
  /-- Positive unit-group weights $w_i = |\mathcal{O}_i^\times / \{\pm 1\}| \ge 1$. -/
  unitOrder : ι → ℕ
  /-- Positivity $0 < w_i$ for every ideal class $i \in \iota$. -/
  unitOrder_pos : ∀ i, 0 < unitOrder i
  /-- Quaternary positive-definite even lattice $L_{i, j}$ for each pair $(i, j)$ of classes. -/
  pairLattice : ι → ι → ThetaLiftEvenLattice 2
  /-- Conjugation symmetry $r_{L_{i, j}}(T) = r_{L_{j, i}}(T)$ for every $T \in \Lambda_2$. -/
  pairLattice_symm : ∀ i j T,
    thetaLiftRepCount (pairLattice i j) T = thetaLiftRepCount (pairLattice j i) T

variable {ι : Type*} [Fintype ι]

/-- Eichler mass $M(B) = \sum_{i \in \iota} w_i^{-1} \in \mathbb{R}$. -/
@[expose]
noncomputable def yoshidaThetaMass (B : YoshidaThetaBrandtSpace ι) : ℝ :=
  ∑ i : ι, (B.unitOrder i : ℝ)⁻¹

/-- Positivity of the Eichler mass for any nonempty ideal-class set. -/
theorem yoshidaTheta_mass_pos [Nonempty ι] (B : YoshidaThetaBrandtSpace ι) :
    0 < yoshidaThetaMass B :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (B.unitOrder_pos i)))
    Finset.univ_nonempty

/-- Weighted Hermitian Brandt inner product
$\langle f, g \rangle_B = \sum_{i \in \iota} w_i^{-1} \overline{f(i)} g(i)$ on $\iota \to
\mathbb{C}$. -/
@[expose]
noncomputable def yoshidaThetaBrandtInner (B : YoshidaThetaBrandtSpace ι)
    (f g : ι → ℂ) : ℂ :=
  ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * (star (f i) * g i)

/-- Conjugate symmetry $\overline{\langle f, g \rangle_B} = \langle g, f \rangle_B$. -/
theorem yoshidaTheta_brandtInner_conj_symm (B : YoshidaThetaBrandtSpace ι) (f g : ι → ℂ) :
    star (yoshidaThetaBrandtInner B f g) = yoshidaThetaBrandtInner B g f := by
  unfold yoshidaThetaBrandtInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul, star_mul, star_star, star_inv₀, Complex.star_def, Complex.conj_natCast]
  ring

/-- Additivity in the second argument of `yoshidaThetaBrandtInner`. -/
@[simp]
theorem yoshidaTheta_brandtInner_add_right (B : YoshidaThetaBrandtSpace ι) (f g₁ g₂ : ι → ℂ) :
    yoshidaThetaBrandtInner B f (g₁ + g₂) =
      yoshidaThetaBrandtInner B f g₁ + yoshidaThetaBrandtInner B f g₂ := by
  unfold yoshidaThetaBrandtInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]; ring

/-- Linearity in the second argument of `yoshidaThetaBrandtInner`. -/
@[simp]
theorem yoshidaTheta_brandtInner_smul_right (B : YoshidaThetaBrandtSpace ι) (c : ℂ)
    (f g : ι → ℂ) :
    yoshidaThetaBrandtInner B f (c • g) = c * yoshidaThetaBrandtInner B f g := by
  unfold yoshidaThetaBrandtInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Conjugate-linearity in the first argument of `yoshidaThetaBrandtInner`. -/
@[simp]
theorem yoshidaTheta_brandtInner_smul_left (B : YoshidaThetaBrandtSpace ι) (c : ℂ)
    (f g : ι → ℂ) :
    yoshidaThetaBrandtInner B (c • f) g = star c * yoshidaThetaBrandtInner B f g := by
  unfold yoshidaThetaBrandtInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]; ring

/-- **Strict Positivity of the Brandt Inner Product**:
$\mathrm{Re}\,\langle f, f \rangle_B > 0 \iff f \neq 0$, and $\langle f, f \rangle_B \neq 0
\iff f \neq 0$. -/
theorem yoshidaTheta_brandtInner_self_pos_iff (B : YoshidaThetaBrandtSpace ι) (f : ι → ℂ) :
    0 < (yoshidaThetaBrandtInner B f f).re ↔ f ≠ 0 := by
  have hre : (yoshidaThetaBrandtInner B f f).re =
      ∑ i : ι, (B.unitOrder i : ℝ)⁻¹ * ((f i).re ^ 2 + (f i).im ^ 2) := by
    unfold yoshidaThetaBrandtInner
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv : ((B.unitOrder i : ℂ)⁻¹) = (((B.unitOrder i : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp
    rw [hinv]
    simp only [Complex.star_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  constructor
  · intro hpos h0; rw [h0] at hpos; simp at hpos
  · intro hne
    have hex : ∃ i : ι, f i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsq : 0 < (f i₀).re ^ 2 + (f i₀).im ^ 2 := by
      by_contra hle
      have hre0 : (f i₀).re = 0 := by nlinarith [sq_nonneg (f i₀).re, sq_nonneg (f i₀).im]
      have him0 : (f i₀).im = 0 := by nlinarith [sq_nonneg (f i₀).re, sq_nonneg (f i₀).im]
      exact hi₀ (Complex.ext (by simp [hre0]) (by simp [him0]))
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (B.unitOrder_pos i₀))) hsq⟩

/-- Cuspidal subspace $S(B) = \{f : \iota \to \mathbb{C} \mid \sum_i w_i^{-1} f(i) = 0\}$
orthogonal to the constant Eisenstein line $\mathbb{C} \cdot \mathbf{1}$. -/
@[expose]
noncomputable def yoshidaThetaCuspSubspace (B : YoshidaThetaBrandtSpace ι) :
    Submodule ℂ (ι → ℂ) where
  carrier := {f | ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * f i = 0}
  add_mem' {f g} hf hg := by
    change ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * (f i + g i) = 0
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * (c * f i) = 0
    have heq : ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * (c * f i) =
        c * ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * f i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, hf, mul_zero]

/-- Membership in `yoshidaThetaCuspSubspace B` is exact Brandt orthogonality to the constant
function $\mathbf{1}$. -/
theorem mem_yoshidaThetaCuspSubspace_iff (B : YoshidaThetaBrandtSpace ι) (f : ι → ℂ) :
    f ∈ yoshidaThetaCuspSubspace B ↔ yoshidaThetaBrandtInner B (fun _ ↦ 1) f = 0 := by
  change (∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * f i = 0) ↔
    (∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * (star (1 : ℂ) * f i) = 0)
  simp

/-- Exact rank-$1$ representation count equals the genus-$2$ degenerate diagonal count
$r_L(\mathrm{diag}(n, 0)) = \#\{v \in L \mid Q_L(v) = n\}$. -/
theorem yoshidaTheta_repCount_diagZero_eq_shellCard {m : ℕ} (L : ThetaLiftEvenLattice m) (n : ℤ) :
    thetaLiftRepCount L ⟨n, 0, 0⟩ =
      ((L.finite_shell n).subset
        (show {v | L.quadForm v = n} ⊆ {v | L.quadForm v ≤ n} from fun _ hv ↦ hv.le)).toFinset.card
    := by
  rw [thetaLiftRepCount_eq_card]
  refine Finset.card_bij (fun v _ ↦ v 0) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    (fun x hx ↦ ⟨![x, 0], ?_, rfl⟩)
  · rw [Set.Finite.mem_toFinset]
    exact congrArg ThetaLiftHalfInt.n ((mem_thetaLiftRepFinset L ⟨n, 0, 0⟩ v).mp hv)
  · have h1 := (L.quadForm_eq_zero_iff (v₁ 1)).mp
      (congrArg ThetaLiftHalfInt.m ((mem_thetaLiftRepFinset L ⟨n, 0, 0⟩ v₁).mp hv₁))
    have h2 := (L.quadForm_eq_zero_iff (v₂ 1)).mp
      (congrArg ThetaLiftHalfInt.m ((mem_thetaLiftRepFinset L ⟨n, 0, 0⟩ v₂).mp hv₂))
    funext i; fin_cases i
    · exact heq
    · exact h1.trans h2.symm
  · rw [mem_thetaLiftRepFinset, thetaLift_momentForm_diagZero]
    have hxn : L.quadForm x = n := (Set.Finite.mem_toFinset _).mp hx
    rw [hxn]

/-- Unweighted Brandt matrix entry $B_{i, j}(n) = r_{L_{i, j}}(\mathrm{diag}(n, 0)) \in \mathbb{N}$
counting norm-$n$ vectors in the ideal lattice $L_{i, j}$. -/
@[expose]
noncomputable def yoshidaThetaBrandtMat (B : YoshidaThetaBrandtSpace ι) (n : ℤ) (i j : ι) : ℕ :=
  thetaLiftRepCount (B.pairLattice i j) ⟨n, 0, 0⟩

/-- Symmetry of the unweighted Brandt matrix $B_{i, j}(n) = B_{j, i}(n)$. -/
theorem yoshidaTheta_brandtMat_symm (B : YoshidaThetaBrandtSpace ι) (n : ℤ) (i j : ι) :
    yoshidaThetaBrandtMat B n i j = yoshidaThetaBrandtMat B n j i :=
  B.pairLattice_symm i j ⟨n, 0, 0⟩

/-- Brandt Hecke linear operator $(B(n) f)(i) = \sum_{j \in \iota} w_j^{-1} B_{i, j}(n) f(j)$
on $\iota \to \mathbb{C}$. -/
@[expose]
noncomputable def yoshidaThetaBrandtOp (B : YoshidaThetaBrandtSpace ι) (n : ℤ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f i := ∑ j : ι, (B.unitOrder j : ℂ)⁻¹ * (yoshidaThetaBrandtMat B n i j : ℂ) * f j
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

/-- **Self-Adjointness of Brandt Operators**: $\langle B(n) f, g \rangle_B =
\langle f, B(n) g \rangle_B$ for every $n \in \mathbb{Z}$ and $f, g : \iota \to \mathbb{C}$. -/
theorem yoshidaTheta_brandtOp_selfAdjoint (B : YoshidaThetaBrandtSpace ι) (n : ℤ) (f g : ι → ℂ) :
    yoshidaThetaBrandtInner B (yoshidaThetaBrandtOp B n f) g =
      yoshidaThetaBrandtInner B f (yoshidaThetaBrandtOp B n g) := by
  unfold yoshidaThetaBrandtInner yoshidaThetaBrandtOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, star_mul, star_inv₀, Complex.star_def, Complex.conj_natCast, Complex.conj_natCast,
    yoshidaTheta_brandtMat_symm B n j i]
  ring

/-- **Reality of Brandt Eigenvalues**: every eigenvalue $\lambda$ of $B(n)$ on a nonzero
eigenform $f$ satisfies $\overline{\lambda} = \lambda$. -/
theorem yoshidaTheta_brandtOp_eigenval_real (B : YoshidaThetaBrandtSpace ι) (n : ℤ)
    {f : ι → ℂ} (hf : f ≠ 0) {lam : ℂ} (heig : yoshidaThetaBrandtOp B n f = lam • f) :
    star lam = lam := by
  have h1 := yoshidaTheta_brandtOp_selfAdjoint B n f f
  rw [heig, yoshidaTheta_brandtInner_smul_left, yoshidaTheta_brandtInner_smul_right] at h1
  have hnz : yoshidaThetaBrandtInner B f f ≠ 0 := fun h0 ↦ by
    have hpos := (yoshidaTheta_brandtInner_self_pos_iff B f).mpr hf
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact mul_right_cancel₀ hnz h1

/-- **Orthogonality of Distinct Brandt Eigenspaces**: eigenforms $f, g$ with distinct
eigenvalues $\lambda_f \neq \lambda_g$ under $B(n)$ satisfy $\langle f, g \rangle_B = 0$. -/
theorem yoshidaTheta_brandtOp_ortho_of_ne_eigenval (B : YoshidaThetaBrandtSpace ι) (n : ℤ)
    {f g : ι → ℂ} {lf lg : ℂ}
    (hf : yoshidaThetaBrandtOp B n f = lf • f) (hg : yoshidaThetaBrandtOp B n g = lg • g)
    (hreal : star lf = lf) (hne : lf ≠ lg) :
    yoshidaThetaBrandtInner B f g = 0 := by
  have h1 := yoshidaTheta_brandtOp_selfAdjoint B n f g
  rw [hf, hg, yoshidaTheta_brandtInner_smul_left, yoshidaTheta_brandtInner_smul_right, hreal] at h1
  have hsub : (lf - lg) * yoshidaThetaBrandtInner B f g = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

end BrandtSpace

/-! ### 3. Yoshida Theta Lift Fourier Coefficients, Toric Periods, and Cuspidality -/

section YoshidaLift

variable {ι : Type*} [Fintype ι]

/-- $T$-th Fourier coefficient of the Yoshida theta lift $Y(f, g)$:
$a_T(Y(f, g)) = \sum_{i, j \in \iota} (w_i w_j)^{-1} f(i) g(j) r_{L_{i, j}}(T)$. -/
@[expose]
noncomputable def yoshidaThetaCoeff (B : YoshidaThetaBrandtSpace ι)
    (f g : ι → ℂ) (T : ThetaLiftHalfInt) : ℂ :=
  ∑ i : ι, ∑ j : ι,
    (B.unitOrder i : ℂ)⁻¹ * (B.unitOrder j : ℂ)⁻¹ * f i * g j *
      (thetaLiftRepCount (B.pairLattice i j) T : ℂ)

/-- Additivity of `yoshidaThetaCoeff` in the first form $f$. -/
theorem yoshidaTheta_coeff_add_left (B : YoshidaThetaBrandtSpace ι) (f₁ f₂ g : ι → ℂ)
    (T : ThetaLiftHalfInt) :
    yoshidaThetaCoeff B (f₁ + f₂) g T =
      yoshidaThetaCoeff B f₁ g T + yoshidaThetaCoeff B f₂ g T := by
  unfold yoshidaThetaCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]; ring

/-- Additivity of `yoshidaThetaCoeff` in the second form $g$. -/
@[simp]
theorem yoshidaTheta_coeff_add_right (B : YoshidaThetaBrandtSpace ι) (f g₁ g₂ : ι → ℂ)
    (T : ThetaLiftHalfInt) :
    yoshidaThetaCoeff B f (g₁ + g₂) T =
      yoshidaThetaCoeff B f g₁ T + yoshidaThetaCoeff B f g₂ T := by
  unfold yoshidaThetaCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]; ring

/-- $\mathbb{C}$-linearity of `yoshidaThetaCoeff` in $f$. -/
@[simp]
theorem yoshidaTheta_coeff_smul_left (B : YoshidaThetaBrandtSpace ι) (c : ℂ) (f g : ι → ℂ)
    (T : ThetaLiftHalfInt) :
    yoshidaThetaCoeff B (c • f) g T = c * yoshidaThetaCoeff B f g T := by
  unfold yoshidaThetaCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- $\mathbb{C}$-linearity of `yoshidaThetaCoeff` in $g$. -/
@[simp]
theorem yoshidaTheta_coeff_smul_right (B : YoshidaThetaBrandtSpace ι) (c : ℂ) (f g : ι → ℂ)
    (T : ThetaLiftHalfInt) :
    yoshidaThetaCoeff B f (c • g) T = c * yoshidaThetaCoeff B f g T := by
  unfold yoshidaThetaCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Symmetry of the Yoshida Lift**: $a_T(Y(f, g)) = a_T(Y(g, f))$. -/
theorem yoshidaTheta_coeff_symm (B : YoshidaThetaBrandtSpace ι) (f g : ι → ℂ)
    (T : ThetaLiftHalfInt) :
    yoshidaThetaCoeff B f g T = yoshidaThetaCoeff B g f T := by
  unfold yoshidaThetaCoeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [B.pairLattice_symm j i T]; ring

/-- **$\mathrm{GL}_2(\mathbb{Z})$-Invariance of Yoshida Fourier Coefficients**:
$a_{T[U]}(Y(f, g)) = a_T(Y(f, g))$ for every $U \in \mathrm{GL}_2(\mathbb{Z})$. -/
theorem yoshidaTheta_coeff_gl2Act (B : YoshidaThetaBrandtSpace ι) (f g : ι → ℂ)
    (T : ThetaLiftHalfInt) (U : GL (Fin 2) ℤ) :
    yoshidaThetaCoeff B f g (T.gl2Act U.1) = yoshidaThetaCoeff B f g T := by
  unfold yoshidaThetaCoeff
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [thetaLiftRepCount_gl2Act]

/-- Support on positive-semidefinite matrices: if $\neg(T \ge 0)$, then $a_T(Y(f, g)) = 0$. -/
theorem yoshidaTheta_coeff_eq_zero_of_not_psd (B : YoshidaThetaBrandtSpace ι) (f g : ι → ℂ)
    {T : ThetaLiftHalfInt} (hT : ¬ T.IsPosSemiDef) :
    yoshidaThetaCoeff B f g T = 0 := by
  unfold yoshidaThetaCoeff
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [thetaLiftRepCount_eq_zero_of_not_psd _ hT]
  simp

/-- **Constant-Term Factorization**:
$a_0(Y(f, g)) = (\sum_i w_i^{-1} f(i)) (\sum_j w_j^{-1} g(j))$. -/
theorem yoshidaTheta_coeff_zero (B : YoshidaThetaBrandtSpace ι) (f g : ι → ℂ) :
    yoshidaThetaCoeff B f g ThetaLiftHalfInt.zeroForm =
      (∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * f i) * (∑ j : ι, (B.unitOrder j : ℂ)⁻¹ * g j) := by
  unfold yoshidaThetaCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [thetaLiftRepCount_zero]
  simp only [Nat.cast_one, mul_one]; ring

/-- If either $f$ or $g$ is cuspidal, the constant term $a_0(Y(f, g))$ vanishes. -/
theorem yoshidaTheta_coeff_zero_of_cuspidal (B : YoshidaThetaBrandtSpace ι) {f g : ι → ℂ}
    (hcusp : f ∈ yoshidaThetaCuspSubspace B ∨ g ∈ yoshidaThetaCuspSubspace B) :
    yoshidaThetaCoeff B f g ThetaLiftHalfInt.zeroForm = 0 := by
  rw [yoshidaTheta_coeff_zero]
  rcases hcusp with hf | hg
  · rw [show ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * f i = 0 from hf, zero_mul]
  · rw [show ∑ j : ι, (B.unitOrder j : ℂ)⁻¹ * g j = 0 from hg, mul_zero]

/-- **Exact Siegel $\Phi$-Operator Formula**: for every $n \in \mathbb{Z}$, the rank-$1$
boundary Fourier coefficient $a_{\mathrm{diag}(n, 0)}(Y(f, g))$ equals the Brandt inner product
$\langle \overline{f}, B(n) g \rangle_B$. -/
theorem yoshidaTheta_coeff_diagZero_eq_brandtInner (B : YoshidaThetaBrandtSpace ι)
    (f g : ι → ℂ) (n : ℤ) :
    yoshidaThetaCoeff B f g ⟨n, 0, 0⟩ =
      yoshidaThetaBrandtInner B (fun i ↦ star (f i)) (yoshidaThetaBrandtOp B n g) := by
  unfold yoshidaThetaCoeff yoshidaThetaBrandtInner yoshidaThetaBrandtOp yoshidaThetaBrandtMat
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ j : ι, _ =
    (B.unitOrder i : ℂ)⁻¹ * (star (star (f i)) *
      ∑ j : ι, (B.unitOrder j : ℂ)⁻¹ *
        (thetaLiftRepCount (B.pairLattice i j) ⟨n, 0, 0⟩ : ℂ) * g j)
  simp only [star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Yoshida Cuspidality Criterion ($f \neq g$)**: if $f, g$ are real-valued Brandt eigenforms
with distinct eigenvalues $\lambda_f \neq \lambda_g$ under some Brandt operator $B(p)$ and $g$ is
an eigenform of $B(n)$, then the boundary Fourier coefficient $a_{\mathrm{diag}(n, 0)}(Y(f, g))$
vanishes identically (and hence $a_{\mathrm{diag}(n, 0)[U]}(Y(f, g)) = 0$ for every
$U \in \mathrm{GL}_2(\mathbb{Z})$). -/
theorem yoshidaTheta_cuspidal_of_ne_eigenval (B : YoshidaThetaBrandtSpace ι)
    {f g : ι → ℂ} (hf_real : ∀ i, star (f i) = f i)
    {p n : ℤ} {lf lg ln : ℂ}
    (hfp : yoshidaThetaBrandtOp B p f = lf • f)
    (hgp : yoshidaThetaBrandtOp B p g = lg • g)
    (hgn : yoshidaThetaBrandtOp B n g = ln • g)
    (hreal_lf : star lf = lf) (hne : lf ≠ lg) (U : GL (Fin 2) ℤ) :
    yoshidaThetaCoeff B f g ((⟨n, 0, 0⟩ : ThetaLiftHalfInt).gl2Act U.1) = 0 := by
  rw [yoshidaTheta_coeff_gl2Act, yoshidaTheta_coeff_diagZero_eq_brandtInner]
  have hstar : (fun i ↦ star (f i)) = f := funext hf_real
  rw [hstar, hgn, yoshidaTheta_brandtInner_smul_right,
    yoshidaTheta_brandtOp_ortho_of_ne_eigenval B p hfp hgp hreal_lf hne, mul_zero]

/-- **Sharpness (Non-Cuspidality when $f = g$)**: for a nonzero real-valued Brandt eigenform $f$
with $B(n) f = \lambda_n f$ and $\lambda_n \neq 0$, the diagonal Yoshida lift $Y(f, f)$ has
nonzero boundary coefficient $a_{\mathrm{diag}(n, 0)}(Y(f, f)) = \lambda_n \|f\|_B^2 \neq 0$. -/
theorem yoshidaTheta_diag_noncuspidal_of_self (B : YoshidaThetaBrandtSpace ι)
    {f : ι → ℂ} (hf : f ≠ 0) (hf_real : ∀ i, star (f i) = f i)
    {n : ℤ} {ln : ℂ} (hfn : yoshidaThetaBrandtOp B n f = ln • f) (hln : ln ≠ 0) :
    yoshidaThetaCoeff B f f ⟨n, 0, 0⟩ ≠ 0 := by
  rw [yoshidaTheta_coeff_diagZero_eq_brandtInner, show (fun i ↦ star (f i)) = f from funext hf_real,
    hfn, yoshidaTheta_brandtInner_smul_right]
  refine mul_ne_zero hln fun h0 ↦ ?_
  have hpos := (yoshidaTheta_brandtInner_self_pos_iff B f).mpr hf
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Gross--Waldspurger toric period $P_e(f) = \sum_{i \in \iota} w_i^{-1} e(i) f(i)$ attached to
an optimal-embedding weight $e : \iota \to \mathbb{C}$. -/
@[expose]
noncomputable def yoshidaThetaToricPeriod (B : YoshidaThetaBrandtSpace ι)
    (embWeight f : ι → ℂ) : ℂ :=
  ∑ i : ι, (B.unitOrder i : ℂ)⁻¹ * embWeight i * f i

/-- **Waldspurger--Böcherer Toric Period Factorization**: whenever $r_{L_{i, j}}(T)$ decomposes
as $c_T \cdot e(i) e(j)$ across ideal classes (as occurs for fundamental discriminants via optimal
embeddings), $a_T(Y(f, g)) = c_T \cdot P_e(f) \cdot P_e(g)$. -/
theorem yoshidaTheta_coeff_toricPeriod_factor (B : YoshidaThetaBrandtSpace ι)
    (f g embWeight : ι → ℂ) (T : ThetaLiftHalfInt) (cT : ℂ)
    (hsplit : ∀ i j : ι, (thetaLiftRepCount (B.pairLattice i j) T : ℂ) =
      cT * embWeight i * embWeight j) :
    yoshidaThetaCoeff B f g T =
      cT * yoshidaThetaToricPeriod B embWeight f * yoshidaThetaToricPeriod B embWeight g := by
  unfold yoshidaThetaCoeff yoshidaThetaToricPeriod
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsplit i j]; ring

/-- Non-vanishing criterion from Waldspurger--Böcherer period factorization: when $c_T \neq 0$,
$a_T(Y(f, g)) \neq 0$ if and only if both toric periods $P_e(f)$ and $P_e(g)$ are nonzero. -/
theorem yoshidaTheta_coeff_toricPeriod_ne_zero_iff (B : YoshidaThetaBrandtSpace ι)
    (f g embWeight : ι → ℂ) (T : ThetaLiftHalfInt) {cT : ℂ} (hcT : cT ≠ 0)
    (hsplit : ∀ i j : ι, (thetaLiftRepCount (B.pairLattice i j) T : ℂ) =
      cT * embWeight i * embWeight j) :
    yoshidaThetaCoeff B f g T ≠ 0 ↔
      yoshidaThetaToricPeriod B embWeight f ≠ 0 ∧ yoshidaThetaToricPeriod B embWeight g ≠ 0 := by
  rw [yoshidaTheta_coeff_toricPeriod_factor B f g embWeight T cT hsplit, mul_ne_zero_iff,
    mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hcT, h.1⟩, h.2⟩⟩

end YoshidaLift

/-! ### 4. Hecke Equivariance ($T(p)$, $T_1(p^2)$) and Spinor $L$-Factor Factorization -/

section HeckeAndSpinorL

open Polynomial

variable {ι : Type*} [Fintype ι]

/-- Yoshida Hecke action of $T(p)$ (with weight shift $s \in \mathbb{C}$, $s = p^{k-2}$ for
Siegel weight $k$ and elliptic weights $(2k - 2, 2)$):
$(T(p) Y(f, g))_T = a_T(Y(B_1 f, g)) + s \cdot a_T(Y(f, B_2 g))$. -/
@[expose]
noncomputable def yoshidaThetaHeckeT (B : YoshidaThetaBrandtSpace ι)
    (op₁ op₂ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (shift : ℂ) (f g : ι → ℂ) (T : ThetaLiftHalfInt) : ℂ :=
  yoshidaThetaCoeff B (op₁ f) g T + shift * yoshidaThetaCoeff B f (op₂ g) T

/-- Yoshida Hecke action of $T_1(p^2)$ for $p \in \mathbb{C}^\times$ and central parameter
$\sigma \in \mathbb{C}$:
$(T_1(p^2) Y(f, g))_T = p^{-1}\bigl(s \cdot a_T(Y(B_1 f, B_2 g)) + (1 - p^{-2}) \sigma \cdot
a_T(Y(f, g))\bigr)$. -/
@[expose]
noncomputable def yoshidaThetaHeckeT1 (B : YoshidaThetaBrandtSpace ι)
    (op₁ op₂ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (p shift σ : ℂ) (f g : ι → ℂ)
    (T : ThetaLiftHalfInt) : ℂ :=
  p⁻¹ * (shift * yoshidaThetaCoeff B (op₁ f) (op₂ g) T +
    (1 - p⁻¹ ^ 2) * σ * yoshidaThetaCoeff B f g T)

/-- **Hecke Equivariance for $T(p)$**: if $B_1 f = \alpha f$ and $B_2 g = \beta g$, then
$Y(f, g)$ is a $T(p)$-eigenform with eigenvalue $\alpha + s \beta$. -/
theorem yoshidaTheta_heckeT_eigen (B : YoshidaThetaBrandtSpace ι)
    (op₁ op₂ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (shift : ℂ) {f g : ι → ℂ} {α β : ℂ}
    (hf : op₁ f = α • f) (hg : op₂ g = β • g) (T : ThetaLiftHalfInt) :
    yoshidaThetaHeckeT B op₁ op₂ shift f g T =
      (α + shift * β) * yoshidaThetaCoeff B f g T := by
  unfold yoshidaThetaHeckeT
  rw [hf, hg, yoshidaTheta_coeff_smul_left, yoshidaTheta_coeff_smul_right]
  ring

/-- **Hecke Equivariance for $T_1(p^2)$**: if $B_1 f = \alpha f$ and $B_2 g = \beta g$, then
$Y(f, g)$ is a $T_1(p^2)$-eigenform with eigenvalue
$p^{-1}(\alpha (s \beta) + (1 - p^{-2}) \sigma)$. -/
theorem yoshidaTheta_heckeT1_eigen (B : YoshidaThetaBrandtSpace ι)
    (op₁ op₂ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (p shift σ : ℂ) {f g : ι → ℂ} {α β : ℂ}
    (hf : op₁ f = α • f) (hg : op₂ g = β • g) (T : ThetaLiftHalfInt) :
    yoshidaThetaHeckeT1 B op₁ op₂ p shift σ f g T =
      (p⁻¹ * (α * (shift * β) + (1 - p⁻¹ ^ 2) * σ)) * yoshidaThetaCoeff B f g T := by
  unfold yoshidaThetaHeckeT1
  rw [hf, hg, yoshidaTheta_coeff_smul_left, yoshidaTheta_coeff_smul_right]
  ring

/-- Elliptic quadratic Euler polynomial $L_p(X; \alpha, \sigma)^{-1} = 1 - \alpha X + \sigma X^2$
over a commutative ring $R$. -/
@[expose]
noncomputable def yoshidaThetaEllipticEulerPoly {R : Type*} [CommRing R] (α σ : R) : R[X] :=
  1 - C α * X + C σ * X ^ 2

/-- Genus-$2$ Andrianov degree-$4$ spinor Euler polynomial over a field $K$:
$Q_{\mathrm{spin}}(X; \lambda_p, \mu_p, p, \sigma) = 1 - \lambda_p X +
(p \mu_p + (1 + p^{-2}) \sigma) X^2 - \sigma \lambda_p X^3 + \sigma^2 X^4$. -/
@[expose]
noncomputable def yoshidaThetaSpinorEulerPoly {K : Type*} [Field K]
    (lam μ p σ : K) : K[X] :=
  1 - C lam * X + C (p * μ + (1 + p⁻¹ ^ 2) * σ) * X ^ 2 -
    C (σ * lam) * X ^ 3 + C (σ ^ 2) * X ^ 4

/-- **Spinor $L$-Factor Factorization Theorem**: for any field $K$ with $p \neq 0$, plugging the
Yoshida eigenvalues $\lambda_p = \alpha + \beta$ and
$\mu_p = p^{-1}(\alpha \beta + (1 - p^{-2}) \sigma)$ into the genus-$2$ spinor Euler polynomial
yields the exact factorization
$Q_{\mathrm{spin}}(X; \lambda_p, \mu_p, p, \sigma) = (1 - \alpha X + \sigma X^2)
(1 - \beta X + \sigma X^2)$. -/
theorem yoshidaTheta_spinorEulerPoly_factor {K : Type*} [Field K]
    {p : K} (hp : p ≠ 0) (α β σ : K) :
    yoshidaThetaSpinorEulerPoly (α + β) (p⁻¹ * (α * β + (1 - p⁻¹ ^ 2) * σ)) p σ =
      yoshidaThetaEllipticEulerPoly α σ * yoshidaThetaEllipticEulerPoly β σ := by
  have hmid : p * (p⁻¹ * (α * β + (1 - p⁻¹ ^ 2) * σ)) + (1 + p⁻¹ ^ 2) * σ =
      α * β + 2 * σ := by
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]; ring
  unfold yoshidaThetaSpinorEulerPoly yoshidaThetaEllipticEulerPoly
  rw [hmid]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Palindromic Functional Equation of the Yoshida Spinor Euler Polynomial**:
$(\sigma X^2)^2 Q_{\mathrm{spin}}((\sigma X)^{-1}) = Q_{\mathrm{spin}}(X)$ evaluated at any
$x \in K^\times$. -/
theorem yoshidaTheta_spinorEulerPoly_palindromic {K : Type*} [Field K]
    (lam μ p σ : K) {x : K} (hx : x ≠ 0) (hσ : σ ≠ 0) :
    (σ * x ^ 2) ^ 2 *
        (yoshidaThetaSpinorEulerPoly lam μ p σ).eval (σ * x)⁻¹ =
      (yoshidaThetaSpinorEulerPoly lam μ p σ).eval x := by
  unfold yoshidaThetaSpinorEulerPoly
  simp only [eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  field_simp [hx, hσ]
  ring

/-- Local complex spinor $L$-factor $L_{\mathrm{spin}, p}(x; \lambda_p, \mu_p, p, \sigma) =
Q_{\mathrm{spin}}(x)^{-1}$ and finite partial Euler product over a finite set $S$ of unramified
primes. -/
@[expose]
noncomputable def yoshidaThetaPartialSpinorL {ιP : Type*} (S : Finset ιP)
    (lam μ p σ x : ιP → ℂ) : ℂ :=
  ∏ v ∈ S, ((yoshidaThetaSpinorEulerPoly (lam v) (μ v) (p v) (σ v)).eval (x v))⁻¹

/-- Finite partial elliptic $L$-product $\prod_{v \in S} (1 - \alpha_v x_v + \sigma_v x_v^2)^{-1}$.
-/
@[expose]
noncomputable def yoshidaThetaPartialEllipticL {ιP : Type*} (S : Finset ιP)
    (α σ x : ιP → ℂ) : ℂ :=
  ∏ v ∈ S, ((yoshidaThetaEllipticEulerPoly (α v) (σ v)).eval (x v))⁻¹

/-- **Partial Spinor $L$-Function Factorization**:
$L_{\mathrm{spin}}^S(s, Y(f, g)) = L^S(s, f) \cdot L^S(s, g)$ over every finite set $S$ of
unramified primes. -/
theorem yoshidaTheta_partialSpinorL_factor {ιP : Type*} (S : Finset ιP)
    (α β p σ x : ιP → ℂ) (hp : ∀ v ∈ S, p v ≠ 0) :
    yoshidaThetaPartialSpinorL S (fun v ↦ α v + β v)
        (fun v ↦ (p v)⁻¹ * (α v * β v + (1 - (p v)⁻¹ ^ 2) * σ v)) p σ x =
      yoshidaThetaPartialEllipticL S α σ x * yoshidaThetaPartialEllipticL S β σ x := by
  unfold yoshidaThetaPartialSpinorL yoshidaThetaPartialEllipticL
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [yoshidaTheta_spinorEulerPoly_factor (hp v hv), eval_mul, mul_inv]

/-- **Ramanujan Temperedness Preservation under Yoshida Lifting**: if the elliptic roots satisfy
$|r_1|^2 = |r_2|^2 = \sigma$ and $|s_1|^2 = |s_2|^2 = \sigma$ (i.e., $f$ and $g$ are tempered),
then every complex root $z$ of the Yoshida spinor polynomial satisfies $\|z\|^2 = \sigma^{-1}$. -/
theorem yoshidaTheta_ramanujan_preserved {r₁ r₂ s₁ s₂ z : ℂ} {σ : ℝ}
    (hr₁ : ‖r₁‖ ^ 2 = σ) (hr₂ : ‖r₂‖ ^ 2 = σ) (hs₁ : ‖s₁‖ ^ 2 = σ) (hs₂ : ‖s₂‖ ^ 2 = σ)
    (hprod₁ : r₁ * r₂ = (σ : ℂ)) (hprod₂ : s₁ * s₂ = (σ : ℂ))
    (hroot : (yoshidaThetaEllipticEulerPoly (r₁ + r₂) (σ : ℂ) *
      yoshidaThetaEllipticEulerPoly (s₁ + s₂) (σ : ℂ)).eval z = 0) :
    ‖z‖ ^ 2 = σ⁻¹ := by
  have hfac : ∀ u w : ℂ, u * w = (σ : ℂ) →
      (yoshidaThetaEllipticEulerPoly (u + w) (σ : ℂ)).eval z = (1 - u * z) * (1 - w * z) := by
    intro u w huw
    unfold yoshidaThetaEllipticEulerPoly
    simp only [eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    rw [← huw]; ring
  rw [eval_mul, hfac r₁ r₂ hprod₁, hfac s₁ s₂ hprod₂] at hroot
  have hcase : 1 - r₁ * z = 0 ∨ 1 - r₂ * z = 0 ∨ 1 - s₁ * z = 0 ∨ 1 - s₂ * z = 0 := by
    rcases mul_eq_zero.mp hroot with h1 | h2
    · rcases mul_eq_zero.mp h1 with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · rcases mul_eq_zero.mp h2 with ha | hb
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr hb))
  have hnorm_of : ∀ u : ℂ, ‖u‖ ^ 2 = σ → 1 - u * z = 0 → ‖z‖ ^ 2 = σ⁻¹ := by
    intro u hu h0
    have huz : u * z = 1 := (sub_eq_zero.mp h0).symm
    have hmul : ‖u‖ ^ 2 * ‖z‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, huz, norm_one, one_pow]
    rw [hu] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rcases hcase with h | h | h | h
  · exact hnorm_of r₁ hr₁ h
  · exact hnorm_of r₂ hr₂ h
  · exact hnorm_of s₁ hs₁ h
  · exact hnorm_of s₂ hs₂ h

end HeckeAndSpinorL

/-! ### 5. Concrete Ground Realizations and Cuspidality Sharpness -/

section GroundRealizations

/-- Concrete $2$-class Brandt space with unit orders $w_0 = 2, w_1 = 3$ and uniform rank-$4$ even
lattice `thetaLiftDiag2Lattice`. -/
@[expose]
def yoshidaThetaTwoClassSpace : YoshidaThetaBrandtSpace (Fin 2) where
  unitOrder := ![2, 3]
  unitOrder_pos i := by fin_cases i <;> decide
  pairLattice _ _ := thetaLiftDiag2Lattice
  pairLattice_symm _ _ _ := rfl

/-- Explicit nonzero cuspidal form $f = (2, -3)$ on `yoshidaThetaTwoClassSpace`. -/
@[expose]
def yoshidaThetaCuspFormTwoClass : Fin 2 → ℂ := ![2, -3]

/-- Ground cuspidality check: $f = (2, -3)$ lies in `yoshidaThetaCuspSubspace`, is nonzero, and
its Yoshida lift against any $g$ has vanishing constant term $a_0(Y(f, g)) = 0$. -/
theorem yoshidaTheta_ground_twoClass_cuspidal (g : Fin 2 → ℂ) :
    yoshidaThetaCuspFormTwoClass ∈ yoshidaThetaCuspSubspace yoshidaThetaTwoClassSpace ∧
      yoshidaThetaCuspFormTwoClass ≠ 0 ∧
      yoshidaThetaCoeff yoshidaThetaTwoClassSpace yoshidaThetaCuspFormTwoClass g
        ThetaLiftHalfInt.zeroForm = 0 := by
  have hmem :
      yoshidaThetaCuspFormTwoClass ∈ yoshidaThetaCuspSubspace yoshidaThetaTwoClassSpace := by
    change ∑ i : Fin 2, (yoshidaThetaTwoClassSpace.unitOrder i : ℂ)⁻¹ *
      yoshidaThetaCuspFormTwoClass i = 0
    simp only [Fin.sum_univ_two, yoshidaThetaTwoClassSpace, yoshidaThetaCuspFormTwoClass,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    norm_num
  have hne : yoshidaThetaCuspFormTwoClass ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [yoshidaThetaCuspFormTwoClass] at h
  exact ⟨hmem, hne, yoshidaTheta_coeff_zero_of_cuspidal yoshidaThetaTwoClassSpace (Or.inl hmem)⟩

/-- Ground numerical spinor factorization at $p = 2$, $\alpha = -2$, $\beta = 1$, $\sigma = 2$:
$Q_{\mathrm{spin}}(X; -1, -1/4, 2, 2) = (1 + 2 X + 2 X^2)(1 - X + 2 X^2)$. -/
theorem yoshidaTheta_ground_spinor_factor_p2 :
    yoshidaThetaSpinorEulerPoly (-1 : ℚ) (-1 / 4) 2 2 =
      yoshidaThetaEllipticEulerPoly (-2 : ℚ) 2 * yoshidaThetaEllipticEulerPoly (1 : ℚ) 2 := by
  have h := yoshidaTheta_spinorEulerPoly_factor (K := ℚ) (by norm_num : (2 : ℚ) ≠ 0) (-2) 1 2
  have h1 : (-2 : ℚ) + 1 = -1 := by norm_num
  have h2 : (2 : ℚ)⁻¹ * ((-2) * 1 + (1 - (2 : ℚ)⁻¹ ^ 2) * 2) = -1 / 4 := by norm_num
  rwa [h1, h2] at h

end GroundRealizations

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
