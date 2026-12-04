module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Pi

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Automorphic Forms on Totally Definite Unitary Groups $U(3)$

Algebraic theory of dominant weights, Weyl dimensions, spaces of algebraic modular forms
$S_\lambda(U, R)$ at neat and general open compact levels, weighted Hermitian--Petersson pairings,
double-coset Hecke correspondences, and Maschke--Petersson orthogonal semisimplicity on a totally
definite rank-$3$ unitary group $G = U(3)$ over a totally real number field $F^+$, following
L. Clozel, M. Harris, and R. Taylor (2008), *Publ. Math. Inst. Hautes Études Sci.* **108**, 1--181,
Section 3.3, J.-P. Labesse (2011), *Mém. Soc. Math. France* **124**, and S. W. Shin (2011),
*Ann. of Math.* (2) **173**, 1645--1741:
* Dominant and strictly regular weights (`IsDominantWeight3`, `IsStrictlyRegularWeight3`),
  contragredient duality (`dualWeight3`), determinant twists (`twistWeight3`), and Weyl dimension
  (`weylDimTwice3`, `weylDim3`, `even_weylDimTwice3`, `two_mul_weylDim3_int`,
  `weylDim3_dualWeight3`, `eight_le_weylDim3_of_strictlyRegular`).
* Neat-level modular forms (`compactAutoForms`, `deltaForm`, `formsCoordEquiv`,
  `finrank_compactAutoForms`), base change (`scalarExtendFormsEquiv`), mod-$\ell$ reduction
  (`modReductionHom`), and general stabilizer-invariant forms (`isotropyFixedForms`).
* Weighted Petersson pairing (`peterssonPairing`, `peterssonPairing_bijective`,
  `peterssonPairing_self_eq_zero_iff`), Hecke operators (`heckeDoubleCosetOp`, `heckeAlgebraHom`,
  `classGroupConvMat`), orthogonal complements (`peterssonOrthogonal`,
  `isCompl_peterssonOrthogonal`, `exists_hecke_invariant_complement`), ground eigenform
  (`groundEigenform3`), and three sharpness counterexamples (`nonNeatAct`, `indefWeight2`,
  `iwahoriMatA`, `nilpotentHeckeMat`).
-/

@[expose] public section

open scoped Matrix Pointwise TensorProduct

namespace NumberTheory.Automorphic.CompactUnitaryFm

/-! ### Dominant Algebraic Weights, Contragredient Duality, and Weyl Dimension for $U(3)$ -/

/-- Dominant algebraic weight condition $\lambda_2 \le \lambda_1 \le \lambda_0$ for $U(3)$. -/
def IsDominantWeight3 (wt : Fin 3 → ℤ) : Prop := wt 2 ≤ wt 1 ∧ wt 1 ≤ wt 0
/-- The trivial algebraic weight $0 = (0, 0, 0)$ is dominant. -/
theorem isDominantWeight3_zero : IsDominantWeight3 0 := ⟨le_rfl, le_rfl⟩
/-- Strictly regular dominant algebraic weight condition $\lambda_2 < \lambda_1 < \lambda_0$. -/
def IsStrictlyRegularWeight3 (wt : Fin 3 → ℤ) : Prop := wt 2 < wt 1 ∧ wt 1 < wt 0
/-- Every strictly regular algebraic weight of $U(3)$ is dominant. -/
theorem isDominantWeight3_of_strictlyRegular {wt : Fin 3 → ℤ}
    (hreg : IsStrictlyRegularWeight3 wt) : IsDominantWeight3 wt :=
  ⟨le_of_lt hreg.1, le_of_lt hreg.2⟩
/-- Contragredient algebraic weight $\lambda^\vee = (-\lambda_2, -\lambda_1, -\lambda_0)$. -/
def dualWeight3 (wt : Fin 3 → ℤ) : Fin 3 → ℤ := fun i ↦ -wt (Fin.rev i)
/-- Coordinate evaluation of `dualWeight3`. -/
@[scoped simp] theorem dualWeight3_apply (wt : Fin 3 → ℤ) (i : Fin 3) :
    dualWeight3 wt i = -wt (Fin.rev i) := rfl
/-- Contragredient weight duality is an involution: $(\lambda^\vee)^\vee = \lambda$. -/
@[scoped simp] theorem dualWeight3_dualWeight3 (wt : Fin 3 → ℤ) :
    dualWeight3 (dualWeight3 wt) = wt := by
  ext i
  simp [dualWeight3]
/-- The contragredient of the zero weight is zero. -/
@[scoped simp] theorem dualWeight3_zero : dualWeight3 0 = 0 := by
  ext i
  simp [dualWeight3]
/-- Contragredient duality preserves dominant weights of $U(3)$. -/
theorem isDominantWeight3_dualWeight3 {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    IsDominantWeight3 (dualWeight3 wt) := by
  rcases hdom with ⟨h21, h10⟩
  refine ⟨?_, ?_⟩
  · change -wt 0 ≤ -wt 1
    omega
  · change -wt 1 ≤ -wt 2
    omega
/-- Contragredient duality preserves strictly regular weights of $U(3)$. -/
theorem isStrictlyRegularWeight3_dualWeight3 {wt : Fin 3 → ℤ}
    (hreg : IsStrictlyRegularWeight3 wt) : IsStrictlyRegularWeight3 (dualWeight3 wt) := by
  rcases hreg with ⟨h21, h10⟩
  refine ⟨?_, ?_⟩
  · change -wt 0 < -wt 1
    omega
  · change -wt 1 < -wt 2
    omega
/-- Characterization of self-dual algebraic weights $\lambda^\vee = \lambda$ of $U(3)$. -/
theorem dualWeight3_eq_self_iff (wt : Fin 3 → ℤ) :
    dualWeight3 wt = wt ↔ wt 0 = -wt 2 ∧ wt 1 = 0 := by
  constructor
  · intro h
    have h0 : -wt 2 = wt 0 := congrFun h 0
    have h1 : -wt 1 = wt 1 := congrFun h 1
    omega
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0.symm
    · change -wt 1 = wt 1
      omega
    · change -wt 0 = wt 2
      omega
/-- Determinant character shift $\lambda + (c, c, c)$ corresponding to twisting by $\det^c$. -/
def twistWeight3 (wt : Fin 3 → ℤ) (c : ℤ) : Fin 3 → ℤ := fun i ↦ wt i + c
/-- Coordinate evaluation of `twistWeight3`. -/
@[scoped simp] theorem twistWeight3_apply (wt : Fin 3 → ℤ) (c : ℤ) (i : Fin 3) :
    twistWeight3 wt c i = wt i + c := rfl
/-- Guarded non-negative Weyl dimension numerator for $\mathrm{GL}_3$ and $U(3)$. -/
def weylDimTwice3 (wt : Fin 3 → ℤ) : ℕ :=
  (Int.toNat (wt 0 - wt 1) + 1) * (Int.toNat (wt 1 - wt 2) + 1) * (Int.toNat (wt 0 - wt 2) + 2)
/-- Weyl dimension $d(\lambda) = \mathrm{weylDimTwice3}(\lambda) / 2$ of $W_\lambda$. -/
def weylDim3 (wt : Fin 3 → ℤ) : ℕ := weylDimTwice3 wt / 2
/-- Every weight numerator satisfies $\mathrm{weylDimTwice3}(\lambda) \ge 2$. -/
theorem two_le_weylDimTwice3 (wt : Fin 3 → ℤ) : 2 ≤ weylDimTwice3 wt := by
  rw [weylDimTwice3]
  have h1 : 1 ≤ (Int.toNat (wt 0 - wt 1) + 1) * (Int.toNat (wt 1 - wt 2) + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  exact Nat.mul_le_mul h1 (Nat.le_add_left 2 _)
/-- Root-step decomposition of `weylDimTwice3` for dominant weights. -/
theorem weylDimTwice3_eq_dominant {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    weylDimTwice3 wt = (Int.toNat (wt 0 - wt 1) + 1) * (Int.toNat (wt 1 - wt 2) + 1) *
      (Int.toNat (wt 0 - wt 1) + Int.toNat (wt 1 - wt 2) + 2) := by
  rcases hdom with ⟨h21, h10⟩
  have hsum : Int.toNat (wt 0 - wt 2) = Int.toNat (wt 0 - wt 1) + Int.toNat (wt 1 - wt 2) := by
    omega
  rw [weylDimTwice3, hsum]
/-- Exact even parity of `weylDimTwice3` on every dominant weight. -/
theorem even_weylDimTwice3 {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    Even (weylDimTwice3 wt) := by
  rw [weylDimTwice3_eq_dominant hdom]
  rcases Nat.even_or_odd (Int.toNat (wt 0 - wt 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk]
    rcases Nat.even_or_odd (Int.toNat (wt 1 - wt 2)) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm]
      exact ⟨(k + k + 1) * (m + m + 1) * (k + m + 1), by ring⟩
    · rw [hm]
      exact ⟨(k + k + 1) * (m + 1) * (k + k + (2 * m + 1) + 2), by ring⟩
  · rw [hk]
    exact ⟨(k + 1) * (Int.toNat (wt 1 - wt 2) + 1) *
      (2 * k + 1 + Int.toNat (wt 1 - wt 2) + 2), by ring⟩
/-- Exact divisibility $2 \mid \mathrm{weylDimTwice3}(\lambda)$ for dominant weights. -/
theorem two_dvd_weylDimTwice3 {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    2 ∣ weylDimTwice3 wt := even_iff_two_dvd.mp (even_weylDimTwice3 hdom)
/-- Exact division-free identity $2\,d(\lambda) = \mathrm{weylDimTwice3}(\lambda)$. -/
theorem two_mul_weylDim3 {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    2 * weylDim3 wt = weylDimTwice3 wt := Nat.mul_div_cancel' (two_dvd_weylDimTwice3 hdom)
/-- Exact integer Weyl dimension identity
$2\,d(\lambda) = (\lambda_0 - \lambda_1 + 1)(\lambda_1 - \lambda_2 + 1)(\lambda_0 - \lambda_2 + 2)$
for dominant weights $\lambda_2 \le \lambda_1 \le \lambda_0$. -/
theorem two_mul_weylDim3_int {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    2 * (weylDim3 wt : ℤ) = (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) := by
  have hint : (2 : ℤ) * (weylDim3 wt : ℤ) = (weylDimTwice3 wt : ℤ) := by
    exact_mod_cast two_mul_weylDim3 hdom
  rcases hdom with ⟨h21, h10⟩
  have ha : (Int.toNat (wt 0 - wt 1) : ℤ) = wt 0 - wt 1 := Int.toNat_of_nonneg (by linarith)
  have hb : (Int.toNat (wt 1 - wt 2) : ℤ) = wt 1 - wt 2 := Int.toNat_of_nonneg (by linarith)
  have hc : (Int.toNat (wt 0 - wt 2) : ℤ) = wt 0 - wt 2 := Int.toNat_of_nonneg (by linarith)
  rw [hint, weylDimTwice3]
  push_cast
  rw [ha, hb, hc]
/-- Unconditional lower bound $1 \le d(\lambda)$ on the Weyl fiber dimension. -/
theorem one_le_weylDim3 (wt : Fin 3 → ℤ) : 1 ≤ weylDim3 wt :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (two_le_weylDimTwice3 wt)
/-- Strict positivity $0 < d(\lambda)$ ensuring non-emptiness of `Fin (weylDim3 wt)`. -/
theorem weylDim3_pos (wt : Fin 3 → ℤ) : 0 < weylDim3 wt :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_weylDim3 wt)
/-- Evaluation of `weylDimTwice3` at the trivial weight $0$. -/
@[scoped simp] theorem weylDimTwice3_zero : weylDimTwice3 0 = 2 := by decide
/-- The trivial weight $0$ has Weyl dimension $1$. -/
@[scoped simp] theorem weylDim3_zero : weylDim3 0 = 1 := by decide
/-- Determinant twists $\lambda \mapsto \lambda + (c, c, c)$ preserve the Weyl dimension. -/
@[scoped simp] theorem weylDim3_twistWeight3 (wt : Fin 3 → ℤ) (c : ℤ) :
    weylDim3 (twistWeight3 wt c) = weylDim3 wt := by
  simp only [weylDim3, weylDimTwice3, twistWeight3_apply, add_sub_add_right_eq_sub]
/-- Contragredient duality preserves the Weyl dimension $d(\lambda^\vee) = d(\lambda)$. -/
theorem weylDim3_dualWeight3 {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    weylDim3 (dualWeight3 wt) = weylDim3 wt := by
  have h1 := two_mul_weylDim3_int (isDominantWeight3_dualWeight3 hdom)
  have h2 := two_mul_weylDim3_int hdom
  have hpoly :
      (dualWeight3 wt 0 - dualWeight3 wt 1 + 1) * (dualWeight3 wt 1 - dualWeight3 wt 2 + 1) *
          (dualWeight3 wt 0 - dualWeight3 wt 2 + 2) =
        (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) := by
    change (-wt 2 - -wt 1 + 1) * (-wt 1 - -wt 0 + 1) * (-wt 2 - -wt 0 + 2) =
      (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2)
    ring
  omega
/-- Every strictly regular weight of $U(3)$ has Weyl dimension at least $8$. -/
theorem eight_le_weylDim3_of_strictlyRegular {wt : Fin 3 → ℤ}
    (hreg : IsStrictlyRegularWeight3 wt) : 8 ≤ weylDim3 wt := by
  rcases hreg with ⟨h21, h10⟩
  have ha : 2 ≤ Int.toNat (wt 0 - wt 1) + 1 := by omega
  have hb : 2 ≤ Int.toNat (wt 1 - wt 2) + 1 := by omega
  have hc : 4 ≤ Int.toNat (wt 0 - wt 2) + 2 := by omega
  have hnum : 16 ≤ weylDimTwice3 wt := by
    rw [weylDimTwice3]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  rw [weylDim3]
  omega
/-- Highest weight $(1, 0, 0)$ of the standard $3$-dimensional representation of $U(3)$. -/
def stdWeight3 : Fin 3 → ℤ := ![1, 0, 0]
/-- Highest weight $(2, 0, 0)$ of the $6$-dimensional symmetric square representation of $U(3)$. -/
def symSqWeight3 : Fin 3 → ℤ := ![2, 0, 0]
/-- Strictly regular Steinberg / adjoint weight $(2, 1, 0)$ of $8$-dimensional representation. -/
def regWeight3 : Fin 3 → ℤ := ![2, 1, 0]
/-- Strictly regular hook weight $(3, 1, 0)$ of $15$-dimensional representation of $U(3)$. -/
def hookWeight3 : Fin 3 → ℤ := ![3, 1, 0]
/-- Dominance of `stdWeight3`. -/
theorem isDominantWeight3_stdWeight3 : IsDominantWeight3 stdWeight3 := ⟨by decide, by decide⟩
/-- Dominance of `symSqWeight3`. -/
theorem isDominantWeight3_symSqWeight3 : IsDominantWeight3 symSqWeight3 := ⟨by decide, by decide⟩
/-- Strict regularity of `regWeight3`. -/
theorem isStrictlyRegularWeight3_regWeight3 : IsStrictlyRegularWeight3 regWeight3 :=
  ⟨by decide, by decide⟩
/-- Strict regularity of `hookWeight3`. -/
theorem isStrictlyRegularWeight3_hookWeight3 : IsStrictlyRegularWeight3 hookWeight3 :=
  ⟨by decide, by decide⟩
/-- Exact Weyl dimension $d(1, 0, 0) = 3$ of the standard representation. -/
@[scoped simp] theorem weylDim3_stdWeight3 : weylDim3 stdWeight3 = 3 := by decide
/-- Exact Weyl dimension $d(2, 0, 0) = 6$ of the symmetric-square representation. -/
@[scoped simp] theorem weylDim3_symSqWeight3 : weylDim3 symSqWeight3 = 6 := by decide
/-- Exact Weyl dimension $d(2, 1, 0) = 8$ of the adjoint regular representation. -/
@[scoped simp] theorem weylDim3_regWeight3 : weylDim3 regWeight3 = 8 := by decide
/-- Exact Weyl dimension $d(3, 1, 0) = 15$ of the regular hook representation. -/
@[scoped simp] theorem weylDim3_hookWeight3 : weylDim3 hookWeight3 = 15 := by decide
/-- Contragredient self-duality up to twist: $(2, 1, 0)^\vee = (2, 1, 0) + (-2, -2, -2)$. -/
theorem dualWeight3_regWeight3 : dualWeight3 regWeight3 = twistWeight3 regWeight3 (-2) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
/-- Sharpness of dominance for even parity of `weylDimTwice3` on the non-dominant $(1, 2, 0)$. -/
theorem not_two_dvd_weylDimTwice3_nonDominant : ¬ (2 ∣ weylDimTwice3 ![1, 2, 0]) := by decide

/-! ### Algebraic Modular Forms $S_\lambda(U, R)$ at Neat vs. Non-Neat Level -/

/-- Space $S_\lambda(U, R)$ of neat-level algebraic automorphic forms of weight $\lambda$ on a
totally definite unitary group $U(3)$ over double-coset class set $X$ and ring $R$. -/
def compactAutoForms (X : Type*) (R : Type*) (wt : Fin 3 → ℤ) : Type _ :=
  X → Fin (weylDim3 wt) → R
/-- Additive group structure on `compactAutoForms X R wt`. -/
scoped instance instAddCommGroupForms (X : Type*) (R : Type*) [CommRing R] (wt : Fin 3 → ℤ) :
    AddCommGroup (compactAutoForms X R wt) :=
  inferInstanceAs (AddCommGroup (X → Fin (weylDim3 wt) → R))
/-- Scalar $S$-module structure on `compactAutoForms X R wt` for any `[Module S R]`. -/
scoped instance instModuleForms (X : Type*) (R : Type*) [CommRing R]
    (S : Type*) [Semiring S] [Module S R] (wt : Fin 3 → ℤ) :
    Module S (compactAutoForms X R wt) :=
  inferInstanceAs (Module S (X → Fin (weylDim3 wt) → R))
/-- Scalar-tower compatibility on `compactAutoForms X R wt`. -/
scoped instance instIsScalarTowerForms (X : Type*) (R : Type*) [CommRing R]
    (S₁ S₂ : Type*) [Semiring S₁] [Semiring S₂] [SMul S₁ S₂]
    [Module S₁ R] [Module S₂ R] [IsScalarTower S₁ S₂ R] (wt : Fin 3 → ℤ) :
    IsScalarTower S₁ S₂ (compactAutoForms X R wt) :=
  inferInstanceAs (IsScalarTower S₁ S₂ (X → Fin (weylDim3 wt) → R))
/-- Integral neat-level algebraic modular forms $S_\lambda(U, \mathbb{Z})$ are torsion-free. -/
scoped instance instNoZeroSMulDivisorsIntForms (X : Type*) (wt : Fin 3 → ℤ) :
    NoZeroSMulDivisors ℤ (compactAutoForms X ℤ wt) :=
  inferInstanceAs (NoZeroSMulDivisors ℤ (X → Fin (weylDim3 wt) → ℤ))
/-- At neat level, $S_\lambda(U, R)$ is a free $R$-module over any commutative ring $R$. -/
scoped instance instModuleFreeForms (X : Type*) [Finite X]
    (R : Type*) [CommRing R] (wt : Fin 3 → ℤ) : Module.Free R (compactAutoForms X R wt) := by
  classical
  exact inferInstanceAs (Module.Free R (X → Fin (weylDim3 wt) → R))
/-- At neat level, $S_\lambda(U, R)$ is a finitely generated $R$-module over any `[CommRing R]`. -/
scoped instance instModuleFiniteForms (X : Type*) [Finite X]
    (R : Type*) [CommRing R] (wt : Fin 3 → ℤ) : Module.Finite R (compactAutoForms X R wt) :=
  inferInstanceAs (Module.Finite R (X → Fin (weylDim3 wt) → R))
/-- Function extensionality for neat-level algebraic modular forms. -/
@[scoped ext] theorem compactAutoForms_ext {X : Type*} {R : Type*} {wt : Fin 3 → ℤ}
    {f g : compactAutoForms X R wt} (h : ∀ x j, f x j = g x j) : f = g := by
  funext x j
  exact h x j
/-- Pointwise evaluation of the zero form. -/
@[scoped simp] theorem zero_apply_forms (X : Type*) (R : Type*) [CommRing R] (wt : Fin 3 → ℤ)
    (x : X) (j : Fin (weylDim3 wt)) : (0 : compactAutoForms X R wt) x j = 0 := rfl
/-- Pointwise evaluation of the sum of two algebraic modular forms. -/
@[scoped simp] theorem add_apply_forms {X : Type*} {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (f g : compactAutoForms X R wt) (x : X) (j : Fin (weylDim3 wt)) :
    (f + g) x j = f x j + g x j := rfl
/-- Pointwise evaluation of the difference of two algebraic modular forms. -/
@[scoped simp] theorem sub_apply_forms {X : Type*} {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (f g : compactAutoForms X R wt) (x : X) (j : Fin (weylDim3 wt)) :
    (f - g) x j = f x j - g x j := rfl
/-- Pointwise evaluation of scalar multiplication on algebraic modular forms. -/
@[scoped simp] theorem smul_apply_forms {X : Type*} {R : Type*} [CommRing R]
    {S : Type*} [Semiring S] [Module S R] {wt : Fin 3 → ℤ}
    (c : S) (f : compactAutoForms X R wt) (x : X) (j : Fin (weylDim3 wt)) :
    (c • f) x j = c • f x j := rfl
/-- Elementary basis form $\delta_{x_0, j_0} \in S_\lambda(U, R)$ supported on $(x_0, j_0)$. -/
def deltaForm {X : Type*} [DecidableEq X] (R : Type*) [CommRing R] (wt : Fin 3 → ℤ)
    (x₀ : X) (j₀ : Fin (weylDim3 wt)) : compactAutoForms X R wt :=
  fun x j ↦ if x = x₀ ∧ j = j₀ then 1 else 0
/-- Diagonal evaluation $\delta_{x_0, j_0}(x_0, j_0) = 1$. -/
@[scoped simp] theorem deltaForm_apply_same {X : Type*} [DecidableEq X] (R : Type*) [CommRing R]
    (wt : Fin 3 → ℤ) (x₀ : X) (j₀ : Fin (weylDim3 wt)) :
    deltaForm R wt x₀ j₀ x₀ j₀ = 1 := by simp [deltaForm]
/-- Explicit $R$-linear isomorphism identifying `compactAutoForms X R wt` with functions on
$X \times \mathrm{Fin}\,d(\lambda)$. -/
def formsCoordEquiv (X : Type*) (R : Type*) [CommRing R] (wt : Fin 3 → ℤ) :
    compactAutoForms X R wt ≃ₗ[R] (X × Fin (weylDim3 wt) → R) where
  toFun f p := f p.1 p.2
  invFun g x j := g (x, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Forward evaluation of `formsCoordEquiv`. -/
@[scoped simp] theorem formsCoordEquiv_apply (X : Type*) (R : Type*) [CommRing R] (wt : Fin 3 → ℤ)
    (f : compactAutoForms X R wt) (p : X × Fin (weylDim3 wt)) :
    formsCoordEquiv X R wt f p = f p.1 p.2 := rfl
/-- Inverse evaluation of `formsCoordEquiv`. -/
@[scoped simp] theorem formsCoordEquiv_symm_apply (X : Type*) (R : Type*) [CommRing R]
    (wt : Fin 3 → ℤ) (g : X × Fin (weylDim3 wt) → R) (x : X) (j : Fin (weylDim3 wt)) :
    (formsCoordEquiv X R wt).symm g x j = g (x, j) := rfl
/-- Expansion of any neat-level algebraic modular form in the `deltaForm` basis. -/
theorem sum_smul_deltaForm {X : Type*} [Fintype X] [DecidableEq X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} (f : compactAutoForms X R wt) :
    (∑ x₀ : X, ∑ j₀ : Fin (weylDim3 wt), f x₀ j₀ • deltaForm R wt x₀ j₀) = f := by
  apply (formsCoordEquiv X R wt).injective
  rw [map_sum]
  ext ⟨x, j⟩
  rw [Finset.sum_apply, formsCoordEquiv_apply, Finset.sum_eq_single x]
  · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul, Pi.smul_apply, formsCoordEquiv_apply, deltaForm_apply_same, smul_eq_mul,
        mul_one]
    · intro j₀ _ hj₀
      rw [map_smul, Pi.smul_apply, formsCoordEquiv_apply, smul_eq_mul]
      have hne : j ≠ j₀ := Ne.symm hj₀
      simp [deltaForm, hne]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · intro x₀ _ hx₀
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
    rw [map_smul, Pi.smul_apply, formsCoordEquiv_apply, smul_eq_mul]
    have hne : x ≠ x₀ := Ne.symm hx₀
    simp [deltaForm, hne]
  · exact fun hx ↦ absurd (Finset.mem_univ x) hx
/-- Exact dimension formula $\dim_K S_\lambda(U, K) = |X_U| \cdot d(\lambda)$ at neat level. -/
theorem finrank_compactAutoForms (X : Type*) [Fintype X]
    (K : Type*) [Field K] (wt : Fin 3 → ℤ) :
    Module.finrank K (compactAutoForms X K wt) = Fintype.card X * weylDim3 wt := by
  change Module.finrank K (X → Fin (weylDim3 wt) → K) = Fintype.card X * weylDim3 wt
  rw [Module.finrank_pi_fintype]
  simp
/-- Exact base-change $S$-linear isomorphism $S \otimes_R S_\lambda(U, R) \simeq_S S_\lambda(U, S)$
at neat level (CHT Lemma 3.3.1). -/
noncomputable def scalarExtendFormsEquiv (X : Type*) [Fintype X] [DecidableEq X]
    (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S] (wt : Fin 3 → ℤ) :
    S ⊗[R] compactAutoForms X R wt ≃ₗ[S] compactAutoForms X S wt :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (formsCoordEquiv X R wt)).trans
    ((TensorProduct.piScalarRight R S S (X × Fin (weylDim3 wt))).trans
      (formsCoordEquiv X S wt).symm)
/-- Action of `scalarExtendFormsEquiv` on pure tensors $s \otimes f$. -/
@[scoped simp] theorem scalarExtendFormsEquiv_tmul (X : Type*) [Fintype X] [DecidableEq X]
    (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S] (wt : Fin 3 → ℤ)
    (s : S) (f : compactAutoForms X R wt) (x : X) (j : Fin (weylDim3 wt)) :
    scalarExtendFormsEquiv X R S wt (s ⊗ₜ[R] f) x j = f x j • s := by
  simp [scalarExtendFormsEquiv, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
/-- Image of $1 \otimes \delta_{x_0, j_0}$ under `scalarExtendFormsEquiv` is $\delta_{x_0, j_0}$. -/
theorem scalarExtendFormsEquiv_one_tmul_deltaForm (X : Type*) [Fintype X] [DecidableEq X]
    (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S] (wt : Fin 3 → ℤ)
    (x₀ : X) (j₀ : Fin (weylDim3 wt)) :
    scalarExtendFormsEquiv X R S wt ((1 : S) ⊗ₜ[R] deltaForm R wt x₀ j₀) =
      deltaForm S wt x₀ j₀ := by
  ext x j
  rw [scalarExtendFormsEquiv_tmul]
  change (if x = x₀ ∧ j = j₀ then (1 : R) else 0) • (1 : S) =
    if x = x₀ ∧ j = j₀ then (1 : S) else 0
  split_ifs
  · exact one_smul R (1 : S)
  · exact zero_smul R (1 : S)
/-- Integral mod-$\ell$ reduction map on $S_\lambda(U, \mathbb{Z})$. -/
def modReductionHom (X : Type*) (wt : Fin 3 → ℤ) (l : ℕ) :
    compactAutoForms X ℤ wt →ₗ[ℤ] compactAutoForms X (ZMod l) wt where
  toFun f x j := (f x j : ZMod l)
  map_add' f g := by
    ext x j
    exact Int.cast_add (f x j) (g x j)
  map_smul' c f := by
    ext x j
    change ((c * f x j : ℤ) : ZMod l) = c • (f x j : ZMod l)
    rw [zsmul_eq_mul, Int.cast_mul]
/-- Pointwise evaluation of `modReductionHom`. -/
@[scoped simp] theorem modReductionHom_apply (X : Type*) (wt : Fin 3 → ℤ) (l : ℕ)
    (f : compactAutoForms X ℤ wt) (x : X) (j : Fin (weylDim3 wt)) :
    modReductionHom X wt l f x j = (f x j : ZMod l) := rfl
/-- Surjectivity of integral mod-$\ell$ reduction at neat level. -/
theorem modReductionHom_surjective (X : Type*) (wt : Fin 3 → ℤ) (l : ℕ) :
    Function.Surjective (modReductionHom X wt l) := by
  intro fbar
  cases l with
  | zero =>
    let lift0 : compactAutoForms X ℤ wt := fun x j ↦ fbar x j
    refine ⟨lift0, ?_⟩
    ext x j
    change ((lift0 x j : ℤ) : ZMod 0) = fbar x j
    exact Int.cast_id
  | succ n =>
    let liftS : compactAutoForms X ℤ wt := fun x j ↦ ((fbar x j).val : ℤ)
    refine ⟨liftS, ?_⟩
    ext x j
    rw [modReductionHom_apply]
    change (((fbar x j).val : ℤ) : ZMod (n + 1)) = fbar x j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
/-- Exact kernel $\ker(\mathrm{red}_\ell) = \ell \cdot S_\lambda(U, \mathbb{Z})$ at neat level. -/
theorem ker_modReductionHom (X : Type*) (wt : Fin 3 → ℤ) (l : ℕ) :
    LinearMap.ker (modReductionHom X wt l) =
      (l : ℤ) • (⊤ : Submodule ℤ (compactAutoForms X ℤ wt)) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hf
    have hdiv : ∀ x j, (l : ℤ) ∣ f x j := fun x j ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (f x j) l).mp (congrFun (congrFun hf x) j)
    refine ⟨fun x j ↦ Classical.choose (hdiv x j), Submodule.mem_top, ?_⟩
    ext x j
    exact (Classical.choose_spec (hdiv x j)).symm
  · rintro ⟨g, _, rfl⟩
    ext x j
    change (((l : ℤ) * g x j : ℤ) : ZMod l) = (0 : ZMod l)
    simp
/-- Fiberwise isotropy-defect operator $f \mapsto (x \mapsto \rho_x(\gamma) f(x) - f(x))$. -/
def isotropyDefectMap {X : Type*} {Γ : Type*} {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (act : Γ → X → Matrix (Fin (weylDim3 wt)) (Fin (weylDim3 wt)) R) (γ : Γ) :
    compactAutoForms X R wt →ₗ[R] compactAutoForms X R wt where
  toFun f x := (act γ x).mulVec (f x) - f x
  map_add' f g := by
    ext x j
    change ((act γ x).mulVec (f x + g x) - (f x + g x)) j =
      ((act γ x).mulVec (f x) - f x) j + ((act γ x).mulVec (g x) - g x) j
    rw [Matrix.mulVec_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  map_smul' c f := by
    ext x j
    change ((act γ x).mulVec (c • f x) - c • f x) j =
      c * (((act γ x).mulVec (f x) - f x) j)
    rw [Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
/-- Pointwise evaluation of `isotropyDefectMap`. -/
@[scoped simp] theorem isotropyDefectMap_apply {X : Type*} {Γ : Type*} {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (act : Γ → X → Matrix (Fin (weylDim3 wt)) (Fin (weylDim3 wt)) R)
    (γ : Γ) (f : compactAutoForms X R wt) (x : X) :
    isotropyDefectMap act γ f x = (act γ x).mulVec (f x) - f x := rfl
/-- General level-$U$ submodule $S_\lambda(U, R)$ of sections invariant under finite double-coset
stabilizer groups $\Gamma_x = G(F^+) \cap t_x U t_x^{-1}$ (CHT Section 3.3.1). -/
def isotropyFixedForms {X : Type*} {Γ : Type*} {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (act : Γ → X → Matrix (Fin (weylDim3 wt)) (Fin (weylDim3 wt)) R) :
    Submodule R (compactAutoForms X R wt) :=
  ⨅ γ : Γ, LinearMap.ker (isotropyDefectMap act γ)
/-- Membership in `isotropyFixedForms` via fiberwise stabilizer invariance. -/
@[scoped simp] theorem mem_isotropyFixedForms_iff {X : Type*} {Γ : Type*} {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (act : Γ → X → Matrix (Fin (weylDim3 wt)) (Fin (weylDim3 wt)) R)
    (f : compactAutoForms X R wt) :
    f ∈ isotropyFixedForms act ↔ ∀ γ x, (act γ x).mulVec (f x) = f x := by
  rw [isotropyFixedForms, Submodule.mem_iInf]
  refine forall_congr' fun γ ↦ ?_
  rw [LinearMap.mem_ker]
  constructor
  · exact fun h x ↦ sub_eq_zero.mp (congrFun h x)
  · intro h
    ext x j
    unfold compactAutoForms at f
    change ((act γ x).mulVec (f x) - f x) j = 0
    rw [h x, sub_self, Pi.zero_apply]
/-- Neat-level collapse: when all stabilizers act trivially, `isotropyFixedForms` equals $\top$. -/
theorem isotropyFixedForms_eq_top_of_neat {X : Type*} {Γ : Type*} {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} {act : Γ → X → Matrix (Fin (weylDim3 wt)) (Fin (weylDim3 wt)) R}
    (hneat : ∀ γ x, act γ x = 1) : isotropyFixedForms act = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_isotropyFixedForms_iff]
  intro γ x
  rw [hneat γ x, Matrix.one_mulVec]

/-! ### Hermitian--Petersson Pairing, Double-Coset Hecke Algebra, & Semisimplicity -/

/-- Weighted algebraic Petersson bilinear pairing
$\langle f, g \rangle_\mu = \sum_{x \in X} \mu(x) \sum_{j} f(x)_j\,g(x)_j$ on $S_\lambda(U, R)$. -/
def peterssonPairing {X : Type*} [Fintype X] {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (μ : X → R) : compactAutoForms X R wt →ₗ[R] compactAutoForms X R wt →ₗ[R] R where
  toFun f :=
    { toFun := fun g ↦ ∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * g x j
      map_add' := fun g₁ g₂ ↦ by
        change (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * (g₁ x j + g₂ x j)) =
          (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * g₁ x j) +
            ∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * g₂ x j
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact congrArg (μ x * ·)
          (Finset.sum_congr rfl fun j _ ↦ mul_add (f x j) (g₁ x j) (g₂ x j))
      map_smul' := fun c g ↦ by
        change (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * (c * g x j)) =
          c * ∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * g x j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' f₁ f₂ := by
    ext g
    change (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), (f₁ x j + f₂ x j) * g x j) =
      (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f₁ x j * g x j) +
        ∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f₂ x j * g x j
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (μ x * ·) (Finset.sum_congr rfl fun j _ ↦ add_mul (f₁ x j) (f₂ x j) (g x j))
  map_smul' c f := by
    ext g
    change (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), (c * f x j) * g x j) =
      c * ∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * g x j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Explicit double-sum formula for `peterssonPairing`. -/
@[scoped simp] theorem peterssonPairing_apply {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (μ : X → R) (f g : compactAutoForms X R wt) :
    peterssonPairing μ f g = ∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), f x j * g x j := rfl
/-- Symmetry of the weighted Petersson bilinear pairing. -/
theorem peterssonPairing_comm {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (μ : X → R) (f g : compactAutoForms X R wt) :
    peterssonPairing μ f g = peterssonPairing μ g f := by
  rw [peterssonPairing_apply, peterssonPairing_apply]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (μ x * ·) ?_
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (f x j) (g x j)
/-- Right pairing against an elementary basis form extracts $\mu(x_0)\,f(x_0)_{j_0}$. -/
theorem peterssonPairing_deltaForm_right {X : Type*} [Fintype X] [DecidableEq X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} (μ : X → R)
    (f : compactAutoForms X R wt) (x₀ : X) (j₀ : Fin (weylDim3 wt)) :
    peterssonPairing μ f (deltaForm R wt x₀ j₀) = μ x₀ * f x₀ j₀ := by
  rw [peterssonPairing_apply]
  unfold compactAutoForms at f
  rw [Finset.sum_eq_single x₀]
  · congr 1
    rw [Finset.sum_eq_single j₀]
    · simp [deltaForm]
    · exact fun j _ hj ↦ by simp [deltaForm, hj]
    · exact fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀
  · intro x _ hx
    suffices h0 : (∑ j : Fin (weylDim3 wt), f x j * deltaForm R wt x₀ j₀ x j) = 0 by
      rw [h0, mul_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [deltaForm, hx]
  · exact fun hx₀ ↦ absurd (Finset.mem_univ x₀) hx₀
/-- Left radical vanishing (nondegeneracy) of `peterssonPairing` when $\forall x, \mu(x) \neq 0$. -/
theorem peterssonPairing_eq_zero_iff_of_ne_zero {X : Type*} [Fintype X]
    {K : Type*} [Field K] {wt : Fin 3 → ℤ} {μ : X → K} (hμ : ∀ x, μ x ≠ 0)
    (f : compactAutoForms X K wt) : (∀ g, peterssonPairing μ f g = 0) ↔ f = 0 := by
  classical
  constructor
  · intro hall
    ext x j
    have hval := hall (deltaForm K wt x j)
    rw [peterssonPairing_deltaForm_right] at hval
    rcases mul_eq_zero.mp hval with hμ0 | hfx
    · exact absurd hμ0 (hμ x)
    · exact hfx
  · rintro rfl g
    simp
/-- Perfect-duality bijection $S_\lambda(U, K) \xrightarrow{\sim} S_\lambda(U, K)^\vee$. -/
theorem peterssonPairing_bijective {X : Type*} [Fintype X]
    {K : Type*} [Field K] {wt : Fin 3 → ℤ} {μ : X → K} (hμ : ∀ x, μ x ≠ 0) :
    Function.Bijective (peterssonPairing (wt := wt) μ) := by
  have hinj : Function.Injective (peterssonPairing (wt := wt) μ) := by
    intro f₁ f₂ hfg
    have hall : ∀ g, peterssonPairing μ (f₁ - f₂) g = 0 := fun g ↦ by
      rw [map_sub, LinearMap.sub_apply, hfg, sub_self]
    exact sub_eq_zero.mp ((peterssonPairing_eq_zero_iff_of_ne_zero hμ (f₁ - f₂)).mp hall)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩
/-- Non-negativity $\langle f, f \rangle_\mu \ge 0$ for $\mu(x) \ge 0$ over ordered fields. -/
theorem peterssonPairing_self_nonneg {X : Type*} [Fintype X]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {wt : Fin 3 → ℤ}
    {μ : X → K} (hμ : ∀ x, 0 ≤ μ x) (f : compactAutoForms X K wt) :
    0 ≤ peterssonPairing μ f f := by
  rw [peterssonPairing_apply]
  unfold compactAutoForms at f
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hμ x) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (f x j))
/-- Strict anisotropic positive-definiteness $\langle f, f \rangle_\mu = 0 \iff f = 0$ for
$\mu(x) > 0$. -/
theorem peterssonPairing_self_eq_zero_iff {X : Type*} [Fintype X]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {wt : Fin 3 → ℤ}
    {μ : X → K} (hμ : ∀ x, 0 < μ x) (f : compactAutoForms X K wt) :
    peterssonPairing μ f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    rw [peterssonPairing_apply] at h0
    unfold compactAutoForms at f
    have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset X),
        0 ≤ μ x * ∑ j : Fin (weylDim3 wt), f x j * f x j := fun x _ ↦
      mul_nonneg (le_of_lt (hμ x)) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (f x j))
    have hall_x := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h0
    ext x j
    have hx0 := hall_x x (Finset.mem_univ x)
    have hsum0 : (∑ j' : Fin (weylDim3 wt), f x j' * f x j') = 0 := by
      rcases mul_eq_zero.mp hx0 with hμ0 | hs
      · exact absurd hμ0 (ne_of_gt (hμ x))
      · exact hs
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ mul_self_nonneg (f x j')).mp
      hsum0 j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj0
  · rintro rfl
    simp
/-- Double-coset Hecke operator $T_K : S_\lambda(U, R) \to S_\lambda(U, R)$ acting by
$(T_K f)(x)_j = \sum_{y \in X} K_{x, y}\,f(y)_j$. -/
def heckeDoubleCosetOp {X : Type*} [Fintype X] {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (Kmat : Matrix X X R) : compactAutoForms X R wt →ₗ[R] compactAutoForms X R wt where
  toFun f x j := ∑ y : X, Kmat x y * f y j
  map_add' f g := by
    ext x j
    change (∑ y : X, Kmat x y * (f y j + g y j)) =
      (∑ y : X, Kmat x y * f y j) + ∑ y : X, Kmat x y * g y j
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ mul_add (Kmat x y) (f y j) (g y j)
  map_smul' c f := by
    ext x j
    change (∑ y : X, Kmat x y * (c * f y j)) = c * ∑ y : X, Kmat x y * f y j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
/-- Pointwise evaluation of `heckeDoubleCosetOp`. -/
@[scoped simp] theorem heckeDoubleCosetOp_apply {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (Kmat : Matrix X X R) (f : compactAutoForms X R wt)
    (x : X) (j : Fin (weylDim3 wt)) :
    heckeDoubleCosetOp Kmat f x j = ∑ y : X, Kmat x y * f y j := rfl
/-- The identity double-coset matrix acts as the identity operator on $S_\lambda(U, R)$. -/
@[scoped simp] theorem heckeDoubleCosetOp_one {X : Type*} [Fintype X] [DecidableEq X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} :
    heckeDoubleCosetOp (wt := wt) (1 : Matrix X X R) = LinearMap.id := by
  ext f x j
  rw [heckeDoubleCosetOp_apply, LinearMap.id_apply]
  unfold compactAutoForms at f
  simp [Matrix.one_apply]
/-- The zero correspondence matrix acts as zero on $S_\lambda(U, R)$. -/
@[scoped simp] theorem heckeDoubleCosetOp_zero {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} : heckeDoubleCosetOp (wt := wt) (0 : Matrix X X R) = 0 := by
  ext f x j
  simp [heckeDoubleCosetOp_apply]
/-- Additivity of double-coset Hecke operators in the correspondence kernel. -/
theorem heckeDoubleCosetOp_add {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (A B : Matrix X X R) :
    heckeDoubleCosetOp (wt := wt) (A + B) = heckeDoubleCosetOp A + heckeDoubleCosetOp B := by
  ext f x j
  rw [heckeDoubleCosetOp_apply, LinearMap.add_apply, add_apply_forms,
    heckeDoubleCosetOp_apply, heckeDoubleCosetOp_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ add_mul (A x y) (B x y) (f y j)
/-- Scalar linearity of double-coset Hecke operators in the correspondence kernel. -/
theorem heckeDoubleCosetOp_smul {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (c : R) (A : Matrix X X R) :
    heckeDoubleCosetOp (wt := wt) (c • A) = c • heckeDoubleCosetOp A := by
  ext f x j
  rw [heckeDoubleCosetOp_apply, LinearMap.smul_apply, smul_apply_forms,
    heckeDoubleCosetOp_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
/-- Composition law $T_A \circ T_B = T_{A B}$ for double-coset Hecke operators. -/
theorem heckeDoubleCosetOp_comp {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {wt : Fin 3 → ℤ} (A B : Matrix X X R) :
    (heckeDoubleCosetOp (wt := wt) A).comp (heckeDoubleCosetOp B) =
      heckeDoubleCosetOp (A * B) := by
  ext f x j
  change (∑ y : X, A x y * ∑ z : X, B y z * f z j) =
    ∑ z : X, (∑ y : X, A x y * B y z) * f z j
  have hL : (∑ y : X, A x y * ∑ z : X, B y z * f z j) =
      ∑ y : X, ∑ z : X, A x y * (B y z * f z j) :=
    Finset.sum_congr rfl fun y _ ↦ Finset.mul_sum Finset.univ (fun z ↦ B y z * f z j) (A x y)
  have hR : (∑ z : X, (∑ y : X, A x y * B y z) * f z j) =
      ∑ z : X, ∑ y : X, (A x y * B y z) * f z j :=
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_mul Finset.univ (fun y ↦ A x y * B y z) (f z j)
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
/-- Bundled $R$-algebra homomorphism $M_X(R) \to \mathrm{End}_R(S_\lambda(U, R))$. -/
def heckeAlgebraHom (X : Type*) [Fintype X] [DecidableEq X] (R : Type*) [CommRing R]
    (wt : Fin 3 → ℤ) : Matrix X X R →ₐ[R] Module.End R (compactAutoForms X R wt) where
  toFun := heckeDoubleCosetOp
  map_one' := heckeDoubleCosetOp_one
  map_mul' A B := (heckeDoubleCosetOp_comp A B).symm
  map_zero' := heckeDoubleCosetOp_zero
  map_add' := heckeDoubleCosetOp_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      heckeDoubleCosetOp_smul, heckeDoubleCosetOp_one]
    rfl
/-- Evaluation of `heckeAlgebraHom`. -/
@[scoped simp] theorem heckeAlgebraHom_apply (X : Type*) [Fintype X] [DecidableEq X]
    (R : Type*) [CommRing R] (wt : Fin 3 → ℤ) (A : Matrix X X R) :
    heckeAlgebraHom X R wt A = heckeDoubleCosetOp A := rfl
/-- Integral Hecke operators commute with mod-$\ell$ reduction `modReductionHom`. -/
theorem modReductionHom_heckeDoubleCosetOp (X : Type*) [Fintype X] (wt : Fin 3 → ℤ)
    (l : ℕ) (Kmat : Matrix X X ℤ) (f : compactAutoForms X ℤ wt) :
    modReductionHom X wt l (heckeDoubleCosetOp Kmat f) =
      heckeDoubleCosetOp (Kmat.map Int.cast) (modReductionHom X wt l f) := by
  ext x j
  rw [modReductionHom_apply, heckeDoubleCosetOp_apply, heckeDoubleCosetOp_apply]
  unfold compactAutoForms at f
  push_cast
  rfl
/-- Commuting correspondence matrices induce commuting Hecke operators on $S_\lambda(U, R)$. -/
theorem heckeDoubleCosetOp_comm_of_mul_comm {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} {A B : Matrix X X R} (hcomm : A * B = B * A) :
    (heckeDoubleCosetOp (wt := wt) A).comp (heckeDoubleCosetOp B) =
      (heckeDoubleCosetOp B).comp (heckeDoubleCosetOp A) := by
  rw [heckeDoubleCosetOp_comp, heckeDoubleCosetOp_comp, hcomm]
/-- Translation-invariant double-coset convolution matrix $K_{x, y} = \kappa(x^{-1} y)$ on $G$. -/
def classGroupConvMat {G : Type*} [Group G] {R : Type*} (κ : G → R) : Matrix G G R :=
  Matrix.of fun x y ↦ κ (x⁻¹ * y)
/-- Entry evaluation of `classGroupConvMat`. -/
@[scoped simp] theorem classGroupConvMat_apply {G : Type*} [Group G] {R : Type*}
    (κ : G → R) (x y : G) : classGroupConvMat κ x y = κ (x⁻¹ * y) := rfl
/-- Inversion-invariant kernels $\kappa(g^{-1}) = \kappa(g)$ give symmetric matrices. -/
theorem transpose_classGroupConvMat_of_inv {G : Type*} [Group G] {R : Type*}
    {κ : G → R} (hinv : ∀ g, κ g⁻¹ = κ g) : (classGroupConvMat κ)ᵀ = classGroupConvMat κ := by
  ext x y
  rw [Matrix.transpose_apply, classGroupConvMat_apply, classGroupConvMat_apply]
  have heq : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by rw [mul_inv_rev, inv_inv]
  rw [← heq, hinv]
/-- Convolution correspondence matrices on an abelian group $G$ commute. -/
theorem classGroupConvMat_mul_comm {G : Type*} [Fintype G] [CommGroup G]
    {R : Type*} [CommRing R] (κ₁ κ₂ : G → R) :
    classGroupConvMat κ₁ * classGroupConvMat κ₂ =
      classGroupConvMat κ₂ * classGroupConvMat κ₁ := by
  ext x z
  simp only [Matrix.mul_apply, classGroupConvMat_apply]
  let e : G ≃ G :=
    { toFun := fun y ↦ x * z * y⁻¹
      invFun := fun y ↦ x * z * y⁻¹
      left_inv := fun y ↦ by
        dsimp only
        rw [mul_inv, mul_inv, inv_inv]
        calc
          x * z * (x⁻¹ * z⁻¹ * y) = (x * x⁻¹) * (z * z⁻¹) * y := by ac_rfl
          _ = y := by simp
      right_inv := fun y ↦ by
        dsimp only
        rw [mul_inv, mul_inv, inv_inv]
        calc
          x * z * (x⁻¹ * z⁻¹ * y) = (x * x⁻¹) * (z * z⁻¹) * y := by ac_rfl
          _ = y := by simp }
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have h1 : x⁻¹ * (x * z * y⁻¹) = y⁻¹ * z := by
    calc
      x⁻¹ * (x * z * y⁻¹) = (x⁻¹ * x) * (y⁻¹ * z) := by ac_rfl
      _ = y⁻¹ * z := by simp
  have h2 : (x * z * y⁻¹)⁻¹ * z = x⁻¹ * y := by
    rw [mul_inv, mul_inv, inv_inv]
    calc
      x⁻¹ * z⁻¹ * y * z = x⁻¹ * y * (z⁻¹ * z) := by ac_rfl
      _ = x⁻¹ * y := by simp
  rw [h1, h2, mul_comm (κ₁ (x⁻¹ * y))]
/-- Spherical Hecke commutativity for all abelian class-group convolution correspondences. -/
theorem heckeDoubleCosetOp_classGroupConv_comm {G : Type*} [Fintype G] [CommGroup G]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} (κ₁ κ₂ : G → R) :
    (heckeDoubleCosetOp (wt := wt) (classGroupConvMat κ₁)).comp
        (heckeDoubleCosetOp (classGroupConvMat κ₂)) =
      (heckeDoubleCosetOp (classGroupConvMat κ₂)).comp
        (heckeDoubleCosetOp (classGroupConvMat κ₁)) :=
  heckeDoubleCosetOp_comm_of_mul_comm (classGroupConvMat_mul_comm κ₁ κ₂)
/-- General Petersson adjointness under detailed balance $\mu(x) A_{x, y} = \mu(y) B_{y, x}$. -/
theorem peterssonPairing_hecke_adjoint_of_balance {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} {μ : X → R} {A B : Matrix X X R}
    (hbal : ∀ x y, μ x * A x y = μ y * B y x) (f g : compactAutoForms X R wt) :
    peterssonPairing μ (heckeDoubleCosetOp A f) g =
      peterssonPairing μ f (heckeDoubleCosetOp B g) := by
  rw [peterssonPairing_apply, peterssonPairing_apply]
  simp only [heckeDoubleCosetOp_apply]
  unfold compactAutoForms at f g
  have hL : (∑ x : X, μ x * ∑ j : Fin (weylDim3 wt), (∑ y : X, A x y * f y j) * g x j) =
      ∑ x : X, ∑ y : X, ∑ j : Fin (weylDim3 wt), (μ x * A x y) * f y j * g x j := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    calc
      (∑ j : Fin (weylDim3 wt), μ x * ((∑ y : X, A x y * f y j) * g x j)) =
          ∑ j : Fin (weylDim3 wt), ∑ y : X, (μ x * A x y) * f y j * g x j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y : X, ∑ j : Fin (weylDim3 wt), (μ x * A x y) * f y j * g x j := Finset.sum_comm
  have hR : (∑ y : X, μ y * ∑ j : Fin (weylDim3 wt), f y j * ∑ x : X, B y x * g x j) =
      ∑ x : X, ∑ y : X, ∑ j : Fin (weylDim3 wt), (μ y * B y x) * f y j * g x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    calc
      (∑ j : Fin (weylDim3 wt), μ y * (f y j * ∑ x : X, B y x * g x j)) =
          ∑ j : Fin (weylDim3 wt), ∑ x : X, (μ y * B y x) * f y j * g x j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : X, ∑ j : Fin (weylDim3 wt), (μ y * B y x) * f y j * g x j := Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hbal x y]
/-- At neat level ($\mu = 1$), the Petersson adjoint of $T_A$ is $T_{A^\top}$. -/
theorem peterssonPairing_hecke_unit_transpose {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} (A : Matrix X X R)
    (f g : compactAutoForms X R wt) :
    peterssonPairing (fun _ ↦ (1 : R)) (heckeDoubleCosetOp A f) g =
      peterssonPairing (fun _ ↦ (1 : R)) f (heckeDoubleCosetOp Aᵀ g) :=
  peterssonPairing_hecke_adjoint_of_balance (fun x y ↦ by simp [Matrix.transpose_apply]) f g
/-- Symmetric matrices $A^\top = A$ define self-adjoint Hecke operators at $\mu = 1$. -/
theorem peterssonPairing_hecke_selfAdjoint {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} {A : Matrix X X R} (hsym : Aᵀ = A)
    (f g : compactAutoForms X R wt) :
    peterssonPairing (fun _ ↦ (1 : R)) (heckeDoubleCosetOp A f) g =
      peterssonPairing (fun _ ↦ (1 : R)) f (heckeDoubleCosetOp A g) := by
  rw [peterssonPairing_hecke_unit_transpose, hsym]
/-- Restriction of `peterssonPairing` to a submodule $V \le S_\lambda(U, R)$. -/
def peterssonSubmoduleRes {X : Type*} [Fintype X] {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (μ : X → R) (V : Submodule R (compactAutoForms X R wt)) :
    compactAutoForms X R wt →ₗ[R] Module.Dual R V where
  toFun g := (peterssonPairing μ g).comp V.subtype
  map_add' _ _ := by
    ext v
    simp
  map_smul' _ _ := by
    ext v
    simp
/-- Evaluation of `peterssonSubmoduleRes`. -/
@[scoped simp] theorem peterssonSubmoduleRes_apply {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} (μ : X → R)
    (V : Submodule R (compactAutoForms X R wt)) (g : compactAutoForms X R wt) (v : V) :
    peterssonSubmoduleRes μ V g v = peterssonPairing μ g v.1 := rfl
/-- Surjectivity of `peterssonSubmoduleRes` onto $V^\vee$ over any field $K$ when $\mu \neq 0$. -/
theorem surjective_peterssonSubmoduleRes {X : Type*} [Fintype X]
    {K : Type*} [Field K] {wt : Fin 3 → ℤ} {μ : X → K} (hμ : ∀ x, μ x ≠ 0)
    (V : Submodule K (compactAutoForms X K wt)) :
    Function.Surjective (peterssonSubmoduleRes μ V) := by
  intro φ
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend φ
  obtain ⟨g, hg⟩ := (peterssonPairing_bijective (wt := wt) hμ).2 Φ
  refine ⟨g, ?_⟩
  change (peterssonPairing μ g).comp V.subtype = φ
  rw [hg, hΦ]
/-- Petersson orthogonal complement $V^\perp = \ker(\mathrm{peterssonSubmoduleRes}_\mu(V))$. -/
def peterssonOrthogonal {X : Type*} [Fintype X] {R : Type*} [CommRing R] {wt : Fin 3 → ℤ}
    (μ : X → R) (V : Submodule R (compactAutoForms X R wt)) :
    Submodule R (compactAutoForms X R wt) := LinearMap.ker (peterssonSubmoduleRes μ V)
/-- Characterization of membership in `peterssonOrthogonal`. -/
@[scoped simp] theorem mem_peterssonOrthogonal_iff {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} (μ : X → R)
    (V : Submodule R (compactAutoForms X R wt)) (g : compactAutoForms X R wt) :
    g ∈ peterssonOrthogonal μ V ↔ ∀ v ∈ V, peterssonPairing μ v g = 0 := by
  rw [peterssonOrthogonal, LinearMap.mem_ker]
  constructor
  · intro hg v hv
    have hv0 : peterssonSubmoduleRes μ V g ⟨v, hv⟩ = 0 :=
      congrFun (congrArg DFunLike.coe hg) ⟨v, hv⟩
    rw [peterssonSubmoduleRes_apply, peterssonPairing_comm] at hv0
    exact hv0
  · intro hall
    ext ⟨v, hv⟩
    rw [peterssonSubmoduleRes_apply, LinearMap.zero_apply, peterssonPairing_comm]
    exact hall v hv
/-- Adjoint-invariance transfer: if $T^*(V) \subseteq V$, then $T(V^\perp) \subseteq V^\perp$. -/
theorem peterssonOrthogonal_invariant_of_adjoint {X : Type*} [Fintype X]
    {R : Type*} [CommRing R] {wt : Fin 3 → ℤ} {μ : X → R}
    {T Tstar : compactAutoForms X R wt →ₗ[R] compactAutoForms X R wt}
    (hadj : ∀ f g, peterssonPairing μ (T f) g = peterssonPairing μ f (Tstar g))
    {V : Submodule R (compactAutoForms X R wt)} (hinv : ∀ v ∈ V, Tstar v ∈ V) :
    ∀ g ∈ peterssonOrthogonal μ V, T g ∈ peterssonOrthogonal μ V := by
  intro g hg
  rw [mem_peterssonOrthogonal_iff] at hg ⊢
  intro v hv
  rw [peterssonPairing_comm, hadj g v, peterssonPairing_comm]
  exact hg (Tstar v) (hinv v hv)
/-- Complementary dimension formula $\dim_K V + \dim_K V^\perp = |X_U| \cdot d(\lambda)$. -/
theorem finrank_add_finrank_peterssonOrthogonal {X : Type*} [Fintype X]
    {K : Type*} [Field K] {wt : Fin 3 → ℤ} {μ : X → K} (hμ : ∀ x, μ x ≠ 0)
    (V : Submodule K (compactAutoForms X K wt)) :
    Module.finrank K V + Module.finrank K (peterssonOrthogonal μ V) =
      Fintype.card X * weylDim3 wt := by
  have hrange : LinearMap.range (peterssonSubmoduleRes μ V) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_peterssonSubmoduleRes hμ V)
  have hrn := LinearMap.finrank_range_add_finrank_ker (peterssonSubmoduleRes μ V)
  rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrn
  exact hrn.trans (finrank_compactAutoForms X K wt)
/-- Anisotropic disjointness $V \cap V^\perp = \{0\}$ for strictly positive weights $\mu(x) > 0$. -/
theorem disjoint_peterssonOrthogonal {X : Type*} [Fintype X]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {wt : Fin 3 → ℤ}
    {μ : X → K} (hμ : ∀ x, 0 < μ x) (V : Submodule K (compactAutoForms X K wt)) :
    Disjoint V (peterssonOrthogonal μ V) := by
  rw [Submodule.disjoint_def]
  intro v hv hvo
  exact (peterssonPairing_self_eq_zero_iff hμ v).mp
    ((mem_peterssonOrthogonal_iff μ V v).mp hvo v hv)
/-- **Maschke--Petersson orthogonal decomposition**: $S_\lambda(U, K) = V \oplus V^\perp$ for
$\mu(x) > 0$. -/
theorem isCompl_peterssonOrthogonal {X : Type*} [Fintype X]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {wt : Fin 3 → ℤ}
    {μ : X → K} (hμ : ∀ x, 0 < μ x) (V : Submodule K (compactAutoForms X K wt)) :
    IsCompl V (peterssonOrthogonal μ V) := by
  have hdisj := disjoint_peterssonOrthogonal hμ V
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (peterssonOrthogonal μ V)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  have htot := finrank_add_finrank_peterssonOrthogonal (fun x ↦ ne_of_gt (hμ x)) V
  exact Submodule.eq_top_of_finrank_eq
    (hsup.trans (htot.trans (finrank_compactAutoForms X K wt).symm))
/-- **Complete reducibility (semisimplicity) of symmetric spherical Hecke operators** on
$S_\lambda(U, K)$. -/
theorem exists_hecke_invariant_complement {X : Type*} [Fintype X]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {wt : Fin 3 → ℤ}
    {A : Matrix X X K} (hsym : Aᵀ = A) (V : Submodule K (compactAutoForms X K wt))
    (hinv : ∀ v ∈ V, heckeDoubleCosetOp A v ∈ V) :
    ∃ W : Submodule K (compactAutoForms X K wt),
      IsCompl V W ∧ ∀ w ∈ W, heckeDoubleCosetOp A w ∈ W :=
  ⟨peterssonOrthogonal (fun _ ↦ (1 : K)) V, isCompl_peterssonOrthogonal (fun _ ↦ one_pos) V,
   peterssonOrthogonal_invariant_of_adjoint (peterssonPairing_hecke_selfAdjoint hsym) hinv⟩

/-! ### Closed Non-Zero / Non-Constant Ground Realizations & Sharpness Counterexamples -/

/-- Closed ground dimension $\dim_{\mathbb{Q}} S_{(2, 1, 0)}(U, \mathbb{Q}) = 24$ on `Fin 3`. -/
theorem finrank_fin3_regWeight3 :
    Module.finrank ℚ (compactAutoForms (Fin 3) ℚ regWeight3) = 24 := by
  rw [finrank_compactAutoForms, Fintype.card_fin, weylDim3_regWeight3]
/-- Closed ground dimension $\dim_{\mathbb{Q}} S_{(1, 0, 0)}(U, \mathbb{Q}) = 9$ on `Fin 3`. -/
theorem finrank_fin3_stdWeight3 :
    Module.finrank ℚ (compactAutoForms (Fin 3) ℚ stdWeight3) = 9 := by
  rw [finrank_compactAutoForms, Fintype.card_fin, weylDim3_stdWeight3]
/-- Non-constant strictly positive stabilizer-mass profile $\mu = (1, 2, 3)$ on `Fin 3`. -/
def groundMass3 : Fin 3 → ℚ := ![1, 2, 3]
/-- Strict positivity and non-constancy of `groundMass3`. -/
theorem groundMass3_pos_and_nonconst :
    (∀ x, 0 < groundMass3 x) ∧ groundMass3 0 ≠ groundMass3 1 := by
  refine ⟨?_, by norm_num [groundMass3]⟩
  intro x
  fin_cases x
  · norm_num [groundMass3]
  · norm_num [groundMass3]
  · norm_num [groundMass3]
/-- Non-constant symmetric $3 \times 3$ cyclic-Laplacian double-coset Hecke matrix $3 I_3 - J_3$. -/
def groundLaplacian3 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![3, -1, -1], ![-1, 3, -1], ![-1, -1, 3]]
/-- Symmetry and distinct diagonal/off-diagonal entries of `groundLaplacian3`. -/
theorem transpose_groundLaplacian3_and_distinct :
    groundLaplacian3ᵀ = groundLaplacian3 ∧ groundLaplacian3 0 0 ≠ groundLaplacian3 0 1 :=
  ⟨by decide, by norm_num [groundLaplacian3]⟩
/-- Non-constant inversion-symmetric convolution kernel on `Multiplicative (ZMod 3)`. -/
def groundConvKernel3 (g : Multiplicative (ZMod 3)) : ℚ :=
  if Multiplicative.toAdd g = 0 then 3 else -1
/-- Non-constancy and matrix symmetry of `groundConvKernel3`. -/
theorem groundConvKernel3_nonconst_and_symm :
    groundConvKernel3 1 ≠ groundConvKernel3 (Multiplicative.ofAdd 1) ∧
      (classGroupConvMat groundConvKernel3)ᵀ = classGroupConvMat groundConvKernel3 := by
  refine ⟨?_, transpose_classGroupConvMat_of_inv fun g ↦ ?_⟩
  · have h1 : (1 : ZMod 3) ≠ 0 := by decide
    norm_num [groundConvKernel3, h1]
  · simp only [groundConvKernel3, toAdd_inv, neg_eq_zero]
/-- Closed non-zero, non-constant rational Hecke eigenform $f_0 \in S_{(1, 0, 0)}(\mathrm{Fin}\,3,
\mathbb{Q})$ with pairwise distinct non-zero coset vectors $(1, 2, -1)$, $(0, -3, 2)$,
$(-1, 1, -1)$. -/
def groundEigenform3 : compactAutoForms (Fin 3) ℚ stdWeight3 :=
  fun x j ↦
    if x = 0 then if j.val = 0 then 1 else if j.val = 1 then 2 else -1
    else if x = 1 then if j.val = 0 then 0 else if j.val = 1 then -3 else 2
    else if j.val = 0 then -1 else if j.val = 1 then 1 else -1
/-- Non-vanishing and non-constancy across double cosets of `groundEigenform3`. -/
theorem groundEigenform3_ne_zero_and_nonconst :
    groundEigenform3 ≠ 0 ∧ groundEigenform3 0 ≠ groundEigenform3 1 := by
  have hj0 : 0 < weylDim3 stdWeight3 := weylDim3_pos stdWeight3
  refine ⟨?_, ?_⟩
  · intro h0
    have hv : groundEigenform3 0 ⟨0, hj0⟩ = 0 := congrFun (congrFun h0 0) ⟨0, hj0⟩
    norm_num [groundEigenform3] at hv
  · intro h01
    have hv : groundEigenform3 0 ⟨0, hj0⟩ = groundEigenform3 1 ⟨0, hj0⟩ :=
      congrFun h01 ⟨0, hj0⟩
    norm_num [groundEigenform3] at hv
/-- Exact Hecke eigenform equation $T_{\mathrm{groundLaplacian3}}(f_0) = 4\,f_0$. -/
theorem heckeDoubleCosetOp_groundEigenform3 :
    heckeDoubleCosetOp groundLaplacian3 groundEigenform3 = (4 : ℚ) • groundEigenform3 := by
  ext x j
  rw [heckeDoubleCosetOp_apply, smul_apply_forms, smul_eq_mul, Fin.sum_univ_three]
  have hj : j.val < 3 := by simpa [weylDim3_stdWeight3] using j.isLt
  have hjcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  fin_cases x
  · rcases hjcases with hj0 | hj1 | hj2
    · norm_num [groundLaplacian3, groundEigenform3, hj0]
    · norm_num [groundLaplacian3, groundEigenform3, hj1]
    · norm_num [groundLaplacian3, groundEigenform3, hj2]
  · rcases hjcases with hj0 | hj1 | hj2
    · norm_num [groundLaplacian3, groundEigenform3, hj0]
    · norm_num [groundLaplacian3, groundEigenform3, hj1]
    · norm_num [groundLaplacian3, groundEigenform3, hj2]
  · rcases hjcases with hj0 | hj1 | hj2
    · norm_num [groundLaplacian3, groundEigenform3, hj0]
    · norm_num [groundLaplacian3, groundEigenform3, hj1]
    · norm_num [groundLaplacian3, groundEigenform3, hj2]
/-- Exact positive Petersson self-pairings $\langle f_0, f_0 \rangle_1 = 22$ and
$\langle f_0, f_0 \rangle_{(1, 2, 3)} = 41$ on `groundEigenform3`. -/
theorem peterssonPairing_groundEigenform3_values :
    peterssonPairing (fun _ ↦ (1 : ℚ)) groundEigenform3 groundEigenform3 = 22 ∧
      peterssonPairing groundMass3 groundEigenform3 groundEigenform3 = 41 := by
  have hd : weylDim3 stdWeight3 = 3 := weylDim3_stdWeight3
  have hinner : ∀ x : Fin 3,
      (∑ j : Fin (weylDim3 stdWeight3), groundEigenform3 x j * groundEigenform3 x j) =
        groundEigenform3 x ⟨0, by omega⟩ * groundEigenform3 x ⟨0, by omega⟩ +
          groundEigenform3 x ⟨1, by omega⟩ * groundEigenform3 x ⟨1, by omega⟩ +
          groundEigenform3 x ⟨2, by omega⟩ * groundEigenform3 x ⟨2, by omega⟩ := fun x ↦ by
    let e : Fin 3 ≃ Fin (weylDim3 stdWeight3) := finCongr hd.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    rfl
  refine ⟨?_, ?_⟩
  · rw [peterssonPairing_apply, Fin.sum_univ_three, hinner 0, hinner 1, hinner 2]
    norm_num [groundEigenform3]
  · rw [peterssonPairing_apply, Fin.sum_univ_three, hinner 0, hinner 1, hinner 2]
    norm_num [groundMass3, groundEigenform3]
/-- Closed non-constant integral modular form in $S_{(1, 0, 0)}(\mathrm{Fin}\,3, \mathbb{Z})$. -/
def groundIntForm3 : compactAutoForms (Fin 3) ℤ stdWeight3 :=
  fun x j ↦
    if x = 0 then if j.val = 0 then 1 else if j.val = 1 then 2 else -1
    else if x = 1 then if j.val = 0 then 0 else if j.val = 1 then -3 else 2
    else if j.val = 0 then -1 else if j.val = 1 then 1 else -1
/-- Non-vanishing and non-constancy of the mod-$5$ reduction of `groundIntForm3`. -/
theorem modReductionHom_groundIntForm3_nonconst :
    modReductionHom (Fin 3) stdWeight3 5 groundIntForm3 ≠ 0 ∧
      modReductionHom (Fin 3) stdWeight3 5 groundIntForm3 0 ≠
        modReductionHom (Fin 3) stdWeight3 5 groundIntForm3 1 := by
  have hj0 : 0 < weylDim3 stdWeight3 := weylDim3_pos stdWeight3
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · intro h0
    have hv : modReductionHom (Fin 3) stdWeight3 5 groundIntForm3 0 ⟨0, hj0⟩ = 0 :=
      congrFun (congrFun h0 0) ⟨0, hj0⟩
    rw [modReductionHom_apply] at hv
    change (1 : ZMod 5) = 0 at hv
    exact h10 hv
  · intro h01
    have hv : modReductionHom (Fin 3) stdWeight3 5 groundIntForm3 0 ⟨0, hj0⟩ =
        modReductionHom (Fin 3) stdWeight3 5 groundIntForm3 1 ⟨0, hj0⟩ :=
      congrFun h01 ⟨0, hj0⟩
    rw [modReductionHom_apply, modReductionHom_apply] at hv
    change (1 : ZMod 5) = 0 at hv
    exact h10 hv
/-- Diagonal sign reflection $(v_0, v_1, v_2) \mapsto (-v_0, v_1, v_2)$ on the standard fiber. -/
def signFirstCoordMat (R : Type*) [CommRing R] :
    Matrix (Fin (weylDim3 stdWeight3)) (Fin (weylDim3 stdWeight3)) R :=
  Matrix.diagonal fun j ↦ if j.val = 0 then -1 else 1
/-- Involutivity of `signFirstCoordMat` over any commutative ring $R$. -/
theorem signFirstCoordMat_mul_self (R : Type*) [CommRing R] :
    signFirstCoordMat R * signFirstCoordMat R = 1 := by
  rw [signFirstCoordMat, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext j
  by_cases hj : j.val = 0
  · simp [hj]
  · simp [hj]
/-- In characteristic $2$, `signFirstCoordMat (ZMod 2)` degenerates to the identity matrix. -/
theorem signFirstCoordMat_zmod2_eq_one : signFirstCoordMat (ZMod 2) = 1 := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [signFirstCoordMat]
  convert Matrix.diagonal_one using 2
  ext j
  simp [hneg]
/-- **Sharpness counterexample (i)** — Non-neat $\mathbb{Z}/2\mathbb{Z}$ stabilizer action on
`Fin 2` acting via `signFirstCoordMat` on coset $0$ and trivially on coset $1$. -/
def nonNeatAct (R : Type*) [CommRing R] (g : ZMod 2) (x : Fin 2) :
    Matrix (Fin (weylDim3 stdWeight3)) (Fin (weylDim3 stdWeight3)) R :=
  if g = 1 ∧ x = 0 then signFirstCoordMat R else 1
/-- Five-parameter section embedding $\mathbb{Q}^5 \to S_{(1, 0, 0)}(\mathrm{Fin}\,2, \mathbb{Q})$
annihilating coordinate $0$ at coset $0$. -/
def nonNeatEmbed (v : Fin 5 → ℚ) : compactAutoForms (Fin 2) ℚ stdWeight3 :=
  fun x j ↦
    if x = 0 then if j.val = 0 then 0 else if j.val = 1 then v 0 else v 1
    else if j.val = 0 then v 2 else if j.val = 1 then v 3 else v 4
/-- Coordinate vanishing of `nonNeatEmbed` at $(0, 0)$. -/
@[scoped simp] theorem nonNeatEmbed_zero_zero (v : Fin 5 → ℚ) :
    nonNeatEmbed v 0 ⟨0, weylDim3_pos stdWeight3⟩ = 0 := rfl
/-- Explicit $\mathbb{Q}$-linear isomorphism identifying `isotropyFixedForms (nonNeatAct ℚ)` with
$\mathbb{Q}^5$. -/
def nonNeatRatEquiv : (Fin 5 → ℚ) ≃ₗ[ℚ] isotropyFixedForms (nonNeatAct ℚ) where
  toFun v :=
    ⟨nonNeatEmbed v, by
      rw [mem_isotropyFixedForms_iff]
      intro g x
      by_cases hgx : g = 1 ∧ x = 0
      · rcases hgx with ⟨rfl, rfl⟩
        ext j
        simp only [nonNeatAct, and_self, ↓reduceIte, signFirstCoordMat, Matrix.mulVec_diagonal,
          nonNeatEmbed]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · simp [hj0]
      · simp [nonNeatAct, hgx]⟩
  invFun f i :=
    if i = 0 then f.1 0 ⟨1, by decide⟩
    else if i = 1 then f.1 0 ⟨2, by decide⟩
    else if i = 2 then f.1 1 ⟨0, by decide⟩
    else if i = 3 then f.1 1 ⟨1, by decide⟩
    else f.1 1 ⟨2, by decide⟩
  left_inv v := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv f := by
    have hf := (mem_isotropyFixedForms_iff (nonNeatAct ℚ) f.1).mp f.2 1 0
    simp only [nonNeatAct, and_self, ↓reduceIte, signFirstCoordMat] at hf
    have hf0 : -f.1 0 ⟨0, by decide⟩ = f.1 0 ⟨0, by decide⟩ := by
      simpa [Matrix.mulVec_diagonal] using congrFun hf ⟨0, by decide⟩
    have hzero : f.1 0 ⟨0, by decide⟩ = 0 := by linarith
    ext x j
    have hjc : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by
      rcases j with ⟨jv, hjlt⟩
      have hj : jv < 3 := by simpa [weylDim3_stdWeight3] using hjlt
      have h3 : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    fin_cases x
    · rcases hjc with rfl | rfl | rfl
      · exact hzero.symm
      · rfl
      · rfl
    · rcases hjc with rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
  map_add' u w := by
    ext x j
    change (if x = (0 : Fin 2) then
        if j.val = 0 then (0 : ℚ) else if j.val = 1 then (u + w) 0 else (u + w) 1
      else if j.val = 0 then (u + w) 2 else if j.val = 1 then (u + w) 3 else (u + w) 4) =
      (if x = 0 then if j.val = 0 then 0 else if j.val = 1 then u 0 else u 1
        else if j.val = 0 then u 2 else if j.val = 1 then u 3 else u 4) +
      (if x = 0 then if j.val = 0 then 0 else if j.val = 1 then w 0 else w 1
        else if j.val = 0 then w 2 else if j.val = 1 then w 3 else w 4)
    split_ifs
    · ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  map_smul' c u := by
    ext x j
    change (if x = (0 : Fin 2) then
        if j.val = 0 then (0 : ℚ) else if j.val = 1 then (c • u) 0 else (c • u) 1
      else if j.val = 0 then (c • u) 2 else if j.val = 1 then (c • u) 3 else (c • u) 4) =
      c * (if x = 0 then if j.val = 0 then 0 else if j.val = 1 then u 0 else u 1
        else if j.val = 0 then u 2 else if j.val = 1 then u 3 else u 4)
    split_ifs
    · ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
/-- Coercion of `nonNeatRatEquiv` agrees with `nonNeatEmbed`. -/
@[scoped simp] theorem nonNeatRatEquiv_coe_apply (v : Fin 5 → ℚ) :
    (nonNeatRatEquiv v : compactAutoForms (Fin 2) ℚ stdWeight3) = nonNeatEmbed v := rfl
/-- Exact non-neat dimension $\dim_{\mathbb{Q}} S_{(1, 0, 0)}(U, \mathbb{Q}) = 5$. -/
theorem finrank_isotropyFixedForms_nonNeat_rat :
    Module.finrank ℚ (isotropyFixedForms (nonNeatAct ℚ)) = 5 := by
  rw [← nonNeatRatEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
/-- **Sharpness of neatness**: rank drop $5 < 6$ over $\mathbb{Q}$ and mod-$2$ lifting failure. -/
theorem finrank_nonNeat_lt_and_char2_obstruction :
    Module.finrank ℚ (isotropyFixedForms (nonNeatAct ℚ)) <
        Fintype.card (Fin 2) * weylDim3 stdWeight3 ∧
      isotropyFixedForms (nonNeatAct (ZMod 2)) = ⊤ ∧
      ∀ f ∈ isotropyFixedForms (nonNeatAct ℤ),
        modReductionHom (Fin 2) stdWeight3 2 f ≠
          deltaForm (ZMod 2) stdWeight3 0 ⟨0, weylDim3_pos stdWeight3⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_isotropyFixedForms_nonNeat_rat, Fintype.card_fin, weylDim3_stdWeight3]
    norm_num
  · refine isotropyFixedForms_eq_top_of_neat fun g x ↦ ?_
    by_cases hgx : g = 1 ∧ x = 0
    · simp [nonNeatAct, hgx, signFirstCoordMat_zmod2_eq_one]
    · simp [nonNeatAct, hgx]
  · intro f hf hred
    have hinv := (mem_isotropyFixedForms_iff (nonNeatAct ℤ) f).mp hf 1 0
    simp only [nonNeatAct, and_self, ↓reduceIte, signFirstCoordMat] at hinv
    have hf0 : -f 0 ⟨0, weylDim3_pos stdWeight3⟩ = f 0 ⟨0, weylDim3_pos stdWeight3⟩ := by
      simpa [Matrix.mulVec_diagonal] using congrFun hinv ⟨0, weylDim3_pos stdWeight3⟩
    have hz : f 0 ⟨0, weylDim3_pos stdWeight3⟩ = 0 := by omega
    have hv := congrFun (congrFun hred 0) ⟨0, weylDim3_pos stdWeight3⟩
    rw [modReductionHom_apply, hz, deltaForm_apply_same] at hv
    exact zero_ne_one hv
/-- **Sharpness counterexample (ii)** — Mixed-sign non-definite Petersson weight $\mu = (1, -1)$. -/
def indefWeight2 : Fin 2 → ℚ := ![1, -1]
/-- `indefWeight2` is nowhere zero on `Fin 2`, so `peterssonPairing indefWeight2` is bijective. -/
theorem indefWeight2_ne_zero_and_bijective :
    (∀ x, indefWeight2 x ≠ 0) ∧
      Function.Bijective (peterssonPairing (wt := stdWeight3) indefWeight2) := by
  have hne : ∀ x, indefWeight2 x ≠ 0 := by
    intro x
    fin_cases x
    · norm_num [indefWeight2]
    · norm_num [indefWeight2]
  exact ⟨hne, peterssonPairing_bijective hne⟩
/-- Non-zero, non-constant isotropic form taking $(1, 0, 0)$ at $0$ and $(0, 1, 0)$ at $1$. -/
def nullForm2 : compactAutoForms (Fin 2) ℚ stdWeight3 :=
  fun x j ↦ if x = 0 then (if j.val = 0 then 1 else 0) else (if j.val = 1 then 1 else 0)
/-- `nullForm2` is non-zero, non-constant across `Fin 2`, and isotropic under `indefWeight2`. -/
theorem nullForm2_nonconst_and_isotropic :
    nullForm2 ≠ 0 ∧ nullForm2 0 ≠ nullForm2 1 ∧
      peterssonPairing indefWeight2 nullForm2 nullForm2 = 0 := by
  have hj0 : 0 < weylDim3 stdWeight3 := weylDim3_pos stdWeight3
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hv : nullForm2 0 ⟨0, hj0⟩ = 0 := congrFun (congrFun h0 0) ⟨0, hj0⟩
    norm_num [nullForm2] at hv
  · intro h01
    have hv : nullForm2 0 ⟨0, hj0⟩ = nullForm2 1 ⟨0, hj0⟩ := congrFun h01 ⟨0, hj0⟩
    norm_num [nullForm2] at hv
  · have hd : weylDim3 stdWeight3 = 3 := weylDim3_stdWeight3
    let e : Fin 3 ≃ Fin (weylDim3 stdWeight3) := finCongr hd.symm
    rw [peterssonPairing_apply, Fin.sum_univ_two, ← Equiv.sum_comp e, ← Equiv.sum_comp e,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [indefWeight2, nullForm2, e]
/-- Isotropic $1$-dimensional line $\mathbb{Q}\cdot \mathrm{nullForm2}$. -/
def nullLine2 : Submodule ℚ (compactAutoForms (Fin 2) ℚ stdWeight3) :=
  Submodule.span ℚ {nullForm2}
/-- `nullForm2` lies in `nullLine2` and its `indefWeight2`-orthogonal complement. -/
theorem mem_nullLine2_and_orthogonal :
    nullForm2 ∈ nullLine2 ∧ nullForm2 ∈ peterssonOrthogonal indefWeight2 nullLine2 := by
  refine ⟨Submodule.subset_span (Set.mem_singleton nullForm2), ?_⟩
  rw [mem_peterssonOrthogonal_iff]
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, nullForm2_nonconst_and_isotropic.2.2, mul_zero]
/-- **Sharpness of definite signature**: `nullLine2` fails `IsCompl` with its orthogonal space. -/
theorem not_isCompl_nullLine2_orthogonal :
    ¬ IsCompl nullLine2 (peterssonOrthogonal indefWeight2 nullLine2) := by
  intro hcompl
  have hmem : nullForm2 ∈ nullLine2 ⊓ peterssonOrthogonal indefWeight2 nullLine2 :=
    ⟨mem_nullLine2_and_orthogonal.1, mem_nullLine2_and_orthogonal.2⟩
  rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
  exact nullForm2_nonconst_and_isotropic.1 hmem
/-- **Sharpness counterexample (iii-a)** — First ramified reflection correspondence on `Fin 3`. -/
def iwahoriMatA : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
/-- Second ramified reflection correspondence on `Fin 3`. -/
def iwahoriMatB : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
/-- Off-diagonal entries and matrix non-commutativity of `iwahoriMatA` and `iwahoriMatB`. -/
theorem iwahoriMat_entries_and_mul_ne :
    iwahoriMatA 0 1 = 1 ∧ iwahoriMatB 1 2 = 1 ∧
      iwahoriMatA * iwahoriMatB ≠ iwahoriMatB * iwahoriMatA := by
  refine ⟨rfl, rfl, ?_⟩
  intro hcomm
  have h02 : (iwahoriMatA * iwahoriMatB) 0 2 = (iwahoriMatB * iwahoriMatA) 0 2 :=
    congrFun (congrFun hcomm 0) 2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h02
  norm_num [iwahoriMatA, iwahoriMatB] at h02
/-- Ramified Hecke operators fail to commute on $S_{(1, 0, 0)}(\mathrm{Fin}\,3, \mathbb{Q})$. -/
theorem heckeDoubleCosetOp_iwahori_not_comm :
    (heckeDoubleCosetOp (wt := stdWeight3) iwahoriMatA).comp (heckeDoubleCosetOp iwahoriMatB) ≠
      (heckeDoubleCosetOp iwahoriMatB).comp (heckeDoubleCosetOp iwahoriMatA) := by
  rw [heckeDoubleCosetOp_comp, heckeDoubleCosetOp_comp]
  intro heq
  have hj0 : 0 < weylDim3 stdWeight3 := weylDim3_pos stdWeight3
  have hf := congrFun (congrFun
    (congrArg DFunLike.coe heq) (deltaForm ℚ stdWeight3 2 ⟨0, hj0⟩)) 0
  have hv := congrFun hf ⟨0, hj0⟩
  rw [heckeDoubleCosetOp_apply, heckeDoubleCosetOp_apply, Fin.sum_univ_three,
    Fin.sum_univ_three] at hv
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at hv
  norm_num [iwahoriMatA, iwahoriMatB, deltaForm] at hv
/-- **Sharpness counterexample (iii-b)** — Non-symmetric ramified nilpotent correspondence. -/
def nilpotentHeckeMat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
/-- Non-zero superdiagonal entries of `nilpotentHeckeMat` and its square. -/
theorem nilpotentHeckeMat_entries :
    nilpotentHeckeMat 0 1 = 1 ∧ (nilpotentHeckeMat * nilpotentHeckeMat) 0 2 = 1 := by
  refine ⟨rfl, ?_⟩
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [nilpotentHeckeMat]
private theorem nilpotentHecke_sq_deltaForm_one :
    ((heckeDoubleCosetOp (wt := stdWeight3) nilpotentHeckeMat).comp
        (heckeDoubleCosetOp nilpotentHeckeMat))
      (deltaForm ℚ stdWeight3 1 ⟨0, weylDim3_pos stdWeight3⟩) = 0 := by
  rw [heckeDoubleCosetOp_comp]
  ext x j
  rw [heckeDoubleCosetOp_apply, zero_apply_forms, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases x
  · by_cases hj : j = ⟨0, weylDim3_pos stdWeight3⟩
    · subst hj
      norm_num [nilpotentHeckeMat, deltaForm]
    · simp [deltaForm, hj]
  · simp [nilpotentHeckeMat]
  · simp [nilpotentHeckeMat]
/-- Non-symmetry and strict Jordan kernel growth $\ker T \neq \ker(T^2)$ for
$T = T_{\mathrm{nilpotentHeckeMat}}$. -/
theorem not_symm_and_ker_ne_ker_sq_nilpotentHecke :
    nilpotentHeckeMatᵀ ≠ nilpotentHeckeMat ∧
      LinearMap.ker (heckeDoubleCosetOp (wt := stdWeight3) nilpotentHeckeMat) ≠
        LinearMap.ker ((heckeDoubleCosetOp (wt := stdWeight3) nilpotentHeckeMat).comp
          (heckeDoubleCosetOp nilpotentHeckeMat)) := by
  refine ⟨?_, ?_⟩
  · intro hsym
    have h01 : nilpotentHeckeMatᵀ 0 1 = nilpotentHeckeMat 0 1 :=
      congrFun (congrFun hsym 0) 1
    norm_num [Matrix.transpose_apply, nilpotentHeckeMat] at h01
  · intro hker
    have hj0 : 0 < weylDim3 stdWeight3 := weylDim3_pos stdWeight3
    have he1_sq : deltaForm ℚ stdWeight3 1 ⟨0, hj0⟩ ∈ LinearMap.ker
        ((heckeDoubleCosetOp (wt := stdWeight3) nilpotentHeckeMat).comp
          (heckeDoubleCosetOp nilpotentHeckeMat)) :=
      LinearMap.mem_ker.mpr nilpotentHecke_sq_deltaForm_one
    rw [← hker, LinearMap.mem_ker] at he1_sq
    have hv : heckeDoubleCosetOp nilpotentHeckeMat
        (deltaForm ℚ stdWeight3 1 ⟨0, hj0⟩) 0 ⟨0, hj0⟩ = 0 :=
      congrFun (congrFun he1_sq 0) ⟨0, hj0⟩
    rw [heckeDoubleCosetOp_apply, Fin.sum_univ_three] at hv
    norm_num [nilpotentHeckeMat, deltaForm] at hv
/-- **Failure of complete reducibility without self-adjointness**: $\ker T$ admits no
$T$-invariant direct-sum complement in $S_{(1, 0, 0)}(\mathrm{Fin}\,3, \mathbb{Q})$. -/
theorem not_exists_invariant_compl_nilpotentHecke :
    ¬ ∃ W : Submodule ℚ (compactAutoForms (Fin 3) ℚ stdWeight3),
      IsCompl (LinearMap.ker (heckeDoubleCosetOp (wt := stdWeight3) nilpotentHeckeMat)) W ∧
        ∀ w ∈ W, heckeDoubleCosetOp nilpotentHeckeMat w ∈ W := by
  rintro ⟨W, hcompl, hinv⟩
  set T := heckeDoubleCosetOp (wt := stdWeight3) nilpotentHeckeMat
  have hj0 : 0 < weylDim3 stdWeight3 := weylDim3_pos stdWeight3
  set e1 : compactAutoForms (Fin 3) ℚ stdWeight3 := deltaForm ℚ stdWeight3 1 ⟨0, hj0⟩
  have htop : e1 ∈ LinearMap.ker T ⊔ W := by
    rw [hcompl.codisjoint.eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
  have hTe1_eq : T e1 = T w := by
    rw [← huw, map_add, LinearMap.mem_ker.mp hu, zero_add]
  have hTe1_mem_W : T e1 ∈ W := hTe1_eq ▸ hinv w hw
  have hTe1_mem_ker : T e1 ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply]
    exact nilpotentHecke_sq_deltaForm_one
  have hTe1_zero : T e1 = 0 := by
    have hboth : T e1 ∈ LinearMap.ker T ⊓ W := ⟨hTe1_mem_ker, hTe1_mem_W⟩
    rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hboth
  have hv : T e1 0 ⟨0, hj0⟩ = 0 := congrFun (congrFun hTe1_zero 0) ⟨0, hj0⟩
  rw [heckeDoubleCosetOp_apply, Fin.sum_univ_three] at hv
  norm_num [nilpotentHeckeMat, e1, deltaForm] at hv

end NumberTheory.Automorphic.CompactUnitaryFm
