/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GaloisDeformation.BoundaryDuality
public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Givental Symplectic Loop Space for Quantum K-Theory

Formal loop-space symplectic geometry underlying genus-0 permutation-equivariant and fake quantum
K-theory in local coordinate $u = q - 1$, where $R\llbracket X \rrbracket$ models formal power
series in $u = q - 1$ and $R((X)) = \mathrm{HahnSeries}\;\mathbb{Z}\;R$ models formal Laurent
series near $q = 1$:

1. **The $q \mapsto q^{-1}$ involution**: Over any commutative ring $R$ (no field or characteristic
   assumptions), `PaperLib.PowerSeries.oneAddXInv` $= (1 + u)^{-1}$ and
   `PaperLib.PowerSeries.invQSeries` $= -u (1 + u)^{-1}$ induce ring-automorphism involutions
   `PaperLib.PowerSeries.invQEquiv R` and `PaperLib.LaurentSeries.invQEquiv R` representing
   $f(q) \mapsto f(q^{-1})$.
2. **Scalar Givental residue symplectic form**: Over any commutative ring $R$,
   $$\Omega(f, g) := -\bigl(\mathrm{invQEquiv}\;R\;f \cdot g \cdot \mathrm{oneAddXInv}\;R\bigr)
     .\mathrm{coeff}\;(-1)$$
   satisfies exact change-of-variables residue invariance
   (`PaperLib.LaurentSeries.coeff_neg_one_invQEquiv_mul_oneAddXInv`), is skew-symmetric and
   alternating (including characteristic $2$), has normalization $\Omega(1, -u^{-1}) = 1$,
   evaluates on monomials as $\Omega(u^a, u^{-b}) = (-1)^b \binom{b - 1}{a}$ ($b \ge 1$), is
   nondegenerate, and makes `LaurentSeries.polarSubmodule R R` ($\hat{\mathcal{K}}_-$) and
   `TauCeti.LaurentSeries.lattice R R 0` ($\hat{\mathcal{K}}_+$) complementary exact Lagrangian
   submodules.
3. **Vector-valued Givental symplectic form**: For an $R$-algebra $K_0$ and functional
   $\varphi : K_0 \to_R R$, the basis-free tensor form
   $\Omega^X(a \otimes f, c \otimes g) = \varphi(a c)\,\Omega(f, g)$ on $K_0 \otimes_R R((X))$
   is alternating whenever $\varphi(a c) = \varphi(c a)$ (in particular for symmetric Frobenius
   functionals). The complementary submodules $\hat{\mathcal{K}}_-^X$ and $\hat{\mathcal{K}}_+^X$
   are always isotropic, and given either a finite symmetric dual basis over a commutative ring $R$
   or a finite-dimensional symmetric Frobenius algebra over a field $K$, $\Omega^X$ is
   nondegenerate and both submodules are exact Lagrangian. Geometric specializations verify $X =
   \mathrm{pt}$ ($K_0 = \mathbb{Q}$) and $X = \mathbb{P}^1$ ($K_0 = \mathbb{Q}[\varepsilon]$ with
   Euler characteristic $\chi(a + b\varepsilon) = a + b$), alongside separation checks over
   $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$.

All results compile `sorry`-free under standard Lean axioms.

## Main definitions

- `PaperLib.PowerSeries.oneAddXInv`, `PaperLib.PowerSeries.invQSeries`,
  `PaperLib.PowerSeries.invQEquiv`: the $q \mapsto q^{-1}$ involution on formal power series.
- `PaperLib.LaurentSeries.invQRingHom`, `PaperLib.LaurentSeries.invQEquiv`: localization of the
  $q \mapsto q^{-1}$ involution to formal Laurent series.
- `PaperLib.LaurentSeries.giventalSymplecticForm`: scalar Givental residue symplectic form on
  $R((X))$.
- `PaperLib.AlgebraicGeometry.holomorphicLoopSubmodule`,
  `PaperLib.AlgebraicGeometry.polarLoopSubmodule`,
  `PaperLib.AlgebraicGeometry.giventalVectorSymplecticForm`: loop-space polarization and
  vector-valued Givental symplectic form on $K_0 \otimes_R R((X))$.
- `PaperLib.AlgebraicGeometry.p1EulerChar`, `PaperLib.AlgebraicGeometry.p1Basis`,
  `PaperLib.AlgebraicGeometry.p1DualBasis`: $K^0(\mathbb{P}^1) \otimes \mathbb{Q}$ Euler
  characteristic and Poincaré-dual basis.

## Main results

- `PaperLib.LaurentSeries.coeff_neg_one_invQEquiv_mul_oneAddXInv`,
  `PaperLib.LaurentSeries.giventalSymplecticForm_swap`,
  `PaperLib.LaurentSeries.giventalSymplecticForm_self`,
  `PaperLib.LaurentSeries.giventalSymplecticForm_one_neg_inv_X`,
  `PaperLib.LaurentSeries.giventalSymplecticForm_single_nat_neg`,
  `PaperLib.LaurentSeries.orthogonal_lattice_zero_eq`,
  `PaperLib.LaurentSeries.orthogonal_polarSubmodule_eq`,
  `PaperLib.LaurentSeries.isLagrangian_lattice_zero`,
  `PaperLib.LaurentSeries.isLagrangian_polarSubmodule`,
  `PaperLib.LaurentSeries.giventalSymplecticForm_nondegenerate`
- `PaperLib.AlgebraicGeometry.isCompl_polarLoopSubmodule_holomorphicLoopSubmodule`,
  `PaperLib.AlgebraicGeometry.sum_apply_mul_smul_eq_self`,
  `PaperLib.AlgebraicGeometry.orthogonal_holomorphicLoopSubmodule_eq_of_dualBasis`,
  `PaperLib.AlgebraicGeometry.orthogonal_polarLoopSubmodule_eq_of_dualBasis`,
  `PaperLib.AlgebraicGeometry.giventalVectorSymplecticForm_nondegenerate_of_dualBasis`,
  `PaperLib.AlgebraicGeometry.orthogonal_holomorphicLoopSubmodule_eq`,
  `PaperLib.AlgebraicGeometry.orthogonal_polarLoopSubmodule_eq`,
  `PaperLib.AlgebraicGeometry.giventalVectorSymplecticForm_nondegenerate`
- Specializations and separation results:
  `PaperLib.LaurentSeries.giventalSymplecticForm_int_separation`,
  `PaperLib.LaurentSeries.not_isLagrangian_bot_int`,
  `PaperLib.LaurentSeries.not_isLagrangian_top_int`,
  `PaperLib.AlgebraicGeometry.isSymmetricFrobeniusFunctional_id_rat`,
  `PaperLib.AlgebraicGeometry.isSymmetricFrobeniusFunctional_p1EulerChar`,
  `PaperLib.AlgebraicGeometry.giventalVectorSymplecticForm_p1_nondegenerate`

## References

- A. Givental, *On the WDVV equation in quantum K-theory*, Michigan Math. J. **48** (2000),
  295–304, DOI: `10.1307/mmj/1030132720`.
- A. Givental and Y.-P. Lee, *Quantum K-theory on flag manifolds, finite-difference Toda lattices
  and quantum groups*, Invent. Math. **151** (2003), 193–219, DOI: `10.1007/s00222-002-0250-y`.
- T. Coates and A. Givental, *Quantum Riemann–Roch, Lefschetz and Serre*, Ann. of Math. **165**
  (2007), 15–53, DOI: `10.4007/annals.2007.165.15`.
- M. A. Guest, *Harmonic Maps, Loop Groups, and Integrable Systems*, Cambridge University Press
  (1997), DOI: `10.1017/cbo9781139174848`.
- D. A. Cox and S. Katz, *Mirror Symmetry and Algebraic Geometry*, AMS Mathematical Surveys and
  Monographs **68** (1999), DOI: `10.1090/surv/068`.

## Tags

quantum K-theory, Givental formalism, symplectic loop space, formal Laurent series,
Lagrangian submodule, symmetric Frobenius algebra
-/

public section

open scoped LaurentSeries PowerSeries TensorProduct DualNumber

/-! ### 1. The $q \mapsto q^{-1}$ involution on formal power series -/

namespace PaperLib.PowerSeries
open _root_.PowerSeries

section InvQ
variable (R : Type*) [CommRing R]

/-- The formal power series $(1 + X)^{-1} = \sum_{n=0}^{\infty} (-1)^n X^n$, representing
$q^{-1} = (1 + u)^{-1}$ near $q = 1$. -/
@[expose] noncomputable def oneAddXInv : PowerSeries R :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n

/-- Definitional unfolding of `oneAddXInv`. -/
lemma oneAddXInv_def : oneAddXInv R = PowerSeries.mk fun n ↦ (-1 : R) ^ n := rfl

/-- The formal power series $-X (1 + X)^{-1} = \sum_{n=1}^{\infty} (-1)^n X^n$, representing
$q^{-1} - 1 = -u / (1 + u)$ near $q = 1$. -/
@[expose] noncomputable def invQSeries : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (-1 : R) ^ n

/-- Definitional unfolding of `invQSeries`. -/
lemma invQSeries_def :
    invQSeries R = PowerSeries.mk fun n ↦ if n = 0 then 0 else (-1 : R) ^ n := rfl

variable {R}
/-- Coefficient formula for `oneAddXInv`: $[X^n](1 + X)^{-1} = (-1)^n$. -/
@[simp, grind =] theorem coeff_oneAddXInv (n : ℕ) :
    PowerSeries.coeff n (oneAddXInv R) = (-1 : R) ^ n := PowerSeries.coeff_mk n _

/-- Coefficient formula for `invQSeries`. -/
@[simp, grind =] theorem coeff_invQSeries (n : ℕ) :
    PowerSeries.coeff n (invQSeries R) = if n = 0 then 0 else (-1 : R) ^ n :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `oneAddXInv` is $1$. -/
@[simp, grind =] theorem constantCoeff_oneAddXInv :
    PowerSeries.constantCoeff (oneAddXInv R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oneAddXInv, pow_zero]

/-- The constant coefficient of `invQSeries` is $0$. -/
@[simp, grind =] theorem constantCoeff_invQSeries :
    PowerSeries.constantCoeff (invQSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invQSeries, ite_eq_left rfl]

variable (R)
/-- Relating the coordinate shift to the reciprocal: $1 + \mathrm{invQSeries} = (1 + X)^{-1}$. -/
theorem one_add_invQSeries : (1 : R⟦X⟧) + invQSeries R = oneAddXInv R := by
  ext n; cases n <;> simp

/-- Multiplicative inverse identity $(1 + X) \cdot \mathrm{oneAddXInv} = 1$. -/
@[simp, grind =] theorem one_add_X_mul_oneAddXInv :
    ((1 : R⟦X⟧) + PowerSeries.X) * oneAddXInv R = 1 := by
  ext n; rw [add_mul, one_mul, map_add, coeff_oneAddXInv]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero, pow_zero, PowerSeries.coeff_one, ite_eq_left rfl]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_oneAddXInv, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), pow_succ, mul_neg_one, neg_add_cancel]

/-- Commuted inverse identity $\mathrm{oneAddXInv} \cdot (1 + X) = 1$. -/
@[simp, grind =] theorem oneAddXInv_mul_one_add_X :
    oneAddXInv R * ((1 : R⟦X⟧) + PowerSeries.X) = 1 := by
  rw [mul_comm, one_add_X_mul_oneAddXInv]

/-- Inverse identity $(1 + X)(1 + \mathrm{invQSeries}) = 1$. -/
@[simp, grind =] theorem one_add_X_mul_one_add_invQSeries :
    ((1 : R⟦X⟧) + PowerSeries.X) * (1 + invQSeries R) = 1 := by
  rw [one_add_invQSeries, one_add_X_mul_oneAddXInv]

/-- Factorization $\mathrm{invQSeries} = -X \cdot \mathrm{oneAddXInv}$. -/
theorem invQSeries_eq_neg_X_mul_oneAddXInv :
    invQSeries R = -PowerSeries.X * oneAddXInv R := by
  ext n
  cases n with
  | zero => simp [neg_mul]
  | succ k =>
    rw [coeff_invQSeries, ite_eq_right (Nat.succ_ne_zero k), neg_mul, map_neg,
      PowerSeries.coeff_succ_X_mul, coeff_oneAddXInv, pow_succ, mul_neg_one]

/-- `invQSeries R` is substitutable into any formal power series (zero constant coefficient). -/
theorem hasSubst_invQSeries : PowerSeries.HasSubst (invQSeries R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_invQSeries

/-- Self-inversion of the substitution parameter: $\mathrm{invQSeries}(\mathrm{invQSeries}) = X$.
-/
@[simp, grind =] theorem subst_invQSeries_invQSeries :
    (invQSeries R).subst (invQSeries R) = PowerSeries.X := by
  have hsub := congrArg (PowerSeries.substAlgHom (hasSubst_invQSeries R))
    (one_add_X_mul_one_add_invQSeries R)
  simp only [map_mul, map_add, map_one, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hsub
  have hcancel : (1 : R⟦X⟧) + (invQSeries R).subst (invQSeries R) = 1 + PowerSeries.X := by
    calc 1 + (invQSeries R).subst (invQSeries R)
        = ((1 + PowerSeries.X) * (1 + invQSeries R)) *
            (1 + (invQSeries R).subst (invQSeries R)) := by
              rw [one_add_X_mul_one_add_invQSeries, one_mul]
      _ = (1 + PowerSeries.X) *
            ((1 + invQSeries R) * (1 + (invQSeries R).subst (invQSeries R))) := mul_assoc _ _ _
      _ = 1 + PowerSeries.X := by rw [hsub, mul_one]
  exact add_left_cancel hcancel

/-- The $q \mapsto q^{-1}$ ring-automorphism involution on $R\llbracket X \rrbracket$ given by
formal substitution $f(X) \mapsto f(-X / (1 + X))$. -/
@[expose] noncomputable def invQEquiv : PowerSeries R ≃+* PowerSeries R where
  toFun := PowerSeries.subst (invQSeries R)
  invFun := PowerSeries.subst (invQSeries R)
  left_inv f := by
    rw [PowerSeries.subst_comp_subst_apply (hasSubst_invQSeries R) (hasSubst_invQSeries R),
      subst_invQSeries_invQSeries, PowerSeries.X_subst]
  right_inv f := by
    rw [PowerSeries.subst_comp_subst_apply (hasSubst_invQSeries R) (hasSubst_invQSeries R),
      subst_invQSeries_invQSeries, PowerSeries.X_subst]
  map_mul' f g := PowerSeries.subst_mul (hasSubst_invQSeries R) f g
  map_add' f g := PowerSeries.subst_add (hasSubst_invQSeries R) f g

/-- Definitional evaluation of `PaperLib.PowerSeries.invQEquiv` via `PowerSeries.subst`. -/
lemma invQEquiv_def (f : R⟦X⟧) : invQEquiv R f = f.subst (invQSeries R) := rfl

/-- Evaluation of `PaperLib.PowerSeries.invQEquiv` via `PowerSeries.subst`. -/
@[grind =] theorem invQEquiv_apply (f : R⟦X⟧) : invQEquiv R f = f.subst (invQSeries R) := rfl

/-- `PaperLib.PowerSeries.invQEquiv` is its own inverse. -/
@[simp, grind =] theorem invQEquiv_symm : (invQEquiv R).symm = invQEquiv R := rfl

/-- `PaperLib.PowerSeries.invQEquiv` is an involution: `invQEquiv (invQEquiv f) = f`. -/
@[simp, grind =] theorem invQEquiv_invQEquiv (f : R⟦X⟧) :
    invQEquiv R (invQEquiv R f) = f := (invQEquiv R).left_inv f

/-- `PaperLib.PowerSeries.invQEquiv` is an involutive function. -/
theorem invQEquiv_involutive : Function.Involutive (invQEquiv R) := invQEquiv_invQEquiv R

/-- Action of `PaperLib.PowerSeries.invQEquiv` on the indeterminate $X$:
$X \mapsto -X / (1 + X)$. -/
@[simp, grind =] theorem invQEquiv_X :
    invQEquiv R (PowerSeries.X : R⟦X⟧) = invQSeries R :=
  PowerSeries.subst_X (hasSubst_invQSeries R)

/-- `PaperLib.PowerSeries.invQEquiv` fixes constant series `C r`. -/
@[simp, grind =] theorem invQEquiv_C (r : R) :
    invQEquiv R (PowerSeries.C r) = PowerSeries.C r := PowerSeries.subst_C r

/-- `PaperLib.PowerSeries.invQEquiv` is $R$-linear with respect to scalar multiplication. -/
@[simp, grind =] theorem invQEquiv_smul (r : R) (f : R⟦X⟧) :
    invQEquiv R (r • f) = r • invQEquiv R f :=
  PowerSeries.subst_smul (hasSubst_invQSeries R) r f

/-- `PaperLib.PowerSeries.invQEquiv` sends $q = 1 + X$ to $q^{-1} = (1 + X)^{-1}$. -/
@[grind =] theorem invQEquiv_one_add_X :
    invQEquiv R ((1 : R⟦X⟧) + PowerSeries.X) = oneAddXInv R := by
  rw [map_add, map_one, invQEquiv_X, one_add_invQSeries]

/-- `PaperLib.PowerSeries.invQEquiv` sends $q^{-1} = (1 + X)^{-1}$ back to $q = 1 + X$. -/
@[simp, grind =] theorem invQEquiv_oneAddXInv :
    invQEquiv R (oneAddXInv R) = 1 + PowerSeries.X := by
  rw [← invQEquiv_one_add_X, invQEquiv_invQEquiv]

end InvQ
end PaperLib.PowerSeries

/-! ### 2. The $q \mapsto q^{-1}$ involution and Givental symplectic form on Laurent series -/

namespace PaperLib.LaurentSeries
open HahnSeries _root_.LaurentSeries

section InvQ
variable (R : Type*) [CommRing R]

/-- Inverse identity $(1 + X) \cdot \mathrm{oneAddXInv} = 1$ inside $R((X))$. -/
theorem one_add_X_mul_coe_oneAddXInv :
    ((1 : R⸨X⸩) + single 1 1) * (PowerSeries.oneAddXInv R : R⸨X⸩) = 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ R) (PowerSeries.one_add_X_mul_oneAddXInv R)
  simpa only [map_mul, map_add, map_one, HahnSeries.ofPowerSeries_X] using h

/-- Explicit inverse of `PaperLib.PowerSeries.invQSeries R` inside $R((X))$:
$\mathrm{invQSeries} \cdot (-(1 + X) X^{-1}) = 1$. -/
theorem coe_invQSeries_mul_inv :
    (PowerSeries.invQSeries R : R⸨X⸩) * (-(1 + single 1 1) * single (-1) 1) = 1 := by
  have hfac : (PowerSeries.invQSeries R : R⸨X⸩) =
      -single 1 1 * (PowerSeries.oneAddXInv R : R⸨X⸩) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ R)
      (PowerSeries.invQSeries_eq_neg_X_mul_oneAddXInv R)
    simpa only [map_mul, map_neg, HahnSeries.ofPowerSeries_X] using h
  rw [hfac]
  calc (-single 1 (1 : R) * (PowerSeries.oneAddXInv R : R⸨X⸩)) *
          (-(1 + single 1 1) * single (-1) 1)
      = ((1 + single 1 1) * (PowerSeries.oneAddXInv R : R⸨X⸩)) *
          (single 1 (1 : R) * single (-1) 1) := by ring
    _ = 1 := by
          rw [one_add_X_mul_coe_oneAddXInv, single_mul_single, add_neg_cancel, mul_one,
            single_zero_one, one_mul]

/-- Underlying ring endomorphism $f(q) \mapsto f(q^{-1})$ on $R((X))$, constructed by localizing
`PaperLib.PowerSeries.invQEquiv R` at $X$. -/
@[expose] noncomputable def invQRingHom : R⸨X⸩ →+* R⸨X⸩ :=
  IsLocalization.lift (M := Submonoid.powers (_root_.PowerSeries.X : R⟦X⟧))
    (g := (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →+* R⸨X⸩).comp
      (PowerSeries.invQEquiv R : R⟦X⟧ →+* R⟦X⟧))
    (by
      rintro ⟨_, n, rfl⟩
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, map_pow, PowerSeries.invQEquiv_X]
      exact (isUnit_iff_exists_inv.mpr ⟨_, coe_invQSeries_mul_inv R⟩).pow n)

/-- On coerced power series, `invQRingHom R` agrees with `PaperLib.PowerSeries.invQEquiv R`. -/
theorem invQRingHom_coe (p : R⟦X⟧) :
    invQRingHom R (p : R⸨X⸩) = (PowerSeries.invQEquiv R p : R⸨X⸩) :=
  IsLocalization.lift_eq (M := Submonoid.powers (_root_.PowerSeries.X : R⟦X⟧)) _ p

/-- Involutivity of `invQRingHom R`: `invQRingHom R ∘ invQRingHom R = id`. -/
theorem invQRingHom_comp_self :
    (invQRingHom R).comp (invQRingHom R) = RingHom.id R⸨X⸩ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (_root_.PowerSeries.X : R⟦X⟧))
    (RingHom.ext fun p ↦ ?_)
  change invQRingHom R (invQRingHom R (p : R⸨X⸩)) = (p : R⸨X⸩)
  rw [invQRingHom_coe, invQRingHom_coe, PowerSeries.invQEquiv_invQEquiv]

/-- The $q \mapsto q^{-1}$ ring-automorphism involution on formal Laurent series $R((X))$
over any commutative ring $R$, extending `PaperLib.PowerSeries.invQEquiv R` via localization
at $X$. -/
@[expose] noncomputable def invQEquiv : R⸨X⸩ ≃+* R⸨X⸩ where
  toFun := invQRingHom R
  invFun := invQRingHom R
  left_inv f := RingHom.congr_fun (invQRingHom_comp_self R) f
  right_inv f := RingHom.congr_fun (invQRingHom_comp_self R) f
  map_mul' := map_mul (invQRingHom R)
  map_add' := map_add (invQRingHom R)

/-- `PaperLib.LaurentSeries.invQEquiv` agrees with `PaperLib.PowerSeries.invQEquiv` on coerced
power series. -/
@[simp, grind =] theorem invQEquiv_coe (p : R⟦X⟧) :
    invQEquiv R (p : R⸨X⸩) = (PowerSeries.invQEquiv R p : R⸨X⸩) := invQRingHom_coe R p

/-- `PaperLib.LaurentSeries.invQEquiv` is its own inverse. -/
@[simp, grind =] theorem invQEquiv_symm : (invQEquiv R).symm = invQEquiv R := rfl

/-- `PaperLib.LaurentSeries.invQEquiv` is an involution: `invQEquiv (invQEquiv f) = f`. -/
@[simp, grind =] theorem invQEquiv_invQEquiv (f : R⸨X⸩) :
    invQEquiv R (invQEquiv R f) = f := (invQEquiv R).left_inv f

/-- `PaperLib.LaurentSeries.invQEquiv` is an involutive function. -/
theorem invQEquiv_involutive : Function.Involutive (invQEquiv R) := invQEquiv_invQEquiv R

/-- `PaperLib.LaurentSeries.invQEquiv` fixes scalar series `single 0 r`. -/
@[simp, grind =] theorem invQEquiv_single_zero (r : R) :
    invQEquiv R (single (0 : ℤ) r) = single 0 r := by
  simpa only [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, PowerSeries.invQEquiv_C] using
    invQEquiv_coe R (_root_.PowerSeries.C r)

/-- `PaperLib.LaurentSeries.invQEquiv` is $R$-linear with respect to scalar multiplication. -/
@[simp, grind =] theorem invQEquiv_smul (r : R) (f : R⸨X⸩) :
    invQEquiv R (r • f) = r • invQEquiv R f := by
  rw [← single_zero_mul_eq_smul, map_mul, invQEquiv_single_zero, single_zero_mul_eq_smul]

/-- Action of `PaperLib.LaurentSeries.invQEquiv` on $X = \mathrm{single}\;1\;1$. -/
@[simp, grind =] theorem invQEquiv_single_one :
    invQEquiv R (single (1 : ℤ) (1 : R)) = (PowerSeries.invQSeries R : R⸨X⸩) := by
  rw [← _root_.PowerSeries.coe_X, invQEquiv_coe, PowerSeries.invQEquiv_X]

/-- `PaperLib.LaurentSeries.invQEquiv` sends $q = 1 + X$ to $q^{-1} = \mathrm{oneAddXInv}\;R$. -/
@[grind =] theorem invQEquiv_one_add_X :
    invQEquiv R ((1 : R⸨X⸩) + single 1 1) = (PowerSeries.oneAddXInv R : R⸨X⸩) := by
  rw [map_add, map_one, invQEquiv_single_one, ← PowerSeries.one_add_invQSeries,
    _root_.PowerSeries.coe_add, _root_.PowerSeries.coe_one]

/-- `PaperLib.LaurentSeries.invQEquiv` sends $q^{-1} = \mathrm{oneAddXInv}\;R$ back to
$q = 1 + X$. -/
@[grind =] theorem invQEquiv_oneAddXInv :
    invQEquiv R (PowerSeries.oneAddXInv R : R⸨X⸩) = 1 + single 1 1 := by
  rw [← invQEquiv_one_add_X, invQEquiv_invQEquiv]

/-- Action of `PaperLib.LaurentSeries.invQEquiv` on $X^{-1}$: $X^{-1} \mapsto -(1 + X) X^{-1}$. -/
theorem invQEquiv_inv_X :
    invQEquiv R (single (-1 : ℤ) (1 : R)) = -(1 + single 1 1) * single (-1) 1 := by
  have hmul : invQEquiv R (single (1 : ℤ) (1 : R)) * invQEquiv R (single (-1 : ℤ) (1 : R)) = 1 := by
    rw [← map_mul, single_mul_single, add_neg_cancel, mul_one, single_zero_one, map_one]
  rw [invQEquiv_single_one] at hmul
  calc invQEquiv R (single (-1 : ℤ) (1 : R))
      = ((PowerSeries.invQSeries R : R⸨X⸩) * (-(1 + single 1 1) * single (-1) 1)) *
          invQEquiv R (single (-1 : ℤ) (1 : R)) := by rw [coe_invQSeries_mul_inv, one_mul]
    _ = (-(1 + single 1 1) * single (-1) 1) *
          ((PowerSeries.invQSeries R : R⸨X⸩) * invQEquiv R (single (-1 : ℤ) (1 : R))) := by ring
    _ = -(1 + single 1 1) * single (-1) 1 := by rw [hmul, mul_one]

/-- Expanded form of `invQEquiv_inv_X`: `invQEquiv R (single (-1) 1) = -single (-1) 1 - 1`. -/
@[simp, grind =] theorem invQEquiv_single_neg_one :
    invQEquiv R (single (-1 : ℤ) (1 : R)) = -single (-1) 1 - 1 := by
  rw [invQEquiv_inv_X]
  calc -(1 + single (1 : ℤ) (1 : R)) * single (-1 : ℤ) (1 : R)
      = -single (-1) 1 - single 1 1 * single (-1) 1 := by ring
    _ = -single (-1) 1 - 1 := by
          rw [single_mul_single, add_neg_cancel, mul_one, single_zero_one]

private lemma single_int_pow (k : ℤ) (a : ℕ) :
    (single k (1 : R) : R⸨X⸩) ^ a = single ((a : ℤ) * k) 1 := by
  induction a with
  | zero => simp [single_zero_one]
  | succ n ih => rw [pow_succ, ih, single_mul_single, mul_one, Nat.cast_succ, add_mul, one_mul]

/-- Action of `PaperLib.LaurentSeries.invQEquiv` on negative monomial powers:
$X^{-a} \mapsto (-1)^a (1 + X)^a X^{-a}$ for all $a \in \mathbb{N}$. -/
theorem invQEquiv_single_neg_pow (a : ℕ) :
    invQEquiv R (single (-(a : ℤ)) (1 : R)) =
      (-1 : R⸨X⸩) ^ a * (1 + single 1 1) ^ a * single (-(a : ℤ)) 1 := by
  have hpow : (single (-1 : ℤ) (1 : R) : R⸨X⸩) ^ a = single (-(a : ℤ)) 1 := by
    rw [single_int_pow, mul_neg_one]
  rw [← hpow, map_pow, invQEquiv_inv_X, show -(1 + single (1 : ℤ) (1 : R)) =
      (-1 : R⸨X⸩) * (1 + single 1 1) by ring, mul_pow, mul_pow, hpow]

/-- `PaperLib.LaurentSeries.invQEquiv` preserves the holomorphic lattice $U_0(R)$. -/
theorem invQEquiv_mem_lattice_zero {f : R⸨X⸩}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R R 0) :
    invQEquiv R f ∈ TauCeti.LaurentSeries.lattice R R 0 := by
  obtain ⟨p, rfl⟩ := TauCeti.LaurentSeries.mem_lattice_zero_iff.mp hf
  rw [invQEquiv_coe]
  exact TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero _

end InvQ

section SymplecticForm
variable (R : Type*) [CommRing R]

private lemma single_eq_smul_one (n : ℤ) (r : R) :
    single n r = r • single n (1 : R) := by
  rw [← single_zero_mul_eq_smul, single_mul_single, zero_add, mul_one]

private lemma one_add_X_pow_eq_sum (m : ℕ) :
    (1 + single (1 : ℤ) (1 : R) : R⸨X⸩) ^ m =
      ∑ j ∈ Finset.range (m + 1), single (j : ℤ) (m.choose j : R) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, single_int_pow, mul_one,
    show (m.choose j : R⸨X⸩) = single (0 : ℤ) (m.choose j : R) by
      rw [← HahnSeries.C_apply, map_natCast],
    single_mul_single, add_zero, one_mul]

private lemma coeff_one_add_X_pow_nat (m k : ℕ) :
    ((1 + single (1 : ℤ) (1 : R) : R⸨X⸩) ^ m).coeff (k : ℤ) = (m.choose k : R) := by
  rw [one_add_X_pow_eq_sum, coeff_sum]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ coeff_single_of_ne (by omega))
      (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hk), coeff_single_same]
  · rw [Finset.sum_eq_zero (fun j hj ↦ coeff_single_of_ne (by
      rw [Finset.mem_range] at hj; omega)), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma coeff_one_add_X_pow_neg (m : ℕ) {n : ℤ} (hn : n < 0) :
    ((1 + single (1 : ℤ) (1 : R) : R⸨X⸩) ^ m).coeff n = 0 := by
  rw [one_add_X_pow_eq_sum, coeff_sum]
  exact Finset.sum_eq_zero fun j _ ↦ coeff_single_of_ne (by omega)

private lemma coeff_one_add_X_pow_mul_of_mem_lattice (a : ℕ) {h : R⸨X⸩}
    (hh : h ∈ TauCeti.LaurentSeries.lattice R R (a : ℤ)) :
    ((1 + single (1 : ℤ) (1 : R) : R⸨X⸩) ^ a * h).coeff (a : ℤ) = h.coeff (a : ℤ) := by
  rw [one_add_X_pow_eq_sum, Finset.sum_mul, coeff_sum, Finset.sum_eq_single 0]
  · rw [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, single_zero_one, one_mul]
  · intro j _ hj
    rw [show (a : ℤ) = ((a : ℤ) - (j : ℤ)) + (j : ℤ) by omega, coeff_single_mul_add,
      TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hh (by omega), mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos a)) h0

private lemma invQEquiv_single_neg_succ_mul_oneAddXInv_mul (m : ℕ) (g : R⸨X⸩) :
    invQEquiv R (single (-((m + 1 : ℕ) : ℤ)) (1 : R)) * g *
        (PowerSeries.oneAddXInv R : R⸨X⸩) =
      ((-1 : R) ^ (m + 1)) •
        (((1 + single (1 : ℤ) (1 : R)) ^ m * g) * single (-((m + 1 : ℕ) : ℤ)) 1) := by
  have hc : (-1 : R⸨X⸩) ^ (m + 1) = HahnSeries.C ((-1 : R) ^ (m + 1)) := by
    rw [map_pow, map_neg, map_one]
  calc invQEquiv R (single (-((m + 1 : ℕ) : ℤ)) (1 : R)) * g *
          (PowerSeries.oneAddXInv R : R⸨X⸩)
      = (-1 : R⸨X⸩) ^ (m + 1) * (1 + single 1 1) ^ (m + 1) *
          single (-((m + 1 : ℕ) : ℤ)) 1 * g * (PowerSeries.oneAddXInv R : R⸨X⸩) := by
            rw [invQEquiv_single_neg_pow]
    _ = (-1 : R⸨X⸩) ^ (m + 1) * (((1 + single 1 1) ^ m * g) *
          single (-((m + 1 : ℕ) : ℤ)) 1) *
          ((1 + single 1 1) * (PowerSeries.oneAddXInv R : R⸨X⸩)) := by
            rw [pow_succ]; ring
    _ = ((-1 : R) ^ (m + 1)) •
          (((1 + single (1 : ℤ) (1 : R)) ^ m * g) * single (-((m + 1 : ℕ) : ℤ)) 1) := by
            rw [one_add_X_mul_coe_oneAddXInv, mul_one, hc, HahnSeries.C_apply,
              single_zero_mul_eq_smul]

private lemma eq_zero_of_neg_one_pow_mul_eq_zero {n : ℕ} {x : R} (h : (-1 : R) ^ n * x = 0) :
    x = 0 := by
  have hm := congrArg (fun y : R ↦ (-1 : R) ^ n * y) h
  simpa only [mul_zero, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] using hm

/-- **Change-of-variables residue invariance**: for every formal Laurent series $h \in R((X))$ over
any commutative ring $R$, substituting $q \mapsto q^{-1}$ negates the logarithmic residue
$\mathrm{Res}_{q=1}\,h(q)\,\frac{dq}{q}$. -/
theorem coeff_neg_one_invQEquiv_mul_oneAddXInv (h : R⸨X⸩) :
    (invQEquiv R h * (PowerSeries.oneAddXInv R : R⸨X⸩)).coeff (-1) =
      -(h * (PowerSeries.oneAddXInv R : R⸨X⸩)).coeff (-1) := by
  have hint (s : R⸨X⸩) (hs : s ∈ TauCeti.LaurentSeries.lattice R R 0) :
      (s * (PowerSeries.oneAddXInv R : R⸨X⸩)).coeff (-1) = 0 := by
    have hmul := TauCeti.LaurentSeries.mul_mem_lattice hs
      (TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero (PowerSeries.oneAddXInv R))
    rw [add_zero] at hmul
    exact TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hmul (by omega)
  conv_lhs => rw [← polarProj_add_integralProj_apply R h]
  conv_rhs => rw [← polarProj_add_integralProj_apply R h]
  have hi : integralProj R h ∈ TauCeti.LaurentSeries.lattice R R 0 :=
    tailCutoffProj_mem_lattice R 0 h
  rw [map_add, add_mul, add_mul, coeff_add, coeff_add,
    hint _ (invQEquiv_mem_lattice_zero R hi), hint _ hi, add_zero, add_zero]
  set p := polarProj R h
  have hp : p ∈ polarCutoffSubmodule R R 0 := polarCutoffProj_mem_polarCutoffSubmodule R 0 h
  rw [eq_sum_Ico_of_mem_polarCutoffSubmodule hp, map_sum (invQEquiv R), Finset.sum_mul,
    Finset.sum_mul, coeff_sum, coeff_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := (Finset.mem_Ico.mp hn).2
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
  rw [single_eq_smul_one R (-((m + 1 : ℕ) : ℤ)) (p.coeff _), invQEquiv_smul, smul_mul_assoc,
    smul_mul_assoc, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, ← mul_neg]
  congr 1
  have h1 := invQEquiv_single_neg_succ_mul_oneAddXInv_mul R m 1
  rw [mul_one, mul_one] at h1
  rw [h1, coeff_smul, smul_eq_mul,
    show (-1 : ℤ) = (m : ℤ) + (-((m + 1 : ℕ) : ℤ)) by omega,
    coeff_mul_single_add, mul_one, coeff_one_add_X_pow_nat, Nat.choose_self, Nat.cast_one, mul_one,
    coeff_single_mul_add, one_mul, coeff_coe_powerSeries, PowerSeries.coeff_oneAddXInv,
    pow_succ, mul_neg_one]

/-- The scalar Givental residue symplectic form on $R((X))$ over any commutative ring $R$:
$$\Omega(f, g) := -\bigl(\mathrm{invQEquiv}\;R\;f \cdot g \cdot \mathrm{oneAddXInv}\;R\bigr)
  .\mathrm{coeff}\;(-1)$$
matching $-\mathrm{Res}_{q=1}\, f(q^{-1})\,g(q)\,\frac{dq}{q}$. -/
@[expose] noncomputable def giventalSymplecticForm : LinearMap.BilinForm R R⸨X⸩ :=
  LinearMap.mk₂ R
    (fun f g ↦ -(invQEquiv R f * g * (PowerSeries.oneAddXInv R : R⸨X⸩)).coeff (-1))
    (fun f₁ f₂ g ↦ by rw [map_add, add_mul, add_mul, coeff_add, neg_add])
    (fun r f g ↦ by
      rw [invQEquiv_smul, smul_mul_assoc, smul_mul_assoc, coeff_smul, smul_eq_mul,
        smul_eq_mul, mul_neg])
    (fun f g₁ g₂ ↦ by rw [mul_add, add_mul, coeff_add, neg_add])
    (fun r f g ↦ by
      rw [mul_smul_comm, smul_mul_assoc, coeff_smul, smul_eq_mul, smul_eq_mul, mul_neg])

/-- Unfolding identity for `giventalSymplecticForm`. -/
@[grind =] theorem giventalSymplecticForm_apply (f g : R⸨X⸩) :
    giventalSymplecticForm R f g =
      -(invQEquiv R f * g * (PowerSeries.oneAddXInv R : R⸨X⸩)).coeff (-1) := rfl

/-- Skew-symmetry of `giventalSymplecticForm`: $\Omega(f, g) = -\Omega(g, f)$. -/
theorem giventalSymplecticForm_swap (f g : R⸨X⸩) :
    giventalSymplecticForm R f g = -giventalSymplecticForm R g f := by
  rw [giventalSymplecticForm_apply, giventalSymplecticForm_apply, neg_neg]
  have h := coeff_neg_one_invQEquiv_mul_oneAddXInv R (invQEquiv R f * g)
  rw [map_mul, invQEquiv_invQEquiv, mul_comm f (invQEquiv R g)] at h
  exact h.symm

/-- `giventalSymplecticForm R` is reflexive (`B f g = 0 → B g f = 0`). -/
theorem giventalSymplecticForm_isRefl : (giventalSymplecticForm R).IsRefl :=
  fun f g h ↦ by rw [giventalSymplecticForm_swap, h, neg_zero]

/-- Isotropy of the holomorphic lattice $U_0(R)$ ($\hat{\mathcal{K}}_+$) under
`giventalSymplecticForm`. -/
theorem giventalSymplecticForm_eq_zero_of_mem_lattice_zero {f g : R⸨X⸩}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R R 0)
    (hg : g ∈ TauCeti.LaurentSeries.lattice R R 0) :
    giventalSymplecticForm R f g = 0 := by
  rw [giventalSymplecticForm_apply]
  have h12 := TauCeti.LaurentSeries.mul_mem_lattice (invQEquiv_mem_lattice_zero R hf) hg
  rw [add_zero] at h12
  have h123 := TauCeti.LaurentSeries.mul_mem_lattice h12
    (TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero (PowerSeries.oneAddXInv R))
  rw [add_zero] at h123
  rw [TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice h123 (by omega), neg_zero]

private lemma giventalSymplecticForm_single_neg_neg (m n : ℕ) :
    giventalSymplecticForm R (single (-((m + 1 : ℕ) : ℤ)) (1 : R))
      (single (-((n + 1 : ℕ) : ℤ)) (1 : R)) = 0 := by
  rw [giventalSymplecticForm_apply, invQEquiv_single_neg_succ_mul_oneAddXInv_mul,
    mul_assoc, single_mul_single, mul_one, coeff_smul, smul_eq_mul,
    show (-1 : ℤ) = ((m + n + 1 : ℕ) : ℤ) + (-((n + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ)) by omega,
    coeff_mul_single_add, mul_one, coeff_one_add_X_pow_nat,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, neg_zero]

/-- Isotropy of the polar submodule $R((X))_-$ ($\hat{\mathcal{K}}_-$) under
`giventalSymplecticForm`. -/
theorem giventalSymplecticForm_eq_zero_of_mem_polarSubmodule {f g : R⸨X⸩}
    (hf : f ∈ polarSubmodule R R) (hg : g ∈ polarSubmodule R R) :
    giventalSymplecticForm R f g = 0 := by
  rw [eq_sum_Ico_of_mem_polarCutoffSubmodule hf, eq_sum_Ico_of_mem_polarCutoffSubmodule hg,
    LinearMap.map_sum₂]
  refine Finset.sum_eq_zero fun i hi ↦ (map_sum _ _ _).trans <| Finset.sum_eq_zero fun j hj ↦ ?_
  have hi0 : i < 0 := (Finset.mem_Ico.mp hi).2
  have hj0 : j < 0 := (Finset.mem_Ico.mp hj).2
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -((n + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
  rw [single_eq_smul_one R (-((m + 1 : ℕ) : ℤ)) (f.coeff _),
    single_eq_smul_one R (-((n + 1 : ℕ) : ℤ)) (g.coeff _), LinearMap.map_smul₂, map_smul,
    giventalSymplecticForm_single_neg_neg, smul_zero, smul_zero]

/-- Alternation of `giventalSymplecticForm`: $\Omega(f, f) = 0$ over **every** commutative ring
$R$, including characteristic $2$. -/
@[simp, grind =] theorem giventalSymplecticForm_self (f : R⸨X⸩) :
    giventalSymplecticForm R f f = 0 := by
  have hp : polarProj R f ∈ polarSubmodule R R := polarCutoffProj_mem_polarCutoffSubmodule R 0 f
  have hi : integralProj R f ∈ TauCeti.LaurentSeries.lattice R R 0 :=
    tailCutoffProj_mem_lattice R 0 f
  conv_lhs => rw [← polarProj_add_integralProj_apply R f]
  simp only [map_add, LinearMap.add_apply]
  rw [giventalSymplecticForm_eq_zero_of_mem_polarSubmodule R hp hp,
    giventalSymplecticForm_eq_zero_of_mem_lattice_zero R hi hi,
    zero_add, add_zero, giventalSymplecticForm_swap R (integralProj R f) (polarProj R f),
    neg_add_cancel]

/-- `giventalSymplecticForm R` is an alternating bilinear form over every commutative ring $R$. -/
theorem giventalSymplecticForm_isAlt : (giventalSymplecticForm R).IsAlt :=
  giventalSymplecticForm_self R

/-- Exact binomial formula for the pairing of $X^a$ ($a \in \mathbb{N}$) with $X^{-b}$
($b \ge 1$): $\Omega(X^a, X^{-b}) = (-1)^b \binom{b - 1}{a}$. -/
theorem giventalSymplecticForm_single_nat_neg (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    giventalSymplecticForm R (single (a : ℤ) (1 : R)) (single (-(b : ℤ)) (1 : R)) =
      (-1 : R) ^ b * (Nat.choose (b - 1) a : R) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = m + 1 := ⟨b - 1, by omega⟩
  rw [giventalSymplecticForm_swap, giventalSymplecticForm_apply, neg_neg,
    invQEquiv_single_neg_succ_mul_oneAddXInv_mul, mul_assoc, single_mul_single, mul_one,
    coeff_smul, smul_eq_mul, Nat.add_sub_cancel]
  by_cases ham : a ≤ m
  · rw [show (-1 : ℤ) = ((m - a : ℕ) : ℤ) + ((a : ℤ) + -((m + 1 : ℕ) : ℤ)) by omega,
      coeff_mul_single_add, mul_one, coeff_one_add_X_pow_nat, Nat.choose_symm ham]
  · rw [show (-1 : ℤ) = ((m : ℤ) - (a : ℤ)) + ((a : ℤ) + -((m + 1 : ℕ) : ℤ)) by omega,
      coeff_mul_single_add, mul_one, coeff_one_add_X_pow_neg R m (by omega), mul_zero,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Upper-triangular vanishing: $\Omega(X^a, X^{-b}) = 0$ whenever $a \ge b \ge 1$. -/
theorem giventalSymplecticForm_single_eq_zero_of_le {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    giventalSymplecticForm R (single (a : ℤ) (1 : R)) (single (-(b : ℤ)) (1 : R)) = 0 := by
  rw [giventalSymplecticForm_single_nat_neg R a hb,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Diagonal pairing on monomials: $\Omega(X^{b - 1}, X^{-b}) = (-1)^b$ for every $b \ge 1$. -/
@[grind =] theorem giventalSymplecticForm_single_diag {b : ℕ} (hb : 1 ≤ b) :
    giventalSymplecticForm R (single (((b - 1 : ℕ) : ℤ)) (1 : R)) (single (-(b : ℤ)) (1 : R)) =
      (-1 : R) ^ b := by
  rw [giventalSymplecticForm_single_nat_neg R (b - 1) hb, Nat.choose_self, Nat.cast_one, mul_one]

/-- Normalization sign: $\Omega(1, X^{-1}) = -1$. -/
@[simp, grind =] theorem giventalSymplecticForm_one_inv_X :
    giventalSymplecticForm R 1 (single (-1 : ℤ) (1 : R)) = -1 := by
  simpa only [Nat.sub_self, Nat.cast_zero, single_zero_one, Nat.cast_one, pow_one] using
    giventalSymplecticForm_single_diag R (b := 1) le_rfl

/-- Normalization sign: $\Omega(1, -X^{-1}) = 1$. -/
@[grind =] theorem giventalSymplecticForm_one_neg_inv_X :
    giventalSymplecticForm R 1 (-single (-1 : ℤ) (1 : R)) = 1 := by
  rw [map_neg, giventalSymplecticForm_one_inv_X, neg_neg]

/-- Exact Lagrangianity of the holomorphic lattice $U_0(R)$ ($\hat{\mathcal{K}}_+$):
$(U_0(R))^{\perp_\Omega} = U_0(R)$. -/
@[simp, grind =] theorem orthogonal_lattice_zero_eq :
    (giventalSymplecticForm R).orthogonal (TauCeti.LaurentSeries.lattice R R 0) =
      TauCeti.LaurentSeries.lattice R R 0 := by
  ext g; rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hg ↦ ?_,
    fun hg f hf ↦ giventalSymplecticForm_eq_zero_of_mem_lattice_zero R hf hg⟩
  have hgp_orth : ∀ f ∈ TauCeti.LaurentSeries.lattice R R 0,
      giventalSymplecticForm R f (polarProj R g) = 0 := fun f hf ↦ by
    have hsplit : giventalSymplecticForm R f (polarProj R g) +
        giventalSymplecticForm R f (integralProj R g) = 0 := by
      rw [← map_add, polarProj_add_integralProj_apply, hg f hf]
    have hi : integralProj R g ∈ TauCeti.LaurentSeries.lattice R R 0 :=
      tailCutoffProj_mem_lattice R 0 g
    rwa [giventalSymplecticForm_eq_zero_of_mem_lattice_zero R hf hi, add_zero] at hsplit
  have hgp_zero : polarProj R g = 0 := by
    by_contra hne
    have hmem : polarProj R g ∈ polarCutoffSubmodule R R 0 :=
      polarCutoffProj_mem_polarCutoffSubmodule R 0 g
    have hne_ord : (polarProj R g).coeff (polarProj R g).order ≠ 0 :=
      coeff_order_eq_zero.not.mpr hne
    have hord_neg : (polarProj R g).order < 0 := by
      by_contra hge; exact hne_ord (hmem _ (not_lt.mp hge))
    obtain ⟨b, hb_pos, hord_eq⟩ : ∃ b : ℕ, 1 ≤ b ∧ (polarProj R g).order = -(b : ℤ) :=
      ⟨(-(polarProj R g).order).toNat, by omega, by omega⟩
    have h0 := hgp_orth _ (TauCeti.LaurentSeries.single_mem_lattice (by omega) 1 :
      single (((b - 1 : ℕ) : ℤ)) (1 : R) ∈ _)
    rw [eq_sum_Ico_of_mem_polarCutoffSubmodule hmem, map_sum, Finset.sum_eq_single
      (polarProj R g).order] at h0
    · rw [single_eq_smul_one R (polarProj R g).order _, hord_eq, map_smul,
        giventalSymplecticForm_single_diag R hb_pos, smul_eq_mul, mul_comm] at h0
      exact hne_ord (hord_eq ▸ eq_zero_of_neg_one_pow_mul_eq_zero R h0)
    · intro m hm hm_ne
      have hm_gt : (polarProj R g).order < m := lt_of_le_of_ne (Finset.mem_Ico.mp hm).1 hm_ne.symm
      have hm_lt : m < 0 := (Finset.mem_Ico.mp hm).2
      obtain ⟨c, hc_pos, hcm⟩ : ∃ c : ℕ, 1 ≤ c ∧ m = -(c : ℤ) := ⟨(-m).toNat, by omega, by omega⟩
      rw [single_eq_smul_one R m _, hcm, map_smul,
        giventalSymplecticForm_single_eq_zero_of_le R hc_pos (by omega), smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hord_neg⟩) hnot
  rw [← polarProj_add_integralProj_apply R g, hgp_zero, zero_add]
  exact tailCutoffProj_mem_lattice R 0 g

/-- Exact Lagrangianity of the polar submodule $R((X))_-$ ($\hat{\mathcal{K}}_-$):
$(R((X))_-)^{\perp_\Omega} = R((X))_-$. -/
@[simp, grind =] theorem orthogonal_polarSubmodule_eq :
    (giventalSymplecticForm R).orthogonal (polarSubmodule R R) = polarSubmodule R R := by
  ext g; rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hg ↦ ?_,
    fun hg f hf ↦ giventalSymplecticForm_eq_zero_of_mem_polarSubmodule R hf hg⟩
  have hgi_orth : ∀ f ∈ polarSubmodule R R, giventalSymplecticForm R f (integralProj R g) = 0 :=
    fun f hf ↦ by
      have hsplit : giventalSymplecticForm R f (polarProj R g) +
          giventalSymplecticForm R f (integralProj R g) = 0 := by
        rw [← map_add, polarProj_add_integralProj_apply, hg f hf]
      have hp : polarProj R g ∈ polarSubmodule R R := polarCutoffProj_mem_polarCutoffSubmodule R 0 g
      rwa [giventalSymplecticForm_eq_zero_of_mem_polarSubmodule R hf hp, zero_add] at hsplit
  have hgi_zero : integralProj R g = 0 := by
    by_contra hne
    have hmem : integralProj R g ∈ TauCeti.LaurentSeries.lattice R R 0 :=
      tailCutoffProj_mem_lattice R 0 g
    have hne_ord : (integralProj R g).coeff (integralProj R g).order ≠ 0 :=
      coeff_order_eq_zero.not.mpr hne
    have hord_nonneg : 0 ≤ (integralProj R g).order := by
      by_contra hlt; exact hne_ord (TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hmem
        (not_le.mp hlt))
    obtain ⟨a, ha_eq⟩ : ∃ a : ℕ, (integralProj R g).order = (a : ℤ) :=
      ⟨(integralProj R g).order.toNat, by omega⟩
    have h0 := hgi_orth _ (single_mem_polarSubmodule (by omega) 1 :
      single (-((a + 1 : ℕ) : ℤ)) (1 : R) ∈ _)
    have hgi_lat : integralProj R g ∈ TauCeti.LaurentSeries.lattice R R (a : ℤ) :=
      TauCeti.LaurentSeries.mem_lattice_iff.mpr fun n hn ↦ coeff_eq_zero_of_lt_order (by omega)
    rw [giventalSymplecticForm_apply, invQEquiv_single_neg_succ_mul_oneAddXInv_mul, coeff_smul,
      smul_eq_mul, show (-1 : ℤ) = (a : ℤ) + (-((a + 1 : ℕ) : ℤ)) by omega,
      coeff_mul_single_add, mul_one, coeff_one_add_X_pow_mul_of_mem_lattice R a hgi_lat,
      neg_eq_zero] at h0
    exact hne_ord (ha_eq ▸ eq_zero_of_neg_one_pow_mul_eq_zero R h0)
  rw [← polarProj_add_integralProj_apply R g, hgi_zero, add_zero]
  exact polarCutoffProj_mem_polarCutoffSubmodule R 0 g

/-- `TauCeti.LaurentSeries.lattice R R 0` ($\hat{\mathcal{K}}_+$) is a Lagrangian submodule for
`giventalSymplecticForm R`. -/
theorem isLagrangian_lattice_zero :
    (giventalSymplecticForm R).IsLagrangian (TauCeti.LaurentSeries.lattice R R 0) :=
  orthogonal_lattice_zero_eq R

/-- `polarSubmodule R R` ($\hat{\mathcal{K}}_-$) is a Lagrangian submodule for
`giventalSymplecticForm R`. -/
theorem isLagrangian_polarSubmodule :
    (giventalSymplecticForm R).IsLagrangian (polarSubmodule R R) :=
  orthogonal_polarSubmodule_eq R

/-- The scalar Givental symplectic form `giventalSymplecticForm R` is nondegenerate on both sides
over every commutative ring $R$. -/
theorem giventalSymplecticForm_nondegenerate :
    (giventalSymplecticForm R).Nondegenerate := by
  have hright : (giventalSymplecticForm R).SeparatingRight := fun g hg ↦ by
    have h1 : g ∈ TauCeti.LaurentSeries.lattice R R 0 := by
      rw [← orthogonal_lattice_zero_eq]; exact fun f _ ↦ hg f
    have h2 : g ∈ polarSubmodule R R := by
      rw [← orthogonal_polarSubmodule_eq]; exact fun f _ ↦ hg f
    have hbot : g ∈ (⊥ : Submodule R R⸨X⸩) := by
      rw [← (isCompl_polarSubmodule_lattice_zero R).inf_eq_bot]; exact ⟨h2, h1⟩
    exact (Submodule.mem_bot R).mp hbot
  exact ⟨fun f hf ↦ hright f fun g ↦ by rw [giventalSymplecticForm_swap, hf g, neg_zero], hright⟩

end SymplecticForm

section ScalarWitnesses

/-- Positive/negative separation witness over $\mathbb{Z}$: $\Omega(1, -X^{-1}) = 1 \neq 0$,
while $\Omega(1, 1) = 0$ and $\Omega(X^{-1}, X^{-2}) = 0$. -/
theorem giventalSymplecticForm_int_separation :
    giventalSymplecticForm ℤ 1 (-single (-1 : ℤ) (1 : ℤ)) = 1 ∧
      giventalSymplecticForm ℤ 1 (-single (-1 : ℤ) (1 : ℤ)) ≠ 0 ∧
      giventalSymplecticForm ℤ 1 1 = 0 ∧
      giventalSymplecticForm ℤ (single (-1 : ℤ) 1) (single (-2 : ℤ) 1) = 0 := by
  refine ⟨giventalSymplecticForm_one_neg_inv_X ℤ, by simp, giventalSymplecticForm_self ℤ 1, ?_⟩
  exact giventalSymplecticForm_eq_zero_of_mem_polarSubmodule ℤ
    (single_mem_polarSubmodule (by omega) 1) (single_mem_polarSubmodule (by omega) 1)

/-- Negative `IsLagrangian` witness over $\mathbb{Z}$: $\bot$ is not Lagrangian for
`giventalSymplecticForm ℤ`. -/
theorem not_isLagrangian_bot_int :
    ¬ (giventalSymplecticForm ℤ).IsLagrangian (⊥ : Submodule ℤ ℤ⸨X⸩) := by
  intro h
  have h1 : (1 : ℤ⸨X⸩) ∈ (⊥ : Submodule ℤ ℤ⸨X⸩) := by
    rw [← h.orthogonalBilin_eq]
    exact fun x hx ↦ by rw [(Submodule.mem_bot ℤ).mp hx, map_zero, LinearMap.zero_apply]
  have h0 := congrArg (fun s : ℤ⸨X⸩ ↦ s.coeff 0) ((Submodule.mem_bot ℤ).mp h1)
  simp only [coeff_one, ↓reduceIte, coeff_zero] at h0
  exact one_ne_zero h0

/-- Negative `IsLagrangian` witness over $\mathbb{Z}$: $\top$ is not Lagrangian for
`giventalSymplecticForm ℤ`. -/
theorem not_isLagrangian_top_int :
    ¬ (giventalSymplecticForm ℤ).IsLagrangian (⊤ : Submodule ℤ ℤ⸨X⸩) := by
  intro h
  have h0 := h.apply_eq_zero (x := (1 : ℤ⸨X⸩)) (y := -single (-1 : ℤ) 1) trivial trivial
  rw [giventalSymplecticForm_one_neg_inv_X] at h0
  exact one_ne_zero h0

/-- Characteristic-$2$ witness over $\mathbb{Z}/2\mathbb{Z}$: `giventalSymplecticForm (ZMod 2)` is
genuinely alternating (`Ω f f = 0`) and nonzero (`Ω(1, X⁻¹) = 1 ≠ 0`). -/
private theorem giventalSymplecticForm_zmod_two_witness :
    (∀ f : (ZMod 2)⸨X⸩, giventalSymplecticForm (ZMod 2) f f = 0) ∧
      giventalSymplecticForm (ZMod 2) 1 (single (-1 : ℤ) (1 : ZMod 2)) = 1 ∧
      giventalSymplecticForm (ZMod 2) 1 (single (-1 : ℤ) (1 : ZMod 2)) ≠ 0 := by
  refine ⟨giventalSymplecticForm_self (ZMod 2), ?_, ?_⟩ <;>
    rw [giventalSymplecticForm_one_inv_X] <;> decide

end ScalarWitnesses
end PaperLib.LaurentSeries

/-! ### 3. Vector-valued Givental symplectic form for a symmetric Frobenius algebra -/

namespace PaperLib.AlgebraicGeometry
open HahnSeries _root_.LaurentSeries PaperLib.LaurentSeries

section LoopPolarization
variable (R K₀ : Type*) [CommSemiring R] [AddCommMonoid K₀] [Module R K₀]

/-- The holomorphic loop submodule $\hat{\mathcal{K}}_+^X = K_0 \otimes_R U_0(R)$ inside
$K_0 \otimes_R R((X))$. -/
@[expose] noncomputable def holomorphicLoopSubmodule : Submodule R (K₀ ⊗[R] R⸨X⸩) :=
  LinearMap.range ((TauCeti.LaurentSeries.lattice R R 0).subtype.lTensor K₀)

/-- Definitional unfolding of `holomorphicLoopSubmodule`. -/
lemma holomorphicLoopSubmodule_def :
    holomorphicLoopSubmodule R K₀ =
      LinearMap.range ((TauCeti.LaurentSeries.lattice R R 0).subtype.lTensor K₀) := rfl

/-- The polar loop submodule $\hat{\mathcal{K}}_-^X = K_0 \otimes_R R((X))_-$ inside
$K_0 \otimes_R R((X))$. -/
@[expose] noncomputable def polarLoopSubmodule : Submodule R (K₀ ⊗[R] R⸨X⸩) :=
  LinearMap.range ((_root_.LaurentSeries.polarSubmodule R R).subtype.lTensor K₀)

/-- Definitional unfolding of `polarLoopSubmodule`. -/
lemma polarLoopSubmodule_def :
    polarLoopSubmodule R K₀ =
      LinearMap.range ((_root_.LaurentSeries.polarSubmodule R R).subtype.lTensor K₀) := rfl

variable {R K₀}
/-- Pure tensors $a \otimes f$ with $f \in U_0(R)$ belong to `holomorphicLoopSubmodule R K₀`. -/
theorem tmul_mem_holomorphicLoopSubmodule (a : K₀) {f : R⸨X⸩}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R R 0) :
    a ⊗ₜ[R] f ∈ holomorphicLoopSubmodule R K₀ := ⟨a ⊗ₜ[R] ⟨f, hf⟩, rfl⟩

/-- Pure tensors $a \otimes f$ with $f \in R((X))_-$ belong to `polarLoopSubmodule R K₀`. -/
theorem tmul_mem_polarLoopSubmodule (a : K₀) {f : R⸨X⸩}
    (hf : f ∈ _root_.LaurentSeries.polarSubmodule R R) :
    a ⊗ₜ[R] f ∈ polarLoopSubmodule R K₀ := ⟨a ⊗ₜ[R] ⟨f, hf⟩, rfl⟩

variable (R K₀)
/-- Range characterization of `holomorphicLoopSubmodule` via `(integralProj R).lTensor K₀`. -/
theorem holomorphicLoopSubmodule_eq_range_lTensor :
    holomorphicLoopSubmodule R K₀ = LinearMap.range ((integralProj R).lTensor K₀) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul a f =>
      refine ⟨a ⊗ₜ[R] f.1, ?_⟩
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, integralProj_def,
        tailCutoffProj_eq_self_of_mem R f.2]
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul a f => exact tmul_mem_holomorphicLoopSubmodule a (tailCutoffProj_mem_lattice R 0 f)
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Range characterization of `polarLoopSubmodule` via `(polarProj R).lTensor K₀`. -/
theorem polarLoopSubmodule_eq_range_lTensor :
    polarLoopSubmodule R K₀ = LinearMap.range ((polarProj R).lTensor K₀) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul a f =>
      refine ⟨a ⊗ₜ[R] f.1, ?_⟩
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, polarProj_def,
        polarCutoffProj_eq_self_of_mem R f.2]
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul a f =>
      exact tmul_mem_polarLoopSubmodule a (polarCutoffProj_mem_polarCutoffSubmodule R 0 f)
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Basis-free internal direct-sum splitting
$K_0 \otimes_R R((X)) = \hat{\mathcal{K}}_-^X \oplus \hat{\mathcal{K}}_+^X$, valid for every
$R$-module $K_0$ without any flatness or basis hypothesis. -/
theorem isCompl_polarLoopSubmodule_holomorphicLoopSubmodule :
    IsCompl (polarLoopSubmodule R K₀) (holomorphicLoopSubmodule R K₀) := by
  have hsum : (polarProj R (V := R)).lTensor K₀ + (integralProj R (V := R)).lTensor K₀ =
      LinearMap.id := by
    rw [← LinearMap.lTensor_add, polarProj_add_integralProj, LinearMap.lTensor_id]
  have hpi : (polarProj R (V := R)).lTensor K₀ ∘ₗ (integralProj R (V := R)).lTensor K₀ = 0 := by
    rw [← LinearMap.lTensor_comp, polarProj_comp_integralProj, LinearMap.lTensor_zero]
  have hpp : (polarProj R (V := R)).lTensor K₀ ∘ₗ (polarProj R (V := R)).lTensor K₀ =
      (polarProj R (V := R)).lTensor K₀ := by
    rw [← LinearMap.lTensor_comp, polarProj_comp_self]
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff, polarLoopSubmodule_eq_range_lTensor, holomorphicLoopSubmodule_eq_range_lTensor]
    rintro x ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    rw [Submodule.mem_bot]
    have h1 := LinearMap.congr_fun hpp y
    have h2 := LinearMap.congr_fun hpi z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
    rw [← h1, ← hz, h2]
  · rw [eq_top_iff, polarLoopSubmodule_eq_range_lTensor, holomorphicLoopSubmodule_eq_range_lTensor]
    intro x _
    have hx := LinearMap.congr_fun hsum x
    simp only [LinearMap.add_apply, LinearMap.id_apply] at hx
    rw [← hx]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

end LoopPolarization

section VectorSymplecticForm
variable {R K₀ : Type*} [CommRing R] [Ring K₀] [Algebra R K₀]

/-- Basis-free vector-valued Givental symplectic form $\Omega^X$ on $K_0 \otimes_R R((X))$
induced by a linear functional $\varphi : K_0 \to_R R$, sending
$(a \otimes f, c \otimes g) \mapsto \varphi(a c)\,\Omega(f, g)$. -/
@[expose] noncomputable def giventalVectorSymplecticForm (φ : K₀ →ₗ[R] R) :
    LinearMap.BilinForm R (K₀ ⊗[R] R⸨X⸩) :=
  LinearMap.BilinForm.tmul (R := R) (A := R)
    ((LinearMap.mul R K₀).compr₂ φ) (LaurentSeries.giventalSymplecticForm R)

/-- Definitional unfolding of `giventalVectorSymplecticForm` as `LinearMap.BilinForm.tmul`. -/
lemma giventalVectorSymplecticForm_def (φ : K₀ →ₗ[R] R) :
    giventalVectorSymplecticForm φ =
      LinearMap.BilinForm.tmul (R := R) (A := R)
        ((LinearMap.mul R K₀).compr₂ φ) (LaurentSeries.giventalSymplecticForm R) := rfl

/-- Evaluation of `giventalVectorSymplecticForm` on pure tensors:
$\Omega^X(a \otimes f, c \otimes g) = \varphi(a c)\,\Omega(f, g)$. -/
@[simp, grind =] theorem giventalVectorSymplecticForm_tmul (φ : K₀ →ₗ[R] R)
    (a c : K₀) (f g : R⸨X⸩) :
    giventalVectorSymplecticForm φ (a ⊗ₜ[R] f) (c ⊗ₜ[R] g) =
      φ (a * c) * giventalSymplecticForm R f g := by
  change giventalSymplecticForm R f g • φ (a * c) = _; rw [smul_eq_mul, mul_comm]

/-- Skew-symmetry of `giventalVectorSymplecticForm φ` whenever $\varphi(a c) = \varphi(c a)$. -/
theorem giventalVectorSymplecticForm_swap {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (x y : K₀ ⊗[R] R⸨X⸩) :
    giventalVectorSymplecticForm φ x y = -giventalVectorSymplecticForm φ y x := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    induction y using TensorProduct.inductionOn with
    | tmul c g =>
      rw [giventalVectorSymplecticForm_tmul, giventalVectorSymplecticForm_tmul, hφ a c,
        giventalSymplecticForm_swap R f g, mul_neg]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, neg_add]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, neg_add]

/-- `giventalVectorSymplecticForm φ` is reflexive whenever $\varphi(a c) = \varphi(c a)$. -/
theorem giventalVectorSymplecticForm_isRefl {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) : (giventalVectorSymplecticForm φ).IsRefl :=
  fun x y h ↦ by rw [giventalVectorSymplecticForm_swap hφ, h, neg_zero]

/-- Alternation of `giventalVectorSymplecticForm φ` over every commutative ring $R$ (including
characteristic $2$) whenever $\varphi(a c) = \varphi(c a)$. -/
theorem giventalVectorSymplecticForm_self {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (x : K₀ ⊗[R] R⸨X⸩) :
    giventalVectorSymplecticForm φ x x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a f => rw [giventalVectorSymplecticForm_tmul, giventalSymplecticForm_self, mul_zero]
  | add y z hy hz =>
    simp only [map_add, LinearMap.add_apply]
    rw [hy, hz, zero_add, add_zero, giventalVectorSymplecticForm_swap hφ z y, neg_add_cancel]

/-- `giventalVectorSymplecticForm φ` is alternating whenever $\varphi(a c) = \varphi(c a)$. -/
theorem giventalVectorSymplecticForm_isAlt {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) : (giventalVectorSymplecticForm φ).IsAlt :=
  giventalVectorSymplecticForm_self hφ

/-- Specialization: `giventalVectorSymplecticForm φ` is alternating for every symmetric Frobenius
functional `φ`. -/
theorem giventalVectorSymplecticForm_isAlt_of_isSymmetricFrobeniusFunctional {φ : K₀ →ₗ[R] R}
    (hφ : φ.IsSymmetricFrobeniusFunctional) : (giventalVectorSymplecticForm φ).IsAlt :=
  giventalVectorSymplecticForm_isAlt hφ.apply_mul_comm

/-- Isotropy of the holomorphic loop submodule $\hat{\mathcal{K}}_+^X$ for
`giventalVectorSymplecticForm φ`. -/
theorem giventalVectorSymplecticForm_eq_zero_of_mem_holomorphicLoopSubmodule
    (φ : K₀ →ₗ[R] R) {x y : K₀ ⊗[R] R⸨X⸩}
    (hx : x ∈ holomorphicLoopSubmodule R K₀) (hy : y ∈ holomorphicLoopSubmodule R K₀) :
    giventalVectorSymplecticForm φ x y = 0 := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  induction u using TensorProduct.inductionOn with
  | tmul a f =>
    induction v using TensorProduct.inductionOn with
    | tmul c g =>
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, giventalVectorSymplecticForm_tmul,
        giventalSymplecticForm_eq_zero_of_mem_lattice_zero R f.2 g.2, mul_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- Isotropy of the polar loop submodule $\hat{\mathcal{K}}_-^X$ for
`giventalVectorSymplecticForm φ`. -/
theorem giventalVectorSymplecticForm_eq_zero_of_mem_polarLoopSubmodule
    (φ : K₀ →ₗ[R] R) {x y : K₀ ⊗[R] R⸨X⸩}
    (hx : x ∈ polarLoopSubmodule R K₀) (hy : y ∈ polarLoopSubmodule R K₀) :
    giventalVectorSymplecticForm φ x y = 0 := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  induction u using TensorProduct.inductionOn with
  | tmul a f =>
    induction v using TensorProduct.inductionOn with
    | tmul c g =>
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, giventalVectorSymplecticForm_tmul,
        giventalSymplecticForm_eq_zero_of_mem_polarSubmodule R f.2 g.2, mul_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

private noncomputable def loopCoord {ι : Type*} (b : Module.Basis ι R K₀) (i : ι) :
    K₀ ⊗[R] R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  (TensorProduct.lid R R⸨X⸩).toLinearMap ∘ₗ (b.coord i).rTensor R⸨X⸩

private lemma loopCoord_tmul {ι : Type*} (b : Module.Basis ι R K₀) (i : ι) (a : K₀) (f : R⸨X⸩) :
    loopCoord b i (a ⊗ₜ[R] f) = b.repr a i • f := rfl

private lemma sum_tmul_loopCoord {ι : Type*} [Fintype ι] (b : Module.Basis ι R K₀)
    (x : K₀ ⊗[R] R⸨X⸩) : ∑ i : ι, b i ⊗ₜ[R] loopCoord b i x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    simp_rw [loopCoord_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    rw [b.sum_repr a]
  | add _ _ hy hz => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hy, hz]

/-- **Dual-basis resolution identity**: given a finite basis `b` of $K_0$ and a dual family
`bDual` with $\varphi(b_i \cdot b^{\vee}_j) = \delta_{ij}$, every $a \in K_0$ expands as
$\sum_i \varphi(a \cdot b^{\vee}_i)\, b_i = a$. -/
theorem sum_apply_mul_smul_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : K₀ →ₗ[R] R)
    (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0) (a : K₀) :
    ∑ i : ι, φ (a * bDual i) • b i = a := by
  have hcoeff : ∀ i : ι, φ (a * bDual i) = b.repr a i := fun i ↦ by
    conv_lhs => rw [← b.sum_repr a]
    rw [Finset.sum_mul, map_sum]
    simp_rw [smul_mul_assoc, map_smul, smul_eq_mul, hdual]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl, mul_one]
  simp_rw [hcoeff]; exact b.sum_repr a

section DualBasis
variable {ι : Type*} [Finite ι] [DecidableEq ι]

private lemma giventalVectorSymplecticForm_tmul_dual_left {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0)
    (i : ι) (g : R⸨X⸩) (x : K₀ ⊗[R] R⸨X⸩) :
    giventalVectorSymplecticForm φ (bDual i ⊗ₜ[R] g) x =
      giventalSymplecticForm R g (loopCoord b i x) := by
  let _ := Fintype.ofFinite ι
  conv_lhs => rw [← sum_tmul_loopCoord b x]
  rw [map_sum]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [giventalVectorSymplecticForm_tmul, hφ, hdual j i, ite_eq_right hj, zero_mul]
  · rw [giventalVectorSymplecticForm_tmul, hφ, hdual i i, ite_eq_left rfl, one_mul]

/-- Exact Lagrangianity of $\hat{\mathcal{K}}_+^X$ over any commutative ring $R$ given a finite
basis and symmetric dual basis for $(K_0, \varphi)$. -/
theorem orthogonal_holomorphicLoopSubmodule_eq_of_dualBasis {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0) :
    (giventalVectorSymplecticForm φ).orthogonal (holomorphicLoopSubmodule R K₀) =
      holomorphicLoopSubmodule R K₀ := by
  let _ := Fintype.ofFinite ι
  ext x; rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx ↦ ?_,
    fun hx y hy ↦ giventalVectorSymplecticForm_eq_zero_of_mem_holomorphicLoopSubmodule φ hy hx⟩
  rw [← sum_tmul_loopCoord b x]
  refine Submodule.sum_mem _ fun i _ ↦ tmul_mem_holomorphicLoopSubmodule (b i) ?_
  rw [← LaurentSeries.orthogonal_lattice_zero_eq R, LinearMap.BilinForm.mem_orthogonal_iff]
  intro g hg
  rw [← giventalVectorSymplecticForm_tmul_dual_left hφ b bDual hdual i g x]
  exact hx _ (tmul_mem_holomorphicLoopSubmodule (bDual i) hg)

/-- Exact Lagrangianity of $\hat{\mathcal{K}}_-^X$ over any commutative ring $R$ given a finite
basis and symmetric dual basis for $(K_0, \varphi)$. -/
theorem orthogonal_polarLoopSubmodule_eq_of_dualBasis {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0) :
    (giventalVectorSymplecticForm φ).orthogonal (polarLoopSubmodule R K₀) =
      polarLoopSubmodule R K₀ := by
  let _ := Fintype.ofFinite ι
  ext x; rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx ↦ ?_,
    fun hx y hy ↦ giventalVectorSymplecticForm_eq_zero_of_mem_polarLoopSubmodule φ hy hx⟩
  rw [← sum_tmul_loopCoord b x]
  refine Submodule.sum_mem _ fun i _ ↦ tmul_mem_polarLoopSubmodule (b i) ?_
  rw [← LaurentSeries.orthogonal_polarSubmodule_eq R, LinearMap.BilinForm.mem_orthogonal_iff]
  intro g hg
  rw [← giventalVectorSymplecticForm_tmul_dual_left hφ b bDual hdual i g x]
  exact hx _ (tmul_mem_polarLoopSubmodule (bDual i) hg)

/-- `holomorphicLoopSubmodule R K₀` is Lagrangian under `giventalVectorSymplecticForm φ` given a
finite symmetric dual basis. -/
theorem isLagrangian_holomorphicLoopSubmodule_of_dualBasis {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0) :
    (giventalVectorSymplecticForm φ).IsLagrangian (holomorphicLoopSubmodule R K₀) :=
  orthogonal_holomorphicLoopSubmodule_eq_of_dualBasis hφ b bDual hdual

/-- `polarLoopSubmodule R K₀` is Lagrangian under `giventalVectorSymplecticForm φ` given a finite
symmetric dual basis. -/
theorem isLagrangian_polarLoopSubmodule_of_dualBasis {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0) :
    (giventalVectorSymplecticForm φ).IsLagrangian (polarLoopSubmodule R K₀) :=
  orthogonal_polarLoopSubmodule_eq_of_dualBasis hφ b bDual hdual

/-- Nondegeneracy of `giventalVectorSymplecticForm φ` over any commutative ring $R$ given a finite
basis and symmetric dual basis for $(K_0, \varphi)$. -/
theorem giventalVectorSymplecticForm_nondegenerate_of_dualBasis {φ : K₀ →ₗ[R] R}
    (hφ : ∀ a c : K₀, φ (a * c) = φ (c * a)) (b : Module.Basis ι R K₀) (bDual : ι → K₀)
    (hdual : ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0) :
    (giventalVectorSymplecticForm φ).Nondegenerate := by
  let _ := Fintype.ofFinite ι
  have hright : (giventalVectorSymplecticForm φ).SeparatingRight := fun x hx ↦ by
    rw [← sum_tmul_loopCoord b x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hci : loopCoord b i x = 0 := (giventalSymplecticForm_nondegenerate R).2 _ fun g ↦ by
      rw [← giventalVectorSymplecticForm_tmul_dual_left hφ b bDual hdual i g x]; exact hx _
    rw [hci, TensorProduct.tmul_zero]
  exact ⟨fun x hx ↦ hright x fun y ↦ by rw [giventalVectorSymplecticForm_swap hφ, hx y, neg_zero],
    hright⟩

end DualBasis
end VectorSymplecticForm

section SymmetricFrobeniusField
variable {K K₀ : Type*} [Field K] [Ring K₀] [Algebra K K₀] [FiniteDimensional K K₀]

private lemma exists_dualBasis_of_isSymmetricFrobeniusFunctional {φ : K₀ →ₗ[K] K}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    ∃ (b : Module.Basis (Fin (Module.finrank K K₀)) K K₀)
      (bDual : Fin (Module.finrank K K₀) → K₀),
      ∀ i j, φ (b i * bDual j) = if i = j then 1 else 0 := by
  let b := Module.finBasis K K₀
  let bDual : Fin (Module.finrank K K₀) → K₀ :=
    fun j ↦ hφ.isFrobeniusFunctional.toDualEquiv.symm (b.dualBasis j)
  refine ⟨b, bDual, fun i j ↦ ?_⟩
  rw [hφ.apply_mul_comm, ← hφ.isFrobeniusFunctional.toDualEquiv_apply_apply (bDual j) (b i),
    hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply (b.dualBasis j),
    Module.Basis.dualBasis_apply_self]

/-- Over a field $K$, for any finite-dimensional symmetric Frobenius algebra $(K_0, \varphi)$,
the holomorphic loop submodule $\hat{\mathcal{K}}_+^X$ is exact Lagrangian for $\Omega^X$. -/
theorem orthogonal_holomorphicLoopSubmodule_eq {φ : K₀ →ₗ[K] K}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (giventalVectorSymplecticForm φ).orthogonal (holomorphicLoopSubmodule K K₀) =
      holomorphicLoopSubmodule K K₀ := by
  obtain ⟨b, bDual, hdual⟩ := exists_dualBasis_of_isSymmetricFrobeniusFunctional hφ
  exact orthogonal_holomorphicLoopSubmodule_eq_of_dualBasis hφ.apply_mul_comm b bDual hdual

/-- Over a field $K$, for any finite-dimensional symmetric Frobenius algebra $(K_0, \varphi)$,
the polar loop submodule $\hat{\mathcal{K}}_-^X$ is exact Lagrangian for $\Omega^X$. -/
theorem orthogonal_polarLoopSubmodule_eq {φ : K₀ →ₗ[K] K}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (giventalVectorSymplecticForm φ).orthogonal (polarLoopSubmodule K K₀) =
      polarLoopSubmodule K K₀ := by
  obtain ⟨b, bDual, hdual⟩ := exists_dualBasis_of_isSymmetricFrobeniusFunctional hφ
  exact orthogonal_polarLoopSubmodule_eq_of_dualBasis hφ.apply_mul_comm b bDual hdual

/-- `holomorphicLoopSubmodule K K₀` is Lagrangian under `giventalVectorSymplecticForm φ` for any
finite-dimensional symmetric Frobenius algebra $(K_0, \varphi)$ over a field $K$. -/
theorem isLagrangian_holomorphicLoopSubmodule {φ : K₀ →ₗ[K] K}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (giventalVectorSymplecticForm φ).IsLagrangian (holomorphicLoopSubmodule K K₀) :=
  orthogonal_holomorphicLoopSubmodule_eq hφ

/-- `polarLoopSubmodule K K₀` is Lagrangian under `giventalVectorSymplecticForm φ` for any
finite-dimensional symmetric Frobenius algebra $(K_0, \varphi)$ over a field $K$. -/
theorem isLagrangian_polarLoopSubmodule {φ : K₀ →ₗ[K] K}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (giventalVectorSymplecticForm φ).IsLagrangian (polarLoopSubmodule K K₀) :=
  orthogonal_polarLoopSubmodule_eq hφ

/-- Over a field $K$, `giventalVectorSymplecticForm φ` is nondegenerate for every
finite-dimensional symmetric Frobenius algebra $(K_0, \varphi)$. -/
theorem giventalVectorSymplecticForm_nondegenerate {φ : K₀ →ₗ[K] K}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (giventalVectorSymplecticForm φ).Nondegenerate := by
  obtain ⟨b, bDual, hdual⟩ := exists_dualBasis_of_isSymmetricFrobeniusFunctional hφ
  exact giventalVectorSymplecticForm_nondegenerate_of_dualBasis hφ.apply_mul_comm b bDual hdual

end SymmetricFrobeniusField

/-! ### 4. Geometric witnesses: $X = \mathrm{pt}$ and $X = \mathbb{P}^1$ -/

section GeometricWitnesses

/-- The identity functional on $\mathbb{Q}$ ($K^0(\mathrm{pt}) \otimes \mathbb{Q}$) is a
symmetric Frobenius functional. -/
theorem isSymmetricFrobeniusFunctional_id_rat :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).IsSymmetricFrobeniusFunctional :=
  ⟨LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun a ha ↦ by simpa using ha 1, fun b hb ↦ by simpa using hb 1⟩,
    fun a b ↦ mul_comm a b⟩

/-- For $X = \mathrm{pt}$ ($K_0 = \mathbb{Q}$, $\varphi = \mathrm{id}$),
`giventalVectorSymplecticForm` recovers `giventalSymplecticForm ℚ` under
`TensorProduct.lid ℚ ℚ⸨X⸩`. -/
theorem giventalVectorSymplecticForm_id_rat_eq (x y : ℚ ⊗[ℚ] ℚ⸨X⸩) :
    giventalVectorSymplecticForm (LinearMap.id : ℚ →ₗ[ℚ] ℚ) x y =
      giventalSymplecticForm ℚ (TensorProduct.lid ℚ ℚ⸨X⸩ x) (TensorProduct.lid ℚ ℚ⸨X⸩ y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    induction y using TensorProduct.inductionOn with
    | tmul c g =>
      simp only [giventalVectorSymplecticForm_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
        map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Explicit pairing normalization for $X = \mathrm{pt}$:
$\Omega^{\mathrm{pt}}(1 \otimes 1, 1 \otimes (-X^{-1})) = 1$. -/
theorem giventalVectorSymplecticForm_id_rat_one_neg_inv_X :
    giventalVectorSymplecticForm (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ⸨X⸩)) ((1 : ℚ) ⊗ₜ[ℚ] (-single (-1 : ℤ) (1 : ℚ))) = 1 := by
  rw [giventalVectorSymplecticForm_tmul, LinearMap.id_apply, mul_one,
    giventalSymplecticForm_one_neg_inv_X, one_mul]

/-- The holomorphic Euler characteristic functional on $K^0(\mathbb{P}^1) \otimes \mathbb{Q}
\cong \mathbb{Q}[\varepsilon]/(\varepsilon^2)$ ($\varepsilon = 1 - \mathcal{O}(-1)$,
$\varepsilon^2 = 0$), sending $a + b\varepsilon \mapsto a + b$. -/
@[expose] def p1EulerChar : DualNumber ℚ →ₗ[ℚ] ℚ :=
  TrivSqZeroExt.fstHom ℚ ℚ ℚ + TrivSqZeroExt.sndHom ℚ ℚ

/-- Definitional evaluation of `p1EulerChar` on $x = a + b\varepsilon$. -/
@[simp, grind =] theorem p1EulerChar_apply (x : DualNumber ℚ) :
    p1EulerChar x = TrivSqZeroExt.fst x + TrivSqZeroExt.snd x := rfl

/-- `p1EulerChar` is a symmetric Frobenius functional on `DualNumber ℚ`, with Gram matrix
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ of determinant $-1$. -/
theorem isSymmetricFrobeniusFunctional_p1EulerChar :
    p1EulerChar.IsSymmetricFrobeniusFunctional := by
  refine ⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    fun a b ↦ by rw [mul_comm]⟩
  · have hε := ha ε; have h1 := ha 1
    simp only [p1EulerChar_apply, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, mul_zero, zero_add, mul_one] at hε h1
    exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_zero]; linarith)
      (by rw [TrivSqZeroExt.snd_zero]; linarith)
  · have hε := hb ε; have h1 := hb 1
    simp only [p1EulerChar_apply, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, zero_mul, one_mul, zero_add] at hε h1
    exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_zero]; linarith)
      (by rw [TrivSqZeroExt.snd_zero]; linarith)

/-- Standard $\mathbb{Q}$-basis $\{1, \varepsilon\}$ of $K^0(\mathbb{P}^1) \otimes \mathbb{Q}
\cong \mathbb{Q}[\varepsilon]$. -/
@[expose] noncomputable def p1Basis : Module.Basis (Fin 2) ℚ (DualNumber ℚ) :=
  Module.Basis.ofEquivFun
    { toFun x := ![TrivSqZeroExt.fst x, TrivSqZeroExt.snd x]
      invFun v := TrivSqZeroExt.inl (v 0) + TrivSqZeroExt.inr (v 1)
      left_inv x := TrivSqZeroExt.ext (by simp) (by simp)
      right_inv v := by ext i; fin_cases i <;> simp
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' r x := by ext i; fin_cases i <;> simp }

/-- Explicit value `p1Basis 0 = 1`. -/
@[simp, grind =] theorem p1Basis_zero : p1Basis 0 = (1 : DualNumber ℚ) := by
  ext <;> simp [p1Basis]

/-- Explicit value `p1Basis 1 = ε`. -/
@[simp, grind =] theorem p1Basis_one : p1Basis 1 = (ε : DualNumber ℚ) := by
  ext <;> simp [p1Basis]

/-- Poincaré-dual basis $\{\varepsilon, 1 - \varepsilon\}$ of $K^0(\mathbb{P}^1) \otimes \mathbb{Q}$
dual to $\{1, \varepsilon\}$ under `p1EulerChar`. -/
@[expose] def p1DualBasis : Fin 2 → DualNumber ℚ
  | 0 => ε
  | 1 => 1 - ε

/-- Exact duality relation $\chi(b_i \cdot b^{\vee}_j) = \delta_{ij}$ for $X = \mathbb{P}^1$. -/
theorem p1EulerChar_basis_mul_dualBasis (i j : Fin 2) :
    p1EulerChar (p1Basis i * p1DualBasis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [p1DualBasis, DualNumber.eps_mul_eps]

/-- For $X = \mathbb{P}^1$, the vector-valued Givental symplectic form is nondegenerate. -/
theorem giventalVectorSymplecticForm_p1_nondegenerate :
    (giventalVectorSymplecticForm p1EulerChar).Nondegenerate :=
  giventalVectorSymplecticForm_nondegenerate_of_dualBasis
    (fun a c ↦ by rw [mul_comm]) p1Basis p1DualBasis p1EulerChar_basis_mul_dualBasis

/-- For $X = \mathbb{P}^1$, the holomorphic loop space $\hat{\mathcal{K}}_+^{\mathbb{P}^1}$ is
exact Lagrangian. -/
theorem isLagrangian_p1_holomorphicLoopSubmodule :
    (giventalVectorSymplecticForm p1EulerChar).IsLagrangian
      (holomorphicLoopSubmodule ℚ (DualNumber ℚ)) :=
  isLagrangian_holomorphicLoopSubmodule_of_dualBasis
    (fun a c ↦ by rw [mul_comm]) p1Basis p1DualBasis p1EulerChar_basis_mul_dualBasis

/-- For $X = \mathbb{P}^1$, the polar loop space $\hat{\mathcal{K}}_-^{\mathbb{P}^1}$ is exact
Lagrangian. -/
theorem isLagrangian_p1_polarLoopSubmodule :
    (giventalVectorSymplecticForm p1EulerChar).IsLagrangian
      (polarLoopSubmodule ℚ (DualNumber ℚ)) :=
  isLagrangian_polarLoopSubmodule_of_dualBasis
    (fun a c ↦ by rw [mul_comm]) p1Basis p1DualBasis p1EulerChar_basis_mul_dualBasis

/-- Positive and negative pairing witnesses for $X = \mathbb{P}^1$:
$\Omega^{\mathbb{P}^1}(1 \otimes 1, \varepsilon \otimes (-X^{-1})) = 1 \neq 0$, while
$\Omega^{\mathbb{P}^1}(\varepsilon \otimes 1, \varepsilon \otimes (-X^{-1})) = 0$ and
$\Omega^{\mathbb{P}^1}(1 \otimes 1, (1 - \varepsilon) \otimes (-X^{-1})) = 0$. -/
private theorem giventalVectorSymplecticForm_p1_witness :
    giventalVectorSymplecticForm p1EulerChar
        ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : ℚ⸨X⸩)) (ε ⊗ₜ[ℚ] (-single (-1 : ℤ) (1 : ℚ))) = 1 ∧
      giventalVectorSymplecticForm p1EulerChar
        ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : ℚ⸨X⸩)) (ε ⊗ₜ[ℚ] (-single (-1 : ℤ) (1 : ℚ))) ≠ 0 ∧
      giventalVectorSymplecticForm p1EulerChar
        ((ε : DualNumber ℚ) ⊗ₜ[ℚ] (1 : ℚ⸨X⸩)) (ε ⊗ₜ[ℚ] (-single (-1 : ℤ) (1 : ℚ))) = 0 ∧
      giventalVectorSymplecticForm p1EulerChar
        ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : ℚ⸨X⸩))
          ((1 - ε : DualNumber ℚ) ⊗ₜ[ℚ] (-single (-1 : ℤ) (1 : ℚ))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [giventalVectorSymplecticForm_tmul, DualNumber.eps_mul_eps]

end GeometricWitnesses
end PaperLib.AlgebraicGeometry
