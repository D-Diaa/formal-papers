module

public import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackLaurent
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackSymmetrize
public import PaperLib.Combinatorics.SymmetricFunction.Jack.ThomaBase

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Nonsymmetric Cauchy Kernel and Cherednik Symmetry

This module constructs Sahi's nonsymmetric reproducing kernel
$$\Omega_\theta^{(N)}(x; y) = \prod_{a=0}^{N-1} (1 - x_a y_a t)^{-1}
  \prod_{a, b = 0}^{N-1} (1 - x_a y_b t)^{-\theta}$$
as a formal power series over bivariate polynomials `TauCeti.BivPoly N`, proves its degree-$n$
power-sum expansion `TauCeti.coeff_kernelPi_eq_psum`, and proves Cherednik symmetry
$\xi_i^{(x)} \Omega_\theta^{(N)} = \xi_i^{(y)} \Omega_\theta^{(N)}$
(`TauCeti.cherednikOp_omegaKernel_swapXY`).

## Main declarations

- `TauCeti.negBinomSeries`: formal power series $(1 - u t)^{-\alpha}$.
- `TauCeti.BivPoly`, `TauCeti.varX`, `TauCeti.varY`, `TauCeti.swapXYHom`: bivariate polynomial
  ring $\mathbb{R}[y_0, \dots, y_{N-1}][x_0, \dots, x_{N-1}]$ and the $(x \leftrightarrow y)$ swap.
- `TauCeti.kernelK`, `TauCeti.kernelPi`, `TauCeti.omegaKernel`: the nonsymmetric and symmetric
  Jack Cauchy kernels.
- `TauCeti.coeff_kernelPi_eq_psum`: degree-$n$ power-sum expansion of $\Pi_\theta^{(N)}$.
- `TauCeti.cherednikOp_omegaKernel_swapXY`: $\xi_i^{(x)} \Omega_\theta^{(N)} =
  \xi_i^{(y)} \Omega_\theta^{(N)}$.
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial

/-! ### 1. Negative Binomial Power Series -/

section NegBinom

/-- The formal negative binomial power series
$(1 - u t)^{-\alpha} = \sum_{m \ge 0} \frac{(\alpha)_m}{m!} u^m t^m$
over an $\mathbb{R}$-algebra. -/
noncomputable def negBinomSeries {A : Type*} [CommRing A] [Algebra ℝ A]
    (α : ℝ) (u : A) : PowerSeries A :=
  PowerSeries.mk fun m ↦
    ((Polynomial.eval α (ascPochhammer ℝ m)) / (m.factorial : ℝ)) • u ^ m

/-- Coefficient extraction for `negBinomSeries`. -/
@[simp, grind =]
theorem coeff_negBinomSeries {A : Type*} [CommRing A] [Algebra ℝ A]
    (α : ℝ) (u : A) (m : ℕ) :
    PowerSeries.coeff m (negBinomSeries α u) =
      ((Polynomial.eval α (ascPochhammer ℝ m)) / (m.factorial : ℝ)) • u ^ m :=
  PowerSeries.coeff_mk m _

/-- Evaluating `negBinomSeries` at $u = 0$ yields $1$. -/
@[simp, grind =]
theorem negBinomSeries_zero_arg {A : Type*} [CommRing A] [Algebra ℝ A] (α : ℝ) :
    negBinomSeries α (0 : A) = 1 := by
  ext m; rw [coeff_negBinomSeries]
  cases m with
  | zero => simp
  | succ m => simp [zero_pow (Nat.succ_ne_zero m)]

private lemma negBinomSeries_zero_exp {A : Type*} [CommRing A] [Algebra ℝ A] (u : A) :
    negBinomSeries (0 : ℝ) u = 1 := by
  ext m; rw [coeff_negBinomSeries]
  cases m with
  | zero => simp
  | succ m =>
    have h0 : Polynomial.eval (0 : ℝ) (ascPochhammer ℝ (m + 1)) = 0 := by
      rw [ascPochhammer_succ_left]; simp
    simp [h0]

/-- At exponent $\alpha = 1$, `negBinomSeries 1 u` is the geometric series $\sum_m u^m t^m$. -/
theorem negBinomSeries_one_coeff {A : Type*} [CommRing A] [Algebra ℝ A] (u : A) (m : ℕ) :
    PowerSeries.coeff m (negBinomSeries (1 : ℝ) u) = u ^ m := by
  rw [coeff_negBinomSeries]
  have h1 : Polynomial.eval (1 : ℝ) (ascPochhammer ℝ m) = (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  rw [h1, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]

private lemma negBinomSeries_one_mul_sub {A : Type*} [CommRing A] [Algebra ℝ A] (u : A) :
    (1 - PowerSeries.C u * PowerSeries.X) * negBinomSeries (1 : ℝ) u = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases m with
  | zero => rw [negBinomSeries_one_coeff]; simp
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), negBinomSeries_one_coeff,
      PowerSeries.coeff_succ_X_mul, negBinomSeries_one_coeff, pow_succ', sub_self]

private lemma negBinomSeries_add_one {A : Type*} [CommRing A] [Algebra ℝ A] (α : ℝ) (u : A) :
    (1 - PowerSeries.C u * PowerSeries.X) * negBinomSeries (α + 1) u = negBinomSeries α u := by
  ext m
  cases m with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero, coeff_negBinomSeries, coeff_negBinomSeries]
    simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_negBinomSeries, coeff_negBinomSeries, coeff_negBinomSeries,
      show u * (((Polynomial.eval (α + 1) (ascPochhammer ℝ m)) / (m.factorial : ℝ)) • u ^ m) =
        ((Polynomial.eval (α + 1) (ascPochhammer ℝ m)) / (m.factorial : ℝ)) • u ^ (m + 1) by
        rw [Algebra.mul_smul_comm, pow_succ'], ← sub_smul]
    congr 1
    have hshift : ∀ k : ℕ, α * Polynomial.eval (α + 1) (ascPochhammer ℝ k) =
        Polynomial.eval α (ascPochhammer ℝ (k + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_natCast, ← mul_assoc, ih]
        push_cast; ring
    have hpoch : Polynomial.eval (α + 1) (ascPochhammer ℝ (m + 1)) =
        (α + 1 + m) * Polynomial.eval (α + 1) (ascPochhammer ℝ m) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]; ring
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hpoch, hfac, ← hshift m]
    field_simp [hm1, hmf]
    ring

private lemma negBinomSeries_natCast {A : Type*} [CommRing A] [Algebra ℝ A] (m : ℕ) (u : A) :
    negBinomSeries (m : ℝ) u = (negBinomSeries (1 : ℝ) u) ^ m := by
  induction m with
  | zero => simp [negBinomSeries_zero_exp]
  | succ m ih =>
    have hu : IsUnit (1 - PowerSeries.C u * PowerSeries.X) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    refine hu.mul_left_cancel ?_
    rw [Nat.cast_add, Nat.cast_one, negBinomSeries_add_one, ih, pow_succ', ← mul_assoc,
      negBinomSeries_one_mul_sub, one_mul]

/-- Mapping an $\mathbb{R}$-algebra homomorphism across `negBinomSeries`. -/
@[simp, grind =]
theorem map_negBinomSeries {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (α : ℝ) (u : A) :
    PowerSeries.map (φ : A →+* B) (negBinomSeries α u) = negBinomSeries α (φ u) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_negBinomSeries, coeff_negBinomSeries]
  exact (map_smul φ _ _).trans (by rw [map_pow])

/-- Coefficientwise action of an $\mathbb{R}$-linear map on formal power series. -/
noncomputable def mapSeriesLinear {A B : Type*} [Semiring A] [Semiring B]
    [Module ℝ A] [Module ℝ B] (L : A →ₗ[ℝ] B) : PowerSeries A →ₗ[ℝ] PowerSeries B where
  toFun f := PowerSeries.mk fun m ↦ L (PowerSeries.coeff m f)
  map_add' f g := by ext m; simp
  map_smul' c f := by ext m; simp

/-- Coefficientwise formula for `mapSeriesLinear`. -/
@[simp, grind =]
theorem coeff_mapSeriesLinear {A B : Type*} [Semiring A] [Semiring B]
    [Module ℝ A] [Module ℝ B] (L : A →ₗ[ℝ] B) (f : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff m (mapSeriesLinear L f) = L (PowerSeries.coeff m f) :=
  PowerSeries.coeff_mk m (fun m ↦ L (PowerSeries.coeff m f))

private lemma mapSeriesLinear_derivation_mul {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : A →ₗ[ℝ] A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (f g : PowerSeries A) :
    mapSeriesLinear D (f * g) = mapSeriesLinear D f * g + f * mapSeriesLinear D g := by
  ext m
  simp only [coeff_mapSeriesLinear, map_add, PowerSeries.coeff_mul, map_sum, hD,
    Finset.sum_add_distrib]

private lemma mapSeriesLinear_derivation_prod {A ι : Type*} [DecidableEq ι] [CommRing A]
    [Algebra ℝ A] (D : A →ₗ[ℝ] A) (hD1 : D 1 = 0) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (s : Finset ι) (f : ι → PowerSeries A) :
    mapSeriesLinear D (∏ j ∈ s, f j) =
      ∑ j ∈ s, mapSeriesLinear D (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty =>
    ext m; rw [Finset.prod_empty, Finset.sum_empty, coeff_mapSeriesLinear, map_zero]
    cases m with
    | zero => simpa using hD1
    | succ m => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mapSeriesLinear_derivation_mul D hD, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha]), mul_left_comm]

private lemma mapSeriesLinear_derivation_negBinomSeries {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : A →ₗ[ℝ] A) (hD1 : D 1 = 0) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (α : ℝ) (u : A) :
    (1 - PowerSeries.C u * PowerSeries.X) * mapSeriesLinear D (negBinomSeries α u) =
      PowerSeries.C (α • D u) * PowerSeries.X * negBinomSeries α u := by
  have hDpow : ∀ k : ℕ, D (u ^ k) = (k : ℝ) • (u ^ (k - 1) * D u) := by
    intro k
    induction k with
    | zero => simp [hD1]
    | succ k ih =>
      rw [pow_succ, hD, ih]
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, Algebra.smul_mul_assoc,
          mul_right_comm (u ^ k) (D u) u]
        push_cast; simp only [add_smul, one_smul]
  ext m
  cases m with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero, coeff_mapSeriesLinear, coeff_negBinomSeries, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
    simp [hD1]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_mapSeriesLinear, coeff_mapSeriesLinear, coeff_negBinomSeries, coeff_negBinomSeries,
      map_smul, map_smul, hDpow (m + 1), hDpow m, Nat.add_sub_cancel, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_negBinomSeries]
    have hrhs : α • D u * (((Polynomial.eval α (ascPochhammer ℝ m)) / (m.factorial : ℝ)) • u ^ m) =
        (α * ((Polynomial.eval α (ascPochhammer ℝ m)) / (m.factorial : ℝ))) • (u ^ m * D u) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (D u) (u ^ m)]
    rw [hrhs]
    have hpoch : Polynomial.eval α (ascPochhammer ℝ (m + 1)) =
        (α + m) * Polynomial.eval α (ascPochhammer ℝ m) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]; ring
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, smul_zero, mul_zero, sub_zero, zero_add,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul, ascPochhammer_zero,
        Polynomial.eval_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one]
      simp
    | succ m =>
      rw [Nat.add_sub_cancel, smul_smul, smul_smul, Algebra.mul_smul_comm,
        ← mul_assoc u (u ^ m) (D u), ← pow_succ', ← sub_smul]
      congr 1
      rw [hpoch, hfac]
      field_simp [hm1, hmf]
      push_cast; ring

private lemma coeff_prod_negBinomSeries_one_eq_hsymm {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℝ A] (w : ι → A) (n : ℕ) :
    PowerSeries.coeff n (∏ i : ι, negBinomSeries (1 : ℝ) (w i)) =
      MvPolynomial.aeval w (hsymm ι ℝ n) := by
  have h1 := congrArg (PowerSeries.map (MvPolynomial.aeval (R := ℝ) w).toRingHom)
    (mk_hsymm_eq_prod_mk_pow (σ := ι) ℝ)
  have h2 := congrArg (PowerSeries.coeff n) h1
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_prod,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ext m
  rw [negBinomSeries_one_coeff]
  simp

end NegBinom

/-! ### 2. Bivariate Polynomial Ring, Cauchy Kernel, and Cherednik Symmetry -/

section BivKernel

/-- Bivariate polynomials $\mathbb{R}[y_0, \dots, y_{N-1}][x_0, \dots, x_{N-1}]$. -/
abbrev BivPoly (N : ℕ) := MvPolynomial (Fin N) (MvPolynomial (Fin N) ℝ)

/-- The $i$-th $x$-variable $x_i \in \mathrm{BivPoly}\, N$. -/
noncomputable def varX {N : ℕ} (i : Fin N) : BivPoly N := MvPolynomial.X i

/-- Definitional expansion of `varX`. -/
theorem varX_def {N : ℕ} (i : Fin N) : varX i = MvPolynomial.X i := by unfold varX; rfl

/-- The $j$-th $y$-variable $y_j \in \mathrm{BivPoly}\, N$. -/
noncomputable def varY {N : ℕ} (j : Fin N) : BivPoly N := MvPolynomial.C (MvPolynomial.X j)

/-- Definitional expansion of `varY`. -/
theorem varY_def {N : ℕ} (j : Fin N) : varY j = MvPolynomial.C (MvPolynomial.X j) := by
  unfold varY; rfl

/-- Scalar multiplication by $r \in \mathbb{R}$ on `BivPoly N` expressed via double `C`. -/
theorem bivSmul_eq {N : ℕ} (r : ℝ) (f : BivPoly N) :
    r • f = MvPolynomial.C (MvPolynomial.C r) * f := by
  rw [Algebra.smul_def]; rfl

/-- The $\mathbb{R}$-algebra involution on `BivPoly N` exchanging $x_i \leftrightarrow y_i$. -/
noncomputable def swapXYHom (N : ℕ) : BivPoly N →ₐ[ℝ] BivPoly N :=
  AlgHom.mk' (MvPolynomial.eval₂Hom
    (MvPolynomial.aeval (R := ℝ) (varX (N := N))).toRingHom
    (varY (N := N))) fun r f ↦ by
      rw [bivSmul_eq, bivSmul_eq, map_mul]
      congr 1
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (MvPolynomial.C r)) = _
      rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C]; rfl

/-- `swapXYHom` sends $x_i$ to $y_i$. -/
@[simp, grind =]
theorem swapXYHom_varX {N : ℕ} (i : Fin N) : swapXYHom N (varX i) = varY i := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = varY i
  rw [MvPolynomial.eval₂Hom_X']

/-- `swapXYHom` sends $y_j$ to $x_j$. -/
@[simp, grind =]
theorem swapXYHom_varY {N : ℕ} (j : Fin N) : swapXYHom N (varY j) = varX j := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (MvPolynomial.X j)) = varX j
  rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]

private lemma swapXYHom_C_C {N : ℕ} (r : ℝ) :
    swapXYHom N (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.C (MvPolynomial.C r) := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (MvPolynomial.C r)) = _
  rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_C]; rfl

private lemma swapXYHom_mapC {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    swapXYHom N (MvPolynomial.map MvPolynomial.C p) = MvPolynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.map_C]; exact swapXYHom_C_C r
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, MvPolynomial.map_X, map_mul, ha, ← varX_def, swapXYHom_varX, varY_def, map_mul]

private lemma swapXYHom_C {N : ℕ} (q : MvPolynomial (Fin N) ℝ) :
    swapXYHom N (MvPolynomial.C q) = MvPolynomial.map MvPolynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.map_C]; exact swapXYHom_C_C r
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, map_mul, ha, ← varY_def, swapXYHom_varY, varX_def, map_mul, MvPolynomial.map_X]

/-- `swapXYHom` swaps the two factors of $p(x) q(y)$. -/
theorem swapXYHom_mapC_mul_C {N : ℕ} (p q : MvPolynomial (Fin N) ℝ) :
    swapXYHom N (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) =
      MvPolynomial.map MvPolynomial.C q * MvPolynomial.C p := by
  rw [map_mul, swapXYHom_mapC, swapXYHom_C, mul_comm]

/-- `swapXYHom` is an involution. -/
@[simp, grind =]
theorem swapXYHom_comp_self {N : ℕ} (f : BivPoly N) :
    swapXYHom N (swapXYHom N f) = f := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [swapXYHom_C, swapXYHom_mapC]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a k ha => rw [map_mul, map_mul, ha, ← varX_def, swapXYHom_varX, swapXYHom_varY]

/-- The diagonal factor $K^{(N)}(x; y) = \prod_{a=0}^{N-1} (1 - x_a y_a t)^{-1}$. -/
noncomputable def kernelK (N : ℕ) : PowerSeries (BivPoly N) :=
  ∏ a : Fin N, negBinomSeries (1 : ℝ) (varX a * varY a)

/-- Definitional expansion of `kernelK`. -/
theorem kernelK_def (N : ℕ) :
    kernelK N = ∏ a : Fin N, negBinomSeries (1 : ℝ) (varX a * varY a) := by
  unfold kernelK; rfl

/-- The symmetric Jack Cauchy kernel
$\Pi_\theta^{(N)}(x; y) = \prod_{a, b = 0}^{N-1} (1 - x_a y_b t)^{-\theta}$. -/
noncomputable def kernelPi (N : ℕ) (θ : ℝ) : PowerSeries (BivPoly N) :=
  ∏ p : Fin N × Fin N, negBinomSeries θ (varX p.1 * varY p.2)

/-- Definitional expansion of `kernelPi`. -/
theorem kernelPi_def (N : ℕ) (θ : ℝ) :
    kernelPi N θ = ∏ p : Fin N × Fin N, negBinomSeries θ (varX p.1 * varY p.2) := by
  unfold kernelPi; rfl

/-- Sahi's nonsymmetric reproducing kernel
$\Omega_\theta^{(N)}(x; y) = K^{(N)}(x; y) \Pi_\theta^{(N)}(x; y)$. -/
noncomputable def omegaKernel (N : ℕ) (θ : ℝ) : PowerSeries (BivPoly N) :=
  kernelK N * kernelPi N θ

/-- Definitional expansion of `omegaKernel`. -/
theorem omegaKernel_def (N : ℕ) (θ : ℝ) :
    omegaKernel N θ = kernelK N * kernelPi N θ := by
  unfold omegaKernel; rfl

/-- `kernelK` is symmetric under $(x \leftrightarrow y)$. -/
@[simp, grind =]
theorem swapXY_kernelK (N : ℕ) :
    PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (kernelK N) = kernelK N := by
  rw [kernelK, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_negBinomSeries, map_mul, swapXYHom_varX, swapXYHom_varY, mul_comm]

/-- `kernelPi` is symmetric under $(x \leftrightarrow y)$. -/
@[simp, grind =]
theorem swapXY_kernelPi (N : ℕ) (θ : ℝ) :
    PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (kernelPi N θ) = kernelPi N θ := by
  rw [kernelPi, map_prod]
  refine Finset.prod_bij (fun p _ ↦ p.swap) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q _ ↦ ⟨q.swap, mem_univ _, Prod.swap_swap q⟩)
    fun p _ ↦ ?_
  rw [map_negBinomSeries, map_mul, swapXYHom_varX, swapXYHom_varY, mul_comm]; rfl

/-- `omegaKernel` is symmetric under $(x \leftrightarrow y)$. -/
@[simp, grind =]
theorem swapXY_omegaKernel (N : ℕ) (θ : ℝ) :
    PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (omegaKernel N θ) =
      omegaKernel N θ := by
  rw [omegaKernel, map_mul, swapXY_kernelK, swapXY_kernelPi]

/-- Power-sum expansion of `kernelPi N θ` in degree `n` for all `θ : ℝ`. -/
theorem coeff_kernelPi_eq_psum {N : ℕ} (θ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (kernelPi N θ) =
      ∑ μ : n.Partition,
        ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) •
          (MvPolynomial.map MvPolynomial.C (psumPart (Fin N) ℝ μ) *
            MvPolynomial.C (psumPart (Fin N) ℝ μ)) := by
  have hnat : ∀ m : ℕ,
      PowerSeries.coeff n (kernelPi N (m : ℝ)) =
        ∑ μ : n.Partition,
          ((zPart μ : ℝ)⁻¹ * (m : ℝ) ^ μ.parts.card) •
            (MvPolynomial.map MvPolynomial.C (psumPart (Fin N) ℝ μ) *
              MvPolynomial.C (psumPart (Fin N) ℝ μ)) := by
    intro m
    have hprod : kernelPi N (m : ℝ) =
        ∏ q : (Fin N × Fin m) × Fin N, negBinomSeries (1 : ℝ) (varX q.1.1 * varY q.2) := by
      rw [kernelPi]
      simp_rw [negBinomSeries_natCast]
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp [Finset.prod_const, Fintype.card_fin]
    rw [hprod, coeff_prod_negBinomSeries_one_eq_hsymm]
    have hdc := sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart
      (R := ℝ) (S := BivPoly N)
      (u := fun p : Fin N × Fin m ↦ varX p.1) (v := fun b : Fin N ↦ varY b) n
    rw [← hdc]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hu_psum : ∀ k : ℕ, MvPolynomial.aeval (fun p : Fin N × Fin m ↦ varX p.1)
        (psum (Fin N × Fin m) ℝ k) =
        (m : ℝ) • MvPolynomial.map MvPolynomial.C (psum (Fin N) ℝ k) := fun k ↦ by
      simp only [psum, map_sum, map_pow, aeval_X, varX, Fintype.sum_prod_type,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        Finset.smul_sum, MvPolynomial.map_X]
    have hu_part : MvPolynomial.aeval (fun p : Fin N × Fin m ↦ varX p.1)
        (psumPart (Fin N × Fin m) ℝ μ) =
        (m : ℝ) ^ μ.parts.card • MvPolynomial.map MvPolynomial.C (psumPart (Fin N) ℝ μ) := by
      simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def]
      have hmap : Multiset.map (fun k ↦ MvPolynomial.aeval (fun p : Fin N × Fin m ↦ varX p.1)
            (psum (Fin N × Fin m) ℝ k)) μ.parts =
          Multiset.map (fun k ↦ (m : ℝ) • MvPolynomial.map MvPolynomial.C (psum (Fin N) ℝ k))
            μ.parts :=
        Multiset.map_congr rfl fun k _ ↦ hu_psum k
      rw [hmap]
      have hps : ∀ s : Multiset ℕ,
          (s.map fun k ↦ (m : ℝ) • MvPolynomial.map
              (MvPolynomial.C : ℝ →+* MvPolynomial (Fin N) ℝ) (psum (Fin N) ℝ k)).prod =
            (m : ℝ) ^ s.card • (s.map fun k ↦ MvPolynomial.map
              (MvPolynomial.C : ℝ →+* MvPolynomial (Fin N) ℝ) (psum (Fin N) ℝ k)).prod := fun s ↦ by
        induction s using Multiset.induction with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, pow_succ',
            smul_mul_smul_comm, Multiset.map_cons, Multiset.prod_cons]
      exact hps μ.parts
    have hv_part : MvPolynomial.aeval (fun b : Fin N ↦ varY b) (psumPart (Fin N) ℝ μ) =
        MvPolynomial.C (psumPart (Fin N) ℝ μ) := by
      have h : MvPolynomial.aeval (fun b : Fin N ↦ varY b) =
          (AlgHom.mk' (MvPolynomial.C : MvPolynomial (Fin N) ℝ →+* BivPoly N) fun r f ↦ by
            rw [bivSmul_eq, smul_eq_C_mul, map_mul]) :=
        MvPolynomial.algHom_ext fun b ↦ by simp [varY]
      rw [h]; rfl
    rw [hu_part, hv_part, Algebra.smul_mul_assoc, smul_smul]
    congr 1
    simp [map_inv₀, map_natCast]
  refine MvPolynomial.ext _ _ fun α ↦ MvPolynomial.ext _ _ fun β ↦ ?_
  let liftCoeff (k : ℕ) : Polynomial ℝ := (k.factorial : ℝ)⁻¹ • ascPochhammer ℝ k
  have hprod_coeff : ∀ (t : ℝ) (s : Finset (Fin N × Fin N)) (k : ℕ),
      PowerSeries.coeff k (∏ p ∈ s, negBinomSeries t (varX p.1 * varY p.2)) =
        ∑ f ∈ s.finsuppAntidiag k,
          (∏ p ∈ s, Polynomial.eval t (liftCoeff (f p))) •
            ∏ p ∈ s, (varX p.1 * varY p.2) ^ f p := by
    intro t s
    induction s using Finset.induction_on with
    | empty =>
      intro k; rw [Finset.prod_empty, Finset.finsuppAntidiag_empty]
      cases k <;> simp
    | insert a s ha ih =>
      intro k
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Finset.finsuppAntidiag_insert ha,
        Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [coeff_negBinomSeries, ih q.2, Finset.sum_map]
        change _ = ∑ x ∈ (s.finsuppAntidiag q.2).attach,
          (∏ p ∈ insert a s, Polynomial.eval t (liftCoeff ((x.1.update a q.1) p))) •
            ∏ p ∈ insert a s, (varX p.1 * varY p.2) ^ (x.1.update a q.1) p
        rw [Finset.sum_attach (s.finsuppAntidiag q.2)
          (fun f : Fin N × Fin N →₀ ℕ ↦
            (∏ p ∈ insert a s, Polynomial.eval t (liftCoeff ((f.update a q.1) p))) •
              ∏ p ∈ insert a s, (varX p.1 * varY p.2) ^ (f.update a q.1) p),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [smul_mul_smul_comm, Finset.prod_insert ha, Finset.prod_insert ha,
          Finsupp.coe_update, Function.update_self]
        congr 1
        · simp only [liftCoeff, Polynomial.eval_smul, smul_eq_mul, div_eq_inv_mul]
          congr 1
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
          rw [Function.update_of_ne hpa]
        · congr 1
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
          rw [Function.update_of_ne hpa]
      · intro q₁ hq₁ q₂ hq₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro d hd1 hd2
        rw [Finset.mem_map] at hd1 hd2
        obtain ⟨⟨f₁, hf₁⟩, _, rfl⟩ := hd1
        obtain ⟨⟨f₂, hf₂⟩, _, heq⟩ := hd2
        have hq1 : q₁.1 = q₂.1 := by
          have h : (f₂.update a q₂.1) a = (f₁.update a q₁.1) a :=
            congrArg (fun g : Fin N × Fin N →₀ ℕ ↦ g a) heq
          simpa [Finsupp.coe_update] using h.symm
        have hq2 : q₁.2 = q₂.2 := by
          have h1 := Finset.mem_antidiagonal.mp hq₁
          have h2 := Finset.mem_antidiagonal.mp hq₂
          omega
        exact hne (Prod.ext hq1 hq2)
  let P : Polynomial ℝ := ∑ f ∈ (univ : Finset (Fin N × Fin N)).finsuppAntidiag n,
    (∏ p : Fin N × Fin N, liftCoeff (f p)) *
      Polynomial.C (((∏ p : Fin N × Fin N, (varX p.1 * varY p.2) ^ f p).coeff α).coeff β)
  let Q : Polynomial ℝ := ∑ μ : n.Partition,
    Polynomial.C ((zPart μ : ℝ)⁻¹ *
      (((MvPolynomial.map MvPolynomial.C (psumPart (Fin N) ℝ μ) *
        MvPolynomial.C (psumPart (Fin N) ℝ μ)).coeff α).coeff β)) *
      Polynomial.X ^ μ.parts.card
  have hP : ∀ t : ℝ, P.eval t = ((PowerSeries.coeff n (kernelPi N t)).coeff α).coeff β := fun t ↦ by
    rw [kernelPi, hprod_coeff t univ n, coeff_sum, coeff_sum]
    change (Polynomial.evalRingHom t) P = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C, bivSmul_eq,
      coeff_C_mul, coeff_C_mul]
  have hQ : ∀ t : ℝ, Q.eval t =
      ((∑ μ : n.Partition, ((zPart μ : ℝ)⁻¹ * t ^ μ.parts.card) •
        (MvPolynomial.map MvPolynomial.C (psumPart (Fin N) ℝ μ) *
          MvPolynomial.C (psumPart (Fin N) ℝ μ))).coeff α).coeff β := fun t ↦ by
    rw [coeff_sum, coeff_sum]
    change (Polynomial.evalRingHom t) Q = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [bivSmul_eq, coeff_C_mul, coeff_C_mul, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ?_
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, hP, hQ, hnat m]
  have hev := congrArg (fun R : Polynomial ℝ ↦ R.eval θ) hPQ
  rwa [hP, hQ] at hev

/-- Cherednik symmetry of the nonsymmetric Cauchy kernel:
$\xi_i^{(x)} \Omega_\theta^{(N)}(x; y) = \xi_i^{(y)} \Omega_\theta^{(N)}(x; y)$. -/
theorem cherednikOp_omegaKernel_swapXY {N : ℕ} (θ : ℝ) (i : Fin N) :
    mapSeriesLinear ((cherednikOp (R := MvPolynomial (Fin N) ℝ) N
      (MvPolynomial.C θ) i).restrictScalars ℝ) (omegaKernel N θ) =
    PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N)
      (mapSeriesLinear ((cherednikOp (R := MvPolynomial (Fin N) ℝ) N
        (MvPolynomial.C θ) i).restrictScalars ℝ) (omegaKernel N θ)) := by
  let lin (a b : Fin N) : PowerSeries (BivPoly N) :=
    1 - PowerSeries.C (varX a * varY b) * PowerSeries.X
  have linUnit (a b : Fin N) : IsUnit (lin a b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [lin]
  let Di : BivPoly N →ₗ[ℝ] BivPoly N :=
    { toFun := fun f ↦ varX i * MvPolynomial.pderiv i f
      map_add' := fun f g ↦ by simp [mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, bivSmul_eq, bivSmul_eq, MvPolynomial.pderiv_C_mul]; ring }
  have hDi1 : Di 1 = 0 := by simp [Di]
  have hDi_mul : ∀ a b : BivPoly N, Di (a * b) = Di a * b + a * Di b := fun a b ↦ by
    simp only [Di, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul]; ring
  have hDi_varX_varY : ∀ a b : Fin N, Di (varX a * varY b) =
      if a = i then varX i * varY b else 0 := fun a b ↦ by
    simp only [Di, LinearMap.coe_mk, AddHom.coe_mk, varX, varY]
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, zero_add, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · simp
  have hDi_K : lin i i * mapSeriesLinear Di (kernelK N) =
      PowerSeries.C (varX i * varY i) * PowerSeries.X * kernelK N := by
    rw [kernelK, mapSeriesLinear_derivation_prod Di hDi1 hDi_mul]
    have hsingle : ∀ a : Fin N, a ≠ i →
        mapSeriesLinear Di (negBinomSeries (1 : ℝ) (varX a * varY a)) = 0 := fun a ha ↦ by
      refine (linUnit a a).mul_left_cancel ?_
      rw [mapSeriesLinear_derivation_negBinomSeries Di hDi1 hDi_mul, hDi_varX_varY, ite_eq_right ha]
      simp
    rw [Finset.sum_eq_single i (fun a _ ha ↦ by rw [hsingle a ha, zero_mul])
      (fun h ↦ absurd (mem_univ i) h), ← mul_assoc,
      mapSeriesLinear_derivation_negBinomSeries Di hDi1 hDi_mul, hDi_varX_varY, ite_eq_left rfl,
      one_smul, mul_assoc,
      Finset.mul_prod_erase univ (fun a ↦ negBinomSeries (1 : ℝ) (varX a * varY a)) (mem_univ i)]
  have hDi_Pi : (∏ b : Fin N, lin i b) * mapSeriesLinear Di (kernelPi N θ) =
      (∑ b : Fin N, (PowerSeries.C (θ • (varX i * varY b)) * PowerSeries.X) *
        ∏ c ∈ univ.erase b, lin i c) * kernelPi N θ := by
    rw [kernelPi, mapSeriesLinear_derivation_prod Di hDi1 hDi_mul]
    have hzero_other : ∀ p : Fin N × Fin N, p.1 ≠ i →
        mapSeriesLinear Di (negBinomSeries θ (varX p.1 * varY p.2)) = 0 := fun p hp ↦ by
      refine (linUnit p.1 p.2).mul_left_cancel ?_
      rw [mapSeriesLinear_derivation_negBinomSeries Di hDi1 hDi_mul, hDi_varX_varY, ite_eq_right hp]
      simp
    rw [Finset.mul_sum, Finset.sum_mul]
    have hsum_eq : ∑ p : Fin N × Fin N,
          (∏ b : Fin N, lin i b) *
            (mapSeriesLinear Di (negBinomSeries θ (varX p.1 * varY p.2)) *
              ∏ q ∈ univ.erase p, negBinomSeries θ (varX q.1 * varY q.2)) =
        ∑ b : Fin N,
          (∏ c : Fin N, lin i c) *
            (mapSeriesLinear Di (negBinomSeries θ (varX i * varY b)) *
              ∏ q ∈ univ.erase (i, b), negBinomSeries θ (varX q.1 * varY q.2)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by rw [hzero_other (a, b) ha, zero_mul, mul_zero]
      · intro h; exact absurd (mem_univ i) h
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_prod_erase univ (fun c ↦ lin i c) (mem_univ b)]
    have hfb : lin i b * mapSeriesLinear Di (negBinomSeries θ (varX i * varY b)) =
        PowerSeries.C (θ • (varX i * varY b)) * PowerSeries.X *
          negBinomSeries θ (varX i * varY b) := by
      rw [mapSeriesLinear_derivation_negBinomSeries Di hDi1 hDi_mul, hDi_varX_varY, ite_eq_left rfl]
    calc (lin i b * ∏ c ∈ univ.erase b, lin i c) *
          (mapSeriesLinear Di (negBinomSeries θ (varX i * varY b)) *
            ∏ q ∈ univ.erase (i, b), negBinomSeries θ (varX q.1 * varY q.2))
        = (∏ c ∈ univ.erase b, lin i c) *
            (lin i b * mapSeriesLinear Di (negBinomSeries θ (varX i * varY b))) *
            ∏ q ∈ univ.erase (i, b), negBinomSeries θ (varX q.1 * varY q.2) := by ring
      _ = (∏ c ∈ univ.erase b, lin i c) *
            (PowerSeries.C (θ • (varX i * varY b)) * PowerSeries.X *
              negBinomSeries θ (varX i * varY b)) *
            ∏ q ∈ univ.erase (i, b), negBinomSeries θ (varX q.1 * varY q.2) := by rw [hfb]
      _ = (PowerSeries.C (θ • (varX i * varY b)) * PowerSeries.X *
            ∏ c ∈ univ.erase b, lin i c) *
            (negBinomSeries θ (varX i * varY b) *
              ∏ q ∈ univ.erase (i, b), negBinomSeries θ (varX q.1 * varY q.2)) := by ring
      _ = _ := by
            rw [Finset.mul_prod_erase univ
              (fun p : Fin N × Fin N ↦ negBinomSeries θ (varX p.1 * varY p.2)) (mem_univ (i, b))]
  have hPi_swap : ∀ j : Fin N,
      PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom) (kernelPi N θ) =
        kernelPi N θ := fun j ↦ by
    rw [kernelPi, map_prod]
    refine Finset.prod_bij (fun p _ ↦ (Equiv.swap i j p.1, p.2)) (fun _ _ ↦ mem_univ _)
      (fun a _ b _ h ↦ by
        cases a; cases b; simp only [Prod.mk.injEq] at h
        exact Prod.ext ((Equiv.swap i j).injective h.1) h.2)
      (fun q _ ↦ ⟨(Equiv.swap i j q.1, q.2), mem_univ _, by simp⟩) fun p _ ↦ ?_
    refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_map, coeff_negBinomSeries, coeff_negBinomSeries, bivSmul_eq, bivSmul_eq,
      map_mul, map_pow, map_mul]
    change (swapVar (R := MvPolynomial (Fin N) ℝ) i j) (MvPolynomial.C _) *
      ((swapVar (R := MvPolynomial (Fin N) ℝ) i j) (MvPolynomial.X p.1) *
        (swapVar (R := MvPolynomial (Fin N) ℝ) i j) (MvPolynomial.C (MvPolynomial.X p.2))) ^ m = _
    rw [swapVar_C, swapVar_X, swapVar_C]; rfl
  have hdivDiff_K : ∀ j : Fin N, j ≠ i →
      (lin j i * lin i j) *
        mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
          (kernelK N) =
        PowerSeries.C (varY i - varY j) * PowerSeries.X * kernelK N := fun j hji ↦ by
    have hreg : IsLeftRegular (PowerSeries.C (varX i - varX j)) := by
      intro f g hfg
      refine PowerSeries.ext fun m ↦ ?_
      have hm := congrArg (PowerSeries.coeff m) hfg
      simp only [PowerSeries.coeff_C_mul] at hm
      exact (isRegular_X_sub_X (R := MvPolynomial (Fin N) ℝ) hji.symm).1 hm
    refine hreg ?_
    have hmul_div : PowerSeries.C (varX i - varX j) *
        mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
          (kernelK N) =
        kernelK N - PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom)
          (kernelK N) := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_C_mul, coeff_mapSeriesLinear, map_sub, PowerSeries.coeff_map]
      exact mul_divDiff i j (PowerSeries.coeff m (kernelK N))
    have hswapK : (lin i i * lin j j) * kernelK N =
        (lin j i * lin i j) *
          PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom) (kernelK N) := by
      have hj_mem : j ∈ (univ : Finset (Fin N)).erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
      have hK_split : kernelK N =
          negBinomSeries (1 : ℝ) (varX i * varY i) * negBinomSeries (1 : ℝ) (varX j * varY j) *
            ∏ a ∈ (univ.erase i).erase j, negBinomSeries (1 : ℝ) (varX a * varY a) := by
        rw [kernelK, ← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ hj_mem,
          mul_assoc]
      have hmap_neg : ∀ a b : Fin N,
          PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom)
            (negBinomSeries (1 : ℝ) (varX a * varY b)) =
          negBinomSeries (1 : ℝ) (varX (Equiv.swap i j a) * varY b) := fun a b ↦ by
        refine PowerSeries.ext fun m ↦ ?_
        rw [PowerSeries.coeff_map, negBinomSeries_one_coeff, negBinomSeries_one_coeff, map_pow,
          map_mul]
        change ((swapVar (R := MvPolynomial (Fin N) ℝ) i j) (MvPolynomial.X a) *
          (swapVar (R := MvPolynomial (Fin N) ℝ) i j) (MvPolynomial.C (MvPolynomial.X b))) ^ m = _
        rw [swapVar_X, swapVar_C]; rfl
      have hLHS : (lin i i * lin j j) * kernelK N =
          ∏ a ∈ (univ.erase i).erase j, negBinomSeries (1 : ℝ) (varX a * varY a) := by
        rw [hK_split]
        calc (lin i i * lin j j) *
              (negBinomSeries 1 (varX i * varY i) * negBinomSeries 1 (varX j * varY j) *
                ∏ a ∈ (univ.erase i).erase j, negBinomSeries 1 (varX a * varY a))
            = (lin i i * negBinomSeries 1 (varX i * varY i)) *
              (lin j j * negBinomSeries 1 (varX j * varY j)) *
              ∏ a ∈ (univ.erase i).erase j, negBinomSeries 1 (varX a * varY a) := by ring
          _ = _ := by rw [negBinomSeries_one_mul_sub, negBinomSeries_one_mul_sub, one_mul, one_mul]
      have hRHS : (lin j i * lin i j) *
          PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom) (kernelK N) =
          ∏ a ∈ (univ.erase i).erase j, negBinomSeries (1 : ℝ) (varX a * varY a) := by
        rw [hK_split, map_mul, map_mul, map_prod, hmap_neg i i, hmap_neg j j,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hrest : ∏ a ∈ (univ.erase i).erase j,
              PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom)
                (negBinomSeries 1 (varX a * varY a)) =
            ∏ a ∈ (univ.erase i).erase j, negBinomSeries 1 (varX a * varY a) :=
          Finset.prod_congr rfl fun a ha ↦ by
            have haj : a ≠ j := (mem_erase.mp ha).1
            have hai : a ≠ i := (mem_erase.mp (mem_erase.mp ha).2).1
            rw [hmap_neg a a, Equiv.swap_apply_of_ne_of_ne hai haj]
        rw [hrest]
        calc (lin j i * lin i j) *
              (negBinomSeries 1 (varX j * varY i) * negBinomSeries 1 (varX i * varY j) *
                ∏ a ∈ (univ.erase i).erase j, negBinomSeries 1 (varX a * varY a))
            = (lin j i * negBinomSeries 1 (varX j * varY i)) *
              (lin i j * negBinomSeries 1 (varX i * varY j)) *
              ∏ a ∈ (univ.erase i).erase j, negBinomSeries 1 (varX a * varY a) := by ring
          _ = _ := by rw [negBinomSeries_one_mul_sub, negBinomSeries_one_mul_sub, one_mul, one_mul]
      rw [hLHS, hRHS]
    have hdiff_lin : lin j i * lin i j - lin i i * lin j j =
        PowerSeries.C ((varX i - varX j) * (varY i - varY j)) * PowerSeries.X := by
      simp only [lin, map_mul, map_sub]; ring
    calc PowerSeries.C (varX i - varX j) *
          ((lin j i * lin i j) *
            mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
              (kernelK N))
        = (lin j i * lin i j) *
            (PowerSeries.C (varX i - varX j) *
              mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                (kernelK N)) := by ring
      _ = (lin j i * lin i j) *
            (kernelK N - PowerSeries.map ((swapVar (R := MvPolynomial (Fin N) ℝ) i j).toRingHom)
              (kernelK N)) := by rw [hmul_div]
      _ = (lin j i * lin i j - lin i i * lin j j) * kernelK N := by rw [mul_sub, ← hswapK]; ring
      _ = PowerSeries.C (varX i - varX j) *
            (PowerSeries.C (varY i - varY j) * PowerSeries.X * kernelK N) := by
          rw [hdiff_lin, map_mul]; ring
  have hdivDiff_omega : ∀ j : Fin N,
      mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
        (omegaKernel N θ) =
      mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ) (kernelK N) *
        kernelPi N θ := fun j ↦ by
    refine PowerSeries.ext fun m ↦ ?_
    rw [omegaKernel, coeff_mapSeriesLinear, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinv : swapVar (R := MvPolynomial (Fin N) ℝ) i j (PowerSeries.coeff p.2 (kernelPi N θ)) =
        PowerSeries.coeff p.2 (kernelPi N θ) := by
      have h := congrArg (PowerSeries.coeff p.2) (hPi_swap j)
      simpa [PowerSeries.coeff_map] using h
    rw [LinearMap.coe_restrictScalars, mul_comm (PowerSeries.coeff p.1 (kernelK N)),
      divDiff_mul_of_swapVar_eq hinv, mul_comm, coeff_mapSeriesLinear]; rfl
  let Pi_den : PowerSeries (BivPoly N) :=
    lin i i * ∏ j ∈ univ.erase i, (lin j i * lin i j)
  have hPi_den_unit : IsUnit Pi_den :=
    (linUnit i i).mul (Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun j _ ↦ (linUnit j i).mul (linUnit i j))
  have hlin_swap : ∀ a b : Fin N,
      PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (lin a b) = lin b a := fun a b ↦ by
    simp only [lin, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      RingHom.coe_coe, swapXYHom_varX, swapXYHom_varY, mul_comm]
  have hPi_den_sym : PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) Pi_den = Pi_den := by
    simp only [Pi_den, map_mul, map_prod, hlin_swap, mul_comm (lin i _) (lin _ i)]
  let Q_term_lt (j : Fin N) : PowerSeries (BivPoly N) :=
    PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
      (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i +
        PowerSeries.C (varX i * (varY i - varY j)) * PowerSeries.X - lin j i * lin i j)
  let Q_term_gt (j : Fin N) : PowerSeries (BivPoly N) :=
    PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
      (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i +
        PowerSeries.C (varX j * (varY i - varY j)) * PowerSeries.X)
  let Q_i : PowerSeries (BivPoly N) :=
    PowerSeries.C ((1 + θ) • (varX i * varY i)) * PowerSeries.X *
        (∏ j ∈ univ.erase i, (lin j i * lin i j)) +
    ∑ j ∈ Iio i, Q_term_lt j * (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) +
    ∑ j ∈ Ioi i, Q_term_gt j * (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))
  have hQi_sym : PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) Q_i = Q_i := by
    have hlt_sym : ∀ j : Fin N,
        PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (Q_term_lt j) = Q_term_lt j :=
      fun j ↦ by
        simp only [Q_term_lt, lin, map_mul, map_add, map_sub, map_one, PowerSeries.map_C,
          PowerSeries.map_X, RingHom.coe_coe, swapXYHom_C_C, swapXYHom_varX, swapXYHom_varY]
        ring
    have hgt_sym : ∀ j : Fin N,
        PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (Q_term_gt j) = Q_term_gt j :=
      fun j ↦ by
        simp only [Q_term_gt, lin, map_mul, map_add, map_sub, map_one, PowerSeries.map_C,
          PowerSeries.map_X, RingHom.coe_coe, swapXYHom_C_C, swapXYHom_varX, swapXYHom_varY]
        ring
    have hprod_sym : ∀ s : Finset (Fin N),
        PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N)
          (∏ k ∈ s, (lin k i * lin i k)) = ∏ k ∈ s, (lin k i * lin i k) := fun s ↦ by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [map_mul, hlin_swap, hlin_swap, mul_comm]
    simp only [Q_i, map_add, map_sum, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      hprod_sym, hlt_sym, hgt_sym, hlin_swap]
    rw [RingHom.coe_coe, map_smul, map_mul, swapXYHom_varX, swapXYHom_varY, mul_comm (varY i)]
  have hmain_eq : Pi_den *
      mapSeriesLinear ((cherednikOp (R := MvPolynomial (Fin N) ℝ) N
        (MvPolynomial.C θ) i).restrictScalars ℝ) (omegaKernel N θ) = Q_i * omegaKernel N θ := by
    have hexpand : mapSeriesLinear ((cherednikOp (R := MvPolynomial (Fin N) ℝ) N
          (MvPolynomial.C θ) i).restrictScalars ℝ) (omegaKernel N θ) =
        mapSeriesLinear Di (omegaKernel N θ) -
        PowerSeries.C (MvPolynomial.C (MvPolynomial.C (θ * (i : ℕ)))) * omegaKernel N θ +
        PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
          ((∑ j ∈ Iio i, PowerSeries.C (varX i) *
              mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                (omegaKernel N θ)) +
            ∑ j ∈ Ioi i, PowerSeries.C (varX j) *
              mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                (omegaKernel N θ)) := by
      refine PowerSeries.ext fun m ↦ ?_
      simp only [coeff_mapSeriesLinear, map_add, map_sub, map_sum, PowerSeries.coeff_C_mul,
        LinearMap.coe_restrictScalars, cherednikOp_apply, Di, LinearMap.coe_mk, AddHom.coe_mk,
        varX]
      simp only [map_mul, map_natCast]
    rw [hexpand]
    have hDi_omega : Pi_den * mapSeriesLinear Di (omegaKernel N θ) =
        (PowerSeries.C ((1 + θ) • (varX i * varY i)) * PowerSeries.X *
            (∏ j ∈ univ.erase i, (lin j i * lin i j)) +
          ∑ j ∈ univ.erase i,
            PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
              (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i) *
              (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) *
          omegaKernel N θ := by
      rw [omegaKernel, mapSeriesLinear_derivation_mul Di hDi_mul]
      have hterm1 : Pi_den * (mapSeriesLinear Di (kernelK N) * kernelPi N θ) =
          (PowerSeries.C (varX i * varY i) * PowerSeries.X *
            ∏ j ∈ univ.erase i, (lin j i * lin i j)) * (kernelK N * kernelPi N θ) := by
        calc Pi_den * (mapSeriesLinear Di (kernelK N) * kernelPi N θ)
            = (∏ j ∈ univ.erase i, (lin j i * lin i j)) *
                (lin i i * mapSeriesLinear Di (kernelK N)) * kernelPi N θ := by
                simp only [Pi_den]; ring
          _ = (∏ j ∈ univ.erase i, (lin j i * lin i j)) *
                (PowerSeries.C (varX i * varY i) * PowerSeries.X * kernelK N) *
                kernelPi N θ := by rw [hDi_K]
          _ = _ := by ring
      have hPi_den_split : Pi_den =
          (∏ j ∈ univ.erase i, lin j i) * (∏ b : Fin N, lin i b) := by
        simp only [Pi_den]
        rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase univ (fun b ↦ lin i b) (mem_univ i)]
        ring
      have hterm2 : Pi_den * (kernelK N * mapSeriesLinear Di (kernelPi N θ)) =
          (PowerSeries.C (θ • (varX i * varY i)) * PowerSeries.X *
              (∏ j ∈ univ.erase i, (lin j i * lin i j)) +
            ∑ j ∈ univ.erase i,
              PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
                (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i) *
                (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) *
            (kernelK N * kernelPi N θ) := by
        calc Pi_den * (kernelK N * mapSeriesLinear Di (kernelPi N θ))
            = (∏ j ∈ univ.erase i, lin j i) * kernelK N *
                ((∏ b : Fin N, lin i b) * mapSeriesLinear Di (kernelPi N θ)) := by
                rw [hPi_den_split]; ring
          _ = ((∏ j ∈ univ.erase i, lin j i) *
                ∑ b : Fin N, (PowerSeries.C (θ • (varX i * varY b)) * PowerSeries.X) *
                  ∏ c ∈ univ.erase b, lin i c) * (kernelK N * kernelPi N θ) := by
                rw [hDi_Pi]; ring
          _ = _ := by
              congr 1
              rw [← Finset.add_sum_erase _ _ (mem_univ i), mul_add, Finset.mul_sum]
              congr 1
              · rw [Finset.prod_mul_distrib]; ring
              · refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hji : j ≠ i := (mem_erase.mp hj).1
                have hi_mem_ej : i ∈ univ.erase j := mem_erase.mpr ⟨hji.symm, mem_univ i⟩
                have hprod_eq : (∏ k ∈ univ.erase i, lin k i) * (∏ c ∈ univ.erase j, lin i c) =
                    lin j i * (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) := by
                  rw [← Finset.mul_prod_erase (univ.erase i) (fun k ↦ lin k i) hj,
                    ← Finset.mul_prod_erase (univ.erase j) (fun c ↦ lin i c) hi_mem_ej,
                    Finset.erase_right_comm, Finset.prod_mul_distrib]
                  ring
                have hsm : PowerSeries.C (θ • (varX i * varY j)) =
                    PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
                      PowerSeries.C (varX i * varY j) := by
                  rw [bivSmul_eq, map_mul]
                rw [hsm]
                calc (∏ k ∈ univ.erase i, lin k i) *
                      (PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
                        PowerSeries.C (varX i * varY j) * PowerSeries.X *
                        ∏ c ∈ univ.erase j, lin i c)
                    = PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
                        PowerSeries.C (varX i * varY j) * PowerSeries.X *
                        ((∏ k ∈ univ.erase i, lin k i) * ∏ c ∈ univ.erase j, lin i c) := by ring
                  _ = _ := by rw [hprod_eq]; ring
      rw [mul_add, hterm1, hterm2, ← add_mul]
      congr 1
      have h1θ : PowerSeries.C ((1 + θ) • (varX i * varY i)) =
          PowerSeries.C (varX i * varY i) + PowerSeries.C (θ • (varX i * varY i)) := by
        rw [add_smul, one_smul, map_add]
      rw [h1θ]; ring
    have herase_eq : univ.erase i = Iio i ∪ Ioi i := by
      ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Iio i) (Ioi i) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2)
    have hcard_Iio : (Iio i).card = i.1 := by
      have hval : (Iio i).image Fin.val = Finset.range i.1 := by
        ext a; simp only [mem_image, mem_Iio, mem_range, Fin.lt_def]
        exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨⟨a, lt_trans ha i.isLt⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]
    have hdiag_i : Pi_den *
        (PowerSeries.C (MvPolynomial.C (MvPolynomial.C (θ * (i : ℕ)))) * omegaKernel N θ) =
        (∑ j ∈ Iio i,
          PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) * (lin j i * lin i j) *
            (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) * omegaKernel N θ := by
      have hterm : ∀ j ∈ Iio i,
          (lin j i * lin i j) * (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) =
            Pi_den := fun j hj ↦ by
        have hje : j ∈ univ.erase i := mem_erase.mpr ⟨(mem_Iio.mp hj).ne, mem_univ j⟩
        simp only [Pi_den]
        rw [← Finset.mul_prod_erase (univ.erase i) (fun k ↦ lin k i * lin i k) hje]
        ring
      have hsum : ∑ j ∈ Iio i,
            PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) * (lin j i * lin i j) *
              (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) =
          ((i.1 : ℕ) : PowerSeries (BivPoly N)) *
            PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) * Pi_den := by
        have hrew : ∀ j ∈ Iio i,
            PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) * (lin j i * lin i j) *
              (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) =
            PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) * Pi_den := fun j hj ↦ by
          rw [mul_assoc, hterm j hj]
        rw [Finset.sum_congr rfl hrew, Finset.sum_const, hcard_Iio, nsmul_eq_mul, mul_assoc]
      rw [hsum]
      have hCmul : PowerSeries.C (MvPolynomial.C (MvPolynomial.C (θ * (i : ℕ)))) =
          ((i.1 : ℕ) : PowerSeries (BivPoly N)) *
            PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) := by
        rw [map_mul, map_mul, map_mul, map_natCast, map_natCast, map_natCast, mul_comm]
      rw [hCmul]; ring
    have hdiv_term : ∀ (j : Fin N) (hj : j ≠ i) (x : BivPoly N),
        Pi_den * (PowerSeries.C x *
          mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
            (omegaKernel N θ)) =
        (PowerSeries.C (x * (varY i - varY j)) * PowerSeries.X *
          (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) * omegaKernel N θ := by
      intro j hj x
      have hje : j ∈ univ.erase i := mem_erase.mpr ⟨hj, mem_univ j⟩
      have hPi_j : Pi_den =
          (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) * (lin j i * lin i j) := by
        simp only [Pi_den]
        rw [← Finset.mul_prod_erase (univ.erase i) (fun k ↦ lin k i * lin i k) hje]
        ring
      rw [hdivDiff_omega j, hPi_j]
      calc (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) * (lin j i * lin i j) *
            (PowerSeries.C x *
              (mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                (kernelK N) * kernelPi N θ))
          = (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) * PowerSeries.C x *
              ((lin j i * lin i j) *
                mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                  (kernelK N)) * kernelPi N θ := by ring
        _ = (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) * PowerSeries.C x *
              (PowerSeries.C (varY i - varY j) * PowerSeries.X * kernelK N) * kernelPi N θ := by
            rw [hdivDiff_K j hj]
        _ = _ := by rw [omegaKernel, map_mul]; ring
    rw [mul_add, mul_sub, hDi_omega, hdiag_i, mul_add, mul_add]
    have hmul_c : ∀ (c : PowerSeries (BivPoly N)) (s : Finset (Fin N))
        (f : Fin N → PowerSeries (BivPoly N)),
        Pi_den * (c * ∑ j ∈ s, f j) = ∑ j ∈ s, Pi_den * (c * f j) := fun c s f ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hmul_c, hmul_c]
    have hIio_sum : ∑ j ∈ Iio i,
          Pi_den * (PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX i) *
              mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                (omegaKernel N θ))) =
        (∑ j ∈ Iio i,
          PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX i * (varY i - varY j)) * PowerSeries.X) *
            (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) * omegaKernel N θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, mul_comm Pi_den, mul_assoc, hdiv_term j (mem_Iio.mp hj).ne (varX i)]; ring
    have hIoi_sum : ∑ j ∈ Ioi i,
          Pi_den * (PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX j) *
              mapSeriesLinear ((divDiff (R := MvPolynomial (Fin N) ℝ) i j).restrictScalars ℝ)
                (omegaKernel N θ))) =
        (∑ j ∈ Ioi i,
          PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX j * (varY i - varY j)) * PowerSeries.X) *
            (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) * omegaKernel N θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, mul_comm Pi_den, mul_assoc, hdiv_term j (mem_Ioi.mp hj).ne' (varX j)]; ring
    have hsplit_er : ∑ j ∈ univ.erase i,
          PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i) *
            (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) =
        (∑ j ∈ Iio i,
          PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i) *
            (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k))) +
        ∑ j ∈ Ioi i,
          PowerSeries.C (MvPolynomial.C (MvPolynomial.C θ)) *
            (PowerSeries.C (varX i * varY j) * PowerSeries.X * lin j i) *
            (lin i i * ∏ k ∈ (univ.erase i).erase j, (lin k i * lin i k)) := by
      rw [← Finset.sum_union hdisj, ← herase_eq]
    rw [hIio_sum, hIoi_sum, hsplit_er, ← sub_mul, ← add_mul, ← add_mul]
    congr 1
    simp only [Q_i, Q_term_lt, Q_term_gt, mul_add, mul_sub, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  refine hPi_den_unit.mul_left_cancel ?_
  have hswap := congrArg (PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N)) hmain_eq
  rw [map_mul, hPi_den_sym, map_mul, hQi_sym, swapXY_omegaKernel] at hswap
  exact hmain_eq.trans hswap.symm

end BivKernel

end TauCeti
