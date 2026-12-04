module

public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import PaperLib.RingTheory.LaurentSeries.FormalDiffOp
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Differential Operator Rings over Differential Algebras, `RatFunc`, and Laurent Series at Infinity

This module develops the algebraic theory of linear differential operator rings over differential
algebras, specializes it to univariate polynomials $K[X]$ and rational functions $K(X)$, and
connects rational differential operators to formal Laurent series at infinity $K((z^{-1}))$
($X = z^{-1}$) via the coordinate derivation $\partial_z = -X^2 \frac{d}{dX}$.

1. **Differential operator rings (`toSigmaDeriv`, `DiffOp`)**: for any commutative $K$-algebra
   $R$ equipped with a $K$-derivation $d \in \mathrm{Der}_K(R, R)$, viewing $d$ as an
   identity-twist $\sigma$-derivation `toSigmaDeriv d` produces the Ore extension
   `DiffOp K R d := TauCeti.OreExtension (AlgHom.id K R) (toSigmaDeriv d)` with canonical generators
   `DiffOp.C`, `DiffOp.CAlgHom`, `DiffOp.D`, left-coefficient normal form
   `∑ j, DiffOp.C (P.coeff j) * DiffOp.D ^ j`, commutation law
   `D * C r = C r * D + C (d r)`, canonical $K$-algebra representation `DiffOp.toEndAlgHom` and
   action `DiffOp.act`, functoriality `DiffOp.mapAlgHom` along intertwining $K$-algebra
   homomorphisms, and the formal adjoint anti-involution `DiffOp.adjoint`.
2. **Polynomial and rational differential operators (`Polynomial.DiffOp`, `RatFunc.DiffOp`)**:
   instantiates `DiffOp` for `polyDeriv K` on $K[X]$ and `ratFuncDeriv K` on $K(X)$, and constructs
   the canonical injective $K$-algebra embedding `Polynomial.DiffOp.toRatFunc` intertwining the
   canonical actions on $K[X]$ and $K(X)$.
3. **Laurent series at infinity and action on $K((1/z))$ (`LaurentSeries.dzDerivation`,
   `RatFunc.dzLinearMap_toLaurentInf`, `RatFunc.DiffOp.toLaurentInf`,
   `RatFunc.DiffOp.actLaurent`)**: characterizes the embedding at infinity `RatFunc.toLaurentInf K`
   via `IsFractionRing.liftAlgHom` from `Polynomial.aeval (HahnSeries.single (-1) 1)`, proves that
   `RatFunc.toLaurentInf K` intertwines `RatFunc.deriv` with `LaurentSeries.dzLinearMap K`, induces
   the injective $K$-algebra homomorphism `RatFunc.DiffOp.toLaurentInf` and action
   `RatFunc.DiffOp.actLaurent` on $K((X))$, and proves that polynomial differential operators
   `Polynomial.DiffOp K` preserve the holomorphic polynomial submodule $K[z]$
   (`LaurentSeries.polarCutoffSubmodule K K 1`).

## Main declarations

- `toSigmaDeriv`, `DiffOp`, `DiffOp.C`, `DiffOp.CAlgHom`, `DiffOp.D`, `DiffOp.monomial`,
  `DiffOp.coeff`, `DiffOp.ext`, `DiffOp.C_injective`, `DiffOp.sum_monomial_eq`,
  `DiffOp.sum_C_mul_D_pow_eq`, `DiffOp.D_mul_C`, `DiffOp.C_mul_D_pow`
- `DiffOp.toEndAlgHom`, `DiffOp.act`, `DiffOp.act_C`, `DiffOp.act_D`, `DiffOp.act_D_pow`,
  `DiffOp.act_add`, `DiffOp.act_smul`, `DiffOp.act_mul`, `DiffOp.act_one`, `DiffOp.act_zero`,
  `DiffOp.act_monomial`, `DiffOp.act_eq_sum`
- `DiffOp.mapAlgHom`, `DiffOp.act_mapAlgHom`, `DiffOp.mapAlgHom_injective`
- `DiffOp.adjoint`, `DiffOp.adjoint_def`, `DiffOp.adjoint_zero`, `DiffOp.adjoint_add`,
  `DiffOp.adjoint_smul`, `DiffOp.adjoint_monomial`, `DiffOp.adjoint_C_mul_D_pow`,
  `DiffOp.adjoint_C`, `DiffOp.adjoint_one`, `DiffOp.adjoint_D`, `DiffOp.adjoint_mul`,
  `DiffOp.adjoint_neg`, `DiffOp.adjoint_sub`, `DiffOp.adjoint_adjoint`
- `polyDeriv`, `Polynomial.DiffOp`, `ratFuncDeriv`, `RatFunc.DiffOp`,
  `Polynomial.DiffOp.toRatFunc`, `Polynomial.DiffOp.toRatFunc_monomial`,
  `Polynomial.DiffOp.coeff_toRatFunc`, `Polynomial.DiffOp.toRatFunc_injective`,
  `Polynomial.DiffOp.act_toRatFunc`
- `RatFunc.aeval_single_neg_one_injective`, `RatFunc.toLaurentInf_algebraMap_eq_aeval`,
  `RatFunc.toLaurentInf_eq_liftAlgHom`, `RatFunc.toLaurentInf_toRingHom_eq_lift`,
  `LaurentSeries.dzDerivation`, `RatFunc.dzLinearMap_toLaurentInf`,
  `RatFunc.dzDerivation_toLaurentInf`, `RatFunc.DiffOp.toLaurentInf`,
  `RatFunc.DiffOp.toLaurentInf_injective`, `RatFunc.DiffOp.actLaurent`,
  `RatFunc.DiffOp.actLaurent_toLaurentInf`, `Polynomial.DiffOp.toLaurentInf`,
  `Polynomial.DiffOp.actLaurent`, `Polynomial.DiffOp.actLaurent_eq`,
  `Polynomial.DiffOp.actLaurent_mem_polarCutoffSubmodule_one`,
  `Polynomial.DiffOp.toLaurentInf_act_mem_polarCutoffSubmodule_one`
- `Polynomial.DiffOp.D_mul_C_X_ne_rat`, `Polynomial.DiffOp.adjoint_X_mul_D_rat`,
  `Polynomial.DiffOp.actLaurent_mem_polarCutoffSubmodule_one_witness_rat`,
  `RatFunc.DiffOp.inv_X_actLaurent_notMem_polarCutoffSubmodule_one`
-/

@[expose] public section

noncomputable section

open scoped Polynomial LaurentSeries

/-! ### 1. Differential operator rings over differential $K$-algebras -/

section DifferentialOperatorRing

/-- View a $K$-derivation $d : \mathrm{Der}_K(R, R)$ on a commutative $K$-algebra $R$ as a
$\sigma$-derivation for the identity twist $\mathrm{id}_R$. -/
def toSigmaDeriv {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (d : Derivation K R R) : TauCeti.SigmaDerivation (AlgHom.id K R) where
  toLinearMap := d.toLinearMap
  leibniz' a b := by
    simp only [Derivation.coeFn_coe, Derivation.leibniz, AlgHom.id_apply, smul_eq_mul,
      mul_comm b (d a)]
  map_one' := d.map_one_eq_zero

/-- Explicit underlying linear map of `toSigmaDeriv`. -/
theorem toSigmaDeriv_def {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (d : Derivation K R R) : (toSigmaDeriv d).toLinearMap = d.toLinearMap :=
  rfl

/-- Evaluating `toSigmaDeriv d` at $a \in R$ gives $d(a)$. -/
@[simp, grind =]
theorem toSigmaDeriv_apply {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (d : Derivation K R R) (a : R) : toSigmaDeriv d a = d a :=
  rfl

/-- The ring $R[\partial; d]$ of linear differential operators over a differential $K$-algebra
$(R, d)$, realized as the Ore extension with identity twist and derivation `toSigmaDeriv d`. -/
abbrev DiffOp (K R : Type*) [CommRing K] [CommRing R] [Algebra K R]
    (d : Derivation K R R) : Type _ :=
  TauCeti.OreExtension (AlgHom.id K R) (toSigmaDeriv d)

end DifferentialOperatorRing

namespace DiffOp

section Basic

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {d : Derivation K R R}

/-- Canonical ring embedding of coefficients $R \hookrightarrow \mathrm{DiffOp}(K, R, d)$. -/
def C : R →+* DiffOp K R d :=
  TauCeti.OreExtension.CRingHom

/-- Canonical $K$-algebra embedding of coefficients $R \hookrightarrow \mathrm{DiffOp}(K, R, d)$. -/
def CAlgHom : R →ₐ[K] DiffOp K R d :=
  TauCeti.OreExtension.CAlgHom

/-- The differential operator indeterminate $\partial \in \mathrm{DiffOp}(K, R, d)$. -/
def D : DiffOp K R d :=
  TauCeti.OreExtension.X

/-- The left-coefficient differential monomial $r \partial^n \in \mathrm{DiffOp}(K, R, d)$. -/
def monomial (n : ℕ) (r : R) : DiffOp K R d :=
  TauCeti.OreExtension.monomial n r

/-- The left coefficient of $\partial^n$ in $P \in \mathrm{DiffOp}(K, R, d)$. -/
def coeff (P : DiffOp K R d) (n : ℕ) : R :=
  TauCeti.OreExtension.coeff P n

theorem C_def (r : R) : (C r : DiffOp K R d) = TauCeti.OreExtension.C r :=
  TauCeti.OreExtension.CRingHom_eq_C r

@[simp, grind =]
theorem CAlgHom_apply (r : R) : (CAlgHom : R →ₐ[K] DiffOp K R d) r = C r := by
  rw [C_def]
  exact TauCeti.OreExtension.CAlgHom_eq_C r

theorem D_def : (D : DiffOp K R d) = TauCeti.OreExtension.X :=
  rfl

theorem monomial_def (n : ℕ) (r : R) :
    (monomial n r : DiffOp K R d) = TauCeti.OreExtension.monomial n r :=
  rfl

theorem coeff_def (P : DiffOp K R d) (n : ℕ) :
    P.coeff n = TauCeti.OreExtension.coeff P n :=
  rfl

/-- Two differential operators are equal when all their left coefficients agree. -/
@[ext]
theorem ext {P Q : DiffOp K R d} (h : ∀ n, P.coeff n = Q.coeff n) : P = Q :=
  TauCeti.OreExtension.ext h

/-- The coefficient embedding `DiffOp.C` is injective. -/
theorem C_injective : Function.Injective (C : R →+* DiffOp K R d) :=
  TauCeti.OreExtension.CRingHom_injective

@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : DiffOp K R d).coeff n = 0 :=
  TauCeti.OreExtension.coeff_zero n

@[simp, grind =]
theorem coeff_one (n : ℕ) : (1 : DiffOp K R d).coeff n = if n = 0 then 1 else 0 := by
  rw [coeff_def, ← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C]

@[simp, grind =]
theorem coeff_add (P Q : DiffOp K R d) (n : ℕ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n :=
  TauCeti.OreExtension.coeff_add P Q n

@[simp, grind =]
theorem coeff_neg (P : DiffOp K R d) (n : ℕ) : (-P).coeff n = -P.coeff n :=
  TauCeti.OreExtension.coeff_neg P n

@[simp, grind =]
theorem coeff_sub (P Q : DiffOp K R d) (n : ℕ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n :=
  TauCeti.OreExtension.coeff_sub P Q n

@[simp, grind =]
theorem coeff_smul (c : K) (P : DiffOp K R d) (n : ℕ) :
    (c • P).coeff n = c • P.coeff n :=
  TauCeti.OreExtension.coeff_smul c P n

@[simp, grind =]
theorem coeff_monomial (m : ℕ) (r : R) (n : ℕ) :
    (monomial m r : DiffOp K R d).coeff n = if m = n then r else 0 :=
  TauCeti.OreExtension.coeff_monomial m r n

@[simp, grind =]
theorem coeff_C (r : R) (n : ℕ) :
    (C r : DiffOp K R d).coeff n = if n = 0 then r else 0 := by
  rw [coeff_def, C_def, TauCeti.OreExtension.coeff_C]

@[simp, grind =]
theorem coeff_D (n : ℕ) :
    (D : DiffOp K R d).coeff n = if n = 1 then 1 else 0 :=
  TauCeti.OreExtension.coeff_X n

@[simp]
theorem monomial_zero (n : ℕ) : (monomial n 0 : DiffOp K R d) = 0 :=
  (TauCeti.OreExtension.monomial n).map_zero

@[simp]
theorem monomial_add (n : ℕ) (r s : R) :
    (monomial n (r + s) : DiffOp K R d) = monomial n r + monomial n s :=
  (TauCeti.OreExtension.monomial n).map_add r s

@[simp]
theorem monomial_smul (c : K) (n : ℕ) (r : R) :
    (monomial n (c • r) : DiffOp K R d) = c • monomial n r :=
  (TauCeti.OreExtension.monomial n).map_smul c r

/-- Every differential operator equals the finite sum of its left monomials. -/
theorem sum_monomial_eq (P : DiffOp K R d) :
    ∑ n ∈ P.toFinsupp.support, monomial n (P.coeff n) = P :=
  TauCeti.OreExtension.sum_monomial_eq P

/-- Leibniz commutation relation $\partial \cdot r = r \cdot \partial + d(r)$ in
$\mathrm{DiffOp}(K, R, d)$. -/
theorem D_mul_C (r : R) : (D : DiffOp K R d) * C r = C r * D + C (d r) := by
  simpa [D_def, C_def] using
    TauCeti.OreExtension.X_mul_C (σ := AlgHom.id K R) (δ := toSigmaDeriv d) r

/-- Left-coefficient monomial product identity $r \cdot \partial^n = \mathrm{monomial}\; n\; r$. -/
@[simp, grind =]
theorem C_mul_D_pow (r : R) (n : ℕ) : (C r : DiffOp K R d) * D ^ n = monomial n r := by
  rw [C_def, D_def, TauCeti.OreExtension.C_mul_X_pow_eq_monomial, monomial_def]

/-- Every differential operator equals $\sum_{n} C(P_n) \partial^n$. -/
theorem sum_C_mul_D_pow_eq (P : DiffOp K R d) :
    ∑ n ∈ P.toFinsupp.support, C (P.coeff n) * D ^ n = P := by
  simp_rw [C_mul_D_pow]
  exact P.sum_monomial_eq

end Basic

section Action

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {d : Derivation K R R}

/-- Canonical $K$-algebra representation $\mathrm{DiffOp}(K, R, d) \to_K \mathrm{End}_K(R)$ sending
$C(r)$ to left multiplication by $r$ and $\partial$ to $d$. -/
def toEndAlgHom : DiffOp K R d →ₐ[K] Module.End K R :=
  TauCeti.OreExtension.liftAlgHom
    (Algebra.lmul K R)
    d.toLinearMap
    fun r ↦ by
      ext x
      rw [LinearMap.add_apply]
      change d (r * x) = r * d x + d r * x
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x (d r)]

@[simp]
theorem toEndAlgHom_C (r : R) :
    toEndAlgHom (C r : DiffOp K R d) = Algebra.lmul K R r := by
  rw [C_def]
  exact TauCeti.OreExtension.liftAlgHom_C (Algebra.lmul K R) d.toLinearMap _ r

@[simp]
theorem toEndAlgHom_D :
    toEndAlgHom (D : DiffOp K R d) = d.toLinearMap :=
  TauCeti.OreExtension.liftAlgHom_X (Algebra.lmul K R) d.toLinearMap _

/-- Canonical action of a differential operator $P \in \mathrm{DiffOp}(K, R, d)$ on $r \in R$. -/
def act (P : DiffOp K R d) (r : R) : R :=
  toEndAlgHom P r

theorem act_def (P : DiffOp K R d) (r : R) : P.act r = toEndAlgHom P r :=
  rfl

@[simp]
theorem act_C (r x : R) : (C r : DiffOp K R d).act x = r * x := by
  rw [act_def, toEndAlgHom_C]
  rfl

@[simp]
theorem act_D (x : R) : (D : DiffOp K R d).act x = d x := by
  simp [act_def]

@[simp]
theorem act_D_pow (n : ℕ) (x : R) : (D ^ n : DiffOp K R d).act x = d^[n] x := by
  induction n generalizing x with
  | zero => simp [act_def]
  | succ n ih =>
    rw [pow_succ, act_def, map_mul, mul_apply_eq_comp, ← act_def, ← act_def, act_D, ih,
      Function.iterate_succ_apply]

@[simp]
theorem act_add (P Q : DiffOp K R d) (x : R) : (P + Q).act x = P.act x + Q.act x := by
  simp [act_def]

@[simp]
theorem act_smul (c : K) (P : DiffOp K R d) (x : R) : (c • P).act x = c • P.act x := by
  simp [act_def]

@[simp]
theorem act_mul (P Q : DiffOp K R d) (x : R) : (P * Q).act x = P.act (Q.act x) := by
  simp [act_def]

@[simp]
theorem act_one (x : R) : (1 : DiffOp K R d).act x = x := by
  simp [act_def]

@[simp]
theorem act_zero (x : R) : (0 : DiffOp K R d).act x = 0 := by
  simp [act_def]

@[simp]
theorem act_neg (P : DiffOp K R d) (x : R) : (-P).act x = -P.act x := by
  simp [act_def]

@[simp]
theorem act_sub (P Q : DiffOp K R d) (x : R) : (P - Q).act x = P.act x - Q.act x := by
  simp [act_def]

@[simp]
theorem act_monomial (n : ℕ) (r x : R) :
    (monomial n r : DiffOp K R d).act x = r * d^[n] x := by
  rw [← C_mul_D_pow, act_mul, act_C, act_D_pow]

/-- Expansion of $P(x)$ in left-coefficient form:
$P(x) = \sum_{n} P_n \cdot d^n(x)$. -/
theorem act_eq_sum (P : DiffOp K R d) (x : R) :
    P.act x = ∑ n ∈ P.toFinsupp.support, P.coeff n * d^[n] x := by
  conv_lhs => rw [← P.sum_monomial_eq]
  rw [act_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ act_monomial n (P.coeff n) x

end Action

section Functoriality

variable {K R₁ R₂ : Type*} [CommRing K] [CommRing R₁] [CommRing R₂]
  [Algebra K R₁] [Algebra K R₂] {d₁ : Derivation K R₁ R₁} {d₂ : Derivation K R₂ R₂}

/-- Functorial $K$-algebra homomorphism
$\mathrm{DiffOp}(K, R_1, d_1) \to_K \mathrm{DiffOp}(K, R_2, d_2)$
induced by a $K$-algebra homomorphism $\varphi : R_1 \to_K R_2$ intertwining $d_1$ and $d_2$. -/
def mapAlgHom (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r)) :
    DiffOp K R₁ d₁ →ₐ[K] DiffOp K R₂ d₂ :=
  TauCeti.OreExtension.mapAlgHom φ (fun _ ↦ rfl) hφ

@[simp]
theorem mapAlgHom_C (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r)) (r : R₁) :
    mapAlgHom φ hφ (C r) = C (φ r) := by
  rw [C_def, C_def]
  exact TauCeti.OreExtension.mapAlgHom_C φ (fun _ ↦ rfl) hφ r

@[simp]
theorem mapAlgHom_D (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r)) :
    mapAlgHom φ hφ D = D :=
  TauCeti.OreExtension.mapAlgHom_X φ (fun _ ↦ rfl) hφ

@[simp]
theorem mapAlgHom_monomial (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r))
    (n : ℕ) (r : R₁) :
    mapAlgHom φ hφ (monomial n r) = monomial n (φ r) :=
  TauCeti.OreExtension.mapAlgHom_monomial φ (fun _ ↦ rfl) hφ n r

@[simp]
theorem coeff_mapAlgHom (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r))
    (P : DiffOp K R₁ d₁) (n : ℕ) :
    (mapAlgHom φ hφ P).coeff n = φ (P.coeff n) := by
  induction P using TauCeti.OreExtension.induction_on generalizing n with
  | zero => simp
  | add m a P _ _ ih =>
    change (mapAlgHom φ hφ (monomial m a + P)).coeff n =
      φ ((monomial m a + P : DiffOp K R₁ d₁).coeff n)
    rw [map_add, coeff_add, mapAlgHom_monomial, coeff_monomial, ih, coeff_add, coeff_monomial,
      map_add]
    split_ifs <;> simp

/-- Intertwining property of `mapAlgHom` with the canonical actions on $R_1$ and $R_2$. -/
theorem act_mapAlgHom (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r))
    (P : DiffOp K R₁ d₁) (r : R₁) :
    (mapAlgHom φ hφ P).act (φ r) = φ (P.act r) := by
  induction P using TauCeti.OreExtension.induction_on_mul generalizing r with
  | C a =>
    rw [← C_def, mapAlgHom_C, act_C, act_C, map_mul]
  | X =>
    rw [← D_def, mapAlgHom_D, act_D, act_D, hφ]
  | add P Q ihP ihQ =>
    rw [map_add, act_add, ihP, ihQ, act_add, map_add]
  | mul P Q ihP ihQ =>
    rw [map_mul, act_mul, act_mul, ihQ, ihP]

/-- If $\varphi : R_1 \to_K R_2$ is injective and intertwines $d_1$ and $d_2$, then
`DiffOp.mapAlgHom φ hφ` is injective. -/
theorem mapAlgHom_injective (φ : R₁ →ₐ[K] R₂) (hφ : ∀ r, φ (d₁ r) = d₂ (φ r))
    (hinj : Function.Injective φ) : Function.Injective (mapAlgHom φ hφ) := by
  intro P Q hPQ
  ext n
  exact hinj (by simpa only [coeff_mapAlgHom] using congrArg (fun T ↦ T.coeff n) hPQ)

end Functoriality

section Adjoint

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {d : Derivation K R R}

/-- Formal adjoint $P^\dagger = \sum_j (-1)^j \partial^j C(P_j)$ of a differential operator
$P = \sum_j C(P_j) \partial^j$. -/
def adjoint (P : DiffOp K R d) : DiffOp K R d :=
  P.toFinsupp.sum fun j a ↦ (-1 : R) ^ j • (D ^ j * C a)

/-- Definitional expansion of `DiffOp.adjoint`. -/
theorem adjoint_def (P : DiffOp K R d) :
    P.adjoint = P.toFinsupp.sum fun j a ↦ (-1 : R) ^ j • (D ^ j * C a) :=
  rfl

@[simp]
theorem adjoint_zero : (0 : DiffOp K R d).adjoint = 0 := by
  simp [adjoint_def]

@[simp]
theorem adjoint_add (P Q : DiffOp K R d) : (P + Q).adjoint = P.adjoint + Q.adjoint := by
  simp only [adjoint_def, TauCeti.OreExtension.toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add, smul_add])

private lemma smul_C_eq_smul (c : K) (r : R) :
    (C (c • r) : DiffOp K R d) = c • C r := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, C_def, C_def,
    TauCeti.OreExtension.algebraMap_apply]

@[simp]
theorem adjoint_smul (c : K) (P : DiffOp K R d) : (c • P).adjoint = c • P.adjoint := by
  rw [adjoint_def, TauCeti.OreExtension.toFinsupp_smul,
    Finsupp.sum_smul_index' (fun _ ↦ by simp), adjoint_def, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [smul_C_eq_smul, mul_smul_comm, smul_comm ((-1 : R) ^ j) c]

@[simp]
theorem adjoint_monomial (n : ℕ) (r : R) :
    (monomial n r : DiffOp K R d).adjoint = (-1 : R) ^ n • (D ^ n * C r) := by
  rw [adjoint_def, monomial_def, TauCeti.OreExtension.toFinsupp_monomial]
  exact Finsupp.sum_single_index (by simp)

theorem adjoint_C_mul_D_pow (r : R) (n : ℕ) :
    ((C r : DiffOp K R d) * D ^ n).adjoint = (-1 : R) ^ n • (D ^ n * C r) := by
  rw [C_mul_D_pow, adjoint_monomial]

@[simp]
theorem adjoint_C (r : R) : (C r : DiffOp K R d).adjoint = C r := by
  simpa using adjoint_C_mul_D_pow (d := d) r 0

@[simp]
theorem adjoint_one : (1 : DiffOp K R d).adjoint = 1 := by
  simpa using adjoint_C (d := d) (1 : R)

@[simp]
theorem adjoint_D : (D : DiffOp K R d).adjoint = -D := by
  have h := adjoint_C_mul_D_pow (d := d) (1 : R) 1
  simpa using h

private def adjointOpBase : R →ₐ[K] (DiffOp K R d)ᵐᵒᵖ where
  toFun r := MulOpposite.op (C r)
  map_one' := by simp
  map_mul' a b := by rw [← MulOpposite.op_mul, ← map_mul, mul_comm b a]
  map_zero' := by simp
  map_add' a b := by rw [map_add, MulOpposite.op_add]
  commutes' c := by rw [MulOpposite.algebraMap_apply, ← CAlgHom_apply, AlgHom.commutes]

private lemma adjointOpBase_apply (r : R) :
    adjointOpBase (d := d) r = MulOpposite.op (C r) :=
  rfl

private lemma adjointOp_rel (r : R) :
    (MulOpposite.op (-D) : (DiffOp K R d)ᵐᵒᵖ) * adjointOpBase r =
      adjointOpBase (AlgHom.id K R r) * MulOpposite.op (-D) +
        adjointOpBase (toSigmaDeriv d r) :=
  MulOpposite.unop_injective <| by
    simp only [adjointOpBase_apply, MulOpposite.unop_add, MulOpposite.unop_mul,
      MulOpposite.unop_op, AlgHom.id_apply, toSigmaDeriv_apply]
    rw [neg_mul, D_mul_C, mul_neg]
    abel

private def adjointOpAlgHom : DiffOp K R d →ₐ[K] (DiffOp K R d)ᵐᵒᵖ :=
  TauCeti.OreExtension.liftAlgHom adjointOpBase (MulOpposite.op (-D)) adjointOp_rel

private lemma neg_D_pow_mul_C (n : ℕ) (r : R) :
    ((-D : DiffOp K R d) ^ n) * C r = (-1 : R) ^ n • (D ^ n * C r : DiffOp K R d) := by
  have hcomm : Commute (-1 : DiffOp K R d) D := by
    rw [Commute, SemiconjBy, neg_mul, mul_neg, one_mul, mul_one]
  rw [show (-D : DiffOp K R d) = (-1 : DiffOp K R d) * D by rw [neg_one_mul], hcomm.mul_pow]
  have hneg1 : (-1 : DiffOp K R d) ^ n = C ((-1 : R) ^ n) := by
    rw [map_pow, map_neg, map_one]
  have hsmul :
      ((-1 : R) ^ n) • (D ^ n * C r : DiffOp K R d) = C ((-1 : R) ^ n) * (D ^ n * C r) := by
    ext m
    rw [coeff_def,
      TauCeti.OreExtension.coeff_smul (k := K) (σ := AlgHom.id K R) (δ := toSigmaDeriv d),
      smul_eq_mul, coeff_def, C_def, C_def,
      TauCeti.OreExtension.coeff_C_mul (k := K) (σ := AlgHom.id K R) (δ := toSigmaDeriv d)]
  rw [hneg1, mul_assoc, hsmul]

private lemma adjoint_eq_unop_adjointOpAlgHom (P : DiffOp K R d) :
    P.adjoint = (adjointOpAlgHom P).unop := by
  conv_lhs => rw [← P.sum_C_mul_D_pow_eq]
  conv_rhs => rw [← P.sum_C_mul_D_pow_eq]
  rw [map_sum]
  have hunop :
      (∑ x ∈ P.toFinsupp.support,
          adjointOpAlgHom ((C (P.coeff x) : DiffOp K R d) * D ^ x)).unop =
        ∑ x ∈ P.toFinsupp.support,
          (adjointOpAlgHom ((C (P.coeff x) : DiffOp K R d) * D ^ x)).unop := by
    induction P.toFinsupp.support using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, MulOpposite.unop_add, ih, Finset.sum_insert ha]
  rw [hunop]
  have hadj :
      (∑ x ∈ P.toFinsupp.support, ((C (P.coeff x) : DiffOp K R d) * D ^ x)).adjoint =
        ∑ x ∈ P.toFinsupp.support, ((C (P.coeff x) : DiffOp K R d) * D ^ x).adjoint := by
    induction P.toFinsupp.support using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, adjoint_add, ih, Finset.sum_insert ha]
  rw [hadj]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [adjoint_C_mul_D_pow, map_mul, map_pow]
  have hC :
      adjointOpAlgHom (C (P.coeff n) : DiffOp K R d) = MulOpposite.op (C (P.coeff n)) := by
    rw [adjointOpAlgHom, C_def,
      TauCeti.OreExtension.liftAlgHom_C
        adjointOpBase (MulOpposite.op (-D)) (adjointOp_rel (K := K) (d := d)) (P.coeff n),
      adjointOpBase_apply, C_def]
  have hD : adjointOpAlgHom (D : DiffOp K R d) = MulOpposite.op (-D) :=
    TauCeti.OreExtension.liftAlgHom_X
      adjointOpBase (MulOpposite.op (-D)) (adjointOp_rel (K := K) (d := d))
  rw [hC, hD, ← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.unop_op,
    neg_D_pow_mul_C (K := K) (d := d)]

/-- Multiplicative anti-homomorphism property $(P Q)^\dagger = Q^\dagger P^\dagger$. -/
theorem adjoint_mul (P Q : DiffOp K R d) : (P * Q).adjoint = Q.adjoint * P.adjoint := by
  rw [adjoint_eq_unop_adjointOpAlgHom, adjoint_eq_unop_adjointOpAlgHom,
    adjoint_eq_unop_adjointOpAlgHom, map_mul, MulOpposite.unop_mul]

@[simp]
theorem adjoint_neg (P : DiffOp K R d) : (-P).adjoint = -P.adjoint := by
  rw [adjoint_eq_unop_adjointOpAlgHom, adjoint_eq_unop_adjointOpAlgHom, map_neg,
    MulOpposite.unop_neg]

@[simp]
theorem adjoint_sub (P Q : DiffOp K R d) : (P - Q).adjoint = P.adjoint - Q.adjoint := by
  rw [sub_eq_add_neg, adjoint_add, adjoint_neg, ← sub_eq_add_neg]

/-- Involution property $(P^\dagger)^\dagger = P$ of the formal adjoint. -/
@[simp]
theorem adjoint_adjoint (P : DiffOp K R d) : P.adjoint.adjoint = P := by
  induction P using TauCeti.OreExtension.induction_on_mul with
  | C r =>
    rw [← C_def, adjoint_C, adjoint_C]
  | X =>
    rw [← D_def, adjoint_D, adjoint_neg, adjoint_D, neg_neg]
  | add P Q ihP ihQ =>
    rw [adjoint_add, adjoint_add, ihP, ihQ]
  | mul P Q ihP ihQ =>
    rw [adjoint_mul, adjoint_mul, ihP, ihQ]

end Adjoint

end DiffOp

/-! ### 2. Polynomial and rational differential operators -/

section PolyAndRatFunc

/-- The canonical formal derivative $d/dX$ on $K[X]$ as a $K$-derivation. -/
def polyDeriv (K : Type*) [CommRing K] : Derivation K K[X] K[X] :=
  Polynomial.derivative'

theorem polyDeriv_def (K : Type*) [CommRing K] :
    polyDeriv K = Polynomial.derivative' :=
  rfl

@[simp, grind =]
theorem polyDeriv_apply (K : Type*) [CommRing K] (p : K[X]) :
    polyDeriv K p = p.derivative :=
  rfl

/-- The ring $K[X]\langle \partial_X \rangle$ of differential operators with polynomial
coefficients. -/
abbrev Polynomial.DiffOp (K : Type*) [CommRing K] : Type _ :=
  _root_.DiffOp K K[X] (polyDeriv K)

/-- The canonical formal derivative $d/dX$ on $K(X)$ as a $K$-derivation wrapping
`RatFunc.deriv`. -/
def ratFuncDeriv (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) where
  toFun := fun f : RatFunc K ↦ RatFunc.deriv f
  map_add' := fun f g ↦ RatFunc.deriv_add f g
  map_smul' := fun c f ↦ RatFunc.deriv_smul c f
  map_one_eq_zero' := RatFunc.deriv_one
  leibniz' := fun f g ↦ by
    change RatFunc.deriv (f * g) = f • RatFunc.deriv g + g • RatFunc.deriv f
    rw [RatFunc.deriv_mul, smul_eq_mul, smul_eq_mul, mul_comm (RatFunc.deriv f) g, add_comm]

@[simp, grind =]
theorem ratFuncDeriv_apply (K : Type*) [Field K] (f : RatFunc K) :
    ratFuncDeriv K f = RatFunc.deriv f :=
  rfl

/-- The ring $K(X)\langle \partial_X \rangle$ of differential operators with rational-function
coefficients. -/
abbrev RatFunc.DiffOp (K : Type*) [Field K] : Type _ :=
  _root_.DiffOp K (RatFunc K) (ratFuncDeriv K)

end PolyAndRatFunc

namespace Polynomial.DiffOp

variable {K : Type*} [Field K]

/-- Canonical $K$-algebra embedding `Polynomial.DiffOp K →ₐ[K] RatFunc.DiffOp K` induced by
$K[X] \hookrightarrow K(X)$. -/
def toRatFunc : Polynomial.DiffOp K →ₐ[K] RatFunc.DiffOp K :=
  _root_.DiffOp.mapAlgHom (IsScalarTower.toAlgHom K K[X] (RatFunc K)) fun p ↦ by
    simp [RatFunc.deriv_algebraMap]

@[simp]
theorem toRatFunc_C (p : K[X]) :
    toRatFunc (_root_.DiffOp.C p : Polynomial.DiffOp K) =
      _root_.DiffOp.C (algebraMap K[X] (RatFunc K) p) :=
  _root_.DiffOp.mapAlgHom_C _ _ p

@[simp]
theorem toRatFunc_D :
    toRatFunc (_root_.DiffOp.D : Polynomial.DiffOp K) = _root_.DiffOp.D :=
  _root_.DiffOp.mapAlgHom_D _ _

@[simp]
theorem toRatFunc_monomial (n : ℕ) (p : K[X]) :
    toRatFunc (_root_.DiffOp.monomial n p : Polynomial.DiffOp K) =
      _root_.DiffOp.monomial n (algebraMap K[X] (RatFunc K) p) :=
  _root_.DiffOp.mapAlgHom_monomial _ _ n p

@[simp]
theorem coeff_toRatFunc (P : Polynomial.DiffOp K) (n : ℕ) :
    (toRatFunc P).coeff n = algebraMap K[X] (RatFunc K) (P.coeff n) :=
  _root_.DiffOp.coeff_mapAlgHom _ _ P n

/-- `Polynomial.DiffOp.toRatFunc` is injective. -/
theorem toRatFunc_injective : Function.Injective (toRatFunc (K := K)) :=
  _root_.DiffOp.mapAlgHom_injective _ _ (RatFunc.algebraMap_injective K)

/-- Compatibility of `Polynomial.DiffOp.toRatFunc` with the canonical differential actions on
$K[X]$ and $K(X)$. -/
theorem act_toRatFunc (P : Polynomial.DiffOp K) (p : K[X]) :
    (toRatFunc P).act (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (P.act p) :=
  _root_.DiffOp.act_mapAlgHom (IsScalarTower.toAlgHom K K[X] (RatFunc K))
    (fun q ↦ by simp [RatFunc.deriv_algebraMap]) P p

end Polynomial.DiffOp

/-! ### 3. Laurent series at infinity ($X = z^{-1}$) and action on $K((1/z))$ -/

namespace RatFunc

section LaurentInfBridge

private lemma single_neg_one_pow (K : Type*) [CommRing K] (n : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : K)) ^ n = HahnSeries.single (-(n : ℤ)) (1 : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one, Nat.cast_succ, neg_add]

private lemma coeff_aeval_single_neg_one (K : Type*) [CommRing K] (p : K[X]) (m : ℤ) :
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K)) p).coeff m =
      if m ≤ 0 then p.coeff (-m).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    split_ifs <;> simp only [Polynomial.coeff_add, add_zero]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, single_neg_one_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single]
    by_cases hm : m = -(n : ℤ)
    · subst hm
      rw [ite_eq_left rfl, ite_eq_left (by omega), show (-(-(n : ℤ))).toNat = n by omega,
        Polynomial.coeff_monomial_same]
    · rw [ite_eq_right hm]
      split_ifs
      · exact (Polynomial.coeff_monomial_of_ne c (by omega)).symm
      · rfl

/-- Injectivity of `Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K))` on $K[X]$, proved by
inspecting the coefficient at $-(p.\mathrm{natDegree})$. -/
theorem aeval_single_neg_one_injective (K : Type*) [Field K] :
    Function.Injective
      (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K)) : K[X] →ₐ[K] K⸨X⸩) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
  by_contra hp_ne
  have hcoeff := congrArg (fun w : K⸨X⸩ ↦ w.coeff (-(p.natDegree : ℤ))) hp
  rw [coeff_aeval_single_neg_one, ite_eq_left (by omega),
    show (-(-(p.natDegree : ℤ))).toNat = p.natDegree by omega, HahnSeries.coeff_zero] at hcoeff
  exact p.leadingCoeff_ne_zero.mpr hp_ne hcoeff

/-- Restriction of `RatFunc.toLaurentInf K` to $K[X]$ coincides with evaluation at
$X^{-1} = \mathrm{single}(-1)(1)$. -/
theorem toLaurentInf_algebraMap_eq_aeval (K : Type*) [Field K] (p : K[X]) :
    RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) p) =
      Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K)) p := by
  ext m
  rw [RatFunc.coeff_toLaurentInf_poly, coeff_aeval_single_neg_one]

/-- `RatFunc.toLaurentInf K` agrees with `IsFractionRing.liftAlgHom` applied to
`Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K))`. -/
theorem toLaurentInf_eq_liftAlgHom (K : Type*) [Field K] :
    RatFunc.toLaurentInf K = IsFractionRing.liftAlgHom (aeval_single_neg_one_injective K) := by
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := K[X])
  intro p
  change RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) p) =
    IsFractionRing.lift (aeval_single_neg_one_injective K) (algebraMap K[X] (RatFunc K) p)
  rw [IsFractionRing.lift_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    toLaurentInf_algebraMap_eq_aeval]

/-- The underlying ring homomorphism of `RatFunc.toLaurentInf K` agrees with
`IsFractionRing.lift` applied to `Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K))`. -/
theorem toLaurentInf_toRingHom_eq_lift (K : Type*) [Field K] :
    (RatFunc.toLaurentInf K).toRingHom =
      IsFractionRing.lift (aeval_single_neg_one_injective K) := by
  rw [toLaurentInf_eq_liftAlgHom, IsFractionRing.liftAlgHom_toRingHom]

end LaurentInfBridge

end RatFunc

namespace LaurentSeries

/-- Coordinate derivation $\partial_z = -X^2 \frac{d}{dX}$ on $K((X))$ ($z = X^{-1}$) as a
`Derivation K K⸨X⸩ K⸨X⸩` compatible with `Algebra K K⸨X⸩`. -/
noncomputable def dzDerivation (K : Type*) [CommRing K] :
    @Derivation K K⸨X⸩ K⸨X⸩ CommRing.toCommSemiring CommRing.toCommSemiring
      CommRing.toCommSemiring.toAddCommMonoid inferInstance Semiring.toModule
      Algebra.toModule :=
  @Derivation.mk K K⸨X⸩ K⸨X⸩ CommRing.toCommSemiring CommRing.toCommSemiring
    CommRing.toCommSemiring.toAddCommMonoid inferInstance Semiring.toModule
    Algebra.toModule
    (@LinearMap.mk K K CommRing.toCommSemiring.toSemiring CommRing.toCommSemiring.toSemiring
      (RingHom.id K) K⸨X⸩ K⸨X⸩ CommRing.toCommSemiring.toAddCommMonoid
      CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule Algebra.toModule
      ⟨dzLinearMap K, (dzLinearMap K).map_add⟩
      (fun c f ↦ by
        change dzLinearMap K (algebraMap K K⸨X⸩ c * f) =
          algebraMap K K⸨X⸩ c * dzLinearMap K f
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, (dzLinearMap K).map_smul]))
    dzLinearMap_one
    fun f g ↦ by
      change dzLinearMap K (f * g) = f * dzLinearMap K g + g * dzLinearMap K f
      rw [dzLinearMap_mul, add_comm, mul_comm (dzLinearMap K f) g]

@[simp, grind =]
theorem dzDerivation_apply (K : Type*) [CommRing K] (f : K⸨X⸩) :
    dzDerivation K f = dzLinearMap K f :=
  rfl

end LaurentSeries

namespace RatFunc

section DzCompatibility

private lemma dzLinearMap_inv {K : Type*} [Field K] (v : K⸨X⸩) :
    LaurentSeries.dzLinearMap K v⁻¹ = -LaurentSeries.dzLinearMap K v / v ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hmul : LaurentSeries.dzLinearMap K (v * v⁻¹) = 0 := by
    rw [mul_inv_cancel₀ hv, LaurentSeries.dzLinearMap_one]
  rw [LaurentSeries.dzLinearMap_mul] at hmul
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  rw [eq_div_iff hv2]
  calc LaurentSeries.dzLinearMap K v⁻¹ * v ^ 2
      = v * (v * LaurentSeries.dzLinearMap K v⁻¹) := by ring
    _ = v * (-LaurentSeries.dzLinearMap K v * v⁻¹) := by
        congr 1
        linear_combination hmul
    _ = -(v * v⁻¹) * LaurentSeries.dzLinearMap K v := by ring
    _ = -LaurentSeries.dzLinearMap K v := by rw [mul_inv_cancel₀ hv, neg_one_mul]

private lemma dzLinearMap_div {K : Type*} [Field K] (u v : K⸨X⸩) :
    LaurentSeries.dzLinearMap K (u / v) =
      (LaurentSeries.dzLinearMap K u * v - u * LaurentSeries.dzLinearMap K v) / v ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    simp
  rw [div_eq_mul_inv, LaurentSeries.dzLinearMap_mul, dzLinearMap_inv]
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  rw [eq_div_iff hv2]
  calc (LaurentSeries.dzLinearMap K u * v⁻¹ + u * (-LaurentSeries.dzLinearMap K v / v ^ 2)) *
        v ^ 2
      = LaurentSeries.dzLinearMap K u * (v * v⁻¹) * v +
          u * ((-LaurentSeries.dzLinearMap K v / v ^ 2) * v ^ 2) := by ring
    _ = LaurentSeries.dzLinearMap K u * v - u * LaurentSeries.dzLinearMap K v := by
        rw [mul_inv_cancel₀ hv, mul_one, div_mul_cancel₀ _ hv2]
        ring

private lemma toLaurentInf_smul' {K : Type*} [Field K] (c : K) (f : RatFunc K) :
    RatFunc.toLaurentInf K (c • f) = c • RatFunc.toLaurentInf K f := by
  rw [RatFunc.smul_eq_C_mul, map_mul, RatFunc.toLaurentInf_C, HahnSeries.C_mul_eq_smul]

private lemma dzLinearMap_toLaurentInf_X_pow {K : Type*} [Field K] (n : ℕ) :
    LaurentSeries.dzLinearMap K (RatFunc.toLaurentInf K ((RatFunc.X : RatFunc K) ^ n)) =
      RatFunc.toLaurentInf K (RatFunc.deriv ((RatFunc.X : RatFunc K) ^ n)) := by
  rw [RatFunc.toLaurentInf_X_pow, LaurentSeries.dzLinearMap_single (n : ℤ), RatFunc.deriv_pow,
    RatFunc.deriv_X, mul_one, ← map_natCast RatFunc.C, ← RatFunc.smul_eq_C_mul,
    toLaurentInf_smul', RatFunc.toLaurentInf_X_pow]
  rcases n with _ | m
  · simp
  · rw [Nat.cast_succ, show ((m : ℤ) + 1 - 1) = (m : ℤ) by omega]
    simp

private lemma dzLinearMap_toLaurentInf_poly {K : Type*} [Field K] (p : K[X]) :
    LaurentSeries.dzLinearMap K (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) p)) =
      RatFunc.toLaurentInf K (RatFunc.deriv (algebraMap K[X] (RatFunc K) p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, RatFunc.deriv_add, map_add]
  | monomial n c =>
    rw [RatFunc.algebraMap_monomial, ← RatFunc.smul_eq_C_mul, toLaurentInf_smul', map_smul,
      dzLinearMap_toLaurentInf_X_pow, RatFunc.deriv_smul, toLaurentInf_smul']

/-- The embedding at infinity `RatFunc.toLaurentInf K` intertwines `RatFunc.deriv` with the
coordinate derivation `LaurentSeries.dzLinearMap K` ($\partial_z = -X^2 \frac{d}{dX}$). -/
theorem dzLinearMap_toLaurentInf {K : Type*} [Field K] (f : RatFunc K) :
    LaurentSeries.dzLinearMap K (RatFunc.toLaurentInf K f) =
      RatFunc.toLaurentInf K (RatFunc.deriv f) := by
  conv_lhs => rw [← f.num_div_denom]
  conv_rhs => rw [← f.num_div_denom]
  rw [map_div₀, dzLinearMap_div, dzLinearMap_toLaurentInf_poly, dzLinearMap_toLaurentInf_poly,
    RatFunc.deriv_div', map_div₀, map_sub, map_mul, map_mul, map_pow]

/-- `RatFunc.toLaurentInf K` intertwines `RatFunc.deriv` with `LaurentSeries.dzDerivation K`. -/
theorem dzDerivation_toLaurentInf {K : Type*} [Field K] (f : RatFunc K) :
    LaurentSeries.dzDerivation K (RatFunc.toLaurentInf K f) =
      RatFunc.toLaurentInf K (RatFunc.deriv f) :=
  dzLinearMap_toLaurentInf f

end DzCompatibility

end RatFunc

namespace RatFunc.DiffOp

variable {K : Type*} [Field K]

/-- Canonical $K$-algebra embedding of rational differential operators `RatFunc.DiffOp K` into
differential operators over formal Laurent series at infinity `K((X))` ($X = z^{-1}$). -/
def toLaurentInf :
    RatFunc.DiffOp K →ₐ[K] _root_.DiffOp K K⸨X⸩ (LaurentSeries.dzDerivation K) :=
  _root_.DiffOp.mapAlgHom (RatFunc.toLaurentInf K) fun f ↦
    (RatFunc.dzDerivation_toLaurentInf f).symm

@[simp]
theorem toLaurentInf_C (f : RatFunc K) :
    toLaurentInf (_root_.DiffOp.C f : RatFunc.DiffOp K) =
      _root_.DiffOp.C (RatFunc.toLaurentInf K f) :=
  _root_.DiffOp.mapAlgHom_C _ _ f

@[simp]
theorem toLaurentInf_D :
    toLaurentInf (_root_.DiffOp.D : RatFunc.DiffOp K) = _root_.DiffOp.D :=
  _root_.DiffOp.mapAlgHom_D _ _

/-- `RatFunc.DiffOp.toLaurentInf` is injective. -/
theorem toLaurentInf_injective : Function.Injective (toLaurentInf (K := K)) :=
  _root_.DiffOp.mapAlgHom_injective _ _ (RatFunc.toLaurentInf_injective K)

/-- Canonical action of a rational differential operator $P \in \mathrm{RatFunc.DiffOp}(K)$ on a
formal Laurent series $w \in K((X))$ ($X = z^{-1}$). -/
def actLaurent (P : RatFunc.DiffOp K) (w : K⸨X⸩) : K⸨X⸩ :=
  (toLaurentInf P).act w

theorem actLaurent_def (P : RatFunc.DiffOp K) (w : K⸨X⸩) :
    actLaurent P w = (toLaurentInf P).act w :=
  rfl

@[simp]
theorem actLaurent_C (f : RatFunc K) (w : K⸨X⸩) :
    actLaurent (_root_.DiffOp.C f : RatFunc.DiffOp K) w = RatFunc.toLaurentInf K f * w := by
  rw [actLaurent_def, toLaurentInf_C, _root_.DiffOp.act_C]

@[simp]
theorem actLaurent_D (w : K⸨X⸩) :
    actLaurent (_root_.DiffOp.D : RatFunc.DiffOp K) w = LaurentSeries.dzLinearMap K w := by
  rw [actLaurent_def, toLaurentInf_D, _root_.DiffOp.act_D, LaurentSeries.dzDerivation_apply]

@[simp]
theorem actLaurent_D_pow (n : ℕ) (w : K⸨X⸩) :
    actLaurent (_root_.DiffOp.D ^ n : RatFunc.DiffOp K) w =
      (LaurentSeries.dzLinearMap K)^[n] w := by
  have hdz : ⇑(LaurentSeries.dzDerivation K) = ⇑(LaurentSeries.dzLinearMap K) :=
    funext (LaurentSeries.dzDerivation_apply K)
  rw [actLaurent_def, map_pow, toLaurentInf_D, _root_.DiffOp.act_D_pow, hdz]

@[simp]
theorem actLaurent_add (P Q : RatFunc.DiffOp K) (w : K⸨X⸩) :
    actLaurent (P + Q) w = actLaurent P w + actLaurent Q w := by
  simp [actLaurent_def]

private lemma algebra_smul_eq_hahn_smul (c : K) (x : K⸨X⸩) :
    @HSMul.hSMul K K⸨X⸩ K⸨X⸩ (@instHSMul K K⸨X⸩ Algebra.toModule.toSMul) c x = c • x := by
  change algebraMap K K⸨X⸩ c * x = c • x
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

@[simp]
theorem actLaurent_smul (c : K) (P : RatFunc.DiffOp K) (w : K⸨X⸩) :
    actLaurent (c • P) w = c • actLaurent P w := by
  rw [actLaurent_def, map_smul, _root_.DiffOp.act_smul, algebra_smul_eq_hahn_smul]
  rfl

@[simp]
theorem actLaurent_mul (P Q : RatFunc.DiffOp K) (w : K⸨X⸩) :
    actLaurent (P * Q) w = actLaurent P (actLaurent Q w) := by
  simp [actLaurent_def]

@[simp]
theorem actLaurent_one (w : K⸨X⸩) :
    actLaurent (1 : RatFunc.DiffOp K) w = w := by
  simp [actLaurent_def]

@[simp]
theorem actLaurent_zero (w : K⸨X⸩) :
    actLaurent (0 : RatFunc.DiffOp K) w = 0 := by
  simp [actLaurent_def]

/-- Compatibility of `RatFunc.DiffOp.actLaurent` with `DiffOp.act` on $K(X)$ along
`RatFunc.toLaurentInf K`. -/
theorem actLaurent_toLaurentInf (P : RatFunc.DiffOp K) (f : RatFunc K) :
    P.actLaurent (RatFunc.toLaurentInf K f) = RatFunc.toLaurentInf K (P.act f) :=
  _root_.DiffOp.act_mapAlgHom _ _ P f

end RatFunc.DiffOp

namespace Polynomial.DiffOp

variable {K : Type*} [Field K]

/-- Canonical $K$-algebra embedding of polynomial differential operators `Polynomial.DiffOp K`
into differential operators over $K((X))$ ($X = z^{-1}$). -/
def toLaurentInf :
    Polynomial.DiffOp K →ₐ[K] _root_.DiffOp K K⸨X⸩ (LaurentSeries.dzDerivation K) :=
  RatFunc.DiffOp.toLaurentInf.comp toRatFunc

/-- Canonical action of `Polynomial.DiffOp K` on $K((X))$ ($X = z^{-1}$). -/
def actLaurent (P : Polynomial.DiffOp K) (w : K⸨X⸩) : K⸨X⸩ :=
  (toRatFunc P).actLaurent w

@[simp]
theorem actLaurent_eq (P : Polynomial.DiffOp K) (w : K⸨X⸩) :
    P.actLaurent w = (toRatFunc P).actLaurent w :=
  rfl

theorem toLaurentInf_act_eq (P : Polynomial.DiffOp K) (w : K⸨X⸩) :
    (toLaurentInf P).act w = RatFunc.DiffOp.actLaurent (toRatFunc P) w :=
  rfl

private lemma mul_mem_polarCutoffSubmodule_one {f g : K⸨X⸩}
    (hf : f ∈ LaurentSeries.polarCutoffSubmodule K K 1)
    (hg : g ∈ LaurentSeries.polarCutoffSubmodule K K 1) :
    f * g ∈ LaurentSeries.polarCutoffSubmodule K K 1 := by
  intro n hn
  by_contra hne
  obtain ⟨i, hi, j, hj, hij⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hne)
  have hi0 : i < 1 := by_contra fun hi' ↦ hi (hf i (not_lt.mp hi'))
  have hj0 : j < 1 := by_contra fun hj' ↦ hj (hg j (not_lt.mp hj'))
  omega

/-- Every polynomial differential operator $P \in \mathrm{Polynomial.DiffOp}(K)$ preserves the
holomorphic polynomial submodule $K[z] = \mathrm{polarCutoffSubmodule}\; K\; K\; 1 \subset K((X))$
under `RatFunc.DiffOp.actLaurent`. -/
theorem actLaurent_mem_polarCutoffSubmodule_one (P : Polynomial.DiffOp K) {w : K⸨X⸩}
    (hw : w ∈ LaurentSeries.polarCutoffSubmodule K K 1) :
    RatFunc.DiffOp.actLaurent (toRatFunc P) w ∈ LaurentSeries.polarCutoffSubmodule K K 1 := by
  induction P using TauCeti.OreExtension.induction_on_mul generalizing w with
  | C p =>
    rw [← _root_.DiffOp.C_def, toRatFunc_C, RatFunc.DiffOp.actLaurent_C]
    exact mul_mem_polarCutoffSubmodule_one
      (RatFunc.toLaurentInf_poly_mem_polarCutoffSubmodule_one K p) hw
  | X =>
    rw [← _root_.DiffOp.D_def, toRatFunc_D, RatFunc.DiffOp.actLaurent_D]
    exact LaurentSeries.dzLinearMap_mem_polarCutoffSubmodule_one hw
  | add P Q ihP ihQ =>
    rw [map_add, RatFunc.DiffOp.actLaurent_add]
    exact Submodule.add_mem _ (ihP hw) (ihQ hw)
  | mul P Q ihP ihQ =>
    rw [map_mul, RatFunc.DiffOp.actLaurent_mul]
    exact ihP (ihQ hw)

/-- Every polynomial differential operator $P \in \mathrm{Polynomial.DiffOp}(K)$ preserves
$K[z] = \mathrm{polarCutoffSubmodule}\; K\; K\; 1 \subset K((X))$ under
`Polynomial.DiffOp.toLaurentInf`. -/
theorem toLaurentInf_act_mem_polarCutoffSubmodule_one (P : Polynomial.DiffOp K) {w : K⸨X⸩}
    (hw : w ∈ LaurentSeries.polarCutoffSubmodule K K 1) :
    (toLaurentInf P).act w ∈ LaurentSeries.polarCutoffSubmodule K K 1 :=
  actLaurent_mem_polarCutoffSubmodule_one P hw

end Polynomial.DiffOp

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-commutativity witness in `Polynomial.DiffOp ℚ`: $\partial_X X \ne X \partial_X$. -/
theorem Polynomial.DiffOp.D_mul_C_X_ne_rat :
    (_root_.DiffOp.D : Polynomial.DiffOp ℚ) * _root_.DiffOp.C Polynomial.X ≠
      _root_.DiffOp.C Polynomial.X * _root_.DiffOp.D := by
  intro h
  have h1 := congrArg (fun P : Polynomial.DiffOp ℚ ↦ P.coeff 0) h
  rw [_root_.DiffOp.D_mul_C] at h1
  simp at h1

/-- Formal adjoint and differential action witness in `Polynomial.DiffOp ℚ`:
$(X \partial_X)^\dagger = -\partial_X X$ and $(X \partial_X)(X^2) = 2 X^2$. -/
theorem Polynomial.DiffOp.adjoint_X_mul_D_rat :
    ((_root_.DiffOp.C Polynomial.X : Polynomial.DiffOp ℚ) * _root_.DiffOp.D).adjoint =
      -_root_.DiffOp.D * _root_.DiffOp.C Polynomial.X ∧
      ((_root_.DiffOp.C Polynomial.X : Polynomial.DiffOp ℚ) * _root_.DiffOp.D).act
        (Polynomial.X ^ 2) = 2 * Polynomial.X ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := _root_.DiffOp.adjoint_C_mul_D_pow (d := polyDeriv ℚ) (Polynomial.X : ℚ[X]) 1
    simpa [neg_mul] using h
  · rw [_root_.DiffOp.act_mul, _root_.DiffOp.act_D, _root_.DiffOp.act_C, polyDeriv_apply,
      Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
    ring

private lemma actLaurent_X_sq_mul_D_witness (K : Type*) [Field K] :
    let P : Polynomial.DiffOp K := _root_.DiffOp.C (Polynomial.X ^ 2) * _root_.DiffOp.D
    let w : K⸨X⸩ := HahnSeries.single (-3 : ℤ) (1 : K)
    w ∈ LaurentSeries.polarCutoffSubmodule K K 1 ∧
      RatFunc.DiffOp.actLaurent (Polynomial.DiffOp.toRatFunc P) w =
        (3 : K) • HahnSeries.single (-4 : ℤ) (1 : K) ∧
      RatFunc.DiffOp.actLaurent (Polynomial.DiffOp.toRatFunc P) w ∈
        LaurentSeries.polarCutoffSubmodule K K 1 := by
  intro P w
  have hw : w ∈ LaurentSeries.polarCutoffSubmodule K K 1 :=
    LaurentSeries.single_mem_polarCutoffSubmodule (by omega) (1 : K)
  refine ⟨hw, ?_, Polynomial.DiffOp.actLaurent_mem_polarCutoffSubmodule_one P hw⟩
  rw [map_mul, Polynomial.DiffOp.toRatFunc_C, Polynomial.DiffOp.toRatFunc_D,
    RatFunc.DiffOp.actLaurent_mul, RatFunc.DiffOp.actLaurent_D, RatFunc.DiffOp.actLaurent_C]
  have hdz : LaurentSeries.dzLinearMap K (HahnSeries.single (-3 : ℤ) (1 : K)) =
      (3 : K) • HahnSeries.single (-2 : ℤ) (1 : K) := by
    simp [LaurentSeries.dzLinearMap_single]
  have hX2 : RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.X ^ 2)) =
      HahnSeries.single (-2 : ℤ) (1 : K) := by
    rw [map_pow, RatFunc.algebraMap_X]
    exact RatFunc.toLaurentInf_X_pow K 2
  rw [hdz, hX2, mul_smul_comm, HahnSeries.single_mul_single, one_mul]
  norm_num

/-- Positive witness for preservation of $K[z] = \mathrm{polarCutoffSubmodule}\; \mathbb{Q}\;
\mathbb{Q}\; 1$ by `Polynomial.DiffOp ℚ`: $(X^2 \partial_X)(z^3) = 3 z^4 \in \mathbb{Q}[z]$. -/
theorem Polynomial.DiffOp.actLaurent_mem_polarCutoffSubmodule_one_witness_rat :
    let P : Polynomial.DiffOp ℚ := _root_.DiffOp.C (Polynomial.X ^ 2) * _root_.DiffOp.D
    let w : ℚ⸨X⸩ := HahnSeries.single (-3 : ℤ) (1 : ℚ)
    w ∈ LaurentSeries.polarCutoffSubmodule ℚ ℚ 1 ∧
      RatFunc.DiffOp.actLaurent (Polynomial.DiffOp.toRatFunc P) w =
        (3 : ℚ) • HahnSeries.single (-4 : ℤ) (1 : ℚ) ∧
      RatFunc.DiffOp.actLaurent (Polynomial.DiffOp.toRatFunc P) w ∈
        LaurentSeries.polarCutoffSubmodule ℚ ℚ 1 :=
  actLaurent_X_sq_mul_D_witness ℚ

/-- Sharpness witness for `Polynomial.DiffOp.actLaurent_mem_polarCutoffSubmodule_one`: the
non-polynomial operator $X^{-1} \in \mathrm{RatFunc.DiffOp}(K)$ maps $1 \in K[z]$
to $X = z^{-1} \notin K[z]$. -/
theorem RatFunc.DiffOp.inv_X_actLaurent_notMem_polarCutoffSubmodule_one (K : Type*) [Field K] :
    (1 : K⸨X⸩) ∈ LaurentSeries.polarCutoffSubmodule K K 1 ∧
      RatFunc.DiffOp.actLaurent
        (_root_.DiffOp.C (RatFunc.X⁻¹ : RatFunc K) : RatFunc.DiffOp K) (1 : K⸨X⸩) ∉
        LaurentSeries.polarCutoffSubmodule K K 1 := by
  refine ⟨LaurentSeries.single_mem_polarCutoffSubmodule (by omega) (1 : K), ?_⟩
  rw [RatFunc.DiffOp.actLaurent_C, mul_one, RatFunc.toLaurentInf_inv_X,
    LaurentSeries.single_mem_polarCutoffSubmodule_iff]
  norm_num

end Witnesses
