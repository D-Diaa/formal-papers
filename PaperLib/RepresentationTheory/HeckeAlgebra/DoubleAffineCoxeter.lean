module

public import PaperLib.RepresentationTheory.HeckeAlgebra.DoubleAffineHecke

/-!
# Coxeter Presentation and Bernstein Isomorphism for Type-$GL_N$ Double Affine Hecke Algebras

We establish the Coxeter presentation `DoubleAffineHeckeCoxeter N R q tHalf` for `N ≥ 1`
(`[NeZero N]`), construct the dual Bernstein Laurent elements `y i` and `yInv i` inside
`DoubleAffineHeckeCoxeter`, prove all Bernstein relations (quadratic/braid, commutation, action,
cross relation, and product centralities), and prove the canonical $R$-algebra isomorphism
`DoubleAffineHeckeCoxeter.bernsteinEquivCoxeter` between `DoubleAffineHeckeAlgebra N R q tHalf`
and `DoubleAffineHeckeCoxeter N R q tHalf`.

## Main declarations

- `DoubleAffineHeckeCoxeter`, `DoubleAffineHeckeCoxeter.Gen`, `DoubleAffineHeckeCoxeter.Rel`,
  `DoubleAffineHeckeCoxeter.T`, `DoubleAffineHeckeCoxeter.X`, `DoubleAffineHeckeCoxeter.XInv`,
  `DoubleAffineHeckeCoxeter.pi`, `DoubleAffineHeckeCoxeter.piInv`,
  `DoubleAffineHeckeCoxeter.XProd`, `DoubleAffineHeckeCoxeter.unitT`,
  `DoubleAffineHeckeCoxeter.unitPi`, `DoubleAffineHeckeCoxeter.lift`,
  `DoubleAffineHeckeCoxeter.hom_ext`: Coxeter presentation and universal property.
- `DoubleAffineHeckeCoxeter.ctVal`, `DoubleAffineHeckeCoxeter.ctInvVal`,
  `DoubleAffineHeckeCoxeter.y`, `DoubleAffineHeckeCoxeter.yInv`,
  `DoubleAffineHeckeCoxeter.yProd`, `DoubleAffineHeckeCoxeter.y_mul_yInv`,
  `DoubleAffineHeckeCoxeter.yInv_mul_y`, `DoubleAffineHeckeCoxeter.TInv_y_TInv`,
  `DoubleAffineHeckeCoxeter.T_y_comm`, `DoubleAffineHeckeCoxeter.y_comm`,
  `DoubleAffineHeckeCoxeter.yInv_one_X_zero_y_one_XInv_zero`,
  `DoubleAffineHeckeCoxeter.yProd_mul_X`, `DoubleAffineHeckeCoxeter.XProd_mul_y`:
  Bernstein dual Laurent generators and defining relations inside `DoubleAffineHeckeCoxeter`.
- `DoubleAffineHeckeCoxeter.bernsteinEquivCoxeter`: $R$-algebra isomorphism
  `DoubleAffineHeckeAlgebra N R q tHalf ≃ₐ[R] DoubleAffineHeckeCoxeter N R q tHalf`.
-/

public section

open DoubleAffineHeckeAlgebra

namespace DoubleAffineHeckeCoxeter

/-- Generators for the Coxeter presentation of the type-$GL_N$ double affine Hecke algebra:
finite Hecke generators `T i`, commuting Laurent generators `X i, XInv i`, and the Coxeter shift
generator `pi, piInv`. -/
inductive Gen (N : ℕ) : Type
  | T : Fin (N - 1) → Gen N
  | X : Fin N → Gen N
  | XInv : Fin N → Gen N
  | pi : Gen N
  | piInv : Gen N
  deriving DecidableEq

/-- Defining Coxeter relations of `DoubleAffineHeckeCoxeter N R q tHalf` on
`FreeAlgebra R (Gen N)` for `[NeZero N]`. -/
inductive Rel (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (q tHalf : Rˣ) :
    FreeAlgebra R (Gen N) → FreeAlgebra R (Gen N) → Prop
  | T_mul_self (i : Fin (N - 1)) :
      Rel N R q tHalf (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T i))
        (((tHalf : R) - ↑tHalf⁻¹) • FreeAlgebra.ι R (.T i) + 1)
  | T_comm {i j : Fin (N - 1)} (h : (i : ℕ) + 2 ≤ j) :
      Rel N R q tHalf (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T j))
        (FreeAlgebra.ι R (.T j) * FreeAlgebra.ι R (.T i))
  | T_braid {i j : Fin (N - 1)} (h : (i : ℕ) + 1 = j) :
      Rel N R q tHalf
        (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T j) * FreeAlgebra.ι R (.T i))
        (FreeAlgebra.ι R (.T j) * FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T j))
  | X_mul_XInv (i : Fin N) :
      Rel N R q tHalf (FreeAlgebra.ι R (.X i) * FreeAlgebra.ι R (.XInv i)) 1
  | XInv_mul_X (i : Fin N) :
      Rel N R q tHalf (FreeAlgebra.ι R (.XInv i) * FreeAlgebra.ι R (.X i)) 1
  | X_comm (i j : Fin N) :
      Rel N R q tHalf (FreeAlgebra.ι R (.X i) * FreeAlgebra.ι R (.X j))
        (FreeAlgebra.ι R (.X j) * FreeAlgebra.ι R (.X i))
  | T_X_T {i : Fin (N - 1)} {i₀ i₁ : Fin N} (h₀ : (i₀ : ℕ) = i) (h₁ : (i₁ : ℕ) = i + 1) :
      Rel N R q tHalf
        (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.X i₀) * FreeAlgebra.ι R (.T i))
        (FreeAlgebra.ι R (.X i₁))
  | T_X_comm {i : Fin (N - 1)} {j : Fin N} (h₀ : (j : ℕ) ≠ i) (h₁ : (j : ℕ) ≠ i + 1) :
      Rel N R q tHalf (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.X j))
        (FreeAlgebra.ι R (.X j) * FreeAlgebra.ι R (.T i))
  | pi_mul_piInv :
      Rel N R q tHalf (FreeAlgebra.ι R .pi * FreeAlgebra.ι R .piInv) 1
  | piInv_mul_pi :
      Rel N R q tHalf (FreeAlgebra.ι R .piInv * FreeAlgebra.ι R .pi) 1
  | pi_mul_X {i₀ i₁ : Fin N} (h : (i₀ : ℕ) + 1 = i₁) :
      Rel N R q tHalf (FreeAlgebra.ι R .pi * FreeAlgebra.ι R (.X i₀))
        (FreeAlgebra.ι R (.X i₁) * FreeAlgebra.ι R .pi)
  | pi_pow_N_mul_X (j : Fin N) :
      Rel N R q tHalf (FreeAlgebra.ι R .pi ^ N * FreeAlgebra.ι R (.X j))
        ((↑q⁻¹ : R) • (FreeAlgebra.ι R (.X j) * FreeAlgebra.ι R .pi ^ N))
  | pi_mul_T {k k₁ : Fin (N - 1)} (h : (k : ℕ) + 1 = k₁) :
      Rel N R q tHalf (FreeAlgebra.ι R .pi * FreeAlgebra.ι R (.T k))
        (FreeAlgebra.ι R (.T k₁) * FreeAlgebra.ι R .pi)
  | pi_pow_N_mul_T (i : Fin (N - 1)) :
      Rel N R q tHalf (FreeAlgebra.ι R .pi ^ N * FreeAlgebra.ι R (.T i))
        (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R .pi ^ N)

end DoubleAffineHeckeCoxeter

/-- The Coxeter presentation of the double affine Hecke algebra $\mathcal{H}_{q, t}(GL_N)$ for
`[NeZero N]`. -/
@[expose] def DoubleAffineHeckeCoxeter (N : ℕ) [NeZero N] (R : Type*) [CommRing R]
    (q tHalf : Rˣ) : Type _ :=
  RingQuot (DoubleAffineHeckeCoxeter.Rel N R q tHalf)

namespace DoubleAffineHeckeCoxeter

section Instances

variable {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {q tHalf : Rˣ}

/-- Ring structure on `DoubleAffineHeckeCoxeter N R q tHalf`. -/
instance instRing : Ring (DoubleAffineHeckeCoxeter N R q tHalf) :=
  inferInstanceAs (Ring (RingQuot (Rel N R q tHalf)))

/-- Inhabited instance on `DoubleAffineHeckeCoxeter N R q tHalf`. -/
instance instInhabited : Inhabited (DoubleAffineHeckeCoxeter N R q tHalf) :=
  inferInstanceAs (Inhabited (RingQuot (Rel N R q tHalf)))

/-- Base-ring algebra structure on `DoubleAffineHeckeCoxeter N R q tHalf` over any commutative
semiring `S` mapping to `R`. Registered at priority `900` matching `RingQuot`. -/
instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (DoubleAffineHeckeCoxeter N R q tHalf) :=
  inferInstanceAs (Algebra S (RingQuot (Rel N R q tHalf)))

/-- Canonical `R`-algebra structure on `DoubleAffineHeckeCoxeter N R q tHalf`. -/
instance instAlgebra : Algebra R (DoubleAffineHeckeCoxeter N R q tHalf) := inferInstance

/-- Scalar tower compatibility for `DoubleAffineHeckeCoxeter N R q tHalf`. -/
instance instIsScalarTower {S T₀ : Type*} [CommSemiring S] [CommSemiring T₀] [SMul S T₀]
    [Algebra S R] [Algebra T₀ R] [IsScalarTower S T₀ R] :
    IsScalarTower S T₀ (DoubleAffineHeckeCoxeter N R q tHalf) :=
  inferInstanceAs (IsScalarTower S T₀ (RingQuot (Rel N R q tHalf)))

/-- Commuting scalar actions on `DoubleAffineHeckeCoxeter N R q tHalf`. -/
instance instSMulCommClass {S T₀ : Type*} [CommSemiring S] [CommSemiring T₀]
    [Algebra S R] [Algebra T₀ R] :
    SMulCommClass S T₀ (DoubleAffineHeckeCoxeter N R q tHalf) :=
  inferInstanceAs (SMulCommClass S T₀ (RingQuot (Rel N R q tHalf)))

end Instances

section Presentation

variable {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {q tHalf : Rˣ}

/-- Quotient `R`-algebra map from `FreeAlgebra R (Gen N)` to `DoubleAffineHeckeCoxeter`. -/
def mkAlgHom : FreeAlgebra R (Gen N) →ₐ[R] DoubleAffineHeckeCoxeter N R q tHalf :=
  RingQuot.mkAlgHom R (Rel N R q tHalf)

lemma mkAlgHom_def :
    (mkAlgHom : FreeAlgebra R (Gen N) →ₐ[R] DoubleAffineHeckeCoxeter N R q tHalf) =
      RingQuot.mkAlgHom R (Rel N R q tHalf) := (rfl)

/-- Finite Hecke generator $T_i$ ($0 \le i < N - 1$) in the Coxeter presentation. -/
def T (i : Fin (N - 1)) : DoubleAffineHeckeCoxeter N R q tHalf :=
  mkAlgHom (FreeAlgebra.ι R (.T i))

/-- Laurent polynomial generator $X_i$ ($0 \le i < N$) in the Coxeter presentation. -/
def X (i : Fin N) : DoubleAffineHeckeCoxeter N R q tHalf :=
  mkAlgHom (FreeAlgebra.ι R (.X i))

/-- Inverse Laurent generator $X_i^{-1}$ ($0 \le i < N$) in the Coxeter presentation. -/
def XInv (i : Fin N) : DoubleAffineHeckeCoxeter N R q tHalf :=
  mkAlgHom (FreeAlgebra.ι R (.XInv i))

/-- Coxeter shift generator $\pi$ in `DoubleAffineHeckeCoxeter`. -/
def pi : DoubleAffineHeckeCoxeter N R q tHalf := mkAlgHom (FreeAlgebra.ι R .pi)

/-- Inverse Coxeter shift generator $\pi^{-1}$ in `DoubleAffineHeckeCoxeter`. -/
def piInv : DoubleAffineHeckeCoxeter N R q tHalf := mkAlgHom (FreeAlgebra.ι R .piInv)

/-- Product $\prod_{i=0}^{N-1} X_i$ in `DoubleAffineHeckeCoxeter`. -/
def XProd : DoubleAffineHeckeCoxeter N R q tHalf :=
  ((List.finRange N).map (X : Fin N → DoubleAffineHeckeCoxeter N R q tHalf)).prod

lemma T_def (i : Fin (N - 1)) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) = mkAlgHom (FreeAlgebra.ι R (.T i)) := (rfl)

lemma X_def (i : Fin N) :
    (X i : DoubleAffineHeckeCoxeter N R q tHalf) = mkAlgHom (FreeAlgebra.ι R (.X i)) := (rfl)

lemma XInv_def (i : Fin N) :
    (XInv i : DoubleAffineHeckeCoxeter N R q tHalf) =
      mkAlgHom (FreeAlgebra.ι R (.XInv i)) := (rfl)

lemma pi_def :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) = mkAlgHom (FreeAlgebra.ι R .pi) := (rfl)

lemma piInv_def :
    (piInv : DoubleAffineHeckeCoxeter N R q tHalf) = mkAlgHom (FreeAlgebra.ι R .piInv) := (rfl)

lemma XProd_def :
    (XProd : DoubleAffineHeckeCoxeter N R q tHalf) = ((List.finRange N).map X).prod := (rfl)

@[simp] theorem mkAlgHom_T (i : Fin (N - 1)) :
    (mkAlgHom (FreeAlgebra.ι R (.T i)) : DoubleAffineHeckeCoxeter N R q tHalf) = T i := (rfl)

@[simp] theorem mkAlgHom_X (i : Fin N) :
    (mkAlgHom (FreeAlgebra.ι R (.X i)) : DoubleAffineHeckeCoxeter N R q tHalf) = X i := (rfl)

@[simp] theorem mkAlgHom_XInv (i : Fin N) :
    (mkAlgHom (FreeAlgebra.ι R (.XInv i)) : DoubleAffineHeckeCoxeter N R q tHalf) = XInv i :=
  (rfl)

@[simp] theorem mkAlgHom_pi :
    (mkAlgHom (FreeAlgebra.ι R .pi) : DoubleAffineHeckeCoxeter N R q tHalf) = pi := (rfl)

@[simp] theorem mkAlgHom_piInv :
    (mkAlgHom (FreeAlgebra.ι R .piInv) : DoubleAffineHeckeCoxeter N R q tHalf) = piInv := (rfl)

private theorem mkAlgHom_rel {a b : FreeAlgebra R (Gen N)} (h : Rel N R q tHalf a b) :
    (mkAlgHom a : DoubleAffineHeckeCoxeter N R q tHalf) = mkAlgHom b :=
  RingQuot.mkAlgHom_rel R h

/-- Quadratic Hecke relation $T_i^2 = (t^{1/2} - t^{-1/2}) T_i + 1$. -/
@[simp] theorem T_mul_self (i : Fin (N - 1)) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * T i =
      ((tHalf : R) - ↑tHalf⁻¹) • T i + 1 := by
  simpa only [map_mul, map_add, map_smul, map_one, mkAlgHom_T] using
    mkAlgHom_rel (Rel.T_mul_self (N := N) (R := R) (q := q) (tHalf := tHalf) i)

/-- Far commutation relation $T_i T_j = T_j T_i$ for $|i - j| \ge 2$. -/
theorem T_comm {i j : Fin (N - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * T j = T j * T i := by
  rcases h with hij | hji
  · simpa only [map_mul, mkAlgHom_T] using
      mkAlgHom_rel (Rel.T_comm (N := N) (R := R) (q := q) (tHalf := tHalf) hij)
  · simpa only [map_mul, mkAlgHom_T] using
      (mkAlgHom_rel (Rel.T_comm (N := N) (R := R) (q := q) (tHalf := tHalf) hji)).symm

/-- Braid relation $T_i T_j T_i = T_j T_i T_j$ for $|i - j| = 1$. -/
theorem T_braid {i j : Fin (N - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * T j * T i = T j * T i * T j := by
  rcases h with hij | hji
  · simpa only [map_mul, mkAlgHom_T] using
      mkAlgHom_rel (Rel.T_braid (N := N) (R := R) (q := q) (tHalf := tHalf) hij)
  · simpa only [map_mul, mkAlgHom_T] using
      (mkAlgHom_rel (Rel.T_braid (N := N) (R := R) (q := q) (tHalf := tHalf) hji)).symm

/-- Right inverse relation $X_i X_i^{-1} = 1$. -/
@[simp] theorem X_mul_XInv (i : Fin N) :
    (X i : DoubleAffineHeckeCoxeter N R q tHalf) * XInv i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_X, mkAlgHom_XInv] using
    mkAlgHom_rel (Rel.X_mul_XInv (N := N) (R := R) (q := q) (tHalf := tHalf) i)

/-- Left inverse relation $X_i^{-1} X_i = 1$. -/
@[simp] theorem XInv_mul_X (i : Fin N) :
    (XInv i : DoubleAffineHeckeCoxeter N R q tHalf) * X i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_X, mkAlgHom_XInv] using
    mkAlgHom_rel (Rel.XInv_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) i)

/-- Pairwise commutativity $X_i X_j = X_j X_i$. -/
theorem X_comm (i j : Fin N) :
    (X i : DoubleAffineHeckeCoxeter N R q tHalf) * X j = X j * X i := by
  simpa only [map_mul, mkAlgHom_X] using
    mkAlgHom_rel (Rel.X_comm (N := N) (R := R) (q := q) (tHalf := tHalf) i j)

/-- Finite Hecke action $T_i X_i T_i = X_{i+1}$. -/
theorem T_X_T {i : Fin (N - 1)} {i₀ i₁ : Fin N} (h₀ : (i₀ : ℕ) = i) (h₁ : (i₁ : ℕ) = i + 1) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * X i₀ * T i = X i₁ := by
  simpa only [map_mul, mkAlgHom_T, mkAlgHom_X] using
    mkAlgHom_rel (Rel.T_X_T (N := N) (R := R) (q := q) (tHalf := tHalf) h₀ h₁)

/-- Commutation $T_i X_j = X_j T_i$ whenever $j \notin \{i, i + 1\}$. -/
theorem T_X_comm {i : Fin (N - 1)} {j : Fin N} (h₀ : (j : ℕ) ≠ i) (h₁ : (j : ℕ) ≠ i + 1) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * X j = X j * T i := by
  simpa only [map_mul, mkAlgHom_T, mkAlgHom_X] using
    mkAlgHom_rel (Rel.T_X_comm (N := N) (R := R) (q := q) (tHalf := tHalf) h₀ h₁)

/-- Right inverse relation $\pi \pi^{-1} = 1$. -/
@[simp] theorem pi_mul_piInv :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) * piInv = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_pi, mkAlgHom_piInv] using
    mkAlgHom_rel (Rel.pi_mul_piInv (N := N) (R := R) (q := q) (tHalf := tHalf))

/-- Left inverse relation $\pi^{-1} \pi = 1$. -/
@[simp] theorem piInv_mul_pi :
    (piInv : DoubleAffineHeckeCoxeter N R q tHalf) * pi = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_pi, mkAlgHom_piInv] using
    mkAlgHom_rel (Rel.piInv_mul_pi (N := N) (R := R) (q := q) (tHalf := tHalf))

/-- Coxeter shift action $\pi X_i = X_{i+1} \pi$ for $i + 1 < N$. -/
theorem pi_mul_X {i₀ i₁ : Fin N} (h : (i₀ : ℕ) + 1 = i₁) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) * X i₀ = X i₁ * pi := by
  simpa only [map_mul, mkAlgHom_pi, mkAlgHom_X] using
    mkAlgHom_rel (Rel.pi_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) h)

/-- $q$-scaling relation $\pi^N X_j = q^{-1} X_j \pi^N$. -/
theorem pi_pow_N_mul_X (j : Fin N) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N * X j = (↑q⁻¹ : R) • (X j * pi ^ N) := by
  simpa only [map_mul, map_pow, map_smul, mkAlgHom_pi, mkAlgHom_X] using
    mkAlgHom_rel (Rel.pi_pow_N_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) j)

/-- Coxeter shift action $\pi T_k = T_{k+1} \pi$ for $k + 1 < N - 1$. -/
theorem pi_mul_T {k k₁ : Fin (N - 1)} (h : (k : ℕ) + 1 = k₁) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) * T k = T k₁ * pi := by
  simpa only [map_mul, mkAlgHom_pi, mkAlgHom_T] using
    mkAlgHom_rel (Rel.pi_mul_T (N := N) (R := R) (q := q) (tHalf := tHalf) h)

/-- Centrality of $\pi^N$ with respect to finite Hecke generators: $\pi^N T_i = T_i \pi^N$. -/
theorem pi_pow_N_mul_T (i : Fin (N - 1)) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N * T i = T i * pi ^ N := by
  simpa only [map_mul, map_pow, mkAlgHom_pi, mkAlgHom_T] using
    mkAlgHom_rel (Rel.pi_pow_N_mul_T (N := N) (R := R) (q := q) (tHalf := tHalf) i)

/-- `T i` packaged as a unit of `DoubleAffineHeckeCoxeter`. -/
def unitT (i : Fin (N - 1)) : (DoubleAffineHeckeCoxeter N R q tHalf)ˣ where
  val := T i
  inv := T i - algebraMap R _ ((tHalf : R) - ↑tHalf⁻¹)
  val_inv := by
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, T_mul_self, add_sub_cancel_left]
  inv_val := by rw [sub_mul, ← Algebra.smul_def, T_mul_self, add_sub_cancel_left]

/-- `pi` packaged as a unit of `DoubleAffineHeckeCoxeter`. -/
def unitPi : (DoubleAffineHeckeCoxeter N R q tHalf)ˣ where
  val := pi
  inv := piInv
  val_inv := pi_mul_piInv
  inv_val := piInv_mul_pi

@[simp] theorem coe_unitT (i : Fin (N - 1)) :
    (unitT (R := R) (q := q) (tHalf := tHalf) i : DoubleAffineHeckeCoxeter N R q tHalf) =
      T i := (rfl)

@[simp] theorem coe_unitT_inv (i : Fin (N - 1)) :
    (↑(unitT (R := R) (q := q) (tHalf := tHalf) i)⁻¹ : DoubleAffineHeckeCoxeter N R q tHalf) =
      T i - algebraMap R _ ((tHalf : R) - ↑tHalf⁻¹) := (rfl)

@[simp] theorem coe_unitPi :
    (unitPi (N := N) (R := R) (q := q) (tHalf := tHalf) :
      DoubleAffineHeckeCoxeter N R q tHalf) = pi := (rfl)

@[simp] theorem coe_unitPi_inv :
    (↑(unitPi (N := N) (R := R) (q := q) (tHalf := tHalf))⁻¹ :
      DoubleAffineHeckeCoxeter N R q tHalf) = piInv := (rfl)

section Lift
variable {A : Type*} [Ring A] [Algebra R A]

private def genFun {N : ℕ} {A : Type*} (t : Fin (N - 1) → A) (x xInv : Fin N → A)
    (p pInv : A) : Gen N → A
  | .T i => t i
  | .X i => x i
  | .XInv i => xInv i
  | .pi => p
  | .piInv => pInv

/-- Universal property of `DoubleAffineHeckeCoxeter N R q tHalf`. -/
def lift (t : Fin (N - 1) → A) (x xInv : Fin N → A) (p pInv : A)
    (ht2 : ∀ i, t i * t i = ((tHalf : R) - ↑tHalf⁻¹) • t i + 1)
    (htc : ∀ {i j : Fin (N - 1)}, (i : ℕ) + 2 ≤ j → t i * t j = t j * t i)
    (htb : ∀ {i j : Fin (N - 1)}, (i : ℕ) + 1 = j → t i * t j * t i = t j * t i * t j)
    (hxxi : ∀ i, x i * xInv i = 1) (hxix : ∀ i, xInv i * x i = 1)
    (hxc : ∀ i j, x i * x j = x j * x i)
    (htxt : ∀ {i : Fin (N - 1)} {i₀ i₁ : Fin N}, (i₀ : ℕ) = i → (i₁ : ℕ) = i + 1 →
      t i * x i₀ * t i = x i₁)
    (htxc : ∀ {i : Fin (N - 1)} {j : Fin N}, (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 →
      t i * x j = x j * t i)
    (hppi : p * pInv = 1) (hpip : pInv * p = 1)
    (hpx : ∀ {i₀ i₁ : Fin N}, (i₀ : ℕ) + 1 = i₁ → p * x i₀ = x i₁ * p)
    (hpNx : ∀ j, p ^ N * x j = (↑q⁻¹ : R) • (x j * p ^ N))
    (hpt : ∀ {k k₁ : Fin (N - 1)}, (k : ℕ) + 1 = k₁ → p * t k = t k₁ * p)
    (hpNt : ∀ i, p ^ N * t i = t i * p ^ N) :
    DoubleAffineHeckeCoxeter N R q tHalf →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (genFun t x xInv p pInv), by
    rintro a b (i | h | h | i | i | ⟨i, j⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | _ | _ | h | j | h | i)
    · simpa [genFun] using ht2 i
    · simpa [genFun] using htc h
    · simpa [genFun] using htb h
    · simpa [genFun] using hxxi i
    · simpa [genFun] using hxix i
    · simpa [genFun] using hxc i j
    · simpa [genFun] using htxt h₀ h₁
    · simpa [genFun] using htxc h₀ h₁
    · simpa [genFun] using hppi
    · simpa [genFun] using hpip
    · simpa [genFun] using hpx h
    · simpa [genFun] using hpNx j
    · simpa [genFun] using hpt h
    · simpa [genFun] using hpNt i⟩

@[simp] theorem lift_T {t : Fin (N - 1) → A} {x xInv : Fin N → A} {p pInv : A}
    {ht2 htc htb hxxi hxix hxc htxt htxc hppi hpip hpx hpNx hpt hpNt} (i : Fin (N - 1)) :
    lift (N := N) (R := R) (q := q) (tHalf := tHalf) t x xInv p pInv ht2 htc htb hxxi hxix
      hxc htxt htxc hppi hpip hpx hpNx hpt hpNt (T i) = t i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem lift_X {t : Fin (N - 1) → A} {x xInv : Fin N → A} {p pInv : A}
    {ht2 htc htb hxxi hxix hxc htxt htxc hppi hpip hpx hpNx hpt hpNt} (i : Fin N) :
    lift (N := N) (R := R) (q := q) (tHalf := tHalf) t x xInv p pInv ht2 htc htb hxxi hxix
      hxc htxt htxc hppi hpip hpx hpNx hpt hpNt (X i) = x i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem lift_XInv {t : Fin (N - 1) → A} {x xInv : Fin N → A} {p pInv : A}
    {ht2 htc htb hxxi hxix hxc htxt htxc hppi hpip hpx hpNx hpt hpNt} (i : Fin N) :
    lift (N := N) (R := R) (q := q) (tHalf := tHalf) t x xInv p pInv ht2 htc htb hxxi hxix
      hxc htxt htxc hppi hpip hpx hpNx hpt hpNt (XInv i) = xInv i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem lift_pi {t : Fin (N - 1) → A} {x xInv : Fin N → A} {p pInv : A}
    {ht2 htc htb hxxi hxix hxc htxt htxc hppi hpip hpx hpNx hpt hpNt} :
    lift (N := N) (R := R) (q := q) (tHalf := tHalf) t x xInv p pInv ht2 htc htb hxxi hxix
      hxc htxt htxc hppi hpip hpx hpNx hpt hpNt pi = p :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem lift_piInv {t : Fin (N - 1) → A} {x xInv : Fin N → A} {p pInv : A}
    {ht2 htc htb hxxi hxix hxc htxt htxc hppi hpip hpx hpNx hpt hpNt} :
    lift (N := N) (R := R) (q := q) (tHalf := tHalf) t x xInv p pInv ht2 htc htb hxxi hxix
      hxc htxt htxc hppi hpip hpx hpNx hpt hpNt piInv = pInv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `R`-algebra homomorphisms out of `DoubleAffineHeckeCoxeter` agreeing on `T`, `X`, `pi`
are equal. -/
@[ext high] theorem hom_ext {F G : DoubleAffineHeckeCoxeter N R q tHalf →ₐ[R] A}
    (hT : ∀ i, F (T i) = G (T i)) (hX : ∀ i, F (X i) = G (X i)) (hpi : F pi = G pi) :
    F = G := by
  refine RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext <| funext fun g ↦ ?_
  cases g with
  | T i => exact hT i
  | X i => exact hX i
  | pi => exact hpi
  | XInv i =>
    change F (XInv i) = G (XInv i)
    calc F (XInv i)
        = F (XInv i) * (G (X i) * G (XInv i)) := by
          rw [← map_mul, X_mul_XInv, map_one, mul_one]
      _ = (F (XInv i) * F (X i)) * G (XInv i) := by rw [← hX i, mul_assoc]
      _ = G (XInv i) := by rw [← map_mul, XInv_mul_X, map_one, one_mul]
  | piInv =>
    change F piInv = G piInv
    calc F piInv
        = F piInv * (G pi * G piInv) := by rw [← map_mul, pi_mul_piInv, map_one, mul_one]
      _ = (F piInv * F pi) * G piInv := by rw [← hpi, mul_assoc]
      _ = G piInv := by rw [← map_mul, piInv_mul_pi, map_one, one_mul]

end Lift

end Presentation

section EquivBernstein

variable {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {q tHalf : Rˣ}

/-- Natural-number-indexed finite Hecke generator $T_k$ (defaulting to $1$ for $k \ge N - 1$)
in `DoubleAffineHeckeCoxeter`, used to form Coxeter word products. -/
def ctVal (k : ℕ) : DoubleAffineHeckeCoxeter N R q tHalf :=
  if hk : k < N - 1 then T ⟨k, hk⟩ else 1

lemma ctVal_def (k : ℕ) :
    (ctVal k : DoubleAffineHeckeCoxeter N R q tHalf) =
      if hk : k < N - 1 then T ⟨k, hk⟩ else 1 := (rfl)

/-- Natural-number-indexed inverse finite Hecke generator $T_k^{-1}$ (defaulting to $1$ for
$k \ge N - 1$) in `DoubleAffineHeckeCoxeter`, used to form Coxeter word products. -/
def ctInvVal (k : ℕ) : DoubleAffineHeckeCoxeter N R q tHalf :=
  if hk : k < N - 1 then ↑(unitT (R := R) (q := q) (tHalf := tHalf) ⟨k, hk⟩)⁻¹ else 1

lemma ctInvVal_def (k : ℕ) :
    (ctInvVal k : DoubleAffineHeckeCoxeter N R q tHalf) =
      if hk : k < N - 1 then ↑(unitT (R := R) (q := q) (tHalf := tHalf) ⟨k, hk⟩)⁻¹ else 1 :=
  (rfl)

private theorem ctVal_mul_ctInvVal (k : ℕ) :
    (ctVal k : DoubleAffineHeckeCoxeter N R q tHalf) * ctInvVal k = 1 := by
  by_cases hk : k < N - 1
  · simpa [ctVal, ctInvVal, hk] using
      (unitT (R := R) (q := q) (tHalf := tHalf) ⟨k, hk⟩).mul_inv
  · simp [ctVal, ctInvVal, hk]

private theorem ctInvVal_mul_ctVal (k : ℕ) :
    (ctInvVal k : DoubleAffineHeckeCoxeter N R q tHalf) * ctVal k = 1 := by
  by_cases hk : k < N - 1
  · simpa [ctVal, ctInvVal, hk] using
      (unitT (R := R) (q := q) (tHalf := tHalf) ⟨k, hk⟩).inv_mul
  · simp [ctVal, ctInvVal, hk]

private theorem commute_ctVal {k m : ℕ} (h : k + 2 ≤ m) :
    Commute (ctVal k : DoubleAffineHeckeCoxeter N R q tHalf) (ctVal m) := by
  by_cases hm : m < N - 1
  · have hk : k < N - 1 := by omega
    simp only [ctVal, hk, hm, ↓reduceDIte, commute_iff_eq]
    exact T_comm (.inl h)
  · simp [ctVal, hm]

private theorem commute_ctInvVal {k m : ℕ} (h : k + 2 ≤ m) :
    Commute (ctInvVal k : DoubleAffineHeckeCoxeter N R q tHalf) (ctInvVal m) := by
  by_cases hm : m < N - 1
  · have hk : k < N - 1 := by omega
    simp only [ctInvVal, hk, hm, ↓reduceDIte]
    have hc : Commute (T ⟨k, hk⟩ : DoubleAffineHeckeCoxeter N R q tHalf) (T ⟨m, hm⟩) :=
      T_comm (.inl h)
    rw [coe_unitT_inv, coe_unitT_inv]
    exact (hc.sub_left (Algebra.commute_algebraMap_left _ _)).sub_right
      (Algebra.commute_algebraMap_right _ _)
  · simp [ctInvVal, hm]

private theorem commute_T_ctVal {i : Fin (N - 1)} {k : ℕ} (h : k + 2 ≤ i ∨ (i : ℕ) + 2 ≤ k) :
    Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf) (ctVal k) := by
  by_cases hk : k < N - 1
  · simp only [ctVal, hk, ↓reduceDIte, commute_iff_eq]
    exact T_comm (by simpa [or_comm] using h)
  · simp [ctVal, hk]

private theorem commute_T_ctInvVal {i : Fin (N - 1)} {k : ℕ} (h : k + 2 ≤ i ∨ (i : ℕ) + 2 ≤ k) :
    Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf) (ctInvVal k) := by
  by_cases hk : k < N - 1
  · simp only [ctInvVal, hk, ↓reduceDIte]
    have hc : Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf) (T ⟨k, hk⟩) :=
      T_comm (i := i) (j := ⟨k, hk⟩) (by simpa [or_comm] using h)
    rw [coe_unitT_inv]
    exact hc.sub_right (Algebra.commute_algebraMap_right _ _)
  · simp [ctInvVal, hk]

private theorem ctVal_braid {k : ℕ} (hk : k + 1 < N - 1) :
    (ctVal k : DoubleAffineHeckeCoxeter N R q tHalf) * ctVal (k + 1) * ctVal k =
      ctVal (k + 1) * ctVal k * ctVal (k + 1) := by
  simp only [ctVal, hk, show k < N - 1 by omega, ↓reduceDIte]
  exact T_braid (.inl rfl)

private theorem ctInvVal_braid {k : ℕ} (hk : k + 1 < N - 1) :
    (ctInvVal k : DoubleAffineHeckeCoxeter N R q tHalf) * ctInvVal (k + 1) * ctInvVal k =
      ctInvVal (k + 1) * ctInvVal k * ctInvVal (k + 1) := by
  simp only [ctInvVal, hk, show k < N - 1 by omega, ↓reduceDIte]
  have h : unitT (R := R) (q := q) (tHalf := tHalf) ⟨k, by omega⟩ * unitT ⟨k + 1, hk⟩ *
      unitT ⟨k, by omega⟩ = unitT ⟨k + 1, hk⟩ * unitT ⟨k, by omega⟩ * unitT ⟨k + 1, hk⟩ :=
    Units.ext (by
      simpa [Units.val_mul] using T_braid (N := N) (R := R) (q := q) (tHalf := tHalf)
        (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) (.inl rfl))
  simpa only [mul_inv_rev, Units.val_mul, mul_assoc] using
    congrArg Units.val (congrArg Inv.inv h)

/-- Inverse dual Laurent generator $Y_i^{-1}$ constructed from Coxeter generators. -/
def yInv (i : Fin N) : DoubleAffineHeckeCoxeter N R q tHalf :=
  prodDesc 0 i.1 ctVal * pi * prodDesc i.1 (N - 1) ctInvVal

/-- Dual Laurent generator $Y_i$ constructed from Coxeter generators. -/
def y (i : Fin N) : DoubleAffineHeckeCoxeter N R q tHalf :=
  prodAsc i.1 (N - 1) ctVal * piInv * prodAsc 0 i.1 ctInvVal

/-- Product $\prod_{i=0}^{N-1} Y_i$ constructed in `DoubleAffineHeckeCoxeter`. -/
def yProd : DoubleAffineHeckeCoxeter N R q tHalf :=
  ((List.finRange N).map (y : Fin N → DoubleAffineHeckeCoxeter N R q tHalf)).prod

lemma yInv_def (i : Fin N) :
    (yInv i : DoubleAffineHeckeCoxeter N R q tHalf) =
      prodDesc 0 i.1 ctVal * pi * prodDesc i.1 (N - 1) ctInvVal := (rfl)

lemma y_def (i : Fin N) :
    (y i : DoubleAffineHeckeCoxeter N R q tHalf) =
      prodAsc i.1 (N - 1) ctVal * piInv * prodAsc 0 i.1 ctInvVal := (rfl)

lemma yProd_def :
    (yProd : DoubleAffineHeckeCoxeter N R q tHalf) = ((List.finRange N).map y).prod := (rfl)

/-- Right inverse relation $y_i y_i^{-1} = 1$ in `DoubleAffineHeckeCoxeter`. -/
@[simp] theorem y_mul_yInv (i : Fin N) :
    (y i : DoubleAffineHeckeCoxeter N R q tHalf) * yInv i = 1 := by
  rw [y_def, yInv_def]
  calc prodAsc i.1 (N - 1) ctVal * piInv * prodAsc 0 i.1 ctInvVal *
        (prodDesc 0 i.1 ctVal * pi * prodDesc i.1 (N - 1) ctInvVal)
      = prodAsc i.1 (N - 1) ctVal * (piInv * ((prodAsc 0 i.1 ctInvVal * prodDesc 0 i.1 ctVal) *
          pi)) * prodDesc i.1 (N - 1) ctInvVal := by simp only [mul_assoc]
    _ = prodAsc i.1 (N - 1) ctVal * 1 * prodDesc i.1 (N - 1) ctInvVal := by
        rw [prodAsc_mul_prodDesc 0 i.1 ctInvVal ctVal (fun k _ _ ↦ ctInvVal_mul_ctVal k),
          one_mul, piInv_mul_pi]
    _ = 1 := by
        rw [mul_one]
        exact prodAsc_mul_prodDesc i.1 (N - 1) ctVal ctInvVal (fun k _ _ ↦ ctVal_mul_ctInvVal k)

/-- Left inverse relation $y_i^{-1} y_i = 1$ in `DoubleAffineHeckeCoxeter`. -/
@[simp] theorem yInv_mul_y (i : Fin N) :
    (yInv i : DoubleAffineHeckeCoxeter N R q tHalf) * y i = 1 := by
  rw [y_def, yInv_def]
  calc prodDesc 0 i.1 ctVal * pi * prodDesc i.1 (N - 1) ctInvVal *
        (prodAsc i.1 (N - 1) ctVal * piInv * prodAsc 0 i.1 ctInvVal)
      = prodDesc 0 i.1 ctVal * (pi * ((prodDesc i.1 (N - 1) ctInvVal *
          prodAsc i.1 (N - 1) ctVal) * piInv)) * prodAsc 0 i.1 ctInvVal := by
          simp only [mul_assoc]
    _ = prodDesc 0 i.1 ctVal * 1 * prodAsc 0 i.1 ctInvVal := by
        rw [prodDesc_mul_prodAsc i.1 (N - 1) ctVal ctInvVal (fun k _ _ ↦ ctInvVal_mul_ctVal k),
          one_mul, pi_mul_piInv]
    _ = 1 := by
        rw [mul_one]
        exact prodDesc_mul_prodAsc 0 i.1 ctInvVal ctVal (fun k _ _ ↦ ctVal_mul_ctInvVal k)

private theorem yInv_mul_T_eq {i : Fin (N - 1)} {i₀ i₁ : Fin N} (h₀ : (i₀ : ℕ) = i)
    (h₁ : (i₁ : ℕ) = i + 1) :
    (yInv i₀ : DoubleAffineHeckeCoxeter N R q tHalf) * T i = ctInvVal i * yInv i₁ := by
  rw [yInv_def, yInv_def, h₀, h₁, prodDesc_succ_left (by omega : i.1 < N - 1) ctInvVal,
    prodDesc_succ_right (Nat.zero_le i.1) ctVal]
  have hT : (ctInvVal i : DoubleAffineHeckeCoxeter N R q tHalf) * T i = 1 := by
    simpa [ctInvVal, i.2] using (unitT (R := R) (q := q) (tHalf := tHalf) i).inv_mul
  calc prodDesc 0 i.1 ctVal * pi * (prodDesc (i.1 + 1) (N - 1) ctInvVal * ctInvVal i) * T i
      = prodDesc 0 i.1 ctVal * pi * prodDesc (i.1 + 1) (N - 1) ctInvVal * (ctInvVal i * T i) :=
        by simp only [mul_assoc]
    _ = (ctInvVal i * ctVal i) *
          (prodDesc 0 i.1 ctVal * pi * prodDesc (i.1 + 1) (N - 1) ctInvVal) := by
        rw [hT, mul_one, ctInvVal_mul_ctVal, one_mul]
    _ = ctInvVal i * (ctVal i * prodDesc 0 i.1 ctVal * pi *
          prodDesc (i.1 + 1) (N - 1) ctInvVal) := by simp only [mul_assoc]

/-- Action relation $(T_i - (t^{1/2} - t^{-1/2})) y_i (T_i - (t^{1/2} - t^{-1/2})) = y_{i+1}$. -/
theorem TInv_y_TInv {i : Fin (N - 1)} {i₀ i₁ : Fin N} (h₀ : (i₀ : ℕ) = i)
    (h₁ : (i₁ : ℕ) = i + 1) :
    ((T i : DoubleAffineHeckeCoxeter N R q tHalf) -
        algebraMap R _ ((tHalf : R) - ↑tHalf⁻¹)) * y i₀ *
      (T i - algebraMap R _ ((tHalf : R) - ↑tHalf⁻¹)) = y i₁ := by
  have h1 := yInv_mul_T_eq (N := N) (R := R) (q := q) (tHalf := tHalf) h₀ h₁
  have hc : (ctInvVal i : DoubleAffineHeckeCoxeter N R q tHalf) =
      T i - algebraMap R _ ((tHalf : R) - ↑tHalf⁻¹) := by simp [ctInvVal, i.2]
  rw [← hc]
  calc ctInvVal i * y i₀ * ctInvVal i
      = ctInvVal i * (y i₀ * ctInvVal i) * (yInv i₁ * y i₁) := by
        rw [yInv_mul_y, mul_one, mul_assoc]
    _ = ctInvVal i * (y i₀ * (ctInvVal i * yInv i₁)) * y i₁ := by simp only [mul_assoc]
    _ = (ctInvVal i * T i) * y i₁ := by
        rw [← h1, ← mul_assoc (y i₀), y_mul_yInv, one_mul]
    _ = y i₁ := by rw [hc, ← coe_unitT_inv, ← coe_unitT, Units.inv_mul, one_mul]

private theorem T_yInv_comm {i : Fin (N - 1)} {j : Fin N} (h₀ : (j : ℕ) ≠ i)
    (h₁ : (j : ℕ) ≠ i + 1) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * yInv j = yInv j * T i := by
  rw [yInv_def]
  rcases lt_or_gt_of_ne h₀ with hj | hj
  · have hi0 : 1 ≤ i.1 := by omega
    let i' : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    have hi' : (i' : ℕ) + 1 = i := by simp [i']; omega
    have hL : Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf) (prodDesc 0 j.1 ctVal) :=
      commute_prodDesc fun k _ hkj ↦ commute_T_ctVal (.inl (by omega))
    have hpi : (T i : DoubleAffineHeckeCoxeter N R q tHalf) * pi = pi * T i' := (pi_mul_T hi').symm
    have hR1 : Commute (T i' : DoubleAffineHeckeCoxeter N R q tHalf)
        (prodDesc (i.1 + 1) (N - 1) ctInvVal) :=
      commute_prodDesc fun k hk _ ↦ commute_T_ctInvVal (.inr (by simp [i']; omega))
    have hR2 : Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf)
        (prodDesc j.1 i' ctInvVal) :=
      commute_prodDesc fun k _ hk ↦ commute_T_ctInvVal (.inl (by omega))
    have hmid : (prodDesc i'.1 (i.1 + 1) ctInvVal : DoubleAffineHeckeCoxeter N R q tHalf) =
        ctInvVal i * ctInvVal i' := by
      rw [show i.1 + 1 = i'.1 + 2 by omega, prodDesc_succ_left (by omega : i'.1 < i'.1 + 2),
        prodDesc_succ_left (by omega : i'.1 + 1 < i'.1 + 2), prodDesc_self, one_mul,
        show i'.1 + 1 = i.1 by omega]
    have hbr : (T i' : DoubleAffineHeckeCoxeter N R q tHalf) * (ctInvVal i * ctInvVal i') =
        (ctInvVal i * ctInvVal i') * T i := by
      have ha : (T i' : DoubleAffineHeckeCoxeter N R q tHalf) * ctInvVal i' = 1 := by
        simpa only [ctInvVal, i'.2, ↓reduceDIte, Fin.eta, coe_unitT] using
          (unitT (N := N) (R := R) (q := q) (tHalf := tHalf) i').mul_inv
      have hb : (ctInvVal i : DoubleAffineHeckeCoxeter N R q tHalf) * T i = 1 := by
        simpa only [ctInvVal, i.2, ↓reduceDIte, Fin.eta, coe_unitT] using
          (unitT (N := N) (R := R) (q := q) (tHalf := tHalf) i).inv_mul
      have hbi : (ctInvVal i' : DoubleAffineHeckeCoxeter N R q tHalf) * ctInvVal i *
          ctInvVal i' = ctInvVal i * ctInvVal i' * ctInvVal i := by
        simpa only [ctInvVal, i.2, i'.2, show (i' : ℕ) + 1 = i.1 by omega, ↓reduceDIte] using
          ctInvVal_braid (N := N) (R := R) (q := q) (tHalf := tHalf) (k := i')
            (by rw [hi']; exact i.2)
      calc T i' * (ctInvVal i * ctInvVal i')
          = T i' * (ctInvVal i * ctInvVal i') * (ctInvVal i * T i) := by rw [hb, mul_one]
        _ = T i' * (ctInvVal i * ctInvVal i' * ctInvVal i) * T i := by simp only [mul_assoc]
        _ = T i' * (ctInvVal i' * ctInvVal i * ctInvVal i') * T i := by rw [← hbi]
        _ = (T i' * ctInvVal i') * (ctInvVal i * ctInvVal i') * T i := by simp only [mul_assoc]
        _ = (ctInvVal i * ctInvVal i') * T i := by rw [ha, one_mul]
    rw [prodDesc_split (show j.1 ≤ i' by omega) (by omega : (i' : ℕ) ≤ N - 1),
      prodDesc_split (by omega : (i' : ℕ) ≤ i.1 + 1) (by omega : i.1 + 1 ≤ N - 1), hmid]
    calc T i * (prodDesc 0 j.1 ctVal * pi * (prodDesc (i.1 + 1) (N - 1) ctInvVal *
            (ctInvVal i * ctInvVal i') * prodDesc j.1 i' ctInvVal))
        = prodDesc 0 j.1 ctVal * ((T i * pi) * prodDesc (i.1 + 1) (N - 1) ctInvVal *
            (ctInvVal i * ctInvVal i') * prodDesc j.1 i' ctInvVal) := by
          rw [← mul_assoc (T i), ← mul_assoc (T i), hL.eq]; simp only [mul_assoc]
      _ = prodDesc 0 j.1 ctVal * pi * (prodDesc (i.1 + 1) (N - 1) ctInvVal *
            (T i' * (ctInvVal i * ctInvVal i')) * prodDesc j.1 i' ctInvVal) := by
          rw [hpi]; simp only [mul_assoc]
          rw [← mul_assoc (T i') (prodDesc (i.1 + 1) (N - 1) ctInvVal), hR1.eq]
          simp only [mul_assoc]
      _ = prodDesc 0 j.1 ctVal * pi * (prodDesc (i.1 + 1) (N - 1) ctInvVal *
            (ctInvVal i * ctInvVal i') * prodDesc j.1 i' ctInvVal) * T i := by
          rw [hbr]; simp only [mul_assoc]; rw [hR2.eq]
  · have hij : i.1 + 2 ≤ j.1 := by omega
    have hi1 : i.1 + 1 < N - 1 := by omega
    let i1 : Fin (N - 1) := ⟨i.1 + 1, hi1⟩
    have hL1 : Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf)
        (prodDesc (i.1 + 2) j.1 ctVal) :=
      commute_prodDesc fun k hk _ ↦ commute_T_ctVal (.inr hk)
    have hL2 : Commute (T i1 : DoubleAffineHeckeCoxeter N R q tHalf) (prodDesc 0 i.1 ctVal) :=
      commute_prodDesc fun k _ hk ↦ commute_T_ctVal (.inl (by simp [i1]; omega))
    have hpi : (T i1 : DoubleAffineHeckeCoxeter N R q tHalf) * pi = pi * T i :=
      (pi_mul_T (k := i) (k₁ := i1) rfl).symm
    have hR : Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf)
        (prodDesc j.1 (N - 1) ctInvVal) :=
      commute_prodDesc fun k hk _ ↦ commute_T_ctInvVal (.inr (by omega))
    have hmid : (prodDesc i.1 (i.1 + 2) ctVal : DoubleAffineHeckeCoxeter N R q tHalf) =
        T i1 * T i := by
      rw [prodDesc_succ_left (by omega : i.1 < i.1 + 2),
        prodDesc_succ_left (by omega : i.1 + 1 < i.1 + 2), prodDesc_self, one_mul]
      simp [ctVal, i.2, hi1, i1]
    rw [prodDesc_split (Nat.zero_le (i.1 + 2)) hij,
      prodDesc_split (Nat.zero_le i.1) (by omega : i.1 ≤ i.1 + 2), hmid]
    calc T i * (prodDesc (i.1 + 2) j.1 ctVal * (T i1 * T i * prodDesc 0 i.1 ctVal) * pi *
            prodDesc j.1 (N - 1) ctInvVal)
        = prodDesc (i.1 + 2) j.1 ctVal * ((T i * T i1 * T i) * prodDesc 0 i.1 ctVal) * pi *
            prodDesc j.1 (N - 1) ctInvVal := by
          rw [← mul_assoc (T i), ← mul_assoc (T i), ← mul_assoc (T i), hL1.eq]
          simp only [mul_assoc]
      _ = prodDesc (i.1 + 2) j.1 ctVal * (T i1 * T i * prodDesc 0 i.1 ctVal) *
            (T i1 * pi) * prodDesc j.1 (N - 1) ctInvVal := by
          rw [T_braid (i := i) (j := i1) (.inl rfl)]; simp only [mul_assoc]
          rw [← mul_assoc (T i1) (prodDesc 0 i.1 ctVal), hL2.eq]; simp only [mul_assoc]
      _ = prodDesc (i.1 + 2) j.1 ctVal * (T i1 * T i * prodDesc 0 i.1 ctVal) * pi *
            prodDesc j.1 (N - 1) ctInvVal * T i := by
          rw [hpi]; simp only [mul_assoc]; rw [hR.eq]

/-- Commutation $T_i y_j = y_j T_i$ whenever $j \notin \{i, i + 1\}$. -/
theorem T_y_comm {i : Fin (N - 1)} {j : Fin N} (h₀ : (j : ℕ) ≠ i) (h₁ : (j : ℕ) ≠ i + 1) :
    (T i : DoubleAffineHeckeCoxeter N R q tHalf) * y j = y j * T i := by
  have hc := T_yInv_comm (N := N) (R := R) (q := q) (tHalf := tHalf) h₀ h₁
  calc T i * y j
      = y j * (yInv j * T i) * y j := by rw [← mul_assoc (y j), y_mul_yInv, one_mul]
    _ = y j * (T i * yInv j * y j) := by rw [hc]; simp only [mul_assoc]
    _ = y j * T i := by rw [mul_assoc (T i), yInv_mul_y, mul_one]

private theorem pi_pow_mul_T (m : ℕ) (hm : m < N - 1) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ m * T ⟨0, by omega⟩ = T ⟨m, hm⟩ * pi ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc,
      pi_mul_T (k := ⟨m, by omega⟩) (k₁ := ⟨m + 1, hm⟩) rfl, mul_assoc, ← pow_succ']

private theorem pi_pow_mul_piInv_pow (m : ℕ) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ m * piInv ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc (pi ^ m), ← mul_assoc pi, pi_mul_piInv, one_mul, ih]

private theorem T_zero_mul_pi_sq (hN : 2 ≤ N) :
    (T ⟨0, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) * pi ^ 2 =
      pi ^ 2 * T ⟨N - 2, by omega⟩ := by
  have h1 := pi_pow_N_mul_T (N := N) (R := R) (q := q) (tHalf := tHalf) ⟨0, by omega⟩
  have h2 := pi_pow_mul_T (N := N) (R := R) (q := q) (tHalf := tHalf) (N - 2) (by omega)
  have hpow : (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N = pi ^ 2 * pi ^ (N - 2) := by
    rw [← pow_add, show 2 + (N - 2) = N by omega]
  have hinv := pi_pow_mul_piInv_pow (N := N) (R := R) (q := q) (tHalf := tHalf) (N - 2)
  calc T ⟨0, by omega⟩ * pi ^ 2
      = T ⟨0, by omega⟩ * (pi ^ 2 * pi ^ (N - 2)) * piInv ^ (N - 2) := by
        rw [← mul_one (T ⟨0, by omega⟩ * pi ^ 2), ← hinv]; simp only [mul_assoc]
    _ = (pi ^ 2 * pi ^ (N - 2) * T ⟨0, by omega⟩) * piInv ^ (N - 2) := by
        rw [← hpow, ← h1, hpow]
    _ = pi ^ 2 * T ⟨N - 2, by omega⟩ := by
        rw [mul_assoc (pi ^ 2), h2]; simp only [mul_assoc, hinv, mul_one]

private theorem pi_mul_prodDesc_ctVal {a b : ℕ} (hb : b < N - 1) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) * prodDesc a b ctVal =
      prodDesc (a + 1) (b + 1) ctVal * pi := by
  induction b with
  | zero => simp [prodDesc_of_le (Nat.zero_le a), prodDesc_of_le (Nat.le_add_left 1 a)]
  | succ b ih =>
    rcases le_or_gt (b + 1) a with h | h
    · rw [prodDesc_of_le h, prodDesc_of_le (by omega), mul_one, one_mul]
    · have hab : a ≤ b := by omega
      have hbt : (pi : DoubleAffineHeckeCoxeter N R q tHalf) * ctVal b = ctVal (b + 1) * pi := by
        simpa [ctVal, show b < N - 1 by omega, hb] using
          pi_mul_T (N := N) (R := R) (q := q) (tHalf := tHalf) (k := ⟨b, by omega⟩)
            (k₁ := ⟨b + 1, hb⟩) rfl
      rw [prodDesc_succ_right hab, prodDesc_succ_right (by omega : a + 1 ≤ b + 1),
        ← mul_assoc, hbt, mul_assoc, ih (by omega), ← mul_assoc]

private theorem prodDesc_ctInvVal_mul_pi {a b : ℕ} (hb : b < N - 1) :
    (prodDesc (a + 1) (b + 1) ctInvVal : DoubleAffineHeckeCoxeter N R q tHalf) * pi =
      pi * prodDesc a b ctInvVal := by
  induction b with
  | zero => simp [prodDesc_of_le (Nat.zero_le a), prodDesc_of_le (Nat.le_add_left 1 a)]
  | succ b ih =>
    rcases le_or_gt (b + 1) a with h | h
    · rw [prodDesc_of_le h, prodDesc_of_le (by omega), mul_one, one_mul]
    · have hab : a ≤ b := by omega
      have hbt : (ctInvVal (b + 1) : DoubleAffineHeckeCoxeter N R q tHalf) * pi =
          pi * ctInvVal b := by
        simp only [ctInvVal, hb, show b < N - 1 by omega, ↓reduceDIte]
        have h1 : (pi : DoubleAffineHeckeCoxeter N R q tHalf) * T ⟨b, by omega⟩ =
            T ⟨b + 1, hb⟩ * pi := pi_mul_T rfl
        let u0 : (DoubleAffineHeckeCoxeter N R q tHalf)ˣ :=
          unitT (N := N) (R := R) (q := q) (tHalf := tHalf) ⟨b, by omega⟩
        let u1 : (DoubleAffineHeckeCoxeter N R q tHalf)ˣ :=
          unitT (N := N) (R := R) (q := q) (tHalf := tHalf) ⟨b + 1, hb⟩
        have hu0 : (T ⟨b, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) * ↑u0⁻¹ = 1 :=
          u0.mul_inv
        have hu1 : (↑u1⁻¹ : DoubleAffineHeckeCoxeter N R q tHalf) * T ⟨b + 1, hb⟩ = 1 :=
          u1.inv_mul
        calc (↑u1⁻¹ : DoubleAffineHeckeCoxeter N R q tHalf) * pi
            = ↑u1⁻¹ * pi * (T ⟨b, by omega⟩ * ↑u0⁻¹) := by rw [hu0, mul_one]
          _ = ↑u1⁻¹ * (pi * T ⟨b, by omega⟩) * ↑u0⁻¹ := by simp only [mul_assoc]
          _ = (↑u1⁻¹ * T ⟨b + 1, hb⟩) * pi * ↑u0⁻¹ := by rw [h1]; simp only [mul_assoc]
          _ = pi * ↑u0⁻¹ := by rw [hu1, one_mul]
      rw [prodDesc_succ_right hab, prodDesc_succ_right (by omega : a + 1 ≤ b + 1),
        mul_assoc, ih (by omega), ← mul_assoc, hbt, mul_assoc]

private theorem yInv_comm_adj (i : Fin (N - 1)) :
    (yInv ⟨i.1, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) * yInv ⟨i.1 + 1, by omega⟩ =
      yInv ⟨i.1 + 1, by omega⟩ * yInv ⟨i.1, by omega⟩ := by
  have hi : i.1 < N - 1 := i.2
  have hN : 2 ≤ N := by omega
  have hcommR : Commute (prodDesc (i.1 + 1) (N - 1) ctInvVal :
      DoubleAffineHeckeCoxeter N R q tHalf) (prodDesc 0 i.1 ctVal) :=
    commute_prodDesc fun k hk _ ↦ (commute_prodDesc fun m _ hm ↦ by
      by_cases hm' : m < N - 1
      · by_cases hk' : k < N - 1
        · simp only [ctInvVal, ctVal, hm', hk', ↓reduceDIte]
          have hc : Commute (T ⟨k, hk'⟩ : DoubleAffineHeckeCoxeter N R q tHalf) (T ⟨m, hm'⟩) :=
            T_comm (.inl (by dsimp; omega))
          rw [coe_unitT_inv]
          exact hc.sub_right (Algebra.commute_algebraMap_right _ _)
        · simp [ctVal, hk']
      · simp [ctInvVal, hm']).symm
  have hbL := prodDesc_braid 0 i.1 (ctVal (N := N) (R := R) (q := q) (tHalf := tHalf))
    (fun k m hk hkm hm ↦ commute_ctVal hkm) (fun k _ hk ↦ ctVal_braid (by omega))
  simp only [zero_add] at hbL
  have hbR := prodDesc_braid i.1 (N - 2 - i.1)
    (ctInvVal (N := N) (R := R) (q := q) (tHalf := tHalf))
    (fun k m hk hkm hm ↦ commute_ctInvVal hkm) (fun k hk hkn ↦ ctInvVal_braid (by omega))
  rw [show i.1 + (N - 2 - i.1) = N - 2 by omega,
    show N - 2 + 1 = N - 1 by omega] at hbR
  have hpiL : (pi : DoubleAffineHeckeCoxeter N R q tHalf) * prodDesc 0 i.1 ctVal =
      prodDesc 1 (i.1 + 1) ctVal * pi := pi_mul_prodDesc_ctVal hi
  have hpiR : (prodDesc (i.1 + 1) (N - 1) ctInvVal : DoubleAffineHeckeCoxeter N R q tHalf) * pi =
      pi * prodDesc i.1 (N - 2) ctInvVal := by
    simpa [show N - 2 + 1 = N - 1 by omega] using
      prodDesc_ctInvVal_mul_pi (N := N) (R := R) (q := q) (tHalf := tHalf)
        (a := i.1) (b := N - 2) (by omega)
  have h0N : (ctVal 0 : DoubleAffineHeckeCoxeter N R q tHalf) * pi ^ 2 * ctInvVal (N - 2) =
      pi ^ 2 := by
    simp only [ctVal, ctInvVal, show 0 < N - 1 by omega, show N - 2 < N - 1 by omega, ↓reduceDIte]
    rw [T_zero_mul_pi_sq hN, mul_assoc, ← coe_unitT, Units.mul_inv, mul_one]
  have hy0 : (yInv ⟨i.1, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) =
      prodDesc 0 i.1 ctVal * pi * prodDesc i.1 (N - 1) ctInvVal := yInv_def _
  have hy1 : (yInv ⟨i.1 + 1, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) =
      prodDesc 0 (i.1 + 1) ctVal * pi * prodDesc (i.1 + 1) (N - 1) ctInvVal := yInv_def _
  have hL : (yInv ⟨i.1, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) *
        yInv ⟨i.1 + 1, by omega⟩ =
      (prodDesc 0 i.1 ctVal * prodDesc 1 (i.1 + 1) ctVal) * pi ^ 2 *
        (prodDesc i.1 (N - 2) ctInvVal * prodDesc (i.1 + 1) (N - 1) ctInvVal) := by
    rw [hy0, hy1, prodDesc_succ_left hi ctInvVal, prodDesc_succ_right (Nat.zero_le i.1) ctVal]
    calc prodDesc 0 i.1 ctVal * pi * (prodDesc (i.1 + 1) (N - 1) ctInvVal * ctInvVal i.1) *
          (ctVal i.1 * prodDesc 0 i.1 ctVal * pi * prodDesc (i.1 + 1) (N - 1) ctInvVal)
        = prodDesc 0 i.1 ctVal * pi * (prodDesc (i.1 + 1) (N - 1) ctInvVal *
            prodDesc 0 i.1 ctVal) * pi * prodDesc (i.1 + 1) (N - 1) ctInvVal := by
          simp only [mul_assoc]; rw [← mul_assoc (ctInvVal i.1), ctInvVal_mul_ctVal, one_mul]
      _ = prodDesc 0 i.1 ctVal * (pi * prodDesc 0 i.1 ctVal) *
            (prodDesc (i.1 + 1) (N - 1) ctInvVal * pi) *
            prodDesc (i.1 + 1) (N - 1) ctInvVal := by rw [hcommR.eq]; simp only [mul_assoc]
      _ = (prodDesc 0 i.1 ctVal * prodDesc 1 (i.1 + 1) ctVal) * pi ^ 2 *
            (prodDesc i.1 (N - 2) ctInvVal * prodDesc (i.1 + 1) (N - 1) ctInvVal) := by
          rw [hpiL, hpiR, pow_two]; simp only [mul_assoc]
  have hR : (yInv ⟨i.1 + 1, by omega⟩ : DoubleAffineHeckeCoxeter N R q tHalf) *
        yInv ⟨i.1, by omega⟩ =
      (prodDesc 0 i.1 ctVal * prodDesc 1 (i.1 + 1) ctVal) * pi ^ 2 *
        (prodDesc i.1 (N - 2) ctInvVal * prodDesc (i.1 + 1) (N - 1) ctInvVal) := by
    rw [hy1, hy0]
    calc prodDesc 0 (i.1 + 1) ctVal * pi * prodDesc (i.1 + 1) (N - 1) ctInvVal *
          (prodDesc 0 i.1 ctVal * pi * prodDesc i.1 (N - 1) ctInvVal)
        = prodDesc 0 (i.1 + 1) ctVal * (pi * prodDesc 0 i.1 ctVal) *
            (prodDesc (i.1 + 1) (N - 1) ctInvVal * pi) * prodDesc i.1 (N - 1) ctInvVal := by
          simp only [mul_assoc]
          rw [← mul_assoc (prodDesc (i.1 + 1) (N - 1) ctInvVal), hcommR.eq]
          simp only [mul_assoc]
      _ = (ctVal i.1 * prodDesc 0 i.1 ctVal * prodDesc 1 (i.1 + 1) ctVal) * pi ^ 2 *
            (prodDesc i.1 (N - 2) ctInvVal * prodDesc (i.1 + 1) (N - 1) ctInvVal *
              ctInvVal i.1) := by
          rw [hpiL, hpiR, prodDesc_succ_right (Nat.zero_le i.1) ctVal,
            prodDesc_succ_left hi ctInvVal, pow_two]; simp only [mul_assoc]
      _ = (prodDesc 0 i.1 ctVal * prodDesc 1 (i.1 + 1) ctVal) *
            (ctVal 0 * pi ^ 2 * ctInvVal (N - 2)) *
            (prodDesc i.1 (N - 2) ctInvVal * prodDesc (i.1 + 1) (N - 1) ctInvVal) := by
          rw [mul_assoc (ctVal i.1), ← hbL, hbR]; simp only [mul_assoc]
      _ = (prodDesc 0 i.1 ctVal * prodDesc 1 (i.1 + 1) ctVal) * pi ^ 2 *
            (prodDesc i.1 (N - 2) ctInvVal * prodDesc (i.1 + 1) (N - 1) ctInvVal) := by
          rw [h0N]
  exact hL.trans hR.symm

private theorem yInv_comm (i j : Fin N) :
    (yInv i : DoubleAffineHeckeCoxeter N R q tHalf) * yInv j = yInv j * yInv i := by
  have hlt : ∀ d (a b : Fin N), a.1 + d = b.1 →
      (yInv a : DoubleAffineHeckeCoxeter N R q tHalf) * yInv b = yInv b * yInv a := by
    intro d
    induction d with
    | zero => intro a b hab; obtain rfl := Fin.ext hab; rfl
    | succ d ih =>
      intro a b hab
      rcases eq_or_ne d 0 with rfl | hd
      · have h1 := yInv_comm_adj (N := N) (R := R) (q := q) (tHalf := tHalf) ⟨a.1, by omega⟩
        rwa [show (⟨a.1, by omega⟩ : Fin N) = a from rfl,
          show (⟨a.1 + 1, by omega⟩ : Fin N) = b from Fin.ext (by omega)] at h1
      · have hbm : b.1 - 1 < N - 1 := by omega
        let k : Fin (N - 1) := ⟨b.1 - 1, hbm⟩
        let b' : Fin N := ⟨b.1 - 1, by omega⟩
        have hy : (yInv b : DoubleAffineHeckeCoxeter N R q tHalf) = T k * yInv b' * T k := by
          have h1 := yInv_mul_T_eq (N := N) (R := R) (q := q) (tHalf := tHalf)
            (i := k) (i₀ := b') (i₁ := b) (by simp [k, b']) (by simp [k]; omega)
          have hkT : (T k : DoubleAffineHeckeCoxeter N R q tHalf) * ctInvVal k = 1 := by
            simpa [ctInvVal, hbm] using
              (unitT (N := N) (R := R) (q := q) (tHalf := tHalf) k).mul_inv
          calc yInv b = (T k * ctInvVal k) * yInv b := by rw [hkT, one_mul]
            _ = T k * yInv b' * T k := by rw [mul_assoc, ← h1, mul_assoc]
        have hTk : (T k : DoubleAffineHeckeCoxeter N R q tHalf) * yInv a = yInv a * T k := by
          have hinv := T_y_comm (N := N) (R := R) (q := q) (tHalf := tHalf)
            (i := k) (j := a) (by simp [k]; omega) (by simp [k]; omega)
          calc T k * yInv a
              = yInv a * (y a * T k) * yInv a := by rw [← mul_assoc (yInv a), yInv_mul_y, one_mul]
            _ = yInv a * (T k * y a * yInv a) := by rw [hinv]; simp only [mul_assoc]
            _ = yInv a * T k := by rw [mul_assoc (T k), y_mul_yInv, mul_one]
        have hib := ih a b' (by simp [b']; omega)
        calc yInv a * yInv b = (yInv a * T k) * yInv b' * T k := by rw [hy]; simp only [mul_assoc]
          _ = T k * (yInv a * yInv b') * T k := by rw [← hTk]; simp only [mul_assoc]
          _ = T k * yInv b' * (yInv a * T k) := by rw [hib]; simp only [mul_assoc]
          _ = yInv b * yInv a := by rw [← hTk, ← mul_assoc, ← hy]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · exact hlt (j.1 - i.1) i j (by omega)
  · obtain rfl := Fin.ext hij; rfl
  · exact (hlt (i.1 - j.1) j i (by omega)).symm

/-- Pairwise commutativity $y_i y_j = y_j y_i$ in `DoubleAffineHeckeCoxeter`. -/
theorem y_comm (i j : Fin N) :
    (y i : DoubleAffineHeckeCoxeter N R q tHalf) * y j = y j * y i := by
  calc y i * y j
      = y i * y j * (yInv i * (yInv j * y j) * y i) := by
        rw [yInv_mul_y, mul_one, yInv_mul_y, mul_one]
    _ = y i * (y j * yInv j) * yInv i * (y j * y i) := by
        simp only [mul_assoc]
        rw [← mul_assoc (yInv i), yInv_comm i j, mul_assoc (yInv j)]
    _ = y j * y i := by rw [y_mul_yInv, mul_one, y_mul_yInv, one_mul]

/-- Affine cross relation $y_1^{-1} X_0 y_1 X_0^{-1} = T_0^2$ in `DoubleAffineHeckeCoxeter`. -/
theorem yInv_one_X_zero_y_one_XInv_zero {i₀ i₁ : Fin N} {k : Fin (N - 1)} (h₀ : (i₀ : ℕ) = 0)
    (h₁ : (i₁ : ℕ) = 1) (hk : (k : ℕ) = 0) :
    (yInv i₁ : DoubleAffineHeckeCoxeter N R q tHalf) * X i₀ * y i₁ * XInv i₀ = T k * T k := by
  have hN : 2 ≤ N := by omega
  have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
  have hcommA : Commute (X i₀ : DoubleAffineHeckeCoxeter N R q tHalf)
      (prodAsc 1 (N - 1) ctVal) :=
    commute_prodAsc fun m hm _ ↦ by
      by_cases hmn : m < N - 1
      · simp only [ctVal, hmn, ↓reduceDIte, commute_iff_eq]
        exact (T_X_comm (by simp [h₀]; omega) (by simp [h₀])).symm
      · simp [ctVal, hmn]
  let tkInv : DoubleAffineHeckeCoxeter N R q tHalf :=
    ↑(unitT (N := N) (R := R) (q := q) (tHalf := tHalf) k)⁻¹
  have hD0 : (prodDesc 0 1 ctVal : DoubleAffineHeckeCoxeter N R q tHalf) = T k := by
    rw [prodDesc_succ_left (by omega : 0 < 1), prodDesc_self, one_mul]
    simp [ctVal, hk0, show 0 < N - 1 by omega]
  have hA0 : (prodAsc 0 1 ctInvVal : DoubleAffineHeckeCoxeter N R q tHalf) = tkInv := by
    rw [prodAsc_succ_left (by omega : 0 < 1), prodAsc_self, mul_one]
    simp [ctInvVal, hk0, show 0 < N - 1 by omega, tkInv]
  have hDA : (prodDesc 1 (N - 1) ctInvVal : DoubleAffineHeckeCoxeter N R q tHalf) *
      prodAsc 1 (N - 1) ctVal = 1 :=
    prodDesc_mul_prodAsc 1 (N - 1) ctVal ctInvVal (fun m _ _ ↦ ctInvVal_mul_ctVal m)
  have hTinv : (T k : DoubleAffineHeckeCoxeter N R q tHalf) * tkInv = 1 :=
    (unitT (N := N) (R := R) (q := q) (tHalf := tHalf) k).mul_inv
  rw [yInv_def, y_def, h₁, hD0, hA0]
  calc (T k * pi * prodDesc 1 (N - 1) ctInvVal) * X i₀ *
        (prodAsc 1 (N - 1) ctVal * piInv * tkInv) * XInv i₀
      = T k * pi * ((prodDesc 1 (N - 1) ctInvVal * prodAsc 1 (N - 1) ctVal) * X i₀) *
          piInv * tkInv * XInv i₀ := by
        simp only [mul_assoc]
        rw [← mul_assoc (X i₀) (prodAsc 1 (N - 1) ctVal), hcommA.eq]
        simp only [mul_assoc]
    _ = T k * (pi * X i₀) * piInv * tkInv * XInv i₀ := by
        rw [hDA, one_mul]; simp only [mul_assoc]
    _ = T k * X i₁ * (pi * piInv) * tkInv * XInv i₀ := by
        rw [pi_mul_X (i₁ := i₁) (by omega)]; simp only [mul_assoc]
    _ = T k * (T k * X i₀ * (T k * tkInv)) * XInv i₀ := by
        rw [pi_mul_piInv, mul_one, ← T_X_T (i := k) (i₀ := i₀) (i₁ := i₁) (by omega) (by omega)]
        simp only [mul_assoc]
    _ = T k * T k := by rw [hTinv, mul_one]; simp only [mul_assoc, X_mul_XInv, mul_one]

private theorem ctInvVal_comm_prodDesc {a b d : ℕ} (hbd : b + 1 ≤ d) :
    Commute (ctInvVal d : DoubleAffineHeckeCoxeter N R q tHalf) (prodDesc a b ctVal) := by
  refine commute_prodDesc fun k _ hkb ↦ ?_
  by_cases hdn : d < N - 1
  · simp only [ctInvVal, hdn, ↓reduceDIte]
    have hc : Commute (T ⟨d, hdn⟩ : DoubleAffineHeckeCoxeter N R q tHalf) (ctVal k) :=
      commute_T_ctVal (.inl (by dsimp; omega))
    rw [coe_unitT_inv]
    exact hc.sub_left (Algebra.commute_algebraMap_left ((tHalf : R) - ↑tHalf⁻¹) _)
  · simp [ctInvVal, hdn]

private theorem prodDesc_ctInvVal_mul_tailProd {k m : ℕ} (hkm : k + m ≤ N - 1) :
    (prodDesc k (k + m) ctInvVal : DoubleAffineHeckeCoxeter N R q tHalf) *
        ((List.range m).map (fun r ↦ prodDesc r (r + k + 1)
          (ctVal : ℕ → DoubleAffineHeckeCoxeter N R q tHalf))).prod =
      ((List.range m).map (fun r ↦ prodDesc r (r + k)
        (ctVal : ℕ → DoubleAffineHeckeCoxeter N R q tHalf))).prod := by
  induction m with
  | zero => simp [prodDesc_self]
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, prodDesc_succ_right (by omega : k ≤ k + m),
      List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton]
    have hcomm : Commute (ctInvVal (k + m) : DoubleAffineHeckeCoxeter N R q tHalf)
        ((List.range m).map (fun r ↦ prodDesc r (r + k) ctVal)).prod :=
      Commute.list_prod_right _ _ fun _ hx ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact ctInvVal_comm_prodDesc (by rw [List.mem_range] at hr; omega)
    calc (ctInvVal (k + m) * prodDesc k (k + m) ctInvVal) *
          (((List.range m).map (fun r ↦ prodDesc r (r + k + 1) ctVal)).prod *
            prodDesc m (m + k + 1) ctVal)
        = ctInvVal (k + m) *
            (prodDesc k (k + m) ctInvVal *
              ((List.range m).map (fun r ↦ prodDesc r (r + k + 1) ctVal)).prod) *
            prodDesc m (m + k + 1) ctVal := by simp only [mul_assoc]
      _ = (ctInvVal (k + m) * ((List.range m).map (fun r ↦ prodDesc r (r + k) ctVal)).prod) *
            prodDesc m (m + k + 1) ctVal := by rw [ih (by omega)]
      _ = ((List.range m).map (fun r ↦ prodDesc r (r + k) ctVal)).prod *
            (ctInvVal (k + m) * prodDesc m (m + k + 1) ctVal) := by rw [hcomm.eq, mul_assoc]
      _ = ((List.range m).map (fun r ↦ prodDesc r (r + k) ctVal)).prod *
            prodDesc m (m + k) ctVal := by
          rw [show m + k + 1 = (m + k) + 1 by omega, prodDesc_succ_right (by omega : m ≤ m + k),
            add_comm m k, ← mul_assoc (ctInvVal (k + m)), ctInvVal_mul_ctVal, one_mul]

private theorem tailProd_zero (m : ℕ) :
    ((List.range m).map (fun r ↦ prodDesc r (r + 0)
      (ctVal (N := N) (R := R) (q := q) (tHalf := tHalf)))).prod = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, one_mul, List.map_singleton,
      List.prod_singleton, add_zero, prodDesc_self]

private theorem list_drop_finRange_succ {M k : ℕ} (hk : k < M) :
    (List.finRange M).drop k = ⟨k, hk⟩ :: (List.finRange M).drop (k + 1) := by
  rw [← List.getElem_cons_drop (by simp only [List.length_finRange]; exact hk)]
  simp [List.getElem_finRange]

private theorem pi_mul_tailProd (m d : ℕ) (hmd : m + d ≤ N - 1) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) *
        ((List.range m).map (fun r ↦ prodDesc r (r + d) ctVal)).prod =
      ((List.range m).map (fun r ↦ prodDesc (r + 1) (r + 1 + d) ctVal)).prod * pi := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton, ← mul_assoc, ih (by omega), mul_assoc,
      pi_mul_prodDesc_ctVal (by omega), show m + d + 1 = m + 1 + d by omega, ← mul_assoc]

private theorem pi_pow_N_eq_prod_yInv :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N = ((List.finRange N).map yInv).prod := by
  have hdrop : ∀ m, m ≤ N →
      (((List.finRange N).drop (N - m)).map
          (yInv : Fin N → DoubleAffineHeckeCoxeter N R q tHalf)).prod =
        ((List.range m).map (fun r ↦ prodDesc r (r + (N - m))
          (ctVal : ℕ → DoubleAffineHeckeCoxeter N R q tHalf))).prod * pi ^ m := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.sub_zero, List.drop_of_length_le (by simp), List.map_nil, List.prod_nil,
        List.range_zero, List.map_nil, List.prod_nil, pow_zero, one_mul]
    | succ m ih =>
      have hk : N - (m + 1) < N := by omega
      have hsucc : N - (m + 1) + 1 = N - m := by omega
      rw [list_drop_finRange_succ hk, hsucc, List.map_cons, List.prod_cons, ih (by omega),
        yInv_def ⟨N - (m + 1), hk⟩]
      have h1 : prodDesc (N - (m + 1)) (N - 1) ctInvVal *
          ((List.range m).map (fun r ↦ prodDesc r (r + (N - m))
            (ctVal : ℕ → DoubleAffineHeckeCoxeter N R q tHalf))).prod =
          ((List.range m).map (fun r ↦ prodDesc r (r + (N - (m + 1)))
            (ctVal : ℕ → DoubleAffineHeckeCoxeter N R q tHalf))).prod := by
        have h' := prodDesc_ctInvVal_mul_tailProd (N := N) (R := R) (q := q) (tHalf := tHalf)
          (k := N - (m + 1)) (m := m) (by omega)
        rw [show N - (m + 1) + m = N - 1 by omega] at h'
        simpa [show ∀ r, r + (N - (m + 1)) + 1 = r + (N - m) from fun r ↦ by omega] using h'
      have h2 := pi_mul_tailProd (N := N) (R := R) (q := q) (tHalf := tHalf)
        m (N - (m + 1)) (by omega)
      calc prodDesc 0 (N - (m + 1)) ctVal * pi * prodDesc (N - (m + 1)) (N - 1) ctInvVal *
            (((List.range m).map (fun r ↦ prodDesc r (r + (N - m)) ctVal)).prod * pi ^ m)
          = prodDesc 0 (N - (m + 1)) ctVal *
              (pi * (prodDesc (N - (m + 1)) (N - 1) ctInvVal *
                ((List.range m).map (fun r ↦ prodDesc r (r + (N - m)) ctVal)).prod)) *
              pi ^ m := by simp only [mul_assoc]
        _ = prodDesc 0 (N - (m + 1)) ctVal * (pi *
              ((List.range m).map (fun r ↦ prodDesc r (r + (N - (m + 1))) ctVal)).prod) *
              pi ^ m := by rw [h1]
        _ = prodDesc 0 (N - (m + 1)) ctVal *
              ((List.range m).map (fun r ↦ prodDesc (r + 1) (r + 1 + (N - (m + 1))) ctVal)).prod *
              (pi * pi ^ m) := by rw [h2]; simp only [mul_assoc]
        _ = ((List.range (m + 1)).map (fun r ↦ prodDesc r (r + (N - (m + 1))) ctVal)).prod *
              pi ^ (m + 1) := by
            rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, zero_add,
              pow_succ']; simp only [Function.comp_def]
  have hfull := hdrop N le_rfl
  rw [Nat.sub_self, List.drop_zero, tailProd_zero, one_mul] at hfull
  exact hfull.symm

private theorem list_prod_yInv_mul_yProd :
    ((List.finRange N).map (yInv : Fin N → DoubleAffineHeckeCoxeter N R q tHalf)).prod *
        yProd = 1 := by
  rw [yProd_def]
  have hgen : ∀ l : List (Fin N),
      (l.map (yInv : Fin N → DoubleAffineHeckeCoxeter N R q tHalf)).prod * (l.map y).prod = 1 := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, mul_assoc]
      have hcomm : Commute (y a : DoubleAffineHeckeCoxeter N R q tHalf) (l.map y).prod :=
        Commute.list_prod_right _ _ fun _ hy ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact (commute_iff_eq _ _).mpr (y_comm a b)
      calc yInv a * ((l.map yInv).prod * (y a * (l.map y).prod))
          = yInv a * (((l.map yInv).prod * (l.map y).prod) * y a) := by
            rw [hcomm.eq]; simp only [mul_assoc]
        _ = 1 := by rw [ih, one_mul, yInv_mul_y]
  exact hgen _

private theorem pi_pow_N_mul_yProd :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N * yProd = 1 := by
  rw [pi_pow_N_eq_prod_yInv]; exact list_prod_yInv_mul_yProd

private theorem yProd_mul_pi_pow_N :
    (yProd : DoubleAffineHeckeCoxeter N R q tHalf) * pi ^ N = 1 := by
  have hc : (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N * yProd = 1 := pi_pow_N_mul_yProd
  let u : (DoubleAffineHeckeCoxeter N R q tHalf)ˣ :=
    (unitPi (N := N) (R := R) (q := q) (tHalf := tHalf)) ^ N
  have hu : (u : DoubleAffineHeckeCoxeter N R q tHalf) = pi ^ N := by simp [u]
  rw [← hu] at hc ⊢
  have hy : (yProd : DoubleAffineHeckeCoxeter N R q tHalf) = ↑u⁻¹ := by
    calc (yProd : DoubleAffineHeckeCoxeter N R q tHalf)
        = (↑u⁻¹ * ↑u) * yProd := by rw [Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (↑u * yProd) := mul_assoc _ _ _
      _ = ↑u⁻¹ := by rw [hc, mul_one]
  rw [hy, Units.inv_mul]

/-- Toroidal relation $(\prod_i y_i) X_j = q\, X_j (\prod_i y_i)$ in `DoubleAffineHeckeCoxeter`. -/
theorem yProd_mul_X (j : Fin N) :
    (yProd : DoubleAffineHeckeCoxeter N R q tHalf) * X j = (q : R) • (X j * yProd) := by
  have hpi := pi_pow_N_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) j
  calc (yProd : DoubleAffineHeckeCoxeter N R q tHalf) * X j
      = yProd * X j * (pi ^ N * yProd) := by rw [pi_pow_N_mul_yProd, mul_one]
    _ = yProd * ((q : R) • ((↑q⁻¹ : R) • (X j * pi ^ N))) * yProd := by
        rw [smul_smul, Units.mul_inv, one_smul]; simp only [mul_assoc]
    _ = (q : R) • ((yProd * (pi ^ N * X j)) * yProd) := by
        rw [← hpi, mul_smul_comm, smul_mul_assoc]
    _ = (q : R) • (X j * yProd) := by
        rw [← mul_assoc yProd (pi ^ N), yProd_mul_pi_pow_N, one_mul]

private theorem commute_T_XProd (i : Fin (N - 1)) :
    Commute (T i : DoubleAffineHeckeCoxeter N R q tHalf) XProd := by
  rw [XProd_def]
  have hi0 : i.1 < N := by omega
  have hi1 : i.1 + 1 < N := by omega
  let i₀ : Fin N := ⟨i.1, hi0⟩
  let i₁ : Fin N := ⟨i.1 + 1, hi1⟩
  have hX01 : (T i : DoubleAffineHeckeCoxeter N R q tHalf) * (X i₀ * X i₁) =
      (X i₀ * X i₁) * T i := by
    let u : (DoubleAffineHeckeCoxeter N R q tHalf)ˣ :=
      unitT (N := N) (R := R) (q := q) (tHalf := tHalf) i
    let uInv : DoubleAffineHeckeCoxeter N R q tHalf := ↑u⁻¹
    have hu1 : (DoubleAffineHeckeCoxeter.T i : DoubleAffineHeckeCoxeter N R q tHalf) * uInv = 1 :=
      u.mul_inv
    have hu2 : uInv * (DoubleAffineHeckeCoxeter.T i : DoubleAffineHeckeCoxeter N R q tHalf) = 1 :=
      u.inv_mul
    have hrel : (DoubleAffineHeckeCoxeter.T i : DoubleAffineHeckeCoxeter N R q tHalf) *
        X i₀ * T i = X i₁ :=
      T_X_T (i := i) (i₀ := i₀) (i₁ := i₁) rfl rfl
    have h1 : (DoubleAffineHeckeCoxeter.T i : DoubleAffineHeckeCoxeter N R q tHalf) *
        X i₀ = X i₁ * uInv := by
      rw [← hrel, mul_assoc, hu1, mul_one]
    have h2 : uInv * (DoubleAffineHeckeCoxeter.X i₁ : DoubleAffineHeckeCoxeter N R q tHalf) =
        X i₀ * T i := by
      rw [← hrel, ← mul_assoc uInv, ← mul_assoc uInv, hu2, one_mul]
    calc (DoubleAffineHeckeCoxeter.T i : DoubleAffineHeckeCoxeter N R q tHalf) * (X i₀ * X i₁)
        = (T i * X i₀) * X i₁ := by rw [← mul_assoc]
      _ = X i₁ * (uInv * X i₁) := by rw [h1, mul_assoc]
      _ = (X i₀ * X i₁) * T i := by rw [h2, ← mul_assoc, X_comm i₁ i₀]
  have hsplit : (List.finRange N).map (X : Fin N → DoubleAffineHeckeCoxeter N R q tHalf) =
      ((List.finRange N).take i.1).map X ++ [X i₀, X i₁] ++
        ((List.finRange N).drop (i.1 + 2)).map X := by
    have hr := List.take_append_drop i.1 (List.finRange N)
    have hr2 : (List.finRange N).drop i.1 = i₀ :: i₁ :: (List.finRange N).drop (i.1 + 2) := by
      rw [list_drop_finRange_succ hi0, list_drop_finRange_succ hi1]
    have hL : List.finRange N =
        (List.finRange N).take i.1 ++ [i₀, i₁] ++ (List.finRange N).drop (i.1 + 2) := by
      conv_lhs => rw [← hr, hr2]
      simp
    conv_lhs => rw [hL]
    simp only [List.map_append, List.map_cons, List.map_nil]
  rw [hsplit, List.prod_append, List.prod_append, List.prod_cons, List.prod_singleton]
  refine Commute.mul_right (Commute.mul_right ?_ ((commute_iff_eq _ _).mpr hX01)) ?_
  · refine Commute.list_prod_right _ _ fun _ hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
      exact (commute_iff_eq _ _).mpr (T_X_comm (by simp; omega) (by simp; omega))
  · refine Commute.list_prod_right _ _ fun _ hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
      simp only [List.getElem_drop, List.getElem_finRange]
      exact (commute_iff_eq _ _).mpr (T_X_comm (by simp; omega) (by simp; omega))

private theorem pi_pow_mul_X (m : ℕ) (hm : m < N) :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ m *
        X ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ = X ⟨m, hm⟩ * pi ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc,
      pi_mul_X (i₀ := ⟨m, by omega⟩) (i₁ := ⟨m + 1, hm⟩) rfl, mul_assoc, ← pow_succ']

private theorem pi_mul_XProd :
    (pi : DoubleAffineHeckeCoxeter N R q tHalf) * XProd = (↑q⁻¹ : R) • (XProd * pi) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : N - 1 < N := by omega
  let Xat : ℕ → DoubleAffineHeckeCoxeter N R q tHalf := fun r ↦ if hr : r < N then X ⟨r, hr⟩ else 1
  have h1 := pi_pow_N_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) ⟨0, hN0⟩
  have h2 := pi_pow_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) (N - 1) hN1
  have hpow : (pi : DoubleAffineHeckeCoxeter N R q tHalf) ^ N = pi * pi ^ (N - 1) := by
    rw [← pow_succ', show N - 1 + 1 = N by omega]
  have hinv := pi_pow_mul_piInv_pow (N := N) (R := R) (q := q) (tHalf := tHalf) (N - 1)
  have hlast : (pi : DoubleAffineHeckeCoxeter N R q tHalf) * X ⟨N - 1, hN1⟩ =
      (↑q⁻¹ : R) • (X ⟨0, hN0⟩ * pi) := by
    calc pi * X ⟨N - 1, hN1⟩
        = pi * (X ⟨N - 1, hN1⟩ * pi ^ (N - 1) * piInv ^ (N - 1)) := by
          rw [mul_assoc (X ⟨N - 1, hN1⟩), hinv, mul_one]
      _ = (pi ^ N * X ⟨0, hN0⟩) * piInv ^ (N - 1) := by
          rw [← h2, ← mul_assoc pi, ← mul_assoc pi, ← hpow]
      _ = (↑q⁻¹ : R) • (X ⟨0, hN0⟩ * (pi * (pi ^ (N - 1) * piInv ^ (N - 1)))) := by
          rw [h1, smul_mul_assoc, hpow]; simp only [mul_assoc]
      _ = (↑q⁻¹ : R) • (X ⟨0, hN0⟩ * pi) := by rw [hinv, mul_one]
  have hshift : ∀ m, m ≤ N - 1 →
      (pi : DoubleAffineHeckeCoxeter N R q tHalf) * ((List.range m).map Xat).prod =
        ((List.range m).map (fun r ↦ Xat (r + 1))).prod * pi := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : m < N := by omega
      have hm2 : m + 1 < N := by omega
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append,
        List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
        List.prod_singleton, ← mul_assoc, ih (by omega), mul_assoc]
      simp only [Xat, hm1, hm2, ↓reduceDIte]
      rw [pi_mul_X (i₀ := ⟨m, hm1⟩) (i₁ := ⟨m + 1, hm2⟩) rfl, ← mul_assoc]
  have hfin : (XProd : DoubleAffineHeckeCoxeter N R q tHalf) = ((List.range N).map Xat).prod := by
    rw [XProd_def]; congr 1
    refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
    simp only [List.length_map, List.length_finRange] at h₁
    simp [Xat, h₁]
  have hX0comm : Commute ((List.range (N - 1)).map (fun r ↦ Xat (r + 1))).prod (X ⟨0, hN0⟩) :=
    Commute.list_prod_left _ _ fun _ hx ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      by_cases hr : r + 1 < N
      · simp only [Xat, hr, ↓reduceDIte]; exact (commute_iff_eq _ _).mpr (X_comm _ _)
      · simp [Xat, hr]
  have hXProd1 : (XProd : DoubleAffineHeckeCoxeter N R q tHalf) =
      ((List.range (N - 1)).map Xat).prod * X ⟨N - 1, hN1⟩ := by
    have hrange : List.range N = List.range (N - 1) ++ [N - 1] := by
      have hn : N = (N - 1).succ := by omega
      exact (congrArg List.range hn).trans List.range_succ
    rw [hfin, hrange, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    simp [Xat, hN1]
  have hXProd2 : X ⟨0, hN0⟩ * ((List.range (N - 1)).map (fun r ↦ Xat (r + 1))).prod = XProd := by
    have hrange : List.range N = 0 :: (List.range (N - 1)).map (· + 1) := by
      have hn : N = (N - 1).succ := by omega
      exact (congrArg List.range hn).trans List.range_succ_eq_map
    rw [hfin, hrange, List.map_cons, List.prod_cons, List.map_map]
    simp [Xat, hN0, Function.comp_def]
  calc (pi : DoubleAffineHeckeCoxeter N R q tHalf) * XProd
      = (pi * ((List.range (N - 1)).map Xat).prod) * X ⟨N - 1, hN1⟩ := by
        rw [hXProd1, ← mul_assoc]
    _ = ((List.range (N - 1)).map (fun r ↦ Xat (r + 1))).prod * (pi * X ⟨N - 1, hN1⟩) := by
        rw [hshift (N - 1) le_rfl, mul_assoc]
    _ = (↑q⁻¹ : R) • ((((List.range (N - 1)).map
            (fun r ↦ Xat (r + 1))).prod * X ⟨0, hN0⟩) * pi) := by
        rw [hlast, mul_smul_comm, ← mul_assoc]
    _ = (↑q⁻¹ : R) • (XProd * pi) := by rw [hX0comm.eq, hXProd2]

/-- Toroidal relation $(\prod_i X_i) y_j = q^{-1}\, y_j (\prod_i X_i)$ in
`DoubleAffineHeckeCoxeter`. -/
theorem XProd_mul_y (j : Fin N) :
    (XProd : DoubleAffineHeckeCoxeter N R q tHalf) * y j = (↑q⁻¹ : R) • (y j * XProd) := by
  have hcomm_ctVal : ∀ k, Commute (XProd : DoubleAffineHeckeCoxeter N R q tHalf) (ctVal k) :=
    fun k ↦ by
      by_cases hk : k < N - 1
      · simp only [ctVal, hk, ↓reduceDIte]; exact (commute_T_XProd ⟨k, hk⟩).symm
      · simp [ctVal, hk]
  have hcomm_ctInvVal :
      ∀ k, Commute (XProd : DoubleAffineHeckeCoxeter N R q tHalf) (ctInvVal k) := fun k ↦ by
    by_cases hk : k < N - 1
    · simp only [ctInvVal, hk, ↓reduceDIte, coe_unitT_inv]
      exact (commute_T_XProd ⟨k, hk⟩).symm.sub_right (Algebra.commute_algebraMap_right _ _)
    · simp [ctInvVal, hk]
  have hcomm1 := commute_prodAsc (a := j.1) (b := N - 1) fun k _ _ ↦ hcomm_ctVal k
  have hcomm2 := commute_prodAsc (a := 0) (b := j.1) fun k _ _ ↦ hcomm_ctInvVal k
  have hpiInv : (XProd : DoubleAffineHeckeCoxeter N R q tHalf) * piInv =
      (↑q⁻¹ : R) • (piInv * XProd) := by
    calc (XProd : DoubleAffineHeckeCoxeter N R q tHalf) * piInv
        = piInv * (pi * XProd) * piInv := by rw [← mul_assoc piInv, piInv_mul_pi, one_mul]
      _ = (↑q⁻¹ : R) • (piInv * XProd) := by
          rw [pi_mul_XProd, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc, pi_mul_piInv,
            mul_one]
  rw [y_def]
  calc XProd * (prodAsc j.1 (N - 1) ctVal * piInv * prodAsc 0 j.1 ctInvVal)
      = prodAsc j.1 (N - 1) ctVal * ((XProd * piInv) * prodAsc 0 j.1 ctInvVal) := by
        rw [← mul_assoc XProd, ← mul_assoc XProd, hcomm1.eq]; simp only [mul_assoc]
    _ = (↑q⁻¹ : R) • (prodAsc j.1 (N - 1) ctVal * piInv * (XProd * prodAsc 0 j.1 ctInvVal)) := by
        rw [hpiInv, smul_mul_assoc, mul_smul_comm]; simp only [mul_assoc]
    _ = (↑q⁻¹ : R) • (prodAsc j.1 (N - 1) ctVal * piInv * prodAsc 0 j.1 ctInvVal * XProd) := by
        rw [hcomm2.eq]; simp only [mul_assoc]

/-- Canonical $R$-algebra homomorphism from the Bernstein presentation `DoubleAffineHeckeAlgebra`
to the Coxeter presentation `DoubleAffineHeckeCoxeter`. -/
def toCoxeter : DoubleAffineHeckeAlgebra N R q tHalf →ₐ[R] DoubleAffineHeckeCoxeter N R q tHalf :=
  DoubleAffineHeckeAlgebra.lift T X XInv y yInv T_mul_self (fun h ↦ T_comm (.inl h))
    (fun h ↦ T_braid (.inl h)) X_mul_XInv XInv_mul_X y_mul_yInv yInv_mul_y X_comm y_comm
    (fun h₀ h₁ ↦ T_X_T h₀ h₁) (fun h₀ h₁ ↦ TInv_y_TInv h₀ h₁) (fun h₀ h₁ ↦ T_X_comm h₀ h₁)
    (fun h₀ h₁ ↦ T_y_comm h₀ h₁) (fun h₀ h₁ hk ↦ yInv_one_X_zero_y_one_XInv_zero h₀ h₁ hk)
    (fun j ↦ by simpa only [yProd_def] using yProd_mul_X j)
    (fun j ↦ by simpa only [XProd_def] using XProd_mul_y j)

/-- Canonical $R$-algebra homomorphism from the Coxeter presentation `DoubleAffineHeckeCoxeter`
to the Bernstein presentation `DoubleAffineHeckeAlgebra`. -/
def ofCoxeter : DoubleAffineHeckeCoxeter N R q tHalf →ₐ[R] DoubleAffineHeckeAlgebra N R q tHalf :=
  DoubleAffineHeckeCoxeter.lift
    (DoubleAffineHeckeAlgebra.T : Fin (N - 1) → DoubleAffineHeckeAlgebra N R q tHalf)
    DoubleAffineHeckeAlgebra.X DoubleAffineHeckeAlgebra.XInv coxeterPi
    ↑(coxeterPiUnit (N := N) (R := R) (q := q) (tHalf := tHalf))⁻¹
    DoubleAffineHeckeAlgebra.T_mul_self (fun h ↦ DoubleAffineHeckeAlgebra.T_comm (.inl h))
    (fun h ↦ DoubleAffineHeckeAlgebra.T_braid (.inl h)) DoubleAffineHeckeAlgebra.X_mul_XInv
    DoubleAffineHeckeAlgebra.XInv_mul_X DoubleAffineHeckeAlgebra.X_comm
    (fun h₀ h₁ ↦ DoubleAffineHeckeAlgebra.T_X_T h₀ h₁)
    (fun h₀ h₁ ↦ DoubleAffineHeckeAlgebra.T_X_comm h₀ h₁)
    (by rw [← coe_coxeterPiUnit (N := N) (R := R) (q := q) (tHalf := tHalf), Units.mul_inv])
    (by rw [← coe_coxeterPiUnit (N := N) (R := R) (q := q) (tHalf := tHalf), Units.inv_mul])
    (fun {i₀ i₁} h ↦ by
      have hi : i₀.1 + 1 < N := by rw [h]; exact i₁.2
      have h1 := coxeterPi_mul_X (N := N) (R := R) (q := q) (tHalf := tHalf) hi
      rwa [show (⟨i₀.1 + 1, hi⟩ : Fin N) = i₁ from Fin.ext h] at h1)
    (fun j ↦ coxeterPi_pow_N_mul_X j)
    (fun {k k₁} h ↦ by
      have hk : (k : ℕ) + 1 < N - 1 := by rw [h]; exact k₁.2
      have h1 := coxeterPi_mul_T (N := N) (R := R) (q := q) (tHalf := tHalf) hk
      rwa [show (⟨(k : ℕ) + 1, hk⟩ : Fin (N - 1)) = k₁ from Fin.ext h] at h1)
    (fun i ↦ coxeterPi_pow_N_mul_T i)

@[simp] lemma toCoxeter_T (i : Fin (N - 1)) :
    toCoxeter (DoubleAffineHeckeAlgebra.T i : DoubleAffineHeckeAlgebra N R q tHalf) =
      DoubleAffineHeckeCoxeter.T i := DoubleAffineHeckeAlgebra.lift_T i

@[simp] lemma toCoxeter_X (i : Fin N) :
    toCoxeter (DoubleAffineHeckeAlgebra.X i : DoubleAffineHeckeAlgebra N R q tHalf) =
      DoubleAffineHeckeCoxeter.X i := DoubleAffineHeckeAlgebra.lift_X i

@[simp] lemma toCoxeter_XInv (i : Fin N) :
    toCoxeter (DoubleAffineHeckeAlgebra.XInv i : DoubleAffineHeckeAlgebra N R q tHalf) =
      DoubleAffineHeckeCoxeter.XInv i := DoubleAffineHeckeAlgebra.lift_XInv i

@[simp] lemma toCoxeter_Y (i : Fin N) :
    toCoxeter (Y i : DoubleAffineHeckeAlgebra N R q tHalf) = y i :=
  DoubleAffineHeckeAlgebra.lift_Y i

@[simp] lemma toCoxeter_YInv (i : Fin N) :
    toCoxeter (YInv i : DoubleAffineHeckeAlgebra N R q tHalf) = yInv i :=
  DoubleAffineHeckeAlgebra.lift_YInv i

@[simp] lemma ofCoxeter_T (i : Fin (N - 1)) :
    ofCoxeter (DoubleAffineHeckeCoxeter.T i : DoubleAffineHeckeCoxeter N R q tHalf) =
      DoubleAffineHeckeAlgebra.T i := DoubleAffineHeckeCoxeter.lift_T i

@[simp] lemma ofCoxeter_X (i : Fin N) :
    ofCoxeter (DoubleAffineHeckeCoxeter.X i : DoubleAffineHeckeCoxeter N R q tHalf) =
      DoubleAffineHeckeAlgebra.X i := DoubleAffineHeckeCoxeter.lift_X i

@[simp] lemma ofCoxeter_XInv (i : Fin N) :
    ofCoxeter (DoubleAffineHeckeCoxeter.XInv i : DoubleAffineHeckeCoxeter N R q tHalf) =
      DoubleAffineHeckeAlgebra.XInv i := DoubleAffineHeckeCoxeter.lift_XInv i

@[simp] lemma ofCoxeter_pi :
    ofCoxeter (pi : DoubleAffineHeckeCoxeter N R q tHalf) = coxeterPi :=
  DoubleAffineHeckeCoxeter.lift_pi

@[simp] lemma ofCoxeter_piInv :
    ofCoxeter (piInv : DoubleAffineHeckeCoxeter N R q tHalf) =
      ↑(coxeterPiUnit (N := N) (R := R) (q := q) (tHalf := tHalf))⁻¹ :=
  DoubleAffineHeckeCoxeter.lift_piInv

private lemma ofCoxeter_ctVal (k : ℕ) :
    ofCoxeter (ctVal (N := N) (R := R) (q := q) (tHalf := tHalf) k) = tVal k := by
  rw [ctVal_def, tVal_def]; split_ifs <;> simp

private lemma ofCoxeter_ctInvVal (k : ℕ) :
    ofCoxeter (ctInvVal (N := N) (R := R) (q := q) (tHalf := tHalf) k) = tInvVal k := by
  rw [ctInvVal_def, tInvVal_def]
  split_ifs with hk
  · rw [DoubleAffineHeckeCoxeter.coe_unitT_inv, map_sub, AlgHom.commutes, ofCoxeter_T,
      DoubleAffineHeckeAlgebra.coe_unitT_inv]
  · exact map_one _

private lemma toCoxeter_tVal (k : ℕ) :
    toCoxeter (tVal (N := N) (R := R) (q := q) (tHalf := tHalf) k) = ctVal k := by
  rw [tVal_def, ctVal_def]; split_ifs <;> simp

/-- Canonical $R$-algebra isomorphism between the Bernstein and Coxeter presentations of the
type-$GL_N$ double affine Hecke algebra. -/
def bernsteinEquivCoxeter :
    DoubleAffineHeckeAlgebra N R q tHalf ≃ₐ[R] DoubleAffineHeckeCoxeter N R q tHalf :=
  AlgEquiv.ofAlgHom toCoxeter ofCoxeter
    (hom_ext (fun i ↦ by simp) (fun i ↦ by simp) (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ofCoxeter_pi, coxeterPi_def,
        DoubleAffineHeckeAlgebra.coxeterPiAt_def, Fin.val_zero, prodAsc_self, one_mul, map_mul,
        toCoxeter_YInv]
      change yInv (0 : Fin N) * toCoxeter.toMonoidHom (prodAsc 0 (N - 1) tVal) = pi
      rw [map_prodAsc]
      have hf : (fun k ↦ (toCoxeter.toMonoidHom (tVal k : DoubleAffineHeckeAlgebra N R q tHalf) :
          DoubleAffineHeckeCoxeter N R q tHalf)) = ctVal := funext toCoxeter_tVal
      simp only [hf, yInv_def, Fin.val_zero, prodDesc_self, one_mul, mul_assoc]
      rw [prodDesc_mul_prodAsc 0 (N - 1) ctVal ctInvVal (fun k _ _ ↦ ctInvVal_mul_ctVal k),
        mul_one]))
    (DoubleAffineHeckeAlgebra.hom_ext (fun i ↦ by simp) (fun i ↦ by simp) (fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toCoxeter_Y]
      have hyinv : ofCoxeter (yInv i : DoubleAffineHeckeCoxeter N R q tHalf) = YInv i := by
        rw [yInv_def, map_mul, map_mul, ofCoxeter_pi]
        change ofCoxeter.toMonoidHom (prodDesc 0 i.1 ctVal) * coxeterPi *
          ofCoxeter.toMonoidHom (prodDesc i.1 (N - 1) ctInvVal) = YInv i
        rw [map_prodDesc, map_prodDesc]
        have hf1 : (fun k ↦ (ofCoxeter.toMonoidHom (ctVal k :
            DoubleAffineHeckeCoxeter N R q tHalf) : DoubleAffineHeckeAlgebra N R q tHalf)) =
            tVal := funext ofCoxeter_ctVal
        have hf2 : (fun k ↦ (ofCoxeter.toMonoidHom (ctInvVal k :
            DoubleAffineHeckeCoxeter N R q tHalf) : DoubleAffineHeckeAlgebra N R q tHalf)) =
            tInvVal := funext ofCoxeter_ctInvVal
        simp only [hf1, hf2, ← YInv_eq_coxeterPi i]
      calc ofCoxeter (y i : DoubleAffineHeckeCoxeter N R q tHalf)
          = ofCoxeter (y i) * (YInv i * Y i) := by rw [YInv_mul_Y, mul_one]
        _ = (ofCoxeter (y i) * ofCoxeter (yInv i)) * Y i := by rw [← hyinv, mul_assoc]
        _ = Y i := by rw [← map_mul, y_mul_yInv, map_one, one_mul]))

@[simp] theorem bernsteinEquivCoxeter_T (i : Fin (N - 1)) :
    bernsteinEquivCoxeter (DoubleAffineHeckeAlgebra.T i : DoubleAffineHeckeAlgebra N R q tHalf) =
      DoubleAffineHeckeCoxeter.T i := toCoxeter_T i

@[simp] theorem bernsteinEquivCoxeter_X (i : Fin N) :
    bernsteinEquivCoxeter (DoubleAffineHeckeAlgebra.X i : DoubleAffineHeckeAlgebra N R q tHalf) =
      DoubleAffineHeckeCoxeter.X i := toCoxeter_X i

@[simp] theorem bernsteinEquivCoxeter_XInv (i : Fin N) :
    bernsteinEquivCoxeter (DoubleAffineHeckeAlgebra.XInv i : DoubleAffineHeckeAlgebra N R q tHalf) =
      DoubleAffineHeckeCoxeter.XInv i := toCoxeter_XInv i

@[simp] theorem bernsteinEquivCoxeter_Y (i : Fin N) :
    bernsteinEquivCoxeter (Y i : DoubleAffineHeckeAlgebra N R q tHalf) = y i := toCoxeter_Y i

@[simp] theorem bernsteinEquivCoxeter_YInv (i : Fin N) :
    bernsteinEquivCoxeter (YInv i : DoubleAffineHeckeAlgebra N R q tHalf) = yInv i :=
  toCoxeter_YInv i

@[simp] theorem bernsteinEquivCoxeter_symm_T (i : Fin (N - 1)) :
    bernsteinEquivCoxeter.symm (DoubleAffineHeckeCoxeter.T i :
      DoubleAffineHeckeCoxeter N R q tHalf) = DoubleAffineHeckeAlgebra.T i := ofCoxeter_T i

@[simp] theorem bernsteinEquivCoxeter_symm_X (i : Fin N) :
    bernsteinEquivCoxeter.symm (DoubleAffineHeckeCoxeter.X i :
      DoubleAffineHeckeCoxeter N R q tHalf) = DoubleAffineHeckeAlgebra.X i := ofCoxeter_X i

@[simp] theorem bernsteinEquivCoxeter_symm_XInv (i : Fin N) :
    bernsteinEquivCoxeter.symm (DoubleAffineHeckeCoxeter.XInv i :
      DoubleAffineHeckeCoxeter N R q tHalf) = DoubleAffineHeckeAlgebra.XInv i := ofCoxeter_XInv i

@[simp] theorem bernsteinEquivCoxeter_symm_pi :
    bernsteinEquivCoxeter.symm (pi : DoubleAffineHeckeCoxeter N R q tHalf) = coxeterPi :=
  ofCoxeter_pi

@[simp] theorem bernsteinEquivCoxeter_symm_piInv :
    bernsteinEquivCoxeter.symm (piInv : DoubleAffineHeckeCoxeter N R q tHalf) =
      ↑(coxeterPiUnit (N := N) (R := R) (q := q) (tHalf := tHalf))⁻¹ := ofCoxeter_piInv

end EquivBernstein

end DoubleAffineHeckeCoxeter
