module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Finite Free Monic Drinfeld Basis Towers, Congruence Kernels, and Regular Parameter Flatness

This module formalizes the commutative-algebraic and group-theoretic foundations of universal
Drinfeld $\pi^m$-level structure rings over regular local Lubin–Tate deformation bases following
N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves* (1985), Chapter 1, Theorem 1.10.1,
and M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
Chapter II, Propositions II.2.1–II.2.3:

1. **Iterated Monic Splitting Towers (`PolyTower`, `MonicQuotTower`)**: Over any commutative ring
   `R`, we construct the `k`-step polynomial quotient telescope `PolyTower R k` and its top algebra
   `MonicQuotTower R k T` (`R → AdjoinRoot P₁ → ⋯ → AdjoinRoot P_k`). When every step is monic
   (`IsMonicTower T`), we construct an explicit basis `monicTowerBasis` indexed by
   `Fin (towerDegreeProduct T)` and prove via `Module.Basis.smulTower`, `Module.Finite.trans`,
   `Module.Flat.trans`, and `Algebra.IsIntegral.trans` that `MonicQuotTower R k T` is finitely
   generated, free, flat, and integral over `R` of rank `towerDegreeProduct T`, with `IsLocalHom`
   descent when every step has positive degree (`IsPositiveMonicTower T`).
2. **Drinfeld Level-$1$ Basis Rank (`drinfeldStepDegree`, `glFiniteOrder`, `drinfeldBasisTower`)**:
   Specializing `weierstrassTower` to `d_i = q^n - q^i` gives `glFiniteOrder q n` with positivity
   for `q ≥ 2`, formulas for `n = 1, 2, 3`, and free rank `glFiniteOrder q n`.
3. **Principal Congruence Kernels (`reduceGL`, `congruenceLiftGL`, `congruenceKerMulEquiv`)**:
   For `1 ≤ q` and `1 ≤ m`, `congruenceKerMulEquiv` establishes the group isomorphism between
   `Multiplicative (Matrix (Fin n) (Fin n) (ZMod q))` and `ker(GL_n(ℤ/q^{m+1}ℤ) → GL_n(ℤ/q^mℤ))`,
   yielding commutativity and exact cardinality `q ^ (n ^ 2)` (including `ZMod (p ^ 2) → ZMod p`).
4. **Regular Parameter and Length-$2$ Regular Sequence Preservation (`IsRegularSeqTwo`)**:
   Flat and monic Drinfeld towers preserve non-zero-divisors (DVR uniformizers, `MvPowerSeries`
   scalars and coordinates) and length-$2$ regular sequences on `Polynomial R` and `PowerSeries R`.
5. **Witnesses (`n = 2, p = 3`) and `m = 0` Sharpness**: Concrete `(q, n) = (3, 2)` rank `48` and
   kernel cardinality `81`, non-commutativity of `GL_n(R)` (`n ≥ 2`), and failure at `m = 0`.

## Main declarations

* `ShimuraVarieties.RegularLocalFlatness.PolyTower`,
  `ShimuraVarieties.RegularLocalFlatness.MonicQuotTower`,
  `ShimuraVarieties.RegularLocalFlatness.IsMonicTower`,
  `ShimuraVarieties.RegularLocalFlatness.IsPositiveMonicTower`,
  `ShimuraVarieties.RegularLocalFlatness.towerDegreeProduct`.
* `ShimuraVarieties.RegularLocalFlatness.monicTowerBasis`,
  `ShimuraVarieties.RegularLocalFlatness.monicQuotTower_free`,
  `ShimuraVarieties.RegularLocalFlatness.monicQuotTower_finite`,
  `ShimuraVarieties.RegularLocalFlatness.monicQuotTower_flat`,
  `ShimuraVarieties.RegularLocalFlatness.monicQuotTower_rank_eq`,
  `ShimuraVarieties.RegularLocalFlatness.monicQuotTower_isLocalHom`.
* `ShimuraVarieties.RegularLocalFlatness.purePowerTower`,
  `ShimuraVarieties.RegularLocalFlatness.weierstrassTower`,
  `ShimuraVarieties.RegularLocalFlatness.drinfeldStepDegree`,
  `ShimuraVarieties.RegularLocalFlatness.glFiniteOrder`,
  `ShimuraVarieties.RegularLocalFlatness.drinfeldBasisTower`,
  `ShimuraVarieties.RegularLocalFlatness.drinfeldBasisTowerBasis`,
  `ShimuraVarieties.RegularLocalFlatness.drinfeldBasisTower_rank_eq`.
* `ShimuraVarieties.RegularLocalFlatness.reduceGL`,
  `ShimuraVarieties.RegularLocalFlatness.scaleLift`,
  `ShimuraVarieties.RegularLocalFlatness.congruenceMatrix`,
  `ShimuraVarieties.RegularLocalFlatness.congruenceLiftGL`,
  `ShimuraVarieties.RegularLocalFlatness.congruenceKerMulEquiv`,
  `ShimuraVarieties.RegularLocalFlatness.card_ker_reduceGL_pow_succ`,
  `ShimuraVarieties.RegularLocalFlatness.card_ker_reduceGL_sq_prime`.
* `ShimuraVarieties.RegularLocalFlatness.IsRegularSeqTwo`,
  `ShimuraVarieties.RegularLocalFlatness.isRegularSeqTwo_of_flat`,
  `ShimuraVarieties.RegularLocalFlatness.isRegularSeqTwo_monicQuotTower`,
  `ShimuraVarieties.RegularLocalFlatness.isRegularSeqTwo_powerSeries_C_X`,
  `ShimuraVarieties.RegularLocalFlatness.isRegularSeqTwo_drinfeldBasisTower_powerSeries`.
* `ShimuraVarieties.RegularLocalFlatness.glFiniteOrder_three_two`,
  `ShimuraVarieties.RegularLocalFlatness.card_ker_reduceGL_two_nine_three`,
  `ShimuraVarieties.RegularLocalFlatness.one_add_mul_one_add_ne`,
  `ShimuraVarieties.RegularLocalFlatness.congruenceMatrix_mul_ne_at_zero`,
  `ShimuraVarieties.RegularLocalFlatness.exists_mul_ne_comm_gl`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Princeton Univ. Press, 1985,
  Ch. 1, §1.10, Theorem 1.10.1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Princeton Univ. Press, 2001, Ch. II, §II.2, Propositions II.2.1–II.2.3.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1986, §§7, 16, 23.
-/

@[expose] public section

noncomputable section

namespace ShimuraVarieties.RegularLocalFlatness

open Polynomial TensorProduct

universe u v w

/-! ### 1. Inductive Monic Deformation and Splitting Towers -/

/-- Inductive `k`-step polynomial quotient telescope over a commutative ring `R`. -/
def PolyTower (R : Type u) [CommRing R] : ℕ → Type u
  | 0 => PUnit
  | k + 1 => Σ (P : Polynomial R), PolyTower (AdjoinRoot P) k
@[simp] theorem PolyTower_zero (R : Type u) [CommRing R] : PolyTower R 0 = PUnit := rfl
@[simp] theorem PolyTower_succ (R : Type u) [CommRing R] (k : ℕ) :
    PolyTower R (k + 1) = Σ (P : Polynomial R), PolyTower (AdjoinRoot P) k := rfl

/-- The empty `0`-step polynomial telescope over `R`. -/
def polyTowerNil (R : Type u) [CommRing R] : PolyTower R 0 := PUnit.unit
@[simp] theorem polyTowerNil_def (R : Type u) [CommRing R] : polyTowerNil R = PUnit.unit := rfl

/-- Prepend a polynomial `P : R[X]` to a `k`-step telescope over `AdjoinRoot P`. -/
def polyTowerCons {R : Type u} [CommRing R] {k : ℕ} (P : Polynomial R)
    (T : PolyTower (AdjoinRoot P) k) : PolyTower R (k + 1) := ⟨P, T⟩
@[simp] theorem polyTowerCons_fst {R : Type u} [CommRing R] {k : ℕ} (P : Polynomial R)
    (T : PolyTower (AdjoinRoot P) k) : (polyTowerCons P T).1 = P := rfl
@[simp] theorem polyTowerCons_snd {R : Type u} [CommRing R] {k : ℕ} (P : Polynomial R)
    (T : PolyTower (AdjoinRoot P) k) : (polyTowerCons P T).2 = T := rfl

/-- A `1`-step polynomial quotient telescope `R → AdjoinRoot P`. -/
def polyTowerSingle {R : Type u} [CommRing R] (P : Polynomial R) : PolyTower R 1 :=
  polyTowerCons P (polyTowerNil (AdjoinRoot P))
@[simp] theorem polyTowerSingle_def {R : Type u} [CommRing R] (P : Polynomial R) :
    polyTowerSingle P = ⟨P, PUnit.unit⟩ := rfl

/-- A `2`-step polynomial quotient telescope `R → AdjoinRoot P₁ → AdjoinRoot P₂`. -/
def polyTowerPair {R : Type u} [CommRing R] (P₁ : Polynomial R)
    (P₂ : Polynomial (AdjoinRoot P₁)) : PolyTower R 2 :=
  polyTowerCons P₁ (polyTowerSingle P₂)
@[simp] theorem polyTowerPair_def {R : Type u} [CommRing R] (P₁ : Polynomial R)
    (P₂ : Polynomial (AdjoinRoot P₁)) :
    polyTowerPair P₁ P₂ = ⟨P₁, ⟨P₂, PUnit.unit⟩⟩ := rfl

/-- Top commutative algebra of a `k`-step polynomial quotient telescope `T : PolyTower R k`. -/
def MonicQuotTower (R : Type u) [CommRing R] : ∀ (k : ℕ), PolyTower R k → Type u
  | 0, _ => R
  | k + 1, ⟨P, T⟩ => MonicQuotTower (AdjoinRoot P) k T
@[simp] theorem MonicQuotTower_zero (R : Type u) [CommRing R] (T : PolyTower R 0) :
    MonicQuotTower R 0 T = R := rfl
@[simp] theorem MonicQuotTower_succ (R : Type u) [CommRing R] (k : ℕ) (P : Polynomial R)
    (T : PolyTower (AdjoinRoot P) k) :
    MonicQuotTower R (k + 1) ⟨P, T⟩ = MonicQuotTower (AdjoinRoot P) k T := rfl

/-- Commutative ring structure on `MonicQuotTower R k T`. -/
instance instCommRingMonicQuotTower {R : Type u} [CommRing R] :
    ∀ (k : ℕ) (T : PolyTower R k), CommRing (MonicQuotTower R k T)
  | 0, _ => inferInstanceAs (CommRing R)
  | k + 1, ⟨P, T⟩ => instCommRingMonicQuotTower (R := AdjoinRoot P) k T

/-- Algebra structure over any base `S` with `[Algebra S R]` on `MonicQuotTower R k T`. -/
instance instAlgebraMonicQuotTower {S : Type v} {R : Type u}
    [CommSemiring S] [CommRing R] [Algebra S R] :
    ∀ (k : ℕ) (T : PolyTower R k), Algebra S (MonicQuotTower R k T)
  | 0, _ => inferInstanceAs (Algebra S R)
  | k + 1, ⟨P, T⟩ => instAlgebraMonicQuotTower (S := S) (R := AdjoinRoot P) k T

/-- Structure-morphism factorization across a base algebra tower `S₁ → S₂ → R`. -/
theorem algebraMap_monicQuotTower_comp {S₁ : Type v} {S₂ : Type w} {R : Type u}
    [CommSemiring S₁] [CommSemiring S₂] [CommRing R]
    [Algebra S₁ S₂] [Algebra S₂ R] [Algebra S₁ R] [IsScalarTower S₁ S₂ R] :
    ∀ (k : ℕ) (T : PolyTower R k),
      algebraMap S₁ (MonicQuotTower R k T) =
        (algebraMap S₂ (MonicQuotTower R k T)).comp (algebraMap S₁ S₂)
  | 0, _ => IsScalarTower.algebraMap_eq S₁ S₂ R
  | k + 1, ⟨P, T⟩ =>
      algebraMap_monicQuotTower_comp (S₁ := S₁) (S₂ := S₂) (R := AdjoinRoot P) k T

/-- Scalar-tower compatibility `IsScalarTower S₁ S₂ (MonicQuotTower R k T)`. -/
instance instIsScalarTowerMonicQuotTower {S₁ : Type v} {S₂ : Type w} {R : Type u}
    [CommSemiring S₁] [CommSemiring S₂] [CommRing R]
    [Algebra S₁ S₂] [Algebra S₂ R] [Algebra S₁ R] [IsScalarTower S₁ S₂ R]
    (k : ℕ) (T : PolyTower R k) :
    IsScalarTower S₁ S₂ (MonicQuotTower R k T) :=
  IsScalarTower.of_algebraMap_eq' (algebraMap_monicQuotTower_comp k T)

/-- Predicate asserting that every polynomial in `T : PolyTower R k` is monic. -/
def IsMonicTower {R : Type u} [CommRing R] : ∀ {k : ℕ}, PolyTower R k → Prop
  | 0, _ => True
  | _ + 1, ⟨P, T⟩ => P.Monic ∧ IsMonicTower T
@[simp] theorem isMonicTower_zero {R : Type u} [CommRing R] (T : PolyTower R 0) :
    IsMonicTower T = True := rfl

/-- Empty `0`-step telescope is monic. -/
theorem isMonicTower_nil (R : Type u) [CommRing R] : IsMonicTower (polyTowerNil R) :=
  trivial
@[simp] theorem isMonicTower_cons {R : Type u} [CommRing R] {k : ℕ} {P : Polynomial R}
    {T : PolyTower (AdjoinRoot P) k} :
    IsMonicTower (polyTowerCons P T) ↔ P.Monic ∧ IsMonicTower T := Iff.rfl

/-- Single-step telescope `polyTowerSingle P` is monic iff `P` is monic. -/
theorem isMonicTower_single {R : Type u} [CommRing R] {P : Polynomial R} :
    IsMonicTower (polyTowerSingle P) ↔ P.Monic := by
  simp [polyTowerSingle, polyTowerCons, polyTowerNil, IsMonicTower]

/-- Two-step telescope `polyTowerPair P₁ P₂` is monic iff `P₁` and `P₂` are monic. -/
theorem isMonicTower_pair {R : Type u} [CommRing R] {P₁ : Polynomial R}
    {P₂ : Polynomial (AdjoinRoot P₁)} :
    IsMonicTower (polyTowerPair P₁ P₂) ↔ P₁.Monic ∧ P₂.Monic := by
  simp [polyTowerPair, polyTowerSingle, polyTowerCons, polyTowerNil, IsMonicTower]

/-- Predicate asserting that every polynomial in `T : PolyTower R k` is monic of positive degree. -/
def IsPositiveMonicTower {R : Type u} [CommRing R] : ∀ {k : ℕ}, PolyTower R k → Prop
  | 0, _ => True
  | _ + 1, ⟨P, T⟩ => P.Monic ∧ 0 < P.degree ∧ IsPositiveMonicTower T
@[simp] theorem isPositiveMonicTower_zero {R : Type u} [CommRing R] (T : PolyTower R 0) :
    IsPositiveMonicTower T = True := rfl

/-- Empty `0`-step telescope is a positive-degree monic tower. -/
theorem isPositiveMonicTower_nil (R : Type u) [CommRing R] :
    IsPositiveMonicTower (polyTowerNil R) := trivial
@[simp] theorem isPositiveMonicTower_cons {R : Type u} [CommRing R] {k : ℕ} {P : Polynomial R}
    {T : PolyTower (AdjoinRoot P) k} :
    IsPositiveMonicTower (polyTowerCons P T) ↔
      P.Monic ∧ 0 < P.degree ∧ IsPositiveMonicTower T := Iff.rfl

/-- Every positive-degree monic polynomial tower is a monic polynomial tower. -/
theorem IsPositiveMonicTower.isMonicTower {R : Type u} [CommRing R] :
    ∀ {k : ℕ} {T : PolyTower R k}, IsPositiveMonicTower T → IsMonicTower T
  | 0, _, _ => trivial
  | _ + 1, ⟨_, _⟩, ⟨hP, _, hT⟩ => ⟨hP, hT.isMonicTower⟩

/-- Product of step `natDegree`s across a `k`-step polynomial quotient telescope `T`. -/
def towerDegreeProduct {R : Type u} [CommRing R] : ∀ {k : ℕ}, PolyTower R k → ℕ
  | 0, _ => 1
  | _ + 1, ⟨P, T⟩ => Polynomial.natDegree P * towerDegreeProduct T
@[simp] theorem towerDegreeProduct_zero {R : Type u} [CommRing R] (T : PolyTower R 0) :
    towerDegreeProduct T = 1 := rfl

/-- Degree product of `polyTowerNil R` is `1`. -/
theorem towerDegreeProduct_nil (R : Type u) [CommRing R] :
    towerDegreeProduct (polyTowerNil R) = 1 := rfl
@[simp] theorem towerDegreeProduct_cons {R : Type u} [CommRing R] {k : ℕ} (P : Polynomial R)
    (T : PolyTower (AdjoinRoot P) k) :
    towerDegreeProduct (polyTowerCons P T) = Polynomial.natDegree P * towerDegreeProduct T := rfl

/-- Degree product of `polyTowerSingle P` equals `Polynomial.natDegree P`. -/
theorem towerDegreeProduct_single {R : Type u} [CommRing R] (P : Polynomial R) :
    towerDegreeProduct (polyTowerSingle P) = Polynomial.natDegree P := by
  simp [polyTowerSingle, polyTowerCons, polyTowerNil, towerDegreeProduct]

/-- Degree product of `polyTowerPair P₁ P₂` equals the product of step degrees. -/
theorem towerDegreeProduct_pair {R : Type u} [CommRing R] (P₁ : Polynomial R)
    (P₂ : Polynomial (AdjoinRoot P₁)) :
    towerDegreeProduct (polyTowerPair P₁ P₂) =
      Polynomial.natDegree P₁ * Polynomial.natDegree P₂ := by
  simp [polyTowerPair, polyTowerSingle, polyTowerCons, polyTowerNil, towerDegreeProduct]

/-! ### 2. Tower Basis, Freeness, Finiteness, Flatness, Rank, and Local Homomorphisms -/

/-- Transitivity of `Module.Free` along any commutative algebra tower `R → S → A`. -/
theorem free_trans_of_tower (R : Type u) (S : Type v) (A : Type w)
    [CommSemiring R] [CommSemiring S] [AddCommMonoid A]
    [Algebra R S] [Module S A] [Module R A] [IsScalarTower R S A]
    [Module.Free R S] [Module.Free S A] :
    Module.Free R A :=
  Module.Free.of_basis ((Module.Free.chooseBasis R S).smulTower (Module.Free.chooseBasis S A))

/-- Explicit finite `R`-basis of `MonicQuotTower R k T` indexed by `Fin (towerDegreeProduct T)`. -/
def monicTowerBasis {R : Type u} [CommRing R] :
    ∀ {k : ℕ} (T : PolyTower R k), IsMonicTower T →
      Module.Basis (Fin (towerDegreeProduct T)) R (MonicQuotTower R k T)
  | 0, _, _ => Module.Basis.singleton (Fin 1) R
  | _ + 1, ⟨_, T⟩, ⟨hP, hT⟩ =>
      let bP := (AdjoinRoot.powerBasis' hP).basis
      let bT := monicTowerBasis T hT
      (bP.smulTower bT).reindex finProdFinEquiv
@[simp] theorem monicTowerBasis_zero {R : Type u} [CommRing R] (T : PolyTower R 0)
    (hT : IsMonicTower T) :
    monicTowerBasis T hT = Module.Basis.singleton (Fin 1) R := rfl

/-- Evaluation of `monicTowerBasis` at `k = 0`. -/
theorem monicTowerBasis_zero_apply {R : Type u} [CommRing R] (T : PolyTower R 0)
    (hT : IsMonicTower T) (i : Fin (towerDegreeProduct T)) :
    monicTowerBasis T hT i = (1 : R) :=
  Module.Basis.singleton_apply (Fin 1) R i

/-- Evaluation of `monicTowerBasis` on `polyTowerNil R`. -/
theorem monicTowerBasis_nil_apply (R : Type u) [CommRing R] (i : Fin 1) :
    monicTowerBasis (polyTowerNil R) (isMonicTower_nil R) i = (1 : R) :=
  Module.Basis.singleton_apply (Fin 1) R i

/-- Every iterated monic quotient tower `MonicQuotTower R k T` is a free `R`-module. -/
theorem monicQuotTower_free {R : Type u} [CommRing R] {k : ℕ} {T : PolyTower R k}
    (hT : IsMonicTower T) : Module.Free R (MonicQuotTower R k T) :=
  Module.Free.of_basis (monicTowerBasis T hT)

/-- Every iterated monic quotient tower `MonicQuotTower R k T` is a finite `R`-module. -/
theorem monicQuotTower_finite {R : Type u} [CommRing R] :
    ∀ {k : ℕ} {T : PolyTower R k}, IsMonicTower T → Module.Finite R (MonicQuotTower R k T)
  | 0, _, _ => inferInstanceAs (Module.Finite R R)
  | k + 1, ⟨P, T⟩, ⟨hP, hT⟩ => by
      have hStep : Module.Finite R (AdjoinRoot P) := hP.finite_adjoinRoot
      have hRest : Module.Finite (AdjoinRoot P) (MonicQuotTower (AdjoinRoot P) k T) :=
        monicQuotTower_finite hT
      exact Module.Finite.trans (AdjoinRoot P) (MonicQuotTower (AdjoinRoot P) k T)

/-- Every iterated monic quotient tower `MonicQuotTower R k T` is flat over `R`. -/
theorem monicQuotTower_flat {R : Type u} [CommRing R] :
    ∀ {k : ℕ} {T : PolyTower R k}, IsMonicTower T → Module.Flat R (MonicQuotTower R k T)
  | 0, _, _ => inferInstanceAs (Module.Flat R R)
  | k + 1, ⟨P, T⟩, ⟨hP, hT⟩ => by
      have hFreeStep : Module.Free R (AdjoinRoot P) := hP.free_adjoinRoot
      have hFlatRest : Module.Flat (AdjoinRoot P) (MonicQuotTower (AdjoinRoot P) k T) :=
        monicQuotTower_flat hT
      exact Module.Flat.trans R (AdjoinRoot P) (MonicQuotTower (AdjoinRoot P) k T)

/-- Every iterated monic quotient tower `MonicQuotTower R k T` is an integral `R`-algebra. -/
theorem monicQuotTower_isIntegral {R : Type u} [CommRing R] :
    ∀ {k : ℕ} {T : PolyTower R k}, IsMonicTower T → Algebra.IsIntegral R (MonicQuotTower R k T)
  | 0, _, _ => inferInstanceAs (Algebra.IsIntegral R R)
  | k + 1, ⟨P, T⟩, ⟨hP, hT⟩ => by
      have hStep : Algebra.IsIntegral R (AdjoinRoot P) := AdjoinRoot.isIntegral_of_monic hP
      have hRest : Algebra.IsIntegral (AdjoinRoot P) (MonicQuotTower (AdjoinRoot P) k T) :=
        monicQuotTower_isIntegral hT
      change Algebra.IsIntegral R (MonicQuotTower (AdjoinRoot P) k T)
      exact Algebra.IsIntegral.trans (AdjoinRoot P)

/-- Over `[Nontrivial R]`, `MonicQuotTower R k T` has `R`-rank `towerDegreeProduct T`. -/
theorem monicQuotTower_rank_eq {R : Type u} [CommRing R] [Nontrivial R] {k : ℕ}
    {T : PolyTower R k} (hT : IsMonicTower T) :
    Module.rank R (MonicQuotTower R k T) = (towerDegreeProduct T : Cardinal) := by
  have hRank := (monicTowerBasis T hT).mk_eq_rank.symm
  rw [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast] at hRank
  exact hRank

/-- Over a nontrivial ring `R`, any positive-degree monic quotient tower is nontrivial. -/
theorem monicQuotTower_nontrivial {R : Type u} [CommRing R] [Nontrivial R] :
    ∀ {k : ℕ} {T : PolyTower R k}, IsPositiveMonicTower T → Nontrivial (MonicQuotTower R k T)
  | 0, _, _ => inferInstanceAs (Nontrivial R)
  | _ + 1, ⟨P, _⟩, ⟨hP, hDeg, hT⟩ => by
      have hNontrivP : Nontrivial (AdjoinRoot P) :=
        (AdjoinRoot.nontrivial_iff_of_monic hP).mpr hDeg
      exact monicQuotTower_nontrivial (R := AdjoinRoot P) hT

/-- For any positive-degree monic quotient tower `T`, `algebraMap R (MonicQuotTower R k T)` is a
local ring homomorphism (`IsLocalHom`). -/
theorem monicQuotTower_isLocalHom {R : Type u} [CommRing R] :
    ∀ {k : ℕ} {T : PolyTower R k}, IsPositiveMonicTower T →
      IsLocalHom (algebraMap R (MonicQuotTower R k T))
  | 0, _, _ => by
      change IsLocalHom (RingHom.id R)
      infer_instance
  | k + 1, ⟨P, T⟩, ⟨hP, hDeg, hT⟩ => by
      have hStep : IsLocalHom (algebraMap R (AdjoinRoot P)) :=
        AdjoinRoot.isLocalHom_of_monic_of_degree_pos hP hDeg
      have hRest : IsLocalHom (algebraMap (AdjoinRoot P) (MonicQuotTower (AdjoinRoot P) k T)) :=
        monicQuotTower_isLocalHom hT
      change IsLocalHom (algebraMap R (MonicQuotTower (AdjoinRoot P) k T))
      rw [algebraMap_monicQuotTower_comp (S₁ := R) (S₂ := AdjoinRoot P) (R := AdjoinRoot P) k T]
      exact ⟨fun a ha =>
        hStep.map_nonunit a (hRest.map_nonunit (algebraMap R (AdjoinRoot P) a) ha)⟩

/-! ### 3. Weierstrass Deformation Towers and Drinfeld Level-$1$ Basis Rank (`glFiniteOrder`) -/

/-- Canonical pure-power monic polynomial tower `R[X₁]/(X₁^{d₀}) → ⋯ → [X_k]/(X_k^{d_{k-1}})`. -/
def purePowerTower (R : Type u) [CommRing R] : ∀ (k : ℕ), (Fin k → ℕ) → PolyTower R k
  | 0, _ => polyTowerNil R
  | k + 1, d =>
      polyTowerCons ((Polynomial.X : Polynomial R) ^ d 0)
        (purePowerTower (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0)) k (fun i => d i.succ))
@[simp] theorem purePowerTower_zero (R : Type u) [CommRing R] (d : Fin 0 → ℕ) :
    purePowerTower R 0 d = polyTowerNil R := rfl
@[simp] theorem purePowerTower_succ (R : Type u) [CommRing R] (k : ℕ) (d : Fin (k + 1) → ℕ) :
    purePowerTower R (k + 1) d =
      polyTowerCons ((Polynomial.X : Polynomial R) ^ d 0)
        (purePowerTower (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0)) k
          (fun i => d i.succ)) := rfl

/-- Unconditional producer: `purePowerTower R k d` is always a monic polynomial tower. -/
theorem isMonicTower_purePowerTower (R : Type u) [CommRing R] :
    ∀ (k : ℕ) (d : Fin k → ℕ), IsMonicTower (purePowerTower R k d)
  | 0, _ => trivial
  | k + 1, d =>
      ⟨monic_X_pow (d 0),
        isMonicTower_purePowerTower (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0)) k
          (fun i => d i.succ)⟩

/-- Unconditional producer: over `[Nontrivial R]`, `purePowerTower R k d` is a positive-degree
monic tower whenever `∀ i, 1 ≤ d i`. -/
theorem isPositiveMonicTower_purePowerTower (R : Type u) [CommRing R] [Nontrivial R] :
    ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i : Fin k, 1 ≤ d i) →
      IsPositiveMonicTower (purePowerTower R k d)
  | 0, _, _ => trivial
  | k + 1, d, hd => by
      have hMonic : ((Polynomial.X : Polynomial R) ^ d 0).Monic := monic_X_pow (d 0)
      have hDeg : 0 < ((Polynomial.X : Polynomial R) ^ d 0).degree := by
        rw [degree_X_pow]
        exact Nat.cast_pos.mpr (hd 0)
      have hNontriv : Nontrivial (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0)) :=
        (AdjoinRoot.nontrivial_iff_of_monic hMonic).mpr hDeg
      exact ⟨hMonic, hDeg,
        isPositiveMonicTower_purePowerTower
          (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0)) k (fun i => d i.succ)
          (fun i => hd i.succ)⟩

/-- Parametric Weierstrass / Eisenstein polynomial tower adjoining roots of `X ^ (d i) - C c`. -/
def weierstrassTower (R : Type u) [CommRing R] (c : R) :
    ∀ (k : ℕ), (Fin k → ℕ) → PolyTower R k
  | 0, _ => polyTowerNil R
  | k + 1, d =>
      let P : Polynomial R := (Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c
      polyTowerCons P
        (weierstrassTower (AdjoinRoot P) (AdjoinRoot.of P c) k (fun i => d i.succ))
@[simp] theorem weierstrassTower_zero (R : Type u) [CommRing R] (c : R) (d : Fin 0 → ℕ) :
    weierstrassTower R c 0 d = polyTowerNil R := rfl
@[simp] theorem weierstrassTower_succ (R : Type u) [CommRing R] (c : R) (k : ℕ)
    (d : Fin (k + 1) → ℕ) :
    weierstrassTower R c (k + 1) d =
      polyTowerCons ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c)
        (weierstrassTower (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c))
          (AdjoinRoot.of ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c) c) k
          (fun i => d i.succ)) := rfl

/-- Unconditional producer: when `∀ i, 1 ≤ d i`, `weierstrassTower R c k d` is monic. -/
theorem isMonicTower_weierstrassTower (R : Type u) [CommRing R] (c : R) :
    ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i : Fin k, 1 ≤ d i) →
      IsMonicTower (weierstrassTower R c k d)
  | 0, _, _ => trivial
  | k + 1, d, hd =>
      ⟨monic_X_pow_sub_C c (Nat.pos_iff_ne_zero.mp (hd 0)),
        isMonicTower_weierstrassTower _ _ k (fun i => d i.succ) (fun i => hd i.succ)⟩

/-- Unconditional producer: over `[Nontrivial R]`, `weierstrassTower R c k d` is positive-degree
monic whenever `∀ i, 1 ≤ d i`. -/
theorem isPositiveMonicTower_weierstrassTower (R : Type u) [CommRing R] [Nontrivial R] (c : R) :
    ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i : Fin k, 1 ≤ d i) →
      IsPositiveMonicTower (weierstrassTower R c k d)
  | 0, _, _ => trivial
  | k + 1, d, hd => by
      have hd0Pos : 0 < d 0 := hd 0
      have hMonic : ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c).Monic :=
        monic_X_pow_sub_C c (Nat.pos_iff_ne_zero.mp hd0Pos)
      have hDeg : 0 < ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c).degree := by
        rw [degree_X_pow_sub_C hd0Pos c]
        exact Nat.cast_pos.mpr hd0Pos
      have hNontriv :
          Nontrivial (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c)) :=
        (AdjoinRoot.nontrivial_iff_of_monic hMonic).mpr hDeg
      exact ⟨hMonic, hDeg,
        isPositiveMonicTower_weierstrassTower _ _ k (fun i => d i.succ) (fun i => hd i.succ)⟩

/-- Over `[Nontrivial R]` with `∀ i, 1 ≤ d i`, `towerDegreeProduct (weierstrassTower R c k d) =
∏ i, d i`. -/
theorem towerDegreeProduct_weierstrassTower (R : Type u) [CommRing R] [Nontrivial R] (c : R) :
    ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i : Fin k, 1 ≤ d i) →
      towerDegreeProduct (weierstrassTower R c k d) = ∏ i : Fin k, d i
  | 0, _, _ => rfl
  | k + 1, d, hd => by
      have hd0Pos : 0 < d 0 := hd 0
      have hMonic : ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c).Monic :=
        monic_X_pow_sub_C c (Nat.pos_iff_ne_zero.mp hd0Pos)
      have hDeg : 0 < ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c).degree := by
        rw [degree_X_pow_sub_C hd0Pos c]
        exact Nat.cast_pos.mpr hd0Pos
      have hNontriv :
          Nontrivial (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d 0 - Polynomial.C c)) :=
        (AdjoinRoot.nontrivial_iff_of_monic hMonic).mpr hDeg
      rw [weierstrassTower_succ, towerDegreeProduct_cons, natDegree_X_pow_sub_C]
      rw [towerDegreeProduct_weierstrassTower _ _ k (fun i => d i.succ) (fun i => hd i.succ)]
      exact (Fin.prod_univ_succ d).symm

/-- The `i`-th Drinfeld level-$1$ universal basis step degree `q ^ n - q ^ i`
(Katz–Mazur Theorem 1.10.1; Harris–Taylor Proposition II.2.1). -/
def drinfeldStepDegree (q n i : ℕ) : ℕ := q ^ n - q ^ i
@[simp] theorem drinfeldStepDegree_def (q n i : ℕ) :
    drinfeldStepDegree q n i = q ^ n - q ^ i := rfl

/-- Initial Drinfeld step degree `drinfeldStepDegree q n 0 = q ^ n - 1`. -/
theorem drinfeldStepDegree_zero_right (q n : ℕ) :
    drinfeldStepDegree q n 0 = q ^ n - 1 := by simp [drinfeldStepDegree]

/-- Strict positivity `0 < drinfeldStepDegree q n i` for `2 ≤ q` and `i < n`. -/
theorem drinfeldStepDegree_pos {q n i : ℕ} (hq : 2 ≤ q) (hi : i < n) :
    0 < drinfeldStepDegree q n i :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega : 1 < q) hi)

/-- Factorization `q ^ i * (q ^ (n - i) - 1) = drinfeldStepDegree q n i` for `i ≤ n`. -/
theorem mul_sub_one_eq_drinfeldStepDegree {q n i : ℕ} (hi : i ≤ n) :
    q ^ i * (q ^ (n - i) - 1) = drinfeldStepDegree q n i := by
  rw [drinfeldStepDegree, Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hi]

/-- Order `∏_{i=0}^{n-1} (q^n - q^i)` of `GL_n(𝔽_q)` and rank of the Drinfeld level-$1$ tower. -/
def glFiniteOrder (q n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (q ^ n - q ^ i)
@[simp] theorem glFiniteOrder_def (q n : ℕ) :
    glFiniteOrder q n = ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := rfl

/-- Exact closed formula `glFiniteOrder q 0 = 1`. -/
theorem glFiniteOrder_zero (q : ℕ) : glFiniteOrder q 0 = 1 := by simp [glFiniteOrder]

/-- Exact closed formula `glFiniteOrder q 1 = q - 1`. -/
theorem glFiniteOrder_one (q : ℕ) : glFiniteOrder q 1 = q - 1 := by simp [glFiniteOrder]

/-- Exact closed formula `glFiniteOrder q 2 = (q^2 - 1) * (q^2 - q)`. -/
theorem glFiniteOrder_two (q : ℕ) : glFiniteOrder q 2 = (q ^ 2 - 1) * (q ^ 2 - q) := by
  rw [glFiniteOrder, Finset.prod_range_succ, Finset.prod_range_one]
  simp

/-- Exact closed formula `glFiniteOrder q 3 = (q^3 - 1) * (q^3 - q) * (q^3 - q^2)`. -/
theorem glFiniteOrder_three (q : ℕ) :
    glFiniteOrder q 3 = (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) := by
  rw [glFiniteOrder, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp

/-- Positivity of `glFiniteOrder q n` for every `q ≥ 2` and `n : ℕ`. -/
theorem glFiniteOrder_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < glFiniteOrder q n :=
  Finset.prod_pos fun _ hi => drinfeldStepDegree_pos hq (Finset.mem_range.mp hi)

/-- Iterated `n`-step monic Drinfeld level-$1$ basis tower over `R` with parameter `c : R`. -/
def drinfeldBasisTower (R : Type u) [CommRing R] (c : R) (q n : ℕ) : PolyTower R n :=
  weierstrassTower R c n (fun i : Fin n => drinfeldStepDegree q n i.val)
@[simp] theorem drinfeldBasisTower_def (R : Type u) [CommRing R] (c : R) (q n : ℕ) :
    drinfeldBasisTower R c q n =
      weierstrassTower R c n (fun i : Fin n => drinfeldStepDegree q n i.val) := rfl

/-- Unconditional producer: for `2 ≤ q`, `drinfeldBasisTower R c q n` is monic. -/
theorem isMonicTower_drinfeldBasisTower (R : Type u) [CommRing R] (c : R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) : IsMonicTower (drinfeldBasisTower R c q n) :=
  isMonicTower_weierstrassTower R c n _ (fun i => drinfeldStepDegree_pos hq i.isLt)

/-- Unconditional producer: over `[Nontrivial R]` and `2 ≤ q`, `drinfeldBasisTower R c q n` is a
positive-degree monic tower. -/
theorem isPositiveMonicTower_drinfeldBasisTower (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    IsPositiveMonicTower (drinfeldBasisTower R c q n) :=
  isPositiveMonicTower_weierstrassTower R c n _ (fun i => drinfeldStepDegree_pos hq i.isLt)

/-- Over `[Nontrivial R]` and `2 ≤ q`, `towerDegreeProduct (drinfeldBasisTower R c q n) =
glFiniteOrder q n`. -/
theorem towerDegreeProduct_drinfeldBasisTower (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    towerDegreeProduct (drinfeldBasisTower R c q n) = glFiniteOrder q n := by
  rw [drinfeldBasisTower, towerDegreeProduct_weierstrassTower R c n _
    (fun i => drinfeldStepDegree_pos hq i.isLt)]
  exact Fin.prod_univ_eq_prod_range (fun i => drinfeldStepDegree q n i) n

/-- Explicit `R`-basis indexed by `Fin (glFiniteOrder q n)` for the Drinfeld level-$1$ tower. -/
def drinfeldBasisTowerBasis (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Module.Basis (Fin (glFiniteOrder q n)) R
      (MonicQuotTower R n (drinfeldBasisTower R c q n)) :=
  (monicTowerBasis (drinfeldBasisTower R c q n)
    (isMonicTower_drinfeldBasisTower R c hq n)).reindex
    (finCongr (towerDegreeProduct_drinfeldBasisTower R c hq n))
@[simp] theorem drinfeldBasisTowerBasis_def (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    drinfeldBasisTowerBasis R c hq n =
      (monicTowerBasis (drinfeldBasisTower R c q n)
        (isMonicTower_drinfeldBasisTower R c hq n)).reindex
        (finCongr (towerDegreeProduct_drinfeldBasisTower R c hq n)) := rfl

/-- Evaluation of `drinfeldBasisTowerBasis` via `monicTowerBasis`. -/
theorem drinfeldBasisTowerBasis_apply (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (i : Fin (glFiniteOrder q n)) :
    drinfeldBasisTowerBasis R c hq n i =
      monicTowerBasis (drinfeldBasisTower R c q n)
        (isMonicTower_drinfeldBasisTower R c hq n)
        ((finCongr (towerDegreeProduct_drinfeldBasisTower R c hq n)).symm i) :=
  Module.Basis.reindex_apply _ _ i

/-- Evaluation of `drinfeldBasisTowerBasis` at height `n = 0`. -/
theorem drinfeldBasisTowerBasis_zero_apply (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (i : Fin (glFiniteOrder q 0)) :
    drinfeldBasisTowerBasis R c hq 0 i = (1 : R) := by
  rw [drinfeldBasisTowerBasis_apply]
  exact Module.Basis.singleton_apply (Fin 1) R _

/-- Freeness of the universal Drinfeld level-$1$ monic tower algebra over `R` for `2 ≤ q`. -/
theorem drinfeldBasisTower_free (R : Type u) [CommRing R] (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Module.Free R (MonicQuotTower R n (drinfeldBasisTower R c q n)) :=
  monicQuotTower_free (isMonicTower_drinfeldBasisTower R c hq n)

/-- Flatness of the universal Drinfeld level-$1$ monic tower algebra over `R` for `2 ≤ q`. -/
theorem drinfeldBasisTower_flat (R : Type u) [CommRing R] (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Module.Flat R (MonicQuotTower R n (drinfeldBasisTower R c q n)) :=
  monicQuotTower_flat (isMonicTower_drinfeldBasisTower R c hq n)

/-- Exact rank identity `Module.rank R (MonicQuotTower R n (drinfeldBasisTower R c q n)) =
glFiniteOrder q n` over `[Nontrivial R]` for `2 ≤ q`. -/
theorem drinfeldBasisTower_rank_eq (R : Type u) [CommRing R] [Nontrivial R]
    (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Module.rank R (MonicQuotTower R n (drinfeldBasisTower R c q n)) =
      (glFiniteOrder q n : Cardinal) := by
  rw [monicQuotTower_rank_eq (isMonicTower_drinfeldBasisTower R c hq n)]
  rw [towerDegreeProduct_drinfeldBasisTower R c hq n]

/-! ### 4. Principal Congruence Kernel of `GL_n(ℤ/q^{m+1}ℤ) → GL_n(ℤ/q^mℤ)` -/

/-- Level-reduction homomorphism `GL_n(ℤ/Mℤ) →* GL_n(ℤ/Nℤ)` for `N ∣ M` via `ZMod.castHom`. -/
def reduceGL (n : ℕ) {M N : ℕ} (h : N ∣ M) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod M) →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod N) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod N))

/-- Unfolding equation for `reduceGL`. -/
theorem reduceGL_def (n : ℕ) {M N : ℕ} (h : N ∣ M) :
    reduceGL n h = Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod N)) := rfl
@[simp] theorem reduceGL_apply_entry (n : ℕ) {M N : ℕ} (h : N ∣ M)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod M)) (i j : Fin n) :
    (reduceGL n h g : Matrix (Fin n) (Fin n) (ZMod N)) i j =
      ZMod.castHom h (ZMod N) ((g : Matrix (Fin n) (Fin n) (ZMod M)) i j) := rfl
@[simp] theorem reduceGL_refl (n M : ℕ) :
    reduceGL n (dvd_refl M) = MonoidHom.id (Matrix.GeneralLinearGroup (Fin n) (ZMod M)) := by
  ext g i j
  simp [reduceGL]

/-- Inverse identity `(1 + p • B) * (1 - p • B) = 1` in `Matrix (Fin n) (Fin n) (ZMod (p ^ 2))`. -/
theorem one_add_zmod_sq_mul_sub (n p : ℕ) (B : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    (1 + (p : ZMod (p ^ 2)) • B) * (1 - (p : ZMod (p ^ 2)) • B) = 1 := by
  have hp2 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
    rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
  rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hp2, zero_smul, sub_zero]
  exact sub_add_cancel 1 ((p : ZMod (p ^ 2)) • B)

/-- Every perturbation `1 + p • B` in `Matrix (Fin n) (Fin n) (ZMod (p ^ 2))` is a unit. -/
theorem isUnit_one_add_zmod_sq (n p : ℕ) (B : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    IsUnit (1 + (p : ZMod (p ^ 2)) • B) := by
  refine ⟨⟨1 + (p : ZMod (p ^ 2)) • B, 1 - (p : ZMod (p ^ 2)) • B,
    one_add_zmod_sq_mul_sub n p B, ?_⟩, rfl⟩
  simpa [smul_neg, sub_eq_add_neg] using one_add_zmod_sq_mul_sub n p (-B)

/-- Additive-to-multiplicative law `(1 + p • B₁) * (1 + p • B₂) = 1 + p • (B₁ + B₂)` over
`ZMod (p ^ 2)`. -/
theorem one_add_zmod_sq_mul_one_add (n p : ℕ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    (1 + (p : ZMod (p ^ 2)) • B₁) * (1 + (p : ZMod (p ^ 2)) • B₂) =
      1 + (p : ZMod (p ^ 2)) • (B₁ + B₂) := by
  have hp2 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
    rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hp2, zero_smul, add_zero, smul_add]
  abel

/-- Canonical scalar-lift map `ZMod q → ZMod (q ^ (m + 1))` sending `a` to `(q ^ m) * a.val`. -/
def scaleLift (q m : ℕ) (a : ZMod q) : ZMod (q ^ (m + 1)) :=
  ((q ^ m * a.val : ℕ) : ZMod (q ^ (m + 1)))
@[simp] theorem scaleLift_def (q m : ℕ) (a : ZMod q) :
    scaleLift q m a = ((q ^ m * a.val : ℕ) : ZMod (q ^ (m + 1))) := rfl

/-- Zero-preservation `scaleLift q m 0 = 0`. -/
theorem scaleLift_zero (q m : ℕ) : scaleLift q m 0 = 0 := by simp [scaleLift]

/-- Natural-cast compatibility for `scaleLift`. -/
theorem scaleLift_natCast_eq (q m k : ℕ) :
    scaleLift q m (k : ZMod q) = ((q ^ m * k : ℕ) : ZMod (q ^ (m + 1))) := by
  rw [scaleLift_def, ZMod.val_natCast]
  have hDiv : k % q + q * (k / q) = k := Nat.mod_add_div k q
  have hMul : q ^ m * (k % q) + q ^ (m + 1) * (k / q) = q ^ m * k := by
    calc
      q ^ m * (k % q) + q ^ (m + 1) * (k / q)
          = q ^ m * (k % q + q * (k / q)) := by rw [pow_succ, mul_assoc, Nat.mul_add]
      _ = q ^ m * k := by rw [hDiv]
  have hCast :
      ((q ^ m * (k % q) + q ^ (m + 1) * (k / q) : ℕ) : ZMod (q ^ (m + 1))) =
        ((q ^ m * k : ℕ) : ZMod (q ^ (m + 1))) :=
    congrArg Nat.cast hMul
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hCast

/-- Additivity of `scaleLift q m` for `1 ≤ q`. -/
theorem scaleLift_add {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (a b : ZMod q) :
    scaleLift q m (a + b) = scaleLift q m a + scaleLift q m b := by
  have hNe : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
  rw [scaleLift_natCast_eq, Nat.mul_add, Nat.cast_add]
  rfl

/-- Negation compatibility of `scaleLift q m` for `1 ≤ q`. -/
theorem scaleLift_neg {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (a : ZMod q) :
    scaleLift q m (-a) = -scaleLift q m a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← scaleLift_add hq m (-a) a, neg_add_cancel, scaleLift_zero]

/-- Bundled additive monoid homomorphism `ZMod q →+ ZMod (q ^ (m + 1))` sending `a ↦ q^m a`. -/
def scaleLiftHom {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : ZMod q →+ ZMod (q ^ (m + 1)) where
  toFun := scaleLift q m
  map_zero' := scaleLift_zero q m
  map_add' := scaleLift_add hq m
@[simp] theorem scaleLiftHom_apply {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (a : ZMod q) :
    scaleLiftHom hq m a = scaleLift q m a := rfl

/-- Product of two `scaleLift q m` values vanishes in `ZMod (q ^ (m + 1))` whenever `1 ≤ m`. -/
theorem scaleLift_mul_scaleLift {q m : ℕ} (hm : 1 ≤ m) (a b : ZMod q) :
    scaleLift q m a * scaleLift q m b = 0 := by
  rw [scaleLift_def, scaleLift_def, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  have hPow : q ^ (m + 1) ∣ q ^ m * q ^ m := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow q (by omega : m + 1 ≤ m + m)
  have hRearr : (q ^ m * a.val) * (q ^ m * b.val) = (q ^ m * q ^ m) * (a.val * b.val) := by ring
  rw [hRearr]
  exact dvd_mul_of_dvd_left hPow (a.val * b.val)

/-- Injectivity of `scaleLift q m` for `1 ≤ q`. -/
theorem scaleLift_injective {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    Function.Injective (scaleLift q m) := by
  have hNe : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hNePow : NeZero (q ^ (m + 1)) := ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hq)⟩
  intro a b hab
  have hSub : scaleLift q m (a - b) = 0 := by
    rw [sub_eq_add_neg, scaleLift_add hq m, scaleLift_neg hq m, hab, add_neg_cancel]
  have hLt : q ^ m * (a - b).val < q ^ (m + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (a - b)) (Nat.pow_pos hq)
  have hVal : (scaleLift q m (a - b)).val = 0 := by rw [hSub, ZMod.val_zero]
  rw [scaleLift_def, ZMod.val_natCast, Nat.mod_eq_of_lt hLt] at hVal
  have hZeroVal : (a - b).val = 0 :=
    (mul_eq_zero.mp hVal).resolve_left (Nat.pos_iff_ne_zero.mp (Nat.pow_pos hq))
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp hZeroVal)

/-- Matrix lift `1 + q^m E` in `Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))`. -/
def congruenceMatrix (n q m : ℕ) (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1))) :=
  1 + E.map (scaleLift q m)
@[simp] theorem congruenceMatrix_def (n q m : ℕ) (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    congruenceMatrix n q m E = 1 + E.map (scaleLift q m) := rfl

/-- At `E = 0`, `congruenceMatrix n q m 0 = 1`. -/
theorem congruenceMatrix_zero (n q m : ℕ) : congruenceMatrix n q m 0 = 1 := by
  ext i j
  simp [congruenceMatrix]

/-- Additive-to-multiplicative law for `congruenceMatrix` at every level `1 ≤ m` and `1 ≤ q`. -/
theorem congruenceMatrix_mul {n q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E₁ E₂ : Matrix (Fin n) (Fin n) (ZMod q)) :
    congruenceMatrix n q m E₁ * congruenceMatrix n q m E₂ =
      congruenceMatrix n q m (E₁ + E₂) := by
  have hProdZero : E₁.map (scaleLift q m) * E₂.map (scaleLift q m) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => scaleLift_mul_scaleLift hm (E₁ i k) (E₂ k j)
  have hAddMap :
      E₁.map (scaleLift q m) + E₂.map (scaleLift q m) = (E₁ + E₂).map (scaleLift q m) := by
    ext i j
    exact (scaleLift_add hq m (E₁ i j) (E₂ i j)).symm
  rw [congruenceMatrix_def, congruenceMatrix_def, congruenceMatrix_def]
  rw [add_mul, one_mul, mul_add, mul_one, hProdZero, add_zero, ← hAddMap]
  abel

/-- Multiplicative inverse identity `congruenceMatrix n q m E * congruenceMatrix n q m (-E) = 1`. -/
theorem congruenceMatrix_mul_neg {n q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    congruenceMatrix n q m E * congruenceMatrix n q m (-E) = 1 := by
  rw [congruenceMatrix_mul hq hm E (-E), add_neg_cancel, congruenceMatrix_zero]

/-- Explicit unit lift `congruenceLiftGL n hq hm E` in `GL_n(ℤ/q^{m+1}ℤ)` for `1 ≤ q`, `1 ≤ m`. -/
def congruenceLiftGL (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1))) where
  val := congruenceMatrix n q m E
  inv := congruenceMatrix n q m (-E)
  val_inv := congruenceMatrix_mul_neg hq hm E
  inv_val := by simpa using congruenceMatrix_mul_neg hq hm (-E)
@[simp] theorem congruenceLiftGL_val (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    (congruenceLiftGL n hq hm E : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) =
      congruenceMatrix n q m E := rfl
@[simp] theorem congruenceLiftGL_zero (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    congruenceLiftGL n hq hm 0 = 1 := by
  ext i j
  simp [congruenceLiftGL]

/-- Multiplicative law `congruenceLiftGL E₁ * congruenceLiftGL E₂ = congruenceLiftGL (E₁ + E₂)`. -/
theorem congruenceLiftGL_mul (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E₁ E₂ : Matrix (Fin n) (Fin n) (ZMod q)) :
    congruenceLiftGL n hq hm E₁ * congruenceLiftGL n hq hm E₂ =
      congruenceLiftGL n hq hm (E₁ + E₂) :=
  Units.ext (congruenceMatrix_mul hq hm E₁ E₂)

/-- Every `congruenceLiftGL n hq hm E` lies in `ker(reduceGL n (Nat.pow_dvd_pow q _))`. -/
theorem congruenceLiftGL_mem_ker (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    congruenceLiftGL n hq hm E ∈
      (reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker := by
  have hDvd : q ^ m ∣ q ^ (m + 1) := Nat.pow_dvd_pow q (Nat.le_succ m)
  rw [MonoidHom.mem_ker, ← map_one (reduceGL n hDvd)]
  ext i j
  rw [reduceGL_apply_entry, reduceGL_apply_entry, congruenceLiftGL_val, congruenceMatrix_def]
  rw [Matrix.add_apply, map_add, Matrix.map_apply, scaleLift_def]
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Units.val_one]

/-- Inverse extraction map `GL_n(ℤ/q^{m+1}ℤ) → Matrix (Fin n) (Fin n) (ZMod q)`. -/
def congruenceUnliftMatrix (n q m : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))) :
    Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of fun i j =>
    ((((g : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) i j -
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) i j).val / q ^ m : ℕ) : ZMod q)
@[simp] theorem congruenceUnliftMatrix_apply (n q m : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))) (i j : Fin n) :
    congruenceUnliftMatrix n q m g i j =
      ((((g : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) i j -
          (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) i j).val / q ^ m : ℕ) : ZMod q) := rfl

/-- Left-inverse identity `congruenceUnliftMatrix (congruenceLiftGL E) = E`. -/
theorem unlift_lift_cancel (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    congruenceUnliftMatrix n q m (congruenceLiftGL n hq hm E) = E := by
  have hNe : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hNePow : NeZero (q ^ (m + 1)) := ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hq)⟩
  ext i j
  rw [congruenceUnliftMatrix_apply, congruenceLiftGL_val, congruenceMatrix_def]
  rw [Matrix.add_apply, add_sub_cancel_left, Matrix.map_apply, scaleLift_def]
  have hLt : q ^ m * (E i j).val < q ^ (m + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (E i j)) (Nat.pow_pos hq)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt]
  rw [Nat.mul_div_right (E i j).val (Nat.pow_pos hq), ZMod.natCast_zmod_val]

/-- Right-inverse identity `congruenceLiftGL (congruenceUnliftMatrix g) = g` on the kernel. -/
theorem lift_unlift_cancel (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    {g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))}
    (hg : g ∈ (reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker) :
    congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g) = g := by
  have hNe : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hNePow : NeZero (q ^ (m + 1)) := ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hq)⟩
  have hDvd : q ^ m ∣ q ^ (m + 1) := Nat.pow_dvd_pow q (Nat.le_succ m)
  apply Units.ext
  ext i j
  rw [congruenceLiftGL_val, congruenceMatrix_def, Matrix.add_apply, Matrix.map_apply]
  rw [congruenceUnliftMatrix_apply]
  set x : ZMod (q ^ (m + 1)) :=
    (g : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) i j -
      (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ (m + 1)))) i j
  have hxCast : ZMod.castHom hDvd (ZMod (q ^ m)) x = 0 := by
    have hg1 : reduceGL n hDvd g = reduceGL n hDvd 1 := by
      rw [MonoidHom.mem_ker.mp hg, map_one]
    have hEntry := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ m)) =>
      (M : Matrix (Fin n) (Fin n) (ZMod (q ^ m))) i j) hg1
    rw [reduceGL_apply_entry, reduceGL_apply_entry, Units.val_one] at hEntry
    rw [map_sub, hEntry, sub_self]
  have hxValCast : ((x.val : ℕ) : ZMod (q ^ m)) = 0 := by
    have hxEq : ((x.val : ℕ) : ZMod (q ^ (m + 1))) = x := ZMod.natCast_zmod_val x
    rw [← hxEq, map_natCast] at hxCast
    exact hxCast
  have hDivX : q ^ m ∣ x.val := (ZMod.natCast_eq_zero_iff x.val (q ^ m)).mp hxValCast
  rw [scaleLift_natCast_eq q m (x.val / q ^ m)]
  rw [Nat.mul_div_cancel' hDivX, ZMod.natCast_zmod_val]
  exact add_sub_cancel _ _

/-- Bijection `Matrix (Fin n) (Fin n) (ZMod q) ≃ ker(GL_n(ℤ/q^{m+1}ℤ) → GL_n(ℤ/q^mℤ))`. -/
def congruenceKerEquiv (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    Matrix (Fin n) (Fin n) (ZMod q) ≃
      ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker where
  toFun E := ⟨congruenceLiftGL n hq hm E, congruenceLiftGL_mem_ker n hq hm E⟩
  invFun g := congruenceUnliftMatrix n q m g.1
  left_inv E := unlift_lift_cancel n hq hm E
  right_inv g := Subtype.ext (lift_unlift_cancel n hq hm g.2)
@[simp] theorem congruenceKerEquiv_apply_coe (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (E : Matrix (Fin n) (Fin n) (ZMod q)) :
    ((congruenceKerEquiv n hq hm E :
        ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker) :
        Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))) =
      congruenceLiftGL n hq hm E := rfl
@[simp] theorem congruenceKerEquiv_symm_apply (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (g : ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker) :
    (congruenceKerEquiv n hq hm).symm g = congruenceUnliftMatrix n q m g.1 := rfl

/-- Group isomorphism `Multiplicative (Matrix (Fin n) (Fin n) (ZMod q)) ≃* ker(reduceGL ...)`
for `1 ≤ q` and `1 ≤ m` (Harris–Taylor §II.2). -/
def congruenceKerMulEquiv (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    Multiplicative (Matrix (Fin n) (Fin n) (ZMod q)) ≃*
      ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker where
  toEquiv := Equiv.trans Multiplicative.toAdd (congruenceKerEquiv n hq hm)
  map_mul' x y :=
    Subtype.ext (congruenceLiftGL_mul n hq hm
      (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm
@[simp] theorem congruenceKerMulEquiv_apply_coe (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (x : Multiplicative (Matrix (Fin n) (Fin n) (ZMod q))) :
    ((congruenceKerMulEquiv n hq hm x :
        ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker) :
        Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))) =
      congruenceLiftGL n hq hm (Multiplicative.toAdd x) := rfl

/-- Commutativity of `ker(GL_n(ℤ/q^{m+1}ℤ) → GL_n(ℤ/q^mℤ))` when `1 ≤ q` and `1 ≤ m`. -/
theorem ker_reduceGL_mul_comm (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))}
    (hg₁ : g₁ ∈ (reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker)
    (hg₂ : g₂ ∈ (reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker) :
    g₁ * g₂ = g₂ * g₁ := by
  have h₁ : congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g₁) = g₁ :=
    lift_unlift_cancel n hq hm hg₁
  have h₂ : congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g₂) = g₂ :=
    lift_unlift_cancel n hq hm hg₂
  calc
    g₁ * g₂ = congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g₁) *
        congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g₂) := by rw [h₁, h₂]
    _ = congruenceLiftGL n hq hm
        (congruenceUnliftMatrix n q m g₁ + congruenceUnliftMatrix n q m g₂) :=
      congruenceLiftGL_mul n hq hm _ _
    _ = congruenceLiftGL n hq hm
        (congruenceUnliftMatrix n q m g₂ + congruenceUnliftMatrix n q m g₁) :=
      congrArg (congruenceLiftGL n hq hm) (add_comm _ _)
    _ = congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g₂) *
        congruenceLiftGL n hq hm (congruenceUnliftMatrix n q m g₁) :=
      (congruenceLiftGL_mul n hq hm _ _).symm
    _ = g₂ * g₁ := by rw [h₁, h₂]

/-- Exact `Nat.card` of `ker(GL_n(ℤ/q^{m+1}ℤ) → GL_n(ℤ/q^mℤ))`: `q ^ (n ^ 2)`. -/
theorem natCard_ker_reduceGL_pow_succ (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    Nat.card ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker = q ^ (n ^ 2) := by
  have hNe : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  rw [Nat.card_congr (congruenceKerEquiv n hq hm).symm, Nat.card_eq_fintype_card]
  have hCardMat : Fintype.card (Matrix (Fin n) (Fin n) (ZMod q)) = (q ^ n) ^ n := by
    change Fintype.card (Fin n → Fin n → ZMod q) = (q ^ n) ^ n
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hCardMat, ← pow_mul, ← sq]

/-- Exact `Fintype.card` of `ker(GL_n(ℤ/q^{m+1}ℤ) → GL_n(ℤ/q^mℤ))`: `q ^ (n ^ 2)`. -/
theorem card_ker_reduceGL_pow_succ (n : ℕ) {q m : ℕ} (hq : 1 ≤ q) [NeZero (q ^ (m + 1))]
    (hm : 1 ≤ m) :
    Fintype.card ↥(reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker = q ^ (n ^ 2) := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_ker_reduceGL_pow_succ n hq hm

/-- Specialization to `ZMod (p ^ 2) → ZMod p` for any prime `p`:
`ker(GL_n(ℤ/p^2ℤ) → GL_n(ℤ/pℤ))` has exact cardinality `p ^ (n ^ 2)`. -/
theorem card_ker_reduceGL_sq_prime (n : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    have hNe : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    Fintype.card ↥(reduceGL n (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))).ker = p ^ (n ^ 2) := by
  intro hNe
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hComp :
      (Matrix.GeneralLinearGroup.map (e : ZMod (p ^ 1) →+* ZMod p)).comp
        (reduceGL n (Nat.pow_dvd_pow p (Nat.le_succ 1))) =
        reduceGL n (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) := by
    ext g i j
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((g : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) i j)
    rw [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply]
    rw [reduceGL_apply_entry, reduceGL_apply_entry, ← hz]
    simp
  have hKerEq :
      (reduceGL n (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))).ker =
        (reduceGL n (Nat.pow_dvd_pow p (Nat.le_succ 1))).ker := by
    ext g
    rw [← hComp, MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
    rw [← Matrix.GeneralLinearGroup.toMonoidHom_mapEquiv (Fin n) e]
    exact MulEquiv.map_eq_one_iff (Matrix.GeneralLinearGroup.mapEquiv (Fin n) e)
  rw [← Nat.card_eq_fintype_card, hKerEq]
  exact natCard_ker_reduceGL_pow_succ n (Nat.succ_le_of_lt hp.pos) (le_refl 1)

/-! ### 5. Regular Parameters and Length-$2$ Regular Sequences on Flat / Monic Towers -/

/-- Non-zero-divisors in `R` remain non-zero-divisors in any flat `R`-algebra `A`. -/
theorem algebraMap_mul_eq_zero_of_flat {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] {π : R} (hπ : ∀ r : R, π * r = 0 → r = 0)
    {a : A} (ha : algebraMap R A π * a = 0) :
    a = 0 := by
  have hLeft : IsLeftRegular π := by
    intro x y hxy
    dsimp only at hxy
    have hSub : π * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hπ (x - y) hSub)
  have hReg : IsRegular π := ⟨hLeft, hLeft.right_of_commute (fun b => Commute.all π b)⟩
  have hSMulReg : IsSMulRegular A π := Module.Flat.isSMulRegular_of_isRegular hReg
  have hSMulZero : π • a = π • (0 : A) := by rw [Algebra.smul_def, ha, smul_zero]
  exact hSMulReg hSMulZero

/-- Every `R`-regular element `π : R` remains regular on any monic tower `MonicQuotTower R k T`. -/
theorem algebraMap_mul_eq_zero_monicQuotTower {R : Type u} [CommRing R] {k : ℕ}
    {T : PolyTower R k} (hT : IsMonicTower T) {π : R} (hπ : ∀ r : R, π * r = 0 → r = 0)
    {a : MonicQuotTower R k T} (ha : algebraMap R (MonicQuotTower R k T) π * a = 0) :
    a = 0 := by
  have hFlat : Module.Flat R (MonicQuotTower R k T) := monicQuotTower_flat hT
  exact algebraMap_mul_eq_zero_of_flat hπ ha

/-- Over any Discrete Valuation Ring `R`, `R` admits a uniformizer (`Irreducible π`) that remains
a non-zero-divisor on every monic quotient tower `MonicQuotTower R k T`. -/
theorem dvr_uniformizer_regular_on_monicQuotTower (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {k : ℕ} {T : PolyTower R k} (hT : IsMonicTower T) :
    ∃ π : R, Irreducible π ∧
      ∀ a : MonicQuotTower R k T, algebraMap R (MonicQuotTower R k T) π * a = 0 → a = 0 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine ⟨π, hπ, fun a ha => algebraMap_mul_eq_zero_monicQuotTower hT ?_ ha⟩
  intro b hb
  rcases mul_eq_zero.mp hb with h0 | hb0
  · exact absurd h0 hπ.ne_zero
  · exact hb0

/-- Over `MvPowerSeries σ R`, any `R`-regular scalar `MvPowerSeries.C π` remains regular on
every monic quotient tower `MonicQuotTower (MvPowerSeries σ R) k T`. -/
theorem mvPowerSeries_C_regular_on_monicQuotTower {σ : Type w} {R : Type u} [CommRing R]
    {k : ℕ} {T : PolyTower (MvPowerSeries σ R) k} (hT : IsMonicTower T)
    {π : R} (hπ : ∀ r : R, π * r = 0 → r = 0)
    {a : MonicQuotTower (MvPowerSeries σ R) k T}
    (ha : algebraMap (MvPowerSeries σ R) (MonicQuotTower (MvPowerSeries σ R) k T)
      (MvPowerSeries.C π) * a = 0) :
    a = 0 := by
  refine algebraMap_mul_eq_zero_monicQuotTower hT ?_ ha
  intro φ hφ
  ext d
  rw [map_zero]
  refine hπ (MvPowerSeries.coeff d φ) ?_
  have hCoeff := congrArg (MvPowerSeries.coeff d) hφ
  simpa [MvPowerSeries.coeff_C_mul] using hCoeff

/-- Over `MvPowerSeries σ R`, every coordinate `MvPowerSeries.X s` remains regular on every
monic quotient tower `MonicQuotTower (MvPowerSeries σ R) k T`. -/
theorem mvPowerSeries_X_regular_on_monicQuotTower {σ : Type w} {R : Type u} [CommRing R]
    (s : σ) {k : ℕ} {T : PolyTower (MvPowerSeries σ R) k} (hT : IsMonicTower T)
    {a : MonicQuotTower (MvPowerSeries σ R) k T}
    (ha : algebraMap (MvPowerSeries σ R) (MonicQuotTower (MvPowerSeries σ R) k T)
      (MvPowerSeries.X s) * a = 0) :
    a = 0 := by
  refine algebraMap_mul_eq_zero_monicQuotTower hT ?_ ha
  intro φ hφ
  ext d
  have hCoeff := congrArg (MvPowerSeries.coeff (Finsupp.single s 1 + d)) hφ
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul, map_zero] at hCoeff
  simpa using hCoeff

/-- Predicate `IsRegularSeqTwo R M π₁ π₂` asserting that `(π₁, π₂)` is a regular sequence of
length `2` on the `R`-module `M`. -/
def IsRegularSeqTwo (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (π₁ π₂ : R) : Prop :=
  (∀ m : M, π₁ • m = 0 → m = 0) ∧
    (∀ m : M, (∃ m' : M, π₂ • m = π₁ • m') → ∃ m'' : M, m = π₁ • m'')
@[simp] theorem isRegularSeqTwo_def (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (π₁ π₂ : R) :
    IsRegularSeqTwo R M π₁ π₂ ↔
      (∀ m : M, π₁ • m = 0 → m = 0) ∧
        (∀ m : M, (∃ m' : M, π₂ • m = π₁ • m') → ∃ m'' : M, m = π₁ • m'') := Iff.rfl

/-- Equivalence between module-level and ring-level `IsRegularSeqTwo` on an `R`-algebra `A`. -/
theorem isRegularSeqTwo_iff_algebraMap {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] (π₁ π₂ : R) :
    IsRegularSeqTwo R A π₁ π₂ ↔
      IsRegularSeqTwo A A (algebraMap R A π₁) (algebraMap R A π₂) := by
  simp only [IsRegularSeqTwo, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]

/-- Flat preservation of length-$2$ regular sequences (Matsumura Theorem 7.4). -/
theorem isRegularSeqTwo_of_flat {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Flat R M] {π₁ π₂ : R} (hSeq : IsRegularSeqTwo R R π₁ π₂) :
    IsRegularSeqTwo R M π₁ π₂ := by
  rcases hSeq with ⟨hReg₁, hReg₂⟩
  refine ⟨?_, ?_⟩
  · intro m hm
    have hLeft₁ : IsLeftRegular π₁ := by
      intro x y hxy
      dsimp only at hxy
      have hSub : π₁ • (x - y) = 0 := by rw [smul_eq_mul, mul_sub, hxy, sub_self]
      exact sub_eq_zero.mp (hReg₁ (x - y) hSub)
    have hIsReg₁ : IsRegular π₁ :=
      ⟨hLeft₁, hLeft₁.right_of_commute (fun b => Commute.all π₁ b)⟩
    exact Module.Flat.isSMulRegular_of_isRegular hIsReg₁ (by simpa using hm)
  · intro m ⟨m', hm'⟩
    let I : Ideal R := Ideal.span {π₁}
    let f₁ : R →ₗ[R] R := LinearMap.lsmul R R π₁
    let q₁ : R →ₗ[R] R ⧸ I := Submodule.mkQ I
    let μ₂ : (R ⧸ I) →ₗ[R] (R ⧸ I) := LinearMap.lsmul R (R ⧸ I) π₂
    have hExactR : Function.Exact f₁ q₁ := by
      intro x
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    have hInjμ₂ : Function.Injective μ₂ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      obtain ⟨r'', hr''⟩ := hReg₂ r ⟨r', hr'⟩
      rw [hr'']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r'', rfl⟩)
    have hInjTensor : Function.Injective (μ₂.rTensor M) :=
      Module.Flat.rTensor_preserves_injective_linearMap μ₂ hInjμ₂
    have hExactTensor : Function.Exact (f₁.rTensor M) (q₁.rTensor M) :=
      Module.Flat.rTensor_exact M hExactR
    have hZeroμ : (μ₂.rTensor M) ((q₁ 1) ⊗ₜ[R] m) = 0 := by
      calc
        (μ₂.rTensor M) ((q₁ 1) ⊗ₜ[R] m) = (π₂ • q₁ 1) ⊗ₜ[R] m := rfl
        _ = (q₁ 1) ⊗ₜ[R] (π₂ • m) := TensorProduct.smul_tmul π₂ (q₁ 1) m
        _ = (q₁ 1) ⊗ₜ[R] (π₁ • m') := by rw [hm']
        _ = (π₁ • q₁ 1) ⊗ₜ[R] m' := (TensorProduct.smul_tmul π₁ (q₁ 1) m').symm
        _ = (q₁ π₁) ⊗ₜ[R] m' := by rw [← map_smul, smul_eq_mul, mul_one]
        _ = 0 := by
            have hq₁Zero : q₁ π₁ = 0 := by
              rw [Submodule.mkQ_apply]
              exact (Submodule.Quotient.mk_eq_zero I).mpr
                (Ideal.subset_span (Set.mem_singleton π₁))
            rw [hq₁Zero, zero_tmul]
    have hKerQ : (q₁.rTensor M) ((1 : R) ⊗ₜ[R] m) = 0 := hInjTensor (by simpa using hZeroμ)
    obtain ⟨w, hw⟩ := (hExactTensor ((1 : R) ⊗ₜ[R] m)).mp hKerQ
    have hLidMap :
        (TensorProduct.lid R M).toLinearMap.comp (f₁.rTensor M) =
          (LinearMap.lsmul R M π₁).comp (TensorProduct.lid R M).toLinearMap :=
      TensorProduct.ext' fun r n => by
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.rTensor_tmul, lid_tmul, map_smul, LinearMap.lsmul_apply, f₁]
        rw [smul_eq_mul, mul_smul]
        exact smul_comm π₁ r n
    refine ⟨TensorProduct.lid R M w, ?_⟩
    have hAp := congrArg (TensorProduct.lid R M) hw
    have hEval := LinearMap.congr_fun hLidMap w
    simpa [LinearMap.comp_apply] using hAp.symm.trans hEval

/-- Every monic quotient tower preserves any length-$2$ regular sequence from the base ring `R`. -/
theorem isRegularSeqTwo_monicQuotTower {R : Type u} [CommRing R] {k : ℕ}
    {T : PolyTower R k} (hT : IsMonicTower T) {π₁ π₂ : R}
    (hSeq : IsRegularSeqTwo R R π₁ π₂) :
    IsRegularSeqTwo R (MonicQuotTower R k T) π₁ π₂ := by
  have hFlat : Module.Flat R (MonicQuotTower R k T) := monicQuotTower_flat hT
  exact isRegularSeqTwo_of_flat hSeq

/-- Producer 1 for `IsRegularSeqTwo`: `(C π, X)` on `Polynomial R` for `R`-regular `π`. -/
theorem isRegularSeqTwo_polynomial_C_X {R : Type u} [CommRing R] {π : R}
    (hπ : ∀ r : R, π * r = 0 → r = 0) :
    IsRegularSeqTwo (Polynomial R) (Polynomial R) (Polynomial.C π) Polynomial.X := by
  refine ⟨?_, ?_⟩
  · intro f hf
    ext i
    rw [coeff_zero]
    refine hπ (f.coeff i) ?_
    simpa [smul_eq_mul, coeff_C_mul] using congrArg (fun p : Polynomial R => p.coeff i) hf
  · intro f ⟨g, hg⟩
    refine ⟨g.divX, ?_⟩
    ext i
    simpa [smul_eq_mul, coeff_X_mul, coeff_C_mul, coeff_divX] using
      congrArg (fun p : Polynomial R => p.coeff (i + 1)) hg

/-- Producer 2 for `IsRegularSeqTwo`: `(C π, X)` on `PowerSeries R` for `R`-regular `π`. -/
theorem isRegularSeqTwo_powerSeries_C_X {R : Type u} [CommRing R] {π : R}
    (hπ : ∀ r : R, π * r = 0 → r = 0) :
    IsRegularSeqTwo (PowerSeries R) (PowerSeries R) (PowerSeries.C π) PowerSeries.X := by
  refine ⟨?_, ?_⟩
  · intro φ hφ
    ext i
    rw [map_zero]
    refine hπ (PowerSeries.coeff i φ) ?_
    simpa [smul_eq_mul, PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff i) hφ
  · intro φ ⟨ψ, hψ⟩
    refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) ψ), ?_⟩
    ext i
    simpa [smul_eq_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff (i + 1)) hψ

/-- Producer 3 for `IsRegularSeqTwo`: `(X, C π)` on `PowerSeries R` for `R`-regular `π`. -/
theorem isRegularSeqTwo_powerSeries_X_C {R : Type u} [CommRing R] {π : R}
    (hπ : ∀ r : R, π * r = 0 → r = 0) :
    IsRegularSeqTwo (PowerSeries R) (PowerSeries R) PowerSeries.X (PowerSeries.C π) := by
  refine ⟨?_, ?_⟩
  · intro φ hφ
    apply PowerSeries.X_mul_injective
    simpa [smul_eq_mul] using hφ
  · intro φ ⟨ψ, hψ⟩
    have hConstZero : PowerSeries.constantCoeff φ = 0 := by
      refine hπ (PowerSeries.constantCoeff φ) ?_
      simpa [smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff] using congrArg (PowerSeries.coeff 0) hψ
    refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) φ), ?_⟩
    have hShift := PowerSeries.eq_X_mul_shift_add_const φ
    rw [hConstZero, map_zero, add_zero] at hShift
    simpa [smul_eq_mul] using hShift

/-- Synthesis (Katz–Mazur Theorem 1.10.1 / Harris–Taylor Proposition II.2.1): `(C π, X)` remains a
ring-level regular sequence of length `2` inside the Drinfeld level-$1$ universal basis algebra
over `PowerSeries R` for every `2 ≤ q`. -/
theorem isRegularSeqTwo_drinfeldBasisTower_powerSeries {R : Type u} [CommRing R]
    {π : R} (hπ : ∀ r : R, π * r = 0 → r = 0) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    let A := MonicQuotTower (PowerSeries R) n
      (drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) q n)
    IsRegularSeqTwo A A
      (algebraMap (PowerSeries R) A (PowerSeries.C π))
      (algebraMap (PowerSeries R) A PowerSeries.X) := by
  intro A
  rw [← isRegularSeqTwo_iff_algebraMap]
  exact isRegularSeqTwo_monicQuotTower
    (isMonicTower_drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) hq n)
    (isRegularSeqTwo_powerSeries_C_X hπ)

/-! ### 6. Concrete Witnesses (`n = 2, p = 3`) and `m = 0` Sharpness -/

/-- Concrete witness `n = 2, p = 3`: `glFiniteOrder 3 2 = 48`. -/
theorem glFiniteOrder_three_two : glFiniteOrder 3 2 = 48 := by decide

/-- Concrete witness `n = 3, p = 2`: `glFiniteOrder 2 3 = 168`. -/
theorem glFiniteOrder_two_three : glFiniteOrder 2 3 = 168 := by decide

/-- Concrete witness over the complete DVR `PowerSeries (ZMod 3)`: Drinfeld level-$1$ basis tower
at `(q, n) = (3, 2)` has exact free rank `48`. -/
theorem drinfeldBasisTower_rank_three_two :
    IsDiscreteValuationRing (PowerSeries (ZMod 3)) ∧
      Module.rank (PowerSeries (ZMod 3))
        (MonicQuotTower (PowerSeries (ZMod 3)) 2
          (drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X 3 2)) = 48 := by
  have hPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨inferInstance, ?_⟩
  rw [drinfeldBasisTower_rank_eq (PowerSeries (ZMod 3)) PowerSeries.X (by decide : 2 ≤ 3) 2]
  rw [glFiniteOrder_three_two]
  rfl

/-- Concrete witness `n = 2, p = 3`: `Fintype.card ↥(reduceGL 2 (3 ∣ 9)).ker = 81`. -/
theorem card_ker_reduceGL_two_nine_three :
    Fintype.card ↥(reduceGL 2 (by decide : 3 ∣ 9)).ker = 81 := by
  have hPrime : Nat.Prime 3 := by decide
  simpa using card_ker_reduceGL_sq_prime 2 hPrime

/-- Ground `IsPositiveMonicTower` witness over `PowerSeries (ZMod 3)` at `(q, n) = (3, 2)`. -/
theorem isPositiveMonicTower_drinfeld_three_two :
    IsPositiveMonicTower
      (drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X 3 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isPositiveMonicTower_drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X
    (by decide : 2 ≤ 3) 2

/-- Ground `IsPositiveMonicTower` witness over `ℤ` at `(q, n) = (2, 3)`. -/
theorem isPositiveMonicTower_drinfeld_two_three :
    IsPositiveMonicTower (drinfeldBasisTower ℤ 2 2 3) :=
  isPositiveMonicTower_drinfeldBasisTower ℤ 2 (by decide : 2 ≤ 2) 3

/-- Ground `IsMonicTower` witness over `PowerSeries (ZMod 3)` at `(q, n) = (3, 2)`. -/
theorem isMonicTower_drinfeld_three_two :
    IsMonicTower (drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X 3 2) :=
  isMonicTower_drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X (by decide : 2 ≤ 3) 2

/-- Ground `IsMonicTower` witness over `ℤ` at `(q, n) = (2, 3)`. -/
theorem isMonicTower_drinfeld_two_three :
    IsMonicTower (drinfeldBasisTower ℤ 2 2 3) :=
  isMonicTower_drinfeldBasisTower ℤ 2 (by decide : 2 ≤ 2) 3

/-- Ground `IsRegularSeqTwo` witness `(C 2, X)` on `Polynomial ℤ`. -/
theorem isRegularSeqTwo_int_poly_two_X :
    IsRegularSeqTwo (Polynomial ℤ) (Polynomial ℤ) (Polynomial.C 2) Polynomial.X :=
  isRegularSeqTwo_polynomial_C_X fun _ hr => (mul_eq_zero.mp hr).resolve_left (by decide)

/-- Ground `IsRegularSeqTwo` witness `(C 3, X)` on `PowerSeries ℤ`. -/
theorem isRegularSeqTwo_int_powerSeries_three_X :
    IsRegularSeqTwo (PowerSeries ℤ) (PowerSeries ℤ) (PowerSeries.C 3) PowerSeries.X :=
  isRegularSeqTwo_powerSeries_C_X fun _ hr => (mul_eq_zero.mp hr).resolve_left (by decide)

/-- Elementary transvection `1 + Matrix.single i j c` in `GL_n(R)` for `i ≠ j`. -/
def transvectionGL {n : ℕ} {R : Type u} [CommRing R] (i j : Fin n) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := 1 + Matrix.single i j c
  inv := 1 + Matrix.single i j (-c)
  val_inv := by
    have hNil : Matrix.single i j c * Matrix.single i j (-c) = 0 := by simp [hij.symm]
    rw [add_mul, one_mul, mul_add, mul_one, hNil, add_zero]
    rw [show 1 + Matrix.single i j (-c) + Matrix.single i j c =
      1 + (Matrix.single i j (-c) + Matrix.single i j c) by abel]
    rw [← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    have hNil : Matrix.single i j (-c) * Matrix.single i j c = 0 := by simp [hij.symm]
    rw [add_mul, one_mul, mul_add, mul_one, hNil, add_zero]
    rw [show 1 + Matrix.single i j c + Matrix.single i j (-c) =
      1 + (Matrix.single i j c + Matrix.single i j (-c)) by abel]
    rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
@[simp] theorem transvectionGL_val {n : ℕ} {R : Type u} [CommRing R] (i j : Fin n) (hij : i ≠ j)
    (c : R) : (transvectionGL i j hij c : Matrix (Fin n) (Fin n) R) = 1 + Matrix.single i j c :=
  rfl

/-- Non-commutativity of `GL_n(R)` at level `1` for every `n ≥ 2` and nontrivial commutative ring
`R` (contrasting with the abelian principal congruence kernel for `m ≥ 1`). -/
theorem exists_mul_ne_comm_gl {n : ℕ} (hn : 2 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ g h : Matrix.GeneralLinearGroup (Fin n) R, g * h ≠ h * g := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro hEq
    have hVal : (0 : ℕ) = 1 := congrArg Fin.val hEq
    omega
  refine ⟨transvectionGL i₀ i₁ h01 1, transvectionGL i₁ i₀ h01.symm 1, ?_⟩
  intro hComm
  have hMat :
      ((transvectionGL i₀ i₁ h01 (1 : R) * transvectionGL i₁ i₀ h01.symm 1 :
          Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i₀ i₀ =
        ((transvectionGL i₁ i₀ h01.symm (1 : R) * transvectionGL i₀ i₁ h01 1 :
            Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i₀ i₀ :=
    congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) R =>
      (x : Matrix (Fin n) (Fin n) R) i₀ i₀) hComm
  rw [Units.val_mul, Units.val_mul, transvectionGL_val, transvectionGL_val] at hMat
  have hLHS :
      ((1 + Matrix.single i₀ i₁ (1 : R)) * (1 + Matrix.single i₁ i₀ (1 : R))) i₀ i₀ =
        (1 : R) + 1 := by
    have hExpand :
        (1 + Matrix.single i₀ i₁ (1 : R)) * (1 + Matrix.single i₁ i₀ (1 : R)) =
          1 + Matrix.single i₁ i₀ 1 +
            (Matrix.single i₀ i₁ 1 + Matrix.single i₀ i₀ 1) := by
      rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_same, mul_one]
    rw [hExpand]
    simp [Matrix.single, h01.symm]
  have hRHS :
      ((1 + Matrix.single i₁ i₀ (1 : R)) * (1 + Matrix.single i₀ i₁ (1 : R))) i₀ i₀ =
        (1 : R) := by
    have hExpand :
        (1 + Matrix.single i₁ i₀ (1 : R)) * (1 + Matrix.single i₀ i₁ (1 : R)) =
          1 + Matrix.single i₀ i₁ 1 +
            (Matrix.single i₁ i₀ 1 + Matrix.single i₁ i₁ 1) := by
      rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_same, mul_one]
    rw [hExpand]
    simp [Matrix.single, h01.symm]
  rw [hLHS, hRHS] at hMat
  have hOneZero : (1 : R) = 0 := by
    calc
      (1 : R) = ((1 : R) + 1) - 1 := by abel
      _ = (1 : R) - 1 := by rw [hMat]
      _ = 0 := sub_self 1
  exact one_ne_zero hOneZero

/-- Sharpness of `1 ≤ m` at level `m = 0` (`c = 1`): `(1 + E) * (1 + E) ≠ 1 + (E + E)` on `E = 1`
over any nontrivial ring `R` and `1 ≤ n`. -/
theorem one_add_mul_one_add_ne {n : ℕ} (hn : 1 ≤ n) (R : Type u) [Ring R] [Nontrivial R] :
    let E : Matrix (Fin n) (Fin n) R := 1
    (1 + (1 : R) • E) * (1 + (1 : R) • E) ≠ 1 + (1 : R) • (E + E) := by
  intro E hEq
  let i₀ : Fin n := ⟨0, hn⟩
  have hExpand :
      ((1 : Matrix (Fin n) (Fin n) R) + 1) * ((1 : Matrix (Fin n) (Fin n) R) + 1) =
        (1 + (1 + 1)) + 1 := by
    rw [mul_add, mul_one]
    abel
  rw [show E = 1 from rfl, one_smul, one_smul, hExpand] at hEq
  have hSub : (1 : Matrix (Fin n) (Fin n) R) = 0 := by
    calc
      (1 : Matrix (Fin n) (Fin n) R) = ((1 + (1 + 1)) + 1) - (1 + (1 + 1)) := by abel
      _ = (1 + (1 + 1)) - (1 + (1 + 1)) := by rw [hEq]
      _ = 0 := sub_self _
  have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i₀ i₀) hSub
  simpa using one_ne_zero hEntry

/-- Sharpness on `congruenceMatrix n q 0` (`m = 0`, where `q ^ 0 = 1`): for `1 ≤ n` and `2 ≤ q`,
`congruenceMatrix n q 0 1 * congruenceMatrix n q 0 1 ≠ congruenceMatrix n q 0 (1 + 1)`. -/
theorem congruenceMatrix_mul_ne_at_zero {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    congruenceMatrix n q 0 1 * congruenceMatrix n q 0 1 ≠
      congruenceMatrix n q 0 (1 + 1) := by
  have hFact : Fact (1 < q) := ⟨by omega⟩
  have hNt1 : Nontrivial (ZMod (q ^ 1)) := ZMod.nontrivial_iff.mpr (by
    rw [pow_one]
    omega)
  intro hEq
  have hMapOne :
      ((1 : Matrix (Fin n) (Fin n) (ZMod q)).map (scaleLift q 0)) =
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [scaleLift_def, ZMod.val_one q]
    · simp [Matrix.one_apply_ne hij]
  have hMapTwo :
      (((1 : Matrix (Fin n) (Fin n) (ZMod q)) + 1).map (scaleLift q 0)) =
        (1 + 1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1))) := by
    ext i j
    rw [Matrix.map_apply, Matrix.add_apply, scaleLift_add (by omega : 1 ≤ q) 0]
    by_cases hij : i = j
    · subst hij
      simp [scaleLift_def, ZMod.val_one q]
    · simp [Matrix.one_apply_ne hij]
  rw [congruenceMatrix_def, congruenceMatrix_def, hMapOne, hMapTwo] at hEq
  have hExpand :
      ((1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1))) + 1) * (1 + 1) =
        (1 + (1 + 1)) + 1 := by
    rw [mul_add, mul_one]
    abel
  rw [hExpand] at hEq
  have hSub : (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1))) = 0 := by
    calc
      (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1))) =
          ((1 + (1 + 1)) + 1) - (1 + (1 + 1)) := by abel
      _ = (1 + (1 + 1)) - (1 + (1 + 1)) := by rw [hEq]
      _ = 0 := sub_self _
  have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod (q ^ 1)) => M ⟨0, hn⟩ ⟨0, hn⟩) hSub
  simpa using one_ne_zero hEntry

/-- Sharpness of unit-lifting at `m = 0`: `congruenceMatrix n q 0 (-1)` is the zero matrix and
hence not a unit for `1 ≤ n` and `2 ≤ q`. -/
theorem not_isUnit_congruenceMatrix_zero {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    ¬ IsUnit (congruenceMatrix n q 0 (-1)) := by
  have hFact : Fact (1 < q) := ⟨by omega⟩
  have hNt1 : Nontrivial (ZMod (q ^ 1)) := ZMod.nontrivial_iff.mpr (by
    rw [pow_one]
    omega)
  have hZero : congruenceMatrix n q 0 (-1) = 0 := by
    ext i j
    rw [congruenceMatrix_def, Matrix.add_apply, Matrix.map_apply, Matrix.neg_apply]
    rw [scaleLift_neg (by omega : 1 ≤ q) 0, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp [scaleLift_def, ZMod.val_one q]
    · simp [Matrix.one_apply_ne hij]
  rw [hZero]
  have hNontrivMat : Nontrivial (Matrix (Fin n) (Fin n) (ZMod (q ^ 1))) := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod (q ^ 1)) => M ⟨0, hn⟩ ⟨0, hn⟩) h01
    exact zero_ne_one hEntry
  exact not_isUnit_zero

end ShimuraVarieties.RegularLocalFlatness
