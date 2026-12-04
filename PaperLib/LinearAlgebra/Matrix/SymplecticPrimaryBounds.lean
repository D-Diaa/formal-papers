module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import PaperLib.LinearAlgebra.Matrix.FiniteUnitaryUnipotent
public import PaperLib.LinearAlgebra.Matrix.SymplecticPrimaryDecomp
public import PaperLib.LinearAlgebra.Matrix.UnipotentCount

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Trace.Basic

/-!
# Primary Helpers and Type 3a / 3b Fiber Bounds in $\mathrm{GSp}(2r, F)^\gamma$

This module provides shared arithmetic, trace-duality, finite-field involution, and standard
symplectic-form helpers for primary characteristic-polynomial fiber bounds in
$\mathrm{GSp}(2r, F)^\gamma$ over a finite field $F$ with $(2 : F) \ne 0$, together with the
Type 3a ($P = (X - \lambda)^{2m}$, $\lambda^2 = \gamma$) and Type 3b ($P = (X^2 - \gamma)^f$,
$X^2 - \gamma$ irreducible) primary bounds.

## Main definitions

* `PaperLib.Matrix.stdSympForm`: the standard alternating bilinear form
  $\omega(x, y) = x^{\mathsf{T}} J y$ on `Fin r ⊕ Fin r → F`.

## Main results

* `PaperLib.Matrix.sub_one_pow_le_pow_sub_one`,
  `PaperLib.Matrix.sub_one_pow_mul_le_pow_sub_one_pow`: elementary exponent inequalities.
* `PaperLib.Matrix.charpoly_eq_pow_of_aeval_pow_eq_zero`: characteristic polynomial of a matrix
  annihilated by a power of a monic irreducible polynomial.
* `PaperLib.Matrix.isNilpotent_aeval_smul_add_of_isNilpotent`: nilpotency of $p(\alpha I + N)$
  when $p(\alpha) = 0$ and $N$ is nilpotent.
* `PaperLib.Matrix.existsUnique_trace_mul_eq`, `PaperLib.Matrix.exists_traceDualBasis`,
  `PaperLib.Matrix.trace_algEquiv_apply`: finite separable trace duality.
* `PaperLib.Matrix.exists_involution_eq_pow_of_ne_id`: every non-trivial $F$-involution on a
  finite extension $K/F$ (odd characteristic) has even degree $[K : F] = 2c$ and equals
  $x \mapsto x^{|F|^c}$.
* `PaperLib.Matrix.card_isGSpMatrix_charpoly_linear_pow_le`: Type 3a primary bound.
* `PaperLib.Matrix.card_isGSpMatrix_charpoly_quad_pow_le`: Type 3b primary bound.

## References

* N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family of
  curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180, §3.
* D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 8.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

/-! ### 1. Arithmetic, Matrix, Trace-Duality, and Finite-Field Involution Helpers -/

section PrimaryHelpers

/-- For integers $q \ge 1$ and $c \ge 1$, $(q - 1)^c \le q^c - 1$. -/
theorem sub_one_pow_le_pow_sub_one {q c : ℕ} (hq : 1 ≤ q) (hc : 1 ≤ c) :
    (q - 1) ^ c ≤ q ^ c - 1 := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq
    have hqk1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq
    have hstep : (q - 1) ^ (k + 1) ≤ (q ^ k - 1) * (q - 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ ih
    refine hstep.trans ?_
    zify [hqk, hq, hqk1]
    have hpow : (q : ℤ) ^ (k + 1) = (q : ℤ) ^ k * q := pow_succ (q : ℤ) k
    have hqk' : (1 : ℤ) ≤ (q : ℤ) ^ k := by exact_mod_cast hqk
    have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith

/-- For $q \ge 1$, $c \ge 1$, and any $f \in \mathbb{N}$, $(q - 1)^{cf} \le (q^c - 1)^f$. -/
theorem sub_one_pow_mul_le_pow_sub_one_pow {q c : ℕ} (hq : 1 ≤ q) (hc : 1 ≤ c) (f : ℕ) :
    (q - 1) ^ (c * f) ≤ (q ^ c - 1) ^ f := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (sub_one_pow_le_pow_sub_one hq hc) f

/-- If `A` commutes with `B`, then `A` commutes with `Polynomial.aeval B q`. -/
theorem commute_aeval_right {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {A B : R} (h : Commute A B) (q : F[X]) :
    Commute A (Polynomial.aeval B q) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_right ih₂
  | monomial k c =>
    rw [Polynomial.aeval_monomial]
    exact Commute.mul_right (Algebra.commutes c A).symm (h.pow_right k)

/-- If `A` commutes with `B`, then `Polynomial.aeval A q` commutes with `B`. -/
theorem commute_aeval_left {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {A B : R} (h : Commute A B) (q : F[X]) :
    Commute (Polynomial.aeval A q) B :=
  (commute_aeval_right h.symm q).symm

private theorem unit_conj_pow {R : Type*} [Ring R] (u : Rˣ) (x : R) (t : ℕ) :
    (u.1 * x * (u⁻¹ : Rˣ).1) ^ t = u.1 * x ^ t * (u⁻¹ : Rˣ).1 := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ, pow_succ, iht]
    calc (u.1 * x ^ t * (u⁻¹ : Rˣ).1) * (u.1 * x * (u⁻¹ : Rˣ).1)
        = u.1 * x ^ t * ((u⁻¹ : Rˣ).1 * u.1) * x * (u⁻¹ : Rˣ).1 := by simp only [mul_assoc]
      _ = u.1 * (x ^ t * x) * (u⁻¹ : Rˣ).1 := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]

/-- Conjugation by a unit preserves nilpotency. -/
theorem isNilpotent_unit_conj {R : Type*} [Ring R] (u : Rˣ) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (u.1 * x * (u⁻¹ : Rˣ).1) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [unit_conj_pow, hk, mul_zero, zero_mul]⟩

/-- Polynomial evaluation commutes with conjugation by a unit. -/
theorem aeval_unit_conj {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (u : Rˣ) (x : R) (q : F[X]) :
    Polynomial.aeval (u.1 * x * (u⁻¹ : Rˣ).1) q = u.1 * Polynomial.aeval x q * (u⁻¹ : Rˣ).1 := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, mul_add, add_mul, ih₁, ih₂]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, unit_conj_pow, ← mul_assoc,
      ← mul_assoc, Algebra.commutes c u.1]
    simp only [mul_assoc]

/-- Every monic irreducible polynomial over a finite field is separable. -/
theorem separable_of_monic_irreducible_of_finite {F : Type*} [Field F] [Finite F] {p : F[X]}
    (hmon : p.Monic) (hirr : Irreducible p) : p.Separable := by
  have : Fintype F := Fintype.ofFinite F
  have : Fact (Irreducible p) := ⟨hirr⟩
  let K := AdjoinRoot p
  have : FiniteDimensional F K := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Algebra.IsSeparable F K := inferInstance
  have hmin : minpoly F (AdjoinRoot.root p) = p :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p) hmon).symm
  rw [← hmin]
  exact Algebra.IsSeparable.isSeparable F (AdjoinRoot.root p)

/-- Lift an element `x : A` of a (possibly non-commutative) `F`-algebra satisfying `aeval x p = 0`
to an `F`-algebra homomorphism `AdjoinRoot p →ₐ[F] A` sending `AdjoinRoot.root p ↦ x`. -/
noncomputable def adjoinRootLiftAlgHom {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (p : F[X]) (x : A) (hx : Polynomial.aeval x p = 0) : AdjoinRoot p →ₐ[F] A :=
  let f : F[X] →ₐ[F] A := Polynomial.aeval x
  let liftRing : AdjoinRoot p →+* A :=
    Ideal.Quotient.lift (Ideal.span {p}) f.toRingHom fun q hq ↦ by
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      change Polynomial.aeval x (p * r) = 0
      rw [map_mul, hx, zero_mul]
  { liftRing with
    commutes' := fun c ↦ by
      change Ideal.Quotient.lift (Ideal.span {p}) (Polynomial.aeval x).toRingHom _
          (Ideal.Quotient.mk (Ideal.span {p}) (Polynomial.C c)) = algebraMap F A c
      rw [Ideal.Quotient.lift_mk]
      exact Polynomial.aeval_C x c }

theorem adjoinRootLiftAlgHom_root {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (p : F[X]) (x : A) (hx : Polynomial.aeval x p = 0) :
    adjoinRootLiftAlgHom p x hx (AdjoinRoot.root p) = x := by
  change Ideal.Quotient.lift (Ideal.span {p}) (Polynomial.aeval x).toRingHom _
      (Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X) = x
  rw [Ideal.Quotient.lift_mk]
  exact Polynomial.aeval_X x

/-- Coefficient formula for `gammaDual γ p`. -/
theorem gammaDual_coeff {F : Type*} [Field F] (γ : F) (p : F[X]) (k : ℕ) :
    (gammaDual γ p).coeff k =
      if k ≤ p.natDegree then
        (p.coeff 0)⁻¹ * (p.coeff (p.natDegree - k) * γ ^ (p.natDegree - k))
      else 0 :=
  coeff_gammaDual γ p k

/-- Evaluating a polynomial at the restriction of a matrix `M` to an invariant submodule `S`. -/
theorem aeval_restrict_mulVec {F n : Type*} [CommRing F] [Fintype n] [DecidableEq n]
    {S : Submodule F (n → F)} {M : _root_.Matrix n n F} (hM : ∀ x ∈ S, M *ᵥ x ∈ S)
    (q : F[X]) (x : S) :
    (Polynomial.aeval
        ({ toFun := fun z : S ↦ ⟨M *ᵥ z.1, hM z.1 z.2⟩
           map_add' := fun a b ↦ Subtype.ext (Matrix.mulVec_add M a.1 b.1)
           map_smul' := fun c a ↦ Subtype.ext (Matrix.mulVec_smul M c a.1) } : S →ₗ[F] S)
        q x).1 =
      Polynomial.aeval M q *ᵥ x.1 := by
  set fM : S →ₗ[F] S :=
    { toFun := fun z : S ↦ ⟨M *ᵥ z.1, hM z.1 z.2⟩
      map_add' := fun a b ↦ Subtype.ext (Matrix.mulVec_add M a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (Matrix.mulVec_smul M c a.1) }
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Matrix.add_mulVec, ih₁, ih₂]
  | monomial m c =>
    have hpow : ∀ t : ℕ, ((fM ^ t) x).1 = M ^ t *ᵥ x.1 := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, ← Matrix.mulVec_mulVec]
        exact congrArg (M *ᵥ ·) iht
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mul, Matrix.one_mul,
      LinearMap.smul_apply, Submodule.coe_smul, hpow, Matrix.smul_mulVec]

/-- The standard alternating symplectic form $\omega(x, y) = x^{\mathsf{T}} J y$ on
`Fin r ⊕ Fin r → F`. -/
def stdSympForm (r : ℕ) (F : Type*) [CommRing F] :
    (Fin r ⊕ Fin r → F) →ₗ[F] (Fin r ⊕ Fin r → F) →ₗ[F] F where
  toFun x :=
    { toFun := fun y ↦ dotProduct x (_root_.Matrix.J (Fin r) F *ᵥ y)
      map_add' := fun y₁ y₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c y ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
  map_add' x₁ x₂ := by ext y; exact add_dotProduct x₁ x₂ _
  map_smul' c x := by ext y; exact smul_dotProduct c x _

@[simp]
theorem stdSympForm_apply {r : ℕ} {F : Type*} [CommRing F] (x y : Fin r ⊕ Fin r → F) :
    stdSympForm r F x y = dotProduct x (_root_.Matrix.J (Fin r) F *ᵥ y) := by
  simp only [stdSympForm, LinearMap.coe_mk, AddHom.coe_mk]

theorem stdSympForm_self {r : ℕ} {F : Type*} [CommRing F] (x : Fin r ⊕ Fin r → F) :
    stdSympForm r F x x = 0 := by
  change dotProduct x (_root_.Matrix.J (Fin r) F *ᵥ x) = 0
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.J,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
  have hcomm : ∑ i, x (Sum.inr i) * x (Sum.inl i) = ∑ i, x (Sum.inl i) * x (Sum.inr i) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm, neg_add_cancel]

theorem stdSympForm_skew {r : ℕ} {F : Type*} [CommRing F] (x y : Fin r ⊕ Fin r → F) :
    stdSympForm r F y x = -stdSympForm r F x y := by
  have h0 := stdSympForm_self (r := r) (F := F) (x + y)
  simp only [map_add, LinearMap.add_apply, stdSympForm_self, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem stdSympForm_nondegenerate {r : ℕ} {F : Type*} [CommRing F] {x : Fin r ⊕ Fin r → F}
    (hx : ∀ y, stdSympForm r F x y = 0) : x = 0 := by
  have hJx : (_root_.Matrix.J (Fin r) F)ᵀ *ᵥ x = 0 := by
    ext i
    have h := hx (Pi.single i 1)
    change dotProduct x (_root_.Matrix.J (Fin r) F *ᵥ Pi.single i 1) = 0 at h
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
    simpa [dotProduct, Pi.single_apply] using h
  have hneg : _root_.Matrix.J (Fin r) F *ᵥ x = 0 := by
    rw [Matrix.J_transpose, Matrix.neg_mulVec] at hJx
    exact neg_eq_zero.mp hJx
  calc x = (1 : _root_.Matrix _ _ F) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((-_root_.Matrix.J (Fin r) F) * _root_.Matrix.J (Fin r) F) *ᵥ x := by
        rw [Matrix.neg_J_mul_J]
    _ = (-_root_.Matrix.J (Fin r) F) *ᵥ (_root_.Matrix.J (Fin r) F *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hneg, Matrix.mulVec_zero]

theorem dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n] {F : Type*} [CommRing F]
    (M : _root_.Matrix m n F) (x : n → F) (y : m → F) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  calc dotProduct (M *ᵥ x) y = dotProduct y (M *ᵥ x) := dotProduct_comm _ _
    _ = dotProduct (y ᵥ* M) x := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (Mᵀ *ᵥ y) x := by rw [Matrix.mulVec_transpose]
    _ = dotProduct x (Mᵀ *ᵥ y) := dotProduct_comm _ _

theorem stdSympForm_mulVec_left {r : ℕ} {F : Type*} [CommRing F]
    (M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) (x y : Fin r ⊕ Fin r → F) :
    stdSympForm r F (M *ᵥ x) y = stdSympForm r F x (sympAdjoint M *ᵥ y) := by
  change dotProduct (M *ᵥ x) (_root_.Matrix.J _ F *ᵥ y) =
    dotProduct x (_root_.Matrix.J _ F *ᵥ (sympAdjoint M *ᵥ y))
  have hJ : Mᵀ * _root_.Matrix.J (Fin r) F = _root_.Matrix.J (Fin r) F * sympAdjoint M :=
    transpose_mul_J_eq_J_mul_sympAdjoint M
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec]

theorem stdSympForm_gsp {r : ℕ} {F : Type*} [CommRing F] {γ : F}
    {M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} (hM : IsGSpMatrix r γ M)
    (x y : Fin r ⊕ Fin r → F) :
    stdSympForm r F (M *ᵥ x) (M *ᵥ y) = γ * stdSympForm r F x y := by
  change dotProduct (M *ᵥ x) (_root_.Matrix.J _ F *ᵥ (M *ᵥ y)) =
    γ * dotProduct x (_root_.Matrix.J _ F *ᵥ y)
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem isGSpMatrix_of_stdSympForm_single {r : ℕ} {F : Type*} [CommRing F] {μ : F}
    {M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    (h : ∀ i j, stdSympForm r F (M *ᵥ Finsupp.single i 1) (M *ᵥ Finsupp.single j 1) =
      μ * stdSympForm r F (Finsupp.single i 1) (Finsupp.single j 1)) :
    IsGSpMatrix r μ M := by
  ext i j
  have hij := h i j
  simp only [stdSympForm_apply] at hij
  have hL : dotProduct (M *ᵥ Finsupp.single i (1 : F))
      (_root_.Matrix.J (Fin r) F *ᵥ (M *ᵥ Finsupp.single j 1)) =
      (Mᵀ * _root_.Matrix.J (Fin r) F * M) i j := by
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
  have hR : μ * dotProduct (Finsupp.single i (1 : F))
      (_root_.Matrix.J (Fin r) F *ᵥ Finsupp.single j 1) = (μ • _root_.Matrix.J (Fin r) F) i j := by
    simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
  exact hL.symm.trans (hij.trans hR)

/-- If `S ∈ GSp(2r, F)^γ` (`γ ≠ 0`) and `aeval S (gammaDual γ p) *ᵥ y = 0` (`p(0) ≠ 0`), then
`aeval (sympAdjoint S) p *ᵥ y = 0`. -/
theorem aeval_sympAdjoint_mulVec_eq_zero_of_gammaDual {F : Type*} [Field F] {r : ℕ} {γ : F}
    (hγ : γ ≠ 0) {S : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} (hSgsp : IsGSpMatrix r γ S)
    {p : F[X]} (hp0 : p.coeff 0 ≠ 0) {y : Fin r ⊕ Fin r → F}
    (hy : Polynomial.aeval S (gammaDual γ p) *ᵥ y = 0) :
    Polynomial.aeval (sympAdjoint S) p *ᵥ y = 0 := by
  let uStar : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ :=
    ⟨sympAdjoint S, γ⁻¹ • S,
      by rw [Matrix.mul_smul, isGSpMatrix_iff_sympAdjoint_mul.mp hSgsp, smul_smul,
          inv_mul_cancel₀ hγ, one_smul],
      by rw [Matrix.smul_mul, hSgsp.mul_sympAdjoint hγ, smul_smul,
          inv_mul_cancel₀ hγ, one_smul]⟩
  have hS_eq_uStar : S = γ • ((uStar⁻¹ : _) : _root_.Matrix _ _ F) := by
    change S = γ • (γ⁻¹ • S); rw [smul_smul, mul_inv_cancel₀ hγ, one_smul]
  have hraw := aeval_smul_inv_gammaDualRaw γ p uStar
  rw [← hS_eq_uStar] at hraw
  have hraw_y : Polynomial.aeval S (gammaDualRaw γ p) *ᵥ y = 0 := by
    rw [← C_coeff_zero_mul_gammaDual γ hp0, map_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  rw [hraw, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hraw_y
  have h1 : (((uStar⁻¹ : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ) :
        _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) ^ p.natDegree) *ᵥ
      (Polynomial.aeval uStar.1 p *ᵥ y) = 0 :=
    (smul_eq_zero.mp hraw_y).resolve_left (pow_ne_zero _ hγ)
  have h2 := congrArg (fun w ↦ (uStar.1 ^ p.natDegree) *ᵥ w) h1
  rw [Matrix.mulVec_mulVec, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h2
  exact h2

/-- If a matrix `M` over a field `F` is annihilated by `p ^ k` for a monic irreducible `p : F[X]`
and `Fintype.card n = p.natDegree * e`, then `M.charpoly = p ^ e`. -/
theorem charpoly_eq_pow_of_aeval_pow_eq_zero {F : Type*} [Field F] {n : Type*} [Fintype n]
    [DecidableEq n] {p : F[X]} (hmon : p.Monic) (hirr : Irreducible p) {M : _root_.Matrix n n F}
    {k e : ℕ} (hMk : Polynomial.aeval M (p ^ k) = 0)
    (hcard : Fintype.card n = p.natDegree * e) :
    M.charpoly = p ^ e := by
  have hp_pos : 0 < p.natDegree := hirr.natDegree_pos
  have hpow : ∀ q : F[X], q.Monic → (∀ r : F[X], Irreducible r → r ∣ q → r ∣ p ^ k) →
      ∃ m : ℕ, q = p ^ m := by
    intro q
    induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
    | ind d ih =>
      intro hqmon hqfac
      by_cases hd0 : d = 0
      · refine ⟨0, ?_⟩
        rw [pow_zero]
        exact Polynomial.eq_one_of_monic_natDegree_zero hqmon (hd.trans hd0)
      · have hqnu : ¬ IsUnit q := fun hu ↦
          hd0 (hd.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
        obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hqnu hqmon.ne_zero
        have hr_pk : r ∣ p ^ k := hqfac r hr_irr hr_dvd
        have hr_p : r ∣ p := hr_irr.prime.dvd_of_dvd_pow hr_pk
        obtain ⟨u, hu⟩ := hr_p
        have hu_unit : IsUnit u := by
          rcases hirr.isUnit_or_isUnit hu with h1 | h2
          · exact absurd h1 hr_irr.not_isUnit
          · exact h2
        obtain ⟨u', hu'⟩ := hu_unit
        have hp_dvd_r : p ∣ r := ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by
          rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩
        obtain ⟨q', hq'⟩ := hp_dvd_r.trans hr_dvd
        have hq'mon : q'.Monic := hmon.of_mul_monic_left (hq' ▸ hqmon)
        have hq'deg : q'.natDegree < d := by
          have := Polynomial.natDegree_mul hmon.ne_zero hq'mon.ne_zero
          rw [← hq', hd] at this; omega
        obtain ⟨m, hm⟩ := ih q'.natDegree hq'deg q' rfl hq'mon
          (fun s hs hs_dvd ↦ hqfac s hs (hs_dvd.trans ⟨p, by rw [hq', mul_comm]⟩))
        exact ⟨m + 1, by rw [hq', hm, pow_succ']⟩
  obtain ⟨m, hm⟩ := hpow M.charpoly (Matrix.charpoly_monic M)
    (fun r hr hr_dvd ↦ irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero hMk hr hr_dvd)
  have hdeg : m * p.natDegree = p.natDegree * e := by
    have h1 := Matrix.charpoly_natDegree_eq_dim M
    rw [hm, Polynomial.natDegree_pow, hcard] at h1
    exact h1
  have hm_eq : m = e := by
    rw [mul_comm] at hdeg
    exact Nat.eq_of_mul_eq_mul_left hp_pos hdeg
  rw [hm, hm_eq]

/-- If `p ∈ F[X]` vanishes at `α ∈ K` and `N ∈ M_e(K)` is nilpotent, then `aeval (α • 1 + N) p`
is nilpotent (in `M_e(K)`). -/
theorem isNilpotent_aeval_smul_add_of_isNilpotent {F K : Type*} [CommRing F] [CommRing K]
    [Algebra F K] {e : Type*} [Fintype e] [DecidableEq e] {p : F[X]} {α : K}
    (hα : Polynomial.aeval α p = 0) {N : _root_.Matrix e e K} (hN : IsNilpotent N) :
    IsNilpotent (Polynomial.aeval (α • (1 : _root_.Matrix e e K) + N) p) := by
  let pK : K[X] := p.map (algebraMap F K)
  have hpK0 : (pK.comp (X + Polynomial.C α)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [← Polynomial.eval₂_eq_eval_map]
    exact hα
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hpK0
  have haeval_eq : Polynomial.aeval (α • (1 : _root_.Matrix e e K) + N) p =
      N * Polynomial.aeval N q := by
    have h1 : Polynomial.aeval (α • (1 : _root_.Matrix e e K) + N) p =
        Polynomial.aeval (α • (1 : _root_.Matrix e e K) + N) pK := by
      rw [Polynomial.aeval_map_algebraMap]
    have h2 : Polynomial.aeval N (X + Polynomial.C α) = α • (1 : _root_.Matrix e e K) + N := by
      simp [Algebra.algebraMap_eq_smul_one, add_comm]
    rw [h1, ← h2, ← Polynomial.aeval_comp, hq, map_mul, Polynomial.aeval_X]
  rw [haeval_eq]
  exact (commute_aeval_right (Commute.refl N) q).isNilpotent_mul_right hN

/-- Any `F`-algebra automorphism preserves the field trace `Algebra.trace F K`. -/
theorem trace_algEquiv_apply {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (x : K) :
    Algebra.trace F K (σ x) = Algebra.trace F K x := by
  have hconj : σ.toLinearEquiv.conj (Algebra.lmul F K x) = Algebra.lmul F K (σ x) := by
    ext y
    simp [LinearEquiv.conj_apply, map_mul]
  rw [Algebra.trace_apply, Algebra.trace_apply, ← hconj, LinearMap.trace_conj']

/-- Every `F`-linear functional on a finite separable extension `K/F` is represented uniquely by
`y ↦ Algebra.trace F K (a * y)`. -/
theorem existsUnique_trace_mul_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (φ : K →ₗ[F] F) :
    ∃! a : K, ∀ y : K, Algebra.trace F K (a * y) = φ y := by
  let toDual : K →ₗ[F] Module.Dual F K :=
    { toFun := fun a ↦ (Algebra.trace F K).comp (Algebra.lmul F K a)
      map_add' := fun a b ↦ by ext y; simp
      map_smul' := fun c a ↦ by ext y; simp }
  have hinj : Function.Injective toDual := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : ∀ y : K, Algebra.traceForm F K a y = 0 := fun y ↦ by
      have := LinearMap.congr_fun ha y
      simpa [toDual, Algebra.traceForm_apply] using this
    have hmem : a ∈ LinearMap.ker (Algebra.traceForm F K) :=
      LinearMap.mem_ker.mpr (LinearMap.ext h0)
    rw [(traceForm_nondegenerate F K).ker_eq_bot] at hmem
    exact hmem
  have hsurj : Function.Surjective toDual := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm]
    exact hinj
  obtain ⟨a, ha⟩ := hsurj φ
  refine ⟨a, fun y ↦ LinearMap.congr_fun ha y, fun b hb ↦ hinj ?_⟩
  ext y
  exact (hb y).trans (LinearMap.congr_fun ha y).symm

/-- Trace-dual basis of a finite separable extension `K/F`: for any basis `b : Basis ι F K`,
there exists a basis `bDual : Basis ι F K` with `Algebra.trace F K (b i * bDual j) = δ_{ij}`. -/
theorem exists_traceDualBasis {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι F K) :
    ∃ bDual : Module.Basis ι F K,
      ∀ i j : ι, Algebra.trace F K (b i * bDual j) = if i = j then 1 else 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  choose v hv _ using fun j : ι ↦ existsUnique_trace_mul_eq (K := K) (b.coord j)
  have hv_pair : ∀ i j : ι, Algebra.trace F K (b i * v j) = if i = j then 1 else 0 := by
    intro i j
    rw [mul_comm, hv j (b i)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Module.Basis.coord_apply, Module.Basis.repr_self]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun x ↦ Algebra.trace F K (b j * x)) hc
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hv_pair] at h0
    rw [Finset.sum_eq_single j] at h0
    · simpa using h0
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hcard : Fintype.card ι = Module.finrank F K := by rw [Module.finrank_eq_card_basis b]
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard.symm ▸ Module.finrank_pos)
  let bDual : Module.Basis ι F K := basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨bDual, fun i j ↦ ?_⟩
  simpa [bDual] using hv_pair i j

/-- **Finite-field involution characterization**: if $K/F$ is a finite extension of a finite field
$F$ with $(2 : F) \ne 0$, and $\sigma \in \mathrm{Aut}_F(K)$ is a non-trivial involution
($\sigma^2 = \mathrm{id}$, $\sigma \ne \mathrm{id}$), then:
1. there exists $\eta \in K^\times$ with $\sigma(\eta) = -\eta$;
2. $[K : F] = 2 c$ is even with $c \ge 1$;
3. setting $Q = |F|^c$, $|K| = Q^2$ and $\sigma(x) = x^Q$ for all $x \in K$. -/
theorem exists_involution_eq_pow_of_ne_id {F K : Type*} [Field F] [Fintype F] [Field K]
    [Fintype K] [Algebra F K] (h2 : (2 : F) ≠ 0) (σ : K ≃ₐ[F] K)
    (hinvol : Function.Involutive σ) (hne : σ ≠ AlgEquiv.refl) :
    ∃ (c : ℕ) (η : K), 1 ≤ c ∧ Module.finrank F K = 2 * c ∧ η ≠ 0 ∧ σ η = -η ∧
      Fintype.card K = (Fintype.card F ^ c) ^ 2 ∧
      ∀ x : K, σ x = x ^ (Fintype.card F ^ c) := by
  classical
  have h2K : (2 : K) ≠ 0 := fun h ↦
    h2 ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h))
  have hex_z : ∃ z : K, σ z ≠ z := by
    by_contra h
    push Not at h
    exact hne (AlgEquiv.ext h)
  obtain ⟨z, hz⟩ := hex_z
  let η : K := z - σ z
  have hη_ne : η ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hση : σ η = -η := by
    dsimp only [η]
    rw [map_sub, hinvol z]; ring
  let K₀ : IntermediateField F K :=
    { carrier := {x : K | σ x = x}
      mul_mem' := fun {a b} ha hb ↦ by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      add_mem' := fun {a b} ha hb ↦ by change σ (a + b) = a + b; rw [map_add, ha, hb]
      algebraMap_mem' := fun r ↦ by change σ (algebraMap F K r) = _; exact σ.commutes r
      inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  let e : K ≃ₗ[F] K₀ × K₀ :=
    { toFun := fun x ↦
        (⟨(2 : K)⁻¹ * (x + σ x), by
            change σ ((2 : K)⁻¹ * (x + σ x)) = _
            rw [map_mul, map_inv₀, map_ofNat, map_add, hinvol x, add_comm]⟩,
         ⟨(2 * η)⁻¹ * (x - σ x), by
            change σ ((2 * η)⁻¹ * (x - σ x)) = _
            rw [map_mul, map_inv₀, map_mul, map_ofNat, hση, map_sub, hinvol x]
            field_simp [h2K, hη_ne]; ring⟩)
      invFun := fun ⟨a, b⟩ ↦ a.1 + b.1 * η
      left_inv := fun x ↦ by
        dsimp only
        field_simp [h2K, hη_ne]; ring
      right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> dsimp only
        · rw [map_add, map_mul, ha, hb, hση]
          field_simp [h2K]; ring
        · rw [map_add, map_mul, ha, hb, hση]
          field_simp [h2K, hη_ne]; ring
      map_add' := fun x y ↦ by
        apply Prod.ext <;> apply Subtype.ext
        · change (2 : K)⁻¹ * ((x + y) + σ (x + y)) =
            (2 : K)⁻¹ * (x + σ x) + (2 : K)⁻¹ * (y + σ y)
          rw [map_add]; ring
        · change (2 * η)⁻¹ * ((x + y) - σ (x + y)) =
            (2 * η)⁻¹ * (x - σ x) + (2 * η)⁻¹ * (y - σ y)
          rw [map_add]; ring
      map_smul' := fun r x ↦ by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, IntermediateField.coe_smul]
        · rw [Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes]; ring
        · rw [Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes]; ring }
  let c : ℕ := Module.finrank F K₀
  have hc_pos : 1 ≤ c := Module.finrank_pos (R := F) (M := K₀)
  have hdim : Module.finrank F K = 2 * c := by
    have h1 := LinearEquiv.finrank_eq e
    rw [Module.finrank_prod] at h1
    omega
  have hcard_K₀ : Fintype.card K₀ = Fintype.card F ^ c :=
    Module.card_eq_pow_finrank (K := F) (V := K₀)
  have hcard_K : Fintype.card K = (Fintype.card F ^ c) ^ 2 := by
    have h1 := Fintype.card_congr e.toEquiv
    rw [Fintype.card_prod, hcard_K₀, ← sq] at h1
    exact h1
  set Q : ℕ := Fintype.card F ^ c
  have hpow_K₀ : ∀ a : K₀, (a : K) ^ Q = (a : K) := fun a ↦ by
    have := FiniteField.pow_card a
    rw [hcard_K₀] at this
    exact congrArg Subtype.val this
  have hchar_pow : ∀ x y : K, (x + y) ^ Q = x ^ Q + y ^ Q := by
    let p := ringChar K
    have : CharP K p := ringChar.charP K
    have hp_prime : p.Prime := CharP.char_is_prime K p
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP K₀ p := ⟨fun m ↦ by
      rw [← (algebraMap K₀ K).injective.eq_iff, map_natCast, map_zero,
        CharP.cast_eq_zero_iff K p]⟩
    obtain ⟨n, _, hn⟩ := FiniteField.card K₀ p
    have hQ_eq : Q = p ^ (n : ℕ) := by rw [← hcard_K₀, hn]
    intro x y
    rw [hQ_eq]
    exact add_pow_char_pow x y p (n : ℕ)
  have hpow_sub : ∀ x y : K, (x - y) ^ Q = x ^ Q - y ^ Q := fun x y ↦ by
    have h := hchar_pow (x - y) y
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hroot_mem : ∀ x : K, x ^ Q = x → x ∈ K₀ := by
    intro x hx
    by_contra hxnot
    let P : K[X] := X ^ Q - X
    have hPne : P ≠ 0 := by
      have hQgt : 1 < Q := by
        rw [← hcard_K₀]; exact Fintype.one_lt_card
      intro h0
      have hc1 := congrArg (fun f : K[X] ↦ f.coeff Q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, Polynomial.coeff_zero] at hc1
      simp only [show ¬(1 = Q) by omega, ↓reduceIte, sub_zero] at hc1
      exact one_ne_zero hc1
    have hPdeg : P.natDegree ≤ Q := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le Q
      · exact Polynomial.natDegree_X_le.trans (by rw [← hcard_K₀]; exact Fintype.card_pos)
    let S : Finset K := insert x (Finset.univ.image (fun a : K₀ ↦ (a : K)))
    have hS_sub : S.val ⊆ P.roots := by
      intro y hy
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp only [Finset.mem_val, S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hy
      rcases hy with rfl | ⟨a, rfl⟩
      · simp [P, hx]
      · simp [P, hpow_K₀ a]
    have hS_card : S.card = Q + 1 := by
      have hx_not_img : x ∉ Finset.univ.image (fun a : K₀ ↦ (a : K)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro a ha; exact hxnot (ha ▸ a.2)
      rw [Finset.card_insert_of_notMem hx_not_img,
        Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hcard_K₀]
    have hnd : S.val.Nodup := S.nodup
    have hle : S.card ≤ P.roots.card := by
      simpa using Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hS_sub)
    have hdeg_le := Polynomial.card_roots' P
    omega
  refine ⟨c, η, hc_pos, hdim, hη_ne, hση, hcard_K, fun x ↦ ?_⟩
  by_cases hx : x ∈ K₀
  · exact ((hx : σ x = x).trans (hpow_K₀ ⟨x, hx⟩).symm)
  · have htr : x + σ x ∈ K₀ := by
      change σ (x + σ x) = x + σ x; rw [map_add, hinvol x, add_comm]
    have hnm : x * σ x ∈ K₀ := by
      change σ (x * σ x) = x * σ x; rw [map_mul, hinvol x, mul_comm]
    have hquad0 : x ^ 2 - (x + σ x) * x + x * σ x = 0 := by ring
    have hquadQ := congrArg (· ^ Q) hquad0
    rw [zero_pow (by rw [← hcard_K₀]; exact Fintype.card_ne_zero), hchar_pow, hpow_sub,
      ← pow_mul, mul_comm 2 Q, pow_mul, mul_pow, hpow_K₀ ⟨x + σ x, htr⟩,
      hpow_K₀ ⟨x * σ x, hnm⟩] at hquadQ
    have hfac : (x ^ Q - x) * (x ^ Q - σ x) = 0 := by linear_combination hquadQ
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (hroot_mem x (sub_eq_zero.mp h1)) hx
    · exact (sub_eq_zero.mp h2).symm

end PrimaryHelpers

/-! ### 2. Type 3a Primary Bound: $P = (X - \lambda)^{2m}$ with $\lambda^2 = \gamma$ -/

section Type3a

/-- **Type 3a primary bound**: for $P = (X - \lambda)^{2m}$ with $\lambda^2 = \gamma$
($\lambda \ne 0$) over a finite field $F$ with $(2 : F) \ne 0$,
$$(|F| - 1)^m \cdot \#\{A \in \mathrm{GSp}(2m, F)^\gamma \mid \chi_A = (X - \lambda)^{2m}\}
  \le \#\mathrm{Sp}(2m, F).$$ -/
theorem card_isGSpMatrix_charpoly_linear_pow_le {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (m : ℕ) {γ lam : F} (hlam : lam ^ 2 = γ) (hlam0 : lam ≠ 0) :
    (Fintype.card F - 1) ^ m *
        Nat.card {A : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F //
          IsGSpMatrix m γ A ∧ A.charpoly = (X - Polynomial.C lam) ^ (2 * m)} ≤
      Nat.card (symplecticGroup (Fin m) F) := by
  classical
  let φ : {A : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F //
        IsGSpMatrix m γ A ∧ A.charpoly = (X - Polynomial.C lam) ^ (2 * m)} →
      {U : symplecticGroup (Fin m) F //
        IsNilpotent ((U.1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) - 1)} :=
    fun ⟨A, hAgsp, hAchar⟩ ↦
      have hU_mem : lam⁻¹ • A ∈ symplecticGroup (Fin m) F := by
        rw [SymplecticGroup.mem_iff', Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, ← sq, inv_pow, hAgsp, smul_smul, hlam, inv_mul_cancel₀ (by
            rw [← hlam]; exact pow_ne_zero 2 hlam0), one_smul]
      have hU_nil : IsNilpotent (lam⁻¹ • A - 1) := by
        have hCH : (A - lam • (1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F)) ^ (2 * m) =
            0 := by
          have := Matrix.aeval_self_charpoly A
          rw [hAchar, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one] at this
          exact this
        refine ⟨2 * m, ?_⟩
        have hsub : lam⁻¹ • A - (1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) =
            lam⁻¹ • (A - lam • 1) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
        rw [hsub, smul_pow, hCH, smul_zero]
      ⟨⟨lam⁻¹ • A, hU_mem⟩, hU_nil⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨A₁, _, _⟩ ⟨A₂, _, _⟩ hEq
    have h1 : lam⁻¹ • A₁ = lam⁻¹ • A₂ := congrArg (fun x ↦ x.1.1) hEq
    have h2' := congrArg (lam • ·) h1
    simp only [smul_smul, mul_inv_cancel₀ hlam0, one_smul] at h2'
    exact Subtype.ext h2'
  have hle : Nat.card {A : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F //
        IsGSpMatrix m γ A ∧ A.charpoly = (X - Polynomial.C lam) ^ (2 * m)} ≤
      Nat.card {U : symplecticGroup (Fin m) F //
        IsNilpotent ((U.1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) - 1)} :=
    Nat.card_le_card_of_injective φ hφ_inj
  exact (Nat.mul_le_mul_left _ hle).trans
    (card_sub_one_pow_mul_natCard_symplectic_unipotent_le h2 m)

end Type3a

/-! ### 3. Type 3b Primary Bound: $P = (X^2 - \gamma)^f$ with $X^2 - \gamma$ Irreducible -/

section Type3b

/-- `gammaDual γ (X ^ 2 - C γ) = X ^ 2 - C γ` for `γ ≠ 0`. -/
theorem gammaDual_X_sq_sub_C {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) :
    gammaDual γ (X ^ 2 - Polynomial.C γ) = X ^ 2 - Polynomial.C γ := by
  set p : F[X] := X ^ 2 - Polynomial.C γ
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C γ
  have hp0 : p.coeff 0 = -γ := by simp [p]
  have hp1 : p.coeff 1 = 0 := by simp [p, Polynomial.coeff_X_pow]
  have hp2 : p.coeff 2 = 1 := by simp [p, Polynomial.coeff_X_pow]
  ext k
  rw [gammaDual_coeff, hp_deg]
  match k with
  | 0 =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hp0, hp2]
    field_simp [hγ]
  | 1 =>
    simp only [show 1 ≤ 2 by omega, ↓reduceIte, show 2 - 1 = 1 by omega, hp1, mul_zero, zero_mul]
  | 2 =>
    simp only [le_refl, ↓reduceIte, Nat.sub_self, hp0, hp2]
    field_simp [hγ]
  | k + 3 =>
    have hgt : ¬(k + 3 ≤ 2) := by omega
    simp only [hgt, ↓reduceIte, p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    simp [show ¬(k + 3 = 2) by omega]

/-- Given `S ∈ GSp(2f, F)^γ` with `S ^ 2 = γ • 1` where `p = X ^ 2 - C γ` is irreducible over `F`
(`(2 : F) ≠ 0`, `γ ≠ 0`), `f = 2 * m` is even and there exists an `F`-linear equivalence
`φW : (Fin m ⊕ Fin m → AdjoinRoot p) ≃ₗ[F] (Fin f ⊕ Fin f → F)` intertwining scalar
multiplication by `AdjoinRoot.root p` with `S *ᵥ ·` and pulling `stdSympForm f F` back to
`π₀ ∘ stdSympForm m (AdjoinRoot p)`. -/
private theorem exists_quad_isometry {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {γ : F} (hγ : γ ≠ 0)
    [Fact (Irreducible (X ^ 2 - Polynomial.C γ))]
    (π₀ : AdjoinRoot (X ^ 2 - Polynomial.C γ) →ₗ[F] F)
    (hπ₀_alg : ∀ a : F, π₀ (algebraMap F (AdjoinRoot (X ^ 2 - Polynomial.C γ)) a) = a)
    (hπ₀_α : ∀ b : F,
      π₀ (algebraMap F (AdjoinRoot (X ^ 2 - Polynomial.C γ)) b *
        AdjoinRoot.root (X ^ 2 - Polynomial.C γ)) = 0)
    (bK : Module.Basis (Fin 2) F (AdjoinRoot (X ^ 2 - Polynomial.C γ)))
    (hbK0 : bK 0 = 1) (hbK1 : bK 1 = AdjoinRoot.root (X ^ 2 - Polynomial.C γ))
    {f : ℕ} {S : _root_.Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) F}
    (hSgsp : IsGSpMatrix f γ S) (hSp : Polynomial.aeval S (X ^ 2 - Polynomial.C γ) = 0) :
    ∃ (m : ℕ), f = 2 * m ∧
      ∃ φW : (Fin m ⊕ Fin m → AdjoinRoot (X ^ 2 - Polynomial.C γ)) ≃ₗ[F] (Fin f ⊕ Fin f → F),
        (∀ w, φW (AdjoinRoot.root (X ^ 2 - Polynomial.C γ) • w) = S *ᵥ φW w) ∧
        (∀ x y, stdSympForm f F (φW x) (φW y) =
          π₀ (stdSympForm m (AdjoinRoot (X ^ 2 - Polynomial.C γ)) x y)) := by
  classical
  set p : F[X] := X ^ 2 - Polynomial.C γ
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  have hα_p : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p
  have hα_sq : α ^ 2 = algebraMap F K γ := by
    have h := hα_p
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact sub_eq_zero.mp h
  have hS2 : S * S = γ • 1 := by
    have h := hSp
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h
    rw [sq] at h
    exact sub_eq_zero.mp h
  have hSstar : sympAdjoint S = S := by
    calc sympAdjoint S = sympAdjoint S * (1 : _root_.Matrix _ _ F) := (Matrix.mul_one _).symm
      _ = sympAdjoint S * (S * (γ⁻¹ • S)) := by
          rw [Matrix.mul_smul, hS2, smul_smul, inv_mul_cancel₀ hγ, one_smul]
      _ = (sympAdjoint S * S) * (γ⁻¹ • S) := (Matrix.mul_assoc _ _ _).symm
      _ = (γ • 1) * (γ⁻¹ • S) := by rw [isGSpMatrix_iff_sympAdjoint_mul.mp hSgsp]
      _ = S := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hγ, one_smul]
  let V := Fin f ⊕ Fin f → F
  let fS : V →ₗ[F] V := Matrix.toLin' S
  have hfS_p : Polynomial.aeval fS p = 0 := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    have hto : LinearMap.toMatrixAlgEquiv' fS = S := LinearMap.toMatrix'_toLin' S
    rw [← Polynomial.aeval_algHom_apply, map_zero, hto]
    exact hSp
  let actK : K →ₐ[F] Module.End F V := adjoinRootLiftAlgHom p fS hfS_p
  let : Module K V := Module.compHom V actK.toRingHom
  let : IsScalarTower F K V := IsScalarTower.of_algebraMap_smul fun c x ↦ by
    change actK (algebraMap F K c) x = c • x; rw [actK.commutes]; rfl
  have hα_smul : ∀ x : V, α • x = S *ᵥ x := fun x ↦ by
    change actK α x = S *ᵥ x; rw [adjoinRootLiftAlgHom_root]; rfl
  have hωSx : ∀ x : V, stdSympForm f F (S *ᵥ x) x = 0 := fun x ↦ by
    have h1 : stdSympForm f F (S *ᵥ x) x = -stdSympForm f F (S *ᵥ x) x := by
      calc stdSympForm f F (S *ᵥ x) x = stdSympForm f F x (S *ᵥ x) := by
            rw [stdSympForm_mulVec_left, hSstar]
        _ = -stdSympForm f F (S *ᵥ x) x := stdSympForm_skew _ _
    have h2x : (2 : F) * stdSympForm f F (S *ᵥ x) x = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2x).resolve_left h2
  let β_fn : V → V → K := fun x y ↦
    algebraMap F K (stdSympForm f F x y) +
      algebraMap F K (γ⁻¹ * stdSympForm f F (S *ᵥ x) y) * α
  have hβ_smul_l : ∀ (c : K) (x y : V), β_fn (c • x) y = c * β_fn x y := by
    intro c x y
    have hdecomp : c = algebraMap F K (bK.repr c 0) + algebraMap F K (bK.repr c 1) * α := by
      conv_lhs => rw [← bK.sum_repr c]
      rw [Fin.sum_univ_two, hbK0, hbK1, Algebra.smul_def, Algebra.smul_def, mul_one]
    have hα_l : β_fn (α • x) y = α * β_fn x y := by
      dsimp only [β_fn]
      rw [hα_smul, Matrix.mulVec_mulVec, hS2, Matrix.smul_mulVec, Matrix.one_mulVec,
        map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul,
        mul_add, mul_left_comm α _ α, ← sq, hα_sq, ← map_mul, mul_comm (γ⁻¹ * _), ← mul_assoc,
        mul_inv_cancel₀ hγ, one_mul]
      ring
    rw [hdecomp, add_smul, mul_smul, add_mul, mul_assoc, ← hα_l]
    dsimp only [β_fn]
    rw [algebraMap_smul K (bK.repr c 0), algebraMap_smul K (bK.repr c 1),
      Matrix.mulVec_add S, Matrix.mulVec_smul S, Matrix.mulVec_smul S]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, map_mul, mul_add]
    ring
  have hβ_smul_r : ∀ (c : K) (x y : V), β_fn x (c • y) = c * β_fn x y := by
    intro c x y
    have hdecomp : c = algebraMap F K (bK.repr c 0) + algebraMap F K (bK.repr c 1) * α := by
      conv_lhs => rw [← bK.sum_repr c]
      rw [Fin.sum_univ_two, hbK0, hbK1, Algebra.smul_def, Algebra.smul_def, mul_one]
    have hα_r : β_fn x (α • y) = α * β_fn x y := by
      dsimp only [β_fn]
      rw [hα_smul, ← hSstar, ← stdSympForm_mulVec_left, ← stdSympForm_mulVec_left, hSstar,
        Matrix.mulVec_mulVec, hS2, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul,
        LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul,
        mul_add, mul_left_comm α _ α, ← sq, hα_sq, ← map_mul, mul_comm (γ⁻¹ * _), ← mul_assoc,
        mul_inv_cancel₀ hγ, one_mul]
      ring
    rw [hdecomp, add_smul, mul_smul, add_mul, mul_assoc, ← hα_r]
    dsimp only [β_fn]
    rw [algebraMap_smul K (bK.repr c 0), algebraMap_smul K (bK.repr c 1)]
    simp only [map_add, map_smul, smul_eq_mul, map_mul, mul_add]
    ring
  let β : V →ₗ[K] V →ₗ[K] K :=
    { toFun := fun x ↦
        { toFun := fun y ↦ β_fn x y
          map_add' := fun y₁ y₂ ↦ by
            dsimp only [β_fn]; simp only [map_add, mul_add, add_mul]; ring
          map_smul' := fun c y ↦ hβ_smul_r c x y }
      map_add' := fun x₁ x₂ ↦ by
        refine LinearMap.ext fun y ↦ ?_
        change β_fn (x₁ + x₂) y = β_fn x₁ y + β_fn x₂ y
        dsimp only [β_fn]
        rw [Matrix.mulVec_add S x₁ x₂]
        simp only [map_add, LinearMap.add_apply, mul_add, add_mul]
        ring
      map_smul' := fun c x ↦ by refine LinearMap.ext fun y ↦ hβ_smul_l c x y }
  have halt : ∀ x : V, β x x = 0 := fun x ↦ by
    change β_fn x x = 0
    dsimp only [β_fn]
    rw [stdSympForm_self, hωSx, mul_zero, map_zero, zero_mul, add_zero]
  have hπ₀_β : ∀ x y : V, π₀ (β x y) = stdSympForm f F x y := fun x y ↦ by
    change π₀ (β_fn x y) = stdSympForm f F x y
    dsimp only [β_fn]
    rw [map_add, hπ₀_alg, hπ₀_α, add_zero]
  have hnd : ∀ x : V, (∀ y : V, β x y = 0) → x = 0 := fun x hx ↦ by
    apply stdSympForm_nondegenerate
    intro y
    rw [← hπ₀_β x y, hx y, map_zero]
  have : FiniteDimensional F K := Module.Finite.of_basis bK
  have : FiniteDimensional K V := Module.Finite.of_restrictScalars_finite F K V
  obtain ⟨m, bV, hdimK, hbV⟩ := exists_symplectic_basis_of_alternating β halt hnd
  have hf_eq : f = 2 * m := by
    have hmul := Module.finrank_mul_finrank F K V
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin, hdimK,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hmul
    omega
  let φK : (Fin m ⊕ Fin m → K) ≃ₗ[K] V := bV.equivFun.symm
  have hφ_β : ∀ x y : Fin m ⊕ Fin m → K, β (φK x) (φK y) = stdSympForm m K x y := fun x y ↦ by
    have hrepr : ∀ z : Fin m ⊕ Fin m → K, φK z = ∑ i, z i • bV i := fun z ↦ by
      simp [φK, Module.Basis.equivFun_symm_apply]
    rw [hrepr x, hrepr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbV]
    simp only [stdSympForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨m, hf_eq, φK.restrictScalars F, fun w ↦ ?_, fun x y ↦ ?_⟩
  · change φK (α • w) = S *ᵥ φK w
    rw [map_smul, hα_smul]
  · rw [← hπ₀_β, ← hφ_β]
    rfl

/-- **Type 3b primary bound**: if $X^2 - \gamma \in F[X]$ is irreducible over a finite field $F$
with $(2 : F) \ne 0$ and $\gamma \ne 0$, then for every $f \in \mathbb{N}$,
$$(|F| - 1)^f \cdot \#\{A \in \mathrm{GSp}(2f, F)^\gamma \mid \chi_A = (X^2 - \gamma)^f\}
  \le \#\mathrm{Sp}(2f, F).$$
In particular, the fiber is empty whenever $f$ is odd. -/
theorem card_isGSpMatrix_charpoly_quad_pow_le {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {γ : F} (hγ : γ ≠ 0) (hirr : Irreducible (X ^ 2 - Polynomial.C γ))
    (f : ℕ) :
    (Fintype.card F - 1) ^ f *
        Nat.card {A : _root_.Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) F //
          IsGSpMatrix f γ A ∧ A.charpoly = (X ^ 2 - Polynomial.C γ) ^ f} ≤
      Nat.card (symplecticGroup (Fin f) F) := by
  classical
  set p : F[X] := X ^ 2 - Polynomial.C γ
  have hmon : p.Monic := Polynomial.monic_X_pow_sub_C γ (Nat.succ_ne_zero 1)
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C γ
  have hp0 : p.coeff 0 ≠ 0 := by simp [p, hγ]
  have hself : gammaDual γ p = p := gammaDual_X_sq_sub_C hγ
  have hsep : IsCoprime p (Polynomial.derivative p) :=
    separable_of_monic_irreducible_of_finite hmon hirr
  have : Fact (Irreducible p) := ⟨hirr⟩
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hpb_dim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hp_deg]
  let bK : Module.Basis (Fin 2) F K := pb.basis.reindex (finCongr hpb_dim)
  have : FiniteDimensional F K := pb.finite
  have : Finite K := Module.finite_of_finite F
  have : Fintype K := Fintype.ofFinite K
  have h2K : (2 : K) ≠ 0 := fun h ↦
    h2 ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h))
  have hcard_K : Fintype.card K = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), Module.finrank_eq_card_basis bK,
      Fintype.card_fin]
  have hα_p : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p
  have hα_sq : α ^ 2 = algebraMap F K γ := by
    have h := hα_p
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact sub_eq_zero.mp h
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num)] at hα_sq
    exact hγ ((algebraMap F K).injective (hα_sq.symm.trans (map_zero _).symm))
  have hbK0 : bK 0 = 1 := by
    simp only [bK, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, pb.basis_eq_pow]
    simp
  have hbK1 : bK 1 = α := by
    simp only [bK, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, pb.basis_eq_pow]
    simp [pb, α]
  let π₀ : K →ₗ[F] F := bK.coord 0
  have hπ₀_alg : ∀ a : F, π₀ (algebraMap F K a) = a := fun a ↦ by
    have h : algebraMap F K a = a • bK 0 := by rw [hbK0, Algebra.smul_def, mul_one]
    rw [h, map_smul, smul_eq_mul]
    simp [π₀]
  have hπ₀_α : ∀ b : F, π₀ (algebraMap F K b * α) = 0 := fun b ↦ by
    have h : algebraMap F K b * α = b • bK 1 := by rw [hbK1, Algebra.smul_def]
    rw [h, map_smul, smul_eq_mul]
    simp [π₀]
  have hπ₀_zero : ∀ x : K, π₀ x = 0 → π₀ (α * x) = 0 → x = 0 := by
    intro x h0 h1
    have hdecomp : x = algebraMap F K (bK.repr x 0) + algebraMap F K (bK.repr x 1) * α := by
      conv_lhs => rw [← bK.sum_repr x]
      rw [Fin.sum_univ_two, hbK0, hbK1, Algebra.smul_def, Algebra.smul_def, mul_one]
    have ha : bK.repr x 0 = 0 := h0
    have hb : bK.repr x 1 = 0 := by
      rw [hdecomp, ha, map_zero, zero_add, mul_left_comm, ← sq, hα_sq, ← map_mul, hπ₀_alg] at h1
      exact (mul_eq_zero.mp h1).resolve_right hγ
    rw [hdecomp, ha, hb, map_zero, zero_mul, add_zero]
  -- Split on parity of `f`: odd `f` has empty fiber!
  by_cases heven : Even f
  swap
  · have : IsEmpty {A : _root_.Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) F //
        IsGSpMatrix f γ A ∧ A.charpoly = p ^ f} := by
      refine ⟨fun ⟨A, hAgsp, hAchar⟩ ↦ ?_⟩
      obtain ⟨S, _, hSgsp, hSp, _, _, _, _, _⟩ :=
        semisimple_part_isGSpMatrix_and_unipotent hγ hp0 hself hsep hAgsp
          (by rw [← hAchar]; exact Matrix.aeval_self_charpoly A)
      obtain ⟨m, rfl, _⟩ :=
        exists_quad_isometry h2 hγ π₀ hπ₀_alg hπ₀_α bK hbK0 hbK1 hSgsp hSp
      exact heven ⟨m, by omega⟩
    have : Fintype {A : _root_.Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) F //
        IsGSpMatrix f γ A ∧ A.charpoly = p ^ f} := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card,
      Fintype.card_eq_zero (α := {A : _root_.Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) F //
        IsGSpMatrix f γ A ∧ A.charpoly = p ^ f}), mul_zero]
    exact Nat.zero_le _
  obtain ⟨m, hm⟩ := heven
  have hf_eq : f = 2 * m := by omega
  subst hf_eq
  -- Now `f = 2 * m`. Build the model space `W = Fin m ⊕ Fin m → K` with
  -- `ωW = π₀ ∘ stdSympForm m K`.
  let W := Fin m ⊕ Fin m → K
  let ωW : W →ₗ[F] W →ₗ[F] F :=
    { toFun := fun x ↦ π₀.comp ((stdSympForm m K x).restrictScalars F)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change π₀ (stdSympForm m K (c • x) y) = c * π₀ (stdSympForm m K x y)
        rw [← algebraMap_smul K c x, map_smul, LinearMap.smul_apply, algebraMap_smul K c,
          map_smul, smul_eq_mul] }
  have hωW_alt : ∀ x : W, ωW x x = 0 := fun x ↦ by
    change π₀ (stdSympForm m K x x) = 0
    rw [stdSympForm_self, map_zero]
  have hωW_nd : ∀ x : W, (∀ y : W, ωW x y = 0) → x = 0 := fun x hx ↦ by
    apply stdSympForm_nondegenerate
    intro y
    apply hπ₀_zero
    · exact hx y
    · have h1 := hx (α • y)
      change π₀ (stdSympForm m K x (α • y)) = 0 at h1
      rw [map_smul, smul_eq_mul] at h1
      exact h1
  have : FiniteDimensional F W := Module.Finite.trans K W
  obtain ⟨mW, bW', hdimW, hbW'⟩ := exists_symplectic_basis_of_alternating ωW hωW_alt hωW_nd
  have hmW : mW = 2 * m := by
    have hmul := Module.finrank_mul_finrank F K W
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, hdimW] at hmul
    omega
  subst hmW
  let bW : Module.Basis (Fin (2 * m) ⊕ Fin (2 * m)) F W := bW'
  have hωW_repr : ∀ x y : W,
      stdSympForm (2 * m) F (bW.repr x) (bW.repr y) = ωW x y := by
    intro x y
    conv_rhs => rw [← bW.sum_repr x, ← bW.sum_repr y]
    dsimp only [bW]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbW']
    simp only [stdSympForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let G := symplecticGroup (Fin (2 * m)) F
  let GK := symplecticGroup (Fin m) K
  let UnipK := {U : GK // IsNilpotent ((U.1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) - 1)}
  let X := {A : _root_.Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F //
      IsGSpMatrix (2 * m) γ A ∧ A.charpoly = p ^ (2 * m)}
  let toFMat : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →ₐ[F]
      _root_.Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F :=
    { toFun := fun M ↦ LinearMap.toMatrix bW bW ((Matrix.toLin' M).restrictScalars F)
      map_one' := by
        have h1 : ((Matrix.toLin' (1 : _root_.Matrix (Fin m ⊕ Fin m) _ K)).restrictScalars F) =
            LinearMap.id := LinearMap.ext fun x ↦ Matrix.one_mulVec x
        rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun M₁ M₂ ↦ by
        have h1 : ((Matrix.toLin' (M₁ * M₂)).restrictScalars F) =
            ((Matrix.toLin' M₁).restrictScalars F).comp ((Matrix.toLin' M₂).restrictScalars F) :=
          LinearMap.ext fun x ↦ (Matrix.mulVec_mulVec x M₁ M₂).symm
        rw [h1, LinearMap.toMatrix_comp bW bW bW]
      map_zero' := by
        have h1 : ((Matrix.toLin' (0 : _root_.Matrix (Fin m ⊕ Fin m)
            (Fin m ⊕ Fin m) K)).restrictScalars F) = 0 :=
          LinearMap.ext fun x ↦ Matrix.zero_mulVec x
        rw [h1]
        exact map_zero (LinearMap.toMatrix bW bW)
      map_add' := fun M₁ M₂ ↦ by
        have h1 : ((Matrix.toLin' (M₁ + M₂)).restrictScalars F) =
            (Matrix.toLin' M₁).restrictScalars F + (Matrix.toLin' M₂).restrictScalars F :=
          LinearMap.ext fun x ↦ Matrix.add_mulVec M₁ M₂ x
        rw [h1, map_add]
      commutes' := fun c ↦ by
        have h1 : ((Matrix.toLin' (algebraMap F _ c)).restrictScalars F) =
            c • (LinearMap.id : W →ₗ[F] W) := LinearMap.ext fun x ↦ by
          change (algebraMap F (_root_.Matrix _ _ K) c *ᵥ x) = c • x
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [h1, map_smul, LinearMap.toMatrix_id, Algebra.algebraMap_eq_smul_one] }
  have htoFMat_inj : Function.Injective toFMat := by
    intro M₁ M₂ hEq
    have hlin := (LinearMap.toMatrix bW bW).injective hEq
    ext i j
    have := congrFun (LinearMap.congr_fun hlin (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have htoFMat_gsp : ∀ (M : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (μ : F),
      Mᵀ * _root_.Matrix.J (Fin m) K * M = algebraMap F K μ • _root_.Matrix.J (Fin m) K →
      IsGSpMatrix (2 * m) μ (toFMat M) := by
    intro M μ hM
    have hmul : ∀ x : W, toFMat M *ᵥ bW.repr x = bW.repr (M *ᵥ x) := fun x ↦
      LinearMap.toMatrix_mulVec_repr bW bW ((Matrix.toLin' M).restrictScalars F) x
    have hω_M : ∀ x y : W,
        stdSympForm (2 * m) F (toFMat M *ᵥ bW.repr x) (toFMat M *ᵥ bW.repr y) =
          μ * stdSympForm (2 * m) F (bW.repr x) (bW.repr y) := by
      intro x y
      rw [hmul, hmul, hωW_repr, hωW_repr]
      change π₀ (stdSympForm m K (M *ᵥ x) (M *ᵥ y)) = μ * π₀ (stdSympForm m K x y)
      rw [stdSympForm_gsp hM, ← Algebra.smul_def, map_smul, smul_eq_mul]
    refine isGSpMatrix_of_stdSympForm_single fun i j ↦ ?_
    simpa only [Module.Basis.repr_self] using hω_M (bW i) (bW j)
  let M0 : UnipK → _root_.Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F :=
    fun U ↦ toFMat (α • U.1.1)
  have hM0_gsp : ∀ U : UnipK, IsGSpMatrix (2 * m) γ (M0 U) := fun U ↦ by
    apply htoFMat_gsp
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
      hα_sq, SymplecticGroup.mem_iff'.mp U.1.2]
  have hM0_char : ∀ U : UnipK, (M0 U).charpoly = p ^ (2 * m) := fun U ↦ by
    have hnil_K : IsNilpotent (Polynomial.aeval (α • U.1.1) p) := by
      have hdecomp : α • U.1.1 = α • (1 : _root_.Matrix _ _ K) + α • (U.1.1 - 1) := by
        rw [smul_sub, add_sub_cancel]
      rw [hdecomp]
      apply isNilpotent_aeval_smul_add_of_isNilpotent hα_p
      obtain ⟨k, hk⟩ := U.2
      exact ⟨k, by rw [smul_pow, hk, smul_zero]⟩
    obtain ⟨k, hk⟩ := hnil_K
    have hMk : Polynomial.aeval (M0 U) (p ^ k) = 0 := by
      dsimp only [M0]
      rw [Polynomial.aeval_algHom_apply, map_pow, hk, map_zero]
    exact charpoly_eq_pow_of_aeval_pow_eq_zero hmon hirr hMk
      (by rw [hp_deg, Fintype.card_sum, Fintype.card_fin]; omega)
  let embSp : GK →* G :=
    { toFun := fun C ↦ ⟨toFMat C.1,
        isGSpMatrix_one_iff_mem_symplecticGroup.mp (htoFMat_gsp C.1 1 (by
          rw [map_one, one_smul]; exact SymplecticGroup.mem_iff'.mp C.2))⟩
      map_one' := Subtype.ext (map_one toFMat)
      map_mul' := fun C₁ C₂ ↦ Subtype.ext (map_mul toFMat C₁.1 C₂.1) }
  have hemb_inj : Function.Injective embSp := fun C₁ C₂ hEq ↦
    Subtype.ext (htoFMat_inj (congrArg Subtype.val hEq))
  let H : Subgroup G := embSp.range
  have hH_card : Nat.card H = Nat.card GK :=
    (Nat.card_congr (Equiv.ofInjective embSp hemb_inj)).symm
  let eH : H ≃ GK := (Equiv.ofInjective embSp hemb_inj).symm
  have heH_spec : ∀ h : H, h.1 = embSp (eH h) := fun h ↦
    (congrArg Subtype.val ((Equiv.ofInjective embSp hemb_inj).apply_symm_apply h)).symm
  have heH_inv : ∀ h : H, eH h⁻¹ = (eH h)⁻¹ := fun h ↦ by
    apply hemb_inj; rw [← heH_spec h⁻¹, map_inv, ← heH_spec h]; rfl
  let act : H → UnipK → UnipK := fun h U ↦
    let C := eH h
    ⟨C * U.1 * C⁻¹, by
      have hsub : ((C * U.1 * C⁻¹ : GK).1 : _root_.Matrix _ _ K) - 1 =
          C.1 * (U.1.1 - 1) * (C⁻¹).1 := by
        have hmul : C.1 * (C⁻¹).1 = 1 := congrArg (fun x : GK ↦ x.1) (mul_inv_cancel C)
        change C.1 * U.1.1 * (C⁻¹).1 - 1 = C.1 * (U.1.1 - 1) * (C⁻¹).1
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul]
      rw [hsub]
      let uC : (_root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)ˣ :=
        ⟨C.1, (C⁻¹).1, congrArg (fun x : GK ↦ x.1) (mul_inv_cancel C),
          congrArg (fun x : GK ↦ x.1) (inv_mul_cancel C)⟩
      exact isNilpotent_unit_conj uC U.2⟩
  let ψ : G × UnipK → X := fun ⟨g, U⟩ ↦
    ⟨g.1 * M0 U * (g⁻¹).1,
      by
        have hg : IsGSpMatrix (2 * m) 1 g.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr g.2
        have hgi : IsGSpMatrix (2 * m) 1 (g⁻¹).1 :=
          isGSpMatrix_one_iff_mem_symplecticGroup.mpr (g⁻¹).2
        simpa using (hg.mul (hM0_gsp U)).mul hgi,
      by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
        have h1 : ((g⁻¹).1 : _root_.Matrix _ _ F) * g.1 = 1 :=
          congrArg (fun x : G ↦ x.1) (inv_mul_cancel g)
        rw [h1, Matrix.one_mul, hM0_char U]⟩
  have hinv : ∀ (g : G) (U : UnipK) (h : H), ψ (g * h.1, act h⁻¹ U) = ψ (g, U) := by
    intro g U h
    apply Subtype.ext
    dsimp only [ψ, act, M0]
    rw [heH_inv h, inv_inv]
    set C := eH h
    have hgh : ((g * h.1 : G).1 : _root_.Matrix _ _ F) = g.1 * toFMat C.1 := by
      rw [heH_spec h]; rfl
    have hghi : (((g * h.1)⁻¹ : G).1 : _root_.Matrix _ _ F) = toFMat (C⁻¹).1 * (g⁻¹).1 := by
      rw [_root_.mul_inv_rev, heH_spec h, ← map_inv]; rfl
    have hconj : toFMat C.1 * toFMat (α • (C⁻¹ * U.1 * C).1) * toFMat (C⁻¹).1 =
        toFMat (α • U.1.1) := by
      rw [← map_mul, ← map_mul]
      congr 1
      have h1 : C.1 * (C⁻¹).1 = 1 := congrArg (fun x : GK ↦ x.1) (mul_inv_cancel C)
      change C.1 * (α • ((C⁻¹).1 * U.1.1 * C.1)) * (C⁻¹).1 = α • U.1.1
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc C.1 * ((C⁻¹).1 * U.1.1 * C.1) * (C⁻¹).1
          = (C.1 * (C⁻¹).1) * U.1.1 * (C.1 * (C⁻¹).1) := by simp only [Matrix.mul_assoc]
        _ = U.1.1 := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    rw [hgh, hghi]
    calc g.1 * toFMat C.1 * toFMat (α • (C⁻¹ * U.1 * C).1) * (toFMat (C⁻¹).1 * (g⁻¹).1)
        = g.1 * (toFMat C.1 * toFMat (α • (C⁻¹ * U.1 * C).1) * toFMat (C⁻¹).1) * (g⁻¹).1 := by
          simp only [Matrix.mul_assoc]
      _ = g.1 * toFMat (α • U.1.1) * (g⁻¹).1 := by rw [hconj]
  -- `S0 = toFMat (α • 1)` is the semisimple part of every `M0 U`.
  let S0 := toFMat (α • (1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K))
  have hS0_spec : ∀ U : UnipK,
      Commute (M0 U) S0 ∧ Polynomial.aeval S0 p = 0 ∧ IsNilpotent (M0 U - S0) := by
    intro U
    have hcomm : Commute (M0 U) S0 := by
      change toFMat (α • U.1.1) * toFMat (α • 1) = toFMat (α • 1) * toFMat (α • U.1.1)
      rw [← map_mul, ← map_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    have hS0_p : Polynomial.aeval S0 p = 0 := by
      dsimp only [S0]
      rw [Polynomial.aeval_algHom_apply]
      have h1 : Polynomial.aeval
          (α • (1 : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)) p = 0 := by
        simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, smul_pow, one_pow,
          hα_sq, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, sub_self]
      rw [h1, map_zero]
    have hnil : IsNilpotent (M0 U - S0) := by
      dsimp only [M0, S0]
      rw [← map_sub, ← smul_sub]
      obtain ⟨k, hk⟩ := U.2
      exact ⟨k, by rw [← map_pow, smul_pow, hk, smul_zero, map_zero]⟩
    exact ⟨hcomm, hS0_p, hnil⟩
  have hsymp_of_ωW : ∀ (fk : W →ₗ[K] W),
      (∀ x y : W, ωW (fk x) (fk y) = ωW x y) →
      LinearMap.toMatrix' fk ∈ symplecticGroup (Fin m) K := by
    intro fk hω_fk
    let Cmat : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := LinearMap.toMatrix' fk
    rw [SymplecticGroup.mem_iff']
    have hform : ∀ x y : W, stdSympForm m K (Cmat *ᵥ x) (Cmat *ᵥ y) = stdSympForm m K x y := by
      intro x y
      have hmul : ∀ z : W, Cmat *ᵥ z = fk z := fun z ↦ LinearMap.toMatrix'_mulVec fk z
      rw [hmul, hmul]
      apply sub_eq_zero.mp
      apply hπ₀_zero
      · rw [map_sub]; exact sub_eq_zero.mpr (hω_fk x y)
      · rw [mul_sub, map_sub]
        have h1 : α * stdSympForm m K (fk x) (fk y) = stdSympForm m K (fk (α • x)) (fk y) := by
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have h2 : α * stdSympForm m K x y = stdSympForm m K (α • x) y := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [h1, h2]
        exact sub_eq_zero.mpr (hω_fk (α • x) y)
    ext i j
    have h := hform (Pi.single i 1) (Pi.single j 1)
    simp only [stdSympForm_apply] at h
    have hL : dotProduct (Cmat *ᵥ Pi.single i (1 : K))
        (_root_.Matrix.J (Fin m) K *ᵥ (Cmat *ᵥ Pi.single j 1)) =
        (Cmatᵀ * _root_.Matrix.J (Fin m) K * Cmat) i j := by
      rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hR : dotProduct (Pi.single i (1 : K))
        (_root_.Matrix.J (Fin m) K *ᵥ Pi.single j 1) =
        _root_.Matrix.J (Fin m) K i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    exact hL.symm.trans (h.trans hR)
  have huniq : ∀ {g₁ g₂ : G} {U₁ U₂ : UnipK}, ψ (g₁, U₁) = ψ (g₂, U₂) →
      ∃ h : H, g₂ = g₁ * h.1 ∧ U₂ = act h⁻¹ U₁ := by
    intro g₁ g₂ U₁ U₂ hEq
    have hmat : g₁.1 * M0 U₁ * (g₁⁻¹).1 = g₂.1 * M0 U₂ * (g₂⁻¹).1 := congrArg Subtype.val hEq
    let k : G := g₁⁻¹ * g₂
    have hk_comm : k.1 * M0 U₂ = M0 U₁ * k.1 := by
      have hk1 : (k.1 : _root_.Matrix _ _ F) = (g₁⁻¹).1 * g₂.1 := rfl
      have h1 : (g₁⁻¹).1 * g₁.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₁)
      have h2 : (g₂⁻¹).1 * g₂.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₂)
      calc k.1 * M0 U₂
          = (g₁⁻¹).1 * (g₂.1 * M0 U₂ * (g₂⁻¹).1) * g₂.1 := by
            rw [hk1]
            calc (g₁⁻¹).1 * g₂.1 * M0 U₂
                = (g₁⁻¹).1 * g₂.1 * M0 U₂ * ((g₂⁻¹).1 * g₂.1) := by rw [h2, Matrix.mul_one]
              _ = (g₁⁻¹).1 * (g₂.1 * M0 U₂ * (g₂⁻¹).1) * g₂.1 := by simp only [Matrix.mul_assoc]
        _ = (g₁⁻¹).1 * (g₁.1 * M0 U₁ * (g₁⁻¹).1) * g₂.1 := by rw [hmat]
        _ = M0 U₁ * k.1 := by
            rw [hk1]
            calc (g₁⁻¹).1 * (g₁.1 * M0 U₁ * (g₁⁻¹).1) * g₂.1
                = ((g₁⁻¹).1 * g₁.1) * M0 U₁ * ((g₁⁻¹).1 * g₂.1) := by simp only [Matrix.mul_assoc]
              _ = M0 U₁ * ((g₁⁻¹).1 * g₂.1) := by rw [h1, Matrix.one_mul]
    have hk_S0 : k.1 * S0 = S0 * k.1 := by
      let uk : (_root_.Matrix (Fin (2 * m) ⊕ Fin (2 * m)) _ F)ˣ :=
        ⟨k.1, (k⁻¹).1, congrArg (fun x : G ↦ x.1) (mul_inv_cancel k),
          congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)⟩
      let S' := uk.1 * S0 * (uk⁻¹ : _).1
      have hki : (k⁻¹).1 * k.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)
      have hki' : k.1 * (k⁻¹).1 = 1 := congrArg (fun x : G ↦ x.1) (mul_inv_cancel k)
      have hk_inv : M0 U₂ * (k⁻¹).1 = (k⁻¹).1 * M0 U₁ := by
        calc M0 U₂ * (k⁻¹).1 = ((k⁻¹).1 * k.1) * M0 U₂ * (k⁻¹).1 := by rw [hki, Matrix.one_mul]
          _ = (k⁻¹).1 * (M0 U₁ * k.1) * (k⁻¹).1 := by rw [← hk_comm]; simp only [Matrix.mul_assoc]
          _ = (k⁻¹).1 * M0 U₁ := by simp only [Matrix.mul_assoc, hki', Matrix.mul_one]
      have hcomm1 : Commute (M0 U₁) S' := by
        change M0 U₁ * (k.1 * S0 * (k⁻¹).1) = (k.1 * S0 * (k⁻¹).1) * M0 U₁
        calc M0 U₁ * (k.1 * S0 * (k⁻¹).1)
            = (M0 U₁ * k.1) * S0 * (k⁻¹).1 := by simp only [Matrix.mul_assoc]
          _ = k.1 * (M0 U₂ * S0) * (k⁻¹).1 := by rw [← hk_comm]; simp only [Matrix.mul_assoc]
          _ = k.1 * (S0 * M0 U₂) * (k⁻¹).1 := by rw [(hS0_spec U₂).1.eq]
          _ = k.1 * S0 * (M0 U₂ * (k⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = (k.1 * S0 * (k⁻¹).1) * M0 U₁ := by rw [hk_inv]; simp only [Matrix.mul_assoc]
      obtain ⟨Q, hQ1, hQnil, _⟩ := exists_semisimple_nilpotent_decomp hsep
        (by rw [← hM0_char U₁]; exact Matrix.aeval_self_charpoly (M0 U₁))
      have hS0_eq_Q : S0 = Polynomial.aeval (M0 U₁) Q := by
        have hcomm_SQ : Commute S0 (Polynomial.aeval (M0 U₁) Q) :=
          commute_aeval_right (hS0_spec U₁).1.symm Q
        have hnil_diff : IsNilpotent (S0 - Polynomial.aeval (M0 U₁) Q) := by
          have : S0 - Polynomial.aeval (M0 U₁) Q =
              (M0 U₁ - Polynomial.aeval (M0 U₁) Q) - (M0 U₁ - S0) := by abel
          rw [this]
          have hcomm_MN : Commute (M0 U₁) (Polynomial.aeval (M0 U₁) Q) :=
            commute_aeval_right (Commute.refl _) Q
          exact ((Commute.refl _).sub_right (hS0_spec U₁).1).sub_left
            (hcomm_MN.symm.sub_right hcomm_SQ.symm) |>.isNilpotent_sub hQnil (hS0_spec U₁).2.2
        exact eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep hcomm_SQ
          (hS0_spec U₁).2.1 hQ1 hnil_diff
      have hcomm_SS' : Commute S0 S' := by
        rw [hS0_eq_Q]; exact commute_aeval_left hcomm1 Q
      have hS'_p : Polynomial.aeval S' p = 0 := by
        rw [aeval_unit_conj uk S0 p, (hS0_spec U₁).2.1, Matrix.mul_zero, Matrix.zero_mul]
      have hdiff_S' : IsNilpotent (M0 U₁ - S') := by
        have hsub : M0 U₁ - S' = uk.1 * (M0 U₂ - S0) * (uk⁻¹ : _).1 := by
          change M0 U₁ - k.1 * S0 * (k⁻¹).1 = k.1 * (M0 U₂ - S0) * (k⁻¹).1
          rw [Matrix.mul_sub, Matrix.sub_mul, hk_comm]
          simp only [Matrix.mul_assoc, hki', Matrix.mul_one]
        rw [hsub]
        exact isNilpotent_unit_conj uk (hS0_spec U₂).2.2
      have hSS'_nil : IsNilpotent (S0 - S') := by
        have : S0 - S' = (M0 U₁ - S') - (M0 U₁ - S0) := by abel
        rw [this]
        exact ((Commute.refl _).sub_right (hS0_spec U₁).1).sub_left
          (hcomm1.symm.sub_right hcomm_SS'.symm) |>.isNilpotent_sub hdiff_S' (hS0_spec U₁).2.2
      have hS_eq : S0 = S' :=
        eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep hcomm_SS'
          (hS0_spec U₁).2.1 hS'_p hSS'_nil
      calc k.1 * S0 = (k.1 * S0 * (k⁻¹).1) * k.1 := by
            simp only [Matrix.mul_assoc, hki, Matrix.mul_one]
        _ = S' * k.1 := rfl
        _ = S0 * k.1 := by rw [← hS_eq]
    -- Translate `k` to a `K`-linear map `fk : W →ₗ[K] W` preserving `stdSympForm m K`.
    let fkF : W →ₗ[F] W := (LinearMap.toMatrix bW bW).symm k.1
    have hfk_α : ∀ x : W, fkF (α • x) = α • fkF x := fun x ↦ by
      have hcomp : fkF.comp ((Matrix.toLin' (α • (1 : _root_.Matrix _ _ K))).restrictScalars F) =
          ((Matrix.toLin' (α • (1 : _root_.Matrix _ _ K))).restrictScalars F).comp fkF := by
        apply (LinearMap.toMatrix bW bW).injective
        rw [LinearMap.toMatrix_comp bW bW bW, LinearMap.toMatrix_comp bW bW bW,
          LinearEquiv.apply_symm_apply]
        exact hk_S0
      have h := LinearMap.congr_fun hcomp x
      simpa [Matrix.smul_mulVec] using h
    have hfk_K : ∀ (c : K) (x : W), fkF (c • x) = c • fkF x := fun c x ↦ by
      have hdecomp : c = algebraMap F K (bK.repr c 0) + algebraMap F K (bK.repr c 1) * α := by
        conv_lhs => rw [← bK.sum_repr c]
        rw [Fin.sum_univ_two, hbK0, hbK1, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [hdecomp, add_smul, add_smul, mul_smul, mul_smul, fkF.map_add,
        algebraMap_smul K (bK.repr c 0), algebraMap_smul K (bK.repr c 1),
        fkF.map_smul, fkF.map_smul, hfk_α, algebraMap_smul, algebraMap_smul]
    let fk : W →ₗ[K] W :=
      { toFun := fkF
        map_add' := fkF.map_add
        map_smul' := hfk_K }
    let Cmat : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := LinearMap.toMatrix' fk
    have hCmat_eq : toFMat Cmat = k.1 := by
      have hlin : (Matrix.toLin' Cmat).restrictScalars F = fkF :=
        LinearMap.ext fun x ↦ LinearMap.toMatrix'_mulVec fk x
      change LinearMap.toMatrix bW bW ((Matrix.toLin' Cmat).restrictScalars F) = k.1
      rw [hlin]
      exact (LinearMap.toMatrix bW bW).apply_symm_apply k.1
    have hω_fk : ∀ x y : W, ωW (fk x) (fk y) = ωW x y := fun x y ↦ by
      rw [← hωW_repr, ← hωW_repr]
      have hrepr : ∀ z : W, bW.repr (fk z) = k.1 *ᵥ bW.repr z := fun z ↦ by
        have := LinearMap.toMatrix_mulVec_repr bW bW fkF z
        simpa [fk, fkF] using this.symm
      rw [hrepr x, hrepr y]
      have hk1 : IsGSpMatrix (2 * m) 1 k.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr k.2
      rw [stdSympForm_gsp hk1, one_mul]
    let C : GK := ⟨Cmat, hsymp_of_ωW fk hω_fk⟩
    have hk_emb : embSp C = k := Subtype.ext hCmat_eq
    let hH : H := ⟨k, ⟨C, hk_emb⟩⟩
    have heH_h : eH hH = C := by
      apply hemb_inj; rw [← heH_spec hH]; exact hk_emb.symm
    refine ⟨hH, by dsimp only [hH, k]; rw [mul_inv_cancel_left], ?_⟩
    apply Subtype.ext; apply Subtype.ext
    dsimp only [act]
    rw [heH_inv hH, inv_inv, heH_h]
    have hCU : C.1 * U₂.1.1 = U₁.1.1 * C.1 := by
      have h1 : toFMat (α • (C.1 * U₂.1.1)) = toFMat (α • (U₁.1.1 * C.1)) := by
        have hL : α • (C.1 * U₂.1.1) = C.1 * (α • U₂.1.1) := (Matrix.mul_smul _ _ _).symm
        have hR : α • (U₁.1.1 * C.1) = (α • U₁.1.1) * C.1 := (Matrix.smul_mul _ _ _).symm
        rw [hL, hR, map_mul, map_mul, show toFMat C.1 = k.1 from hCmat_eq]
        exact hk_comm
      have h2 := htoFMat_inj h1
      have h3 := congrArg (α⁻¹ • ·) h2
      simpa [smul_smul, inv_mul_cancel₀ hα_ne] using h3
    have hCi : (C⁻¹).1 * C.1 = 1 := congrArg (fun x : GK ↦ x.1) (inv_mul_cancel C)
    change U₂.1.1 = (C⁻¹).1 * U₁.1.1 * C.1
    calc U₂.1.1 = ((C⁻¹).1 * C.1) * U₂.1.1 := by rw [hCi, Matrix.one_mul]
      _ = (C⁻¹).1 * (C.1 * U₂.1.1) := by rw [Matrix.mul_assoc]
      _ = (C⁻¹).1 * U₁.1.1 * C.1 := by rw [hCU, Matrix.mul_assoc]
  have hsurj : Function.Surjective ψ := by
    intro ⟨A, hAgsp, hAchar⟩
    obtain ⟨S, U, hSgsp, hSp, _, hU_nil, hcomm_SU, hAU, _⟩ :=
      semisimple_part_isGSpMatrix_and_unipotent hγ hp0 hself hsep hAgsp
        (by rw [← hAchar]; exact Matrix.aeval_self_charpoly A)
    obtain ⟨mV, hmV_eq, φW', hφW'_α, hφW'_ω⟩ :=
      exists_quad_isometry h2 hγ π₀ hπ₀_alg hπ₀_α bK hbK0 hbK1 hSgsp hSp
    have hmV : m = mV := by omega
    rcases hmV with rfl
    let V := Fin (2 * m) ⊕ Fin (2 * m) → F
    let φW : W ≃ₗ[F] V := φW'
    have hφW_α : ∀ w : W, φW (α • w) = S *ᵥ φW w := hφW'_α
    have hφW_ω : ∀ x y : W, stdSympForm (2 * m) F (φW x) (φW y) = ωW x y := hφW'_ω
    let P : _root_.Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F :=
      Matrix.of fun i j ↦ φW (bW j) i
    have hP_mulVec : ∀ x : W, P *ᵥ bW.repr x = φW x := fun x ↦ by
      conv_rhs => rw [← bW.sum_repr x]
      rw [map_sum]
      ext i
      rw [Finset.sum_apply]
      simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hP_symp : P ∈ symplecticGroup (Fin (2 * m)) F := by
      have h1 : IsGSpMatrix (2 * m) 1 P := isGSpMatrix_of_stdSympForm_single fun i j ↦ by
        have h := hφW_ω (bW i) (bW j)
        rw [← hωW_repr, ← hP_mulVec (bW i), ← hP_mulVec (bW j)] at h
        simpa only [Module.Basis.repr_self, one_mul] using h
      exact isGSpMatrix_one_iff_mem_symplecticGroup.mp h1
    let gP : G := ⟨P, hP_symp⟩
    -- Pull `U` back to `W` via `φW`: it commutes with `α • ·`, preserves `ωW`, and is unipotent.
    let fUF : W →ₗ[F] W := φW.symm.toLinearMap.comp ((Matrix.toLin' U).comp φW.toLinearMap)
    have hfU_apply : ∀ w : W, φW (fUF w) = U *ᵥ φW w := fun w ↦ by
      change φW (φW.symm (U *ᵥ φW w)) = U *ᵥ φW w
      exact φW.apply_symm_apply _
    have hfU_α : ∀ w : W, fUF (α • w) = α • fUF w := fun w ↦ by
      apply φW.injective
      rw [hfU_apply, hφW_α, hφW_α, hfU_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hcomm_SU.symm.eq]
    have hfU_K : ∀ (c : K) (w : W), fUF (c • w) = c • fUF w := fun c w ↦ by
      have hdecomp : c = algebraMap F K (bK.repr c 0) + algebraMap F K (bK.repr c 1) * α := by
        conv_lhs => rw [← bK.sum_repr c]
        rw [Fin.sum_univ_two, hbK0, hbK1, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [hdecomp, add_smul, add_smul, mul_smul, mul_smul, fUF.map_add,
        algebraMap_smul K (bK.repr c 0), algebraMap_smul K (bK.repr c 1),
        fUF.map_smul, fUF.map_smul, hfU_α, algebraMap_smul, algebraMap_smul]
    let fU : W →ₗ[K] W :=
      { toFun := fUF
        map_add' := fUF.map_add
        map_smul' := hfU_K }
    let UKmat : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := LinearMap.toMatrix' fU
    have hU_gsp1 : IsGSpMatrix (2 * m) 1 U := by
      have hSU : (S * U)ᵀ * _root_.Matrix.J (Fin (2 * m)) F * (S * U) =
          γ • _root_.Matrix.J (Fin (2 * m)) F := by rw [← hAU]; exact hAgsp
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ Sᵀ,
        Matrix.mul_assoc Uᵀ (Sᵀ * _root_.Matrix.J _ F) S, hSgsp, Matrix.mul_smul, Matrix.smul_mul]
        at hSU
      have hcancel := congrArg (γ⁻¹ • ·) hSU
      rw [isGSpMatrix_iff]
      simpa [smul_smul, inv_mul_cancel₀ hγ] using hcancel
    have hω_fU : ∀ x y : W, ωW (fU x) (fU y) = ωW x y := fun x y ↦ by
      rw [← hφW_ω, ← hφW_ω, show φW (fU x) = U *ᵥ φW x from hfU_apply x,
        show φW (fU y) = U *ᵥ φW y from hfU_apply y, stdSympForm_gsp hU_gsp1, one_mul]
    have hUK_symp : UKmat ∈ symplecticGroup (Fin m) K := hsymp_of_ωW fU hω_fU
    have hUK_nil : IsNilpotent (UKmat - 1) := by
      obtain ⟨k, hk⟩ := hU_nil
      refine ⟨k, ?_⟩
      let gU : Module.End K W := fU - 1
      have hsub : UKmat - 1 = LinearMap.toMatrixAlgEquiv' gU := by
        dsimp only [gU]; rw [map_sub, map_one]; rfl
      rw [hsub, ← map_pow]
      have hfpow : gU ^ k = 0 := by
        refine LinearMap.ext fun w ↦ ?_
        apply φW.injective
        have hpow : ∀ t : ℕ, φW ((gU ^ t) w) = (U - 1) ^ t *ᵥ φW w := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp]
            change φW (fUF ((gU ^ t) w) - (gU ^ t) w) = _
            rw [map_sub, hfU_apply, iht, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
              Matrix.one_mulVec]
        rw [hpow k, hk, Matrix.zero_mulVec, LinearMap.zero_apply, map_zero]
      rw [hfpow, map_zero]
    let UK : UnipK := ⟨⟨UKmat, hUK_symp⟩, hUK_nil⟩
    have hAP : A * P = P * M0 UK := by
      have hA_phi : ∀ w : W, A *ᵥ φW w = φW ((α • UKmat) *ᵥ w) := fun w ↦ by
        have hmul : UKmat *ᵥ w = fU w := LinearMap.toMatrix'_mulVec fU w
        rw [Matrix.smul_mulVec, hmul, hφW_α, show φW (fU w) = U *ᵥ φW w from hfU_apply w,
          Matrix.mulVec_mulVec, ← hAU]
      ext i j
      have h1 := congrFun (hA_phi (bW j)) i
      have hL : (A * P) i j = (A *ᵥ φW (bW j)) i := by
        simp [Matrix.mul_apply, P, Matrix.mulVec, dotProduct]
      have hR : (P * M0 UK) i j = (φW ((α • UKmat) *ᵥ bW j)) i := by
        rw [← hP_mulVec]
        have hrepr := LinearMap.toMatrix_mulVec_repr bW bW
          ((Matrix.toLin' (α • UKmat)).restrictScalars F) (bW j)
        change (P * M0 UK) i j =
          (P *ᵥ bW.repr ((Matrix.toLin' (α • UKmat)).restrictScalars F (bW j))) i
        rw [← hrepr]
        simp [M0, toFMat, UK, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
      rw [hL, hR, h1]
    refine ⟨(gP, UK), Subtype.ext ?_⟩
    dsimp only [ψ]
    have hgi : P * ((gP⁻¹).1 : _root_.Matrix _ _ F) = 1 :=
      congrArg (fun x : G ↦ x.1) (mul_inv_cancel gP)
    calc P * M0 UK * (gP⁻¹).1 = (A * P) * (gP⁻¹).1 := by rw [← hAP]
      _ = A * (P * (gP⁻¹).1) := Matrix.mul_assoc _ _ _
      _ = A := by rw [hgi, Matrix.mul_one]
  -- Conclude via `natCard_mul_eq_of_free_orbit_fibers` and
  -- `card_sub_one_pow_mul_natCard_symplectic_unipotent_le`.
  have hcount := natCard_mul_eq_of_free_orbit_fibers H act ψ hsurj hinv huniq
  rw [hH_card] at hcount
  have hGK_pos : 0 < Nat.card GK := Nat.card_pos
  have hunip_le := card_sub_one_pow_mul_natCard_symplectic_unipotent_le h2K m
  rw [hcard_K] at hunip_le
  have hpow_le : (Fintype.card F - 1) ^ (2 * m) ≤ (Fintype.card F ^ 2 - 1) ^ m :=
    sub_one_pow_mul_le_pow_sub_one_pow Fintype.card_pos (by norm_num) m
  have hmul_le : ((Fintype.card F - 1) ^ (2 * m) * Nat.card X) * Nat.card GK ≤
      Nat.card G * Nat.card GK :=
    calc ((Fintype.card F - 1) ^ (2 * m) * Nat.card X) * Nat.card GK
        = (Fintype.card F - 1) ^ (2 * m) * (Nat.card X * Nat.card GK) := mul_assoc _ _ _
      _ = (Fintype.card F - 1) ^ (2 * m) * (Nat.card G * Nat.card UnipK) := by rw [hcount]
      _ = Nat.card G * ((Fintype.card F - 1) ^ (2 * m) * Nat.card UnipK) := by ring
      _ ≤ Nat.card G * ((Fintype.card F ^ 2 - 1) ^ m * Nat.card UnipK) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ ≤ Nat.card G * Nat.card GK := Nat.mul_le_mul_left _ hunip_le
  exact Nat.le_of_mul_le_mul_right hmul_le hGK_pos

end Type3b

end PaperLib.Matrix
