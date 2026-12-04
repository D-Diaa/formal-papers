module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Span

/-!
# Scaled Hermitian Hyperbolic Planes, Characteristic-Free Completion, and Cancellation Failure

This module develops the algebraic and arithmetic theory of binary Hermitian planes `A(a, c, b)`
and scaled Hermitian hyperbolic planes `H(c)` over arbitrary commutative involutive rings
`[CommRing R] [StarRing R]` (following R. Jacobowitz 1962, *Amer. J. Math.* 84, 441--465,
§§2, 4, 8, 9, and G. Shimura 2010, *Arithmetic of Quadratic Forms*, Ch. 5):

1. **Binary Hermitian planes and scaled hyperbolic planes**:
   `binaryHermitianForm a c b` and `hermitianHyperbolicForm c := binaryHermitianForm 0 c 0` on
   `R × R`, the symmetry criterion `(binaryHermitianForm a c b).IsSymm ↔ IsSelfAdjoint a ∧
   IsSelfAdjoint b`, unconditional symmetry of `hermitianHyperbolicForm c` for *every* `c : R`
   (including non-self-adjoint uniformizers), Gram matrices `![![a, c], ![star c, b]]` and
   determinants `a * b - StarAlgebra.starNorm c` on `stdProdBasis R`, complementary isotropic
   coordinate axes, and nondegeneracy when `IsUnit c`.
2. **Scale and norm ideals, diagonal trace values, and unit rescaling**:
   `scaleIdeal B` and `normIdeal B` for sesquilinear forms `B : M →ₗ⋆[R] M →ₗ[R] R`, the identity
   `hermitianHyperbolicForm c x x = StarAlgebra.starTrace (star x.1 * c * x.2)`, exact norm ideal
   `Ideal.span (Set.range fun z : R ↦ StarAlgebra.starTrace (z * c))`, exact scale ideal
   `Ideal.span {c, star c}` (collapsing to `Ideal.span {c}` whenever `c ∣ star c` or
   `Associated (star c) c`), coordinate-swap isometry `H(star c) ≃ H(c)`, and unit rescaling
   isometry `H(u * c) ≃ H(c)` for every `u : Rˣ`.
3. **Characteristic-free isotropic completion and recognition**:
   without dividing by `2` (valid in characteristic `2` and wild dyadic extensions), any symmetric
   sesquilinear module `(M, B)` with an `R`-basis `(b 0, b 1)` satisfying `B (b 0) (b 0) = 0`,
   `B (b 0) (b 1) = c`, and `B (b 1) (b 1) = StarAlgebra.starTrace (β * c)` completes via
   `f = b 1 - star β • b 0` to a hyperbolic basis `(b 0, f)` giving `(M, B) ≃ (R × R, H(c))`,
   together with the full converse characterization.
4. **Universal metabolic identity and failure of rank-one cancellation**:
   for every self-adjoint unit `u : R`, `H(1) ⊥ ⟨u⟩ ≃ ⟨u, -u, u⟩` via the explicit basis
   `((u, 0), 1)`, `((u, -1), 1)`, `((0, 1), -1)` and hence `⟨u⟩ ⊥ H(1) ≃ ⟨u⟩ ⊥ (⟨u⟩ ⊥ ⟨-u⟩)`.
   Whenever `∀ z : R, ¬ IsUnit (StarAlgebra.starTrace z)` — in particular over `GaussianInt`
   (`ℤ[i]`), where `starTrace z = 2 * z.re` and `¬ ((2 : GaussianInt) ∣ 1)` — `⟨1⟩ ⊥ H(1)` is
   isometric to `⟨1⟩ ⊥ (⟨1⟩ ⊥ ⟨-1⟩)` whereas `H(1)` is *not* isometric to `⟨1⟩ ⊥ ⟨-1⟩`.

## Main declarations

* `HermitianLattices.HyperbolicPlanes.finTwoProdEquiv`,
  `HermitianLattices.HyperbolicPlanes.stdProdBasis`,
  `HermitianLattices.HyperbolicPlanes.binaryHermitianForm`,
  `HermitianLattices.HyperbolicPlanes.hermitianHyperbolicForm`,
  `HermitianLattices.HyperbolicPlanes.rankOne`,
  `HermitianLattices.HyperbolicPlanes.diagThree`,
  `HermitianLattices.HyperbolicPlanes.AreIsometric`: binary/ternary forms and isometry relation.
* `HermitianLattices.HyperbolicPlanes.isSymm_binaryHermitianForm_iff`,
  `HermitianLattices.HyperbolicPlanes.isSymm_hermitianHyperbolicForm`,
  `HermitianLattices.HyperbolicPlanes.toMatrix_binaryHermitianForm`,
  `HermitianLattices.HyperbolicPlanes.det_toMatrix_binaryHermitianForm`,
  `HermitianLattices.HyperbolicPlanes.det_toMatrix_hermitianHyperbolicForm`: symmetry, Gram
  matrices, and determinants.
* `HermitianLattices.HyperbolicPlanes.scaleIdeal`,
  `HermitianLattices.HyperbolicPlanes.normIdeal`,
  `HermitianLattices.HyperbolicPlanes.hermitianHyperbolicForm_self`,
  `HermitianLattices.HyperbolicPlanes.normIdeal_hermitianHyperbolicForm`,
  `HermitianLattices.HyperbolicPlanes.scaleIdeal_hermitianHyperbolicForm`,
  `HermitianLattices.HyperbolicPlanes.unitMulEquiv`,
  `HermitianLattices.HyperbolicPlanes.areIsometric_hermitianHyperbolicForm_unit_mul`,
  `HermitianLattices.HyperbolicPlanes.exists_hermitianHyperbolicForm_unit_mul_equiv`: exact trace
  and scale ideals and unit rescaling.
* `HermitianLattices.HyperbolicPlanes.isotropicShearEquiv`,
  `HermitianLattices.HyperbolicPlanes.hyperbolicCompletionBasis`,
  `HermitianLattices.HyperbolicPlanes.exists_hyperbolic_equiv_of_isotropic`,
  `HermitianLattices.HyperbolicPlanes.isotropic_basis_and_norm_mem_of_hyperbolic_equiv`,
  `HermitianLattices.HyperbolicPlanes.areIsometric_hermitianHyperbolicForm_iff`:
  characteristic-free isotropic completion and converse recognition.
* `HermitianLattices.HyperbolicPlanes.metabolicEquiv`,
  `HermitianLattices.HyperbolicPlanes.exists_orthSum_hyperbolic_rankOne_equiv_diagThree`,
  `HermitianLattices.HyperbolicPlanes.areIsometric_orthSum_hyperbolic_rankOne`,
  `HermitianLattices.HyperbolicPlanes.rank_one_cancellation_counterexample_of_trace_nonunit`,
  `HermitianLattices.HyperbolicPlanes.gaussianInt_rank_one_cancellation_counterexample`:
  universal metabolic identity and Jacobowitz §9 rank-one cancellation counterexample.
-/

@[expose] public section

open scoped Matrix

namespace HermitianLattices.HyperbolicPlanes

/-! ### Standard Coordinate Basis, Binary Planes, Scaled Hyperbolic Planes, and Isometries -/

section BinaryAndHyperbolicForms

/-- Canonical `R`-linear equivalence `(Fin 2 → R) ≃ₗ[R] (R × R)` sending `f ↦ (f 0, f 1)`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
def finTwoProdEquiv (R : Type*) [Semiring R] : (Fin 2 → R) ≃ₗ[R] R × R where
  toFun f := (f 0, f 1)
  invFun x := ![x.1, x.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext i
    fin_cases i
    · rfl
    · rfl
  right_inv x := Prod.ext rfl rfl

/-- Forward evaluation of `finTwoProdEquiv`: `finTwoProdEquiv R f = (f 0, f 1)`. -/
@[simp]
theorem finTwoProdEquiv_apply {R : Type*} [Semiring R] (f : Fin 2 → R) :
    finTwoProdEquiv R f = (f 0, f 1) := rfl

/-- Inverse evaluation of `finTwoProdEquiv` at index `0`. -/
@[scoped simp]
theorem finTwoProdEquiv_symm_apply_zero {R : Type*} [Semiring R] (x : R × R) :
    (finTwoProdEquiv R).symm x 0 = x.1 := rfl

/-- Inverse evaluation of `finTwoProdEquiv` at index `1`. -/
@[scoped simp]
theorem finTwoProdEquiv_symm_apply_one {R : Type*} [Semiring R] (x : R × R) :
    (finTwoProdEquiv R).symm x 1 = x.2 := rfl

/-- `finTwoProdEquiv R` sends `Pi.single 0 1` to `(1, 0)`. -/
theorem finTwoProdEquiv_single_zero (R : Type*) [Semiring R] :
    finTwoProdEquiv R (Pi.single 0 1) = (1, 0) := by
  ext
  · simp
  · simp

/-- `finTwoProdEquiv R` sends `Pi.single 1 1` to `(0, 1)`. -/
theorem finTwoProdEquiv_single_one (R : Type*) [Semiring R] :
    finTwoProdEquiv R (Pi.single 1 1) = (0, 1) := by
  ext
  · simp
  · simp

/-- Standard `Fin 2`-indexed `R`-basis `e₀ = (1, 0)`, `e₁ = (0, 1)` of `R × R`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
noncomputable def stdProdBasis (R : Type*) [CommRing R] : Module.Basis (Fin 2) R (R × R) :=
  (Pi.basisFun R (Fin 2)).map (finTwoProdEquiv R)

/-- First standard basis vector `stdProdBasis R 0 = (1, 0)`. -/
@[simp]
theorem stdProdBasis_zero (R : Type*) [CommRing R] : stdProdBasis R 0 = (1, 0) := by
  rw [stdProdBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  exact finTwoProdEquiv_single_zero R

/-- Second standard basis vector `stdProdBasis R 1 = (0, 1)`. -/
@[simp]
theorem stdProdBasis_one (R : Type*) [CommRing R] : stdProdBasis R 1 = (0, 1) := by
  rw [stdProdBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  exact finTwoProdEquiv_single_one R

section StarForms

variable {R : Type*} [CommRing R] [StarRing R]

/-- The *binary sesquilinear plane form* `A(a, c, b)` on `R × R`, sending `(x₁, x₂)` and `(y₁, y₂)`
to `star x₁ * a * y₁ + star x₁ * c * y₂ + star x₂ * star c * y₁ + star x₂ * b * y₂`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
def binaryHermitianForm (a c b : R) : (R × R) →ₗ⋆[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦
      star x.1 * a * y.1 + star x.1 * c * y.2 + star x.2 * star c * y.1 + star x.2 * b * y.2)
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, star_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring)

/-- Pointwise evaluation formula for `binaryHermitianForm`. -/
@[simp]
theorem binaryHermitianForm_apply (a c b : R) (x y : R × R) :
    binaryHermitianForm a c b x y =
      star x.1 * a * y.1 + star x.1 * c * y.2 + star x.2 * star c * y.1 + star x.2 * b * y.2 := rfl

/-- The *scaled Hermitian hyperbolic plane* `H(c) := A(0, c, 0)` on `R × R`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
def hermitianHyperbolicForm (c : R) : (R × R) →ₗ⋆[R] (R × R) →ₗ[R] R :=
  binaryHermitianForm 0 c 0

/-- `hermitianHyperbolicForm c` agrees with `binaryHermitianForm 0 c 0`. -/
theorem hermitianHyperbolicForm_eq_binaryHermitianForm (c : R) :
    hermitianHyperbolicForm c = binaryHermitianForm 0 c 0 :=
  LinearMap.ext₂ fun _ _ ↦ rfl

/-- Pointwise evaluation formula for `hermitianHyperbolicForm`:
`hermitianHyperbolicForm c x y = star x.1 * c * y.2 + star x.2 * star c * y.1`. -/
@[simp]
theorem hermitianHyperbolicForm_apply (c : R) (x y : R × R) :
    hermitianHyperbolicForm c x y = star x.1 * c * y.2 + star x.2 * star c * y.1 := by
  simp only [hermitianHyperbolicForm, binaryHermitianForm_apply]
  ring

/-- The *rank-one sesquilinear form* `⟨a⟩` on `R`, sending `x, y ↦ star x * a * y`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
def rankOne (a : R) : R →ₗ⋆[R] R →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦ star x * a * y)
    (fun x₁ x₂ y ↦ by
      simp only [star_add]
      ring)
    (fun r x y ↦ by
      simp only [smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun x y₁ y₂ ↦ by ring)
    (fun r x y ↦ by
      simp only [smul_eq_mul, RingHom.id_apply]
      ring)

/-- Pointwise evaluation formula for `rankOne`: `rankOne a x y = star x * a * y`. -/
@[simp]
theorem rankOne_apply (a x y : R) : rankOne a x y = star x * a * y := rfl

/-- Diagonal evaluation of `rankOne`: `rankOne a x x = StarAlgebra.starNorm x * a`. -/
theorem rankOne_self (a x : R) : rankOne a x x = StarAlgebra.starNorm x * a := by
  simp only [rankOne_apply, StarAlgebra.starNorm_apply]
  ring

/-- `rankOne a` is Hermitian (`IsSymm`) if and only if `a` is self-adjoint. -/
@[scoped simp]
theorem isSymm_rankOne_iff (a : R) : (rankOne a).IsSymm ↔ IsSelfAdjoint a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa [isSelfAdjoint_iff, starRingEnd_apply] using h.eq 1 1
  · simp only [rankOne_apply, starRingEnd_apply, star_mul, star_star, ha.star_eq]
    ring

/-- If `a` is self-adjoint, then `rankOne a` is Hermitian. -/
theorem isSymm_rankOne {a : R} (ha : IsSelfAdjoint a) : (rankOne a).IsSymm :=
  (isSymm_rankOne_iff a).mpr ha

/-- The orthogonal direct sum `rankOne a ⊕⊥ rankOne b` equals `binaryHermitianForm a 0 b`
(`\label{prop:hyp-planes-symmetry-gram-det}`). -/
theorem orthSumSesq_rankOne_eq_binaryHermitianForm (a b : R) :
    LinearMap.orthSumSesq (rankOne a) (rankOne b) = binaryHermitianForm a 0 b := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  simp only [LinearMap.orthSumSesq_apply, rankOne_apply, binaryHermitianForm_apply, star_zero]
  ring

/-- The *ternary diagonal sesquilinear form* `⟨a, b, d⟩` on `Fin 3 → R`, sending `x, y` to
`star (x 0) * a * y 0 + star (x 1) * b * y 1 + star (x 2) * d * y 2`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
def diagThree (a b d : R) : (Fin 3 → R) →ₗ⋆[R] (Fin 3 → R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦ star (x 0) * a * y 0 + star (x 1) * b * y 1 + star (x 2) * d * y 2)
    (fun x₁ x₂ y ↦ by
      simp only [Pi.add_apply, star_add]
      ring)
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring)

/-- Pointwise evaluation formula for `diagThree`. -/
@[simp]
theorem diagThree_apply (a b d : R) (x y : Fin 3 → R) :
    diagThree a b d x y =
      star (x 0) * a * y 0 + star (x 1) * b * y 1 + star (x 2) * d * y 2 := rfl

/-- Diagonal evaluation of `diagThree` in terms of `StarAlgebra.starNorm`. -/
theorem diagThree_self (a b d : R) (x : Fin 3 → R) :
    diagThree a b d x x =
      StarAlgebra.starNorm (x 0) * a + StarAlgebra.starNorm (x 1) * b +
        StarAlgebra.starNorm (x 2) * d := by
  simp only [diagThree_apply, StarAlgebra.starNorm_apply]
  ring

/-- `diagThree a b d` is Hermitian (`IsSymm`) if and only if `a`, `b`, and `d` are self-adjoint. -/
@[scoped simp]
theorem isSymm_diagThree_iff (a b d : R) :
    (diagThree a b d).IsSymm ↔ IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ IsSelfAdjoint d := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨ha, hb, hd⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa [isSelfAdjoint_iff, starRingEnd_apply] using h.eq ![1, 0, 0] ![1, 0, 0]
  · simpa [isSelfAdjoint_iff, starRingEnd_apply] using h.eq ![0, 1, 0] ![0, 1, 0]
  · simpa [isSelfAdjoint_iff, starRingEnd_apply] using h.eq ![0, 0, 1] ![0, 0, 1]
  · simp only [diagThree_apply, starRingEnd_apply, star_add, star_mul, star_star, ha.star_eq,
      hb.star_eq, hd.star_eq]
    ring

/-- If `a`, `b`, and `d` are self-adjoint, then `diagThree a b d` is Hermitian. -/
theorem isSymm_diagThree {a b d : R} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hd : IsSelfAdjoint d) : (diagThree a b d).IsSymm :=
  (isSymm_diagThree_iff a b d).mpr ⟨ha, hb, hd⟩

end StarForms

section HermitianIsometry

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Two sesquilinear forms `B₁` and `B₂` are *`R`-isometric* if there exists an `R`-linear
equivalence `e : M₁ ≃ₗ[R] M₂` satisfying `B₂ (e x) (e y) = B₁ x y` for all `x, y`
(`\label{def:hyp-planes-binary-and-hyperbolic}`). -/
def AreIsometric (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) : Prop :=
  ∃ e : M₁ ≃ₗ[R] M₂, ∀ x y : M₁, B₂ (e x) (e y) = B₁ x y

/-- Reflexivity of `AreIsometric`. -/
theorem areIsometric_refl (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) : AreIsometric B₁ B₁ :=
  ⟨LinearEquiv.refl R M₁, fun _ _ ↦ rfl⟩

/-- Symmetry of `AreIsometric`. -/
theorem AreIsometric.symm {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h : AreIsometric B₁ B₂) : AreIsometric B₂ B₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun x y ↦ ?_⟩
  have hxy := he (e.symm x) (e.symm y)
  rw [e.apply_symm_apply, e.apply_symm_apply] at hxy
  exact hxy.symm

/-- Transitivity of `AreIsometric`. -/
theorem AreIsometric.trans {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    {B₃ : M₃ →ₗ⋆[R] M₃ →ₗ[R] R} (h₁ : AreIsometric B₁ B₂) (h₂ : AreIsometric B₂ B₃) :
    AreIsometric B₁ B₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun x y ↦ (he₂ (e₁ x) (e₁ y)).trans (he₁ x y)⟩

/-- Congruence of `AreIsometric` under orthogonal direct sums `LinearMap.orthSumSesq`. -/
theorem AreIsometric.orthSumSesq {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂]
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    {C₁ : N₁ →ₗ⋆[R] N₁ →ₗ[R] R} {C₂ : N₂ →ₗ⋆[R] N₂ →ₗ[R] R}
    (hB : AreIsometric B₁ B₂) (hC : AreIsometric C₁ C₂) :
    AreIsometric (LinearMap.orthSumSesq B₁ C₁) (LinearMap.orthSumSesq B₂ C₂) := by
  rcases hB with ⟨e₁, he₁⟩
  rcases hC with ⟨e₂, he₂⟩
  refine ⟨e₁.prodCongr e₂, fun x y ↦ ?_⟩
  simp only [LinearMap.orthSumSesq_apply, LinearEquiv.prodCongr_apply, he₁, he₂]

end HermitianIsometry

end BinaryAndHyperbolicForms

/-! ### Symmetry, Gram Matrices, Determinants, and Isotropic Axes -/

section SymmetryGramDet

variable {R : Type*} [CommRing R] [StarRing R]

/-- `binaryHermitianForm a c b` is Hermitian (`IsSymm`) if and only if both diagonal entries `a`
and `b` are self-adjoint (`\label{prop:hyp-planes-symmetry-gram-det}`). -/
@[scoped simp]
theorem isSymm_binaryHermitianForm_iff (a c b : R) :
    (binaryHermitianForm a c b).IsSymm ↔ IsSelfAdjoint a ∧ IsSelfAdjoint b := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa [isSelfAdjoint_iff, starRingEnd_apply] using h.eq (1, 0) (1, 0)
  · simpa [isSelfAdjoint_iff, starRingEnd_apply] using h.eq (0, 1) (0, 1)
  · simp only [binaryHermitianForm_apply, starRingEnd_apply, star_add, star_mul, star_star,
      ha.star_eq, hb.star_eq]
    ring

/-- If `a` and `b` are self-adjoint, `binaryHermitianForm a c b` is Hermitian for every `c : R`. -/
theorem isSymm_binaryHermitianForm {a b : R} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (c : R) : (binaryHermitianForm a c b).IsSymm :=
  (isSymm_binaryHermitianForm_iff a c b).mpr ⟨ha, hb⟩

/-- For *every* `c : R` (even non-self-adjoint uniformizers), `hermitianHyperbolicForm c` is
unconditionally Hermitian (`\label{prop:hyp-planes-symmetry-gram-det}`). -/
theorem isSymm_hermitianHyperbolicForm (c : R) : (hermitianHyperbolicForm c).IsSymm :=
  isSymm_binaryHermitianForm (IsSelfAdjoint.zero R) (IsSelfAdjoint.zero R) c

/-- Relative to `stdProdBasis R`, the Gram matrix of `binaryHermitianForm a c b` is
`Matrix.of ![![a, c], ![star c, b]]` (`\label{prop:hyp-planes-symmetry-gram-det}`). -/
@[scoped simp]
theorem toMatrix_binaryHermitianForm (a c b : R) :
    LinearMap.toMatrix₂ (stdProdBasis R) (stdProdBasis R) (binaryHermitianForm a c b) =
      Matrix.of ![![a, c], ![star c, b]] := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [LinearMap.toMatrix₂_apply]
    · simp [LinearMap.toMatrix₂_apply]
  · fin_cases j
    · simp [LinearMap.toMatrix₂_apply]
    · simp [LinearMap.toMatrix₂_apply]

/-- Determinant of the Gram matrix of `binaryHermitianForm a c b` on `stdProdBasis R`:
`det G(A(a, c, b)) = a * b - StarAlgebra.starNorm c`
(`\label{prop:hyp-planes-symmetry-gram-det}`). -/
theorem det_toMatrix_binaryHermitianForm (a c b : R) :
    (LinearMap.toMatrix₂ (stdProdBasis R) (stdProdBasis R) (binaryHermitianForm a c b)).det =
      a * b - StarAlgebra.starNorm c := by
  rw [toMatrix_binaryHermitianForm, Matrix.det_fin_two, StarAlgebra.starNorm_apply]
  rfl

/-- Explicit product form `a * b - c * star c` for the Gram determinant of
`binaryHermitianForm a c b`. -/
theorem det_toMatrix_binaryHermitianForm_eq_sub_mul_star (a c b : R) :
    (LinearMap.toMatrix₂ (stdProdBasis R) (stdProdBasis R) (binaryHermitianForm a c b)).det =
      a * b - c * star c :=
  det_toMatrix_binaryHermitianForm a c b

/-- Relative to `stdProdBasis R`, the Gram matrix of `hermitianHyperbolicForm c` is
`Matrix.of ![![0, c], ![star c, 0]]` (`\label{prop:hyp-planes-symmetry-gram-det}`). -/
@[scoped simp]
theorem toMatrix_hermitianHyperbolicForm (c : R) :
    LinearMap.toMatrix₂ (stdProdBasis R) (stdProdBasis R) (hermitianHyperbolicForm c) =
      Matrix.of ![![0, c], ![star c, 0]] :=
  toMatrix_binaryHermitianForm 0 c 0

/-- Determinant of the Gram matrix of `hermitianHyperbolicForm c` on `stdProdBasis R`:
`det G(H(c)) = -StarAlgebra.starNorm c` (`\label{prop:hyp-planes-symmetry-gram-det}`). -/
theorem det_toMatrix_hermitianHyperbolicForm (c : R) :
    (LinearMap.toMatrix₂ (stdProdBasis R) (stdProdBasis R) (hermitianHyperbolicForm c)).det =
      -StarAlgebra.starNorm c := by
  rw [hermitianHyperbolicForm, det_toMatrix_binaryHermitianForm, zero_mul, zero_sub]

/-- The first coordinate axis `LinearMap.range (LinearMap.inl R R R)` is isotropic for
`hermitianHyperbolicForm c`. -/
theorem isIsotropic_range_inl_hermitianHyperbolicForm (c : R) :
    (LinearMap.range (LinearMap.inl R R R)).IsIsotropic (hermitianHyperbolicForm c) := by
  rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩
  simp

/-- The second coordinate axis `LinearMap.range (LinearMap.inr R R R)` is isotropic for
`hermitianHyperbolicForm c`. -/
theorem isIsotropic_range_inr_hermitianHyperbolicForm (c : R) :
    (LinearMap.range (LinearMap.inr R R R)).IsIsotropic (hermitianHyperbolicForm c) := by
  rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩
  simp

/-- The coordinate axes `range (inl R R R)` and `range (inr R R R)` are complementary isotropic
submodules of `(R × R, hermitianHyperbolicForm c)` for every `c : R`
(`\label{prop:hyp-planes-symmetry-gram-det}`). -/
theorem isCompl_and_isIsotropic_axes_hermitianHyperbolicForm (c : R) :
    IsCompl (LinearMap.range (LinearMap.inl R R R)) (LinearMap.range (LinearMap.inr R R R)) ∧
      (LinearMap.range (LinearMap.inl R R R)).IsIsotropic (hermitianHyperbolicForm c) ∧
      (LinearMap.range (LinearMap.inr R R R)).IsIsotropic (hermitianHyperbolicForm c) :=
  ⟨LinearMap.isCompl_range_inl_inr, isIsotropic_range_inl_hermitianHyperbolicForm c,
    isIsotropic_range_inr_hermitianHyperbolicForm c⟩

/-- Whenever `IsUnit c`, `(⊤ : Submodule R (R × R)).orthogonalBilin (hermitianHyperbolicForm c)` is
trivial (`= ⊥`). -/
theorem orthogonalBilin_top_hermitianHyperbolicForm_of_isUnit {c : R} (hc : IsUnit c) :
    (⊤ : Submodule R (R × R)).orthogonalBilin (hermitianHyperbolicForm c) = ⊥ := by
  rcases hc with ⟨u, rfl⟩
  rw [eq_bot_iff]
  rintro ⟨y₁, y₂⟩ hy
  have h0 : hermitianHyperbolicForm (u : R) (1, 0) (y₁, y₂) = 0 := hy (1, 0) Submodule.mem_top
  have h1 : hermitianHyperbolicForm (u : R) (0, 1) (y₁, y₂) = 0 := hy (0, 1) Submodule.mem_top
  simp only [hermitianHyperbolicForm_apply, star_one, star_zero, one_mul, zero_mul, add_zero,
    zero_add] at h0 h1
  have hy₂ : y₂ = 0 := by
    calc y₂ = ↑u⁻¹ * ((u : R) * y₂) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have h1' : (u : R) * star y₁ = 0 := by
    simpa [star_mul, star_star, mul_comm] using congrArg star h1
  have hsy₁ : star y₁ = 0 := by
    calc star y₁ = ↑u⁻¹ * ((u : R) * star y₁) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h1', mul_zero]
  have hy₁ : y₁ = 0 := by rw [← star_star y₁, hsy₁, star_zero]
  exact (Submodule.mem_bot R).mpr (Prod.ext hy₁ hy₂)

/-- Whenever `IsUnit c`, the full module `⊤ ≤ R × R` is nondegenerate under
`hermitianHyperbolicForm c` (`\label{prop:hyp-planes-symmetry-gram-det}`). -/
theorem isNondegenerate_top_hermitianHyperbolicForm_of_isUnit {c : R} (hc : IsUnit c) :
    (⊤ : Submodule R (R × R)).IsNondegenerate (hermitianHyperbolicForm c) := by
  rw [Submodule.isNondegenerate_iff, Submodule.orthogonalRadical_def,
    orthogonalBilin_top_hermitianHyperbolicForm_of_isUnit hc, inf_bot_eq]

end SymmetryGramDet

/-! ### Scale and Norm Ideals, Exact Diagonal Trace Values, and Unit Rescaling -/

section ScaleNormAndRescaling

section GeneralIdeals

variable {R M M₁ M₂ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The *scale ideal* `𝔰(B)` of a sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R`, spanned over `R` by
all paired values `{B x y | (x : M) (y : M)}` (`\label{def:hyp-planes-scale-norm-ideals}`). -/
def scaleIdeal (B : M →ₗ⋆[R] M →ₗ[R] R) : Ideal R :=
  Ideal.span {r : R | ∃ x y : M, B x y = r}

/-- The *norm ideal* `𝔫(B)` of a sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R`, spanned over `R` by
all diagonal values `{B x x | x : M}` (`\label{def:hyp-planes-scale-norm-ideals}`). -/
def normIdeal (B : M →ₗ⋆[R] M →ₗ[R] R) : Ideal R :=
  Ideal.span (Set.range fun x : M ↦ B x x)

/-- Every paired value `B x y` belongs to `scaleIdeal B`. -/
theorem apply_mem_scaleIdeal (B : M →ₗ⋆[R] M →ₗ[R] R) (x y : M) : B x y ∈ scaleIdeal B :=
  Ideal.subset_span ⟨x, y, rfl⟩

/-- `scaleIdeal B ≤ I` if and only if `B x y ∈ I` for all `x, y : M`. -/
theorem scaleIdeal_le_iff (B : M →ₗ⋆[R] M →ₗ[R] R) (I : Ideal R) :
    scaleIdeal B ≤ I ↔ ∀ x y : M, B x y ∈ I := by
  rw [scaleIdeal, Ideal.span_le]
  refine ⟨fun h x y ↦ h ⟨x, y, rfl⟩, ?_⟩
  rintro h _ ⟨x, y, rfl⟩
  exact h x y

/-- Every diagonal value `B x x` belongs to `normIdeal B`. -/
theorem self_mem_normIdeal (B : M →ₗ⋆[R] M →ₗ[R] R) (x : M) : B x x ∈ normIdeal B :=
  Ideal.subset_span ⟨x, rfl⟩

/-- `normIdeal B ≤ I` if and only if `B x x ∈ I` for all `x : M`. -/
theorem normIdeal_le_iff (B : M →ₗ⋆[R] M →ₗ[R] R) (I : Ideal R) :
    normIdeal B ≤ I ↔ ∀ x : M, B x x ∈ I := by
  rw [normIdeal, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- For every sesquilinear form `B`, `normIdeal B ≤ scaleIdeal B`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem normIdeal_le_scaleIdeal (B : M →ₗ⋆[R] M →ₗ[R] R) : normIdeal B ≤ scaleIdeal B :=
  (normIdeal_le_iff B (scaleIdeal B)).mpr fun x ↦ apply_mem_scaleIdeal B x x

/-- `AreIsometric` preserves `scaleIdeal` (`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem AreIsometric.scaleIdeal_eq {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h : AreIsometric B₁ B₂) : scaleIdeal B₁ = scaleIdeal B₂ := by
  refine le_antisymm ?_ ?_
  · rcases h with ⟨e, he⟩
    exact (scaleIdeal_le_iff B₁ (scaleIdeal B₂)).mpr fun x y ↦
      he x y ▸ apply_mem_scaleIdeal B₂ (e x) (e y)
  · rcases h.symm with ⟨e, he⟩
    exact (scaleIdeal_le_iff B₂ (scaleIdeal B₁)).mpr fun x y ↦
      he x y ▸ apply_mem_scaleIdeal B₁ (e x) (e y)

/-- `AreIsometric` preserves `normIdeal` (`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem AreIsometric.normIdeal_eq {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h : AreIsometric B₁ B₂) : normIdeal B₁ = normIdeal B₂ := by
  refine le_antisymm ?_ ?_
  · rcases h with ⟨e, he⟩
    exact (normIdeal_le_iff B₁ (normIdeal B₂)).mpr fun x ↦
      he x x ▸ self_mem_normIdeal B₂ (e x)
  · rcases h.symm with ⟨e, he⟩
    exact (normIdeal_le_iff B₂ (normIdeal B₁)).mpr fun x ↦
      he x x ▸ self_mem_normIdeal B₁ (e x)

/-- Additivity of `scaleIdeal` on orthogonal direct sums:
`scaleIdeal (B₁ ⊕⊥ B₂) = scaleIdeal B₁ ⊔ scaleIdeal B₂`. -/
theorem scaleIdeal_orthSumSesq (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) :
    scaleIdeal (LinearMap.orthSumSesq B₁ B₂) = scaleIdeal B₁ ⊔ scaleIdeal B₂ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine (scaleIdeal_le_iff _ _).mpr fun x y ↦ ?_
    rw [LinearMap.orthSumSesq_apply]
    exact Submodule.add_mem_sup (apply_mem_scaleIdeal B₁ x.1 y.1) (apply_mem_scaleIdeal B₂ x.2 y.2)
  · refine (scaleIdeal_le_iff _ _).mpr fun x y ↦ ?_
    simpa using apply_mem_scaleIdeal (LinearMap.orthSumSesq B₁ B₂) (x, 0) (y, 0)
  · refine (scaleIdeal_le_iff _ _).mpr fun x y ↦ ?_
    simpa using apply_mem_scaleIdeal (LinearMap.orthSumSesq B₁ B₂) (0, x) (0, y)

/-- Additivity of `normIdeal` on orthogonal direct sums:
`normIdeal (B₁ ⊕⊥ B₂) = normIdeal B₁ ⊔ normIdeal B₂`. -/
theorem normIdeal_orthSumSesq (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) :
    normIdeal (LinearMap.orthSumSesq B₁ B₂) = normIdeal B₁ ⊔ normIdeal B₂ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine (normIdeal_le_iff _ _).mpr fun x ↦ ?_
    rw [LinearMap.orthSumSesq_apply]
    exact Submodule.add_mem_sup (self_mem_normIdeal B₁ x.1) (self_mem_normIdeal B₂ x.2)
  · refine (normIdeal_le_iff _ _).mpr fun x ↦ ?_
    simpa using self_mem_normIdeal (LinearMap.orthSumSesq B₁ B₂) (x, 0)
  · refine (normIdeal_le_iff _ _).mpr fun x ↦ ?_
    simpa using self_mem_normIdeal (LinearMap.orthSumSesq B₁ B₂) (0, x)

end GeneralIdeals

section UnitRescalingEquiv

/-- Diagonal unit rescaling `(x₁, x₂) ↦ (x₁, u * x₂)` on `R × R` for `u : Rˣ`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
def unitMulEquiv {R : Type*} [CommRing R] (u : Rˣ) : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.1, (u : R) * x.2)
  invFun y := (y.1, (↑u⁻¹ : R) * y.2)
  map_add' x y := Prod.ext rfl (mul_add (u : R) x.2 y.2)
  map_smul' r x := Prod.ext rfl (by
    simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring)
  left_inv x := Prod.ext rfl (by
    dsimp only
    rw [← mul_assoc, Units.inv_mul, one_mul])
  right_inv y := Prod.ext rfl (by
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul])

/-- Pointwise formula for `unitMulEquiv`: `unitMulEquiv u x = (x.1, u * x.2)`. -/
@[simp]
theorem unitMulEquiv_apply {R : Type*} [CommRing R] (u : Rˣ) (x : R × R) :
    unitMulEquiv u x = (x.1, (u : R) * x.2) := rfl

/-- Pointwise formula for `(unitMulEquiv u).symm`: `(unitMulEquiv u).symm y = (y.1, u⁻¹ * y.2)`. -/
@[scoped simp]
theorem unitMulEquiv_symm_apply {R : Type*} [CommRing R] (u : Rˣ) (y : R × R) :
    (unitMulEquiv u).symm y = (y.1, (↑u⁻¹ : R) * y.2) := rfl

/-- Compatibility of `unitMulEquiv` with unit multiplication:
`(unitMulEquiv u).trans (unitMulEquiv v) = unitMulEquiv (v * u)`. -/
theorem unitMulEquiv_trans {R : Type*} [CommRing R] (u v : Rˣ) :
    (unitMulEquiv u).trans (unitMulEquiv v) = unitMulEquiv (v * u) := by
  ext x
  · rfl
  · simp [mul_assoc]

/-- `unitMulEquiv 1` is the identity equivalence `LinearEquiv.refl R (R × R)`. -/
@[simp]
theorem unitMulEquiv_one (R : Type*) [CommRing R] :
    unitMulEquiv (1 : Rˣ) = LinearEquiv.refl R (R × R) := by
  ext x
  · rfl
  · simp

end UnitRescalingEquiv

section HyperbolicScaleNormAndUnits

variable {R : Type*} [CommRing R] [StarRing R]

/-- The scale ideal of `rankOne a` is `Ideal.span {a}`. -/
@[simp]
theorem scaleIdeal_rankOne (a : R) : scaleIdeal (rankOne a) = Ideal.span {a} := by
  refine le_antisymm ?_ ?_
  · refine (scaleIdeal_le_iff _ _).mpr fun x y ↦ ?_
    rw [rankOne_apply, mul_comm (star x) a, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem]
    simpa using apply_mem_scaleIdeal (rankOne a) 1 1

/-- The norm ideal of `rankOne a` equals `Ideal.span {a}`. -/
@[simp]
theorem normIdeal_rankOne (a : R) : normIdeal (rankOne a) = Ideal.span {a} := by
  refine le_antisymm ((normIdeal_le_scaleIdeal (rankOne a)).trans (scaleIdeal_rankOne a).le) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  simpa using self_mem_normIdeal (rankOne a) 1

/-- The scale ideal of `diagThree a b d` is `Ideal.span {a, b, d}`. -/
theorem scaleIdeal_diagThree (a b d : R) :
    scaleIdeal (diagThree a b d) = Ideal.span {a, b, d} := by
  refine le_antisymm ?_ ?_
  · refine (scaleIdeal_le_iff _ _).mpr fun x y ↦ ?_
    rw [diagThree_apply]
    have ha : star (x 0) * a * y 0 ∈ Ideal.span {a, b, d} := by
      rw [mul_comm (star (x 0)) a, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hb : star (x 1) * b * y 1 ∈ Ideal.span {a, b, d} := by
      rw [mul_comm (star (x 1)) b, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hd : star (x 2) * d * y 2 ∈ Ideal.span {a, b, d} := by
      rw [mul_comm (star (x 2)) d, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    exact add_mem (add_mem ha hb) hd
  · rw [Ideal.span_le]
    rintro r (rfl | rfl | rfl)
    · simpa using apply_mem_scaleIdeal (diagThree r b d) ![1, 0, 0] ![1, 0, 0]
    · simpa using apply_mem_scaleIdeal (diagThree a r d) ![0, 1, 0] ![0, 1, 0]
    · simpa using apply_mem_scaleIdeal (diagThree a b r) ![0, 0, 1] ![0, 0, 1]

/-- Diagonal evaluation of `binaryHermitianForm a c b`:
`A(a, c, b)(x, x) = starNorm x.1 * a + starTrace (star x.1 * c * x.2) + starNorm x.2 * b`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem binaryHermitianForm_self (a c b : R) (x : R × R) :
    binaryHermitianForm a c b x x =
      StarAlgebra.starNorm x.1 * a + StarAlgebra.starTrace (star x.1 * c * x.2) +
        StarAlgebra.starNorm x.2 * b := by
  simp only [binaryHermitianForm_apply, StarAlgebra.starNorm_apply, StarAlgebra.starTrace_apply,
    star_mul, star_star]
  ring

/-- Exact diagonal trace formula for `hermitianHyperbolicForm c`:
`hermitianHyperbolicForm c x x = StarAlgebra.starTrace (star x.1 * c * x.2)`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem hermitianHyperbolicForm_self (c : R) (x : R × R) :
    hermitianHyperbolicForm c x x = StarAlgebra.starTrace (star x.1 * c * x.2) := by
  simp only [hermitianHyperbolicForm_apply, StarAlgebra.starTrace_apply, star_mul, star_star]
  ring

/-- As `x` ranges over `R × R`, the set of diagonal values `hermitianHyperbolicForm c x x` equals
`Set.range (fun z : R ↦ StarAlgebra.starTrace (z * c))`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem range_hermitianHyperbolicForm_self (c : R) :
    Set.range (fun x : R × R ↦ hermitianHyperbolicForm c x x) =
      Set.range (fun z : R ↦ StarAlgebra.starTrace (z * c)) := by
  ext r
  simp only [Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨star x.1 * x.2, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨(1, z), ?_⟩⟩
  · rw [← hx, hermitianHyperbolicForm_self]
    exact congrArg StarAlgebra.starTrace (by ring)
  · rw [← hz, hermitianHyperbolicForm_self, star_one, one_mul, mul_comm c z]

/-- Exact norm ideal of `hermitianHyperbolicForm c`:
`normIdeal (hermitianHyperbolicForm c) = Ideal.span (Set.range fun z : R ↦ starTrace (z * c))`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem normIdeal_hermitianHyperbolicForm (c : R) :
    normIdeal (hermitianHyperbolicForm c) =
      Ideal.span (Set.range fun z : R ↦ StarAlgebra.starTrace (z * c)) := by
  rw [normIdeal, range_hermitianHyperbolicForm_self]

/-- Unbundled span formulation of the norm ideal of `hermitianHyperbolicForm c`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem span_hermitianHyperbolicForm_self (c : R) :
    Ideal.span {r : R | ∃ x : R × R, hermitianHyperbolicForm c x x = r} =
      Ideal.span (Set.range fun z : R ↦ StarAlgebra.starTrace (z * c)) :=
  normIdeal_hermitianHyperbolicForm c

/-- Exact scale ideal of `hermitianHyperbolicForm c`:
`scaleIdeal (hermitianHyperbolicForm c) = Ideal.span {c, star c}`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem scaleIdeal_hermitianHyperbolicForm (c : R) :
    scaleIdeal (hermitianHyperbolicForm c) = Ideal.span {c, star c} := by
  refine le_antisymm ?_ ?_
  · refine (scaleIdeal_le_iff _ _).mpr fun x y ↦ ?_
    rw [hermitianHyperbolicForm_apply]
    have h₁ : star x.1 * c * y.2 ∈ Ideal.span {c, star c} := by
      have heq : star x.1 * c * y.2 = (star x.1 * y.2) * c := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have h₂ : star x.2 * star c * y.1 ∈ Ideal.span {c, star c} := by
      have heq : star x.2 * star c * y.1 = (star x.2 * y.1) * star c := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    exact add_mem h₁ h₂
  · rw [Ideal.span_le]
    rintro r (rfl | rfl)
    · simpa using apply_mem_scaleIdeal (hermitianHyperbolicForm r) (1, 0) (0, 1)
    · simpa using apply_mem_scaleIdeal (hermitianHyperbolicForm c) (0, 1) (1, 0)

/-- Unbundled span formulation of the scale ideal of `hermitianHyperbolicForm c`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem span_hermitianHyperbolicForm_apply (c : R) :
    Ideal.span {r : R | ∃ x y : R × R, hermitianHyperbolicForm c x y = r} =
      Ideal.span {c, star c} :=
  scaleIdeal_hermitianHyperbolicForm c

/-- Whenever `c ∣ star c`, `scaleIdeal (hermitianHyperbolicForm c) = Ideal.span {c}`. -/
theorem scaleIdeal_hermitianHyperbolicForm_of_dvd {c : R} (hdvd : c ∣ star c) :
    scaleIdeal (hermitianHyperbolicForm c) = Ideal.span {c} := by
  rw [scaleIdeal_hermitianHyperbolicForm]
  refine le_antisymm ?_ (Ideal.span_mono (by simp))
  rw [Ideal.span_le]
  rintro r (rfl | rfl)
  · exact Ideal.subset_span rfl
  · exact Ideal.mem_span_singleton.mpr hdvd

/-- Whenever `Associated (star c) c` (e.g. over any involutive DVR), the scale ideal of
`hermitianHyperbolicForm c` simplifies to `Ideal.span {c}`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem scaleIdeal_hermitianHyperbolicForm_of_associated {c : R} (hass : Associated (star c) c) :
    scaleIdeal (hermitianHyperbolicForm c) = Ideal.span {c} :=
  scaleIdeal_hermitianHyperbolicForm_of_dvd hass.symm.dvd

/-- For every `c : R`, coordinate swap `(x₁, x₂) ↦ (x₂, x₁)` gives an `R`-isometry between
`hermitianHyperbolicForm (star c)` and `hermitianHyperbolicForm c`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem areIsometric_hermitianHyperbolicForm_star (c : R) :
    AreIsometric (hermitianHyperbolicForm (star c)) (hermitianHyperbolicForm c) := by
  refine ⟨LinearEquiv.prodComm R R R, fun x y ↦ ?_⟩
  simp only [LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    hermitianHyperbolicForm_apply, star_star]
  ring

/-- `unitMulEquiv u` pulls `hermitianHyperbolicForm c` back to `hermitianHyperbolicForm (u * c)`
for every unit `u : Rˣ` and every `c : R` (`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem hermitianHyperbolicForm_unitMulEquiv (u : Rˣ) (c : R) (x y : R × R) :
    hermitianHyperbolicForm c (unitMulEquiv u x) (unitMulEquiv u y) =
      hermitianHyperbolicForm ((u : R) * c) x y := by
  simp only [unitMulEquiv_apply, hermitianHyperbolicForm_apply, star_mul]
  ring

/-- For every unit `u : Rˣ` and every `c : R`, `hermitianHyperbolicForm (u * c)` is `R`-isometric
to `hermitianHyperbolicForm c` (`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem areIsometric_hermitianHyperbolicForm_unit_mul (u : Rˣ) (c : R) :
    AreIsometric (hermitianHyperbolicForm ((u : R) * c)) (hermitianHyperbolicForm c) :=
  ⟨unitMulEquiv u, hermitianHyperbolicForm_unitMulEquiv u c⟩

/-- Unbundled existential form of the unit rescaling isometry `H(u * c) ≃ H(c)` for `u : Rˣ`
(`\label{prop:hyp-planes-scale-norm-rescaling}`). -/
theorem exists_hermitianHyperbolicForm_unit_mul_equiv (u : Rˣ) (c : R) :
    ∃ e : (R × R) ≃ₗ[R] (R × R),
      ∀ x y : R × R,
        hermitianHyperbolicForm c (e x) (e y) = hermitianHyperbolicForm ((u : R) * c) x y :=
  areIsometric_hermitianHyperbolicForm_unit_mul u c

end HyperbolicScaleNormAndUnits

end ScaleNormAndRescaling

/-! ### Characteristic-Free Isotropic Completion and Recognition of `H(c)` -/

section IsotropicCompletion

/-- Upper-triangular coordinate shear `(x₀, x₁) ↦ (x₀ + star β * x₁, x₁)` on `R × R`, used to
complete an isotropic vector to a hyperbolic pair without dividing by `2`
(`\label{thm:hyp-planes-isotropic-completion}`). -/
def isotropicShearEquiv {R : Type*} [CommRing R] [StarRing R] (β : R) :
    (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.1 + star β * x.2, x.2)
  invFun y := (y.1 - star β * y.2, y.2)
  map_add' x y := Prod.ext (by
    simp only [Prod.fst_add, Prod.snd_add]
    ring) rfl
  map_smul' r x := Prod.ext (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring) rfl
  left_inv x := Prod.ext (by
    dsimp only
    ring) rfl
  right_inv y := Prod.ext (by
    dsimp only
    ring) rfl

/-- Forward evaluation of `isotropicShearEquiv`:
`isotropicShearEquiv β x = (x.1 + star β * x.2, x.2)`. -/
@[simp]
theorem isotropicShearEquiv_apply {R : Type*} [CommRing R] [StarRing R] (β : R) (x : R × R) :
    isotropicShearEquiv β x = (x.1 + star β * x.2, x.2) := rfl

/-- `isotropicShearEquiv 0` is the identity equivalence `LinearEquiv.refl R (R × R)`. -/
@[simp]
theorem isotropicShearEquiv_zero (R : Type*) [CommRing R] [StarRing R] :
    isotropicShearEquiv (0 : R) = LinearEquiv.refl R (R × R) := by
  ext x
  · simp
  · rfl

/-- Additivity of `isotropicShearEquiv`:
`(isotropicShearEquiv α).trans (isotropicShearEquiv β) = isotropicShearEquiv (α + β)`. -/
theorem isotropicShearEquiv_trans {R : Type*} [CommRing R] [StarRing R] (α β : R) :
    (isotropicShearEquiv α).trans (isotropicShearEquiv β) = isotropicShearEquiv (α + β) := by
  ext x
  · simp only [LinearEquiv.trans_apply, isotropicShearEquiv_apply, star_add]
    ring
  · rfl

section CompletionTheorems

variable {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

/-- Given an `R`-basis `b : Module.Basis (Fin 2) R M` and `β : R`, the sheared `R`-basis
`(b 0, b 1 - star β • b 0)` of `M` (`\label{thm:hyp-planes-isotropic-completion}`). -/
noncomputable def hyperbolicCompletionBasis (b : Module.Basis (Fin 2) R M) (β : R) :
    Module.Basis (Fin 2) R M :=
  (stdProdBasis R).map
    (((b.equivFun.trans (finTwoProdEquiv R)).trans (isotropicShearEquiv β)).symm)

/-- First basis vector of `hyperbolicCompletionBasis`: `hyperbolicCompletionBasis b β 0 = b 0`. -/
@[simp]
theorem hyperbolicCompletionBasis_zero (b : Module.Basis (Fin 2) R M) (β : R) :
    hyperbolicCompletionBasis b β 0 = b 0 := by
  rw [hyperbolicCompletionBasis, Module.Basis.map_apply, stdProdBasis_zero]
  apply b.equivFun.injective
  ext i
  have hsymm :
      ((b.equivFun.trans (finTwoProdEquiv R)).trans (isotropicShearEquiv β)).symm (1, 0) =
        b.equivFun.symm ((finTwoProdEquiv R).symm ((isotropicShearEquiv β).symm (1, 0))) := rfl
  rw [hsymm, LinearEquiv.apply_symm_apply]
  fin_cases i
  · simp [isotropicShearEquiv]
  · simp [isotropicShearEquiv]

/-- Second basis vector of `hyperbolicCompletionBasis`:
`hyperbolicCompletionBasis b β 1 = b 1 - star β • b 0`. -/
@[simp]
theorem hyperbolicCompletionBasis_one (b : Module.Basis (Fin 2) R M) (β : R) :
    hyperbolicCompletionBasis b β 1 = b 1 - star β • b 0 := by
  rw [hyperbolicCompletionBasis, Module.Basis.map_apply, stdProdBasis_one]
  apply b.equivFun.injective
  ext i
  have hsymm :
      ((b.equivFun.trans (finTwoProdEquiv R)).trans (isotropicShearEquiv β)).symm (0, 1) =
        b.equivFun.symm ((finTwoProdEquiv R).symm ((isotropicShearEquiv β).symm (0, 1))) := rfl
  rw [hsymm, LinearEquiv.apply_symm_apply, map_sub, map_smul]
  fin_cases i
  · simp [isotropicShearEquiv]
  · simp [isotropicShearEquiv]

/-- Characteristic-free isotropic completion key calculation: if `B.IsSymm`, `B e e = 0`,
`B e w = c`, and `B w w = StarAlgebra.starTrace (β * c)`, then `f = w - star β • e` satisfies
`B e f = c` and `B f f = 0` without any division by `2`
(`\label{thm:hyp-planes-isotropic-completion}`). -/
theorem apply_sub_star_smul_eq_zero_of_isotropic {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    {e w : M} {c β : R} (hee : B e e = 0) (hew : B e w = c)
    (hww : B w w = StarAlgebra.starTrace (β * c)) :
    B e (w - star β • e) = c ∧ B (w - star β • e) (w - star β • e) = 0 := by
  have hwe : B w e = star c := by simpa [hew, starRingEnd_apply] using (hB.eq e w).symm
  have hef : B e (w - star β • e) = c := by
    rw [map_sub, map_smul, smul_eq_mul, hew, hee, mul_zero, sub_zero]
  refine ⟨hef, ?_⟩
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    starRingEnd_apply, star_star, smul_eq_mul, hee, hew, hwe, hww, StarAlgebra.starTrace_apply,
    star_mul]
  ring

/-- Gram matrix of `B` on `hyperbolicCompletionBasis b β` is `Matrix.of ![![0, c], ![star c, 0]]`
(`\label{thm:hyp-planes-isotropic-completion}`). -/
theorem toMatrix_hyperbolicCompletionBasis {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    (b : Module.Basis (Fin 2) R M) {c β : R} (h00 : B (b 0) (b 0) = 0) (h01 : B (b 0) (b 1) = c)
    (h11 : B (b 1) (b 1) = StarAlgebra.starTrace (β * c)) :
    LinearMap.toMatrix₂ (hyperbolicCompletionBasis b β) (hyperbolicCompletionBasis b β) B =
      Matrix.of ![![0, c], ![star c, 0]] := by
  obtain ⟨hef, hff⟩ := apply_sub_star_smul_eq_zero_of_isotropic hB h00 h01 h11
  have hfe : B (b 1 - star β • b 0) (b 0) = star c := by
    simpa [hef, starRingEnd_apply] using (hB.eq (b 0) (b 1 - star β • b 0)).symm
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    · dsimp only [Fin.zero_eta]
      rw [LinearMap.toMatrix₂_apply, hyperbolicCompletionBasis_zero, h00]
      rfl
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      rw [LinearMap.toMatrix₂_apply, hyperbolicCompletionBasis_zero, hyperbolicCompletionBasis_one,
        hef]
      rfl
  · fin_cases j
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      rw [LinearMap.toMatrix₂_apply, hyperbolicCompletionBasis_one, hyperbolicCompletionBasis_zero,
        hfe]
      rfl
    · dsimp only [Fin.mk_one]
      rw [LinearMap.toMatrix₂_apply, hyperbolicCompletionBasis_one, hff]
      rfl

/-- **Characteristic-Free Isotropic Completion Theorem** (Jacobowitz 1962, §4; Shimura 2010, §5.3):
if `(M, B)` (`B.IsSymm`) admits an `R`-basis `b : Module.Basis (Fin 2) R M` with
`B (b 0) (b 0) = 0`, `B (b 0) (b 1) = c`, and `B (b 1) (b 1) = StarAlgebra.starTrace (β * c)` for
some `β : R`, then `f = b 1 - star β • b 0` completes `b 0` to a hyperbolic basis giving an
explicit `R`-linear equivalence `e : M ≃ₗ[R] (R × R)` with `e (b 0) = (1, 0)`, `e f = (0, 1)`, and
`hermitianHyperbolicForm c (e x) (e y) = B x y` for all `x, y : M`
(`\label{thm:hyp-planes-isotropic-completion}`). -/
theorem exists_hyperbolic_equiv_of_isotropic {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    (b : Module.Basis (Fin 2) R M) {c β : R} (h00 : B (b 0) (b 0) = 0) (h01 : B (b 0) (b 1) = c)
    (h11 : B (b 1) (b 1) = StarAlgebra.starTrace (β * c)) :
    ∃ e : M ≃ₗ[R] (R × R),
      e (b 0) = (1, 0) ∧
        e (b 1 - star β • b 0) = (0, 1) ∧
        ∀ x y : M, hermitianHyperbolicForm c (e x) (e y) = B x y := by
  let b' := hyperbolicCompletionBasis b β
  refine ⟨b'.equivFun.trans (finTwoProdEquiv R), ?_, ?_, fun x y ↦ ?_⟩
  · change finTwoProdEquiv R (b'.equivFun (b 0)) = (1, 0)
    rw [← hyperbolicCompletionBasis_zero b β]
    simp [b', -hyperbolicCompletionBasis_zero]
  · change finTwoProdEquiv R (b'.equivFun (b 1 - star β • b 0)) = (0, 1)
    rw [← hyperbolicCompletionBasis_one b β]
    simp [b', -hyperbolicCompletionBasis_one]
  · obtain ⟨hef, hff⟩ := apply_sub_star_smul_eq_zero_of_isotropic hB h00 h01 h11
    have hfe : B (b 1 - star β • b 0) (b 0) = star c := by
      simpa [hef, starRingEnd_apply] using (hB.eq (b 0) (b 1 - star β • b 0)).symm
    have hx : x = b'.repr x 0 • b' 0 + b'.repr x 1 • b' 1 := by
      have hsum := (b'.sum_repr x).symm
      rwa [Fin.sum_univ_two] at hsum
    have hy : y = b'.repr y 0 • b' 0 + b'.repr y 1 • b' 1 := by
      have hsum := (b'.sum_repr y).symm
      rwa [Fin.sum_univ_two] at hsum
    conv_rhs => rw [hx, hy]
    simp only [b', hyperbolicCompletionBasis_zero, hyperbolicCompletionBasis_one, map_add,
      LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul,
      starRingEnd_apply, smul_eq_mul, h00, hef, hfe, hff, LinearEquiv.trans_apply,
      Module.Basis.equivFun_apply, finTwoProdEquiv_apply, hermitianHyperbolicForm_apply]
    ring

/-- Under the hypotheses of `exists_hyperbolic_equiv_of_isotropic`, `AreIsometric B
(hermitianHyperbolicForm c)` holds (`\label{thm:hyp-planes-isotropic-completion}`). -/
theorem areIsometric_of_isotropic_basis {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    (b : Module.Basis (Fin 2) R M) {c β : R} (h00 : B (b 0) (b 0) = 0) (h01 : B (b 0) (b 1) = c)
    (h11 : B (b 1) (b 1) = StarAlgebra.starTrace (β * c)) :
    AreIsometric B (hermitianHyperbolicForm c) := by
  obtain ⟨e, -, -, he⟩ := exists_hyperbolic_equiv_of_isotropic hB b h00 h01 h11
  exact ⟨e, he⟩

/-- **Converse Recognition of Scaled Hyperbolic Planes**: if `(M, B)` is `R`-isometric to
`(R × R, hermitianHyperbolicForm c)`, then `M` possesses an `R`-basis `b : Module.Basis (Fin 2) R M`
with `B (b 0) (b 0) = 0`, `B (b 1) (b 1) = 0`, and `B (b 0) (b 1) = c`, and every `z : M` satisfies
`B z z ∈ Ideal.span (Set.range fun r : R ↦ StarAlgebra.starTrace (r * c))`
(`\label{thm:hyp-planes-isotropic-completion}`). -/
theorem isotropic_basis_and_norm_mem_of_hyperbolic_equiv {B : M →ₗ⋆[R] M →ₗ[R] R} {c : R}
    (h : AreIsometric B (hermitianHyperbolicForm c)) :
    (∃ b : Module.Basis (Fin 2) R M,
      B (b 0) (b 0) = 0 ∧ B (b 1) (b 1) = 0 ∧ B (b 0) (b 1) = c) ∧
      ∀ z : M, B z z ∈ Ideal.span (Set.range fun r : R ↦ StarAlgebra.starTrace (r * c)) := by
  rcases h with ⟨e, he⟩
  refine ⟨⟨(stdProdBasis R).map e.symm, ?_, ?_, ?_⟩, fun z ↦ ?_⟩
  · rw [Module.Basis.map_apply, stdProdBasis_zero, ← he, e.apply_symm_apply]
    simp
  · rw [Module.Basis.map_apply, stdProdBasis_one, ← he, e.apply_symm_apply]
    simp
  · rw [Module.Basis.map_apply, Module.Basis.map_apply, stdProdBasis_zero, stdProdBasis_one, ← he,
      e.apply_symm_apply, e.apply_symm_apply]
    simp
  · rw [← he z z, hermitianHyperbolicForm_self]
    refine Ideal.subset_span ⟨star (e z).1 * (e z).2, ?_⟩
    exact congrArg StarAlgebra.starTrace (by ring)

/-- Complete `↔` recognition criterion for scaled Hermitian hyperbolic planes `H(c)` over any
commutative star ring `R` (`\label{thm:hyp-planes-isotropic-completion}`). -/
theorem areIsometric_hermitianHyperbolicForm_iff {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm) (c : R) :
    AreIsometric B (hermitianHyperbolicForm c) ↔
      ∃ (b : Module.Basis (Fin 2) R M) (β : R),
        B (b 0) (b 0) = 0 ∧
          B (b 0) (b 1) = c ∧
          B (b 1) (b 1) = StarAlgebra.starTrace (β * c) := by
  refine ⟨fun h ↦ ?_, fun ⟨b, β, h00, h01, h11⟩ ↦ areIsometric_of_isotropic_basis hB b h00 h01 h11⟩
  obtain ⟨⟨b, h00, h11, h01⟩, -⟩ := isotropic_basis_and_norm_mem_of_hyperbolic_equiv h
  refine ⟨b, 0, h00, h01, ?_⟩
  rw [h11, zero_mul, map_zero]

end CompletionTheorems

end IsotropicCompletion

/-! ### Universal Metabolic Identity `H(1) ⊥ ⟨u⟩ ≃ ⟨u, -u, u⟩` -/

section MetabolicIdentity

section MetabolicLinearEquiv

variable {R : Type*} [CommRing R]

/-- Explicit `R`-linear equivalence `(Fin 3 → R) ≃ₗ[R] ((R × R) × R)` sending the standard basis
vectors to `((v, 0), 1)`, `((v, -1), 1)`, and `((0, 1), -1)` for any unit `v : Rˣ`
(`\label{thm:hyp-planes-metabolic-identity}`). -/
def metabolicEquiv (v : Rˣ) : (Fin 3 → R) ≃ₗ[R] ((R × R) × R) where
  toFun x := (((v : R) * (x 0 + x 1), -x 1 + x 2), x 0 + x 1 - x 2)
  invFun y := ![y.1.2 + y.2, (↑v⁻¹ : R) * y.1.1 - y.1.2 - y.2, (↑v⁻¹ : R) * y.1.1 - y.2]
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Prod.fst_add, Pi.add_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · simp only [Prod.snd_add, Pi.add_apply]
      ring
  map_smul' r x := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv x := by
    have hvu : (↑v⁻¹ : R) * ((v : R) * (x 0 + x 1)) = x 0 + x 1 := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hvu]
      ring
    · dsimp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hvu]
      ring
  right_inv y := by
    have huv : (v : R) * (y.1.2 + y.2 + ((↑v⁻¹ : R) * y.1.1 - y.1.2 - y.2)) = y.1.1 := by
      have hsum : y.1.2 + y.2 + ((↑v⁻¹ : R) * y.1.1 - y.1.2 - y.2) = (↑v⁻¹ : R) * y.1.1 := by
        ring
      rw [hsum, ← mul_assoc, Units.mul_inv, one_mul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact huv
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      ring
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- Image of the first standard basis vector under `metabolicEquiv v`: `((v, 0), 1)`. -/
theorem metabolicEquiv_single_zero (v : Rˣ) :
    metabolicEquiv v (Pi.single 0 1) = (((v : R), 0), 1) := by
  simp [metabolicEquiv]

/-- Image of the second standard basis vector under `metabolicEquiv v`: `((v, -1), 1)`. -/
theorem metabolicEquiv_single_one (v : Rˣ) :
    metabolicEquiv v (Pi.single 1 1) = (((v : R), -1), 1) := by
  simp [metabolicEquiv]

/-- Image of the third standard basis vector under `metabolicEquiv v`: `((0, 1), -1)`. -/
theorem metabolicEquiv_single_two (v : Rˣ) :
    metabolicEquiv v (Pi.single 2 1) = ((0, 1), -1) := by
  simp [metabolicEquiv]

end MetabolicLinearEquiv

section FinThreeToProd

/-- Coordinate permutation `(Fin 3 → R) ≃ₗ[R] R × (R × R)` sending `z ↦ (z 0, (z 2, z 1))`,
identifying `diagThree u (-u) u` with `⟨u⟩ ⊕⊥ (⟨u⟩ ⊕⊥ ⟨-u⟩)`
(`\label{thm:hyp-planes-metabolic-identity}`). -/
def finThreeToProdEquiv (R : Type*) [Semiring R] : (Fin 3 → R) ≃ₗ[R] R × (R × R) where
  toFun z := (z 0, (z 2, z 1))
  invFun p := ![p.1, p.2.2, p.2.1]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  right_inv _ := rfl

/-- Evaluation of `finThreeToProdEquiv`: `finThreeToProdEquiv R z = (z 0, (z 2, z 1))`. -/
@[simp]
theorem finThreeToProdEquiv_apply {R : Type*} [Semiring R] (z : Fin 3 → R) :
    finThreeToProdEquiv R z = (z 0, (z 2, z 1)) := rfl

/-- `finThreeToProdEquiv R` sends `Pi.single 0 1` to `(1, (0, 0))`. -/
theorem finThreeToProdEquiv_single_zero (R : Type*) [Semiring R] :
    finThreeToProdEquiv R (Pi.single 0 1) = (1, (0, 0)) := by simp

/-- `finThreeToProdEquiv R` sends `Pi.single 1 1` to `(0, (0, 1))`. -/
theorem finThreeToProdEquiv_single_one (R : Type*) [Semiring R] :
    finThreeToProdEquiv R (Pi.single 1 1) = (0, (0, 1)) := by simp

end FinThreeToProd

section MetabolicSesq

variable {R : Type*} [CommRing R] [StarRing R]

/-- For every self-adjoint unit `v : Rˣ`, `metabolicEquiv v` pulls `H(1) ⊕⊥ ⟨v⟩` back to
`diagThree v (-v) v` (`\label{thm:hyp-planes-metabolic-identity}`). -/
theorem orthSumSesq_metabolicEquiv (v : Rˣ) (hv : IsSelfAdjoint (v : R)) (x y : Fin 3 → R) :
    LinearMap.orthSumSesq (hermitianHyperbolicForm (1 : R)) (rankOne (v : R))
        (metabolicEquiv v x) (metabolicEquiv v y) =
      diagThree (v : R) (-(v : R)) (v : R) x y := by
  dsimp only [metabolicEquiv]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.orthSumSesq_apply,
    hermitianHyperbolicForm_apply, rankOne_apply, diagThree_apply, star_one, star_mul, star_add,
    star_sub, star_neg, hv.star_eq]
  ring

/-- **Universal Metabolic Identity** (`H(1) ⊥ ⟨u⟩ ≃ ⟨u, -u, u⟩`): over any commutative star ring
`R` and for any self-adjoint unit `u : R`, `LinearMap.orthSumSesq (hermitianHyperbolicForm 1)
(rankOne u)` on `(R × R) × R` is explicitly `R`-isometric to `diagThree u (-u) u` on `Fin 3 → R`
(`\label{thm:hyp-planes-metabolic-identity}`). -/
theorem exists_orthSum_hyperbolic_rankOne_equiv_diagThree {u : R} (hu : IsUnit u)
    (hsa : IsSelfAdjoint u) :
    ∃ e : ((R × R) × R) ≃ₗ[R] (Fin 3 → R),
      ∀ p q : (R × R) × R,
        star (e p 0) * u * e q 0 + star (e p 1) * (-u) * e q 1 + star (e p 2) * u * e q 2 =
          LinearMap.orthSumSesq (hermitianHyperbolicForm (1 : R)) (rankOne u) p q := by
  rcases hu with ⟨v, rfl⟩
  refine ⟨(metabolicEquiv v).symm, fun p q ↦ ?_⟩
  have h := orthSumSesq_metabolicEquiv v hsa ((metabolicEquiv v).symm p) ((metabolicEquiv v).symm q)
  rw [(metabolicEquiv v).apply_symm_apply, (metabolicEquiv v).apply_symm_apply,
    diagThree_apply] at h
  exact h.symm

/-- `AreIsometric` formulation of the universal metabolic identity `H(1) ⊥ ⟨u⟩ ≃ ⟨u, -u, u⟩`
(`\label{thm:hyp-planes-metabolic-identity}`). -/
theorem areIsometric_orthSum_hyperbolic_rankOne {u : R} (hu : IsUnit u) (hsa : IsSelfAdjoint u) :
    AreIsometric
      (LinearMap.orthSumSesq (hermitianHyperbolicForm (1 : R)) (rankOne u))
      (diagThree u (-u) u) :=
  exists_orthSum_hyperbolic_rankOne_equiv_diagThree hu hsa

/-- Over any commutative star ring `R` and for any self-adjoint unit `u : R`,
`⟨u⟩ ⊕⊥ H(1)` is `R`-isometric to `⟨u⟩ ⊕⊥ (⟨u⟩ ⊕⊥ ⟨-u⟩)` on `R × (R × R)`
(`\label{thm:hyp-planes-metabolic-identity}`). -/
theorem areIsometric_rankOne_orthSum_hyperbolic {u : R} (hu : IsUnit u) (hsa : IsSelfAdjoint u) :
    AreIsometric
      (LinearMap.orthSumSesq (rankOne u) (hermitianHyperbolicForm (1 : R)))
      (LinearMap.orthSumSesq (rankOne u)
        (LinearMap.orthSumSesq (rankOne u) (rankOne (-u)))) := by
  have hswap :
      AreIsometric
        (LinearMap.orthSumSesq (rankOne u) (hermitianHyperbolicForm (1 : R)))
        (LinearMap.orthSumSesq (hermitianHyperbolicForm (1 : R)) (rankOne u)) := by
    refine ⟨LinearEquiv.prodComm R R (R × R), fun x y ↦ ?_⟩
    simp only [LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      LinearMap.orthSumSesq_apply]
    ring
  have hdiag :
      AreIsometric
        (diagThree u (-u) u)
        (LinearMap.orthSumSesq (rankOne u)
          (LinearMap.orthSumSesq (rankOne u) (rankOne (-u)))) := by
    refine ⟨finThreeToProdEquiv R, fun x y ↦ ?_⟩
    simp only [finThreeToProdEquiv_apply, LinearMap.orthSumSesq_apply, rankOne_apply,
      diagThree_apply]
    ring
  exact hswap.trans ((areIsometric_orthSum_hyperbolic_rankOne hu hsa).trans hdiag)

end MetabolicSesq

end MetabolicIdentity

/-! ### Failure of Rank-One Cancellation over Dyadic Rings and `GaussianInt` -/

section CancellationFailure

/-- If no involutive trace `StarAlgebra.starTrace z` is a unit in `R`, then for every unit `u : R`,
`hermitianHyperbolicForm 1` is *not* `R`-isometric to `rankOne u ⊕⊥ rankOne (-u)`
(`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem not_areIsometric_hyperbolic_orthSum_rankOne_of_trace_nonunit
    {R : Type*} [CommRing R] [StarRing R]
    (htr : ∀ z : R, ¬ IsUnit (StarAlgebra.starTrace z)) {u : R} (hu : IsUnit u) :
    ¬ AreIsometric
        (hermitianHyperbolicForm (1 : R))
        (LinearMap.orthSumSesq (rankOne u) (rankOne (-u))) := by
  intro h
  rcases h.symm with ⟨e, he⟩
  have h10 := he (1, 0) (1, 0)
  simp only [LinearMap.orthSumSesq_apply, rankOne_apply, star_one, star_zero, one_mul, mul_one,
    mul_zero, add_zero, hermitianHyperbolicForm_self] at h10
  exact htr (star (e (1, 0)).1 * (e (1, 0)).2) (h10 ▸ hu)

/-- **Jacobowitz §9 Sharpness Theorem (General Trace-Nonunit Form)**: over any commutative star
ring `R` satisfying `∀ z : R, ¬ IsUnit (StarAlgebra.starTrace z)`,
(a) `⟨1⟩ ⊕⊥ H(1)` is `R`-isometric to `⟨1⟩ ⊕⊥ (⟨1⟩ ⊕⊥ ⟨-1⟩)`, whereas
(b) `H(1)` is *not* `R`-isometric to `⟨1⟩ ⊕⊥ ⟨-1⟩`
(`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem rank_one_cancellation_counterexample_of_trace_nonunit
    {R : Type*} [CommRing R] [StarRing R]
    (htr : ∀ z : R, ¬ IsUnit (StarAlgebra.starTrace z)) :
    AreIsometric
        (LinearMap.orthSumSesq (rankOne (1 : R)) (hermitianHyperbolicForm (1 : R)))
        (LinearMap.orthSumSesq (rankOne (1 : R))
          (LinearMap.orthSumSesq (rankOne (1 : R)) (rankOne (-1 : R)))) ∧
      ¬ AreIsometric
          (hermitianHyperbolicForm (1 : R))
          (LinearMap.orthSumSesq (rankOne (1 : R)) (rankOne (-1 : R))) :=
  ⟨areIsometric_rankOne_orthSum_hyperbolic isUnit_one (IsSelfAdjoint.one R),
    not_areIsometric_hyperbolic_orthSum_rankOne_of_trace_nonunit htr isUnit_one⟩

/-- In `GaussianInt` (`ℤ[i]`), `StarAlgebra.starTrace z = 2 * (z.re : GaussianInt)` for every `z`
(`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem gaussianInt_starTrace_eq_two_mul_re (z : GaussianInt) :
    StarAlgebra.starTrace z = 2 * (z.re : GaussianInt) := by
  ext
  · simp only [StarAlgebra.starTrace_apply, Zsqrtd.re_add, Zsqrtd.re_star]
    change z.re + z.re = (2 : GaussianInt).re * (z.re : GaussianInt).re +
      (-1) * (2 : GaussianInt).im * (z.re : GaussianInt).im
    simp only [Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    ring
  · simp only [StarAlgebra.starTrace_apply, Zsqrtd.im_add, Zsqrtd.im_star, add_neg_cancel]
    change 0 = (2 : GaussianInt).re * (z.re : GaussianInt).im +
      (2 : GaussianInt).im * (z.re : GaussianInt).re
    simp

/-- Every diagonal value of `hermitianHyperbolicForm (1 : GaussianInt)` is divisible by `2` in
`GaussianInt` (`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem two_dvd_hermitianHyperbolicForm_self_gaussianInt (x : GaussianInt × GaussianInt) :
    (2 : GaussianInt) ∣ hermitianHyperbolicForm (1 : GaussianInt) x x := by
  rw [hermitianHyperbolicForm_self, gaussianInt_starTrace_eq_two_mul_re]
  exact dvd_mul_right 2 _

/-- `(2 : GaussianInt)` does not divide `(1 : GaussianInt)`
(`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem not_two_dvd_one_gaussianInt : ¬ ((2 : GaussianInt) ∣ (1 : GaussianInt)) := by
  rintro ⟨w, hw⟩
  have hre : (1 : GaussianInt).re = ((2 : GaussianInt) * w).re := congrArg Zsqrtd.re hw
  simp only [Zsqrtd.re_one, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hre
  omega

/-- In `GaussianInt`, `StarAlgebra.starTrace z` is never a unit
(`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem gaussianInt_not_isUnit_starTrace (z : GaussianInt) :
    ¬ IsUnit (StarAlgebra.starTrace z) := by
  intro hu
  have hdvd1 : StarAlgebra.starTrace z ∣ (1 : GaussianInt) := hu.dvd
  have hdvd2 : (2 : GaussianInt) ∣ StarAlgebra.starTrace z := by
    rw [gaussianInt_starTrace_eq_two_mul_re]
    exact dvd_mul_right 2 _
  exact not_two_dvd_one_gaussianInt (dvd_trans hdvd2 hdvd1)

/-- **Concrete Failure of Rank-One Cancellation over `ℤ[i]`** (Jacobowitz 1962, §9): over
`GaussianInt`, `⟨1⟩ ⊕⊥ H(1)` is `ℤ[i]`-isometric to `⟨1⟩ ⊕⊥ (⟨1⟩ ⊕⊥ ⟨-1⟩)`, whereas `H(1)` is
*not* `ℤ[i]`-isometric to `⟨1⟩ ⊕⊥ ⟨-1⟩` (`\label{thm:hyp-planes-cancellation-failure}`). -/
theorem gaussianInt_rank_one_cancellation_counterexample :
    AreIsometric
        (LinearMap.orthSumSesq
          (rankOne (1 : GaussianInt)) (hermitianHyperbolicForm (1 : GaussianInt)))
        (LinearMap.orthSumSesq (rankOne (1 : GaussianInt))
          (LinearMap.orthSumSesq (rankOne (1 : GaussianInt)) (rankOne (-1 : GaussianInt)))) ∧
      ¬ AreIsometric
          (hermitianHyperbolicForm (1 : GaussianInt))
          (LinearMap.orthSumSesq (rankOne (1 : GaussianInt)) (rankOne (-1 : GaussianInt))) :=
  rank_one_cancellation_counterexample_of_trace_nonunit gaussianInt_not_isUnit_starTrace

end CancellationFailure

end HermitianLattices.HyperbolicPlanes

end
