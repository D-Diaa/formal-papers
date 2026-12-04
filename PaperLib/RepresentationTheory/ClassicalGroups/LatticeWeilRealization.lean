module

public import PaperLib.RepresentationTheory.ClassicalGroups.BargmannFockTransform
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Finite-Ring Self-Dual Lattice Realization and Spherical Siegel Section
Algebraic and finite-ring model of the unramified non-archimedean self-dual lattice realization
of the unitary Weil representation over commutative rings `R` and unramified quadratic ring
extensions `QuadraticAlgebra R a b` (modelling finite quotients of unramified local lattices).
Covers trace-character primitivity, Hermitian Pontryagin lattice duality, Siegel parabolic and
Fourier Weil operators, self-dual lattice fixation, spherical Siegel sections, unitary orbit
factorization, and Bargmann-Fock intertwining.
## References
* A. Weil (1964), *Sur certains groupes d'opérateurs unitaires*, Acta Math. **111**, 143–211.
* G. Lion and M. Vergne (1980), *The Weil Representation, Maslov Index and Theta Series*,
  Progr. Math. **6**, Birkhäuser, Part I, Sec. 1.6–1.7.
-/

@[expose] public section

open ClassicalGroups.BargmannFockTransform
open scoped Matrix BigOperators ComplexConjugate ClassicalGroups.BargmannFockTransform

namespace ClassicalGroups.LatticeWeilRealization

/-! ### Hermitian Signatures and Relative Split Rank -/
/-- Signature pair `(p, q)` of a nondegenerate Hermitian form of ambient dimension `p + q`. -/
@[scoped ext] structure HermitianSignaturePair where
  /-- Multiplicity `p` of positive-norm orthogonal basis vectors. -/
  posRank : ℕ
  /-- Multiplicity `q` of negative-norm orthogonal basis vectors. -/
  negRank : ℕ
/-- Indefinite Hermitian signature `(3, 2)` in ambient Hermitian dimension `m = 5`. -/
def indefiniteRankFiveSignature : HermitianSignaturePair := { posRank := 3, negRank := 2 }
/-- Indefinite Hermitian signature `(6, 4)` in ambient Hermitian dimension `m = 10`. -/
def indefiniteRankTenSignature : HermitianSignaturePair := { posRank := 6, negRank := 4 }
/-- Ambient Hermitian dimension `m = p + q` of a signature pair `(p, q)`. -/
def ambientHermitianDim (sig : HermitianSignaturePair) : ℕ := sig.posRank + sig.negRank
/-- Evaluation of `ambientHermitianDim` on an explicit signature constructor. -/
@[scoped simp] theorem ambientHermitianDim_mk (p q : ℕ) :
    ambientHermitianDim { posRank := p, negRank := q } = p + q := rfl
/-- Relative split rank `min p q` (Witt index) of a Hermitian signature `(p, q)`. -/
def relativeSplitRank (sig : HermitianSignaturePair) : ℕ := min sig.posRank sig.negRank
/-- Evaluation of `relativeSplitRank` on an explicit signature constructor. -/
@[scoped simp] theorem relativeSplitRank_mk (p q : ℕ) :
    relativeSplitRank { posRank := p, negRank := q } = min p q := rfl
/-- Ambient dimension and relative split rank for the rank-5 and rank-10 signature pairs. -/
theorem indefiniteSignature_dim_and_splitRank : ambientHermitianDim indefiniteRankFiveSignature = 5
    ∧ relativeSplitRank indefiniteRankFiveSignature = 2 ∧ ambientHermitianDim
    indefiniteRankTenSignature = 10 ∧ relativeSplitRank indefiniteRankTenSignature = 4 := by decide
/-- Canonical quasi-split Hermitian signature `(⌈m / 2⌉, ⌊m / 2⌋)` in ambient dimension `m`. -/
def quasiSplitSignature (m : ℕ) : HermitianSignaturePair := ⟨(m + 1) / 2, m / 2⟩
/-- Relative split rank `⌊m / 2⌋` of a quasi-split unitary group `U(m)`. -/
def quasiSplitRelativeRank (m : ℕ) : ℕ := m / 2
/-- Ambient dimension `m` and relative split rank `⌊m / 2⌋` of `quasiSplitSignature m`. -/
theorem quasiSplitSignature_dim_and_rank (m : ℕ) : ambientHermitianDim (quasiSplitSignature m) = m
    ∧ relativeSplitRank (quasiSplitSignature m) = quasiSplitRelativeRank m := by
  simp only [ambientHermitianDim, relativeSplitRank, quasiSplitSignature, quasiSplitRelativeRank]
  omega
/-- Twice the relative split rank never exceeds `m`, with Witt remainder `p - q` when `q ≤ p`. -/
theorem wittDecomposition_ambientHermitianDim (sig : HermitianSignaturePair) (hle : sig.negRank ≤
    sig.posRank) : 2 * relativeSplitRank sig ≤ ambientHermitianDim sig ∧ 2 * relativeSplitRank sig
    + (sig.posRank - sig.negRank) = ambientHermitianDim sig := by
  simp only [relativeSplitRank, ambientHermitianDim]
  omega
/-- For ambient dimension `m ≥ 2`, the relative split rank `min p q` is strictly less than `m`. -/
theorem relativeSplitRank_lt_ambientHermitianDim (sig : HermitianSignaturePair) (hm : 2 ≤
    ambientHermitianDim sig) : relativeSplitRank sig < ambientHermitianDim sig := by
  simp only [relativeSplitRank, ambientHermitianDim] at hm ⊢
  omega
/-- For `m ≥ 1`, `⌊m / 2⌋ < m`, and when `Even m`, `quasiSplitSignature m = (m / 2, m / 2)`. -/
theorem quasiSplitRelativeRank_lt_and_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    quasiSplitRelativeRank m < m ∧ (quasiSplitSignature m).posRank = m / 2 ∧ (quasiSplitSignature
    m).negRank = m / 2 := by
  rcases heven with ⟨k, rfl⟩
  dsimp only [quasiSplitRelativeRank, quasiSplitSignature]
  omega
/-- Relative split rank `r` of the split skew-Hermitian unitary group `U(r, r)`. -/
theorem relativeSplitRank_skewHermitianPartner (r : ℕ) :
    relativeSplitRank { posRank := r, negRank := r } = r := min_self r
/-! ### Unramified Quadratic Ring Extensions and Nondegenerate Trace Pairings -/
/-- A quadratic extension `QuadraticAlgebra R a b` is unramified when `discr a b` is a unit. -/
def IsUnramifiedQuadratic (R : Type*) [CommRing R] (a b : R) : Prop :=
  IsUnit (QuadraticAlgebra.discr a b)
/-- Over `ZMod 9`, the quadratic extension `X² + 7` (`a = -7, b = 0`) is unramified. -/
theorem isUnramifiedQuadratic_zmodNine_negSeven_zero : IsUnramifiedQuadratic (ZMod 9) (-7) 0 := by
  rw [IsUnramifiedQuadratic, QuadraticAlgebra.discr_def]
  exact IsUnit.of_mul_eq_one (8 : ZMod 9) (by decide)
/-- Over `ZMod 25`, the quadratic extension `X² - 8` (`a = 8, b = 0`) is unramified. -/
theorem isUnramifiedQuadratic_zmodTwentyFive_eight_zero : IsUnramifiedQuadratic (ZMod 25) 8 0 := by
  rw [IsUnramifiedQuadratic, QuadraticAlgebra.discr_def]
  exact IsUnit.of_mul_eq_one (18 : ZMod 25) (by decide)
private theorem isUnramifiedQuadratic_zmodTwentySeven_negOne_zero :
    IsUnramifiedQuadratic (ZMod 27) (-1) 0 := by
  rw [IsUnramifiedQuadratic, QuadraticAlgebra.discr_def]
  exact IsUnit.of_mul_eq_one (20 : ZMod 27) (by decide)
/-- Scoped `Fintype` instance on `QuadraticAlgebra R a b` transported from `R × R`. -/
scoped instance instFintypeQuadraticAlgebra {R : Type*} [Fintype R] (a b : R) : Fintype
    (QuadraticAlgebra R a b) := Fintype.ofEquiv (R × R) (QuadraticAlgebra.equivProd a b).symm
/-- Scoped `Finite` instance on `QuadraticAlgebra R a b` transported from `R × R`. -/
scoped instance instFiniteQuadraticAlgebra {R : Type*} [Finite R] (a b : R) : Finite
    (QuadraticAlgebra R a b) := Finite.of_equiv (R × R) (QuadraticAlgebra.equivProd a b).symm
section QuadraticTrace
variable {R : Type*} [CommRing R] {a b : R}
private theorem star_base_smul (c : R) (z : QuadraticAlgebra R a b) :
    star (c • z) = c • star z := by
  ext
  · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      smul_eq_mul]
    ring
  · simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.im_smul, smul_eq_mul]
    ring
/-- Symmetric `R`-bilinear trace pairing `(z, w) ↦ tr_{E/R}(star z * w)`. -/
def quadraticTracePairing (z w : QuadraticAlgebra R a b) : R := QuadraticAlgebra.trace (star z * w)
/-- Symmetry of `quadraticTracePairing` over any commutative base ring `R`. -/
theorem quadraticTracePairing_symm (z w : QuadraticAlgebra R a b) : quadraticTracePairing w z =
    quadraticTracePairing z w := by
  rw [quadraticTracePairing, show star w * z = star (star z * w) by
    rw [star_mul, star_star, mul_comm], QuadraticAlgebra.trace_star]
  rfl
private theorem smul_eq_zero_of_mul_quadraticTracePairing_eq_zero (hunr : IsUnramifiedQuadratic R a
    b) (c : R) (w : QuadraticAlgebra R a b) (h : ∀ z : QuadraticAlgebra R a b, c *
    quadraticTracePairing z w = 0) : c • w = 0 := by
  rcases hunr.exists_left_inv with ⟨u, hu⟩
  rcases w with ⟨wre, wim⟩
  have h1 : c * QuadraticAlgebra.trace (⟨wre, wim⟩ : QuadraticAlgebra R a b) = 0 := by
    simpa only [quadraticTracePairing, star_one, one_mul] using h 1
  have homega : c * QuadraticAlgebra.trace (QuadraticAlgebra.omega * (⟨wre, wim⟩ : QuadraticAlgebra
    R a b)) = 0 := by
    simpa only [quadraticTracePairing, star_star] using h (star QuadraticAlgebra.omega)
  rw [QuadraticAlgebra.omega_mul_mk] at homega
  simp only [QuadraticAlgebra.trace_def] at h1 homega
  have hre_d : QuadraticAlgebra.discr a b * (c * wre) = 0 := by
    rw [QuadraticAlgebra.discr_def]
    linear_combination (2 * a + b ^ 2) * h1 - b * homega
  have him_d : QuadraticAlgebra.discr a b * (c * wim) = 0 := by
    rw [QuadraticAlgebra.discr_def]
    linear_combination 2 * homega - b * h1
  ext
  · have hre : c * wre = 0 := by rw [← one_mul (c * wre), ← hu, mul_assoc, hre_d, mul_zero]
    simpa only [QuadraticAlgebra.re_smul, smul_eq_mul, QuadraticAlgebra.re_zero] using hre
  · have him : c * wim = 0 := by rw [← one_mul (c * wim), ← hu, mul_assoc, him_d, mul_zero]
    simpa only [QuadraticAlgebra.im_smul, smul_eq_mul, QuadraticAlgebra.im_zero] using him
private theorem eq_zero_of_quadraticTracePairing_eq_zero (hunr : IsUnramifiedQuadratic R a b) (w :
    QuadraticAlgebra R a b) (h : ∀ z, quadraticTracePairing z w = 0) : w = 0 := by
  simpa only [one_smul] using smul_eq_zero_of_mul_quadraticTracePairing_eq_zero hunr 1 w
    fun z ↦ (one_mul (quadraticTracePairing z w)).trans (h z)
/-- Additive character `ψ ∘ tr_{E/R}` on `QuadraticAlgebra R a b` lifted from `ψ : AddChar R ℂ`. -/
def traceAddChar (ψ : AddChar R ℂ) : AddChar (QuadraticAlgebra R a b) ℂ :=
  ψ.compAddMonoidHom (QuadraticAlgebra.trace (R := R) (a := a) (b := b)).toAddMonoidHom
/-- Pointwise evaluation of `traceAddChar`. -/
@[scoped simp] theorem traceAddChar_apply (ψ : AddChar R ℂ) (z : QuadraticAlgebra R a b) :
    traceAddChar ψ z = ψ (QuadraticAlgebra.trace z) := rfl
private theorem traceAddChar_star (ψ : AddChar R ℂ) (z : QuadraticAlgebra R a b) :
    traceAddChar ψ (star z) = traceAddChar ψ z := by
  simp only [traceAddChar_apply, QuadraticAlgebra.trace_star]
/-- Primitivity transfer from `ψ : AddChar R ℂ` to `traceAddChar ψ` on an unramified extension. -/
theorem isPrimitive_traceAddChar {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) : (traceAddChar (a := a) (b := b) ψ).IsPrimitive := by
  intro w hw hshift
  apply hw (eq_zero_of_quadraticTracePairing_eq_zero hunr w fun z ↦ ?_)
  by_contra htr
  apply hψ htr
  ext s
  have eval_s := DFunLike.congr_fun hshift (s • star z)
  simp only [AddChar.mulShift_apply, traceAddChar_apply, one_apply] at eval_s
  rw [show QuadraticAlgebra.trace (w * (s • star z)) = s * quadraticTracePairing z w by
    rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm w (star z)]
    rfl] at eval_s
  simpa only [AddChar.mulShift_apply, one_apply, mul_comm] using eval_s
end QuadraticTrace
/-! ### Hermitian Moment Matrices, Polar Dual Lattices, and Exact Cardinality Duality -/
section HermitianMatrices
variable {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- Single-vector `E`-valued Hermitian inner product `vᴴ H w` on `Fin m → E`. -/
def hermitianInnerProduct (H : Matrix (Fin m) (Fin m) E) (v w : Fin m → E) : E :=
  dotProduct (star v) (H *ᵥ w)
private theorem hermitianInnerProduct_single_left [DecidableEq (Fin m)] (H : Matrix (Fin m) (Fin m)
    E) (i : Fin m) (z : E) (y : Fin m → E) : hermitianInnerProduct H (Pi.single i z) y = star z *
    (H *ᵥ y) i := by
  simp only [hermitianInnerProduct, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hjne ↦ by
    simp only [Pi.star_apply, Pi.single_eq_of_ne hjne, star_zero, zero_mul])
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ i)))]
  simp only [Pi.star_apply, Pi.single_eq_same]
/-- Conjugate symmetry of `hermitianInnerProduct` for a Hermitian matrix `H`. -/
theorem star_hermitianInnerProduct {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) (v w : Fin m
    → E) : star (hermitianInnerProduct H v w) = hermitianInnerProduct H w v := by
  simp only [hermitianInnerProduct, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show star (H j i) = H i j by rw [← Matrix.conjTranspose_apply, hH.eq]]
  ring
/-- Rank-`r` `E`-valued Hermitian moment matrix `⟨x, y⟩_H = xᴴ * H * y`. -/
def hermitianMomentMatrix (H : Matrix (Fin m) (Fin m) E) (x y : Matrix (Fin m) (Fin r) E) : Matrix
    (Fin r) (Fin r) E := xᴴ * H * y
private theorem hermitianMomentMatrix_apply (H : Matrix (Fin m) (Fin m) E) (x y : Matrix (Fin m)
    (Fin r) E) (j₁ j₂ : Fin r) : hermitianMomentMatrix H x y j₁ j₂ = hermitianInnerProduct H (fun i
    ↦ x i j₁) (fun i ↦ y i j₂) := by
  simp only [hermitianMomentMatrix, hermitianInnerProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Conjugate-transpose symmetry `(⟨x, y⟩_H)ᴴ = ⟨y, x⟩_H` when `H` is Hermitian. -/
theorem hermitianMomentMatrix_conjTranspose {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) (x
    y : Matrix (Fin m) (Fin r) E) :
    (hermitianMomentMatrix H x y)ᴴ = hermitianMomentMatrix H y x := by
  simp only [hermitianMomentMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]
private theorem trace_hermitianMomentMatrix_eq_sum_cols (H : Matrix (Fin m) (Fin m) E) (x y :
    Matrix (Fin m) (Fin r) E) : Matrix.trace (hermitianMomentMatrix H x y) = ∑ j : Fin r,
    hermitianInnerProduct H (fun i ↦ x i j) (fun i ↦ y i j) :=
  Finset.sum_congr rfl fun j _ ↦ hermitianMomentMatrix_apply H x y j j
end HermitianMatrices
section HermitianDuality
variable {R : Type*} [CommRing R] {a b : R} {m r : ℕ} {ψ : AddChar R ℂ} {H : Matrix (Fin m) (Fin m)
  (QuadraticAlgebra R a b)}
private def vecPairCharLeft (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b))
    (y : Fin m → QuadraticAlgebra R a b) : AddChar (Fin m → QuadraticAlgebra R a b) ℂ where
  toFun x := traceAddChar ψ (hermitianInnerProduct H x y)
  map_zero_eq_one' := by
    simp only [hermitianInnerProduct, star_zero, zero_dotProduct, AddChar.map_zero_eq_one]
  map_add_eq_mul' x₁ x₂ := by
    simp only [hermitianInnerProduct, star_add, add_dotProduct, AddChar.map_add_eq_mul]
/-- Polar dual lattice `L^* = { y ∈ E^m | ∀ x ∈ L, ψ(tr_{E/R}(⟨x, y⟩_H)) = 1 }`. -/
def dualLattice (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b)) (L :
    Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) : Submodule
    (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b) :=
  ⟨⟨⟨{ y | ∀ x ∈ L, traceAddChar ψ (hermitianInnerProduct H x y) = 1 },
    fun {y₁ y₂} hy₁ hy₂ x hx ↦ by
      change traceAddChar ψ (hermitianInnerProduct H x (y₁ + y₂)) = 1
      have h1 : traceAddChar ψ (hermitianInnerProduct H x y₁) = 1 := hy₁ x hx
      have h2 : traceAddChar ψ (hermitianInnerProduct H x y₂) = 1 := hy₂ x hx
      simp only [hermitianInnerProduct, Matrix.mulVec_add, dotProduct_add,
        AddChar.map_add_eq_mul] at h1 h2 ⊢
      rw [h1, h2, mul_one]⟩,
    fun x _ ↦ by
      simp only [hermitianInnerProduct, Matrix.mulVec_zero, dotProduct_zero,
        AddChar.map_zero_eq_one]⟩,
    fun c y hy x hx ↦ by
      change traceAddChar ψ (hermitianInnerProduct H x (c • y)) = 1
      have hsmul : hermitianInnerProduct H x (c • y) = hermitianInnerProduct H (star c • x) y := by
        simp only [hermitianInnerProduct, Matrix.mulVec_smul, dotProduct_smul, star_smul, star_star,
          smul_dotProduct]
      rw [hsmul]
      exact hy (star c • x) (L.smul_mem (star c) hx)⟩
/-- Membership criterion for `dualLattice`. -/
theorem mem_dualLattice_iff (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra R a b)) (L : Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a
    b)) (y : Fin m → QuadraticAlgebra R a b) : y ∈ dualLattice ψ H L ↔ ∀ x ∈ L, traceAddChar ψ
    (hermitianInnerProduct H x y) = 1 := Iff.rfl
private theorem le_dualLattice_dualLattice (ψ : AddChar R ℂ) (hH : H.IsHermitian) (L : Submodule
    (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) : L ≤ dualLattice ψ H (dualLattice ψ
    H L) := fun x hx y hy ↦ by
  rw [← traceAddChar_star, star_hermitianInnerProduct hH]
  exact hy x hx
/-- Self-duality predicate `L^* = L` for an `E`-lattice in `Fin m → QuadraticAlgebra R a b`. -/
def IsSelfDualLattice (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b)) (L :
    Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) : Prop :=
  dualLattice ψ H L = L
private theorem eq_zero_of_hermitianTraceChar_eq_one (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hdet : IsUnit H.det) (y : Fin m → QuadraticAlgebra R a b) (hy : ∀
    x, traceAddChar ψ (hermitianInnerProduct H x y) = 1) : y = 0 := by
  have hprim := isPrimitive_traceAddChar (a := a) (b := b) hψ hunr
  have hHy : H *ᵥ y = 0 := funext fun i ↦ by
    by_contra hne
    apply hprim hne
    ext z
    have hspec := hy (Pi.single i (star z))
    rw [hermitianInnerProduct_single_left, star_star, mul_comm] at hspec
    simpa only [AddChar.mulShift_apply, one_apply] using hspec
  rw [← Matrix.one_mulVec y, ← Matrix.nonsing_inv_mul H hdet, ← Matrix.mulVec_mulVec, hHy,
    Matrix.mulVec_zero]
private theorem eq_zero_of_momentTraceChar_eq_one (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hdet : IsUnit H.det) (y : Matrix (Fin m) (Fin r)
    (QuadraticAlgebra R a b)) (hy : ∀ x, traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H x
    y)) = 1) : y = 0 := by
  refine Matrix.ext fun i j₀ ↦ congr_fun
    (eq_zero_of_hermitianTraceChar_eq_one hψ hunr hdet (fun k ↦ y k j₀) fun v ↦ ?_) i
  let x₀ : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) := fun k j ↦ if j = j₀ then v k else 0
  have hspec := hy x₀
  rw [trace_hermitianMomentMatrix_eq_sum_cols, Finset.sum_eq_single j₀] at hspec
  · simpa only [x₀, ↓reduceIte] using hspec
  · intro j _ hjne
    have hz : (fun k ↦ x₀ k j) = 0 := funext fun k ↦ by
      simp only [x₀, hjne, ↓reduceIte, Pi.zero_apply]
    rw [hz]
    simp only [hermitianInnerProduct, star_zero, zero_dotProduct]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀))
private theorem ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q)
    (x y : α) : (if P then x else y) = if Q then x else y := by
  split_ifs with hp hq hq
  · rfl
  · exact False.elim (hq (h.mp hp))
  · exact False.elim (hp (h.mpr hq))
  · rfl
private theorem fintype_char_sum_eq_ite {G : Type*} [AddCommGroup G] [Fintype G] (θ : AddChar G ℂ) :
    (∑ y : G, θ y) = (by classical exact if ∀ y, θ y = 1 then (Fintype.card G : ℂ) else 0) := by
  classical
  rw [AddChar.sum_eq_ite θ]
  exact ite_eq_ite_of_iff ⟨fun h0 y ↦ by rw [h0, AddChar.zero_apply], DFunLike.ext θ 0⟩ _ _
private theorem addSubgroup_char_sum_eq_ite {G : Type*} [AddCommGroup G] [Fintype G]
    (A : AddSubgroup G) [DecidablePred (· ∈ A)] (θ : AddChar G ℂ) :
    (∑ x : G with x ∈ A, θ x) =
      (by classical exact if ∀ x ∈ A, θ x = 1 then (Nat.card A : ℂ) else 0) := by
  classical
  split_ifs with htriv
  · rw [Finset.sum_congr rfl fun x hx ↦ htriv x (Finset.mem_filter.mp hx).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hc : (Finset.univ.filter (· ∈ A)).card = Nat.card A := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter (· ∈ A))]
      exact fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc]
  · push Not at htriv
    rcases htriv with ⟨x₀, hx₀, hne⟩
    have hsh : (∑ x : G with x ∈ A, θ x) = θ x₀ * ∑ x : G with x ∈ A, θ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ x - x₀)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          A.sub_mem (Finset.mem_filter.mp hx).2 hx₀⟩)
        (fun _ _ _ _ h ↦ sub_left_injective h)
        (fun y hy ↦ ⟨y + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          A.add_mem (Finset.mem_filter.mp hy).2 hx₀⟩, add_sub_cancel_right y x₀⟩)
        fun x _ ↦ by rw [← AddChar.map_add_eq_mul, add_sub_cancel]
    have hz : (1 - θ x₀) * ∑ x : G with x ∈ A, θ x = 0 := by rw [sub_mul, one_mul, ← hsh, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left fun h1 ↦ hne (sub_eq_zero.mp h1).symm
/-- Exact Pontryagin annihilator cardinality law `|L| * |L^*| = |E^m|`. -/
theorem card_mul_card_dualLattice_eq [Fintype R] (hψ : ψ.IsPrimitive)
    (hunr : IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det)
    (L : Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) :
    Nat.card L * Nat.card (dualLattice ψ H L) =
      Fintype.card (Fin m → QuadraticAlgebra R a b) := by
  classical
  have hinner1 : ∀ y, (∑ x with x ∈ L.toAddSubgroup, traceAddChar ψ (hermitianInnerProduct H x y)) =
      if y ∈ dualLattice ψ H L then (Nat.card L : ℂ) else 0 := fun y ↦ by
    have hs : (∑ x with x ∈ L.toAddSubgroup, traceAddChar ψ (hermitianInnerProduct H x y)) =
        ∑ x with x ∈ L.toAddSubgroup, vecPairCharLeft ψ H y x := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hs, addSubgroup_char_sum_eq_ite L.toAddSubgroup (vecPairCharLeft ψ H y)]
    exact ite_eq_ite_of_iff ⟨fun h1 x hx ↦ h1 x hx, fun h2 x hx ↦ h2 x hx⟩ _ _
  have hway1 : (∑ y, ∑ x with x ∈ L.toAddSubgroup, traceAddChar ψ (hermitianInnerProduct H x y)) =
      (Nat.card L : ℂ) * (Nat.card (dualLattice ψ H L) : ℂ) := by
    simp_rw [hinner1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [show ((Finset.univ.filter (· ∈ dualLattice ψ H L)).card : ℂ) =
      (Nat.card (dualLattice ψ H L) : ℂ) from congr_arg Nat.cast (by
        rw [Nat.card_eq_fintype_card,
          Fintype.card_of_subtype (Finset.univ.filter (· ∈ dualLattice ψ H L))]
        exact fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  have hinner2 : ∀ x, (∑ y, traceAddChar ψ (hermitianInnerProduct H x y)) =
      if x = 0 then (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℂ) else 0 := fun x ↦ by
    have hsum : (∑ y, traceAddChar ψ (hermitianInnerProduct H x y)) =
        ∑ y, vecPairCharLeft ψ H x y := Finset.sum_congr rfl fun y _ ↦ by
      rw [← traceAddChar_star, star_hermitianInnerProduct hH]
      rfl
    rw [hsum, fintype_char_sum_eq_ite (vecPairCharLeft ψ H x)]
    refine ite_eq_ite_of_iff
      ⟨eq_zero_of_hermitianTraceChar_eq_one hψ hunr hdet x, fun hx0 y ↦ ?_⟩ _ _
    rw [hx0]
    simp only [hermitianInnerProduct, Matrix.mulVec_zero, dotProduct_zero, AddChar.map_zero_eq_one]
  have hway2 : (∑ x with x ∈ L.toAddSubgroup, ∑ y, traceAddChar ψ (hermitianInnerProduct H x y)) =
    (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℂ) := by
    simp_rw [hinner2]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, Submodule.mem_toAddSubgroup, zero_mem, and_self,
      ↓reduceIte]
  refine Nat.cast_injective (R := ℂ) ?_
  push_cast
  rw [← hway1, ← Finset.sum_comm, hway2]
/-- Exact Pontryagin double-dual law `(L^*)^* = L` on finite unramified Hermitian lattices. -/
theorem dualLattice_dualLattice [Finite R] (hψ : ψ.IsPrimitive) (hunr : IsUnramifiedQuadratic R a
    b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (L : Submodule (QuadraticAlgebra R a b) (Fin m →
    QuadraticAlgebra R a b)) : dualLattice ψ H (dualLattice ψ H L) = L := by
  classical
  cases nonempty_fintype R
  have hcard1 := card_mul_card_dualLattice_eq hψ hunr hH hdet L
  have hcard2 := card_mul_card_dualLattice_eq hψ hunr hH hdet (dualLattice ψ H L)
  have heqCard : Nat.card (dualLattice ψ H (dualLattice ψ H L)).toAddSubgroup = Nat.card
    L.toAddSubgroup := by
    change Nat.card (dualLattice ψ H (dualLattice ψ H L)) = Nat.card L
    apply Nat.mul_left_cancel (Nat.card_pos (α := dualLattice ψ H L))
    rw [hcard2, ← hcard1, mul_comm]
  have hsub := AddSubgroup.eq_of_le_of_card_ge (le_dualLattice_dualLattice ψ hH L)
    (le_of_eq heqCard)
  ext x
  exact (SetLike.ext_iff.mp hsub x).symm
end HermitianDuality
/-! ### Lattice Bruhat–Schwartz Indicators and Oscillatory Weil Operators -/
section WeilOperators
variable {R : Type*} [CommRing R] {a b : R} {m r : ℕ} {ψ : AddChar R ℂ} {H : Matrix (Fin m) (Fin m)
  (QuadraticAlgebra R a b)}
private def matrixColEquiv {α : Type*} (m r : ℕ) : Matrix (Fin m) (Fin r) α ≃ (Fin r → Fin m → α)
    :=
  ⟨fun x j i ↦ x i j, fun f i j ↦ f j i, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Multi-column `E`-lattice `L^r ≤ Matrix (Fin m) (Fin r) E` of columnwise `L`-valued matrices. -/
def multiLattice {E : Type*} [CommRing E] (r : ℕ) (L : Submodule E (Fin m → E)) : Submodule E
    (Matrix (Fin m) (Fin r) E) :=
  ⟨⟨⟨{ x | ∀ j : Fin r, (fun i ↦ x i j) ∈ L }, fun hx hy j ↦ L.add_mem (hx j) (hy j)⟩,
    fun _ ↦ L.zero_mem⟩, fun c _ hx j ↦ L.smul_mem c (hx j)⟩
/-- Columnwise membership characterization of `multiLattice`. -/
theorem mem_multiLattice_iff {E : Type*} [CommRing E] (r : ℕ) (L : Submodule E (Fin
    m → E)) (x : Matrix (Fin m) (Fin r) E) : x ∈ multiLattice r L ↔ ∀ j : Fin r, (fun i ↦ x i j) ∈
    L := Iff.rfl
private theorem mul_mem_multiLattice {E : Type*} [CommRing E] {r : ℕ} (L : Submodule E (Fin m → E))
    {x : Matrix (Fin m) (Fin r) E} (hx : x ∈ multiLattice r L) (A : Matrix (Fin r) (Fin r) E) : x *
    A ∈ multiLattice r L := fun j ↦ by
  have hcol : (fun i ↦ (x * A) i j) = ∑ k : Fin r, A k j • (fun i ↦ x i k) := funext fun i ↦ by
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hcol]
  exact Submodule.sum_mem L fun k _ ↦ L.smul_mem (A k j) (hx k)
/-- Characteristic indicator function `1_{L^r} : Matrix (Fin m) (Fin r) E → ℂ` of `L^r`. -/
noncomputable def latticeIndicator {E : Type*} [CommRing E] (r : ℕ) (L : Submodule E (Fin m → E))
    (x : Matrix (Fin m) (Fin r) E) : ℂ := by classical exact if x ∈ multiLattice r L then 1 else 0
/-- The characteristic indicator `latticeIndicator r L` takes value `1` at `0`. -/
@[scoped simp] theorem latticeIndicator_zero {E : Type*} [CommRing E] (r : ℕ) (L : Submodule E (Fin
    m → E)) : latticeIndicator r L (0 : Matrix (Fin m) (Fin r) E) = 1 := by
  classical simp only [latticeIndicator, zero_mem, ↓reduceIte]
private theorem latticeIndicator_of_mem {E : Type*} [CommRing E] {r : ℕ} {L : Submodule E (Fin m →
    E)} {x : Matrix (Fin m) (Fin r) E} (hx : x ∈ multiLattice r L) : latticeIndicator r L x = 1 :=
  by classical simp only [latticeIndicator, hx, ↓reduceIte]
private theorem latticeIndicator_of_notMem {E : Type*} [CommRing E] {r : ℕ} {L : Submodule E (Fin m
    → E)} {x : Matrix (Fin m) (Fin r) E} (hx : x ∉ multiLattice r L) : latticeIndicator r L x = 0
    := by classical simp only [latticeIndicator, hx, ↓reduceIte]
private theorem latticeIndicator_eq_prod_cols {E : Type*} [CommRing E] (r : ℕ) (L : Submodule E
    (Fin m → E)) (x : Matrix (Fin m) (Fin r) E) : latticeIndicator r L x = ∏ j : Fin r, (by
    classical exact if (fun i ↦ x i j) ∈ L then (1 : ℂ) else 0) := by
  classical
  by_cases hx : x ∈ multiLattice r L
  · rw [latticeIndicator_of_mem hx]
    exact (Finset.prod_eq_one fun j _ ↦ by simp only [hx j, ↓reduceIte]).symm
  · rw [latticeIndicator_of_notMem hx]
    rw [mem_multiLattice_iff] at hx
    push Not at hx
    rcases hx with ⟨j₀, hj₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])).symm
/-- Algebraic unitary subgroup `U(H) ≤ GL_m(E)` preserving a Hermitian Gram matrix `H`. -/
def hermitianUnitarySubgroup {E : Type*} [CommRing E] [StarRing E] (H : Matrix (Fin m) (Fin m) E) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) E) :=
  ⟨⟨⟨{ g : Matrix.GeneralLinearGroup (Fin m) E | g.valᴴ * H * g.val = H },
    fun {g₁ g₂} hg₁ hg₂ ↦ by
      change (g₁.val * g₂.val)ᴴ * H * (g₁.val * g₂.val) = H
      rw [show (g₁.val * g₂.val)ᴴ * H * (g₁.val * g₂.val) =
        g₂.valᴴ * (g₁.valᴴ * H * g₁.val) * g₂.val by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hg₁, hg₂]⟩,
    by simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]⟩,
    fun {g} hg ↦ by
      change g.invᴴ * H * g.inv = H
      nth_rw 1 [← hg]
      rw [show g.invᴴ * (g.valᴴ * H * g.val) * g.inv = (g.val * g.inv)ᴴ * H * (g.val * g.inv) by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], g.val_inv]
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
/-- Unitary stabilizer subgroup `U(L) ≤ GL_m(E)` of an `E`-submodule `L` preserving `H`. -/
def latticeUnitarySubgroup {E : Type*} [CommRing E] [StarRing E] (H : Matrix (Fin m) (Fin m) E) (L
    : Submodule E (Fin m → E)) : Subgroup (Matrix.GeneralLinearGroup (Fin m) E) :=
  ⟨⟨⟨{ g : Matrix.GeneralLinearGroup (Fin m) E | g ∈ hermitianUnitarySubgroup H ∧
      (∀ v ∈ L, g.val *ᵥ v ∈ L) ∧ (∀ v ∈ L, g.inv *ᵥ v ∈ L) },
    fun {g₁ g₂} hg₁ hg₂ ↦ ⟨(hermitianUnitarySubgroup H).mul_mem hg₁.1 hg₂.1,
      fun v hv ↦ (Matrix.mulVec_mulVec v g₁.val g₂.val) ▸ hg₁.2.1 _ (hg₂.2.1 v hv),
      fun v hv ↦ (Matrix.mulVec_mulVec v g₂.inv g₁.inv) ▸ hg₂.2.2 _ (hg₁.2.2 v hv)⟩⟩,
    ⟨(hermitianUnitarySubgroup H).one_mem,
      fun _ hv ↦ by simpa only [Units.val_one, Matrix.one_mulVec] using hv,
      fun v hv ↦ by simpa only [Units.inv_eq_val_inv, inv_one, Units.val_one, Matrix.one_mulVec]
        using hv⟩⟩,
    fun hg ↦ ⟨(hermitianUnitarySubgroup H).inv_mem hg.1, hg.2.2, hg.2.1⟩⟩
/-- Left geometric `GL_m(E)` action `(h · φ)(x) = φ(h⁻¹ x)` bundled as a `ℂ`-linear equivalence. -/
def unitaryGeomEquiv {E : Type*} [CommRing E] (r : ℕ) (h : Matrix.GeneralLinearGroup (Fin m) E) :
    (Matrix (Fin m) (Fin r) E → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r) E → ℂ) where
  toFun φ x := φ (h.inv * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ x := φ (h.val * x)
  left_inv φ := funext fun x ↦ congr_arg φ (by rw [← Matrix.mul_assoc, h.inv_val, Matrix.one_mul])
  right_inv φ := funext fun x ↦
    congr_arg φ (by rw [← Matrix.mul_assoc, h.val_inv, Matrix.one_mul])
/-- Pointwise evaluation of `unitaryGeomEquiv`. -/
@[scoped simp] theorem unitaryGeomEquiv_apply {E : Type*} [CommRing E] (r : ℕ) (h :
    Matrix.GeneralLinearGroup (Fin m) E) (φ : Matrix (Fin m) (Fin r) E → ℂ) (x : Matrix (Fin m)
    (Fin r) E) : unitaryGeomEquiv r h φ x = φ (h.inv * x) := rfl
/-- Group homomorphism law `u(h₁ * h₂) = u(h₁) * u(h₂)` for `unitaryGeomEquiv`. -/
theorem unitaryGeomEquiv_mul {E : Type*} [CommRing E] (r : ℕ) (h₁ h₂ : Matrix.GeneralLinearGroup
    (Fin m) E) : unitaryGeomEquiv r (h₁ * h₂) = unitaryGeomEquiv r h₁ * unitaryGeomEquiv r h₂ := by
  ext φ x
  change φ ((h₂.inv * h₁.inv) * x) = φ (h₂.inv * (h₁.inv * x))
  rw [Matrix.mul_assoc]
/-- Predicate that a multiplicative splitting character `χ : Eˣ →* ℂˣ` is unramified. -/
def IsUnramifiedUnitChar {E : Type*} [CommRing E] (χ : Eˣ →* ℂˣ) : Prop := ∀ u : Eˣ, χ u = 1
/-- The trivial character `1` is unramified on `(QuadraticAlgebra (ZMod 9) (-7) 0)ˣ`. -/
theorem isUnramifiedUnitChar_one_zmodNine : IsUnramifiedUnitChar (1 : (QuadraticAlgebra (ZMod 9)
    (-7) 0)ˣ →* ℂˣ) := MonoidHom.one_apply
/-- The trivial character `1` is unramified on `(QuadraticAlgebra (ZMod 25) 8 0)ˣ`. -/
theorem isUnramifiedUnitChar_one_zmodTwentyFive : IsUnramifiedUnitChar (1 : (QuadraticAlgebra (ZMod
    25) 8 0)ˣ →* ℂˣ) := MonoidHom.one_apply
/-- Unramified Siegel Levi multiplier `χ(u)^m · unifPhase^{m d} · qRes^{-m d}` on `Eˣ × ℤ`. -/
noncomputable def localSiegelLeviFactor {E : Type*} [CommRing E] {qRes : ℕ} (hq : 1 < qRes) (m : ℕ)
    (unifPhase : ℂˣ) (χ : Eˣ →* ℂˣ) (valDet : ℤ) (uDet : Eˣ) : ℂ :=
  ((χ uDet : ℂˣ) : ℂ) ^ m * ((unifPhase ^ ((m : ℤ) * valDet) : ℂˣ) : ℂ) *
    (((Units.mk0 (qRes : ℝ) (Nat.cast_ne_zero.mpr (by omega)) ^
      (-(m : ℤ) * valDet) : ℝˣ) : ℝ) : ℂ)
/-- Unit evaluation at valuation `0` and multiplicativity of `localSiegelLeviFactor`. -/
theorem localSiegelLeviFactor_zero_and_mul {E : Type*} [CommRing E] {qRes : ℕ} (hq : 1 < qRes) (m :
    ℕ) (unifPhase : ℂˣ) {χ : Eˣ →* ℂˣ} (hχ : IsUnramifiedUnitChar χ) (d₁ d₂ : ℤ) (u₁ u₂ : Eˣ) :
    localSiegelLeviFactor hq m unifPhase χ 0 u₁ = 1 ∧ localSiegelLeviFactor hq m unifPhase χ (d₁ +
    d₂) (u₁ * u₂) = localSiegelLeviFactor hq m unifPhase χ d₁ u₁ * localSiegelLeviFactor hq m
    unifPhase χ d₂ u₂ := by
  refine ⟨?_, ?_⟩
  · simp only [localSiegelLeviFactor, hχ u₁, Units.val_one, one_pow, mul_zero, zpow_zero,
      Complex.ofReal_one, mul_one]
  · simp only [localSiegelLeviFactor, map_mul, Units.val_mul, mul_pow, mul_add (m : ℤ) d₁ d₂,
      mul_add (-(m : ℤ)) d₁ d₂, zpow_add, Complex.ofReal_mul]
    ring
/-- Siegel parabolic Levi rescaling `(m(A) φ)(x) = χ(det A)^m φ(x A)` over `E`. -/
noncomputable def siegelLeviEquiv {E : Type*} [CommRing E] (m : ℕ) (χ : Eˣ →* ℂˣ) (A :
    Matrix.GeneralLinearGroup (Fin r) E) : (Matrix (Fin m) (Fin r) E → ℂ) ≃ₗ[ℂ] (Matrix (Fin m)
    (Fin r) E → ℂ) where
  toFun φ x := ((χ (Matrix.GeneralLinearGroup.det A) : ℂˣ) : ℂ) ^ m * φ (x * A.val)
  map_add' φ₁ φ₂ := funext fun x ↦ mul_add _ (φ₁ _) (φ₂ _)
  map_smul' c φ := funext fun x ↦ mul_left_comm _ c (φ _)
  invFun φ x := (χ (Matrix.GeneralLinearGroup.det A)).inv ^ m * φ (x * A.inv)
  left_inv φ := funext fun x ↦ by
    dsimp only
    rw [← mul_assoc, ← mul_pow, (χ (Matrix.GeneralLinearGroup.det A)).inv_val, one_pow, one_mul,
      Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
  right_inv φ := funext fun x ↦ by
    dsimp only
    rw [← mul_assoc, ← mul_pow, (χ (Matrix.GeneralLinearGroup.det A)).val_inv, one_pow, one_mul,
      Matrix.mul_assoc, A.val_inv, Matrix.mul_one]
/-- Pointwise evaluation of `siegelLeviEquiv`. -/
@[scoped simp] theorem siegelLeviEquiv_apply {E : Type*} [CommRing E] (m : ℕ) (χ : Eˣ →* ℂˣ) (A :
    Matrix.GeneralLinearGroup (Fin r) E) (φ : Matrix (Fin m) (Fin r) E → ℂ) (x : Matrix (Fin m)
    (Fin r) E) : siegelLeviEquiv m χ A φ x = ((χ (Matrix.GeneralLinearGroup.det A) : ℂˣ) : ℂ) ^ m *
    φ (x * A.val) := rfl
/-- Group homomorphism law `m(A₁ * A₂) = m(A₁) * m(A₂)` for `siegelLeviEquiv`. -/
theorem siegelLeviEquiv_mul {E : Type*} [CommRing E] (m : ℕ) (χ : Eˣ →* ℂˣ) (A₁ A₂ :
    Matrix.GeneralLinearGroup (Fin r) E) : siegelLeviEquiv m χ (A₁ * A₂) = siegelLeviEquiv m χ A₁ *
    siegelLeviEquiv m χ A₂ := by
  ext φ x
  simp only [siegelLeviEquiv_apply, mul_apply_eq_comp, map_mul, Units.val_mul, mul_pow,
    Matrix.mul_assoc]
  ring
/-- Hermitian unipotent translation `(n(B) φ)(x) = ψ(tr_{E/R}(tr(B ⟨x, x⟩_H))) φ(x)`. -/
noncomputable def siegelUnipotentEquiv (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra R a b)) (B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)) : (Matrix (Fin
    m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)
    → ℂ) where
  toFun φ x := traceAddChar ψ (Matrix.trace (B * hermitianMomentMatrix H x x)) * φ x
  map_add' φ₁ φ₂ := funext fun x ↦ mul_add _ (φ₁ x) (φ₂ x)
  map_smul' c φ := funext fun x ↦ mul_left_comm _ c (φ _)
  invFun φ x := traceAddChar ψ (Matrix.trace ((-B) * hermitianMomentMatrix H x x)) * φ x
  left_inv φ := funext fun x ↦ by
    dsimp only
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← Matrix.trace_add, ← add_mul, neg_add_cancel,
      Matrix.zero_mul, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]
  right_inv φ := funext fun x ↦ by
    dsimp only
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← Matrix.trace_add, ← add_mul, add_neg_cancel,
      Matrix.zero_mul, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]
/-- Pointwise evaluation of `siegelUnipotentEquiv`. -/
@[scoped simp] theorem siegelUnipotentEquiv_apply (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra R a b)) (B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)) (φ : Matrix
    (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) (x : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a
    b)) : siegelUnipotentEquiv ψ H B φ x = traceAddChar ψ (Matrix.trace (B * hermitianMomentMatrix
    H x x)) * φ x := rfl
/-- Additive unipotent group law `n(B₁ + B₂) = n(B₁) * n(B₂)`. -/
theorem siegelUnipotentEquiv_add (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R
    a b)) (B₁ B₂ : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)) : siegelUnipotentEquiv ψ H (B₁
    + B₂) = siegelUnipotentEquiv ψ H B₁ * siegelUnipotentEquiv ψ H B₂ := by
  ext φ x
  simp only [siegelUnipotentEquiv_apply, mul_apply_eq_comp, add_mul, Matrix.trace_add,
    AddChar.map_add_eq_mul, mul_assoc]
/-- Siegel parabolic semidirect conjugation `m(A) * n(B) = n(A * B * Aᴴ) * m(A)`. -/
theorem siegelLeviEquiv_mul_siegelUnipotentEquiv (ψ : AddChar R ℂ) (χ : (QuadraticAlgebra R a b)ˣ
    →* ℂˣ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b)) (A : Matrix.GeneralLinearGroup
    (Fin r) (QuadraticAlgebra R a b)) (B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)) :
    siegelLeviEquiv m χ A * siegelUnipotentEquiv ψ H B = siegelUnipotentEquiv ψ H (A.val * B *
    A.valᴴ) * siegelLeviEquiv m χ A := by
  ext φ x
  simp only [mul_apply_eq_comp, siegelLeviEquiv_apply, siegelUnipotentEquiv_apply]
  have htr : Matrix.trace (B * hermitianMomentMatrix H (x * A.val) (x * A.val)) = Matrix.trace
    ((A.val * B * A.valᴴ) * hermitianMomentMatrix H x x) := by
    simp only [hermitianMomentMatrix, Matrix.conjTranspose_mul]
    rw [show B * (A.valᴴ * xᴴ * H * (x * A.val)) = (B * (A.valᴴ * xᴴ * H * x)) * A.val by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  ring
/-- Finite-ring Fourier normalization factor `|E^m|^{-r/2}` on `Matrix (Fin m) (Fin r) E`. -/
noncomputable def latticeFourierScale [Fintype R] (m r : ℕ) (a b : R) : ℂ :=
  (((Fintype.card (Fin m → QuadraticAlgebra R a b) : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ)
private theorem latticeFourierScale_sq_mul_card [Fintype R] (m r : ℕ) (a b : R) :
    latticeFourierScale m r a b * latticeFourierScale m r a b * (Fintype.card (Matrix (Fin m) (Fin
    r) (QuadraticAlgebra R a b)) : ℂ) = 1 := by
  have hcard : Fintype.card (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) = Fintype.card (Fin m
    → QuadraticAlgebra R a b) ^ r := by
    rw [Fintype.card_congr (matrixColEquiv (α := QuadraticAlgebra R a b) m r)]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin]
  rw [hcard]
  have hcpos : (0 : ℝ) < (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → QuadraticAlgebra R a b)
  have hreal : (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℝ) ^ (-(r : ℝ) / 2) * (Fintype.card
    (Fin m → QuadraticAlgebra R a b) : ℝ) ^ (-(r : ℝ) / 2) * (Fintype.card (Fin m →
    QuadraticAlgebra R a b) : ℝ) ^ r = 1 := by
    rw [← Real.rpow_add hcpos, ← Real.rpow_natCast, ← Real.rpow_add hcpos]
    rw [show -(r : ℝ) / 2 + -(r : ℝ) / 2 + (r : ℝ) = 0 by ring, Real.rpow_zero]
  unfold latticeFourierScale
  push_cast
  exact_mod_cast hreal
private theorem star_addChar_apply_eq_neg {G : Type*} [AddCommGroup G] [Finite G] (θ : AddChar G ℂ)
    (x : G) : star (θ x) = θ (-x) := by
  cases nonempty_fintype G
  have h1 : star (θ x) * θ x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', AddChar.norm_apply θ x, Complex.ofReal_one,
      one_pow]
  have h2 : θ (-x) * θ x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ (fun h0 ↦ zero_ne_one ((mul_zero _).symm.trans (h0 ▸ h2))) (h1.trans
    h2.symm)
private def momentTraceCharRight (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R
    a b)) (z : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) : AddChar (Matrix (Fin m) (Fin r)
    (QuadraticAlgebra R a b)) ℂ where
  toFun y := traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H z y))
  map_zero_eq_one' := by
    simp only [hermitianMomentMatrix, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' y₁ y₂ := by
    simp only [hermitianMomentMatrix, Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]
/-- Normalized finite-ring Fourier transform `F_{ψ,H}` on `Matrix (Fin m) (Fin r) E → ℂ`. -/
noncomputable def latticeFourierMap [Fintype R] (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra R a b)) : (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) →ₗ[ℂ] (Matrix
    (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) where
  toFun φ y := latticeFourierScale m r a b *
    ∑ x, φ x * traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H x y))
  map_add' φ₁ φ₂ := funext fun y ↦ by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c φ := funext fun y ↦ by
    simp_rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc c, ← Finset.mul_sum]
    ring
/-- Pointwise evaluation of `latticeFourierMap`. -/
@[scoped simp] theorem latticeFourierMap_apply [Fintype R] (ψ : AddChar R ℂ) (H : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra R a b)) (φ : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) (y
    : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) : latticeFourierMap ψ H φ y =
    latticeFourierScale m r a b * ∑ x, φ x * traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H
    x y)) := rfl
private theorem sum_momentTraceChar_eq_ite [Fintype R] (hψ : ψ.IsPrimitive)
    (hunr : IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det)
    (z : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) :
    (∑ y, traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H z y))) = (by
      classical exact if z = 0 then
        (Fintype.card (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) : ℂ) else 0) := by
  classical
  rw [show (∑ y, traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H z y))) =
      ∑ y, momentTraceCharRight ψ H z y from Finset.sum_congr rfl fun _ _ ↦ rfl,
    fintype_char_sum_eq_ite (momentTraceCharRight ψ H z)]
  refine ite_eq_ite_of_iff ⟨fun hall ↦ eq_zero_of_momentTraceChar_eq_one hψ hunr hdet z fun y ↦ ?_,
    fun hz y ↦ ?_⟩ _ _
  · rw [← hermitianMomentMatrix_conjTranspose hH z y, Matrix.trace_conjTranspose, traceAddChar_star]
    exact hall y
  · rw [hz]
    simp only [momentTraceCharRight, hermitianMomentMatrix, Matrix.conjTranspose_zero,
      Matrix.zero_mul, Matrix.trace_zero, AddChar.map_zero_eq_one, AddChar.coe_mk]
/-- Exact Fourier inversion `(F_{ψ,H} (F_{ψ,H} φ))(z) = φ(-z)`. -/
theorem latticeFourierMap_iterated_two [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (φ : Matrix (Fin m)
    (Fin r) (QuadraticAlgebra R a b) → ℂ) (z : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) :
    latticeFourierMap ψ H (latticeFourierMap ψ H φ) z = φ (-z) := by
  classical
  simp only [latticeFourierMap_apply]
  have hstep : ∀ y, (latticeFourierScale m r a b *
        ∑ x, φ x * traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H x y))) *
        traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H y z)) =
      latticeFourierScale m r a b *
        ∑ x, φ x * traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H (x + z) y)) := fun y ↦ by
    rw [mul_assoc, Finset.sum_mul]
    refine congr_arg (latticeFourierScale m r a b * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    have hsymm : traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H y z)) = traceAddChar ψ
      (Matrix.trace (hermitianMomentMatrix H z y)) := by
      rw [← hermitianMomentMatrix_conjTranspose hH z y, Matrix.trace_conjTranspose,
        traceAddChar_star]
    have hadd : hermitianMomentMatrix H (x + z) y = hermitianMomentMatrix H x y +
      hermitianMomentMatrix H z y := by
      simp only [hermitianMomentMatrix, Matrix.conjTranspose_add, Matrix.add_mul]
    rw [hsymm, hadd, Matrix.trace_add, AddChar.map_add_eq_mul, mul_assoc]
  simp_rw [hstep, ← Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_momentTraceChar_eq_ite hψ hunr hH hdet, add_eq_zero_iff_eq_neg,
    mul_ite, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (φ (-z)), ← mul_assoc, latticeFourierScale_sq_mul_card, one_mul]
/-- Plancherel–Parseval identity for `latticeFourierMap`. -/
theorem latticeFourierMap_plancherel [Fintype R] (hψ : ψ.IsPrimitive) (hunr : IsUnramifiedQuadratic
    R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (φ₁ φ₂ : Matrix (Fin m) (Fin r)
    (QuadraticAlgebra R a b) → ℂ) : (∑ y, star (latticeFourierMap ψ H φ₁ y) * latticeFourierMap ψ H
    φ₂ y) = ∑ x, star (φ₁ x) * φ₂ x := by
  classical
  have hsc : star (latticeFourierScale m r a b) = latticeFourierScale m r a b :=
    Complex.conj_ofReal _
  have hexpand : (∑ y, star (latticeFourierMap ψ H φ₁ y) * latticeFourierMap ψ H φ₂ y) =
    latticeFourierScale m r a b * latticeFourierScale m r a b * ∑ x₂, ∑ x₁, star (φ₁ x₁) * φ₂ x₂ *
    ∑ y, traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H (x₂ - x₁) y)) := by
    simp only [latticeFourierMap_apply, star_mul, hsc, star_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hsymm : ∀ w, traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H w y)) =
        momentTraceCharRight ψ H y w := fun w ↦ by
      rw [← hermitianMomentMatrix_conjTranspose hH y w, Matrix.trace_conjTranspose,
        traceAddChar_star]
      rfl
    have hconj : star (traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H x₁ y))) = traceAddChar
      ψ (Matrix.trace (hermitianMomentMatrix H (-x₁) y)) := by
      rw [hsymm x₁, star_addChar_apply_eq_neg (momentTraceCharRight ψ H y) x₁, ← hsymm (-x₁)]
    have hsub : hermitianMomentMatrix H (x₂ - x₁) y = hermitianMomentMatrix H (-x₁) y +
      hermitianMomentMatrix H x₂ y := by
      simp only [hermitianMomentMatrix, sub_eq_add_neg, add_comm x₂ (-x₁),
        Matrix.conjTranspose_add, Matrix.add_mul]
    rw [hconj, hsub, Matrix.trace_add, AddChar.map_add_eq_mul]
    ring
  rw [hexpand]
  simp_rw [sum_momentTraceChar_eq_ite hψ hunr hH hdet, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, mul_comm (∑ x₂, _), ← mul_assoc, latticeFourierScale_sq_mul_card, one_mul]
/-- Finite-ring Weyl Fourier transform `w_r` bundled as a `ℂ`-linear equivalence. -/
noncomputable def weylFourierEquiv [Fintype R] (hψ : ψ.IsPrimitive) (hunr : IsUnramifiedQuadratic R
    a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) : (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a
    b) → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) where
  toFun := latticeFourierMap (r := r) ψ H
  map_add' := (latticeFourierMap (r := r) ψ H).map_add
  map_smul' := (latticeFourierMap (r := r) ψ H).map_smul
  invFun φ := latticeFourierMap (r := r) ψ H
    (latticeFourierMap (r := r) ψ H (latticeFourierMap (r := r) ψ H φ))
  left_inv φ := funext fun x ↦ by
    dsimp only
    have h1 := latticeFourierMap_iterated_two hψ hunr hH hdet
      (latticeFourierMap (r := r) ψ H (latticeFourierMap (r := r) ψ H φ)) x
    rw [h1, latticeFourierMap_iterated_two hψ hunr hH hdet φ (-x), neg_neg]
  right_inv φ := funext fun x ↦ by
    dsimp only
    have h1 := latticeFourierMap_iterated_two hψ hunr hH hdet
      (latticeFourierMap (r := r) ψ H (latticeFourierMap (r := r) ψ H φ)) x
    rw [h1, latticeFourierMap_iterated_two hψ hunr hH hdet φ (-x), neg_neg]
/-- Pointwise evaluation of `weylFourierEquiv`. -/
@[scoped simp] theorem weylFourierEquiv_apply [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (φ : Matrix (Fin m)
    (Fin r) (QuadraticAlgebra R a b) → ℂ) (y : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) :
    weylFourierEquiv (r := r) hψ hunr hH hdet φ y = latticeFourierMap ψ H φ y := rfl
/-- Exact Fourier transform `F_{ψ,H}(1_{L^r}) = [L^* : L]^{-r/2} · 1_{(L^*)^r}` for `L ≤ L^*`. -/
theorem latticeFourierMap_latticeIndicator [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (L : Submodule
    (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) (hle : L ≤ dualLattice ψ H L) (y :
    Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b)) : latticeFourierMap ψ H (latticeIndicator r L)
    y = (((L.toAddSubgroup.relIndex (dualLattice ψ H L).toAddSubgroup : ℝ) ^ (-(r : ℝ) / 2) : ℝ) :
    ℂ) * latticeIndicator r (dualLattice ψ H L) y := by
  classical
  set dIdx := L.toAddSubgroup.relIndex (dualLattice ψ H L).toAddSubgroup
  have hsum_fact : (∑ x, latticeIndicator r L x * traceAddChar ψ (Matrix.trace
    (hermitianMomentMatrix H x y))) = ((Nat.card L : ℂ) ^ r) * latticeIndicator r (dualLattice ψ H
    L) y := by
    have hprod_term : ∀ x : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b),
        latticeIndicator r L x * traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H x y)) =
        ∏ j : Fin r, (if (fun i ↦ x i j) ∈ L then (1 : ℂ) else 0) *
          traceAddChar ψ (hermitianInnerProduct H (fun i ↦ x i j) (fun i ↦ y i j)) := fun x ↦ by
      rw [latticeIndicator_eq_prod_cols, trace_hermitianMomentMatrix_eq_sum_cols]
      have hchar_prod : traceAddChar ψ (∑ j : Fin r, hermitianInnerProduct H (fun i ↦ x i j) (fun i
        ↦ y i j)) = ∏ j : Fin r, traceAddChar ψ (hermitianInnerProduct H (fun i ↦ x i j) (fun i ↦ y
        i j)) := by
        induction (Finset.univ : Finset (Fin r)) using Finset.induction with
        | empty => simp only [Finset.sum_empty, AddChar.map_zero_eq_one, Finset.prod_empty]
        | insert j₀ s hj₀ ih =>
          rw [Finset.sum_insert hj₀, AddChar.map_add_eq_mul, Finset.prod_insert hj₀, ih]
      rw [hchar_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod_term]
    have hbij := Fintype.sum_equiv (matrixColEquiv (α := QuadraticAlgebra R a b) m r)
      (fun x ↦ ∏ j : Fin r, (if (fun i ↦ x i j) ∈ L then (1 : ℂ) else 0) *
        traceAddChar ψ (hermitianInnerProduct H (fun i ↦ x i j) (fun i ↦ y i j)))
      (fun f ↦ ∏ j : Fin r, (if f j ∈ L then (1 : ℂ) else 0) *
        traceAddChar ψ (hermitianInnerProduct H (f j) (fun i ↦ y i j)))
      fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hbij, (Fintype.prod_sum fun (j : Fin r) (v : Fin m → QuadraticAlgebra R a b) ↦
      (if v ∈ L then (1 : ℂ) else 0) *
        traceAddChar ψ (hermitianInnerProduct H v (fun i ↦ y i j))).symm]
    have hcol : ∀ j : Fin r, (∑ v, (if v ∈ L then (1 : ℂ) else 0) * traceAddChar ψ
      (hermitianInnerProduct H v (fun i ↦ y i j))) = (Nat.card L : ℂ) * (if (fun i ↦ y i j) ∈
      dualLattice ψ H L then (1 : ℂ) else 0) :=
      fun j ↦ by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        have hs : (∑ v with v ∈ L, traceAddChar ψ (hermitianInnerProduct H v (fun i ↦ y i j))) = ∑
          v with v ∈ L.toAddSubgroup, vecPairCharLeft ψ H (fun i ↦ y i j) v :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hs, addSubgroup_char_sum_eq_ite L.toAddSubgroup (vecPairCharLeft ψ H (fun i ↦ y i j))]
        split_ifs with h1 h2 h2
        · exact (mul_one _).symm
        · exact False.elim (h2 fun v hv ↦ h1 v hv)
        · exact False.elim (h1 fun v hv ↦ h2 v hv)
        · exact (mul_zero _).symm
    simp_rw [hcol, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [latticeIndicator_eq_prod_cols r (dualLattice ψ H L) y]
  rw [latticeFourierMap_apply, hsum_fact, ← mul_assoc]
  congr 1
  have hcard_dual := card_mul_card_dualLattice_eq hψ hunr hH hdet L
  have hrel := AddSubgroup.relIndex_mul_card L.toAddSubgroup (dualLattice ψ H L).toAddSubgroup
  rw [inf_of_le_left (show L.toAddSubgroup ≤ (dualLattice ψ H L).toAddSubgroup from hle)] at hrel
  have hnat : Fintype.card (Fin m → QuadraticAlgebra R a b) = Nat.card L * (dIdx * Nat.card L) := by
    rw [← hcard_dual]
    exact congr_arg (Nat.card L * ·) hrel.symm
  have hV_eq : (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℝ) = (Nat.card L : ℝ) ^ 2 * (dIdx :
    ℝ) := by
    have hc : (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℝ) =
        ((Nat.card L * (dIdx * Nat.card L) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hc]
    push_cast
    ring
  have hLposR : (0 : ℝ) < (Nat.card L : ℝ) := by exact_mod_cast (Nat.card_pos (α := L))
  have hreal : (Fintype.card (Fin m → QuadraticAlgebra R a b) : ℝ) ^ (-(r : ℝ) / 2) * ((Nat.card L
    : ℝ) ^ r) = (dIdx : ℝ) ^ (-(r : ℝ) / 2) := by
    rw [hV_eq, Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _), ← Real.rpow_natCast (Nat.card L :
      ℝ) 2, ← Real.rpow_mul (le_of_lt hLposR), mul_comm ((Nat.card L : ℝ) ^ _), mul_assoc, ←
      Real.rpow_natCast (Nat.card L : ℝ) r, ← Real.rpow_add hLposR]
    rw [Nat.cast_ofNat, show (2 : ℝ) * (-(r : ℝ) / 2) + ((r : ℕ) : ℝ) = 0 by ring,
      Real.rpow_zero, mul_one]
  unfold latticeFourierScale
  exact_mod_cast hreal
/-- Exact self-dual lattice Fourier fixation `F_{ψ,H}(1_{L^r}) = 1_{L^r}` and unit value at `0`. -/
theorem latticeFourierMap_latticeIndicator_selfDual [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) {L : Submodule
    (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)} (hsd : IsSelfDualLattice ψ H L) :
    latticeFourierMap ψ H (latticeIndicator r L) = latticeIndicator r L ∧ latticeFourierMap ψ H
    (latticeIndicator r L) 0 = 1 := by
  have hfix : latticeFourierMap ψ H (latticeIndicator r L) = latticeIndicator r L := by
    funext y
    rw [latticeFourierMap_latticeIndicator hψ hunr hH hdet L (le_of_eq hsd.symm) y, hsd]
    simp only [AddSubgroup.relIndex_self, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  exact ⟨hfix, by rw [hfix, latticeIndicator_zero]⟩
/-- Rank-`1` Dirac evaluation `(F_{ψ,H} δ_0)(y) = |E^m|^{-1/2}` for `latticeFourierMap`. -/
theorem latticeFourierMap_rankOne_diracZero [Fintype R] (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin
    m) (QuadraticAlgebra R a b)) (y : Matrix (Fin m) (Fin 1) (QuadraticAlgebra R a b)) :
    latticeFourierMap ψ H (latticeIndicator 1 ⊥) y = (((Fintype.card (Fin m → QuadraticAlgebra R a
    b) : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
  classical
  rw [latticeFourierMap_apply]
  have hsum : (∑ x : Matrix (Fin m) (Fin 1) (QuadraticAlgebra R a b), latticeIndicator 1 ⊥ x *
    traceAddChar ψ (Matrix.trace (hermitianMomentMatrix H x y))) = 1 := by
    rw [Finset.sum_eq_single 0 (fun x _ hxne ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
    · simp only [hermitianMomentMatrix, Matrix.conjTranspose_zero, Matrix.zero_mul,
        latticeIndicator_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, mul_one]
    · have hxnot : x ∉ multiLattice 1
          (⊥ : Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) :=
        fun hmem ↦ hxne (Matrix.ext fun i j ↦ by
          rw [Subsingleton.elim j 0]
          have hbot := hmem 0
          rw [Submodule.mem_bot] at hbot
          exact congr_fun hbot i)
      rw [latticeIndicator_of_notMem hxnot, zero_mul]
  rw [hsum, mul_one, latticeFourierScale]
  simp only [Nat.cast_one]
private theorem relIndex_pos_of_finite {G : Type*} [AddCommGroup G] [Finite G]
    (A B : AddSubgroup G) : 0 < A.relIndex B := by
  have hrel := AddSubgroup.relIndex_mul_card A B
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hrel
  exact Nat.ne_of_gt Nat.card_pos hrel.symm
/-- Explicit rank-`2` index law `[L^* : L] * (F_{ψ,H} 1_{L^2})(y) = 1_{(L^*)^2}(y)` without
Macdonald Poincaré polynomial denominators. -/
theorem latticeFourierMap_rankTwo_relIndex [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (L : Submodule
    (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) (hle : L ≤ dualLattice ψ H L) (y :
    Matrix (Fin m) (Fin 2) (QuadraticAlgebra R a b)) : (L.toAddSubgroup.relIndex (dualLattice ψ H
    L).toAddSubgroup : ℂ) * latticeFourierMap ψ H (latticeIndicator 2 L) y = latticeIndicator 2
    (dualLattice ψ H L) y := by
  rw [latticeFourierMap_latticeIndicator hψ hunr hH hdet L hle y, ← mul_assoc]
  set dIdx := L.toAddSubgroup.relIndex (dualLattice ψ H L).toAddSubgroup
  have hpos : (0 : ℝ) < (dIdx : ℝ) :=
    Nat.cast_pos.mpr (relIndex_pos_of_finite L.toAddSubgroup (dualLattice ψ H L).toAddSubgroup)
  have hmul : (dIdx : ℝ) * (dIdx : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = 1 := by
    nth_rw 1 [← Real.rpow_one (dIdx : ℝ)]
    rw [← Real.rpow_add hpos]
    rw [Nat.cast_ofNat, show (1 : ℝ) + -(2 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hmulC : (dIdx : ℂ) * (((dIdx : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hmul
  rw [hmulC, one_mul]
private theorem unitaryGeomEquiv_comm_siegelLeviEquiv {E : Type*} [CommRing E] (h :
    Matrix.GeneralLinearGroup (Fin m) E) (χ : Eˣ →* ℂˣ) (A : Matrix.GeneralLinearGroup (Fin r) E) :
    unitaryGeomEquiv r h * siegelLeviEquiv m χ A =
      siegelLeviEquiv m χ A * unitaryGeomEquiv r h := by
  ext φ x
  simp only [mul_apply_eq_comp, unitaryGeomEquiv_apply, siegelLeviEquiv_apply, Matrix.mul_assoc]
private theorem unitaryGeomEquiv_comm_siegelUnipotentEquiv (ψ : AddChar R ℂ) {h :
    Matrix.GeneralLinearGroup (Fin m) (QuadraticAlgebra R a b)} (hh : h ∈ hermitianUnitarySubgroup
    H) (B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)) : unitaryGeomEquiv r h *
    siegelUnipotentEquiv ψ H B = siegelUnipotentEquiv ψ H B * unitaryGeomEquiv r h := by
  ext φ x
  simp only [mul_apply_eq_comp, unitaryGeomEquiv_apply, siegelUnipotentEquiv_apply]
  have hinv : h.invᴴ * H * h.inv = H := (hermitianUnitarySubgroup H).inv_mem hh
  have hmom : hermitianMomentMatrix H (h.inv * x) (h.inv * x) = hermitianMomentMatrix H x x := by
    simp only [hermitianMomentMatrix, Matrix.conjTranspose_mul]
    rw [show xᴴ * h.invᴴ * H * (h.inv * x) = xᴴ * (h.invᴴ * H * h.inv) * x by
      simp only [Matrix.mul_assoc], hinv]
  rw [hmom]
private theorem unitaryGeomEquiv_comm_weylFourierEquiv [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) {h :
    Matrix.GeneralLinearGroup (Fin m) (QuadraticAlgebra R a b)} (hh : h ∈ hermitianUnitarySubgroup
    H) : unitaryGeomEquiv r h * weylFourierEquiv (r := r) hψ hunr hH hdet =
      weylFourierEquiv (r := r) hψ hunr hH hdet * unitaryGeomEquiv r h := by
  classical
  ext φ y
  simp only [mul_apply_eq_comp, unitaryGeomEquiv_apply, weylFourierEquiv_apply,
    latticeFourierMap_apply]
  congr 1
  refine Finset.sum_bij (fun x _ ↦ h.val * x) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ heq ↦ by
      rw [← Matrix.one_mul x₁, ← h.inv_val, Matrix.mul_assoc, heq, ← Matrix.mul_assoc, h.inv_val,
        Matrix.one_mul])
    (fun z _ ↦
      ⟨h.inv * z, Finset.mem_univ _, by rw [← Matrix.mul_assoc, h.val_inv, Matrix.one_mul]⟩)
    fun x _ ↦ ?_
  have hleft : h.inv * (h.val * x) = x := by rw [← Matrix.mul_assoc, h.inv_val, Matrix.one_mul]
  have hHinv : H * h.inv = h.valᴴ * H := by
    nth_rw 1 [← hh]
    rw [Matrix.mul_assoc, h.val_inv, Matrix.mul_one]
  have hmom : hermitianMomentMatrix H x (h.inv * y) = hermitianMomentMatrix H (h.val * x) y := by
    simp only [hermitianMomentMatrix, Matrix.conjTranspose_mul]
    rw [show xᴴ * H * (h.inv * y) = xᴴ * (H * h.inv) * y by simp only [Matrix.mul_assoc], hHinv]
    simp only [Matrix.mul_assoc]
  rw [hleft, hmom]
end WeilOperators
/-! ### Hyperspecial Fixation and Canonical Unramified Spherical Siegel Section -/
section SphericalSection
variable {R : Type*} [CommRing R] {a b : R} {m r : ℕ} {ψ : AddChar R ℂ} {χ : (QuadraticAlgebra R a
  b)ˣ →* ℂˣ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b)} {L : Submodule (QuadraticAlgebra
  R a b) (Fin m → QuadraticAlgebra R a b)}
/-- Conductor-`0` integrality of `(ψ, H)` on `L^r` for integral Hermitian matrices `B`. -/
def IsConductorZeroLattice (r : ℕ) (ψ : AddChar R ℂ) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra
    R a b)) (L : Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a b)) : Prop :=
  ∀ B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b), B.IsHermitian →
    ∀ x ∈ multiLattice r L, traceAddChar ψ (Matrix.trace (B * hermitianMomentMatrix H x x)) = 1
/-- Every `h ∈ K_{V,v} = U(L)` fixes `latticeIndicator r L`. -/
theorem unitaryGeomEquiv_fixes_latticeIndicator {E : Type*} [CommRing E] [StarRing E] {H₀ : Matrix
    (Fin m) (Fin m) E} {L₀ : Submodule E (Fin m → E)} {h : Matrix.GeneralLinearGroup (Fin m) E} (hh
    : h ∈ latticeUnitarySubgroup H₀ L₀) : unitaryGeomEquiv r h (latticeIndicator r L₀) =
    latticeIndicator r L₀ := by
  classical
  funext x
  simp only [unitaryGeomEquiv_apply, latticeIndicator]
  refine ite_eq_ite_of_iff ⟨fun hmem j ↦ ?_, fun hmem j ↦ hh.2.2 _ (hmem j)⟩ 1 0
  have hcol : (fun i ↦ x i j) = h.val *ᵥ (fun i ↦ (h.inv * x) i j) := funext fun i ↦ by
    have hmul : (h.val * (h.inv * x)) i j = x i j := by
      rw [← Matrix.mul_assoc, h.val_inv, Matrix.one_mul]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul.symm
  exact hcol ▸ hh.2.1 _ (hmem j)
/-- Every integral Siegel Levi element `A ∈ GL_r(E)` fixes `1_{L^r}` when `χ` is unramified. -/
theorem siegelLeviEquiv_fixes_latticeIndicator {E : Type*} [CommRing E] {χ₀ : Eˣ →* ℂˣ} (hχ :
    IsUnramifiedUnitChar χ₀) (L₀ : Submodule E (Fin m → E)) (A : Matrix.GeneralLinearGroup (Fin r)
    E) : siegelLeviEquiv m χ₀ A (latticeIndicator r L₀) = latticeIndicator r L₀ := by
  classical
  funext x
  simp only [siegelLeviEquiv_apply, hχ (Matrix.GeneralLinearGroup.det A), Units.val_one, one_pow,
    one_mul, latticeIndicator]
  refine ite_eq_ite_of_iff ⟨fun hmem ↦ ?_, fun hmem ↦ mul_mem_multiLattice L₀ hmem A.val⟩ 1 0
  have hx : (x * A.val) * A.inv = x := by rw [Matrix.mul_assoc, A.val_inv, Matrix.mul_one]
  exact hx ▸ mul_mem_multiLattice L₀ hmem A.inv
/-- Every integral Hermitian unipotent `n(B)` fixes `1_{L^r}` on a conductor-`0` lattice. -/
theorem siegelUnipotentEquiv_fixes_latticeIndicator (hcond : IsConductorZeroLattice r ψ H L) {B :
    Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)} (hB : B.IsHermitian) : siegelUnipotentEquiv ψ
    H B (latticeIndicator r L) = latticeIndicator r L := by
  classical
  funext x
  by_cases hx : x ∈ multiLattice r L
  · rw [siegelUnipotentEquiv_apply, hcond B hB x hx, one_mul]
  · rw [siegelUnipotentEquiv_apply, latticeIndicator_of_notMem hx, mul_zero]
/-- Weyl inversion `w_r` fixes `latticeIndicator r L` when `L` is self-dual (`L^* = L`). -/
theorem weylFourierEquiv_fixes_latticeIndicator [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (hsd :
    IsSelfDualLattice ψ H L) : weylFourierEquiv (r := r) hψ hunr hH hdet (latticeIndicator r L) =
    latticeIndicator r L := by
  funext y
  rw [weylFourierEquiv_apply]
  exact congr_fun (latticeFourierMap_latticeIndicator_selfDual hψ hunr hH hdet hsd).1 y
/-- Hyperspecial maximal compact subgroup `K_{W,v}` generated by Siegel–Bruhat operators. -/
noncomputable def hyperspecialSiegelSubgroup [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (χ : (QuadraticAlgebra R a b)ˣ →* ℂˣ) (hH : H.IsHermitian) (hdet :
    IsUnit H.det) : Subgroup ((Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ] (Matrix
    (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ)) :=
  Subgroup.closure ({ g | ∃ A : Matrix.GeneralLinearGroup (Fin r) (QuadraticAlgebra R a b),
      g = siegelLeviEquiv m χ A } ∪
    { g | ∃ B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b),
      B.IsHermitian ∧ g = siegelUnipotentEquiv ψ H B } ∪
    { weylFourierEquiv (r := r) hψ hunr hH hdet })
/-- Every `g ∈ K_{W,v}` fixes `latticeIndicator r L` for a self-dual conductor-`0` lattice `L`. -/
theorem hyperspecialSiegelSubgroup_fixes_latticeIndicator [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hχ : IsUnramifiedUnitChar χ) (hH : H.IsHermitian) (hdet : IsUnit
    H.det) (hsd : IsSelfDualLattice ψ H L) (hcond : IsConductorZeroLattice r ψ H L) {g : (Matrix
    (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r) (QuadraticAlgebra R
    a b) → ℂ)} (hg : g ∈ hyperspecialSiegelSubgroup (r := r) hψ hunr χ hH hdet) :
    g (latticeIndicator r L) = latticeIndicator r L := by
  refine Subgroup.closure_induction ?_ rfl ?_ ?_ hg
  · intro op hop
    rcases hop with (⟨A, rfl⟩ | ⟨B, hB, rfl⟩) | rfl
    · exact siegelLeviEquiv_fixes_latticeIndicator hχ L A
    · exact siegelUnipotentEquiv_fixes_latticeIndicator hcond hB
    · exact weylFourierEquiv_fixes_latticeIndicator hψ hunr hH hdet hsd
  · intro g₁ g₂ _ _ ih₁ ih₂
    change g₁ (g₂ (latticeIndicator r L)) = latticeIndicator r L
    rw [ih₂, ih₁]
  · intro g₁ _ ih
    calc
      g₁⁻¹ (latticeIndicator r L) = g₁⁻¹ (g₁ (latticeIndicator r L)) := by rw [ih]
      _ = latticeIndicator r L := g₁.symm_apply_apply _
/-- Every `g ∈ K_{W,v}` commutes with every `h ∈ U(V, H)`. -/
theorem unitaryGeomEquiv_comm_hyperspecialSiegelSubgroup [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (χ : (QuadraticAlgebra R a b)ˣ →* ℂˣ) (hH : H.IsHermitian) (hdet :
    IsUnit H.det) {h : Matrix.GeneralLinearGroup (Fin m) (QuadraticAlgebra R a b)} (hh : h ∈
    hermitianUnitarySubgroup H) {g : (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ]
    (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ)} (hg : g ∈ hyperspecialSiegelSubgroup (r
    := r) hψ hunr χ hH hdet) :
    unitaryGeomEquiv r h * g = g * unitaryGeomEquiv r h := by
  refine Subgroup.closure_induction ?_ (by rw [mul_one, one_mul]) ?_ ?_ hg
  · intro op hop
    rcases hop with (⟨A, rfl⟩ | ⟨B, _, rfl⟩) | rfl
    · exact unitaryGeomEquiv_comm_siegelLeviEquiv h χ A
    · exact unitaryGeomEquiv_comm_siegelUnipotentEquiv ψ hh B
    · exact unitaryGeomEquiv_comm_weylFourierEquiv hψ hunr hH hdet hh
  · intro g₁ g₂ _ _ ih₁ ih₂
    rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  · intro g₁ _ ih
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ih, ← mul_assoc, inv_mul_cancel, one_mul]
/-- Exact joint `K_{V,v} × K_{W,v}` fixation of `φ₀ = 1_{L^r}` and unit evaluation at `0`. -/
theorem joint_hyperspecial_fixation_and_zero_eval [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hχ : IsUnramifiedUnitChar χ) (hH : H.IsHermitian) (hdet : IsUnit
    H.det) (hsd : IsSelfDualLattice ψ H L) (hcond : IsConductorZeroLattice r ψ H L) {h :
    Matrix.GeneralLinearGroup (Fin m) (QuadraticAlgebra R a b)} (hh : h ∈ latticeUnitarySubgroup H
    L) {g : (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r)
    (QuadraticAlgebra R a b) → ℂ)}
    (hg : g ∈ hyperspecialSiegelSubgroup (r := r) hψ hunr χ hH hdet) :
    g (unitaryGeomEquiv r h (latticeIndicator r L)) = latticeIndicator r L ∧
      g (unitaryGeomEquiv r h (latticeIndicator r L)) 0 = 1 := by
  have hfix : g (unitaryGeomEquiv r h (latticeIndicator r L)) = latticeIndicator r L := by
    rw [unitaryGeomEquiv_fixes_latticeIndicator hh]
    exact hyperspecialSiegelSubgroup_fixes_latticeIndicator hψ hunr hχ hH hdet hsd hcond hg
  exact ⟨hfix, by rw [hfix, latticeIndicator_zero]⟩
/-- Canonical unramified spherical Siegel section `Φ₀(g) = (g · 1_{L^r})(0)`. -/
noncomputable def sphericalSiegelSection {E : Type*} [CommRing E] (r : ℕ) (L₀ : Submodule E (Fin m
    → E)) (g : (Matrix (Fin m) (Fin r) E → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r) E → ℂ)) : ℂ :=
  g (latticeIndicator r L₀) 0
/-- Normalization `Φ₀(1) = 1` of `sphericalSiegelSection`. -/
@[scoped simp] theorem sphericalSiegelSection_one {E : Type*} [CommRing E] (r : ℕ) (L₀ : Submodule
    E (Fin m → E)) : sphericalSiegelSection r L₀ 1 = 1 := latticeIndicator_zero r L₀
/-- Right-`K_{W,v}`-invariance `Φ₀(g * k) = Φ₀(g)` of the canonical spherical Siegel section. -/
theorem sphericalSiegelSection_right_invariant [Fintype R] (hψ : ψ.IsPrimitive) (hunr :
    IsUnramifiedQuadratic R a b) (hχ : IsUnramifiedUnitChar χ) (hH : H.IsHermitian) (hdet : IsUnit
    H.det) (hsd : IsSelfDualLattice ψ H L) (hcond : IsConductorZeroLattice r ψ H L) (g : (Matrix
    (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin r) (QuadraticAlgebra R
    a b) → ℂ)) {k : (Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) → ℂ) ≃ₗ[ℂ] (Matrix (Fin m)
    (Fin r) (QuadraticAlgebra R a b) → ℂ)} (hk : k ∈ hyperspecialSiegelSubgroup (r := r) hψ hunr χ
    hH hdet) :
    sphericalSiegelSection r L (g * k) = sphericalSiegelSection r L g := by
  change g (k (latticeIndicator r L)) 0 = g (latticeIndicator r L) 0
  rw [hyperspecialSiegelSubgroup_fixes_latticeIndicator hψ hunr hχ hH hdet hsd hcond hk]
/-- Scoped left `U(L)`-action on `Matrix (Fin m) (Fin r) E` by `h • x = h * x`. -/
scoped instance instMulActionLatticeUnitarySubgroup {E : Type*} [CommRing E] [StarRing E] (H₀ :
    Matrix (Fin m) (Fin m) E) (L₀ : Submodule E (Fin m → E)) (r : ℕ) : MulAction
    (latticeUnitarySubgroup H₀ L₀) (Matrix (Fin m) (Fin r) E) where
  smul h x := h.val.val * x
  one_smul x := Matrix.one_mul x
  mul_smul h₁ h₂ x := Matrix.mul_assoc h₁.val.val h₂.val.val x
/-- Every Weil operator commuting with `U(L)` acts constantly on `U(L)`-orbits of `1_{L^r}`. -/
theorem weilIndicator_orbit_invariant {E : Type*} [CommRing E] [StarRing E] {H₀ : Matrix (Fin m)
    (Fin m) E} {L₀ : Submodule E (Fin m → E)} (g : (Matrix (Fin m) (Fin r) E → ℂ) ≃ₗ[ℂ] (Matrix
    (Fin m) (Fin r) E → ℂ)) (hcomm : ∀ h : latticeUnitarySubgroup H₀ L₀, unitaryGeomEquiv r h.val *
    g = g * unitaryGeomEquiv r h.val) (h : latticeUnitarySubgroup H₀ L₀) (x : Matrix (Fin m) (Fin
    r) E) : g (latticeIndicator r L₀) (h • x) = g (latticeIndicator r L₀) x := by
  have hi : h.val⁻¹ ∈ latticeUnitarySubgroup H₀ L₀ := (latticeUnitarySubgroup H₀ L₀).inv_mem h.2
  have hs := congr_fun (DFunLike.congr_fun (hcomm ⟨h.val⁻¹, hi⟩) (latticeIndicator r L₀)) x
  change g (latticeIndicator r L₀) (h • x) = g (unitaryGeomEquiv r h.val⁻¹ (latticeIndicator r L₀))
    x at hs
  rwa [unitaryGeomEquiv_fixes_latticeIndicator hi] at hs
/-- Canonical `U(L)`-orbit factorization of `x ↦ (g · 1_{L^r})(x)` on the orbit quotient. -/
noncomputable def sphericalOrbitSection {E : Type*} [CommRing E] [StarRing E] {H₀ : Matrix (Fin m)
    (Fin m) E} {L₀ : Submodule E (Fin m → E)} (g : (Matrix (Fin m) (Fin r) E → ℂ) ≃ₗ[ℂ] (Matrix
    (Fin m) (Fin r) E → ℂ)) (hcomm : ∀ h : latticeUnitarySubgroup H₀ L₀, unitaryGeomEquiv r h.val *
    g = g * unitaryGeomEquiv r h.val) : Quotient (MulAction.orbitRel (latticeUnitarySubgroup H₀ L₀)
    (Matrix (Fin m) (Fin r) E)) → ℂ :=
  Quotient.lift (fun x ↦ g (latticeIndicator r L₀) x) fun _ x₂ ⟨h, hrel⟩ ↦ by
    rw [← hrel]
    exact weilIndicator_orbit_invariant g hcomm h x₂
/-- Evaluation of `sphericalOrbitSection` on an orbit representative. -/
@[scoped simp] theorem sphericalOrbitSection_mk {E : Type*} [CommRing E] [StarRing E] {H₀ : Matrix
    (Fin m) (Fin m) E} {L₀ : Submodule E (Fin m → E)} (g : (Matrix (Fin m) (Fin r) E → ℂ) ≃ₗ[ℂ]
    (Matrix (Fin m) (Fin r) E → ℂ)) (hcomm : ∀ h : latticeUnitarySubgroup H₀ L₀, unitaryGeomEquiv r
    h.val * g = g * unitaryGeomEquiv r h.val) (x : Matrix (Fin m) (Fin r) E) :
    sphericalOrbitSection g hcomm (Quotient.mk _ x) = g (latticeIndicator r L₀) x := rfl
end SphericalSection
/-! ### Concrete Local Self-Dual Lattice Realizations -/
section ConcreteLocalLattice
/-- Scalar-multiplied `E`-lattice `c • E^m ≤ Fin m → QuadraticAlgebra R a b`. -/
def scaledLattice {R : Type*} [CommRing R] (c : R) (m : ℕ) (a b : R) : Submodule (QuadraticAlgebra
    R a b) (Fin m → QuadraticAlgebra R a b) :=
  ⟨⟨⟨{ x | ∃ u : Fin m → QuadraticAlgebra R a b, c • u = x },
    fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ + u₂, by rw [smul_add, hu₁, hu₂]⟩⟩, ⟨0, smul_zero c⟩⟩,
    fun z _ ⟨u, hu⟩ ↦ ⟨z • u, funext fun i ↦ by
      rw [← hu]
      dsimp only [Pi.smul_apply]
      rw [smul_eq_mul, smul_eq_mul, (mul_smul_comm c z (u i)).symm]⟩⟩
private theorem hermitianInnerProduct_base_smul_left {R : Type*} [CommRing R] {a b : R} {m : ℕ} (H
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b)) (c : R) (u y : Fin m → QuadraticAlgebra R a
    b) : hermitianInnerProduct H (c • u) y = c • hermitianInnerProduct H u y := by
  simp only [hermitianInnerProduct, dotProduct, Pi.star_apply, Pi.smul_apply, star_base_smul,
    smul_mul_assoc, ← Finset.smul_sum]
private theorem hermitianInnerProduct_base_smul_right {R : Type*} [CommRing R] {a b : R} {m : ℕ} (H
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra R a b)) (c : R) (x v : Fin m → QuadraticAlgebra R a
    b) : hermitianInnerProduct H x (c • v) = c • hermitianInnerProduct H x v := by
  simp only [hermitianInnerProduct, dotProduct, Matrix.mulVec, Pi.smul_apply, mul_smul_comm, ←
    Finset.smul_sum]
private theorem zmod_mul_eq_zero_iff_exists_mul {N d₁ d₂ : ℕ} (hN : N = d₁ * d₂) (hd₁ : 0 < d₁)
    [NeZero N] (t : ZMod N) : (d₁ : ZMod N) * t = 0 ↔ ∃ s : ZMod N, (d₂ : ZMod N) * s = t := by
  refine ⟨fun h0 ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hcast : ((d₁ * t.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rwa [ZMod.natCast_zmod_val]
    have hdvd_mul : d₁ * d₂ ∣ d₁ * t.val := hN ▸ (ZMod.natCast_eq_zero_iff (d₁ * t.val) N).mp hcast
    rcases (Nat.mul_dvd_mul_iff_left hd₁).mp hdvd_mul with ⟨k, hk⟩
    exact ⟨(k : ZMod N), by rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩
  · rw [← hs, ← mul_assoc, ← Nat.cast_mul, ← hN, ZMod.natCast_self, zero_mul]
private theorem dualLattice_scaledLattice_zmod_mul {N d₁ d₂ m : ℕ} (hN : N = d₁ * d₂) (hd₁ : 0 <
    d₁) [NeZero N] {a b : ZMod N} (hunr : IsUnramifiedQuadratic (ZMod N) a b) {H : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra (ZMod N) a b)} (hdet : IsUnit H.det) : dualLattice ZMod.stdAddChar H
    (scaledLattice (d₁ : ZMod N) m a b) = scaledLattice (d₂ : ZMod N) m a b := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hHy : ∀ i : Fin m, (d₁ : ZMod N) • (H *ᵥ y) i = 0 := fun i ↦ by
      refine smul_eq_zero_of_mul_quadraticTracePairing_eq_zero hunr (d₁ : ZMod N) ((H *ᵥ y) i)
        fun z ↦ ?_
      have hxmem : (d₁ : ZMod N) • Pi.single i z ∈ scaledLattice (d₁ : ZMod N) m a b :=
        ⟨Pi.single i z, rfl⟩
      have hspec := hy _ hxmem
      rw [traceAddChar_apply, hermitianInnerProduct_base_smul_left,
        hermitianInnerProduct_single_left, LinearMap.map_smul, smul_eq_mul] at hspec
      exact ZMod.injective_stdAddChar (hspec.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have hcoord : ∀ i : Fin m, ∃ w : QuadraticAlgebra (ZMod N) a b,
        (d₂ : ZMod N) • w = (H *ᵥ y) i := fun i ↦ by
      rcases (zmod_mul_eq_zero_iff_exists_mul hN hd₁ _).mp (by
        simpa only [QuadraticAlgebra.re_smul, smul_eq_mul, QuadraticAlgebra.re_zero] using
          congr_arg QuadraticAlgebra.re (hHy i)) with ⟨s₁, hs₁⟩
      rcases (zmod_mul_eq_zero_iff_exists_mul hN hd₁ _).mp (by
        simpa only [QuadraticAlgebra.im_smul, smul_eq_mul, QuadraticAlgebra.im_zero] using
          congr_arg QuadraticAlgebra.im (hHy i)) with ⟨s₂, hs₂⟩
      refine ⟨⟨s₁, s₂⟩, ?_⟩
      ext
      · simpa only [QuadraticAlgebra.re_smul, smul_eq_mul] using hs₁
      · simpa only [QuadraticAlgebra.im_smul, smul_eq_mul] using hs₂
    choose w hw using hcoord
    refine ⟨H⁻¹ *ᵥ w, ?_⟩
    have hw_vec : (d₂ : ZMod N) • w = H *ᵥ y := funext hw
    have hsmul_inv : (d₂ : ZMod N) • (H⁻¹ *ᵥ w) = H⁻¹ *ᵥ ((d₂ : ZMod N) • w) := funext fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    rw [hsmul_inv, hw_vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec]
  · rcases (show ∃ u, (d₁ : ZMod N) • u = x from hx) with ⟨u, rfl⟩
    rcases (show ∃ v, (d₂ : ZMod N) • v = y from hy) with ⟨v, rfl⟩
    have h0 : ((d₁ : ZMod N) * (d₂ : ZMod N)) = 0 := by
      rw [← Nat.cast_mul, ← hN, ZMod.natCast_self]
    rw [hermitianInnerProduct_base_smul_left, hermitianInnerProduct_base_smul_right, smul_smul, h0,
      zero_smul, AddChar.map_zero_eq_one]
/-- Self-duality and cardinality `|q • E^m| = q ^ (2 * m)` over `ZMod (q ^ 2)` (`1 < q`). -/
theorem scaledLattice_zmod_sq_selfDual_and_card {q m : ℕ} (hq : 1 < q) [NeZero (q ^ 2)] {a b : ZMod
    (q ^ 2)} (hunr : IsUnramifiedQuadratic (ZMod (q ^ 2)) a b) {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra (ZMod (q ^ 2)) a b)} (hH : H.IsHermitian) (hdet : IsUnit H.det) :
    IsSelfDualLattice ZMod.stdAddChar H (scaledLattice (q : ZMod (q ^ 2)) m a b) ∧ Nat.card
    (scaledLattice (q : ZMod (q ^ 2)) m a b) = q ^ (2 * m) := by
  have hsd : IsSelfDualLattice ZMod.stdAddChar H (scaledLattice (q : ZMod (q ^ 2)) m a b) :=
    dualLattice_scaledLattice_zmod_mul (sq q) (lt_trans zero_lt_one hq) hunr hdet
  have hcard := card_mul_card_dualLattice_eq (ZMod.isPrimitive_stdAddChar (q ^ 2)) hunr hH hdet
    (scaledLattice (q : ZMod (q ^ 2)) m a b)
  rw [hsd] at hcard
  have hV : Fintype.card (Fin m → QuadraticAlgebra (ZMod (q ^ 2)) a b) = (q ^ (2 * m)) ^ 2 := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin]
    have hE : Fintype.card (QuadraticAlgebra (ZMod (q ^ 2)) a b) = q ^ 4 := by
      rw [Fintype.card_congr (QuadraticAlgebra.equivProd a b), Fintype.card_prod, ZMod.card]
      ring
    rw [hE]
    ring
  rw [hV, ← sq] at hcard
  exact ⟨hsd, Nat.pow_left_injective (by decide : 2 ≠ 0) hcard⟩
private theorem isConductorZeroLattice_scaledLattice_zmod_sq {q m r : ℕ} [NeZero (q ^ 2)] (a b :
    ZMod (q ^ 2)) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra (ZMod (q ^ 2)) a b)) :
    IsConductorZeroLattice r ZMod.stdAddChar H (scaledLattice (q : ZMod (q ^ 2)) m a b) := by
  intro B _ x hx
  have hmom : hermitianMomentMatrix H x x = 0 := Matrix.ext fun j₁ j₂ ↦ by
    rcases (show ∃ u₁, (q : ZMod (q ^ 2)) • u₁ = fun i ↦ x i j₁ from hx j₁) with ⟨u₁, hu₁⟩
    rcases (show ∃ u₂, (q : ZMod (q ^ 2)) • u₂ = fun i ↦ x i j₂ from hx j₂) with ⟨u₂, hu₂⟩
    have h0 : ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) = 0 := by
      rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
    rw [hermitianMomentMatrix_apply, ← hu₁, ← hu₂, hermitianInnerProduct_base_smul_left,
      hermitianInnerProduct_base_smul_right, smul_smul, h0, zero_smul, Matrix.zero_apply]
  rw [hmom, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one]
/-- Conductor-`0` character filtration on `ZMod (p ^ 3)` (`1 < p`). -/
theorem conductorZeroChar_zmod_cube {p : ℕ} (hp : 1 < p) [NeZero (p ^ 3)] : (∀ t : ZMod (p ^ 3),
    ZMod.stdAddChar.mulShift (p : ZMod (p ^ 3)) ((p ^ 2 : ZMod (p ^ 3)) * t) = 1) ∧
    ZMod.stdAddChar.mulShift (p : ZMod (p ^ 3)) (p : ZMod (p ^ 3)) ≠ 1 := by
  refine ⟨fun t ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [AddChar.mulShift_apply, ← mul_assoc]
    rw [show (p : ZMod (p ^ 3)) * (p ^ 2 : ZMod (p ^ 3)) = 0 by
      rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self], zero_mul, AddChar.map_zero_eq_one]
  · simp only [AddChar.mulShift_apply] at h1
    have h0 := ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    rw [← Nat.cast_mul] at h0
    have hdvd := (ZMod.natCast_eq_zero_iff (p * p) (p ^ 3)).mp h0
    have hlt : p * p < p ^ 3 := by nlinarith
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by positivity) hdvd) hlt
/-- Arithmetic parameters `(q, m, r, a)` of a local unramified Hermitian lattice realization. -/
@[scoped ext] structure UnramifiedLatticePair where
  /-- Residue-quotient scale `q` specifying `ZMod (q ^ 2)` and lattice `q • E^m`. -/
  residueScale : ℕ
  /-- Hermitian dimension `m = dim_E V_v`. -/
  hermitianDim : ℕ
  /-- Isotropic Siegel Lagrangian rank `r` of `W_v`. -/
  siegelRank : ℕ
  /-- Integer norm parameter `a` specifying `QuadraticAlgebra (ZMod (q ^ 2)) a 0`. -/
  quadParam : ℤ
/-- Ground local lattice pair `(q, m, r, a) = (3, 4, 2, -7)` (`U(4) × U(2, 2)` over `ZMod 9`). -/
def ternaryRankFourPair : UnramifiedLatticePair := ⟨3, 4, 2, -7⟩
/-- Ground local lattice pair `(q, m, r, a) = (5, 9, 6, 8)` (`U(9) × U(6, 6)` over `ZMod 25`). -/
def quinticRankNinePair : UnramifiedLatticePair := ⟨5, 9, 6, 8⟩
/-- Total `E`-dimension `2r` of the split skew-Hermitian space `W_v = X_v ⊕ X_v^*`. -/
def skewHermitianDim (P : UnramifiedLatticePair) : ℕ := 2 * P.siegelRank
/-- `E`-rank `m * r` of the Lagrangian matrix module `V_v^r`. -/
def oscillatoryModuleRank (P : UnramifiedLatticePair) : ℕ := P.hermitianDim * P.siegelRank
/-- Scoped `NeZero` instance on `ternaryRankFourPair.residueScale`. -/
scoped instance instNeZeroTernaryScale : NeZero ternaryRankFourPair.residueScale := ⟨by decide⟩
/-- Scoped `NeZero` instance on `quinticRankNinePair.residueScale`. -/
scoped instance instNeZeroQuinticScale : NeZero quinticRankNinePair.residueScale := ⟨by decide⟩
/-- Scoped `NeZero` instance on `P.residueScale ^ 2` whenever `P.residueScale` is nonzero. -/
scoped instance instNeZeroPairModulus (P : UnramifiedLatticePair) [NeZero P.residueScale] : NeZero
    (P.residueScale ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne P.residueScale)⟩
/-- Canonical scaled submodule `q • E^m` attached to `P : UnramifiedLatticePair`. -/
def pairLattice (P : UnramifiedLatticePair) : Submodule (QuadraticAlgebra (ZMod (P.residueScale ^
    2)) (P.quadParam : ZMod (P.residueScale ^ 2)) 0) (Fin P.hermitianDim → QuadraticAlgebra (ZMod
    (P.residueScale ^ 2)) (P.quadParam : ZMod (P.residueScale ^ 2)) 0) :=
  scaledLattice (P.residueScale : ZMod (P.residueScale ^ 2)) P.hermitianDim (P.quadParam : _) 0
/-- Canonical indicator `1_{L^r}` at Siegel rank `P.siegelRank` for `P : UnramifiedLatticePair`. -/
noncomputable def pairSiegelIndicator (P : UnramifiedLatticePair) : Matrix (Fin P.hermitianDim)
    (Fin P.siegelRank) (QuadraticAlgebra (ZMod (P.residueScale ^ 2)) (P.quadParam : ZMod
    (P.residueScale ^ 2)) 0) → ℂ := latticeIndicator P.siegelRank (pairLattice P)
/-- Predicate certifying an unramified non-degenerate `UnramifiedLatticePair` with `r ≥ 2`. -/
def IsUnramifiedLatticePair (P : UnramifiedLatticePair) : Prop :=
  1 < P.residueScale ∧ 2 ≤ P.hermitianDim ∧ 2 ≤ P.siegelRank ∧
    IsUnramifiedQuadratic (ZMod (P.residueScale ^ 2)) (P.quadParam : ZMod (P.residueScale ^ 2)) 0
/-- Ground witness that `ternaryRankFourPair` satisfies `IsUnramifiedLatticePair`. -/
theorem isUnramifiedLatticePair_ternaryRankFourPair : IsUnramifiedLatticePair ternaryRankFourPair :=
  ⟨by decide, by decide, by decide, isUnramifiedQuadratic_zmodNine_negSeven_zero⟩
/-- Ground witness that `quinticRankNinePair` satisfies `IsUnramifiedLatticePair`. -/
theorem isUnramifiedLatticePair_quinticRankNinePair : IsUnramifiedLatticePair quinticRankNinePair :=
  ⟨by decide, by decide, by decide, isUnramifiedQuadratic_zmodTwentyFive_eight_zero⟩
/-- Self-duality, conductor-`0` integrality, rank lower bounds, and unit zero-evaluation for `P`. -/
theorem pairLattice_properties {P : UnramifiedLatticePair} [NeZero P.residueScale] (hP :
    IsUnramifiedLatticePair P) : IsSelfDualLattice ZMod.stdAddChar 1 (pairLattice P) ∧
    IsConductorZeroLattice P.siegelRank ZMod.stdAddChar 1 (pairLattice P) ∧ 4 ≤ skewHermitianDim P
    ∧ 4 ≤ oscillatoryModuleRank P ∧ pairSiegelIndicator P 0 = 1 := by
  have hdet1 : IsUnit (1 : Matrix (Fin P.hermitianDim) (Fin P.hermitianDim) (QuadraticAlgebra (ZMod
      (P.residueScale ^ 2)) (P.quadParam : ZMod (P.residueScale ^ 2)) 0)).det := by
    simpa only [Matrix.det_one] using isUnit_one
  exact ⟨(scaledLattice_zmod_sq_selfDual_and_card hP.1 hP.2.2.2 Matrix.isHermitian_one hdet1).1,
    isConductorZeroLattice_scaledLattice_zmod_sq (P.quadParam : ZMod (P.residueScale ^ 2)) 0 1,
    Nat.mul_le_mul_left 2 hP.2.2.1, Nat.mul_le_mul hP.2.1 hP.2.2.1,
    latticeIndicator_zero P.siegelRank (pairLattice P)⟩
/-- Standalone ground self-duality witness for `ternaryRankFourPair` (`m = 4, r = 2`). -/
theorem isSelfDualLattice_ternaryRankFourPair :
    IsSelfDualLattice ZMod.stdAddChar 1 (pairLattice ternaryRankFourPair) :=
  (pairLattice_properties isUnramifiedLatticePair_ternaryRankFourPair).1
/-- Standalone ground self-duality witness for `quinticRankNinePair` (`m = 9, r = 6`). -/
theorem isSelfDualLattice_quinticRankNinePair :
    IsSelfDualLattice ZMod.stdAddChar 1 (pairLattice quinticRankNinePair) :=
  (pairLattice_properties isUnramifiedLatticePair_quinticRankNinePair).1
/-- Standalone ground conductor-`0` witness for `ternaryRankFourPair` (`m = 4, r = 2`). -/
theorem isConductorZeroLattice_ternaryRankFourPair : IsConductorZeroLattice
    ternaryRankFourPair.siegelRank ZMod.stdAddChar 1 (pairLattice ternaryRankFourPair) :=
  (pairLattice_properties isUnramifiedLatticePair_ternaryRankFourPair).2.1
/-- Standalone ground conductor-`0` witness for `quinticRankNinePair` (`m = 9, r = 6`). -/
theorem isConductorZeroLattice_quinticRankNinePair : IsConductorZeroLattice
    quinticRankNinePair.siegelRank ZMod.stdAddChar 1 (pairLattice quinticRankNinePair) :=
  (pairLattice_properties isUnramifiedLatticePair_quinticRankNinePair).2.1
/-- Archimedean Bargmann-Fock dual-pair grading `(m, r, σ, k₀)` paired with local parameters `P`. -/
noncomputable def archimedeanDualPairGrading (P : UnramifiedLatticePair) (σ : ℝ) (k₀ : ℤ) :
    DualPairGrading := ⟨P.hermitianDim, P.siegelRank, σ, k₀⟩
/-- Two-place archimedean Fock and non-archimedean self-dual lattice intertwining for `P`. -/
theorem archimedean_lattice_dualPair_intertwining {P : UnramifiedLatticePair}
    [NeZero P.residueScale] (hP : IsUnramifiedLatticePair P) {σ : ℝ} (hσ : 0 < σ) (k₀ : ℤ)
    (g₁ : Matrix.unitaryGroup (Fin P.hermitianDim) ℂ)
    (g₂ : Matrix.unitaryGroup (Fin P.siegelRank) ℂ) {d : ℕ}
    {Q : MvPolynomial (Fin (dualPairTotalRank (archimedeanDualPairGrading P σ k₀))) ℂ}
    (hQ : Q.IsHomogeneous d) {χ : (QuadraticAlgebra (ZMod (P.residueScale ^ 2))
      (P.quadParam : ZMod (P.residueScale ^ 2)) 0)ˣ →* ℂˣ} (hχ : IsUnramifiedUnitChar χ)
    {k : (Matrix (Fin P.hermitianDim) (Fin P.siegelRank) (QuadraticAlgebra
      (ZMod (P.residueScale ^ 2)) (P.quadParam : ZMod (P.residueScale ^ 2)) 0) → ℂ) ≃ₗ[ℂ]
      (Matrix (Fin P.hermitianDim) (Fin P.siegelRank) (QuadraticAlgebra
      (ZMod (P.residueScale ^ 2)) (P.quadParam : ZMod (P.residueScale ^ 2)) 0) → ℂ)}
    (hk : k ∈ hyperspecialSiegelSubgroup (r := P.siegelRank)
      (ZMod.isPrimitive_stdAddChar (P.residueScale ^ 2)) hP.2.2.2 χ Matrix.isHermitian_one
      (by simpa only [Matrix.det_one] using isUnit_one)) :
    IsWellScaledDualPair (archimedeanDualPairGrading P σ k₀) ∧
      dualPairTotalRank (archimedeanDualPairGrading P σ k₀) = oscillatoryModuleRank P ∧
      (dualPairGradingAct (archimedeanDualPairGrading P σ k₀) g₁ g₂ Q).IsHomogeneous d ∧
      dualPairGradingInner (archimedeanDualPairGrading P σ k₀) 1 1 *
        sphericalSiegelSection P.siegelRank (pairLattice P) k = 1 := by
  have hG : IsWellScaledDualPair (archimedeanDualPairGrading P σ k₀) :=
    (isWellScaledDualPair_iff _).mpr ⟨hP.2.1, le_trans (by decide : 1 ≤ 2) hP.2.2.1, hσ⟩
  have hfock := dualPairGrading_comm_and_homogeneous hG g₁ g₂ hQ
  have hprop := pairLattice_properties hP
  have hsph : sphericalSiegelSection P.siegelRank (pairLattice P) k = 1 := by
    simpa only [one_mul, sphericalSiegelSection_one] using sphericalSiegelSection_right_invariant
      (ZMod.isPrimitive_stdAddChar (P.residueScale ^ 2)) hP.2.2.2 hχ Matrix.isHermitian_one
      (by simpa only [Matrix.det_one] using isUnit_one) hprop.1 hprop.2.1 1 hk
  exact ⟨hG, dualPairTotalRank_eq _, hfock.2.1, by rw [hfock.2.2, hsph, mul_one]⟩
end ConcreteLocalLattice
/-! ### Hypothesis-Sharpness Counterexamples -/
section Sharpness
variable {R : Type*} [CommRing R] {a b : R} {m r : ℕ} {ψ : AddChar R ℂ} {H : Matrix (Fin m) (Fin m)
  (QuadraticAlgebra R a b)} {L : Submodule (QuadraticAlgebra R a b) (Fin m → QuadraticAlgebra R a
  b)}
/-- Sharpness (a): for `L < L^*` (`[L^* : L] > 1`) and `1 ≤ r`, `F_{ψ,H}(1_{L^r}) ≠ 1_{L^r}`. -/
theorem latticeFourierMap_indicator_ne_of_strict_sublattice [Fintype R] (hψ : ψ.IsPrimitive) (hunr
    : IsUnramifiedQuadratic R a b) (hH : H.IsHermitian) (hdet : IsUnit H.det) (hr : 1 ≤ r) (hle : L
    ≤ dualLattice ψ H L) (hgt : 1 < L.toAddSubgroup.relIndex (dualLattice ψ H L).toAddSubgroup) :
    latticeFourierMap ψ H (latticeIndicator r L) 0 ≠ latticeIndicator r L 0 ∧ weylFourierEquiv (r
    := r) hψ hunr hH hdet (latticeIndicator r L) ≠ latticeIndicator r L := by
  have heval := latticeFourierMap_latticeIndicator (r := r) hψ hunr hH hdet L hle 0
  rw [latticeIndicator_zero, mul_one] at heval
  have hlt1 : (L.toAddSubgroup.relIndex (dualLattice ψ H L).toAddSubgroup : ℝ) ^ (-(r : ℝ) / 2) <
      1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hgt)
      (by have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          linarith)
  have hne0 : latticeFourierMap ψ H (latticeIndicator r L) 0 ≠ latticeIndicator r L 0 := by
    rw [heval, latticeIndicator_zero]
    exact fun heq ↦ ne_of_lt hlt1 (Complex.ofReal_injective heq)
  exact ⟨hne0, fun hfix ↦ hne0 (by simpa only [weylFourierEquiv_apply] using congr_fun hfix 0)⟩
/-- Concrete rank-`m ≥ 2` sharpness (a): `9 • E^m` over `ZMod 27` breaks Weyl fixation. -/
theorem nonSelfDual_scaledLattice_breaks_weyl {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) : scaledLattice
    (9 : ZMod 27) m (-1) 0 ≠ ⊥ ∧ latticeFourierMap ZMod.stdAddChar (1 : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra (ZMod 27) (-1) 0)) (latticeIndicator r (scaledLattice (9 : ZMod 27) m (-1)
    0)) ≠ latticeIndicator r (scaledLattice (9 : ZMod 27) m (-1) 0) := by
  set L9 := scaledLattice (9 : ZMod 27) m (-1) 0
  set L3 := scaledLattice (3 : ZMod 27) m (-1) 0
  have hunr27 := isUnramifiedQuadratic_zmodTwentySeven_negOne_zero
  have hdet1 : IsUnit (1 : Matrix (Fin m) (Fin m) (QuadraticAlgebra (ZMod 27) (-1) 0)).det := by
    simpa only [Matrix.det_one] using isUnit_one
  let i₀ : Fin m := ⟨0, by omega⟩
  let e₀ : Fin m → QuadraticAlgebra (ZMod 27) (-1) 0 := Pi.single i₀ 1
  have hne_bot : L9 ≠ ⊥ := fun hbot ↦ by
    have hmem : (9 : ZMod 27) • e₀ ∈ L9 := ⟨e₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hi₀ := congr_arg QuadraticAlgebra.re (congr_fun hmem i₀)
    simp only [e₀, Pi.smul_apply, Pi.single_eq_same, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.re_one, smul_eq_mul, mul_one, Pi.zero_apply, QuadraticAlgebra.re_zero] at hi₀
    exact (by decide : (9 : ZMod 27) ≠ 0) hi₀
  have hdual : dualLattice ZMod.stdAddChar 1 L9 = L3 :=
    dualLattice_scaledLattice_zmod_mul (d₁ := 9) (d₂ := 3) rfl (by decide) hunr27 hdet1
  have hle : L9 ≤ dualLattice ZMod.stdAddChar 1 L9 := hdual.symm ▸
    fun x ⟨u, hu⟩ ↦ ⟨(3 : ZMod 27) • u, (smul_smul (3 : ZMod 27) (3 : ZMod 27) u).trans hu⟩
  have hwnot : (3 : ZMod 27) • e₀ ∉ L9 := fun ⟨u, hu⟩ ↦ by
    have hm := congr_arg (fun z ↦ (3 : ZMod 27) * z.re) (congr_fun hu i₀)
    simp only [e₀, Pi.smul_apply, Pi.single_eq_same, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.re_one, smul_eq_mul, mul_one, ← mul_assoc] at hm
    rw [(by decide : ((3 : ZMod 27) * (9 : ZMod 27)) = 0), zero_mul] at hm
    exact (by decide : ((3 : ZMod 27) * (3 : ZMod 27)) ≠ 0) hm.symm
  have hgt : 1 < L9.toAddSubgroup.relIndex (dualLattice ZMod.stdAddChar 1 L9).toAddSubgroup := by
    have hle_add : L9.toAddSubgroup ≤ (dualLattice ZMod.stdAddChar 1 L9).toAddSubgroup := hle
    have hpos := relIndex_pos_of_finite L9.toAddSubgroup
      (dualLattice ZMod.stdAddChar 1 L9).toAddSubgroup
    by_contra hle1
    have h1 : L9.toAddSubgroup.relIndex (dualLattice ZMod.stdAddChar 1 L9).toAddSubgroup = 1 := by
      omega
    have hrel := AddSubgroup.relIndex_mul_card L9.toAddSubgroup
      (dualLattice ZMod.stdAddChar 1 L9).toAddSubgroup
    rw [inf_of_le_left hle_add, h1, one_mul] at hrel
    exact hwnot ((SetLike.ext_iff.mp (AddSubgroup.eq_of_le_of_card_ge hle_add (le_of_eq hrel.symm))
      _).mpr (hdual.symm ▸ ⟨e₀, rfl⟩))
  exact ⟨hne_bot, fun hfix ↦ (latticeFourierMap_indicator_ne_of_strict_sublattice
    (ZMod.isPrimitive_stdAddChar 27) hunr27 Matrix.isHermitian_one hdet1 hr hle hgt).1 (congr_fun
    hfix 0)⟩
/-- Sharpness (b): a ramified character nontrivial on `c * tr_{E/R}(⟨v₀, v₀⟩_H)` breaks `n(B)`. -/
theorem siegelUnipotentEquiv_indicator_ne_of_ramified (hr : 1 ≤ r) {v₀ : Fin m → QuadraticAlgebra R
    a b} (hv₀ : v₀ ∈ L) (c : R) (hram : ψ (c * QuadraticAlgebra.trace (hermitianInnerProduct H v₀
    v₀)) ≠ 1) : ∃ B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b), B.IsHermitian ∧
    siegelUnipotentEquiv ψ H B (latticeIndicator r L) ≠ latticeIndicator r L := by
  classical
  let j₀ : Fin r := ⟨0, hr⟩
  let B : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b) :=
    c • (1 : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b))
  have hB : B.IsHermitian := Matrix.ext fun j₁ j₂ ↦ by
    have h1ij : star ((1 : Matrix (Fin r) (Fin r) (QuadraticAlgebra R a b)) j₂ j₁) = (1 : Matrix
      (Fin r) (Fin r) (QuadraticAlgebra R a b)) j₁ j₂ := by
      rw [← Matrix.conjTranspose_apply, Matrix.isHermitian_one.eq]
    simp only [B, Matrix.conjTranspose_apply, Matrix.smul_apply, star_base_smul, h1ij]
  refine ⟨B, hB, fun hfix ↦ hram ?_⟩
  let x₀ : Matrix (Fin m) (Fin r) (QuadraticAlgebra R a b) :=
    Matrix.of fun i j ↦ if j = j₀ then v₀ i else 0
  have hx₀ : x₀ ∈ multiLattice r L := fun j ↦ by
    by_cases hj : j = j₀
    · simpa only [x₀, Matrix.of_apply, hj, ↓reduceIte] using hv₀
    · have hz : (fun i ↦ x₀ i j) = 0 := funext fun i ↦ by
        simp only [x₀, Matrix.of_apply, hj, ↓reduceIte, Pi.zero_apply]
      rw [hz]
      exact L.zero_mem
  have hpt := congr_fun hfix x₀
  rw [siegelUnipotentEquiv_apply, latticeIndicator_of_mem hx₀, mul_one] at hpt
  have htr : Matrix.trace (B * hermitianMomentMatrix H x₀ x₀) = c • hermitianInnerProduct H v₀ v₀
    := by
    have hz0 : (fun _ : Fin m ↦ (0 : QuadraticAlgebra R a b)) = 0 := rfl
    simp only [B, smul_mul_assoc, Matrix.one_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_apply, ← Finset.smul_sum]
    rw [Finset.sum_eq_single j₀
      (fun j _ hjne ↦ by
        simp only [hermitianMomentMatrix_apply, x₀, Matrix.of_apply, hjne, ↓reduceIte, hz0,
          hermitianInnerProduct, star_zero, zero_dotProduct])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀)))]
    simp only [hermitianMomentMatrix_apply, x₀, Matrix.of_apply, ↓reduceIte]
  rw [htr, traceAddChar_apply, LinearMap.map_smul, smul_eq_mul] at hpt
  exact hpt
/-- Concrete rank-`m ≥ 2` sharpness (b): ramified `ZMod.stdAddChar` on `ZMod 27` breaks `n(B)`. -/
theorem ramifiedChar_zmodTwentySeven_breaks_unipotent {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) : ∃ B :
    Matrix (Fin r) (Fin r) (QuadraticAlgebra (ZMod 27) (-1) 0), B.IsHermitian ∧
    siegelUnipotentEquiv ZMod.stdAddChar (1 : Matrix (Fin m) (Fin m) (QuadraticAlgebra (ZMod 27)
    (-1) 0)) B (latticeIndicator r (scaledLattice (3 : ZMod 27) m (-1) 0)) ≠ latticeIndicator r
    (scaledLattice (3 : ZMod 27) m (-1) 0) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let e₀ : Fin m → QuadraticAlgebra (ZMod 27) (-1) 0 := Pi.single i₀ 1
  refine siegelUnipotentEquiv_indicator_ne_of_ramified hr
    (show (3 : ZMod 27) • e₀ ∈ scaledLattice (3 : ZMod 27) m (-1) 0 from ⟨e₀, rfl⟩) 1 ?_
  have hip : hermitianInnerProduct (1 : Matrix (Fin m) (Fin m) (QuadraticAlgebra (ZMod 27) (-1) 0))
    ((3 : ZMod 27) • e₀) ((3 : ZMod 27) • e₀) = algebraMap (ZMod 27) _ 9 := by
    rw [hermitianInnerProduct_base_smul_left, hermitianInnerProduct_base_smul_right]
    dsimp only [e₀]
    rw [hermitianInnerProduct_single_left, Matrix.one_mulVec, Pi.single_eq_same, star_one, mul_one,
      smul_smul, Algebra.smul_def, mul_one]
    rfl
  rw [hip, QuadraticAlgebra.trace_algebraMap, one_mul]
  exact fun h1 ↦ (by decide : (2 * (9 : ZMod 27)) ≠ 0) (ZMod.injective_stdAddChar (h1.trans
    ZMod.stdAddChar.map_zero_eq_one.symm))
end Sharpness
end ClassicalGroups.LatticeWeilRealization
