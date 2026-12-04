module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import PaperLib.AlgebraicGeometry.Grassmannian.AffineChart
public import PaperLib.AlgebraicGeometry.Grassmannian.OddOrthogonal

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Grassmannian.Chart.Isotropic

/-!
# Witt Polynomial Coordinate Charts and Global Geometry of Odd Orthogonal Grassmannians

Because `Module.Grassmannian.scheme R M k` classifies submodules `N ≤ A ⊗[R] M` whose quotient
`(A ⊗[R] M) ⧸ N` is finite locally free of rank `k`, the **odd orthogonal Grassmannian**
`OG(n, M, B)` of rank-`n` `B`-isotropic subbundles of a rank-`(2n + 1)` symmetric bilinear module
`(M, B)` is canonically the closed subscheme
`(Module.Grassmannian.schemeIsotropicLocus (n + 1) B).subscheme` inside
`Module.Grassmannian.scheme R M (n + 1)` at complementary quotient rank `k = n + 1`.

Building on `PaperLib.AlgebraicGeometry.Grassmannian.OddOrthogonal`, this module establishes:

1. **Witt polynomial coordinate rings**:
   over any commutative ring `R` with `[Invertible (2 : R)]`, explicit graph matrices
   `wittChartMatrix c w`, coordinate projections `wittChartCoordOfMatrix Φ`, the functor-of-points
   bijection `wittChartEquiv`, and the `R`-algebra isomorphism `wittQuotientMvPolynomialAlgEquiv`
   identifying the universal isotropic quotient of `ChartAlgebra R (b ∘ Sum.inr)` with
   `MvPolynomial (WittChartCoord n) R`.
2. **Relative affine-space Witt chart open immersions**:
   Cartesian pullback squares `isPullback_wittSpecChartι` and `isPullback_wittAffineSpaceChartι`,
   open immersions `wittSpecChartι`, `wittAffineSpaceChartι`, and `wittAffineSpaceChartι₀`, and
   open-image characterization `range_wittAffineSpaceChartι`.
3. **Global geometry and concrete `ℚ`-witnesses**:
   properness `isProper_schemeIsotropicLocus_toSpec` over any commutative ring `R`
   (`[Module.Finite R M]`); pairwise Witt-chart overlap `nonempty_range_wittAffineSpaceChartι_inter`
   over infinite fields; and over `[IsAlgClosed K]` with `[Invertible (2 : K)]` and
   `Module.finrank K V = 2 * n + 1`, the Witt affine-space open cover
   `exists_mem_range_wittAffineSpaceChartι`, `SmoothOfRelativeDimension (oddOrthogonalDim n)`,
   `Smooth`, `Flat`, `IsRegular`, `IsNormalScheme`, `Scheme.IsCohenMacaulay`, `IsReduced`,
   `IsIntegral`, and `topologicalKrullDim = oddOrthogonalDim n`, together with concrete
   `ℚ`-witnesses for `OG(1, 3)`.

## Main declarations

* `Module.Grassmannian.wittChartMatrix`, `Module.Grassmannian.wittChartCoordOfMatrix`,
  `Module.Grassmannian.wittChartEquiv`, `Module.Grassmannian.wittQuotientMvPolynomialAlgEquiv`:
  Witt chart matrices, point equivalence, and polynomial coordinate ring isomorphism.
* `Module.Grassmannian.wittSpecChartι`, `Module.Grassmannian.wittAffineSpaceChartι`,
  `Module.Grassmannian.wittAffineSpaceChartι₀`, `Module.Grassmannian.isPullback_wittSpecChartι`,
  `Module.Grassmannian.isPullback_wittAffineSpaceChartι`,
  `Module.Grassmannian.range_wittAffineSpaceChartι`: Cartesian Witt open immersions from relative
  affine space into `(schemeIsotropicLocus (n + 1) B).subscheme`.
* `Module.Grassmannian.isProper_schemeIsotropicLocus_toSpec`,
  `Module.Grassmannian.nonempty_range_wittAffineSpaceChartι_inter`,
  `Module.Grassmannian.exists_mem_range_wittAffineSpaceChartι`,
  `Module.Grassmannian.smoothOfRelativeDimension_oddOrthogonal_toSpec`,
  `Module.Grassmannian.smooth_oddOrthogonal_toSpec`,
  `Module.Grassmannian.flat_oddOrthogonal_toSpec`,
  `Module.Grassmannian.isRegular_oddOrthogonal`,
  `Module.Grassmannian.isNormalScheme_oddOrthogonal`,
  `Module.Grassmannian.isCohenMacaulay_oddOrthogonal`,
  `Module.Grassmannian.isReduced_oddOrthogonal`,
  `Module.Grassmannian.isIntegral_oddOrthogonal`,
  `Module.Grassmannian.topologicalKrullDim_oddOrthogonal`: global algebro-geometric properties of
  the odd orthogonal Grassmannian.
* `Module.Grassmannian.ratThreeWittForm`,
  `Module.Grassmannian.ratThreeWittForm_nonisotropic_witness`,
  `Module.Grassmannian.nonempty_oddOrthogonal_rat_fin_three`: concrete `ℚ`-witnesses at `n = 1`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct MvPolynomial

namespace Module.Grassmannian

/-! ### 1. Witt polynomial coordinate rings -/

section WittChartCoordProj

universe u v w

/-- Projection reading off the `n + n.choose 2` free Witt chart coordinates of `Φ`. -/
def wittChartCoordOfMatrix {n : ℕ} {A : Type w} (Φ : Matrix (Fin n) (Fin (n + 1)) A) :
    WittChartCoord n → A :=
  Sum.elim (fun i ↦ Φ i 0) fun p ↦ Φ p.1.1 p.1.2.succ

/-- Defining formula for `wittChartCoordOfMatrix`. -/
theorem wittChartCoordOfMatrix_def {n : ℕ} {A : Type w} (Φ : Matrix (Fin n) (Fin (n + 1)) A) :
    wittChartCoordOfMatrix Φ = Sum.elim (fun i ↦ Φ i 0) fun p ↦ Φ p.1.1 p.1.2.succ := (rfl)

@[simp, grind =]
theorem wittChartCoordOfMatrix_inl {n : ℕ} {A : Type w} (Φ : Matrix (Fin n) (Fin (n + 1)) A)
    (i : Fin n) : wittChartCoordOfMatrix Φ (.inl i) = Φ i 0 := (rfl)

@[simp, grind =]
theorem wittChartCoordOfMatrix_inr {n : ℕ} {A : Type w} (Φ : Matrix (Fin n) (Fin (n + 1)) A)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    wittChartCoordOfMatrix Φ (.inr p) = Φ p.1.1 p.1.2.succ := (rfl)

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {n : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- In a Witt basis `hb : B.IsWittBasis c b`, the graph vectors of `Φ` pair under `B.baseChange A`
to `c • (Φ i 0 * Φ l 0) - Φ l i.succ - Φ i l.succ`. -/
theorem baseChange_chartGraphVector_of_isWittBasis {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    (Φ : Matrix (Fin n) (Fin (n + 1)) A) (i l : Fin n) :
    B.baseChange A (chartGraphVector b Φ i) (chartGraphVector b Φ l) =
      algebraMap R A c * Φ i 0 * Φ l 0 - Φ l i.succ - Φ i l.succ := by
  rw [baseChange_chartGraphVector]
  simp only [hb.apply_inl_inl, map_zero, Fin.sum_univ_succ, hb.apply_inl_inr_zero,
    hb.apply_inr_zero_inl, hb.apply_inl_inr_succ, hb.apply_inr_succ_inl,
    hb.apply_inr_zero_inr_zero, hb.apply_inr_zero_inr_succ, hb.apply_inr_succ_inr_zero,
    hb.apply_inr_succ_inr_succ, mul_zero, add_zero, zero_add, apply_ite (algebraMap R A), map_one,
    mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero]
  ring

/-- **Isotropy equation in a Witt chart**: `(chartBasisEquiv b A).symm Φ` is `B`-isotropic iff
`Φ i l.succ + Φ l i.succ = algebraMap R A c * Φ i 0 * Φ l 0` for all `i, l : Fin n`. -/
theorem isotropicLocus_chartBasisEquiv_symm_eq_bot_iff_of_isWittBasis
    {B : LinearMap.BilinForm R M} {c : R} {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M}
    (hb : B.IsWittBasis c b) (Φ : Matrix (Fin n) (Fin (n + 1)) A) :
    ((chartBasisEquiv b A).symm Φ).1.isotropicLocus B = ⊥ ↔
      ∀ i l : Fin n, Φ i l.succ + Φ l i.succ = algebraMap R A c * Φ i 0 * Φ l 0 := by
  rw [isotropicLocus_chartBasisEquiv_symm_eq_bot_iff]
  refine forall_congr' fun i ↦ forall_congr' fun l ↦ ?_
  rw [baseChange_chartGraphVector_of_isWittBasis hb]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Polynomial section embedding `MvPolynomial (WittChartCoord n) R` into
`ChartAlgebra R (b ∘ Sum.inr)` along the free Witt coordinates. -/
noncomputable def wittChartSectionAlgHom (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) :
    MvPolynomial (WittChartCoord n) R →ₐ[R] ChartAlgebra R (b ∘ Sum.inr) :=
  (ChartAlgebra.basisMvPolynomialAlgEquiv b).symm.toAlgHom.comp
    (MvPolynomial.aeval (wittChartCoordOfMatrix
      (Matrix.of fun i j ↦ (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin (n + 1)) R))))

/-- Defining formula for `wittChartSectionAlgHom`. -/
theorem wittChartSectionAlgHom_def (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) :
    wittChartSectionAlgHom b =
      (ChartAlgebra.basisMvPolynomialAlgEquiv b).symm.toAlgHom.comp
        (MvPolynomial.aeval (wittChartCoordOfMatrix
          (Matrix.of fun i j ↦
            (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin (n + 1)) R)))) := (rfl)

private theorem algHom_ext_of_comp_basisMvPolynomial {B' : Type*} [CommRing B'] [Algebra R B']
    (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M)
    {f g : ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] B'}
    (h : f.comp (ChartAlgebra.basisMvPolynomialAlgEquiv b).symm.toAlgHom =
      g.comp (ChartAlgebra.basisMvPolynomialAlgEquiv b).symm.toAlgHom) : f = g :=
  AlgHom.ext fun a ↦ by
    have := AlgHom.congr_fun h (ChartAlgebra.basisMvPolynomialAlgEquiv b a)
    simpa using this

end WittChartCoordProj

section WittChartAlgebra

universe u v w

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {M : Type v} [AddCommGroup M] [Module R M]
  {n : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- Explicit `n × (n + 1)` chart matrix over `A` attached to free Witt coordinates
`w : WittChartCoord n → A` and middle self-pairing `c : R`: column `0` is `w ∘ Sum.inl`, strictly
upper triangular entries are `w ∘ Sum.inr`, diagonal entries are `(⅟2 * c) • w_i^2`, and strictly
lower triangular entries solve `Ψ i j + Ψ j i = c • (w_i * w_j)`. -/
def wittChartMatrix (c : R) (w : WittChartCoord n → A) : Matrix (Fin n) (Fin (n + 1)) A :=
  Matrix.of fun i ↦ Fin.cases (w (.inl i)) fun j ↦
    if hij : i < j then w (.inr ⟨(i, j), hij⟩)
    else if hji : j < i then
      algebraMap R A c * w (.inl j) * w (.inl i) - w (.inr ⟨(j, i), hji⟩)
    else algebraMap R A (⅟(2 : R) * c) * w (.inl i) * w (.inl i)

/-- Defining formula for `wittChartMatrix`. -/
theorem wittChartMatrix_def (c : R) (w : WittChartCoord n → A) :
    wittChartMatrix c w = Matrix.of fun i ↦ Fin.cases (w (.inl i)) fun j ↦
      if hij : i < j then w (.inr ⟨(i, j), hij⟩)
      else if hji : j < i then
        algebraMap R A c * w (.inl j) * w (.inl i) - w (.inr ⟨(j, i), hji⟩)
      else algebraMap R A (⅟(2 : R) * c) * w (.inl i) * w (.inl i) := (rfl)

@[simp, grind =]
theorem wittChartMatrix_zero (c : R) (w : WittChartCoord n → A) (i : Fin n) :
    wittChartMatrix c w i 0 = w (.inl i) := (rfl)

theorem wittChartMatrix_succ_of_lt (c : R) (w : WittChartCoord n → A) {i j : Fin n}
    (hij : i < j) : wittChartMatrix c w i j.succ = w (.inr ⟨(i, j), hij⟩) := by
  simp [wittChartMatrix_def, hij]

theorem wittChartMatrix_succ_of_gt (c : R) (w : WittChartCoord n → A) {i j : Fin n}
    (hji : j < i) :
    wittChartMatrix c w i j.succ =
      algebraMap R A c * w (.inl j) * w (.inl i) - w (.inr ⟨(j, i), hji⟩) := by
  simp [wittChartMatrix_def, not_lt_of_gt hji, hji]

@[simp, grind =]
theorem wittChartMatrix_succ_self (c : R) (w : WittChartCoord n → A) (i : Fin n) :
    wittChartMatrix c w i i.succ =
      algebraMap R A (⅟(2 : R) * c) * w (.inl i) * w (.inl i) := by
  simp [wittChartMatrix_def]

/-- `wittChartCoordOfMatrix` is a left inverse to `wittChartMatrix c`. -/
@[simp, grind =]
theorem wittChartCoordOfMatrix_wittChartMatrix (c : R) (w : WittChartCoord n → A) :
    wittChartCoordOfMatrix (wittChartMatrix c w) = w := by
  ext s
  rcases s with i | ⟨⟨i, j⟩, hij⟩
  · simp
  · simp [wittChartMatrix_succ_of_lt _ _ hij]

/-- A matrix `Φ` satisfies the Witt isotropy equations iff
`Φ = wittChartMatrix c (wittChartCoordOfMatrix Φ)`. -/
theorem eq_wittChartMatrix_iff (c : R) (Φ : Matrix (Fin n) (Fin (n + 1)) A) :
    (∀ i l : Fin n, Φ i l.succ + Φ l i.succ = algebraMap R A c * Φ i 0 * Φ l 0) ↔
      Φ = wittChartMatrix c (wittChartCoordOfMatrix Φ) := by
  have h2 : algebraMap R A (⅟(2 : R)) + algebraMap R A (⅟(2 : R)) = 1 := by
    rw [← map_add, invOf_two_add_invOf_two, map_one]
  constructor
  · intro h; ext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ l =>
      rcases lt_trichotomy i l with hil | rfl | hli
      · rw [wittChartMatrix_succ_of_lt _ _ hil]; rfl
      · rw [wittChartMatrix_succ_self, wittChartCoordOfMatrix_inl, map_mul]
        calc Φ i i.succ
            = (algebraMap R A (⅟(2 : R)) + algebraMap R A (⅟(2 : R))) * Φ i i.succ := by
              rw [h2, one_mul]
          _ = algebraMap R A (⅟(2 : R)) * (Φ i i.succ + Φ i i.succ) := by ring
          _ = algebraMap R A (⅟(2 : R)) * algebraMap R A c * Φ i 0 * Φ i 0 := by rw [h i i]; ring
      · rw [wittChartMatrix_succ_of_gt _ _ hli, wittChartCoordOfMatrix_inl,
          wittChartCoordOfMatrix_inl, wittChartCoordOfMatrix_inr]
        linear_combination h l i
  · rintro heq i l; rw [heq]
    rcases lt_trichotomy i l with hil | rfl | hli
    · rw [wittChartMatrix_succ_of_lt _ _ hil, wittChartMatrix_succ_of_gt _ _ hil]
      simp only [wittChartMatrix_zero, wittChartCoordOfMatrix_inl, wittChartCoordOfMatrix_inr]
      ring
    · rw [wittChartMatrix_succ_self]
      simp only [wittChartMatrix_zero, wittChartCoordOfMatrix_inl, map_mul]
      linear_combination (algebraMap R A c * Φ i 0 * Φ i 0) * h2
    · rw [wittChartMatrix_succ_of_gt _ _ hli, wittChartMatrix_succ_of_lt _ _ hli]
      simp only [wittChartMatrix_zero, wittChartCoordOfMatrix_inl, wittChartCoordOfMatrix_inr]
      ring

/-- Every `wittChartMatrix c w` defines an isotropic point in the Witt chart. -/
theorem isotropicLocus_wittChartMatrix_eq_bot {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    (w : WittChartCoord n → A) :
    ((chartBasisEquiv b A).symm (wittChartMatrix c w)).1.isotropicLocus B = ⊥ := by
  rw [isotropicLocus_chartBasisEquiv_symm_eq_bot_iff_of_isWittBasis hb, eq_wittChartMatrix_iff,
    wittChartCoordOfMatrix_wittChartMatrix]

variable (A) in
/-- **Bijection between `A`-points of the isotropic Witt chart and `WittChartCoord n → A`**. -/
noncomputable def wittChartEquiv {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b) :
    {N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (.inr j)) // N.1.isotropicLocus B = ⊥} ≃
      (WittChartCoord n → A) where
  toFun N := wittChartCoordOfMatrix (chartBasisEquiv b A N.1)
  invFun w := ⟨(chartBasisEquiv b A).symm (wittChartMatrix c w),
    isotropicLocus_wittChartMatrix_eq_bot hb w⟩
  left_inv N := by
    apply Subtype.ext; apply (chartBasisEquiv b A).injective; rw [Equiv.apply_symm_apply]
    have hN := N.2
    rw [← (chartBasisEquiv b A).symm_apply_apply N.1,
      isotropicLocus_chartBasisEquiv_symm_eq_bot_iff_of_isWittBasis hb,
      eq_wittChartMatrix_iff] at hN
    exact hN.symm
  right_inv w := by simp

@[simp, grind =]
theorem wittChartEquiv_apply {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    (N : {N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (.inr j)) // N.1.isotropicLocus B = ⊥}) :
    wittChartEquiv A hb N = wittChartCoordOfMatrix (chartBasisEquiv b A N.1) := (rfl)

@[simp, grind =]
theorem wittChartEquiv_symm_apply_coe {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    (w : WittChartCoord n → A) :
    ((wittChartEquiv A hb).symm w).1 = (chartBasisEquiv b A).symm (wittChartMatrix c w) := (rfl)

/-- Surjective `R`-algebra map
`ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] MvPolynomial (WittChartCoord n) R` evaluating the universal
chart matrix at `wittChartMatrix c MvPolynomial.X`. -/
noncomputable def wittChartAlgHom (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) (c : R) :
    ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] MvPolynomial (WittChartCoord n) R :=
  (MvPolynomial.aeval fun p : Fin n × Fin (n + 1) ↦
    wittChartMatrix c (MvPolynomial.X (R := R)) p.1 p.2).comp
    (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom

/-- Defining formula for `wittChartAlgHom`. -/
theorem wittChartAlgHom_def (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) (c : R) :
    wittChartAlgHom b c =
      (MvPolynomial.aeval fun p : Fin n × Fin (n + 1) ↦
        wittChartMatrix c (MvPolynomial.X (R := R)) p.1 p.2).comp
        (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom := (rfl)

/-- `wittChartSectionAlgHom b` is a right inverse to `wittChartAlgHom b c`. -/
@[simp]
theorem wittChartAlgHom_comp_section (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) (c : R) :
    (wittChartAlgHom b c).comp (wittChartSectionAlgHom b) = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  rcases s with i | ⟨⟨i, j⟩, hij⟩
  · simp [wittChartAlgHom_def, wittChartSectionAlgHom_def]
  · simp [wittChartAlgHom_def, wittChartSectionAlgHom_def, wittChartMatrix_succ_of_lt _ _ hij]

private theorem isotropicLocus_universal_le_ker_iff {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    {A' : Type (max u v)} [CommRing A'] [Algebra R A']
    (f : ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] A') :
    ((chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1).isotropicLocus B ≤ RingHom.ker f ↔
      (let Φ : Matrix (Fin n) (Fin (n + 1)) A' := Matrix.of fun i j ↦
        f ((ChartAlgebra.basisMvPolynomialAlgEquiv b).symm (MvPolynomial.X (i, j)))
      Φ = wittChartMatrix c (wittChartCoordOfMatrix Φ)) := by
  let x := b ∘ Sum.inr
  let Φ : Matrix (Fin n) (Fin (n + 1)) A' := Matrix.of fun i j ↦
    f ((ChartAlgebra.basisMvPolynomialAlgEquiv b).symm (MvPolynomial.X (i, j)))
  have hf_eq : f = (MvPolynomial.aeval fun p : Fin n × Fin (n + 1) ↦ Φ p.1 p.2).comp
      (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom :=
    algHom_ext_of_comp_basisMvPolynomial b (MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by simp [Φ])
  have hmap : map f (chartHomEquiv R x _ (AlgHom.id R _)).1 =
      ((chartBasisEquiv b A').symm Φ).1 := by
    have hcomp := chartHomEquiv_comp x f (AlgHom.id R _)
    rw [AlgHom.comp_id] at hcomp
    rw [← hcomp, hf_eq, chartHomEquiv_aeval_comp_basisMvPolynomialAlgEquiv]
  rw [isotropicLocus_le_ker_iff, ← isotropicLocus_eq_bot_iff, hmap,
    isotropicLocus_chartBasisEquiv_symm_eq_bot_iff_of_isWittBasis hb, eq_wittChartMatrix_iff]

/-- The kernel of `wittChartAlgHom b c` is the universal isotropic locus ideal. -/
theorem ker_wittChartAlgHom {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b) :
    RingHom.ker (wittChartAlgHom b c) =
      ((chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1).isotropicLocus B := by
  let I := ((chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1).isotropicLocus B
  refine le_antisymm ?_ ?_
  · let q : ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] ChartAlgebra R (b ∘ Sum.inr) ⧸ I :=
      Ideal.Quotient.mkₐ R I
    have hΦ_q := (isotropicLocus_universal_le_ker_iff hb q).mp
      (by change I ≤ RingHom.ker (Ideal.Quotient.mk I); rw [Ideal.mk_ker])
    have hret : (q.comp (wittChartSectionAlgHom b)).comp (wittChartAlgHom b c) = q := by
      refine algHom_ext_of_comp_basisMvPolynomial b (MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_)
      have hij := congrFun (congrFun hΦ_q i) j
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, wittChartAlgHom_def,
        AlgEquiv.apply_symm_apply, MvPolynomial.aeval_X]
      let g : WittChartCoord n → ChartAlgebra R (b ∘ Sum.inr) ⧸ I := fun x ↦
        q ((wittChartSectionAlgHom b) (MvPolynomial.X x))
      have hq_aeval : q.comp (wittChartSectionAlgHom b) = MvPolynomial.aeval g :=
        MvPolynomial.algHom_ext fun x ↦ by simp [g]
      have hg : g = wittChartCoordOfMatrix (Matrix.of fun i' j' ↦
          q ((ChartAlgebra.basisMvPolynomialAlgEquiv b).symm (MvPolynomial.X (i', j')))) := by
        ext s; rcases s with i' | ⟨⟨i', j'⟩, _⟩ <;> simp [g, wittChartSectionAlgHom_def]
      have haeval : MvPolynomial.aeval g (wittChartMatrix c (MvPolynomial.X (R := R)) i j) =
          wittChartMatrix c g i j := by
        cases j using Fin.cases with
        | zero => simp
        | succ l =>
          rcases lt_trichotomy i l with hil | rfl | hli
          · simp [wittChartMatrix_succ_of_lt _ _ hil]
          · simp
          · simp [wittChartMatrix_succ_of_gt _ _ hli]
      change (q.comp (wittChartSectionAlgHom b)) (wittChartMatrix c (MvPolynomial.X (R := R)) i j) =
        q ((ChartAlgebra.basisMvPolynomialAlgEquiv b).symm (MvPolynomial.X (i, j)))
      rw [hq_aeval, haeval, hg]
      exact hij.symm
    intro a ha
    have hqa : q a = 0 := by
      rw [← hret]; change (q.comp (wittChartSectionAlgHom b)) (wittChartAlgHom b c a) = 0
      rw [RingHom.mem_ker.mp ha, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqa
  · let fLift : ChartAlgebra R (b ∘ Sum.inr) →ₐ[R]
        MvPolynomial (ULift.{max u v} (WittChartCoord n)) R :=
      (MvPolynomial.renameEquiv R Equiv.ulift).symm.toAlgHom.comp (wittChartAlgHom b c)
    have hker_eq : RingHom.ker fLift = RingHom.ker (wittChartAlgHom b c) := by
      ext x
      simp only [fLift, RingHom.mem_ker, AlgHom.comp_apply]
      exact (MvPolynomial.renameEquiv R Equiv.ulift).symm.map_eq_zero_iff
    rw [← hker_eq, isotropicLocus_universal_le_ker_iff hb fLift]
    have hΦ : (Matrix.of fun i j ↦ fLift
        ((ChartAlgebra.basisMvPolynomialAlgEquiv b).symm (MvPolynomial.X (i, j)))) =
        wittChartMatrix c (fun s ↦ MvPolynomial.X (ULift.up s)) := by
      ext i j
      simp only [fLift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Matrix.of_apply,
        wittChartAlgHom_def, AlgEquiv.apply_symm_apply, MvPolynomial.aeval_X]
      cases j using Fin.cases with
      | zero => simp
      | succ l =>
        rcases lt_trichotomy i l with hil | rfl | hli
        · simp [wittChartMatrix_succ_of_lt _ _ hil]
        · simp
        · simp [wittChartMatrix_succ_of_gt _ _ hli]
    dsimp only; rw [hΦ, wittChartCoordOfMatrix_wittChartMatrix]

/-- **Coordinate ring presentation of a Witt chart**: the universal isotropic quotient of
`ChartAlgebra R (b ∘ Sum.inr)` is `R`-algebra isomorphic to `MvPolynomial (WittChartCoord n) R`. -/
noncomputable def wittQuotientMvPolynomialAlgEquiv {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b) :
    (ChartAlgebra R (b ∘ Sum.inr) ⧸
        ((chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1).isotropicLocus B) ≃ₐ[R]
      MvPolynomial (WittChartCoord n) R :=
  (Ideal.quotientEquivAlgOfEq R (ker_wittChartAlgHom hb).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := wittChartAlgHom b c)
      (g := wittChartSectionAlgHom b) fun p ↦
        AlgHom.congr_fun (wittChartAlgHom_comp_section b c) p)

@[simp, grind =]
theorem wittQuotientMvPolynomialAlgEquiv_mk {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    (a : ChartAlgebra R (b ∘ Sum.inr)) :
    wittQuotientMvPolynomialAlgEquiv hb (Ideal.Quotient.mk _ a) = wittChartAlgHom b c a := (rfl)

@[simp, grind =]
theorem wittQuotientMvPolynomialAlgEquiv_symm_apply {B : LinearMap.BilinForm R M} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} (hb : B.IsWittBasis c b)
    (p : MvPolynomial (WittChartCoord n) R) :
    (wittQuotientMvPolynomialAlgEquiv hb).symm p =
      Ideal.Quotient.mk _ (wittChartSectionAlgHom b p) := (rfl)

end WittChartAlgebra

/-! ### 2. Relative affine-space Witt chart open immersions -/

section WittAffineSpaceScheme

universe u

variable {R M : Type u} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  {n : ℕ} {B : LinearMap.BilinForm R M} {c : R} {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M}

/-- Universe-lifted Witt chart quotient `R`-algebra map into
`MvPolynomial (ULift.{u} (WittChartCoord n)) R`. -/
noncomputable def wittChartAlgHomULift (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) (c : R) :
    ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] MvPolynomial (ULift.{u} (WittChartCoord n)) R :=
  (MvPolynomial.renameEquiv R Equiv.ulift).symm.toAlgHom.comp (wittChartAlgHom b c)

/-- Defining formula for `wittChartAlgHomULift`. -/
theorem wittChartAlgHomULift_def (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) (c : R) :
    wittChartAlgHomULift b c =
      (MvPolynomial.renameEquiv R Equiv.ulift).symm.toAlgHom.comp (wittChartAlgHom b c) := (rfl)

private theorem wittChartAlgHomULift_surjective (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M)
    (c : R) : Function.Surjective (wittChartAlgHomULift b c) :=
  (MvPolynomial.renameEquiv R Equiv.ulift).symm.surjective.comp fun p ↦
    ⟨wittChartSectionAlgHom b p, AlgHom.congr_fun (wittChartAlgHom_comp_section b c) p⟩

private theorem ker_wittChartAlgHomULift (hb : B.IsWittBasis c b) :
    RingHom.ker (wittChartAlgHomULift b c).toRingHom =
      ((chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1).isotropicLocus B := by
  rw [← ker_wittChartAlgHom hb]
  ext x
  change wittChartAlgHomULift b c x = 0 ↔ wittChartAlgHom b c x = 0
  rw [wittChartAlgHomULift_def, AlgHom.comp_apply]
  exact (MvPolynomial.renameEquiv R Equiv.ulift).symm.map_eq_zero_iff

/-- Canonical morphism from `Spec (.of (MvPolynomial (ULift.{u} (WittChartCoord n)) R))` into
`(schemeIsotropicLocus (n + 1) B).subscheme`. -/
noncomputable def wittSpecChartι (hb : B.IsWittBasis c b) :
    Spec (.of (MvPolynomial (ULift.{u} (WittChartCoord n)) R)) ⟶
      (schemeIsotropicLocus (n + 1) B).subscheme :=
  (schemeIsotropicLocusHomEquiv (n + 1) B _
    ⟨(chartHomEquiv R (b ∘ Sum.inr) _ (wittChartAlgHomULift b c)).1, by
      rw [← isotropicLocus_eq_bot_iff]
      have hcomp : (chartHomEquiv R (b ∘ Sum.inr) _ (wittChartAlgHomULift b c)).1 =
          map (wittChartAlgHomULift b c)
            (chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1 := by
        simpa using chartHomEquiv_comp (b ∘ Sum.inr) (wittChartAlgHomULift b c) (AlgHom.id R _)
      rw [hcomp, isotropicLocus_map, Ideal.map_eq_bot_iff_le_ker]
      exact (ker_wittChartAlgHomULift hb).ge⟩).1

/-- Composing `wittSpecChartι hb` with `subschemeι` equals `Spec.map` of `wittChartAlgHomULift b c`
followed by `chartι R (b ∘ Sum.inr)`. -/
@[reassoc (attr := simp)]
theorem wittSpecChartι_subschemeι (hb : B.IsWittBasis c b) :
    wittSpecChartι hb ≫ (schemeIsotropicLocus (n + 1) B).subschemeι =
      Spec.map (CommRingCat.ofHom (wittChartAlgHomULift b c).toRingHom) ≫
        chartι R (b ∘ Sum.inr) := by
  rw [wittSpecChartι, schemeIsotropicLocusHomEquiv_apply_comp_subschemeι, toSchemeHom_chartHomEquiv]
  rfl

/-- **Cartesian pullback square for `wittSpecChartι hb`**. -/
theorem isPullback_wittSpecChartι (hb : B.IsWittBasis c b) :
    IsPullback (Spec.map (CommRingCat.ofHom (wittChartAlgHomULift b c).toRingHom))
      (wittSpecChartι hb) (chartι R (b ∘ Sum.inr))
      (schemeIsotropicLocus (n + 1) B).subschemeι := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (wittChartAlgHomULift b c).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (wittChartAlgHomULift_surjective b c)
  refine AlgebraicGeometry.isPullback_of_isClosedImmersion _ _ _ _
    (wittSpecChartι_subschemeι hb).symm ?_
  have hchart_id : chartι R (b ∘ Sum.inr) =
      toSchemeHom (chartHomEquiv R (b ∘ Sum.inr) _ (AlgHom.id R _)).1 := by
    rw [toSchemeHom_chartHomEquiv]
    have hid : CommRingCat.ofHom (AlgHom.id R (ChartAlgebra R (b ∘ Sum.inr))).toRingHom =
        𝟙 (CommRingCat.of (ChartAlgebra R (b ∘ Sum.inr))) :=
      CommRingCat.Hom.ext (RingHom.ext fun _ ↦ rfl)
    change _ = Spec.map (CommRingCat.ofHom (AlgHom.id R _).toRingHom) ≫ _
    rw [hid, Spec.map_id, Category.id_comp]
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_Spec_map]
  conv_lhs => rw [hchart_id]
  rw [comap_toSchemeHom_schemeIsotropicLocus]
  congr 2; exact (ker_wittChartAlgHomULift hb).symm

/-- `wittSpecChartι hb` is an open immersion of schemes. -/
instance instIsOpenImmersionWittSpecChartι (hb : B.IsWittBasis c b) :
    IsOpenImmersion (wittSpecChartι hb) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_wittSpecChartι hb)
    inferInstance

/-- **Relative affine-space Witt chart open immersion** embedding
`𝔸(ULift.{u} (WittChartCoord n); Spec (.of R))` into `(schemeIsotropicLocus (n + 1) B).subscheme`
over `Spec (.of R)`. -/
noncomputable def wittAffineSpaceChartι (hb : B.IsWittBasis c b) :
    𝔸(ULift.{u} (WittChartCoord n); Spec (.of R)) ⟶
      (schemeIsotropicLocus (n + 1) B).subscheme :=
  (AffineSpace.SpecIso (ULift.{u} (WittChartCoord n)) (.of R)).hom ≫ wittSpecChartι hb

/-- Defining formula for `wittAffineSpaceChartι`. -/
theorem wittAffineSpaceChartι_def (hb : B.IsWittBasis c b) :
    wittAffineSpaceChartι hb =
      (AffineSpace.SpecIso (ULift.{u} (WittChartCoord n)) (.of R)).hom ≫ wittSpecChartι hb :=
  (rfl)

/-- `wittAffineSpaceChartι hb` is an open immersion of schemes. -/
instance instIsOpenImmersionWittAffineSpaceChartι (hb : B.IsWittBasis c b) :
    IsOpenImmersion (wittAffineSpaceChartι hb) := by
  rw [wittAffineSpaceChartι_def]; infer_instance

/-- `wittAffineSpaceChartι hb` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem wittAffineSpaceChartι_toSpec (hb : B.IsWittBasis c b) :
    wittAffineSpaceChartι hb ≫ (schemeIsotropicLocus (n + 1) B).subschemeι ≫
        toSpec R M (n + 1) =
      𝔸(ULift.{u} (WittChartCoord n); Spec (.of R)) ↘ Spec (.of R) := by
  rw [wittAffineSpaceChartι_def, Category.assoc, wittSpecChartι_subschemeι_assoc, chartι_toSpec,
    ← cancel_epi (AffineSpace.SpecIso (ULift.{u} (WittChartCoord n)) (.of R)).inv,
    Iso.inv_hom_id_assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  congr 1; ext r; simp

/-- Cartesian pullback square identifying `wittAffineSpaceChartι hb` as the pullback of
`chartι R (b ∘ Sum.inr)` along `(schemeIsotropicLocus (n + 1) B).subschemeι`. -/
theorem isPullback_wittAffineSpaceChartι (hb : B.IsWittBasis c b) :
    IsPullback
      ((AffineSpace.SpecIso (ULift.{u} (WittChartCoord n)) (.of R)).hom ≫
        Spec.map (CommRingCat.ofHom (wittChartAlgHomULift b c).toRingHom))
      (wittAffineSpaceChartι hb) (chartι R (b ∘ Sum.inr))
      (schemeIsotropicLocus (n + 1) B).subschemeι :=
  IsPullback.of_iso (isPullback_wittSpecChartι hb)
    (AffineSpace.SpecIso (ULift.{u} (WittChartCoord n)) (.of R)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp [wittAffineSpaceChartι_def]) (by simp) (by simp)

/-- The open image of `wittAffineSpaceChartι hb` in `(schemeIsotropicLocus (n + 1) B).subscheme` is
the preimage of `Set.range (chartι R (b ∘ Sum.inr))` under `subschemeι`. -/
@[simp, grind =]
theorem range_wittAffineSpaceChartι (hb : B.IsWittBasis c b) :
    Set.range (wittAffineSpaceChartι hb) =
      (schemeIsotropicLocus (n + 1) B).subschemeι ⁻¹' Set.range (chartι R (b ∘ Sum.inr)) := by
  have hpb := (isPullback_wittAffineSpaceChartι hb).flip
  have hfst : wittAffineSpaceChartι hb =
      hpb.isoPullback.hom ≫
        pullback.fst (schemeIsotropicLocus (n + 1) B).subschemeι (chartι R (b ∘ Sum.inr)) := by
    rw [hpb.isoPullback_hom_fst]
  have hsurj : Function.Surjective hpb.isoPullback.hom := hpb.isoPullback.hom.homeomorph.surjective
  rw [hfst, Scheme.Hom.comp_base, TopCat.coe_comp, hsurj.range_comp, Scheme.Pullback.range_fst]

/-- `Type 0` Witt affine-space open immersion indexed directly by `WittChartCoord n`. -/
noncomputable def wittAffineSpaceChartι₀ {R₀ M₀ : Type} [CommRing R₀] [Invertible (2 : R₀)]
    [AddCommGroup M₀] [Module R₀ M₀] {B₀ : LinearMap.BilinForm R₀ M₀} {c₀ : R₀}
    {b₀ : Module.Basis (Fin n ⊕ Fin (n + 1)) R₀ M₀} (hb₀ : B₀.IsWittBasis c₀ b₀) :
    𝔸(WittChartCoord n; Spec (.of R₀)) ⟶ (schemeIsotropicLocus (n + 1) B₀).subscheme :=
  AffineSpace.reindex Equiv.ulift (Spec (.of R₀)) ≫ wittAffineSpaceChartι hb₀

/-- Defining formula for `wittAffineSpaceChartι₀`. -/
theorem wittAffineSpaceChartι₀_def {R₀ M₀ : Type} [CommRing R₀] [Invertible (2 : R₀)]
    [AddCommGroup M₀] [Module R₀ M₀] {B₀ : LinearMap.BilinForm R₀ M₀} {c₀ : R₀}
    {b₀ : Module.Basis (Fin n ⊕ Fin (n + 1)) R₀ M₀} (hb₀ : B₀.IsWittBasis c₀ b₀) :
    wittAffineSpaceChartι₀ hb₀ =
      AffineSpace.reindex Equiv.ulift (Spec (.of R₀)) ≫ wittAffineSpaceChartι hb₀ := (rfl)

/-- `wittAffineSpaceChartι₀ hb₀` is an open immersion of schemes. -/
instance instIsOpenImmersionWittAffineSpaceChartι₀ {R₀ M₀ : Type} [CommRing R₀]
    [Invertible (2 : R₀)] [AddCommGroup M₀] [Module R₀ M₀] {B₀ : LinearMap.BilinForm R₀ M₀}
    {c₀ : R₀} {b₀ : Module.Basis (Fin n ⊕ Fin (n + 1)) R₀ M₀} (hb₀ : B₀.IsWittBasis c₀ b₀) :
    IsOpenImmersion (wittAffineSpaceChartι₀ hb₀) := by
  let eIso : ULift.{0} (WittChartCoord n) ≅ WittChartCoord n :=
    (Equiv.ulift (α := WittChartCoord n)).toIso
  have : IsIso (AffineSpace.reindex (Equiv.ulift (α := WittChartCoord n)) (Spec (.of R₀))) :=
    ((AffineSpace.functor.mapIso eIso.op).app (Spec (.of R₀))).isIso_hom
  rw [wittAffineSpaceChartι₀_def]; infer_instance

end WittAffineSpaceScheme

/-! ### 3. Global geometry of the odd orthogonal Grassmannian scheme -/

section GlobalGeometry

universe u

/-- Over any commutative ring `R` and finitely generated `R`-module `M`, the isotropic Grassmannian
`(schemeIsotropicLocus k B).subscheme` is proper over `Spec (.of R)`. -/
instance isProper_schemeIsotropicLocus_toSpec {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (k : ℕ) (B : LinearMap.BilinForm R M) :
    IsProper ((schemeIsotropicLocus k B).subschemeι ≫ toSpec R M k) :=
  inferInstance

section FieldPointHelpers

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {n : ℕ} {B : LinearMap.BilinForm K V}

private theorem baseChange_lid_eq (x y : K ⊗[K] V) :
    B.baseChange K x y = B (TensorProduct.lid K V x) (TensorProduct.lid K V y) :=
  TensorProduct.inductionOn x
    (fun a v ↦ TensorProduct.inductionOn y
      (fun b w ↦ by simp [LinearMap.BilinForm.baseChange_tmul]; ring)
      fun y₁ y₂ hy₁ hy₂ ↦ by simp [map_add, hy₁, hy₂])
    fun x₁ x₂ hx₁ hx₂ ↦ by simp [map_add, hx₁, hx₂]

private noncomputable def isotropicPointOfSubspace (hdim : Module.finrank K V = 2 * n + 1)
    {E : Submodule K V} (hE : E ≤ B.orthogonal E) (hE_dim : Module.finrank K E = n) :
    {N : G(n + 1, K ⊗[K] V; K) // N.toSubmodule ≤ (B.baseChange K).orthogonal N.toSubmodule} := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let l : K ⊗[K] V ≃ₗ[K] V := TensorProduct.lid K V
  have hQ_dim : Module.finrank K (V ⧸ E) = n + 1 := by
    have hq := Submodule.finrank_quotient_add_finrank E; rw [hE_dim, hdim] at hq; omega
  let eQ : (V ⧸ E) ≃ₗ[K] (Fin (n + 1) → K) :=
    (Module.finBasisOfFinrankEq K (V ⧸ E) hQ_dim).equivFun
  let φ : (K ⊗[K] V) →ₗ[K] (Fin (n + 1) → K) := eQ.toLinearMap.comp (E.mkQ.comp l.toLinearMap)
  have hφ_surj : Function.Surjective φ :=
    eQ.surjective.comp ((Submodule.Quotient.mk_surjective E).comp l.surjective)
  let N : G(n + 1, K ⊗[K] V; K) := ofSurjective φ hφ_surj (rankAtStalk_fin_fun (n + 1))
  have hker : N.toSubmodule = E.comap l.toLinearMap := by
    rw [toSubmodule_ofSurjective]; ext z; simp [φ, Submodule.Quotient.mk_eq_zero]
  refine ⟨N, ?_⟩
  rw [hker]; intro y hy; rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro x hx
  rw [baseChange_lid_eq]
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hE hy) (l x) hx

private theorem isotropicPointOfSubspace_mem_chart (hdim : Module.finrank K V = 2 * n + 1)
    {E : Submodule K V} (hE : E ≤ B.orthogonal E) (hE_dim : Module.finrank K E = n)
    (b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V)
    (hdisj : Disjoint E (Submodule.span K (Set.range (b ∘ Sum.inr)))) :
    (isotropicPointOfSubspace hdim hE hE_dim).1 ∈
      chart K (fun j ↦ (1 : K) ⊗ₜ[K] b (.inr j)) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let l : K ⊗[K] V ≃ₗ[K] V := TensorProduct.lid K V
  rw [mem_chart_iff_sup_eq_top]
  have hN : (isotropicPointOfSubspace hdim hE hE_dim).1.toSubmodule = E.comap l.toLinearMap := by
    dsimp [isotropicPointOfSubspace]; rw [toSubmodule_ofSurjective]; ext z
    simp [l, Submodule.Quotient.mk_eq_zero]
  have hW_dim : Module.finrank K (Submodule.span K (Set.range (b ∘ Sum.inr))) = n + 1 := by
    simpa using finrank_span_eq_card (b.linearIndependent.comp _ Sum.inr_injective)
  have hsup_V : E ⊔ Submodule.span K (Set.range (b ∘ Sum.inr)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq E
      (Submodule.span K (Set.range (b ∘ Sum.inr)))
    rw [hdisj.eq_bot, finrank_bot, add_zero, hE_dim, hW_dim] at hadd; omega
  rw [eq_top_iff]; intro z _
  have hlz : l z ∈ E ⊔ Submodule.span K (Set.range (b ∘ Sum.inr)) := hsup_V.symm ▸ trivial
  obtain ⟨u, huE, v, hvW, huv⟩ := Submodule.mem_sup.mp hlz
  have hz_eq : z = l.symm u + l.symm v := l.injective (by simp [map_add, huv])
  rw [hz_eq]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [hN, Submodule.mem_comap]; simpa using huE
  · have himg : Submodule.span K (Set.range fun j ↦ (1 : K) ⊗ₜ[K] b (.inr j)) =
        (Submodule.span K (Set.range (b ∘ Sum.inr))).map l.symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [himg]; exact Submodule.mem_map_of_mem hvW

end FieldPointHelpers

section AlgClosedField

variable {K V : Type u} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {n : ℕ} {B : LinearMap.BilinForm K V}

/-- **Pairwise Witt-chart overlap non-emptiness**: over an infinite field `K`
(`[Invertible (2 : K)]`), any two Witt charts of `(schemeIsotropicLocus (n + 1) B).subscheme` have
nonempty intersection. -/
theorem nonempty_range_wittAffineSpaceChartι_inter [Infinite K] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank K V = 2 * n + 1)
    {c₁ c₂ : K} {b₁ b₂ : Module.Basis (Fin n ⊕ Fin (n + 1)) K V}
    (hb₁ : B.IsWittBasis c₁ b₁) (hb₂ : B.IsWittBasis c₂ b₂) :
    (Set.range (wittAffineSpaceChartι hb₁) ∩ Set.range (wittAffineSpaceChartι hb₂)).Nonempty := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hW_dim (b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V) :
      Module.finrank K (Submodule.span K (Set.range (b ∘ Sum.inr))) ≤ n + 1 := by
    have h := finrank_span_eq_card (b.linearIndependent.comp _ Sum.inr_injective)
    simp only [Fintype.card_fin] at h; omega
  obtain ⟨E, hE_iso, hE_dim, hdisj₁, hdisj₂⟩ :=
    hB.exists_isotropic_disjoint_pair hnd hdim ⟨c₁, b₁, hb₁⟩ (hW_dim b₁) (hW_dim b₂)
  let NP := isotropicPointOfSubspace hdim hE_iso hE_dim
  let p_iso := (schemeIsotropicLocusHomEquiv (n + 1) B K NP).1
  obtain ⟨pt⟩ : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hmem_of {c : K} {b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V} (hb : B.IsWittBasis c b)
      (hdisj : Disjoint E (Submodule.span K (Set.range (b ∘ Sum.inr)))) :
      p_iso pt ∈ Set.range (wittAffineSpaceChartι hb) := by
    rw [range_wittAffineSpaceChartι, Set.mem_preimage]
    have hchart := isotropicPointOfSubspace_mem_chart hdim hE_iso hE_dim b hdisj
    let g := (chartHomEquiv K (b ∘ Sum.inr) K).symm ⟨NP.1, hchart⟩
    have hhom : p_iso ≫ (schemeIsotropicLocus (n + 1) B).subschemeι =
        Spec.map (CommRingCat.ofHom (g : _ →+* K)) ≫ chartι K (b ∘ Sum.inr) := by
      rw [schemeIsotropicLocusHomEquiv_apply_comp_subschemeι, ← toSchemeHom_chartHomEquiv]
      have hgN : (chartHomEquiv K (b ∘ Sum.inr) K g).1 = NP.1 :=
        congrArg Subtype.val ((chartHomEquiv K (b ∘ Sum.inr) K).apply_symm_apply ⟨NP.1, hchart⟩)
      exact congrArg toSchemeHom hgN.symm
    exact ⟨Spec.map (CommRingCat.ofHom (g : _ →+* K)) pt,
      (congrArg (fun f : Spec (.of K) ⟶ scheme K V (n + 1) ↦ f pt) hhom).symm⟩
  exact ⟨p_iso pt, hmem_of hb₁ hdisj₁, hmem_of hb₂ hdisj₂⟩

/-- **Witt affine-space open cover** over `[IsAlgClosed K]` (`[Invertible (2 : K)]`): every point
`z` of `(schemeIsotropicLocus (n + 1) B).subscheme` lies in `Set.range (wittAffineSpaceChartι hb)`
for some Witt basis `(c, b)` with `c ≠ 0`. -/
theorem exists_mem_range_wittAffineSpaceChartι [IsAlgClosed K] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank K V = 2 * n + 1)
    (z : (schemeIsotropicLocus (n + 1) B).subscheme) :
    ∃ (c : K) (b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V) (hb : B.IsWittBasis c b),
      c ≠ 0 ∧ z ∈ Set.range (wittAffineSpaceChartι hb) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let Y := (schemeIsotropicLocus (n + 1) B).subscheme
  let π : Y ⟶ Spec (.of K) := (schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1)
  let W_idx := {p : K × Module.Basis (Fin n ⊕ Fin (n + 1)) K V // p.1 ≠ 0 ∧ B.IsWittBasis p.1 p.2}
  let U_open : Set Y := ⋃ w : W_idx, Set.range (wittAffineSpaceChartι w.2.2)
  have hU_open : IsOpen U_open :=
    isOpen_iUnion fun w ↦ (wittAffineSpaceChartι w.2.2).isOpenEmbedding.isOpen_range
  suffices hcov : U_open = Set.univ by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ z)
    exact ⟨w.1.1, w.1.2, w.2.2, w.2.1, hw⟩
  by_contra hne_univ
  obtain ⟨p, hp_over, hp_mem⟩ := hU_open.isClosed_compl.isLocallyClosed.exists_rationalPoint_mem
    π (Set.nonempty_compl.mpr hne_univ)
  have hp_spec : p ≫ (schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    change p ≫ π = _
    rw [hp_over]; have hid : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [hid, Spec.map_id]
  let N_sub := (schemeIsotropicLocusHomEquiv (n + 1) B K).symm ⟨p, hp_spec⟩
  let l : K ⊗[K] V ≃ₗ[K] V := TensorProduct.lid K V
  let E : Submodule K V := N_sub.1.toSubmodule.map l.toLinearMap
  have hE_iso : E ≤ B.orthogonal E := by
    rintro _ ⟨x, hx, rfl⟩; rw [LinearMap.BilinForm.mem_orthogonal_iff]; rintro _ ⟨y, hy, rfl⟩
    change B (TensorProduct.lid K V y) (TensorProduct.lid K V x) = 0
    rw [← baseChange_lid_eq]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (N_sub.2 hx) y hy
  have hE_dim : Module.finrank K E = n := by
    have hN_dim : Module.finrank K N_sub.1.toSubmodule = Module.finrank K E :=
      (LinearEquiv.finrank_map_eq l N_sub.1.toSubmodule).symm
    obtain ⟨pt₀⟩ : Nonempty (PrimeSpectrum K) := inferInstance
    have hQ : Module.finrank K ((K ⊗[K] V) ⧸ N_sub.1.toSubmodule) = n + 1 :=
      (congr_fun (Module.rankAtStalk_eq_finrank_of_free
        (R := K) (M := (K ⊗[K] V) ⧸ N_sub.1.toSubmodule)) pt₀).symm.trans
        (N_sub.1.rankAtStalk_eq pt₀)
    have hadd := Submodule.finrank_quotient_add_finrank N_sub.1.toSubmodule
    have hKV : Module.finrank K (K ⊗[K] V) = 2 * n + 1 := l.finrank_eq.trans hdim
    omega
  obtain ⟨c, b, hc, hb, hbE⟩ := hB.exists_isWittBasis_of_isotropic hnd hdim hE_iso hE_dim
  have hmem_chart : N_sub.1 ∈ chart K (fun j ↦ (1 : K) ⊗ₜ[K] b (.inr j)) := by
    rw [mem_chart_iff_sup_eq_top, eq_top_iff]; intro z _
    have hspan_top : Submodule.span K (Set.range (b ∘ Sum.inl)) ⊔
        Submodule.span K (Set.range (b ∘ Sum.inr)) = ⊤ := by
      rw [← Submodule.span_union, ← b.span_eq]; congr 1
      ext v; simp [Set.mem_range, Sum.exists]
    have hlz : l z ∈ E ⊔ Submodule.span K (Set.range (b ∘ Sum.inr)) := by
      rw [← hbE, hspan_top]; trivial
    obtain ⟨u, ⟨u', hu'N, rfl⟩, v, hvW, huv⟩ := Submodule.mem_sup.mp hlz
    have hz_eq : z = u' + l.symm v :=
      l.injective (by simp only [map_add, l.apply_symm_apply]; exact huv.symm)
    rw [hz_eq]
    refine Submodule.add_mem_sup hu'N ?_
    have himg : Submodule.span K (Set.range fun j ↦ (1 : K) ⊗ₜ[K] b (.inr j)) =
        (Submodule.span K (Set.range (b ∘ Sum.inr))).map l.symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [himg]; exact Submodule.mem_map_of_mem hvW
  let g := (chartHomEquiv K (b ∘ Sum.inr) K).symm ⟨N_sub.1, hmem_chart⟩
  have hp_chart : p ≫ (schemeIsotropicLocus (n + 1) B).subschemeι =
      Spec.map (CommRingCat.ofHom (g : _ →+* K)) ≫ chartι K (b ∘ Sum.inr) := by
    rw [← toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply B ⟨p, hp_spec⟩,
      ← toSchemeHom_chartHomEquiv]
    have hgN : (chartHomEquiv K (b ∘ Sum.inr) K g).1 = N_sub.1 :=
      congrArg Subtype.val
        ((chartHomEquiv K (b ∘ Sum.inr) K).apply_symm_apply ⟨N_sub.1, hmem_chart⟩)
    exact congrArg toSchemeHom hgN.symm
  apply hp_mem
  refine Set.mem_iUnion.mpr ⟨⟨(c, b), hc, hb⟩, ?_⟩
  rw [range_wittAffineSpaceChartι, Set.mem_preimage]
  exact ⟨Spec.map (CommRingCat.ofHom (g : _ →+* K)) (IsLocalRing.closedPoint K),
    (congrArg (fun f : Spec (.of K) ⟶ scheme K V (n + 1) ↦ f (IsLocalRing.closedPoint K))
      hp_chart).symm⟩

private theorem range_wittAffineSpaceChartι_eq_range_wittSpecChartι {c : K}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V} (hb : B.IsWittBasis c b) :
    Set.range (wittAffineSpaceChartι hb) = Set.range (wittSpecChartι hb) := by
  have hsurj :
      Function.Surjective (AffineSpace.SpecIso (ULift.{u} (WittChartCoord n)) (.of K)).hom :=
    (AffineSpace.SpecIso _ (.of K)).hom.homeomorph.surjective
  rw [wittAffineSpaceChartι_def, Scheme.Hom.comp_base, TopCat.coe_comp, hsurj.range_comp]

private noncomputable def wittSpecOpenCover [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    (schemeIsotropicLocus (n + 1) B).subscheme.OpenCover :=
  Scheme.Cover.mkOfCovers
    {p : K × Module.Basis (Fin n ⊕ Fin (n + 1)) K V // p.1 ≠ 0 ∧ B.IsWittBasis p.1 p.2} _
    (fun w ↦ wittSpecChartι w.2.2) fun z ↦ by
      obtain ⟨c, b, hb, hc, hz⟩ := exists_mem_range_wittAffineSpaceChartι hB hnd hdim z
      rw [range_wittAffineSpaceChartι_eq_range_wittSpecChartι] at hz
      exact ⟨⟨(c, b), hc, hb⟩, hz⟩

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the structure morphism of the odd orthogonal
Grassmannian is smooth of relative dimension `oddOrthogonalDim n = n * (n + 1) / 2`. -/
theorem smoothOfRelativeDimension_oddOrthogonal_toSpec [IsAlgClosed K] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank K V = 2 * n + 1) :
    SmoothOfRelativeDimension (oddOrthogonalDim n)
      ((schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1)) := by
  let 𝒰 := wittSpecOpenCover hB hnd hdim
  have := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := @SmoothOfRelativeDimension (oddOrthogonalDim n))
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun w ↦ ?_
  change SmoothOfRelativeDimension (oddOrthogonalDim n)
    (wittSpecChartι w.2.2 ≫ (schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1))
  have hcomp : wittSpecChartι w.2.2 ≫ (schemeIsotropicLocus (n + 1) B).subschemeι ≫
      toSpec K V (n + 1) =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (MvPolynomial (ULift.{u} (WittChartCoord n)) K))) := by
    rw [wittSpecChartι_subschemeι_assoc, chartι_toSpec, ← Spec.map_comp]
    congr 1; ext r; simp
  rw [hcomp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (oddOrthogonalDim n))]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension (oddOrthogonalDim n)
    (algebraMap K (MvPolynomial (ULift.{u} (WittChartCoord n)) K))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap, ← natCard_ulift_wittChartCoord.{u} n]
  exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial K (ULift.{u} (WittChartCoord n))

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the odd orthogonal Grassmannian is smooth over
`Spec (.of K)`. -/
theorem smooth_oddOrthogonal_toSpec [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    Smooth ((schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1)) := by
  have := smoothOfRelativeDimension_oddOrthogonal_toSpec hB hnd hdim
  exact SmoothOfRelativeDimension.smooth (oddOrthogonalDim n) _

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the odd orthogonal Grassmannian is flat over
`Spec (.of K)`. -/
theorem flat_oddOrthogonal_toSpec [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    AlgebraicGeometry.Flat ((schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1)) := by
  have := smooth_oddOrthogonal_toSpec hB hnd hdim; infer_instance

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the odd orthogonal Grassmannian is regular. -/
theorem isRegular_oddOrthogonal [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    TauCeti.AlgebraicGeometry.IsRegular (schemeIsotropicLocus (n + 1) B).subscheme := by
  have := smooth_oddOrthogonal_toSpec hB hnd hdim
  exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth
    ((schemeIsotropicLocus (n + 1) B).subschemeι ≫ toSpec K V (n + 1))

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the odd orthogonal Grassmannian is normal. -/
theorem isNormalScheme_oddOrthogonal [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    TauCeti.AlgebraicGeometry.IsNormalScheme (schemeIsotropicLocus (n + 1) B).subscheme := by
  have := isRegular_oddOrthogonal hB hnd hdim; infer_instance

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the odd orthogonal Grassmannian is
Cohen–Macaulay. -/
theorem isCohenMacaulay_oddOrthogonal [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    (schemeIsotropicLocus (n + 1) B).subscheme.IsCohenMacaulay := by
  have := isRegular_oddOrthogonal hB hnd hdim; exact Scheme.IsCohenMacaulay.of_isRegular

/-- Over `[IsAlgClosed K]` (`[Invertible (2 : K)]`), the odd orthogonal Grassmannian is reduced. -/
theorem isReduced_oddOrthogonal [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    IsReduced (schemeIsotropicLocus (n + 1) B).subscheme := by
  have := isNormalScheme_oddOrthogonal hB hnd hdim; infer_instance

/-- **Integrality of the odd orthogonal Grassmannian**: over `[IsAlgClosed K]` with
`[Invertible (2 : K)]` and `Module.finrank K V = 2 * n + 1`,
`(schemeIsotropicLocus (n + 1) B).subscheme` is an integral scheme. -/
theorem isIntegral_oddOrthogonal [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    IsIntegral (schemeIsotropicLocus (n + 1) B).subscheme := by
  have : IsReduced (schemeIsotropicLocus (n + 1) B).subscheme :=
    isReduced_oddOrthogonal hB hnd hdim
  obtain ⟨b₀, hb₀⟩ := hB.exists_isWittBasis_one hnd hdim
  obtain ⟨pt₀⟩ : Nonempty (Spec (.of (MvPolynomial (ULift.{u} (WittChartCoord n)) K))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial (ULift.{u} (WittChartCoord n)) K)))
  have hNonempty : Nonempty (schemeIsotropicLocus (n + 1) B).subscheme :=
    ⟨wittSpecChartι hb₀ pt₀⟩
  have hPre : PreirreducibleSpace (schemeIsotropicLocus (n + 1) B).subscheme := by
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U₁ U₂ hU₁ hU₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ?_
    obtain ⟨c₁, b₁, hb₁, -, hp₁⟩ := exists_mem_range_wittAffineSpaceChartι hB hnd hdim z₁
    obtain ⟨c₂, b₂, hb₂, -, hp₂⟩ := exists_mem_range_wittAffineSpaceChartι hB hnd hdim z₂
    obtain ⟨z₀, hz₀₁, hz₀₂⟩ :=
      nonempty_range_wittAffineSpaceChartι_inter hB hnd hdim hb₁ hb₂
    rw [range_wittAffineSpaceChartι_eq_range_wittSpecChartι] at hp₁ hp₂ hz₀₁ hz₀₂
    obtain ⟨p₁, rfl⟩ := hp₁; obtain ⟨p₂, rfl⟩ := hp₂; obtain ⟨q₁, hq₁⟩ := hz₀₁
    have hopen1 : IsOpen (wittSpecChartι hb₁ ⁻¹' U₁) := hU₁.preimage (wittSpecChartι hb₁).continuous
    have hopen2 : IsOpen (wittSpecChartι hb₁ ⁻¹' Set.range (wittSpecChartι hb₂)) :=
      (wittSpecChartι hb₂).isOpenEmbedding.isOpen_range.preimage (wittSpecChartι hb₁).continuous
    obtain ⟨q₁', hq₁'U, r₁, hr₁⟩ := nonempty_preirreducible_inter hopen1 hopen2 ⟨p₁, hz₁⟩
      ⟨q₁, by simpa [hq₁] using hz₀₂⟩
    have hopen3 : IsOpen (wittSpecChartι hb₂ ⁻¹' U₁) := hU₁.preimage (wittSpecChartι hb₂).continuous
    have hopen4 : IsOpen (wittSpecChartι hb₂ ⁻¹' U₂) := hU₂.preimage (wittSpecChartι hb₂).continuous
    obtain ⟨r₂, hr₂U₁, hr₂U₂⟩ := nonempty_preirreducible_inter hopen3 hopen4
      ⟨r₁, by simpa [hr₁] using hq₁'U⟩ ⟨p₂, hz₂⟩
    exact ⟨wittSpecChartι hb₂ r₂, hr₂U₁, hr₂U₂⟩
  have : IrreducibleSpace (schemeIsotropicLocus (n + 1) B).subscheme :=
    { toPreirreducibleSpace := hPre, toNonempty := hNonempty }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **Krull dimension of the odd orthogonal Grassmannian**: over `[IsAlgClosed K]` with
`[Invertible (2 : K)]` and `Module.finrank K V = 2 * n + 1`,
`topologicalKrullDim (schemeIsotropicLocus (n + 1) B).subscheme = oddOrthogonalDim n`. -/
theorem topologicalKrullDim_oddOrthogonal [IsAlgClosed K] (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2 * n + 1) :
    topologicalKrullDim (schemeIsotropicLocus (n + 1) B).subscheme = oddOrthogonalDim n := by
  let 𝒰 := wittSpecOpenCover hB hnd hdim
  obtain ⟨b₀, hb₀⟩ := hB.exists_isWittBasis_one hnd hdim
  have : Nonempty 𝒰.I₀ := ⟨⟨(1, b₀), one_ne_zero, hb₀⟩⟩
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover 𝒰]
  have hchart (i : 𝒰.I₀) : topologicalKrullDim (𝒰.X i) = oddOrthogonalDim n := by
    have hspec : topologicalKrullDim
        (Spec (.of (MvPolynomial (ULift.{u} (WittChartCoord n)) K))) =
        ringKrullDim (MvPolynomial (ULift.{u} (WittChartCoord n)) K) :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    change topologicalKrullDim
      (Spec (.of (MvPolynomial (ULift.{u} (WittChartCoord n)) K))) = oddOrthogonalDim n
    rw [hspec, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, ENat.card_eq_coe_natCard, natCard_ulift_wittChartCoord]
    rfl
  simp [hchart]

end AlgClosedField

end GlobalGeometry

/-! ### 4. Concrete witnesses over `ℚ` (`n = 1`, `OG(1, 3)`) -/

section ConcreteWitness

/-- Standard odd Witt bilinear form `x_0 y_2 + x_2 y_0 + x_1 y_1` on `Fin 3 → ℚ`. -/
noncomputable def ratThreeWittForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin ((Pi.basisFun ℚ (Fin 3)).reindex (LinearMap.BilinForm.wittFlagEquiv 1))
    (Matrix.oddWitt 1 (1 : ℚ))

/-- Defining formula for `ratThreeWittForm`. -/
theorem ratThreeWittForm_def :
    ratThreeWittForm =
      Matrix.toBilin ((Pi.basisFun ℚ (Fin 3)).reindex (LinearMap.BilinForm.wittFlagEquiv 1))
        (Matrix.oddWitt 1 (1 : ℚ)) := (rfl)

/-- Concrete witness over `ℚ`: Witt basis and orthogonal flag for `ratThreeWittForm`, together with
an isotropic line `ℚ ∙ ![1, 0, 0]` and a non-isotropic line `ℚ ∙ ![0, 1, 0]`. -/
theorem ratThreeWittForm_nonisotropic_witness :
    ratThreeWittForm.IsWittBasis 1
        ((Pi.basisFun ℚ (Fin 3)).reindex (LinearMap.BilinForm.wittFlagEquiv 1)) ∧
      ratThreeWittForm.IsOrthogonalFlag (Pi.basisFun ℚ (Fin 3)) ∧
      (ℚ ∙ (![1, 0, 0] : Fin 3 → ℚ)) ≤
        ratThreeWittForm.orthogonal (ℚ ∙ (![1, 0, 0] : Fin 3 → ℚ)) ∧
      ¬ (ℚ ∙ (![0, 1, 0] : Fin 3 → ℚ)) ≤
        ratThreeWittForm.orthogonal (ℚ ∙ (![0, 1, 0] : Fin 3 → ℚ)) := by
  let bW := (Pi.basisFun ℚ (Fin 3)).reindex (LinearMap.BilinForm.wittFlagEquiv 1)
  have hbW : ratThreeWittForm.IsWittBasis 1 bW := by
    rw [LinearMap.BilinForm.isWittBasis_iff, ratThreeWittForm_def]
    exact LinearMap.BilinForm.toMatrix_toBilin bW (Matrix.oddWitt 1 (1 : ℚ))
  have hflag_eq :
      bW.reindex (LinearMap.BilinForm.wittFlagEquiv 1).symm = Pi.basisFun ℚ (Fin 3) := by
    ext i; simp [bW]
  have hflag : ratThreeWittForm.IsOrthogonalFlag (Pi.basisFun ℚ (Fin 3)) :=
    hflag_eq ▸ hbW.isOrthogonalFlag_reindex isUnit_one
  have he₀ : (![1, 0, 0] : Fin 3 → ℚ) = bW (.inl 0) := by
    ext k; fin_cases k <;> simp [bW]
  have he₁ : (![0, 1, 0] : Fin 3 → ℚ) = bW (.inr 0) := by
    ext k; fin_cases k <;> simp [bW]
  refine ⟨hbW, hflag, ?_, ?_⟩
  · rw [he₀, Submodule.span_singleton_le_iff_mem, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy; simp [hbW.apply_inl_inl]
  · intro hle
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp (hle (Submodule.mem_span_singleton_self _))
      _ (Submodule.mem_span_singleton_self _)
    rw [he₁, hbW.apply_inr_zero_inr_zero] at h0; exact one_ne_zero h0

/-- Concrete scheme witness: `(schemeIsotropicLocus 2 ratThreeWittForm).subscheme` over `ℚ` is
nonempty and proper over `Spec (.of ℚ)`. -/
theorem nonempty_oddOrthogonal_rat_fin_three :
    Nonempty (schemeIsotropicLocus 2 ratThreeWittForm).subscheme ∧
      IsProper ((schemeIsotropicLocus 2 ratThreeWittForm).subschemeι ≫
        toSpec ℚ (Fin 3 → ℚ) 2) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hbW := ratThreeWittForm_nonisotropic_witness.1
  obtain ⟨pt⟩ : Nonempty (Spec (.of (MvPolynomial (ULift.{0} (WittChartCoord 1)) ℚ))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial (ULift.{0} (WittChartCoord 1)) ℚ)))
  exact ⟨⟨wittSpecChartι hbW pt⟩, inferInstance⟩

end ConcreteWitness

end Module.Grassmannian
