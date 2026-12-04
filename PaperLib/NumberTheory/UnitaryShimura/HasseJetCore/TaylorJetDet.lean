module

public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.JacobiDifferential
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Basic

/-!
# Multi-Variable Serre--Tate Jacobians and Order-$c$ Transverse Taylor Jet Determinants

Formal power-series Jacobian calculus, cotangent transversality, and order-$c$ Taylor jet
determinant formulas along corank-$c$ Verschiebung strata of PEL and unitary Barsotti--Tate
deformation spaces (J.-P. Serre and J. Tate 1968, *Ann. of Math.* (2) 88, pp. 492--517,
N. M. Katz 1973, Springer Lecture Notes in Mathematics 350, pp. 69--190, W. Goldring and
J.-S. Koskivirta 2019, *Invent. Math.* 217, pp. 887--984):

1. **Multi-variable Serre--Tate Jacobian matrices and jet determinants**
   (`serreTateJacobianMatrix`, `serreTateJacobianLinearMap`, `serreTateJacobianDet`,
   `serreTateJacobianMatrix_mul_of_originEval_eq_zero`,
   `serreTateJacobianDet_mul_of_originEval_eq_zero`,
   `serreTateJacobianMatrix_matrixMul_of_originEval_eq_zero`,
   `serreTateJacobianDet_matrixMul_of_originEval_eq_zero`): $R$-linearity, reindexing invariance,
   diagonal unit-multiplier scaling $\det J(u \cdot h) = (\prod_a \mathrm{ev}_0(u_a)) \det J(h)$,
   and $\mathrm{GL}_\kappa(R[\![ X_\sigma ]\!])$ ideal-generator covariance when
   $\mathrm{ev}_0(h_a) = 0$.
2. **Transverse Serre--Tate jets, cotangent bijectivity, and augmentation-square separation**
   (`IsTransverseSerreTateJet`, `serreTateCotangentMap`, `serreTateAugIdeal`,
   `forall_originEval_serreTateDeriv_sum_eq_zero_iff`,
   `injective_slice_of_isUnit_serreTateJacobianDet`,
   `sum_smul_mem_serreTateAugIdeal_sq_iff_eq_zero`): exact linear independence of first-order
   Serre--Tate jets, bijectivity of the sliced cotangent map $\kappa \to R$, injectivity of the
   coordinate slice $\iota : \kappa \to \sigma$, and non-membership of nontrivial $R$-linear
   combinations in $\mathfrak{m}_\sigma^2$.
3. **Order-$c$ determinant vanishing and pure-ray degree-$c$ Taylor jets on corank-$c$ strata**
   (`coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt`,
   `X_pow_card_dvd_det_of_originEvalMatrix_eq_zero`,
   `coeff_single_card_det_eq_det_serreTateMatrixJet`,
   `originEval_serreTateMultiDeriv_single_card_det`): for any $c \times c$ formal matrix $S$ with
   $\mathrm{ev}_0(S) = 0$, every multi-index $|\alpha| < c$ has $\mathrm{coeff}_\alpha(\det S) = 0$,
   while along any coordinate ray $i \in \sigma$ one has
   $\mathrm{coeff}_{c e_i}(\det S) = \det(\mathrm{ev}_0(D_i S))$ and
   $\mathrm{ev}_0(D^{c e_i}(\det S)) = c!\,\det(\mathrm{ev}_0(D_i S))$.
4. **Squarefree mixed Serre--Tate multi-derivatives and transverse determinant jets**
   (`sliceMultiIndex`, `originEval_serreTateMultiDeriv_sliceMultiIndex`,
   `originEval_serreTateMultiDeriv_det_of_col_sliced`,
   `originEval_serreTateMultiDeriv_det_of_row_sliced`,
   `originEval_serreTateMultiDeriv_det_diagonal_upperTriangular`): factorial-free extraction
   $\mathrm{ev}_0(D^{\sum_a e_{\iota(a)}} f) = \mathrm{coeff}_{\sum_a e_{\iota(a)}}(f)$ for
   injective slices $\iota$, and exact evaluations of mixed order-$c$ Serre--Tate derivatives of
   $\det S$ on column-sliced, row-sliced, diagonal, and upper-triangular deformations.
5. **Unconditional unitary signature-$(2, 1)$ and $(2, 2)$ transverse jet witnesses**
   (`sig21TriangularJetTuple_transverse`, `sig22CorankTwoMatrix_transverse`): concrete producers
   inhabiting `IsTransverseSerreTateJet` over $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

* `serreTateJacobianMatrix`, `serreTateJacobianDet`, `IsTransverseSerreTateJet`
* `serreTateCotangentMap`, `serreTateAugIdeal`,
  `sum_smul_mem_serreTateAugIdeal_sq_iff_eq_zero`
* `coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt`,
  `coeff_single_card_det_eq_det_serreTateMatrixJet`,
  `originEval_serreTateMultiDeriv_single_card_det`
* `sliceMultiIndex`, `originEval_serreTateMultiDeriv_sliceMultiIndex`,
  `originEval_serreTateMultiDeriv_det_of_col_sliced`,
  `originEval_serreTateMultiDeriv_det_diagonal_upperTriangular`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Equiv Finset Finsupp Matrix MvPowerSeries

/-! ### Part 1: Multi-Variable Serre--Tate Jacobian Matrix, Jet Determinant & Ideal Covariance -/

section SerreTateJacobian

/-- The **Serre--Tate Jacobian matrix** $J_\iota(h) \in M_\kappa(R)$ of a $\kappa$-tuple of formal
power series $h : \kappa \to R[\![ X_\sigma ]\!]$ along a coordinate slice
$\iota : \kappa \to \sigma$, with $(a, b)$-entry $\mathrm{ev}_0(D_{\iota(b)}(h_a))$. -/
noncomputable def serreTateJacobianMatrix {σ R κ : Type*} [CommRing R]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) : Matrix κ κ R :=
  Matrix.of fun a b ↦ originEval (serreTateDeriv (ι b) (h a))

/-- Definitional expansion of `serreTateJacobianMatrix`. -/
theorem serreTateJacobianMatrix_def {σ R κ : Type*} [CommRing R]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) :
    serreTateJacobianMatrix ι h =
      Matrix.of fun a b ↦ originEval (serreTateDeriv (ι b) (h a)) := rfl

/-- Entrywise evaluation of `serreTateJacobianMatrix`. -/
@[scoped simp] theorem serreTateJacobianMatrix_apply {σ R κ : Type*} [CommRing R]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) (a b : κ) :
    serreTateJacobianMatrix ι h a b = originEval (serreTateDeriv (ι b) (h a)) := rfl

/-- Identification of `(serreTateJacobianMatrix ι h) a b` with the linear Taylor coefficient
`MvPowerSeries.coeff (Finsupp.single (ι b) 1) (h a)`. -/
theorem serreTateJacobianMatrix_eq_coeff {σ R κ : Type*} [CommRing R]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) (a b : κ) :
    serreTateJacobianMatrix ι h a b = MvPowerSeries.coeff (Finsupp.single (ι b) 1) (h a) := by
  rw [serreTateJacobianMatrix_apply, originEval_serreTateDeriv]

/-- Identification of `(serreTateJacobianMatrix ι h) a b` with `serreTateTangent (ι b) (h a)`. -/
theorem serreTateJacobianMatrix_eq_tangent {σ R κ : Type*} [CommRing R]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) (a b : κ) :
    serreTateJacobianMatrix ι h a b = serreTateTangent (ι b) (h a) := rfl

/-- Bundled $R$-linear map sending $h : \kappa \to R[\![ X_\sigma ]\!]$ to
`serreTateJacobianMatrix ι h`. -/
noncomputable def serreTateJacobianLinearMap {σ R κ : Type*} [CommRing R] (ι : κ → σ) :
    (κ → MvPowerSeries σ R) →ₗ[R] Matrix κ κ R where
  toFun := serreTateJacobianMatrix ι
  map_add' h₁ h₂ := by
    ext a b
    simp only [serreTateJacobianMatrix_apply, Pi.add_apply, map_add, Matrix.add_apply]
  map_smul' c h := by
    ext a b
    simp only [serreTateJacobianMatrix_apply, Pi.smul_apply, serreTateDeriv_smul,
      AlgHom.map_smul_of_tower, RingHom.id_apply, Matrix.smul_apply]

@[scoped simp] theorem serreTateJacobianLinearMap_apply {σ R κ : Type*} [CommRing R] (ι : κ → σ)
    (h : κ → MvPowerSeries σ R) :
    serreTateJacobianLinearMap ι h = serreTateJacobianMatrix ι h := rfl

@[scoped simp] theorem serreTateJacobianMatrix_zero {σ R κ : Type*} [CommRing R] (ι : κ → σ) :
    serreTateJacobianMatrix ι (0 : κ → MvPowerSeries σ R) = 0 :=
  map_zero (serreTateJacobianLinearMap ι)

theorem serreTateJacobianMatrix_add {σ R κ : Type*} [CommRing R] (ι : κ → σ)
    (h₁ h₂ : κ → MvPowerSeries σ R) :
    serreTateJacobianMatrix ι (h₁ + h₂) =
      serreTateJacobianMatrix ι h₁ + serreTateJacobianMatrix ι h₂ :=
  map_add (serreTateJacobianLinearMap ι) h₁ h₂

theorem serreTateJacobianMatrix_neg {σ R κ : Type*} [CommRing R] (ι : κ → σ)
    (h : κ → MvPowerSeries σ R) :
    serreTateJacobianMatrix ι (-h) = -serreTateJacobianMatrix ι h :=
  map_neg (serreTateJacobianLinearMap ι) h

theorem serreTateJacobianMatrix_sub {σ R κ : Type*} [CommRing R] (ι : κ → σ)
    (h₁ h₂ : κ → MvPowerSeries σ R) :
    serreTateJacobianMatrix ι (h₁ - h₂) =
      serreTateJacobianMatrix ι h₁ - serreTateJacobianMatrix ι h₂ :=
  map_sub (serreTateJacobianLinearMap ι) h₁ h₂

theorem serreTateJacobianMatrix_smul {σ R κ : Type*} [CommRing R] (ι : κ → σ) (c : R)
    (h : κ → MvPowerSeries σ R) :
    serreTateJacobianMatrix ι (c • h) = c • serreTateJacobianMatrix ι h :=
  map_smul (serreTateJacobianLinearMap ι) c h

@[scoped simp] theorem serreTateJacobianMatrix_const {σ R κ : Type*} [CommRing R] (ι : κ → σ)
    (r : κ → R) :
    serreTateJacobianMatrix ι (fun a ↦ (MvPowerSeries.C (r a) : MvPowerSeries σ R)) = 0 := by
  ext a b
  rw [serreTateJacobianMatrix_apply, serreTateDeriv_C, map_zero, Matrix.zero_apply]

/-- The **Serre--Tate Jacobian determinant** (`jet determinant`)
$\det J_\iota(h) = \det\bigl(\mathrm{ev}_0(D_{\iota(b)} h_a)\bigr)_{a,b \in \kappa} \in R$. -/
noncomputable def serreTateJacobianDet {σ R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) : R :=
  (serreTateJacobianMatrix ι h).det

/-- Definitional unfolding of `serreTateJacobianDet`. -/
theorem serreTateJacobianDet_def {σ R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) :
    serreTateJacobianDet ι h = (serreTateJacobianMatrix ι h).det := rfl

/-- Over a $1$-element index type `[Unique κ]`, `serreTateJacobianDet` reduces to the single
Serre--Tate derivative `originEval (serreTateDeriv (ι default) (h default))`. -/
theorem serreTateJacobianDet_unique {σ R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    [Unique κ] (ι : κ → σ) (h : κ → MvPowerSeries σ R) :
    serreTateJacobianDet ι h = originEval (serreTateDeriv (ι default) (h default)) := by
  rw [serreTateJacobianDet_def, Matrix.det_unique, serreTateJacobianMatrix_apply]

/-- Reindexing $\kappa$ along $e : \kappa' \simeq \kappa$ conjugates `serreTateJacobianMatrix` by
`Matrix.reindex e.symm e.symm`. -/
theorem serreTateJacobianMatrix_reindex {σ R κ κ' : Type*} [CommRing R]
    (e : κ' ≃ κ) (ι : κ → σ) (h : κ → MvPowerSeries σ R) :
    serreTateJacobianMatrix (ι ∘ e) (h ∘ e) =
      Matrix.reindex e.symm e.symm (serreTateJacobianMatrix ι h) := by
  ext a b
  rfl

/-- Reindexing invariance of `serreTateJacobianDet` under simultaneous permutation of equations and
slice coordinates. -/
theorem serreTateJacobianDet_reindex {σ R κ κ' : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ' ≃ κ) (ι : κ → σ) (h : κ → MvPowerSeries σ R) :
    serreTateJacobianDet (ι ∘ e) (h ∘ e) = serreTateJacobianDet ι h := by
  rw [serreTateJacobianDet_def, serreTateJacobianMatrix_reindex, Matrix.det_reindex_self,
    serreTateJacobianDet_def]

/-- For an injective slice $\iota : \kappa \to \sigma$, the coordinate tuple
$a \mapsto X_{\iota(a)}$ has identity Serre--Tate Jacobian matrix $I_\kappa$. -/
theorem serreTateJacobianMatrix_X {σ R κ : Type*} [CommRing R] [DecidableEq κ]
    {ι : κ → σ} (hι : Function.Injective ι) :
    serreTateJacobianMatrix ι (fun a ↦ (MvPowerSeries.X (ι a) : MvPowerSeries σ R)) = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [serreTateJacobianMatrix_apply, serreTateDeriv_X_self, originEval_torusParam,
      Matrix.one_apply_eq]
  · have hne : ι a ≠ ι b := fun heq ↦ hab (hι heq)
    rw [serreTateJacobianMatrix_apply, serreTateDeriv_X_of_ne hne, map_zero,
      Matrix.one_apply_ne hab]

/-- Unit Jacobian determinant $\det J_\iota(X \circ \iota) = 1$ for any injective coordinate
slice. -/
theorem serreTateJacobianDet_X {σ R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {ι : κ → σ} (hι : Function.Injective ι) :
    serreTateJacobianDet ι (fun a ↦ (MvPowerSeries.X (ι a) : MvPowerSeries σ R)) = 1 := by
  rw [serreTateJacobianDet_def, serreTateJacobianMatrix_X hι, Matrix.det_one]

/-- For an injective slice $\iota : \kappa \to \sigma$, the shifted torus parameters
$a \mapsto q_{\iota(a)} - 1$ have identity Serre--Tate Jacobian matrix $I_\kappa$. -/
theorem serreTateJacobianMatrix_torusParam_sub_one {σ R κ : Type*} [CommRing R] [DecidableEq κ]
    {ι : κ → σ} (hι : Function.Injective ι) :
    serreTateJacobianMatrix ι (fun a ↦ serreTateTorusParam (R := R) (ι a) - 1) = 1 := by
  have heq :
      (fun a ↦ serreTateTorusParam (R := R) (ι a) - 1) =
        (fun a ↦ (MvPowerSeries.X (ι a) : MvPowerSeries σ R)) := by
    ext a
    rw [serreTateTorusParam_def, add_sub_cancel_left]
  rw [heq, serreTateJacobianMatrix_X hι]

/-- **Pointwise Multiplier Leibniz Law for `serreTateJacobianMatrix`**: when every $h_a$ vanishes at
the origin (`∀ a, originEval (h a) = 0`), multiplying each $h_a$ by $u_a \in
R[\![ X_\sigma ]\!]$ left-multiplies the Jacobian matrix by
`Matrix.diagonal (fun a ↦ originEval (u a))`. -/
theorem serreTateJacobianMatrix_mul_of_originEval_eq_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ) (u : κ → MvPowerSeries σ R)
    {h : κ → MvPowerSeries σ R} (hh₀ : ∀ a : κ, originEval (h a) = 0) :
    serreTateJacobianMatrix ι (fun a ↦ u a * h a) =
      Matrix.diagonal (fun a ↦ originEval (u a)) * serreTateJacobianMatrix ι h := by
  ext a b
  rw [serreTateJacobianMatrix_apply, serreTateDeriv_mul, map_add, map_mul, map_mul, hh₀ a,
    mul_zero, zero_add, Matrix.diagonal_mul, serreTateJacobianMatrix_apply]

/-- **Ideal-Generator Scaling Law for `serreTateJacobianDet`**: when `∀ a, originEval (h a) = 0`,
scaling each $h_a$ by $u_a$ multiplies `serreTateJacobianDet` by $\prod_{a \in \kappa}
\mathrm{ev}_0(u_a)$. -/
theorem serreTateJacobianDet_mul_of_originEval_eq_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ) (u : κ → MvPowerSeries σ R)
    {h : κ → MvPowerSeries σ R} (hh₀ : ∀ a : κ, originEval (h a) = 0) :
    serreTateJacobianDet ι (fun a ↦ u a * h a) =
      (∏ a : κ, originEval (u a)) * serreTateJacobianDet ι h := by
  rw [serreTateJacobianDet_def, serreTateJacobianMatrix_mul_of_originEval_eq_zero ι u hh₀,
    Matrix.det_mul, Matrix.det_diagonal, serreTateJacobianDet_def]

/-- Multiplying vanishing stratum equations $h_a$ by formal power-series units $u_a$ preserves and
reflects unit invertibility of `serreTateJacobianDet`. -/
theorem isUnit_serreTateJacobianDet_mul_units_iff {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ) {u : κ → MvPowerSeries σ R}
    (hu : ∀ a : κ, IsUnit (u a)) {h : κ → MvPowerSeries σ R}
    (hh₀ : ∀ a : κ, originEval (h a) = 0) :
    IsUnit (serreTateJacobianDet ι (fun a ↦ u a * h a)) ↔
      IsUnit (serreTateJacobianDet ι h) := by
  have hprod_unit : IsUnit (∏ a : κ, originEval (u a)) :=
    Finset.prod_induction (fun a ↦ originEval (u a)) IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      (fun a _ ↦ (hu a).map (originEval (σ := σ) (R := R)).toMonoidHom)
  rw [serreTateJacobianDet_mul_of_originEval_eq_zero ι u hh₀, IsUnit.mul_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hprod_unit, h'⟩⟩

/-- **Matrix Ideal-Generator Leibniz Law**: when `∀ a, originEval (h a) = 0`, transforming $h$ by
any formal matrix $P \in M_\kappa(R[\![ X_\sigma ]\!])$ acts on
`serreTateJacobianMatrix` by left multiplication by `originEvalMatrix P`. -/
theorem serreTateJacobianMatrix_matrixMul_of_originEval_eq_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] (ι : κ → σ) (P : Matrix κ κ (MvPowerSeries σ R))
    {h : κ → MvPowerSeries σ R} (hh₀ : ∀ a : κ, originEval (h a) = 0) :
    serreTateJacobianMatrix ι (fun a ↦ ∑ c : κ, P a c * h c) =
      originEvalMatrix P * serreTateJacobianMatrix ι h := by
  ext a b
  rw [serreTateJacobianMatrix_apply, serreTateDeriv_sum, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [serreTateDeriv_mul, map_add, map_mul, map_mul, hh₀ c, mul_zero, zero_add,
    originEvalMatrix_apply, serreTateJacobianMatrix_apply]

/-- Determinant transformation law under formal matrix change of stratum generators:
$\det J_\iota(P h) = \det(\mathrm{ev}_0 P) \cdot \det J_\iota(h)$ when `∀ a, originEval (h a) = 0`.
-/
theorem serreTateJacobianDet_matrixMul_of_originEval_eq_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ) (P : Matrix κ κ (MvPowerSeries σ R))
    {h : κ → MvPowerSeries σ R} (hh₀ : ∀ a : κ, originEval (h a) = 0) :
    serreTateJacobianDet ι (fun a ↦ ∑ c : κ, P a c * h c) =
      (originEvalMatrix P).det * serreTateJacobianDet ι h := by
  rw [serreTateJacobianDet_def, serreTateJacobianMatrix_matrixMul_of_originEval_eq_zero ι P hh₀,
    Matrix.det_mul, serreTateJacobianDet_def]

/-- Full $\mathrm{GL}_\kappa(R[\![ X_\sigma ]\!])$ invariance of unit
`serreTateJacobianDet` on formal series vanishing at the origin. -/
theorem isUnit_serreTateJacobianDet_gl_iff {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ)
    (P : Matrix.GeneralLinearGroup κ (MvPowerSeries σ R))
    {h : κ → MvPowerSeries σ R} (hh₀ : ∀ a : κ, originEval (h a) = 0) :
    IsUnit (serreTateJacobianDet ι (fun a ↦ ∑ c : κ, P.val a c * h c)) ↔
      IsUnit (serreTateJacobianDet ι h) := by
  have hP₀ : IsUnit (originEvalMatrix P.val).det := by
    rw [det_originEvalMatrix]
    exact ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).map
      (originEval (σ := σ) (R := R)).toMonoidHom
  rw [serreTateJacobianDet_matrixMul_of_originEval_eq_zero ι P.val hh₀, IsUnit.mul_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hP₀, h'⟩⟩

end SerreTateJacobian

/-! ### Part 2: Transverse Serre--Tate Jets, Cotangent Maps & Augmentation Ideal -/

section CotangentTransversality

/-- Predicate asserting that a $\kappa$-tuple $h : \kappa \to R[\![ X_\sigma ]\!]$
vanishes at the special fiber $X = 0$ and has invertible Serre--Tate Jacobian determinant along the
coordinate slice $\iota : \kappa \to \sigma$. -/
def IsTransverseSerreTateJet {σ R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) : Prop :=
  (∀ a : κ, originEval (h a) = 0) ∧ IsUnit (serreTateJacobianDet ι h)

theorem isTransverseSerreTateJet_iff {σ R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) :
    IsTransverseSerreTateJet ι h ↔
      (∀ a : κ, originEval (h a) = 0) ∧ IsUnit (serreTateJacobianDet ι h) :=
  Iff.rfl

theorem IsTransverseSerreTateJet.originEval_eq_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (ht : IsTransverseSerreTateJet ι h) (a : κ) :
    originEval (h a) = 0 :=
  ht.1 a

theorem IsTransverseSerreTateJet.isUnit_jacobianDet {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (ht : IsTransverseSerreTateJet ι h) :
    IsUnit (serreTateJacobianDet ι h) :=
  ht.2

/-- Ideal-generator unit invariance of `IsTransverseSerreTateJet`. -/
theorem isTransverseSerreTateJet_mul_units_iff {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ) {u : κ → MvPowerSeries σ R}
    (hu : ∀ a : κ, IsUnit (u a)) (h : κ → MvPowerSeries σ R) :
    IsTransverseSerreTateJet ι (fun a ↦ u a * h a) ↔ IsTransverseSerreTateJet ι h := by
  constructor
  · rintro ⟨h0, hdet⟩
    have hh₀ : ∀ a : κ, originEval (h a) = 0 := by
      intro a
      have hua : IsUnit (originEval (u a)) :=
        (hu a).map (originEval (σ := σ) (R := R)).toMonoidHom
      have hm : originEval (u a) * originEval (h a) = 0 := by
        rw [← map_mul, h0 a]
      exact hua.mul_right_eq_zero.mp hm
    exact ⟨hh₀, (isUnit_serreTateJacobianDet_mul_units_iff ι hu hh₀).mp hdet⟩
  · rintro ⟨hh₀, hdet⟩
    refine ⟨fun a ↦ ?_, (isUnit_serreTateJacobianDet_mul_units_iff ι hu hh₀).mpr hdet⟩
    rw [map_mul, hh₀ a, mul_zero]

/-- $\mathrm{GL}_\kappa(R[\![ X_\sigma ]\!])$ invariance of
`IsTransverseSerreTateJet`. -/
theorem isTransverseSerreTateJet_gl_iff {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (ι : κ → σ)
    (P : Matrix.GeneralLinearGroup κ (MvPowerSeries σ R))
    (h : κ → MvPowerSeries σ R) :
    IsTransverseSerreTateJet ι (fun a ↦ ∑ c : κ, P.val a c * h c) ↔
      IsTransverseSerreTateJet ι h := by
  constructor
  · rintro ⟨h0, hdet⟩
    have hh₀ : ∀ a : κ, originEval (h a) = 0 := by
      intro a
      have hvec : originEvalMatrix P.val *ᵥ (fun c ↦ originEval (h c)) = 0 := by
        ext r
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h0 r, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_mul, originEvalMatrix_apply]
      have hinv : originEvalMatrix P.inv * originEvalMatrix P.val = 1 := by
        rw [← originEvalMatrix_mul, P.inv_val, originEvalMatrix_one]
      have hsol : (fun c ↦ originEval (h c)) = 0 := by
        calc
          (fun c ↦ originEval (h c)) =
              (originEvalMatrix P.inv * originEvalMatrix P.val) *ᵥ
                (fun c ↦ originEval (h c)) := by
            rw [hinv, Matrix.one_mulVec]
          _ = originEvalMatrix P.inv *ᵥ
                (originEvalMatrix P.val *ᵥ (fun c ↦ originEval (h c))) := by
            rw [Matrix.mulVec_mulVec]
          _ = 0 := by
            rw [hvec, Matrix.mulVec_zero]
      exact congrFun hsol a
    exact ⟨hh₀, (isUnit_serreTateJacobianDet_gl_iff ι P hh₀).mp hdet⟩
  · rintro ⟨hh₀, hdet⟩
    refine ⟨fun a ↦ ?_, (isUnit_serreTateJacobianDet_gl_iff ι P hh₀).mpr hdet⟩
    rw [map_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [map_mul, hh₀ c, mul_zero]

/-- The **sliced Serre--Tate cotangent map** $(\kappa \to R) \to_R (\kappa \to R)$ sending a
coefficient vector $c$ to $b \mapsto \mathrm{ev}_0(D_{\iota(b)}(\sum_{a \in \kappa} c_a \cdot
h_a))$. -/
noncomputable def serreTateCotangentMap {σ R κ : Type*} [CommRing R] [Fintype κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) : (κ → R) →ₗ[R] (κ → R) where
  toFun c b := originEval (serreTateDeriv (ι b) (∑ a : κ, c a • h a))
  map_add' c₁ c₂ := by
    ext b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
  map_smul' r c := by
    ext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
      serreTateDeriv_smul, AlgHom.map_smul_of_tower]

theorem serreTateCotangentMap_apply {σ R κ : Type*} [CommRing R] [Fintype κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) (c : κ → R) (b : κ) :
    serreTateCotangentMap ι h c b =
      originEval (serreTateDeriv (ι b) (∑ a : κ, c a • h a)) := rfl

/-- Matrix representation `serreTateCotangentMap ι h c = (serreTateJacobianMatrix ι h)ᵀ *ᵥ c`. -/
theorem serreTateCotangentMap_eq_transpose_mulVec {σ R κ : Type*} [CommRing R] [Fintype κ]
    (ι : κ → σ) (h : κ → MvPowerSeries σ R) (c : κ → R) :
    serreTateCotangentMap ι h c = (serreTateJacobianMatrix ι h)ᵀ *ᵥ c := by
  ext b
  rw [serreTateCotangentMap_apply, serreTateDeriv_sum, map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [serreTateDeriv_smul, AlgHom.map_smul_of_tower, smul_eq_mul, Matrix.transpose_apply,
    serreTateJacobianMatrix_apply, mul_comm]

/-- **Injectivity of the Cotangent Map**: when `IsUnit (serreTateJacobianDet ι h)`, the linear map
`serreTateCotangentMap ι h : (κ → R) →ₗ[R] (κ → R)` is injective. -/
theorem serreTateCotangentMap_injective_of_isUnit {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (hu : IsUnit (serreTateJacobianDet ι h)) :
    Function.Injective (serreTateCotangentMap ι h) := by
  have hJT_unit : IsUnit (serreTateJacobianMatrix ι h)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact hu
  intro c₁ c₂ heq
  have hdiff : serreTateCotangentMap ι h (c₁ - c₂) = 0 := by
    rw [map_sub, heq, sub_self]
  rw [serreTateCotangentMap_eq_transpose_mulVec] at hdiff
  have hzero : c₁ - c₂ = 0 := by
    calc
      c₁ - c₂ =
          ((serreTateJacobianMatrix ι h)ᵀ⁻¹ * (serreTateJacobianMatrix ι h)ᵀ) *ᵥ (c₁ - c₂) := by
        rw [Matrix.nonsing_inv_mul _ hJT_unit, Matrix.one_mulVec]
      _ = (serreTateJacobianMatrix ι h)ᵀ⁻¹ *ᵥ
            ((serreTateJacobianMatrix ι h)ᵀ *ᵥ (c₁ - c₂)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hdiff, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hzero

/-- **Surjectivity of the Cotangent Map**: when `IsUnit (serreTateJacobianDet ι h)`, every target
covector $v : \kappa \to R$ is realized by an explicit linear combination of $(h_a)_{a \in \kappa}$.
-/
theorem serreTateCotangentMap_surjective_of_isUnit {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (hu : IsUnit (serreTateJacobianDet ι h)) :
    Function.Surjective (serreTateCotangentMap ι h) := by
  have hJT_unit : IsUnit (serreTateJacobianMatrix ι h)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact hu
  intro v
  refine ⟨(serreTateJacobianMatrix ι h)ᵀ⁻¹ *ᵥ v, ?_⟩
  rw [serreTateCotangentMap_eq_transpose_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hJT_unit, Matrix.one_mulVec]

/-- **Exact Linear Independence of First-Order Serre--Tate Jets**: when
`IsUnit (serreTateJacobianDet ι h)`, a linear combination $\sum_{a \in \kappa} c_a \cdot h_a$ has
vanishing first-order Serre--Tate derivative along every $\iota(b)$ if and only if $c = 0$. -/
theorem forall_originEval_serreTateDeriv_sum_eq_zero_iff {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (hu : IsUnit (serreTateJacobianDet ι h)) (c : κ → R) :
    (∀ b : κ, originEval (serreTateDeriv (ι b) (∑ a : κ, c a • h a)) = 0) ↔ c = 0 := by
  constructor
  · intro hall
    apply serreTateCotangentMap_injective_of_isUnit hu
    ext b
    rw [serreTateCotangentMap_apply, hall b, map_zero, Pi.zero_apply]
  · rintro rfl b
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero]

/-- For every nonzero $c : \kappa \to R$, `IsUnit (serreTateJacobianDet ι h)` guarantees a slice
index $b \in \kappa$ at which the linear Taylor coefficient at `Finsupp.single (ι b) 1` of
$\sum_a c_a \cdot h_a$ is nonzero. -/
theorem exists_single_coeff_sum_ne_zero_of_ne_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (hu : IsUnit (serreTateJacobianDet ι h)) {c : κ → R} (hc : c ≠ 0) :
    ∃ b : κ, MvPowerSeries.coeff (Finsupp.single (ι b) 1) (∑ a : κ, c a • h a) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hc
  refine (forall_originEval_serreTateDeriv_sum_eq_zero_iff hu c).mp fun b ↦ ?_
  rw [originEval_serreTateDeriv]
  exact hall b

/-- Over any nontrivial commutative ring $R$, invertibility of `serreTateJacobianDet ι h` forces
the coordinate slice $\iota : \kappa \to \sigma$ to be injective. -/
theorem injective_slice_of_isUnit_serreTateJacobianDet {σ R κ : Type*} [CommRing R] [Nontrivial R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (hu : IsUnit (serreTateJacobianDet ι h)) :
    Function.Injective ι := by
  intro b₁ b₂ hb
  by_contra hne
  have hdet0 : (serreTateJacobianMatrix ι h).det = 0 := by
    refine Matrix.det_zero_of_column_eq hne fun a ↦ ?_
    rw [serreTateJacobianMatrix_apply, serreTateJacobianMatrix_apply, hb]
  rw [serreTateJacobianDet_def, hdet0] at hu
  exact not_isUnit_zero hu

/-- The **special-fiber augmentation ideal** $\mathfrak{m}_\sigma = \ker(\mathrm{ev}_0) \subseteq
R[\![ X_\sigma ]\!]$ consisting of all formal power series vanishing at $X = 0$. -/
noncomputable def serreTateAugIdeal (σ R : Type*) [CommRing R] : Ideal (MvPowerSeries σ R) :=
  RingHom.ker (originEval (σ := σ) (R := R)).toRingHom

theorem serreTateAugIdeal_def (σ R : Type*) [CommRing R] :
    serreTateAugIdeal σ R = RingHom.ker (originEval (σ := σ) (R := R)).toRingHom := rfl

@[scoped simp] theorem mem_serreTateAugIdeal_iff {σ R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) :
    f ∈ serreTateAugIdeal σ R ↔ originEval f = 0 :=
  RingHom.mem_ker

/-- Every series $g \in \mathfrak{m}_\sigma^2$ in the square of the augmentation ideal is
annihilated by all first-order Serre--Tate tangent functionals $\tau_i = \mathrm{ev}_0 \circ D_i$.
-/
theorem serreTateTangent_eq_zero_of_mem_augIdeal_sq {σ R : Type*} [CommRing R]
    {g : MvPowerSeries σ R} (hg : g ∈ serreTateAugIdeal σ R ^ 2) (i : σ) :
    serreTateTangent i g = 0 := by
  rw [sq] at hg
  refine Submodule.mul_induction_on hg (fun f₁ hf₁ f₂ hf₂ ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [serreTateTangent_mul, (mem_serreTateAugIdeal_iff f₁).mp hf₁,
      (mem_serreTateAugIdeal_iff f₂).mp hf₂, zero_mul, zero_mul, add_zero]
  · rw [map_add, hx, hy, add_zero]

/-- Every linear monomial coefficient $\mathrm{coeff}_{e_i}(g)$ vanishes for $g \in
\mathfrak{m}_\sigma^2$. -/
theorem coeff_single_one_eq_zero_of_mem_augIdeal_sq {σ R : Type*} [CommRing R]
    {g : MvPowerSeries σ R} (hg : g ∈ serreTateAugIdeal σ R ^ 2) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) g = 0 := by
  rw [← serreTateTangent_eq_coeff]
  exact serreTateTangent_eq_zero_of_mem_augIdeal_sq hg i

/-- **Augmentation-Square Separation Theorem**: when `IsTransverseSerreTateJet ι h` holds, an
$R$-linear combination $\sum_{a \in \kappa} c_a \cdot h_a$ belongs to $\mathfrak{m}_\sigma^2$ if
and only if $c = 0$. -/
theorem sum_smul_mem_serreTateAugIdeal_sq_iff_eq_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (ht : IsTransverseSerreTateJet ι h) (c : κ → R) :
    ∑ a : κ, c a • h a ∈ serreTateAugIdeal σ R ^ 2 ↔ c = 0 := by
  constructor
  · intro hmem
    by_contra hc
    obtain ⟨b, hb⟩ := exists_single_coeff_sum_ne_zero_of_ne_zero ht.2 hc
    exact hb (coeff_single_one_eq_zero_of_mem_augIdeal_sq hmem (ι b))
  · rintro rfl
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Submodule.zero_mem]

/-- Every nonzero $R$-linear combination of a transverse Serre--Tate tuple lies in
$\mathfrak{m}_\sigma \setminus \mathfrak{m}_\sigma^2$. -/
theorem sum_smul_mem_augIdeal_and_notMem_sq_of_ne_zero {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} {h : κ → MvPowerSeries σ R}
    (ht : IsTransverseSerreTateJet ι h) {c : κ → R} (hc : c ≠ 0) :
    ∑ a : κ, c a • h a ∈ serreTateAugIdeal σ R ∧
      ∑ a : κ, c a • h a ∉ serreTateAugIdeal σ R ^ 2 := by
  refine ⟨?_, fun hsq ↦ hc ((sum_smul_mem_serreTateAugIdeal_sq_iff_eq_zero ht c).mp hsq)⟩
  rw [mem_serreTateAugIdeal_iff, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, ht.1 a, smul_zero]

end CotangentTransversality

/-! ### Part 3: Order-$c$ Determinant Vanishing and Pure-Ray Degree-$c$ Taylor Jets -/

section OrderCDetTaylorJet

/-- Finite products of formal power series vanishing at the origin vanish to total degree at least
the number of factors: if `∀ b ∈ t, originEval (f b) = 0`, then `coeff α (∏ b ∈ t, f b) = 0` for
every multi-index with `α.degree < t.card`. -/
theorem coeff_prod_eq_zero_of_originEval_eq_zero_of_degree_lt {σ R β : Type*} [CommRing R]
    (t : Finset β) (f : β → MvPowerSeries σ R)
    (hf₀ : ∀ b ∈ t, originEval (f b) = 0) {α : σ →₀ ℕ} (hlt : α.degree < t.card) :
    MvPowerSeries.coeff α (∏ b ∈ t, f b) = 0 := by
  classical
  induction t using Finset.induction_on generalizing α with
  | empty =>
    exact absurd hlt (Nat.not_lt_zero α.degree)
  | insert x s hx ih =>
    have hcard : (insert x s).card = s.card + 1 := by simp [hx]
    rw [hcard] at hlt
    rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
    have hdeg_add : p.1.degree + p.2.degree = α.degree := by
      rw [← map_add Finsupp.degree, hp_eq]
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff_apply, ← originEval_apply,
        hf₀ x (Finset.mem_insert_self x s), zero_mul]
    · have hp1_pos : 0 < p.1.degree :=
        Nat.pos_of_ne_zero fun hz ↦ hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
      have hp2_lt : p.2.degree < s.card := by omega
      have hc2 : MvPowerSeries.coeff p.2 (∏ b ∈ s, f b) = 0 :=
        ih (fun b hb ↦ hf₀ b (Finset.mem_insert_of_mem hb)) hp2_lt
      rw [hc2, mul_zero]

/-- **Order-$c$ Determinant Vanishing Theorem on Corank-$c$ Strata**: for any $c \times c$ formal
matrix $S \in M_\kappa(R[\![ X_\sigma ]\!])$ with `originEvalMatrix S = 0`, every
multi-index $\alpha \in \mathbb{N}^{(\sigma)}$ of total degree $|\alpha| < |\kappa|$ has
`MvPowerSeries.coeff α S.det = 0`. -/
theorem coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {S : Matrix κ κ (MvPowerSeries σ R)}
    (hS₀ : originEvalMatrix S = 0) {α : σ →₀ ℕ} (hlt : α.degree < Fintype.card κ) :
    MvPowerSeries.coeff α S.det = 0 := by
  rw [Matrix.det_apply', map_sum]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  have hsign :
      (((Equiv.Perm.sign π : ℤ) : MvPowerSeries σ R) * ∏ b : κ, S (π b) b) =
        MvPowerSeries.C ((Equiv.Perm.sign π : ℤ) : R) * ∏ b : κ, S (π b) b := by
    congr 1
    rw [MvPowerSeries.c_eq_algebraMap, map_intCast]
  rw [hsign, MvPowerSeries.coeff_C_mul]
  have hcard : (Finset.univ : Finset κ).card = Fintype.card κ := Finset.card_univ
  have hprod0 : MvPowerSeries.coeff α (∏ b ∈ (Finset.univ : Finset κ), S (π b) b) = 0 := by
    refine coeff_prod_eq_zero_of_originEval_eq_zero_of_degree_lt Finset.univ
      (fun b ↦ S (π b) b) (fun b _ ↦ ?_) (by rwa [hcard])
    rw [← originEvalMatrix_apply, hS₀, Matrix.zero_apply]
  rw [hprod0, mul_zero]

/-- Over a single Serre--Tate coordinate $\sigma = \mathrm{Fin}\,1$, `originEvalMatrix S = 0`
implies $X_0^{|\kappa|} \mid \det S$ in $R[\![ X_{\mathrm{Fin}\,1} ]\!]$. -/
theorem X_pow_card_dvd_det_of_originEvalMatrix_eq_zero {R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {S : Matrix κ κ (MvPowerSeries (Fin 1) R)}
    (hS₀ : originEvalMatrix S = 0) :
    (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) R) ^ Fintype.card κ ∣ S.det := by
  rw [MvPowerSeries.X_pow_dvd_iff]
  intro α hlt
  apply coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt hS₀
  have hdeg : α.degree = α 0 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
  rwa [hdeg]

/-- Pure-ray homogeneous degree-$|t|$ coefficient of a product of series vanishing at the origin:
$\mathrm{coeff}_{|t| e_i}(\prod_{b \in t} f_b) = \prod_{b \in t} \mathrm{coeff}_{e_i}(f_b)$. -/
theorem coeff_single_card_prod_of_originEval_eq_zero {σ R β : Type*} [CommRing R]
    (t : Finset β) (i : σ) (f : β → MvPowerSeries σ R)
    (hf₀ : ∀ b ∈ t, originEval (f b) = 0) :
    MvPowerSeries.coeff (Finsupp.single i t.card) (∏ b ∈ t, f b) =
      ∏ b ∈ t, MvPowerSeries.coeff (Finsupp.single i 1) (f b) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp
  | insert x s hx ih =>
    have hcard : (insert x s).card = s.card + 1 := by simp [hx]
    rw [hcard, Finset.prod_insert hx, Finset.prod_insert hx, MvPowerSeries.coeff_mul]
    let p₀ : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single i 1, Finsupp.single i s.card)
    have hp₀ : p₀ ∈ Finset.antidiagonal (Finsupp.single i (s.card + 1)) := by
      rw [Finset.mem_antidiagonal]
      change Finsupp.single i 1 + Finsupp.single i s.card = Finsupp.single i (s.card + 1)
      rw [← Finsupp.single_add, Nat.add_comm 1 s.card]
    rw [Finset.sum_eq_single p₀]
    · change MvPowerSeries.coeff (Finsupp.single i 1) (f x) *
          MvPowerSeries.coeff (Finsupp.single i s.card) (∏ b ∈ s, f b) = _
      rw [ih (fun b hb ↦ hf₀ b (Finset.mem_insert_of_mem hb))]
    · intro p hp hp_ne
      have hp_eq : p.1 + p.2 = Finsupp.single i (s.card + 1) := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_zero_eq_constantCoeff_apply, ← originEval_apply,
          hf₀ x (Finset.mem_insert_self x s), zero_mul]
      · by_cases hdeg1 : p.1.degree = 1
        · exfalso
          have hp1_supp : p.1 = Finsupp.single i (p.1 i) := by
            ext j
            by_cases hij : j = i
            · subst hij
              rw [Finsupp.single_eq_same]
            · have hj0 : (p.1 + p.2) j = 0 := by
                rw [hp_eq, Finsupp.single_eq_of_ne hij]
              rw [Finsupp.add_apply] at hj0
              have hp1j : p.1 j = 0 := Nat.eq_zero_of_add_eq_zero_right hj0
              rw [hp1j, Finsupp.single_eq_of_ne hij]
          have hp1_i : p.1 i = 1 := by
            have hd := hdeg1
            rw [hp1_supp, Finsupp.degree_single] at hd
            exact hd
          have hp1_eq : p.1 = Finsupp.single i 1 := by
            rw [hp1_supp, hp1_i]
          have hp2_eq : p.2 = Finsupp.single i s.card := by
            apply add_left_cancel (a := Finsupp.single i 1)
            calc
              Finsupp.single i 1 + p.2 = p.1 + p.2 := by rw [hp1_eq]
              _ = Finsupp.single i (s.card + 1) := hp_eq
              _ = Finsupp.single i (1 + s.card) := by rw [Nat.add_comm]
              _ = Finsupp.single i 1 + Finsupp.single i s.card :=
                Finsupp.single_add i 1 s.card
          exact hp_ne (Prod.ext hp1_eq hp2_eq)
        · have hp1_pos : 0 < p.1.degree :=
            Nat.pos_of_ne_zero fun hz ↦ hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
          have hdeg_sum : p.1.degree + p.2.degree = s.card + 1 := by
            rw [← map_add Finsupp.degree, hp_eq, Finsupp.degree_single]
          have hp2_lt : p.2.degree < s.card := by omega
          have hc2 : MvPowerSeries.coeff p.2 (∏ b ∈ s, f b) = 0 :=
            coeff_prod_eq_zero_of_originEval_eq_zero_of_degree_lt s f
              (fun b hb ↦ hf₀ b (Finset.mem_insert_of_mem hb)) hp2_lt
          rw [hc2, mul_zero]
    · intro hnot
      exact absurd hp₀ hnot

/-- **Homogeneous Degree-$c$ Pure-Ray Taylor Jet Determinant Theorem**: for any $c \times c$ formal
matrix $S \in M_\kappa(R[\![ X_\sigma ]\!])$ vanishing at the origin
(`originEvalMatrix S = 0`) and any coordinate $i \in \sigma$, the degree-$|\kappa|$ Taylor
coefficient of $\det S$ along $X_i$ equals the determinant of the first-order Serre--Tate tangent
matrix:
`MvPowerSeries.coeff (Finsupp.single i (Fintype.card κ)) S.det = (serreTateMatrixJet i S).det`. -/
theorem coeff_single_card_det_eq_det_serreTateMatrixJet {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (i : σ) {S : Matrix κ κ (MvPowerSeries σ R)}
    (hS₀ : originEvalMatrix S = 0) :
    MvPowerSeries.coeff (Finsupp.single i (Fintype.card κ)) S.det =
      (serreTateMatrixJet i S).det := by
  rw [Matrix.det_apply' S, map_sum, Matrix.det_apply' (serreTateMatrixJet i S)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hsignL :
      (((Equiv.Perm.sign π : ℤ) : MvPowerSeries σ R) * ∏ b : κ, S (π b) b) =
        MvPowerSeries.C ((Equiv.Perm.sign π : ℤ) : R) * ∏ b : κ, S (π b) b := by
    congr 1
    rw [MvPowerSeries.c_eq_algebraMap, map_intCast]
  rw [hsignL, MvPowerSeries.coeff_C_mul]
  congr 1
  have hcard : Fintype.card κ = (Finset.univ : Finset κ).card := Finset.card_univ.symm
  rw [hcard, coeff_single_card_prod_of_originEval_eq_zero Finset.univ i (fun b ↦ S (π b) b)]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [serreTateMatrixJet_apply]
  · intro b _
    rw [← originEvalMatrix_apply, hS₀, Matrix.zero_apply]

/-- Applying `serreTateDeriv i` drops the order of vanishing at the origin by at most $1$ and
annihilates the curvature shift at the leading ray degree. -/
private lemma serreTateDeriv_order_drop {σ R : Type*} [CommRing R] (i : σ) (k : ℕ)
    {f : MvPowerSeries σ R} (hvan : ∀ α : σ →₀ ℕ, α.degree < k + 1 → MvPowerSeries.coeff α f = 0) :
    (∀ β : σ →₀ ℕ, β.degree < k → MvPowerSeries.coeff β (serreTateDeriv i f) = 0) ∧
      MvPowerSeries.coeff (Finsupp.single i k) (serreTateDeriv i f) =
        ((k + 1 : ℕ) : R) * MvPowerSeries.coeff (Finsupp.single i (k + 1)) f := by
  refine ⟨fun β hβ ↦ ?_, ?_⟩
  · rw [coeff_serreTateDeriv]
    have h1 : (β + Finsupp.single i 1).degree < k + 1 := by
      rw [map_add Finsupp.degree, Finsupp.degree_single]
      omega
    have h2 : β.degree < k + 1 := by omega
    rw [hvan _ h1, hvan _ h2, zero_mul, zero_mul, add_zero]
  · rw [coeff_serreTateDeriv]
    have hk_lt : (Finsupp.single i k : σ →₀ ℕ).degree < k + 1 := by
      rw [Finsupp.degree_single]
      omega
    rw [hvan _ hk_lt, zero_mul, add_zero, ← Finsupp.single_add, Finsupp.single_eq_same,
      Nat.cast_add, Nat.cast_one, mul_comm]

/-- For any series $f \in R[\![ X_\sigma ]\!]$ vanishing to order $\ge c$ at the origin,
all lower-order curvature shifts in $D^{c e_i}(f)$ vanish and
$\mathrm{ev}_0(D^{c e_i} f) = c!\,\mathrm{coeff}_{c e_i}(f)$. -/
theorem originEval_serreTateMultiDeriv_single_of_vanish_order {σ R : Type*} [CommRing R]
    (i : σ) (c : ℕ) {f : MvPowerSeries σ R}
    (hvan : ∀ α : σ →₀ ℕ, α.degree < c → MvPowerSeries.coeff α f = 0) :
    originEval (serreTateMultiDeriv (Finsupp.single i c) f) =
      (Nat.factorial c : R) * MvPowerSeries.coeff (Finsupp.single i c) f := by
  rw [serreTateMultiDeriv_single]
  induction c generalizing f with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, one_mul,
      Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, originEval_apply]
  | succ k ih =>
    obtain ⟨hvan', hlead⟩ := serreTateDeriv_order_drop i k hvan
    rw [Function.iterate_succ_apply, ih hvan', hlead, ← mul_assoc, ← Nat.cast_mul,
      Nat.mul_comm (Nat.factorial k) (k + 1), ← Nat.factorial_succ]

/-- **Pure-Ray Order-$c$ Serre--Tate Differential Formula on Corank-$c$ Strata**: when
`originEvalMatrix S = 0`, applying the $c$-th pure-ray Serre--Tate operator $D^{c e_i}$ to $\det S$
at the origin yields $(|\kappa|! : R) \cdot \det(\mathrm{serreTateMatrixJet}\,i\,S)$. -/
theorem originEval_serreTateMultiDeriv_single_card_det {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] (i : σ) {S : Matrix κ κ (MvPowerSeries σ R)}
    (hS₀ : originEvalMatrix S = 0) :
    originEval (serreTateMultiDeriv (Finsupp.single i (Fintype.card κ)) S.det) =
      (Nat.factorial (Fintype.card κ) : R) * (serreTateMatrixJet i S).det := by
  rw [originEval_serreTateMultiDeriv_single_of_vanish_order i (Fintype.card κ)
      (fun α hlt ↦ coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt hS₀ hlt),
    coeff_single_card_det_eq_det_serreTateMatrixJet i hS₀]

end OrderCDetTaylorJet

/-! ### Part 4: Squarefree Mixed Serre--Tate Multi-Derivatives & Transverse Determinant Jets -/

section MixedMultiDerivJet

/-- The squarefree multi-index $\alpha_\iota = \sum_{a \in \kappa} e_{\iota(a)} \in
\mathbb{N}^{(\sigma)}$ associated to a coordinate slice $\iota : \kappa \to \sigma$. -/
noncomputable def sliceMultiIndex {σ κ : Type*} [Fintype κ] (ι : κ → σ) : σ →₀ ℕ :=
  ∑ a : κ, Finsupp.single (ι a) 1

theorem sliceMultiIndex_def {σ κ : Type*} [Fintype κ] (ι : κ → σ) :
    sliceMultiIndex ι = ∑ a : κ, Finsupp.single (ι a) 1 := rfl

/-- Total degree of `∑ a ∈ s, Finsupp.single (ι a) 1` equals `s.card`. -/
theorem degree_sum_single_one {σ κ : Type*} (s : Finset κ) (ι : κ → σ) :
    (∑ a ∈ s, Finsupp.single (ι a) 1 : σ →₀ ℕ).degree = s.card := by
  rw [map_sum Finsupp.degree]
  simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one]

/-- Total degree of `sliceMultiIndex ι` equals `Fintype.card κ`. -/
@[scoped simp] theorem degree_sliceMultiIndex {σ κ : Type*} [Fintype κ] (ι : κ → σ) :
    (sliceMultiIndex ι).degree = Fintype.card κ := by
  rw [sliceMultiIndex_def, degree_sum_single_one, Finset.card_univ]

/-- Coefficient extraction along a squarefree multi-index supported away from $d$: if
$\iota : \kappa \to \sigma$ is injective and `∀ a ∈ s, d (ι a) = 0`, then
`coeff d (D^{∑ a ∈ s, e_{ι(a)}} f) = coeff (d + ∑ a ∈ s, e_{ι(a)}) f` with zero factorial or
curvature shift. -/
theorem coeff_serreTateMultiDeriv_sum_single {σ R κ : Type*} [CommRing R]
    {ι : κ → σ} (hι : Function.Injective ι) (s : Finset κ) (f : MvPowerSeries σ R)
    {d : σ →₀ ℕ} (hd : ∀ a ∈ s, d (ι a) = 0) :
    MvPowerSeries.coeff d (serreTateMultiDeriv (∑ a ∈ s, Finsupp.single (ι a) 1) f) =
      MvPowerSeries.coeff (d + ∑ a ∈ s, Finsupp.single (ι a) 1) f := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.sum_empty, serreTateMultiDeriv_zero, add_zero]
  | insert x u hx ih =>
    rw [Finset.sum_insert hx, serreTateMultiDeriv_add, serreTateMultiDeriv_single_one,
      coeff_serreTateDeriv, hd x (Finset.mem_insert_self x u), Nat.cast_zero, zero_add,
      mul_one, mul_zero, add_zero]
    have hd' : ∀ a ∈ u, ((d + Finsupp.single (ι x) 1 : σ →₀ ℕ) (ι a)) = 0 := by
      intro a ha
      have hax : ι a ≠ ι x := fun heq ↦ hx (hι heq ▸ ha)
      rw [Finsupp.add_apply, hd a (Finset.mem_insert_of_mem ha),
        Finsupp.single_eq_of_ne hax, add_zero]
    rw [ih hd', add_assoc]

/-- **Factorial-Free Squarefree Jet Extraction**: for every formal power series
$f \in R[\![ X_\sigma ]\!]$ and every injective slice $\iota : \kappa \to \sigma$,
`originEval (serreTateMultiDeriv (sliceMultiIndex ι) f)` equals
`MvPowerSeries.coeff (sliceMultiIndex ι) f`. -/
theorem originEval_serreTateMultiDeriv_sliceMultiIndex {σ R κ : Type*} [CommRing R] [Fintype κ]
    {ι : κ → σ} (hι : Function.Injective ι) (f : MvPowerSeries σ R) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) f) =
      MvPowerSeries.coeff (sliceMultiIndex ι) f := by
  rw [originEval_apply, ← coeff_zero_eq_constantCoeff_apply, sliceMultiIndex_def,
    coeff_serreTateMultiDeriv_sum_single hι Finset.univ f (fun _ _ ↦ rfl), zero_add]

/-- Every multi-index of total degree $1$ has the form `Finsupp.single j 1` for some coordinate
$j \in \sigma$. -/
private lemma eq_single_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ j : σ, d = Finsupp.single j 1 := by
  classical
  have hd_ne : d ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hd
    exact zero_ne_one hd
  obtain ⟨j, hj⟩ : ∃ j : σ, d j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hd_ne
    ext k
    exact hall k
  have hdj_le : d j ≤ 1 := by
    rw [← hd]
    exact Finsupp.le_degree j d
  have hdj_eq : d j = 1 := by omega
  refine ⟨j, ?_⟩
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [hdj_eq, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hkj]
    by_contra hdk
    have hmem_j : j ∈ d.support := Finsupp.mem_support_iff.mpr hj
    have hmem_k : k ∈ d.support := Finsupp.mem_support_iff.mpr hdk
    have hsub : ({j, k} : Finset σ) ⊆ d.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem_j
      · exact hmem_k
    have hle_sum : ∑ x ∈ ({j, k} : Finset σ), d x ≤ d.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (Ne.symm hkj), hdj_eq, hd] at hle_sum
    omega

private lemma finsupp_sum_apply {α σ : Type*} (s : Finset α) (g : α → σ →₀ ℕ) (j : σ) :
    (∑ a ∈ s, g a) j = ∑ a ∈ s, g a j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rfl
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- Squarefree slice coefficient of a product $\prod_{b \in s} f_b$ when each factor $f_b$ vanishes
at the origin and has off-diagonal tangent vanishing along $\iota$. -/
theorem coeff_slice_prod_of_offDiag_eq_zero {σ R κ : Type*} [CommRing R]
    (ι : κ → σ) (s : Finset κ) (f : κ → MvPowerSeries σ R)
    (hf₀ : ∀ b ∈ s, originEval (f b) = 0)
    (hoff : ∀ a ∈ s, ∀ b ∈ s, b ≠ a →
      MvPowerSeries.coeff (Finsupp.single (ι a) 1) (f b) = 0) :
    MvPowerSeries.coeff (∑ a ∈ s, Finsupp.single (ι a) 1) (∏ b ∈ s, f b) =
      ∏ b ∈ s, MvPowerSeries.coeff (Finsupp.single (ι b) 1) (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert x u hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, Finset.prod_insert hx,
      MvPowerSeries.coeff_mul]
    let β : σ →₀ ℕ := ∑ a ∈ u, Finsupp.single (ι a) 1
    let p₀ : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single (ι x) 1, β)
    have hp₀ : p₀ ∈ Finset.antidiagonal (Finsupp.single (ι x) 1 + β) := by
      rw [Finset.mem_antidiagonal]
    rw [Finset.sum_eq_single p₀]
    · change MvPowerSeries.coeff (Finsupp.single (ι x) 1) (f x) *
          MvPowerSeries.coeff β (∏ b ∈ u, f b) = _
      rw [ih (fun b hb ↦ hf₀ b (Finset.mem_insert_of_mem hb))
        (fun a ha b hb hba ↦
          hoff a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hba)]
    · intro p hp hp_ne
      have hp_eq : p.1 + p.2 = Finsupp.single (ι x) 1 + β := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_zero_eq_constantCoeff_apply, ← originEval_apply,
          hf₀ x (Finset.mem_insert_self x u), zero_mul]
      · by_cases hdeg1 : p.1.degree = 1
        · obtain ⟨j, hj⟩ := eq_single_of_degree_eq_one hdeg1
          have hpos : 0 < ((Finsupp.single (ι x) 1 + β : σ →₀ ℕ) j) := by
            rw [← hp_eq, hj, Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          have hsum_ins :
              Finsupp.single (ι x) 1 + β = ∑ a ∈ insert x u, Finsupp.single (ι a) 1 :=
            (Finset.sum_insert hx).symm
          rw [hsum_ins, finsupp_sum_apply] at hpos
          obtain ⟨a, ha_mem, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
          have hja : j = ι a := by
            by_contra hne_j
            exact ha_pos (Finsupp.single_eq_of_ne hne_j)
          subst hja
          by_cases hax : a = x
          · subst hax
            have hp2_eq : p.2 = β := add_left_cancel (hj ▸ hp_eq)
            exact absurd (Prod.ext hj hp2_eq) hp_ne
          · have hfx0 : MvPowerSeries.coeff (Finsupp.single (ι a) 1) (f x) = 0 :=
              hoff a ha_mem x (Finset.mem_insert_self x u) (Ne.symm hax)
            rw [hj, hfx0, zero_mul]
        · have hp1_pos : 0 < p.1.degree :=
            Nat.pos_of_ne_zero fun hz ↦ hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
          have hdeg_sum : p.1.degree + p.2.degree = 1 + u.card := by
            rw [← map_add Finsupp.degree, hp_eq, map_add Finsupp.degree, Finsupp.degree_single,
              degree_sum_single_one]
          have hp2_lt : p.2.degree < u.card := by omega
          have hc2 : MvPowerSeries.coeff p.2 (∏ b ∈ u, f b) = 0 :=
            coeff_prod_eq_zero_of_originEval_eq_zero_of_degree_lt u f
              (fun b hb ↦ hf₀ b (Finset.mem_insert_of_mem hb)) hp2_lt
          rw [hc2, mul_zero]
    · intro hnot
      exact absurd hp₀ hnot

/-- **Mixed Order-$c$ Serre--Tate Jet Determinant for Column-Sliced Deformations**: for any
$c \times c$ formal matrix $S \in M_\kappa(R[\![ X_\sigma ]\!])$ with
`originEvalMatrix S = 0`, any injective slice $\iota : \kappa \to \sigma$, and column-separated
first-order jets (`∀ a b r, r ≠ b → originEval (serreTateDeriv (ι r) (S a b)) = 0`, e.g.,
$S_{a, b}(X) = L_{a, b} X_{\iota(b)} + O(X^2)$), the mixed multi-derivative
`originEval (serreTateMultiDeriv (sliceMultiIndex ι) S.det)` equals the determinant of the sliced
tangent matrix `(a, b) ↦ originEval (serreTateDeriv (ι b) (S a b))`. -/
theorem originEval_serreTateMultiDeriv_det_of_col_sliced {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} (hι : Function.Injective ι)
    {S : Matrix κ κ (MvPowerSeries σ R)} (hS₀ : originEvalMatrix S = 0)
    (hcol : ∀ a b r : κ, r ≠ b → originEval (serreTateDeriv (ι r) (S a b)) = 0) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) S.det) =
      (Matrix.of fun a b ↦ originEval (serreTateDeriv (ι b) (S a b))).det := by
  rw [originEval_serreTateMultiDeriv_sliceMultiIndex hι, sliceMultiIndex_def,
    Matrix.det_apply' S, map_sum, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hsignL :
      (((Equiv.Perm.sign π : ℤ) : MvPowerSeries σ R) * ∏ b : κ, S (π b) b) =
        MvPowerSeries.C ((Equiv.Perm.sign π : ℤ) : R) * ∏ b : κ, S (π b) b := by
    congr 1
    rw [MvPowerSeries.c_eq_algebraMap, map_intCast]
  rw [hsignL, MvPowerSeries.coeff_C_mul]
  congr 1
  rw [coeff_slice_prod_of_offDiag_eq_zero ι Finset.univ (fun b ↦ S (π b) b)]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Matrix.of_apply, originEval_serreTateDeriv]
  · intro b _
    rw [← originEvalMatrix_apply, hS₀, Matrix.zero_apply]
  · intro r _ b _ hbr
    rw [← originEval_serreTateDeriv]
    exact hcol (π b) b r hbr.symm

/-- **Mixed Order-$c$ Serre--Tate Jet Determinant for Row-Sliced Deformations**: if each row $a$ of
$S$ varies along $X_{\iota(a)}$ at first order (`∀ a b r, r ≠ a → originEval (serreTateDeriv (ι r)
(S a b)) = 0`), then `originEval (serreTateMultiDeriv (sliceMultiIndex ι) S.det)` equals the
determinant of `(a, b) ↦ originEval (serreTateDeriv (ι a) (S a b))`. -/
theorem originEval_serreTateMultiDeriv_det_of_row_sliced {σ R κ : Type*} [CommRing R]
    [Fintype κ] [DecidableEq κ] {ι : κ → σ} (hι : Function.Injective ι)
    {S : Matrix κ κ (MvPowerSeries σ R)} (hS₀ : originEvalMatrix S = 0)
    (hrow : ∀ a b r : κ, r ≠ a → originEval (serreTateDeriv (ι r) (S a b)) = 0) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) S.det) =
      (Matrix.of fun a b ↦ originEval (serreTateDeriv (ι a) (S a b))).det := by
  have hST₀ : originEvalMatrix Sᵀ = 0 := by
    ext b a
    change originEvalMatrix S a b = 0
    rw [hS₀, Matrix.zero_apply]
  rw [← Matrix.det_transpose S, originEval_serreTateMultiDeriv_det_of_col_sliced hι hST₀
    (fun b a r hra ↦ hrow a b r hra),
    ← Matrix.det_transpose (Matrix.of fun a b ↦ originEval (serreTateDeriv (ι a) (S a b)))]
  rfl

/-- **Mixed Order-$c$ Serre--Tate Jet Determinant on Upper-Triangular Diagonal Strata**:
for any $c$-tuple $h : \mathrm{Fin}\,c \to R[\![ X_\sigma ]\!]$ vanishing at $X = 0$
whose Jacobian matrix `serreTateJacobianMatrix ι h` is upper-triangular (`b < a → J_{a,b} = 0`)
along an injective slice $\iota : \mathrm{Fin}\,c \to \sigma$, the mixed multi-derivative of
$\det(\mathrm{Matrix.diagonal}\,h)$ equals `serreTateJacobianDet ι h`. -/
theorem originEval_serreTateMultiDeriv_det_diagonal_upperTriangular {σ R : Type*} [CommRing R]
    {c : ℕ} {ι : Fin c → σ} (hι : Function.Injective ι)
    {h : Fin c → MvPowerSeries σ R} (hh₀ : ∀ a : Fin c, originEval (h a) = 0)
    (htri : ∀ a b : Fin c, b < a → serreTateJacobianMatrix ι h a b = 0) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) (Matrix.diagonal h).det) =
      serreTateJacobianDet ι h := by
  classical
  rw [originEval_serreTateMultiDeriv_sliceMultiIndex hι, Matrix.det_diagonal,
    serreTateJacobianDet_def, Matrix.det_of_isUpperTriangular htri, sliceMultiIndex_def]
  change MvPowerSeries.coeff (∑ a : Fin c, Finsupp.single (ι a) 1) (∏ i : Fin c, h i) =
    ∏ a : Fin c, originEval (serreTateDeriv (ι a) (h a))
  induction c with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      add_comm (∑ a : Fin n, Finsupp.single (ι a.castSucc) 1) (Finsupp.single (ι (Fin.last n)) 1),
      mul_comm (∏ i : Fin n, h i.castSucc) (h (Fin.last n)),
      mul_comm (∏ i : Fin n, originEval (serreTateDeriv (ι i.castSucc) (h i.castSucc))),
      MvPowerSeries.coeff_mul]
    let β : σ →₀ ℕ := ∑ a : Fin n, Finsupp.single (ι a.castSucc) 1
    let p₀ : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single (ι (Fin.last n)) 1, β)
    have hp₀ : p₀ ∈ Finset.antidiagonal (Finsupp.single (ι (Fin.last n)) 1 + β) := by
      rw [Finset.mem_antidiagonal]
    rw [Finset.sum_eq_single p₀]
    · change MvPowerSeries.coeff (Finsupp.single (ι (Fin.last n)) 1) (h (Fin.last n)) *
          MvPowerSeries.coeff β (∏ i : Fin n, h i.castSucc) = _
      rw [← originEval_serreTateDeriv]
      exact congrArg (originEval (serreTateDeriv (ι (Fin.last n)) (h (Fin.last n))) * ·)
        (ih (hι.comp (Fin.castSucc_injective n)) (fun a ↦ hh₀ a.castSucc)
          (fun a b hba ↦ htri a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hba)))
    · intro p hp hp_ne
      have hp_eq : p.1 + p.2 = Finsupp.single (ι (Fin.last n)) 1 + β :=
        Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_zero_eq_constantCoeff_apply, ← originEval_apply, hh₀ (Fin.last n), zero_mul]
      · by_cases hdeg1 : p.1.degree = 1
        · obtain ⟨j, hj⟩ := eq_single_of_degree_eq_one hdeg1
          have hpos : 0 < ((Finsupp.single (ι (Fin.last n)) 1 + β : σ →₀ ℕ) j) := by
            rw [← hp_eq, hj, Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          have hsum_eq :
              Finsupp.single (ι (Fin.last n)) 1 + β =
                ∑ a : Fin (n + 1), Finsupp.single (ι a) 1 := by
            rw [Fin.sum_univ_castSucc, add_comm]
          rw [hsum_eq, finsupp_sum_apply] at hpos
          obtain ⟨a, _, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
          have hja : j = ι a := by
            by_contra hne_j
            exact ha_pos (Finsupp.single_eq_of_ne hne_j)
          subst hja
          by_cases halast : a = Fin.last n
          · subst halast
            have hp2_eq : p.2 = β := add_left_cancel (hj ▸ hp_eq)
            exact absurd (Prod.ext hj hp2_eq) hp_ne
          · have halt : a < Fin.last n := lt_of_le_of_ne (Fin.le_last a) halast
            have htri0 := htri (Fin.last n) a halt
            rw [serreTateJacobianMatrix_eq_coeff] at htri0
            rw [hj, htri0, zero_mul]
        · have hp1_pos : 0 < p.1.degree :=
            Nat.pos_of_ne_zero fun hz ↦ hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
          have hdeg_sum : p.1.degree + p.2.degree = 1 + n := by
            rw [← map_add Finsupp.degree, hp_eq, map_add Finsupp.degree, Finsupp.degree_single,
              degree_sum_single_one, Finset.card_univ, Fintype.card_fin]
          have hp2_lt : p.2.degree < (Finset.univ : Finset (Fin n)).card := by
            rw [Finset.card_univ, Fintype.card_fin]
            omega
          have hc2 : MvPowerSeries.coeff p.2 (∏ i : Fin n, h i.castSucc) = 0 :=
            coeff_prod_eq_zero_of_originEval_eq_zero_of_degree_lt Finset.univ
              (fun i : Fin n ↦ h i.castSucc) (fun i _ ↦ hh₀ i.castSucc) hp2_lt
          rw [hc2, mul_zero]
    · intro hnot
      exact absurd hp₀ hnot

end MixedMultiDerivJet

/-! ### Part 5: Unconditional Unitary Signature-$(2, 1)$ and $(2, 2)$ Transverse Jet Witnesses -/

section TransverseJetWitnesses

/-- Coordinate slice $\iota_{2,1} : \mathrm{Fin}\,2 \to \mathrm{UnitarySerreTateIdx}\,2\,1$
mapping $a \mapsto (a, 0)$. -/
def sig21CoordSlice (a : Fin 2) : UnitarySerreTateIdx 2 1 := (a, 0)

/-- Non-diagonal (lower-triangular) $2$-tuple of formal torus equations on Picard signature $(2, 1)$
over $\mathbb{Z}/p\mathbb{Z}$: $h_0 = q_{0,0} - 1$, $h_1 = q_{0,0} q_{1,0} - 1$. -/
noncomputable def sig21TriangularJetTuple (p : ℕ) :
    Fin 2 → MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)
  | 0 => unitaryTorusParam 2 1 0 0 - 1
  | 1 => unitaryTorusParam 2 1 0 0 * unitaryTorusParam 2 1 1 0 - 1

/-- Unconditional producer 1 for `IsTransverseSerreTateJet`: on Picard signature-$(2, 1)$
coordinates over $\mathbb{Z}/p\mathbb{Z}$, `sig21TriangularJetTuple p` has Jacobian matrix
$\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, unit Jacobian determinant $= 1$, and satisfies
`IsTransverseSerreTateJet` with augmentation-square separation. -/
theorem sig21TriangularJetTuple_transverse (p : ℕ) [Fact p.Prime] :
    IsTransverseSerreTateJet sig21CoordSlice (sig21TriangularJetTuple p) ∧
      serreTateJacobianDet sig21CoordSlice (sig21TriangularJetTuple p) = 1 ∧
      serreTateJacobianMatrix sig21CoordSlice (sig21TriangularJetTuple p) 1 0 = 1 ∧
      (∀ c : Fin 2 → ZMod p,
        ∑ a : Fin 2, c a • sig21TriangularJetTuple p a ∈
          serreTateAugIdeal (UnitarySerreTateIdx 2 1) (ZMod p) ^ 2 ↔ c = 0) := by
  have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
  have hh₀ : ∀ a : Fin 2, originEval (sig21TriangularJetTuple p a) = 0 := by
    intro a
    fin_cases a
    · simp [sig21TriangularJetTuple, unitaryTorusParam_def]
    · simp [sig21TriangularJetTuple, unitaryTorusParam_def]
  have hJ00 : serreTateJacobianMatrix sig21CoordSlice (sig21TriangularJetTuple p) 0 0 = 1 := by
    simp [serreTateJacobianMatrix_apply, sig21CoordSlice, sig21TriangularJetTuple,
      unitaryTorusParam_def, serreTateDeriv_sub]
  have hJ01 : serreTateJacobianMatrix sig21CoordSlice (sig21TriangularJetTuple p) 0 1 = 0 := by
    rw [serreTateJacobianMatrix_apply]
    change originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
      (serreTateTorusParam ((0 : Fin 2), (0 : Fin 1)) - 1)) = 0
    rw [serreTateDeriv_sub, serreTateDeriv_torusParam_of_ne hne.symm, serreTateDeriv_one,
      sub_zero, map_zero]
  have hJ10 : serreTateJacobianMatrix sig21CoordSlice (sig21TriangularJetTuple p) 1 0 = 1 := by
    rw [serreTateJacobianMatrix_apply]
    change originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
      (serreTateTorusParam ((0 : Fin 2), (0 : Fin 1)) *
        serreTateTorusParam ((1 : Fin 2), (0 : Fin 1)) - 1)) = 1
    rw [serreTateDeriv_sub, serreTateDeriv_one, sub_zero, serreTateDeriv_mul,
      serreTateDeriv_torusParam_self, serreTateDeriv_torusParam_of_ne hne, mul_zero, add_zero,
      map_mul, originEval_torusParam, originEval_torusParam, mul_one]
  have hJ11 : serreTateJacobianMatrix sig21CoordSlice (sig21TriangularJetTuple p) 1 1 = 1 := by
    rw [serreTateJacobianMatrix_apply]
    change originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
      (serreTateTorusParam ((0 : Fin 2), (0 : Fin 1)) *
        serreTateTorusParam ((1 : Fin 2), (0 : Fin 1)) - 1)) = 1
    rw [serreTateDeriv_sub, serreTateDeriv_one, sub_zero, serreTateDeriv_mul,
      serreTateDeriv_torusParam_of_ne hne.symm, serreTateDeriv_torusParam_self, zero_mul,
      zero_add, map_mul, originEval_torusParam, originEval_torusParam, mul_one]
  have hdet : serreTateJacobianDet sig21CoordSlice (sig21TriangularJetTuple p) = 1 := by
    rw [serreTateJacobianDet_def, Matrix.det_fin_two, hJ00, hJ01, hJ10, hJ11]
    ring
  have htr : IsTransverseSerreTateJet sig21CoordSlice (sig21TriangularJetTuple p) := by
    refine ⟨hh₀, ?_⟩
    rw [hdet]
    exact isUnit_one
  exact ⟨htr, hdet, hJ10, sum_smul_mem_serreTateAugIdeal_sq_iff_eq_zero htr⟩

/-- Diagonal slice $\iota_{2,2} : \mathrm{Fin}\,2 \to \mathrm{UnitarySerreTateIdx}\,2\,2$
mapping $a \mapsto (a, a)$. -/
def sig22DiagSlice (a : Fin 2) : UnitarySerreTateIdx 2 2 := (a, a)

/-- Corank-$2$ unitary signature-$(2, 2)$ matrix family
$S(X) = \begin{pmatrix} X_{(0,0)} & X_{(1,1)} \\ 0 & X_{(1,1)} \end{pmatrix}$ over
$\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def sig22CorankTwoMatrix (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (UnitarySerreTateIdx 2 2) (ZMod p)) :=
  Matrix.of ![![MvPowerSeries.X (0, 0), MvPowerSeries.X (1, 1)],
              ![0, MvPowerSeries.X (1, 1)]]

/-- Unconditional producer 2 for `IsTransverseSerreTateJet` and order-$2$ jet witness: on
signature-$(2, 2)$ unitary coordinates over $\mathbb{Z}/p\mathbb{Z}$, the diagonal entries of
`sig22CorankTwoMatrix p` satisfy `IsTransverseSerreTateJet`, every degree-$< 2$ coefficient of
`S.det` vanishes, and the mixed order-$2$ Serre--Tate jet equals $1$. -/
theorem sig22CorankTwoMatrix_transverse (p : ℕ) [Fact p.Prime] :
    IsTransverseSerreTateJet sig22DiagSlice (fun a ↦ sig22CorankTwoMatrix p a a) ∧
      (∀ α : UnitarySerreTateIdx 2 2 →₀ ℕ, α.degree < 2 →
        MvPowerSeries.coeff α (sig22CorankTwoMatrix p).det = 0) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22CorankTwoMatrix p).det) = 1 := by
  have hι : Function.Injective sig22DiagSlice := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hdiag :
      (fun a : Fin 2 ↦ sig22CorankTwoMatrix p a a) =
        (fun a : Fin 2 ↦ MvPowerSeries.X (sig22DiagSlice a)) := by
    ext a
    fin_cases a
    · rfl
    · rfl
  have htr : IsTransverseSerreTateJet sig22DiagSlice (fun a ↦ sig22CorankTwoMatrix p a a) := by
    rw [hdiag]
    refine ⟨fun a ↦ originEval_X (sig22DiagSlice a), ?_⟩
    rw [serreTateJacobianDet_X hι]
    exact isUnit_one
  have hS₀ : originEvalMatrix (sig22CorankTwoMatrix p) = 0 := by
    ext a b
    fin_cases a
    · fin_cases b
      · simp [sig22CorankTwoMatrix]
      · simp [sig22CorankTwoMatrix]
    · fin_cases b
      · simp [sig22CorankTwoMatrix]
      · simp [sig22CorankTwoMatrix]
  have hvan : ∀ α : UnitarySerreTateIdx 2 2 →₀ ℕ, α.degree < 2 →
      MvPowerSeries.coeff α (sig22CorankTwoMatrix p).det = 0 := by
    intro α hlt
    exact coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt hS₀
      (by simpa [Fintype.card_fin] using hlt)
  have hcol : ∀ a b r : Fin 2, r ≠ b →
      originEval (serreTateDeriv (sig22DiagSlice r) (sig22CorankTwoMatrix p a b)) = 0 := by
    intro a b r hrb
    fin_cases a
    · fin_cases b
      · have hne_idx : sig22DiagSlice 0 ≠ sig22DiagSlice r := fun heq ↦ hrb (hι heq).symm
        change originEval (serreTateDeriv (sig22DiagSlice r)
          (MvPowerSeries.X (sig22DiagSlice 0))) = 0
        rw [serreTateDeriv_X_of_ne hne_idx, map_zero]
      · have hne_idx : sig22DiagSlice 1 ≠ sig22DiagSlice r := fun heq ↦ hrb (hι heq).symm
        change originEval (serreTateDeriv (sig22DiagSlice r)
          (MvPowerSeries.X (sig22DiagSlice 1))) = 0
        rw [serreTateDeriv_X_of_ne hne_idx, map_zero]
    · fin_cases b
      · change originEval (serreTateDeriv (sig22DiagSlice r) 0) = 0
        rw [serreTateDeriv_zero, map_zero]
      · have hne_idx : sig22DiagSlice 1 ≠ sig22DiagSlice r := fun heq ↦ hrb (hι heq).symm
        change originEval (serreTateDeriv (sig22DiagSlice r)
          (MvPowerSeries.X (sig22DiagSlice 1))) = 0
        rw [serreTateDeriv_X_of_ne hne_idx, map_zero]
  have hmix :
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22CorankTwoMatrix p).det) = 1 := by
    rw [originEval_serreTateMultiDeriv_det_of_col_sliced hι hS₀ hcol, Matrix.det_fin_two]
    simp only [Matrix.of_apply, sig22DiagSlice, sig22CorankTwoMatrix]
    change originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 2))
        (MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2)))) *
      originEval (serreTateDeriv ((1 : Fin 2), (1 : Fin 2))
        (MvPowerSeries.X ((1 : Fin 2), (1 : Fin 2)))) -
      originEval (serreTateDeriv ((1 : Fin 2), (1 : Fin 2))
        (MvPowerSeries.X ((1 : Fin 2), (1 : Fin 2)))) *
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 2)) 0) = 1
    rw [serreTateDeriv_X_self, serreTateDeriv_X_self, serreTateDeriv_zero,
      originEval_torusParam, originEval_torusParam, map_zero]
    ring
  exact ⟨htr, hvan, hmix⟩

end TransverseJetWitnesses

end NumberTheory.UnitaryShimura.HasseJetTransversality
