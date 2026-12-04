module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Nonlocal Dispersal Operators, Essential Spectra, Regularity, and Simple-Eigenpair Perturbation

This module develops the spectral, variational, regularity, and perturbation theory of nonlocal
dispersal operators $\mathcal{B} u(x) = a(x) u(x) - \int_X J(x, y) u(y) \, d\mu(y)$ on an
arbitrary measure space $(X, \mu)$, together with abstract simple-eigenpair Fredholm solvability
and Hadamard / Hellmann–Feynman derivative theory on real Hilbert spaces.

## Main declarations

* `TauCeti.PDE.IsStrictDiagNonlocalKernel`, `TauCeti.PDE.nonlocalIntegralOp`,
  `TauCeti.PDE.nonlocalDispersalOp`,
  `TauCeti.PDE.integral_mul_nonlocalDispersalOp_eq_dirichletForm`: strictly positive-diagonal
  symmetric nonnegative kernels, pointwise nonlocal integral and dispersal operators, linearity,
  monotonicity, $L^2$ symmetry via Fubini, Neumann constant annihilation, and the bridge to
  `TauCeti.PDE.nonlocalDirichletForm`.
* `TauCeti.PDE.mulFunCLM`, `TauCeti.PDE.nonlocalDispersalCLM`,
  `TauCeti.PDE.spectrum_mulFunCLM_subset_Icc`,
  `TauCeti.PDE.essentialSpectrum_mulFunCLM_subset_Icc`,
  `TauCeti.PDE.isSelfAdjoint_nonlocalDispersalCLM`,
  `TauCeti.PDE.isCompactOperator_hilbertSchmidtIntegralCLM`,
  `TauCeti.PDE.essentialSpectrum_nonlocalDispersalCLM_eq`: bounded $L^2(\mu)$ multiplication and
  nonlocal dispersal operators built from `MeasureTheory.hilbertSchmidtIntegralCLM`, spectral
  enclosure for essentially bounded potentials, self-adjointness, unconditional compactness of
  Hilbert–Schmidt integral operators, and Weyl essential-spectrum stability.
* `TauCeti.PDE.IsNonlocalEigenpair`, `TauCeti.PDE.IsNonlocalEigenpairOn`,
  `TauCeti.PDE.continuousOn_of_nonlocalEigenpair`, `TauCeti.PDE.contDiffOn_of_nonlocalEigenpair`,
  `TauCeti.PDE.nonlocalQuadraticForm`, `TauCeti.PDE.nonlocalRayleighQuotient`,
  `TauCeti.PDE.nonlocalQuadraticForm_abs_le`, `TauCeti.PDE.nonlocalQuadraticForm_eq_eigenvalue`,
  `TauCeti.PDE.nonlocalQuadraticForm_eq_eigenvalue_on`,
  `TauCeti.PDE.nonlocalRayleighQuotient_eq_eigenvalue_on`, `TauCeti.PDE.SatisfiesLCWDivergence`,
  `TauCeti.PDE.satisfiesLCWDivergence_const_self`: global and domain-scoped normalized nonlocal
  eigenpairs, continuity and $C^k$ regularity bootstrap outside the essential spectrum, Rayleigh
  quadratic form and quotient with modulus contraction, and the extended-real Li–Coville–Wang
  (LCW) integral divergence criterion.
* `TauCeti.PDE.IsSimpleEigenpair`, `TauCeti.PDE.mem_range_sub_iff_inner_eq_zero`,
  `TauCeti.PDE.existsUnique_solve_sub_and_inner_eq_zero`,
  `TauCeti.PDE.exists_ne_solve_sub_of_solve`, `TauCeti.PDE.simpleEigenpairLinearization`,
  `TauCeti.PDE.simpleEigenpairLinearizationEquiv`, `TauCeti.PDE.hasDerivAt_eigenvalue_eq_inner`,
  `TauCeti.PDE.sub_apply_deriv_eigenfun`: abstract real Hilbert-space simple-eigenpair Fredholm
  alternative, unique orthogonal solution vs non-uniqueness without orthogonality, linearization
  invertibility, and Hadamard / Hellmann–Feynman derivative identities.
* `TauCeti.PDE.exists_witness_fin2_nonlocalDispersal`,
  `TauCeti.PDE.exists_witness_euclideanFin2_simpleEigenpair`,
  `TauCeti.PDE.not_isNonlocalEigenpair_zero`, `TauCeti.PDE.not_isNonlocalEigenpairOn_zero`,
  `TauCeti.PDE.satisfiesLCWDivergence_count_fin2_const`,
  `TauCeti.PDE.not_satisfiesLCWDivergence_const_add_one`,
  `TauCeti.PDE.not_isSimpleEigenpair_id_fin2`: concrete non-vacuity and negative sharpness
  witnesses on `Fin 2` with counting measure and `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-! ### Nonlocal kernels and pointwise dispersal operators -/

section NonlocalOperators

variable {X : Type*}

/-- A kernel $J : X \to X \to \mathbb{R}$ is a strictly positive-diagonal symmetric nonnegative
nonlocal kernel if it is symmetric, nonnegative everywhere, and satisfies $J(x, x) > 0$ for all
$x \in X$. -/
def IsStrictDiagNonlocalKernel (J : X → X → ℝ) : Prop :=
  IsSymmetricNonnegKernel J ∧ ∀ x, 0 < J x x

/-- Unfolding equality for `IsStrictDiagNonlocalKernel`. -/
theorem isStrictDiagNonlocalKernel_def (J : X → X → ℝ) :
    IsStrictDiagNonlocalKernel J = (IsSymmetricNonnegKernel J ∧ ∀ x, 0 < J x x) := rfl

/-- Characterization of `IsStrictDiagNonlocalKernel`. -/
@[grind =]
theorem isStrictDiagNonlocalKernel_iff {J : X → X → ℝ} :
    IsStrictDiagNonlocalKernel J ↔ IsSymmetricNonnegKernel J ∧ ∀ x, 0 < J x x := Iff.rfl

/-- Every strictly positive-diagonal nonlocal kernel is a symmetric nonnegative kernel. -/
theorem IsStrictDiagNonlocalKernel.isSymmetricNonnegKernel {J : X → X → ℝ}
    (hJ : IsStrictDiagNonlocalKernel J) : IsSymmetricNonnegKernel J := hJ.1

/-- Symmetry of a strictly positive-diagonal nonlocal kernel. -/
theorem IsStrictDiagNonlocalKernel.symm {J : X → X → ℝ}
    (hJ : IsStrictDiagNonlocalKernel J) (x y : X) : J x y = J y x := hJ.1.symm x y

/-- Nonnegativity of a strictly positive-diagonal nonlocal kernel. -/
theorem IsStrictDiagNonlocalKernel.nonneg {J : X → X → ℝ}
    (hJ : IsStrictDiagNonlocalKernel J) (x y : X) : 0 ≤ J x y := hJ.1.nonneg x y

/-- Strict positivity of a strictly positive-diagonal nonlocal kernel on the diagonal. -/
theorem IsStrictDiagNonlocalKernel.diag_pos {J : X → X → ℝ}
    (hJ : IsStrictDiagNonlocalKernel J) (x : X) : 0 < J x x := hJ.2 x

/-- Any positive constant kernel satisfies `IsStrictDiagNonlocalKernel`. -/
theorem isStrictDiagNonlocalKernel_const (X : Type*) {c : ℝ} (hc : 0 < c) :
    IsStrictDiagNonlocalKernel (fun _ _ : X ↦ c) :=
  ⟨isSymmetricNonnegKernel_const X hc.le, fun _ ↦ hc⟩

/-- The zero kernel fails `IsStrictDiagNonlocalKernel` on any nonempty space. -/
theorem not_isStrictDiagNonlocalKernel_zero [Nonempty X] :
    ¬ IsStrictDiagNonlocalKernel (0 : X → X → ℝ) := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty X›; exact (lt_irrefl (0 : ℝ)) (h.diag_pos x)

section PointwiseOps

variable [MeasurableSpace X]

/-- Pointwise nonlocal integral operator $(\mathcal{J}_\mu u)(x) = \int_X J(x, y) u(y)\,d\mu(y)$
on a measure space $(X, \mu)$. -/
def nonlocalIntegralOp (μ : Measure X) (J : X → X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, J x y * u y ∂μ

/-- Unfolding equality for `nonlocalIntegralOp`. -/
theorem nonlocalIntegralOp_def (μ : Measure X) (J : X → X → ℝ) (u : X → ℝ) (x : X) :
    nonlocalIntegralOp μ J u x = ∫ y, J x y * u y ∂μ := rfl

/-- The pointwise nonlocal integral operator vanishes on the zero function. -/
@[simp, grind =]
theorem nonlocalIntegralOp_zero (μ : Measure X) (J : X → X → ℝ) (x : X) :
    nonlocalIntegralOp μ J 0 x = 0 := by simp [nonlocalIntegralOp_def]

/-- Additivity of the pointwise nonlocal integral operator. -/
theorem nonlocalIntegralOp_add {μ : Measure X} {J : X → X → ℝ} {u v : X → ℝ} {x : X}
    (hu : Integrable (fun y ↦ J x y * u y) μ) (hv : Integrable (fun y ↦ J x y * v y) μ) :
    nonlocalIntegralOp μ J (u + v) x =
      nonlocalIntegralOp μ J u x + nonlocalIntegralOp μ J v x := by
  simp only [nonlocalIntegralOp_def, Pi.add_apply, mul_add]; exact integral_add hu hv

/-- Scalar homogeneity of the pointwise nonlocal integral operator. -/
theorem nonlocalIntegralOp_smul (μ : Measure X) (J : X → X → ℝ) (c : ℝ) (u : X → ℝ) (x : X) :
    nonlocalIntegralOp μ J (c • u) x = c * nonlocalIntegralOp μ J u x := by
  simp only [nonlocalIntegralOp_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Monotonicity of the pointwise nonlocal integral operator for a nonnegative kernel $J$. -/
theorem nonlocalIntegralOp_mono {μ : Measure X} {J : X → X → ℝ} {u v : X → ℝ} {x : X}
    (hJ : ∀ y, 0 ≤ J x y) (huv : ∀ y, u y ≤ v y)
    (hu : Integrable (fun y ↦ J x y * u y) μ) (hv : Integrable (fun y ↦ J x y * v y) μ) :
    nonlocalIntegralOp μ J u x ≤ nonlocalIntegralOp μ J v x :=
  integral_mono hu hv fun y ↦ mul_le_mul_of_nonneg_left (huv y) (hJ y)

/-- $L^2(\mu)$ symmetry of the nonlocal integral operator for a symmetric kernel $J$ via Fubini. -/
theorem integral_mul_nonlocalIntegralOp_comm {μ : Measure X} [SFinite μ]
    {J : X → X → ℝ} {u v : X → ℝ} (hJ : ∀ x y, J x y = J y x)
    (h_prod : Integrable (Function.uncurry fun x y ↦ u x * (J x y * v y)) (μ.prod μ)) :
    ∫ x, u x * nonlocalIntegralOp μ J v x ∂μ =
      ∫ x, nonlocalIntegralOp μ J u x * v x ∂μ := by
  have h1 : ∀ x, u x * nonlocalIntegralOp μ J v x = ∫ y, u x * (J x y * v y) ∂μ := fun x ↦ by
    rw [nonlocalIntegralOp_def, ← integral_const_mul]
  have h2 : ∀ y, nonlocalIntegralOp μ J u y * v y = ∫ x, u x * (J x y * v y) ∂μ := fun y ↦ by
    rw [nonlocalIntegralOp_def, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hJ y x]; ring)
  simp_rw [h1, h2]; exact integral_integral_swap h_prod

/-- Pointwise nonlocal dispersal operator
$(\mathcal{B} u)(x) = a(x) u(x) - \int_X J(x, y) u(y)\,d\mu(y)$ on $(X, \mu)$. -/
def nonlocalDispersalOp (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  a x * u x - nonlocalIntegralOp μ J u x

/-- Unfolding equality for `nonlocalDispersalOp`. -/
theorem nonlocalDispersalOp_def (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) (u : X → ℝ) (x : X) :
    nonlocalDispersalOp μ a J u x = a x * u x - nonlocalIntegralOp μ J u x := rfl

/-- The pointwise nonlocal dispersal operator vanishes on the zero function. -/
@[simp, grind =]
theorem nonlocalDispersalOp_zero (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ)
    (x : X) : nonlocalDispersalOp μ a J 0 x = 0 := by simp [nonlocalDispersalOp_def]

/-- Additivity of the pointwise nonlocal dispersal operator. -/
theorem nonlocalDispersalOp_add {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ} {u v : X → ℝ} {x : X}
    (hu : Integrable (fun y ↦ J x y * u y) μ) (hv : Integrable (fun y ↦ J x y * v y) μ) :
    nonlocalDispersalOp μ a J (u + v) x =
      nonlocalDispersalOp μ a J u x + nonlocalDispersalOp μ a J v x := by
  simp only [nonlocalDispersalOp_def, Pi.add_apply, nonlocalIntegralOp_add hu hv]; ring

/-- Scalar homogeneity of the pointwise nonlocal dispersal operator. -/
theorem nonlocalDispersalOp_smul (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ)
    (c : ℝ) (u : X → ℝ) (x : X) :
    nonlocalDispersalOp μ a J (c • u) x = c * nonlocalDispersalOp μ a J u x := by
  simp only [nonlocalDispersalOp_def, Pi.smul_apply, smul_eq_mul, nonlocalIntegralOp_smul]; ring

/-- $L^2(\mu)$ symmetry of the nonlocal dispersal operator for a symmetric kernel $J$. -/
theorem integral_mul_nonlocalDispersalOp_comm {μ : Measure X} [SFinite μ]
    {a : X → ℝ} {J : X → X → ℝ} {u v : X → ℝ} (hJ : ∀ x y, J x y = J y x)
    (ha : Integrable (fun x ↦ a x * u x * v x) μ)
    (h_prod : Integrable (Function.uncurry fun x y ↦ u x * (J x y * v y)) (μ.prod μ)) :
    ∫ x, u x * nonlocalDispersalOp μ a J v x ∂μ =
      ∫ x, nonlocalDispersalOp μ a J u x * v x ∂μ := by
  have hJu : Integrable (fun x ↦ u x * nonlocalIntegralOp μ J v x) μ := by
    have heq : (fun x ↦ u x * nonlocalIntegralOp μ J v x) =
        fun x ↦ ∫ y, u x * (J x y * v y) ∂μ := funext fun x ↦ by
      rw [nonlocalIntegralOp_def, ← integral_const_mul]
    exact heq ▸ h_prod.integral_prod_left
  have hJv : Integrable (fun x ↦ nonlocalIntegralOp μ J u x * v x) μ := by
    have heq : (fun y ↦ nonlocalIntegralOp μ J u y * v y) =
        fun y ↦ ∫ x, u x * (J x y * v y) ∂μ := funext fun y ↦ by
      rw [nonlocalIntegralOp_def, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hJ y x]; ring)
    exact heq ▸ h_prod.integral_prod_right
  have ha₁ : Integrable (fun x ↦ u x * (a x * v x)) μ := ha.congr (.of_forall fun _ ↦ by ring)
  have hL : (fun x ↦ u x * nonlocalDispersalOp μ a J v x) =
      fun x ↦ u x * (a x * v x) - u x * nonlocalIntegralOp μ J v x :=
    funext fun x ↦ by rw [nonlocalDispersalOp_def]; ring
  have hR : (fun x ↦ nonlocalDispersalOp μ a J u x * v x) =
      fun x ↦ a x * u x * v x - nonlocalIntegralOp μ J u x * v x :=
    funext fun x ↦ by rw [nonlocalDispersalOp_def]; ring
  rw [hL, hR, integral_sub ha₁ hJu, integral_sub ha hJv,
    integral_mul_nonlocalIntegralOp_comm hJ h_prod]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Under the Neumann condition $a(x) = \int_X J(x, y)\,d\mu(y)$, the dispersal operator annihilates
every constant function $u \equiv c$. -/
theorem nonlocalDispersalOp_const_of_neumann {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {x : X} (ha : a x = ∫ y, J x y ∂μ) (c : ℝ) :
    nonlocalDispersalOp μ a J (fun _ ↦ c) x = 0 := by
  rw [nonlocalDispersalOp_def, nonlocalIntegralOp_def, ha, integral_mul_const, sub_self]

/-- Under the Neumann condition $a(x) = \int_X J(x, y)\,d\mu(y)$, the nonlocal dispersal operator
coincides pointwise with `TauCeti.PDE.nonlocalOperator`. -/
theorem nonlocalDispersalOp_eq_nonlocalOperator_of_neumann {μ : Measure X} {a : X → ℝ}
    {J : X → X → ℝ} {u : X → ℝ} {x : X} (ha : a x = ∫ y, J x y ∂μ)
    (hJ : Integrable (fun y ↦ J x y) μ) (hJu : Integrable (fun y ↦ J x y * u y) μ) :
    nonlocalDispersalOp μ a J u x = nonlocalOperator μ J u x := by
  rw [nonlocalDispersalOp_def, nonlocalIntegralOp_def, nonlocalOperator_apply, ha,
    ← integral_mul_const, ← integral_sub (hJ.mul_const (u x)) hJu]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- **Dirichlet-form bridge**: on a $\sigma$-finite measure space $(X, \mu)$, for a symmetric
nonnegative kernel $J$ and Neumann potential $a(x) = \int_X J(x, y)\,d\mu(y)$, the dispersal
bilinear pairing equals `TauCeti.PDE.nonlocalDirichletForm`:
$\int_X v(x) (\mathcal{B} u)(x)\,d\mu(x) = \mathcal{E}_{\mu, J}(u, v)$. -/
theorem integral_mul_nonlocalDispersalOp_eq_dirichletForm {μ : Measure X} [SigmaFinite μ]
    {a : X → ℝ} {J : X → X → ℝ} {u v : X → ℝ} (hJ : IsSymmetricNonnegKernel J)
    (ha : ∀ x, a x = ∫ y, J x y ∂μ) (hJ_int : ∀ x, Integrable (fun y ↦ J x y) μ)
    (hJu_int : ∀ x, Integrable (fun y ↦ J x y * u y) μ)
    (hF : Integrable (fun z : X × X ↦ (u z.1 - u z.2) * v z.1 * J z.1 z.2) (μ.prod μ)) :
    ∫ x, v x * nonlocalDispersalOp μ a J u x ∂μ = nonlocalDirichletForm μ J u v := by
  have heq : (fun x ↦ v x * nonlocalDispersalOp μ a J u x) =
      fun x ↦ nonlocalOperator μ J u x * v x := funext fun x ↦ by
    rw [nonlocalDispersalOp_eq_nonlocalOperator_of_neumann (ha x) (hJ_int x) (hJu_int x), mul_comm]
  rw [heq]; exact hJ.integral_nonlocalOperator_mul_eq hF

end PointwiseOps

end NonlocalOperators

/-! ### Bounded $L^2$ multiplication and nonlocal dispersal operators -/

section L2Operators

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise multiplication by an a.e. strongly measurable essentially bounded function preserves
$L^2(\mu; \mathbb{R})$. -/
theorem memLp_mul_of_ae_abs_le {μ : Measure X} {a : X → ℝ}
    (ha_meas : AEStronglyMeasurable a μ) {C : ℝ} (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C)
    (f : Lp ℝ 2 μ) : MemLp (fun x ↦ a x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (c := C) (ha_meas.mul (Lp.aestronglyMeasurable f)) <|
    ha_bdd.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Bounded multiplication operator $M_a : L^2(\mu; \mathbb{R}) \to L^2(\mu; \mathbb{R})$ associated
with an a.e. strongly measurable essentially bounded potential $a : X \to \mathbb{R}$ satisfying
$|a(x)| \le C$ a.e. -/
def mulFunCLM (μ : Measure X) (a : X → ℝ) (ha_meas : AEStronglyMeasurable a μ)
    (C : ℝ) (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_ae_abs_le ha_meas ha_bdd f).toLp (fun x ↦ a x * f x)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx; simp only [Pi.add_apply, hx, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
    (max C 0) fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_ae_abs_le ha_meas ha_bdd f), ha_bdd]
        with x hx hax
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hax.trans (le_max_left C 0)) (abs_nonneg _)

/-- Unfolding equality for `mulFunCLM`. -/
theorem mulFunCLM_def (μ : Measure X) (a : X → ℝ) (ha_meas : AEStronglyMeasurable a μ)
    (C : ℝ) (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) (f : Lp ℝ 2 μ) :
    mulFunCLM μ a ha_meas C ha_bdd f =
      (memLp_mul_of_ae_abs_le ha_meas ha_bdd f).toLp (fun x ↦ a x * f x) := rfl

/-- `mulFunCLM` acts by pointwise multiplication $x \mapsto a(x) f(x)$ almost everywhere. -/
theorem coeFn_mulFunCLM {μ : Measure X} {a : X → ℝ} (ha_meas : AEStronglyMeasurable a μ)
    {C : ℝ} (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) (f : Lp ℝ 2 μ) :
    mulFunCLM μ a ha_meas C ha_bdd f =ᵐ[μ] fun x ↦ a x * f x :=
  MemLp.coeFn_toLp (memLp_mul_of_ae_abs_le ha_meas ha_bdd f)

/-- Almost-everywhere characterization of `mulFunCLM μ a ... f = g`. -/
theorem mulFunCLM_eq_iff {μ : Measure X} {a : X → ℝ} {ha_meas : AEStronglyMeasurable a μ}
    {C : ℝ} {ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C} {f g : Lp ℝ 2 μ} :
    mulFunCLM μ a ha_meas C ha_bdd f = g ↔ (fun x ↦ a x * f x) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (coeFn_mulFunCLM ha_meas ha_bdd f).symm,
    fun h ↦ Lp.ext ((coeFn_mulFunCLM ha_meas ha_bdd f).trans h)⟩

/-- Real multiplication operators on $L^2(\mu; \mathbb{R})$ are self-adjoint. -/
theorem isSelfAdjoint_mulFunCLM {μ : Measure X} {a : X → ℝ} (ha_meas : AEStronglyMeasurable a μ)
    {C : ℝ} (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) :
    IsSelfAdjoint (mulFunCLM μ a ha_meas C ha_bdd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g; rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFunCLM ha_meas ha_bdd f, coeFn_mulFunCLM ha_meas ha_bdd g] with x hf hg
  simp only [ContinuousLinearMap.coe_coe, hf, hg, RCLike.inner_apply, conj_trivial]; ring

/-- Spectral invertibility outside $[m, M]$: if $m \le a(x) \le M$ $\mu$-a.e. and
$\lambda \notin [m, M]$, then $\lambda I - M_a$ is a unit in $\mathcal{L}(L^2(\mu; \mathbb{R}))$. -/
theorem isUnit_smul_id_sub_mulFunCLM {μ : Measure X} {a : X → ℝ}
    (ha_meas : AEStronglyMeasurable a μ) {C m M lam : ℝ}
    (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) (ha_Icc : ∀ᵐ x ∂μ, m ≤ a x ∧ a x ≤ M)
    (hlam : lam ∉ Set.Icc m M) :
    IsUnit (lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - mulFunCLM μ a ha_meas C ha_bdd) := by
  have hdist : ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂μ, δ ≤ |lam - a x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
    rcases hlam with hlt | hgt
    · refine ⟨m - lam, sub_pos.mpr hlt, ha_Icc.mono fun x hx ↦ ?_⟩
      rw [abs_of_neg (by linarith [hx.1])]; linarith [hx.1]
    · refine ⟨lam - M, sub_pos.mpr hgt, ha_Icc.mono fun x hx ↦ ?_⟩
      rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.2]
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hdist
  let b : X → ℝ := fun x ↦ (lam - a x)⁻¹
  have hb_meas : AEStronglyMeasurable b μ :=
    ((aestronglyMeasurable_const.sub ha_meas).aemeasurable.inv).aestronglyMeasurable
  have hb_bdd : ∀ᵐ x ∂μ, |b x| ≤ δ⁻¹ := hδ_le.mono fun x hx ↦ by
    dsimp only [b]; rw [abs_inv]; exact inv_anti₀ hδ_pos hx
  let M_a := mulFunCLM μ a ha_meas C ha_bdd
  let T := lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - M_a
  let S := mulFunCLM μ b hb_meas δ⁻¹ hb_bdd
  have hTS : T * S = 1 := ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (lam • S f) (M_a (S f)), Lp.coeFn_smul lam (S f),
      coeFn_mulFunCLM ha_meas ha_bdd (S f), coeFn_mulFunCLM hb_meas hb_bdd f, hδ_le]
      with x hsub hsmul hMa hS hδx
    have hne : lam - a x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hδx; linarith
    change ((lam • S f - M_a (S f) : Lp ℝ 2 μ) : X → ℝ) x = f x
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hMa, hS]
    have : lam * ((lam - a x)⁻¹ * f x) - a x * ((lam - a x)⁻¹ * f x) =
        (lam - a x) * (lam - a x)⁻¹ * f x := by ring
    dsimp only [b]; rw [this, mul_inv_cancel₀ hne, one_mul]
  have hST : S * T = 1 := ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [coeFn_mulFunCLM hb_meas hb_bdd (T f), Lp.coeFn_sub (lam • f) (M_a f),
      Lp.coeFn_smul lam f, coeFn_mulFunCLM ha_meas ha_bdd f, hδ_le]
      with x hS hsub hsmul hMa hδx
    have hne : lam - a x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hδx; linarith
    change (S (T f)) x = f x; rw [hS]
    have hTf : (T f : X → ℝ) x = lam * f x - a x * f x := by
      change ((lam • f - M_a f : Lp ℝ 2 μ) : X → ℝ) x = _
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hMa]
    rw [hTf]; dsimp only [b]
    have : (lam - a x)⁻¹ * (lam * f x - a x * f x) = (lam - a x)⁻¹ * (lam - a x) * f x := by ring
    rw [this, inv_mul_cancel₀ hne, one_mul]
  exact ⟨⟨T, S, hTS, hST⟩, rfl⟩

/-- **Spectrum enclosure for multiplication operators**: if $m \le a(x) \le M$ $\mu$-a.e., then
$\sigma(M_a) \subseteq [m, M]$. -/
theorem spectrum_mulFunCLM_subset_Icc {μ : Measure X} {a : X → ℝ}
    (ha_meas : AEStronglyMeasurable a μ) {C m M : ℝ}
    (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) (ha_Icc : ∀ᵐ x ∂μ, m ≤ a x ∧ a x ≤ M) :
    spectrum ℝ (mulFunCLM μ a ha_meas C ha_bdd) ⊆ Set.Icc m M := by
  intro lam hlam; by_contra hnot
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
  exact hlam (isUnit_smul_id_sub_mulFunCLM ha_meas ha_bdd ha_Icc hnot)

/-- **Essential-spectrum enclosure for multiplication operators**: if $m \le a(x) \le M$ $\mu$-a.e.,
then $\sigma_{\mathrm{ess}}(M_a) \subseteq [m, M]$. -/
theorem essentialSpectrum_mulFunCLM_subset_Icc {μ : Measure X} {a : X → ℝ}
    (ha_meas : AEStronglyMeasurable a μ) {C m M : ℝ}
    (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) (ha_Icc : ∀ᵐ x ∂μ, m ≤ a x ∧ a x ≤ M) :
    ContinuousLinearMap.essentialSpectrum ℝ (mulFunCLM μ a ha_meas C ha_bdd) ⊆ Set.Icc m M :=
  (ContinuousLinearMap.essentialSpectrum_subset_spectrum _).trans
    (spectrum_mulFunCLM_subset_Icc ha_meas ha_bdd ha_Icc)

/-- Bundled $L^2(\mu; \mathbb{R})$ nonlocal dispersal operator $\mathcal{B} = M_a - \mathcal{T}_K$,
combining a bounded operator $M_a$ on $L^2(\mu; \mathbb{R})$ with a Hilbert–Schmidt integral
operator $\mathcal{T}_K$. -/
def nonlocalDispersalCLM {μ : Measure X} [SFinite μ]
    (M_a : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : Lp ℝ 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  M_a - MeasureTheory.hilbertSchmidtIntegralCLM K

/-- Unfolding equality for `nonlocalDispersalCLM`. -/
theorem nonlocalDispersalCLM_def {μ : Measure X} [SFinite μ]
    (M_a : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : Lp ℝ 2 (μ.prod μ)) :
    nonlocalDispersalCLM M_a K = M_a - MeasureTheory.hilbertSchmidtIntegralCLM K := rfl

/-- Evaluation of `nonlocalDispersalCLM M_a K` on a vector `u ∈ L²(μ)`. -/
@[simp, grind =]
theorem nonlocalDispersalCLM_apply {μ : Measure X} [SFinite μ]
    (M_a : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : Lp ℝ 2 (μ.prod μ)) (u : Lp ℝ 2 μ) :
    nonlocalDispersalCLM M_a K u = M_a u - MeasureTheory.hilbertSchmidtIntegralCLM K u := rfl

/-- Self-adjointness of `nonlocalDispersalCLM M_a K` when `M_a` is self-adjoint and
$K^\dagger = K$ in $L^2(\mu \otimes \mu)$. -/
theorem isSelfAdjoint_nonlocalDispersalCLM {μ : Measure X} [SFinite μ]
    {M_a : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : Lp ℝ 2 (μ.prod μ)}
    (hM : IsSelfAdjoint M_a) (hK : MeasureTheory.adjointKernelL2 K = K) :
    IsSelfAdjoint (nonlocalDispersalCLM M_a K) :=
  hM.sub (MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq hK)

private theorem lp_enorm_sq_eq_lintegral {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (f : Lp ℝ 2 ρ) : ‖f‖ₑ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ρ := by
  have h1 := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f).eNorm
  rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable f), ← Lp.eNorm_def] at h1
  simpa using h1

/-- **Compactness of Hilbert–Schmidt integral operators**: for any square-integrable real kernel
$K \in L^2(\mu \otimes \nu)$ with $s$-finite $\nu$, the integral operator
$\mathcal{T}_K : L^2(\nu; \mathbb{R}) \to L^2(\mu; \mathbb{R})$ has Hilbert–Schmidt energy bounded
by $\|K\|_{L^2}^2 < \infty$ and is therefore compact. -/
theorem isCompactOperator_hilbertSchmidtIntegralCLM {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] (K : Lp ℝ 2 (μ.prod ν)) :
    IsCompactOperator (MeasureTheory.hilbertSchmidtIntegralCLM K) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ν)
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b)
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := 2) (show ‖K‖ₑ ≠ ⊤ from eNorm_ne_top)) ?_)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hcol (i) : ‖MeasureTheory.hilbertSchmidtIntegralCLM K (b i)‖ₑ ^ 2 =
      ∫⁻ x, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ := by
    rw [lp_enorm_sq_eq_lintegral]; exact lintegral_congr_ae <|
      (coeFn_hilbertSchmidtIntegralCLM K (b i)).mono fun _ hx ↦ by dsimp only; rw [hx]
  simp_rw [hcol]
  rw [← lintegral_finsetSum' s fun i _ ↦
    ((memLp_integral_kernel_mul K (b i)).aestronglyMeasurable.eNorm).pow_const 2]
  calc ∫⁻ x, ∑ i ∈ s, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, ∫⁻ y, ‖K (x, y)‖ₑ ^ 2 ∂ν ∂μ := by
        refine lintegral_mono_ae ((Lp.memLp K).ae_memLp_prod_right.mono fun x hKx ↦ ?_)
        let Kx : Lp ℝ 2 ν := hKx.toLp (fun y ↦ K (x, y))
        have hinner (i) : ∫ y, K (x, y) * b i y ∂ν = ⟪b i, Kx⟫_ℝ := by
          rw [L2.inner_def]
          exact integral_congr_ae (hKx.coeFn_toLp.mono fun y hy ↦ by
            dsimp only [Kx]; rw [hy, RCLike.inner_apply, conj_trivial])
        calc ∑ i ∈ s, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2
            = ∑ i ∈ s, ‖⟪b i, Kx⟫_ℝ‖ₑ ^ 2 := by simp_rw [hinner]
          _ ≤ ∑' i, ‖⟪b i, Kx⟫_ℝ‖ₑ ^ 2 := sum_le_tsum s
          _ = ‖Kx‖ₑ ^ 2 := b.tsum_enorm_sq_inner Kx
          _ = ∫⁻ y, ‖K (x, y)‖ₑ ^ 2 ∂ν := by
              rw [lp_enorm_sq_eq_lintegral]
              exact lintegral_congr_ae (hKx.coeFn_toLp.mono fun _ hy ↦ by
                dsimp only [Kx]; rw [hy])
    _ = ∫⁻ z, ‖K z‖ₑ ^ 2 ∂(μ.prod ν) :=
        (lintegral_prod _ ((Lp.aestronglyMeasurable K).eNorm.pow_const 2)).symm
    _ = ‖K‖ₑ ^ 2 := (lp_enorm_sq_eq_lintegral K).symm

/-- **Weyl essential-spectrum stability for nonlocal dispersal operators**: for any
$K \in L^2(\mu \otimes \mu)$ on an $s$-finite measure space $(X, \mu)$,
$\sigma_{\mathrm{ess}}(M_a - \mathcal{T}_K) = \sigma_{\mathrm{ess}}(M_a)$. -/
theorem essentialSpectrum_nonlocalDispersalCLM_eq {μ : Measure X} [SFinite μ]
    (M_a : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : Lp ℝ 2 (μ.prod μ)) :
    ContinuousLinearMap.essentialSpectrum ℝ (nonlocalDispersalCLM M_a K) =
      ContinuousLinearMap.essentialSpectrum ℝ M_a := by
  have hneg : IsCompactOperator (-MeasureTheory.hilbertSchmidtIntegralCLM K :
      Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
    simpa only [FunLike.coe_neg] using (isCompactOperator_hilbertSchmidtIntegralCLM K).neg
  rw [nonlocalDispersalCLM_def, sub_eq_add_neg]
  exact ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator M_a hneg

end L2Operators

/-! ### Nonlocal eigenpairs, regularity bootstrap, Rayleigh quotient, and LCW divergence -/

section EigenpairsAndVariational

variable {X : Type*} [MeasurableSpace X]

/-- A pair $(\lambda, u)$ is a normalized eigenpair of the nonlocal dispersal operator
$\mathcal{B}_{\mu, a, J}$ if $(\mathcal{B} u)(x) = \lambda u(x)$ for all $x \in X$ and
$\int_X u(x)^2\,d\mu(x) = 1$. -/
def IsNonlocalEigenpair (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ)
    (lam : ℝ) (u : X → ℝ) : Prop :=
  (∀ x, nonlocalDispersalOp μ a J u x = lam * u x) ∧ ∫ x, u x ^ 2 ∂μ = 1

/-- Unfolding equality for `IsNonlocalEigenpair`. -/
theorem isNonlocalEigenpair_def (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ)
    (lam : ℝ) (u : X → ℝ) :
    IsNonlocalEigenpair μ a J lam u =
      ((∀ x, nonlocalDispersalOp μ a J u x = lam * u x) ∧ ∫ x, u x ^ 2 ∂μ = 1) := rfl

/-- Characterization of `IsNonlocalEigenpair`. -/
@[grind =]
theorem isNonlocalEigenpair_iff {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} :
    IsNonlocalEigenpair μ a J lam u ↔
      (∀ x, nonlocalDispersalOp μ a J u x = lam * u x) ∧ ∫ x, u x ^ 2 ∂μ = 1 := Iff.rfl

/-- Pointwise eigenvalue equation for a normalized nonlocal eigenpair. -/
theorem IsNonlocalEigenpair.apply_eq {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpair μ a J lam u) (x : X) :
    nonlocalDispersalOp μ a J u x = lam * u x := h.1 x

/-- Unit $L^2(\mu)$ normalization of a normalized nonlocal eigenpair. -/
theorem IsNonlocalEigenpair.integral_sq_eq_one {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpair μ a J lam u) :
    ∫ x, u x ^ 2 ∂μ = 1 := h.2

/-- Domain-scoped normalized eigenpair on $\Omega \subseteq X$:
$(\mathcal{B}_{\mu|_\Omega, a, J} u)(x) = \lambda u(x)$ for all $x \in \Omega$ and
$\int_\Omega u(x)^2\,d\mu(x) = 1$. -/
def IsNonlocalEigenpairOn (μ : Measure X) (Ω : Set X) (a : X → ℝ) (J : X → X → ℝ)
    (lam : ℝ) (u : X → ℝ) : Prop :=
  (∀ x ∈ Ω, nonlocalDispersalOp (μ.restrict Ω) a J u x = lam * u x) ∧
    ∫ x in Ω, u x ^ 2 ∂μ = 1

/-- Unfolding equality for `IsNonlocalEigenpairOn`. -/
theorem isNonlocalEigenpairOn_def (μ : Measure X) (Ω : Set X) (a : X → ℝ) (J : X → X → ℝ)
    (lam : ℝ) (u : X → ℝ) :
    IsNonlocalEigenpairOn μ Ω a J lam u =
      ((∀ x ∈ Ω, nonlocalDispersalOp (μ.restrict Ω) a J u x = lam * u x) ∧
        ∫ x in Ω, u x ^ 2 ∂μ = 1) := rfl

/-- Characterization of `IsNonlocalEigenpairOn`. -/
@[grind =]
theorem isNonlocalEigenpairOn_iff {μ : Measure X} {Ω : Set X} {a : X → ℝ}
    {J : X → X → ℝ} {lam : ℝ} {u : X → ℝ} :
    IsNonlocalEigenpairOn μ Ω a J lam u ↔
      (∀ x ∈ Ω, nonlocalDispersalOp (μ.restrict Ω) a J u x = lam * u x) ∧
        ∫ x in Ω, u x ^ 2 ∂μ = 1 := Iff.rfl

/-- Pointwise eigenvalue equation on $\Omega$ for a domain-scoped normalized nonlocal eigenpair. -/
theorem IsNonlocalEigenpairOn.apply_eq {μ : Measure X} {Ω : Set X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpairOn μ Ω a J lam u) {x : X} (hx : x ∈ Ω) :
    nonlocalDispersalOp (μ.restrict Ω) a J u x = lam * u x := h.1 x hx

/-- Unit $L^2(\Omega, \mu)$ normalization of a domain-scoped normalized nonlocal eigenpair. -/
theorem IsNonlocalEigenpairOn.integral_sq_eq_one {μ : Measure X} {Ω : Set X} {a : X → ℝ}
    {J : X → X → ℝ} {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpairOn μ Ω a J lam u) :
    ∫ x in Ω, u x ^ 2 ∂μ = 1 := h.2

/-- On $\Omega = \mathrm{univ}$, `IsNonlocalEigenpairOn` coincides with `IsNonlocalEigenpair`. -/
@[simp]
theorem isNonlocalEigenpairOn_univ_iff {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} :
    IsNonlocalEigenpairOn μ Set.univ a J lam u ↔ IsNonlocalEigenpair μ a J lam u := by
  simp [isNonlocalEigenpairOn_iff, isNonlocalEigenpair_iff]

/-- Any global eigenpair for $\mu|_\Omega$ restricts to a domain-scoped eigenpair on $\Omega$. -/
theorem IsNonlocalEigenpair.to_on {μ : Measure X} {Ω : Set X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpair (μ.restrict Ω) a J lam u) :
    IsNonlocalEigenpairOn μ Ω a J lam u := ⟨fun x _ ↦ h.1 x, h.2⟩

/-- Explicit division formula $u(x) = (\mathcal{J}_\mu u)(x) / (a(x) - \lambda)$ for a nonlocal
eigenpair whenever $a(x) - \lambda \ne 0$. -/
theorem IsNonlocalEigenpair.eq_div_sub_of_ne_zero {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpair μ a J lam u) {x : X} (hne : a x - lam ≠ 0) :
    u x = nonlocalIntegralOp μ J u x / (a x - lam) := by
  have heig := h.1 x; rw [nonlocalDispersalOp_def] at heig
  exact (eq_div_iff hne).mpr (by linarith)

/-- **Continuity bootstrap for nonlocal eigenfunctions**: on a set $s \subseteq X$ where
$\mathcal{B} u = \lambda u$ and $a(x) - \lambda \ne 0$, continuity of $a$ and $\mathcal{J}_\mu u$
on $s$ implies continuity of $u$ on $s$. -/
theorem continuousOn_of_nonlocalEigenpair [TopologicalSpace X] {μ : Measure X} {a : X → ℝ}
    {J : X → X → ℝ} {lam : ℝ} {u : X → ℝ} {s : Set X}
    (h_eig : ∀ x ∈ s, nonlocalDispersalOp μ a J u x = lam * u x) (hne : ∀ x ∈ s, a x - lam ≠ 0)
    (ha : ContinuousOn a s) (hJu : ContinuousOn (nonlocalIntegralOp μ J u) s) :
    ContinuousOn u s := by
  refine (hJu.div (ha.sub continuousOn_const) hne).congr fun x hx ↦ ?_
  have heig := h_eig x hx; rw [nonlocalDispersalOp_def] at heig
  exact (eq_div_iff (hne x hx)).mpr (by linarith)

/-- **$C^k$ regularity bootstrap for nonlocal eigenfunctions**: on a subset $s$ of a real normed
space $E$ where $\mathcal{B} u = \lambda u$ and $a(x) - \lambda \ne 0$, $C^k$ regularity of $a$
and $\mathcal{J}_\mu u$ on $s$ implies $C^k$ regularity of $u$ on $s$. -/
theorem contDiffOn_of_nonlocalEigenpair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {k : WithTop ℕ∞} {μ : Measure E} {a : E → ℝ} {J : E → E → ℝ}
    {lam : ℝ} {u : E → ℝ} {s : Set E}
    (h_eig : ∀ x ∈ s, nonlocalDispersalOp μ a J u x = lam * u x) (hne : ∀ x ∈ s, a x - lam ≠ 0)
    (ha : ContDiffOn ℝ k a s) (hJu : ContDiffOn ℝ k (nonlocalIntegralOp μ J u) s) :
    ContDiffOn ℝ k u s := by
  refine (hJu.div (ha.sub contDiffOn_const) hne).congr fun x hx ↦ ?_
  have heig := h_eig x hx; rw [nonlocalDispersalOp_def] at heig
  exact (eq_div_iff (hne x hx)).mpr (by linarith)

/-- Nonlocal dispersal quadratic form
$\mathcal{Q}_{\mu, a, J}(u) = \int_X a(x) u(x)^2\,d\mu(x) -
\int_X \int_X J(x, y) u(y) u(x)\,d\mu(y)\,d\mu(x)$. -/
def nonlocalQuadraticForm (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) (u : X → ℝ) : ℝ :=
  ∫ x, a x * u x ^ 2 ∂μ - ∫ x, ∫ y, J x y * u y * u x ∂μ ∂μ

/-- Unfolding equality for `nonlocalQuadraticForm`. -/
theorem nonlocalQuadraticForm_def (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) (u : X → ℝ) :
    nonlocalQuadraticForm μ a J u =
      ∫ x, a x * u x ^ 2 ∂μ - ∫ x, ∫ y, J x y * u y * u x ∂μ ∂μ := rfl

/-- The nonlocal dispersal quadratic form vanishes on the zero function. -/
@[simp, grind =]
theorem nonlocalQuadraticForm_zero (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) :
    nonlocalQuadraticForm μ a J 0 = 0 := by simp [nonlocalQuadraticForm_def]

/-- Nonlocal dispersal Rayleigh quotient
$\mathcal{R}_{\mu, a, J}(u) = \mathcal{Q}_{\mu, a, J}(u) / \int_X u(x)^2\,d\mu(x)$. -/
def nonlocalRayleighQuotient (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) (u : X → ℝ) : ℝ :=
  nonlocalQuadraticForm μ a J u / ∫ x, u x ^ 2 ∂μ

/-- Unfolding equality for `nonlocalRayleighQuotient`. -/
theorem nonlocalRayleighQuotient_def (μ : Measure X) (a : X → ℝ) (J : X → X → ℝ) (u : X → ℝ) :
    nonlocalRayleighQuotient μ a J u = nonlocalQuadraticForm μ a J u / ∫ x, u x ^ 2 ∂μ := rfl

/-- **Modulus contraction of the nonlocal quadratic form**: for a nonnegative kernel $J$, replacing
$u$ by $|u|$ does not increase $\mathcal{Q}_{\mu, a, J}$. -/
theorem nonlocalQuadraticForm_abs_le {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ} {u : X → ℝ}
    (hJ : ∀ x y, 0 ≤ J x y)
    (hJu : ∀ x, Integrable (fun y ↦ J x y * u y * u x) μ)
    (hJabs : ∀ x, Integrable (fun y ↦ J x y * |u y| * |u x|) μ)
    (houter : Integrable (fun x ↦ ∫ y, J x y * u y * u x ∂μ) μ)
    (houter_abs : Integrable (fun x ↦ ∫ y, J x y * |u y| * |u x| ∂μ) μ) :
    nonlocalQuadraticForm μ a J (fun x ↦ |u x|) ≤ nonlocalQuadraticForm μ a J u := by
  rw [nonlocalQuadraticForm_def, nonlocalQuadraticForm_def]
  have ha_eq : (∫ x, a x * |u x| ^ 2 ∂μ) = ∫ x, a x * u x ^ 2 ∂μ := by simp_rw [sq_abs]
  rw [ha_eq]
  have hle : ∫ x, ∫ y, J x y * u y * u x ∂μ ∂μ ≤ ∫ x, ∫ y, J x y * |u y| * |u x| ∂μ ∂μ := by
    refine integral_mono houter houter_abs fun x ↦ integral_mono (hJu x) (hJabs x) fun y ↦ ?_
    have hmul : u y * u x ≤ |u y| * |u x| := (le_abs_self _).trans_eq (abs_mul (u y) (u x))
    calc J x y * u y * u x = J x y * (u y * u x) := by ring
      _ ≤ J x y * (|u y| * |u x|) := mul_le_mul_of_nonneg_left hmul (hJ x y)
      _ = J x y * |u y| * |u x| := by ring
  linarith

/-- For a domain-scoped normalized eigenpair $(\lambda, u)$ on a measurable set $\Omega$, the
restricted nonlocal quadratic form evaluates to $\lambda$. -/
theorem nonlocalQuadraticForm_eq_eigenvalue_on {μ : Measure X} {Ω : Set X} {a : X → ℝ}
    {J : X → X → ℝ} {lam : ℝ} {u : X → ℝ} (hΩ : MeasurableSet Ω)
    (heig : IsNonlocalEigenpairOn μ Ω a J lam u)
    (ha : IntegrableOn (fun x ↦ a x * u x ^ 2) Ω μ)
    (hJ : IntegrableOn (fun x ↦ ∫ y in Ω, J x y * u y * u x ∂μ) Ω μ) :
    nonlocalQuadraticForm (μ.restrict Ω) a J u = lam := by
  rw [nonlocalQuadraticForm_def, ← integral_sub ha hJ]
  have heq : (fun x ↦ a x * u x ^ 2 - ∫ y in Ω, J x y * u y * u x ∂μ) =ᵐ[μ.restrict Ω]
      fun x ↦ lam * u x ^ 2 :=
    (ae_restrict_mem hΩ).mono fun x hx ↦ by
      dsimp only
      have hmul : ∫ y in Ω, J x y * u y * u x ∂μ =
          nonlocalIntegralOp (μ.restrict Ω) J u x * u x := by
        rw [nonlocalIntegralOp_def, integral_mul_const]
      have h1 := heig.1 x hx; rw [nonlocalDispersalOp_def] at h1; rw [hmul]
      calc a x * u x ^ 2 - nonlocalIntegralOp (μ.restrict Ω) J u x * u x
          = (a x * u x - nonlocalIntegralOp (μ.restrict Ω) J u x) * u x := by ring
        _ = (lam * u x) * u x := by rw [h1]
        _ = lam * u x ^ 2 := by ring
  rw [integral_congr_ae heq, integral_const_mul, heig.2, mul_one]

/-- For a domain-scoped normalized eigenpair $(\lambda, u)$ on a measurable set $\Omega$, the
restricted Rayleigh quotient evaluates to $\lambda$. -/
theorem nonlocalRayleighQuotient_eq_eigenvalue_on {μ : Measure X} {Ω : Set X} {a : X → ℝ}
    {J : X → X → ℝ} {lam : ℝ} {u : X → ℝ} (hΩ : MeasurableSet Ω)
    (heig : IsNonlocalEigenpairOn μ Ω a J lam u)
    (ha : IntegrableOn (fun x ↦ a x * u x ^ 2) Ω μ)
    (hJ : IntegrableOn (fun x ↦ ∫ y in Ω, J x y * u y * u x ∂μ) Ω μ) :
    nonlocalRayleighQuotient (μ.restrict Ω) a J u = lam := by
  rw [nonlocalRayleighQuotient_def, nonlocalQuadraticForm_eq_eigenvalue_on hΩ heig ha hJ,
    heig.2, div_one]

/-- For a normalized nonlocal eigenpair $(\lambda, u)$ with integrable potential and integral terms,
the nonlocal quadratic form evaluates to $\lambda$. -/
theorem nonlocalQuadraticForm_eq_eigenvalue {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpair μ a J lam u)
    (ha : Integrable (fun x ↦ a x * u x ^ 2) μ)
    (hJ : Integrable (fun x ↦ ∫ y, J x y * u y * u x ∂μ) μ) :
    nonlocalQuadraticForm μ a J u = lam := by
  have h1 := nonlocalQuadraticForm_eq_eigenvalue_on MeasurableSet.univ
    (isNonlocalEigenpairOn_univ_iff.mpr h) ha.integrableOn
    (by simpa only [Measure.restrict_univ] using hJ.integrableOn)
  simpa only [Measure.restrict_univ] using h1

/-- For a normalized nonlocal eigenpair $(\lambda, u)$, the Rayleigh quotient equals $\lambda$. -/
theorem nonlocalRayleighQuotient_eq_eigenvalue {μ : Measure X} {a : X → ℝ} {J : X → X → ℝ}
    {lam : ℝ} {u : X → ℝ} (h : IsNonlocalEigenpair μ a J lam u)
    (ha : Integrable (fun x ↦ a x * u x ^ 2) μ)
    (hJ : Integrable (fun x ↦ ∫ y, J x y * u y * u x ∂μ) μ) :
    nonlocalRayleighQuotient μ a J u = lam := by
  rw [nonlocalRayleighQuotient_def, nonlocalQuadraticForm_eq_eigenvalue h ha hJ, h.2, div_one]

/-- The **Li–Coville–Wang (LCW) integral divergence criterion** at threshold $m \in \mathbb{R}$:
$\int_X (a(x) - m)_+^{-1}\,d\mu(x) = \infty$ in $[0, \infty]$, where $(a(x) - m)_+^{-1}$ is
`(ENNReal.ofReal (a x - m))⁻¹` (hence $+\infty$ whenever $a(x) \le m$). -/
def SatisfiesLCWDivergence (μ : Measure X) (a : X → ℝ) (m : ℝ) : Prop :=
  ∫⁻ x, (ENNReal.ofReal (a x - m))⁻¹ ∂μ = ⊤

/-- Unfolding equality for `SatisfiesLCWDivergence`. -/
theorem satisfiesLCWDivergence_def (μ : Measure X) (a : X → ℝ) (m : ℝ) :
    SatisfiesLCWDivergence μ a m = (∫⁻ x, (ENNReal.ofReal (a x - m))⁻¹ ∂μ = ⊤) := rfl

/-- Characterization of `SatisfiesLCWDivergence`. -/
@[grind =]
theorem satisfiesLCWDivergence_iff {μ : Measure X} {a : X → ℝ} {m : ℝ} :
    SatisfiesLCWDivergence μ a m ↔ ∫⁻ x, (ENNReal.ofReal (a x - m))⁻¹ ∂μ = ⊤ := Iff.rfl

/-- Almost-everywhere congruence invariance of `SatisfiesLCWDivergence`. -/
theorem SatisfiesLCWDivergence.congr_ae {μ : Measure X} {a b : X → ℝ} {m : ℝ}
    (h : SatisfiesLCWDivergence μ a m) (hab : a =ᵐ[μ] b) :
    SatisfiesLCWDivergence μ b m := by
  rw [satisfiesLCWDivergence_iff] at h ⊢; rw [← h]
  exact lintegral_congr_ae (hab.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Monotonicity of `SatisfiesLCWDivergence`: if $a(x) \le b(x)$ $\mu$-a.e. and $b$ satisfies the
LCW divergence criterion at $m$, then so does $a$. -/
theorem SatisfiesLCWDivergence.of_le {μ : Measure X} {a b : X → ℝ} {m : ℝ}
    (h : SatisfiesLCWDivergence μ b m) (hab : a ≤ᵐ[μ] b) :
    SatisfiesLCWDivergence μ a m := by
  rw [satisfiesLCWDivergence_iff] at h ⊢
  refine eq_top_iff.mpr ?_; rw [← h]
  exact lintegral_mono_ae (hab.mono fun x hx ↦
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (sub_le_sub_right hx m)))

/-- Any constant potential $a \equiv m$ on a positive-measure space satisfies
`SatisfiesLCWDivergence μ (fun _ ↦ m) m`. -/
theorem satisfiesLCWDivergence_const_self {μ : Measure X} (hμ : μ Set.univ ≠ 0) (m : ℝ) :
    SatisfiesLCWDivergence μ (fun _ ↦ m) m := by
  rw [satisfiesLCWDivergence_iff]
  simp [ENNReal.top_mul hμ]

end EigenpairsAndVariational

/-! ### Abstract simple-eigenpair Fredholm and Hadamard perturbation theory -/

section SimpleEigenpairPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair $(\lambda_0, u_0)$ is a **simple normalized eigenpair** of a bounded operator
$T : H \to_L H$ if $T u_0 = \lambda_0 u_0$, $\|u_0\| = 1$, and
$\ker(\lambda_0 I - T) = \mathrm{span}_{\mathbb{R}}\{u_0\}$. -/
def IsSimpleEigenpair (T : H →L[ℝ] H) (lam₀ : ℝ) (u₀ : H) : Prop :=
  T u₀ = lam₀ • u₀ ∧ ‖u₀‖ = 1 ∧
    LinearMap.ker ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) =
      Submodule.span ℝ {u₀}

/-- Unfolding equality for `IsSimpleEigenpair`. -/
theorem isSimpleEigenpair_def (T : H →L[ℝ] H) (lam₀ : ℝ) (u₀ : H) :
    IsSimpleEigenpair T lam₀ u₀ =
      (T u₀ = lam₀ • u₀ ∧ ‖u₀‖ = 1 ∧
        LinearMap.ker ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) =
          Submodule.span ℝ {u₀}) := rfl

/-- Characterization of `IsSimpleEigenpair`. -/
@[grind =]
theorem isSimpleEigenpair_iff {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H} :
    IsSimpleEigenpair T lam₀ u₀ ↔
      T u₀ = lam₀ • u₀ ∧ ‖u₀‖ = 1 ∧
        LinearMap.ker ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) =
          Submodule.span ℝ {u₀} := Iff.rfl

/-- Eigenvalue equation $T u_0 = \lambda_0 u_0$ for a simple normalized eigenpair. -/
theorem IsSimpleEigenpair.apply_eq {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (h : IsSimpleEigenpair T lam₀ u₀) : T u₀ = lam₀ • u₀ := h.1

/-- Unit-norm condition $\|u_0\| = 1$ for a simple normalized eigenpair. -/
theorem IsSimpleEigenpair.norm_eq_one {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (h : IsSimpleEigenpair T lam₀ u₀) : ‖u₀‖ = 1 := h.2.1

/-- Simplicity condition $\ker(\lambda_0 I - T) = \mathrm{span}_{\mathbb{R}}\{u_0\}$ for a simple
normalized eigenpair. -/
theorem IsSimpleEigenpair.ker_eq_span {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (h : IsSimpleEigenpair T lam₀ u₀) :
    LinearMap.ker ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) =
      Submodule.span ℝ {u₀} := h.2.2

/-- A simple normalized eigenvector is nonzero. -/
theorem IsSimpleEigenpair.ne_zero {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (h : IsSimpleEigenpair T lam₀ u₀) : u₀ ≠ 0 := fun h0 ↦ by
  have h1 := h.norm_eq_one; rw [h0, norm_zero] at h1; norm_num at h1

/-- Unit self inner product $\langle u_0, u_0 \rangle = 1$ for a simple normalized eigenvector. -/
theorem IsSimpleEigenpair.inner_self_eq_one {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (h : IsSimpleEigenpair T lam₀ u₀) : ⟪u₀, u₀⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.norm_eq_one, one_pow]

/-- **Non-uniqueness without orthogonality**: if $w$ solves $(\lambda_0 I - T) w = f$ for an
eigenpair $(\lambda_0, u_0)$ with $u_0 \ne 0$, then every shifted vector $w + c u_0$ ($c \ne 0$)
is a distinct solution of the same equation. -/
theorem exists_ne_solve_sub_of_solve {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ w f : H}
    (h : IsSimpleEigenpair T lam₀ u₀)
    (hw : (lam₀ • ContinuousLinearMap.id ℝ H - T) w = f) {c : ℝ} (hc : c ≠ 0) :
    w + c • u₀ ≠ w ∧ (lam₀ • ContinuousLinearMap.id ℝ H - T) (w + c • u₀) = f := by
  refine ⟨fun heq ↦ h.ne_zero ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hc), ?_⟩
  rw [map_add, hw, map_smul, sub_apply, smul_apply, ContinuousLinearMap.id_apply, h.apply_eq,
    sub_self, smul_zero, add_zero]

/-- Linearized simple-eigenpair perturbation operator
$L(v, \mu) = ((T - \lambda_0 I) v - \mu u_0,\, 2 \langle u_0, v \rangle)$ on
$H \times \mathbb{R}$. -/
def simpleEigenpairLinearization (T : H →L[ℝ] H) (lam₀ : ℝ) (u₀ : H) : H × ℝ →L[ℝ] H × ℝ :=
  (((T - lam₀ • ContinuousLinearMap.id ℝ H).comp (ContinuousLinearMap.fst ℝ H ℝ)) -
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ H ℝ) u₀)).prod
    ((2 : ℝ) • ((innerSL ℝ u₀).comp (ContinuousLinearMap.fst ℝ H ℝ)))

/-- Unfolding equality for `simpleEigenpairLinearization`. -/
theorem simpleEigenpairLinearization_def (T : H →L[ℝ] H) (lam₀ : ℝ) (u₀ : H) :
    simpleEigenpairLinearization T lam₀ u₀ =
      (((T - lam₀ • ContinuousLinearMap.id ℝ H).comp (ContinuousLinearMap.fst ℝ H ℝ)) -
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ H ℝ) u₀)).prod
        ((2 : ℝ) • ((innerSL ℝ u₀).comp (ContinuousLinearMap.fst ℝ H ℝ))) := rfl

/-- Evaluation of `simpleEigenpairLinearization T lam₀ u₀` on a pair `(v, μ) ∈ H × ℝ`. -/
@[simp, grind =]
theorem simpleEigenpairLinearization_apply (T : H →L[ℝ] H) (lam₀ : ℝ) (u₀ : H)
    (p : H × ℝ) : simpleEigenpairLinearization T lam₀ u₀ p =
      ((T - lam₀ • ContinuousLinearMap.id ℝ H) p.1 - p.2 • u₀, 2 * ⟪u₀, p.1⟫_ℝ) := by
  simp [simpleEigenpairLinearization_def]

section CompleteHilbert

variable [CompleteSpace H]

private theorem isSelfAdjoint_smul_id_sub {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (lam₀ : ℝ) :
    IsSelfAdjoint (lam₀ • ContinuousLinearMap.id ℝ H - T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro x y; have hxy : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hT x y
  simp only [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hxy]

/-- **Fredholm solvability criterion at a simple eigenvalue**: for a self-adjoint operator $T$ with
simple eigenpair $(\lambda_0, u_0)$ and closed range for $\lambda_0 I - T$, a right-hand side $f$
lies in $\mathrm{range}(\lambda_0 I - T)$ if and only if $\langle u_0, f \rangle = 0$. -/
theorem mem_range_sub_iff_inner_eq_zero {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ f : H}
    (hT : IsSelfAdjoint T) (hsimple : IsSimpleEigenpair T lam₀ u₀)
    (hclosed : IsClosed (LinearMap.range
      ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) : Set H)) :
    f ∈ LinearMap.range ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) ↔
      ⟪u₀, f⟫_ℝ = 0 := by
  let A : H →L[ℝ] H := lam₀ • ContinuousLinearMap.id ℝ H - T
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_smul_id_sub hT lam₀
  have hrange : LinearMap.range A.toLinearMap = (LinearMap.ker A.toLinearMap)ᗮ := by
    have h1 := ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range A hclosed
    rwa [hAsa.adjoint_eq] at h1
  rw [hrange, hsimple.ker_eq_span, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- **Unique orthogonal solvability at a simple eigenvalue**: for a self-adjoint operator $T$ with
simple eigenpair $(\lambda_0, u_0)$, closed range of $\lambda_0 I - T$, and $f \perp u_0$, there
exists a unique $w \in H$ satisfying $(\lambda_0 I - T) w = f$ and $\langle u_0, w \rangle = 0$. -/
theorem existsUnique_solve_sub_and_inner_eq_zero {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ f : H}
    (hT : IsSelfAdjoint T) (hsimple : IsSimpleEigenpair T lam₀ u₀)
    (hclosed : IsClosed (LinearMap.range
      ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) : Set H))
    (hf : ⟪u₀, f⟫_ℝ = 0) :
    ∃! w : H, (lam₀ • ContinuousLinearMap.id ℝ H - T) w = f ∧ ⟪u₀, w⟫_ℝ = 0 := by
  obtain ⟨w₀, hw₀⟩ := (mem_range_sub_iff_inner_eq_zero hT hsimple hclosed).mpr hf
  have hAu : (lam₀ • ContinuousLinearMap.id ℝ H - T) u₀ = 0 := by simp [hsimple.apply_eq]
  refine ⟨w₀ - ⟪u₀, w₀⟫_ℝ • u₀, ⟨?_, ?_⟩, fun w ⟨hw, horth⟩ ↦ ?_⟩
  · rw [map_sub, map_smul, hAu, smul_zero, sub_zero]; exact hw₀
  · rw [inner_sub_right, inner_smul_right, hsimple.inner_self_eq_one, mul_one, sub_self]
  · have hker : w - (w₀ - ⟪u₀, w₀⟫_ℝ • u₀) ∈
        LinearMap.ker ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hw, map_sub, map_smul, hAu,
        smul_zero, sub_zero]
      exact sub_eq_zero.mpr hw₀.symm
    rw [hsimple.ker_eq_span, Submodule.mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hinner : ⟪u₀, c • u₀⟫_ℝ = 0 := by
      rw [hc, inner_sub_right, horth, inner_sub_right, inner_smul_right,
        hsimple.inner_self_eq_one, mul_one, sub_self, sub_zero]
    rw [inner_smul_right, hsimple.inner_self_eq_one, mul_one] at hinner
    rw [hinner, zero_smul] at hc; exact sub_eq_zero.mp hc.symm

/-- Bijectivity of `simpleEigenpairLinearization T lam₀ u₀` for a self-adjoint operator $T$ with
simple eigenpair $(\lambda_0, u_0)$ and closed range for $\lambda_0 I - T$. -/
theorem bijective_simpleEigenpairLinearization {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (hT : IsSelfAdjoint T) (hsimple : IsSimpleEigenpair T lam₀ u₀)
    (hclosed : IsClosed (LinearMap.range
      ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) : Set H)) :
    Function.Bijective (simpleEigenpairLinearization T lam₀ u₀) := by
  have hT_symm : (T : H →ₗ[ℝ] H).IsSymmetric := hT.isSymmetric
  have hsub_inner (v : H) : ⟪u₀, (T - lam₀ • ContinuousLinearMap.id ℝ H) v⟫_ℝ = 0 := by
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
      show ⟪u₀, T v⟫_ℝ = ⟪T u₀, v⟫_ℝ from (hT_symm u₀ v).symm,
      hsimple.apply_eq, inner_smul_left, conj_trivial, sub_self]
  constructor
  · intro ⟨v₁, μ₁⟩ ⟨v₂, μ₂⟩ heq
    have hdiff : simpleEigenpairLinearization T lam₀ u₀ (v₁ - v₂, μ₁ - μ₂) = 0 := by
      have hsub := congrArg (fun p ↦ p - simpleEigenpairLinearization T lam₀ u₀ (v₂, μ₂)) heq
      simpa only [← map_sub, Prod.mk_sub_mk, sub_self] using hsub
    rw [simpleEigenpairLinearization_apply, Prod.mk_eq_zero] at hdiff
    rcases hdiff with ⟨h1, h2⟩
    have horth : ⟪u₀, v₁ - v₂⟫_ℝ = 0 := by linarith
    have hμ0 : μ₁ - μ₂ = 0 := by
      have hi := congrArg (fun w ↦ ⟪u₀, w⟫_ℝ) h1
      rw [inner_sub_right, hsub_inner, zero_sub, inner_smul_right,
        hsimple.inner_self_eq_one, mul_one, inner_zero_right] at hi
      linarith
    rw [hμ0, zero_smul, sub_zero] at h1
    have hker : v₁ - v₂ ∈
        LinearMap.ker ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hneg : (lam₀ • ContinuousLinearMap.id ℝ H - T) (v₁ - v₂) =
          -((T - lam₀ • ContinuousLinearMap.id ℝ H) (v₁ - v₂)) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hneg, h1, neg_zero]
    rw [hsimple.ker_eq_span, Submodule.mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hc0 : c = 0 := by
      rw [← hc, inner_smul_right, hsimple.inner_self_eq_one, mul_one] at horth; exact horth
    rw [hc0, zero_smul] at hc
    exact Prod.ext (sub_eq_zero.mp hc.symm) (sub_eq_zero.mp hμ0)
  · rintro ⟨g, r⟩
    let μ : ℝ := -⟪u₀, g⟫_ℝ
    let rhs : H := -(g + μ • u₀)
    have hrhs_orth : ⟪u₀, rhs⟫_ℝ = 0 := by
      dsimp only [rhs, μ]
      rw [inner_neg_right, inner_add_right, inner_smul_right, hsimple.inner_self_eq_one,
        mul_one, add_neg_cancel, neg_zero]
    obtain ⟨w, ⟨hw_eq, hw_orth⟩, _⟩ :=
      existsUnique_solve_sub_and_inner_eq_zero hT hsimple hclosed hrhs_orth
    refine ⟨(w + (r / 2) • u₀, μ), ?_⟩
    rw [simpleEigenpairLinearization_apply]; refine Prod.ext ?_ ?_
    · have hTu : (T - lam₀ • ContinuousLinearMap.id ℝ H) u₀ = 0 := by simp [hsimple.apply_eq]
      rw [map_add, map_smul, hTu, smul_zero, add_zero]
      have hneg : (T - lam₀ • ContinuousLinearMap.id ℝ H) w =
          -((lam₀ • ContinuousLinearMap.id ℝ H - T) w) := by simp [sub_eq_add_neg, add_comm]
      rw [hneg, hw_eq]; dsimp only [rhs]; abel
    · rw [inner_add_right, hw_orth, zero_add, inner_smul_right, hsimple.inner_self_eq_one, mul_one]
      ring

/-- Bundled continuous linear equivalence `(H × ℝ) ≃L[ℝ] H × ℝ` induced by the simple-eigenpair
linearization $(v, \mu) \mapsto ((T - \lambda_0 I) v - \mu u_0, 2 \langle u_0, v \rangle)$. -/
def simpleEigenpairLinearizationEquiv {T : H →L[ℝ] H} {lam₀ : ℝ} {u₀ : H}
    (hT : IsSelfAdjoint T) (hsimple : IsSimpleEigenpair T lam₀ u₀)
    (hclosed : IsClosed (LinearMap.range
      ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) : Set H)) :
    (H × ℝ) ≃L[ℝ] H × ℝ :=
  ContinuousLinearEquiv.ofBijective (simpleEigenpairLinearization T lam₀ u₀)
    (LinearMap.ker_eq_bot.mpr (bijective_simpleEigenpairLinearization hT hsimple hclosed).1)
    (LinearMap.range_eq_top.mpr (bijective_simpleEigenpairLinearization hT hsimple hclosed).2)

/-- Evaluation of `simpleEigenpairLinearizationEquiv` on a pair `(v, μ) ∈ H × ℝ`. -/
@[simp, grind =]
theorem simpleEigenpairLinearizationEquiv_apply {T : H →L[ℝ] H} {lam₀ : ℝ}
    {u₀ : H} (hT : IsSelfAdjoint T) (hsimple : IsSimpleEigenpair T lam₀ u₀)
    (hclosed : IsClosed (LinearMap.range
      ((lam₀ • ContinuousLinearMap.id ℝ H - T).toLinearMap) : Set H)) (p : H × ℝ) :
    simpleEigenpairLinearizationEquiv hT hsimple hclosed p =
      ((T - lam₀ • ContinuousLinearMap.id ℝ H) p.1 - p.2 • u₀, 2 * ⟪u₀, p.1⟫_ℝ) := by
  rw [simpleEigenpairLinearizationEquiv, ContinuousLinearEquiv.coeFn_ofBijective,
    simpleEigenpairLinearization_apply]

end CompleteHilbert

section HadamardPerturbation

/-- Orthogonality $\langle u(0), u'(0) \rangle = 0$ along any unit-norm curve $u : \mathbb{R} \to H$
differentiable at $0$. -/
theorem inner_deriv_eq_zero_of_norm_eq_one {u : ℝ → H} {u' : H}
    (hnorm : ∀ t, ‖u t‖ = 1) (hu : HasDerivAt u u' 0) : ⟪u 0, u'⟫_ℝ = 0 := by
  have hconst : (fun t ↦ ⟪u t, u t⟫_ℝ) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
    rw [real_inner_self_eq_norm_sq, hnorm t, one_pow]
  have hd1 : HasDerivAt (fun t ↦ ⟪u t, u t⟫_ℝ) (⟪u 0, u'⟫_ℝ + ⟪u', u 0⟫_ℝ) 0 := hu.inner ℝ hu
  have hd2 : HasDerivAt (fun t ↦ ⟪u t, u t⟫_ℝ) 0 0 := hconst ▸ hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have heq := hd1.unique hd2
  have hcomm : ⟪u', u 0⟫_ℝ = ⟪u 0, u'⟫_ℝ := real_inner_comm (u 0) u'
  linarith

/-- **Abstract Hadamard / Hellmann–Feynman derivative formula**: for a differentiable family of
bounded operators $B(t)$ with self-adjoint $B(0)$ and a differentiable unit-norm eigenbranch
$B(t) u(t) = \lambda(t) u(t)$, the eigenvalue derivative at $t = 0$ is
$\lambda'(0) = \langle u(0), B'(0) u(0) \rangle$. -/
theorem hasDerivAt_eigenvalue_eq_inner [CompleteSpace H] {B : ℝ → H →L[ℝ] H} {B' : H →L[ℝ] H}
    {u : ℝ → H} {u' : H} {lam : ℝ → ℝ} {lam' : ℝ}
    (heig : ∀ t, B t (u t) = lam t • u t) (hnorm : ∀ t, ‖u t‖ = 1) (hB0 : IsSelfAdjoint (B 0))
    (hB : HasDerivAt B B' 0) (hu : HasDerivAt u u' 0) (hlam : HasDerivAt lam lam' 0) :
    lam' = ⟪u 0, B' (u 0)⟫_ℝ := by
  have hderiv_eq : B' (u 0) + B 0 u' = lam 0 • u' + lam' • u 0 :=
    (hB.clm_apply hu).unique ((funext heig) ▸ (hlam.smul hu))
  have horth : ⟪u 0, u'⟫_ℝ = 0 := inner_deriv_eq_zero_of_norm_eq_one hnorm hu
  have hinner := congrArg (fun w ↦ ⟪u 0, w⟫_ℝ) hderiv_eq
  have hsymm : ⟪u 0, B 0 u'⟫_ℝ = ⟪B 0 (u 0), u'⟫_ℝ := (hB0.isSymmetric (u 0) u').symm
  rw [inner_add_right, inner_add_right, hsymm, heig 0, inner_smul_left, conj_trivial,
    inner_smul_right, inner_smul_right, horth, mul_zero, add_zero, zero_add,
    real_inner_self_eq_norm_sq, hnorm 0, one_pow, mul_one] at hinner
  exact hinner.symm

/-- **Eigenfunction derivative equation**: along a differentiable eigenbranch
$B(t) u(t) = \lambda(t) u(t)$, the derivative $u'(0)$ satisfies
$(\lambda(0) I - B(0)) u'(0) = B'(0) u(0) - \lambda'(0) u(0)$. -/
theorem sub_apply_deriv_eigenfun {B : ℝ → H →L[ℝ] H} {B' : H →L[ℝ] H}
    {u : ℝ → H} {u' : H} {lam : ℝ → ℝ} {lam' : ℝ} (heig : ∀ t, B t (u t) = lam t • u t)
    (hB : HasDerivAt B B' 0) (hu : HasDerivAt u u' 0) (hlam : HasDerivAt lam lam' 0) :
    (lam 0 • ContinuousLinearMap.id ℝ H - B 0) u' = B' (u 0) - lam' • u 0 := by
  have hderiv_eq : B' (u 0) + B 0 u' = lam 0 • u' + lam' • u 0 :=
    (hB.clm_apply hu).unique ((funext heig) ▸ (hlam.smul hu))
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  exact eq_sub_of_add_eq (by
    calc (lam 0 • u' - B 0 u') + lam' • u 0 = (lam 0 • u' + lam' • u 0) - B 0 u' := by abel
      _ = (B' (u 0) + B 0 u') - B 0 u' := by rw [← hderiv_eq]
      _ = B' (u 0) := by abel)

end HadamardPerturbation

end SimpleEigenpairPerturbation

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2` with counting measure: constant kernel $J \equiv 1$
and Neumann potential $a \equiv 2$ give a strictly positive-diagonal symmetric nonnegative kernel,
a normalized eigenpair $(0, 2^{-1/2})$ with Rayleigh quotient $0$, and a matching Dirichlet form
$\mathcal{E}_{\mathrm{count}, J}(u, u) = 0$. -/
theorem exists_witness_fin2_nonlocalDispersal :
    ∃ (a : Fin 2 → ℝ) (J : Fin 2 → Fin 2 → ℝ) (lam : ℝ) (u : Fin 2 → ℝ),
      IsStrictDiagNonlocalKernel J ∧
      IsNonlocalEigenpair Measure.count a J lam u ∧
      nonlocalQuadraticForm Measure.count a J u = lam ∧
      nonlocalRayleighQuotient Measure.count a J u = lam ∧
      nonlocalDirichletForm Measure.count J u u = 0 := by
  let a : Fin 2 → ℝ := fun _ ↦ 2
  let J : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let u : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
  have hJ : IsStrictDiagNonlocalKernel J := isStrictDiagNonlocalKernel_const (Fin 2) one_pos
  have hu_sq : ∫ x : Fin 2, u x ^ 2 ∂Measure.count = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [u, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h_eig : ∀ x : Fin 2, nonlocalDispersalOp Measure.count a J u x = 0 * u x := fun x ↦ by
    rw [nonlocalDispersalOp_def, nonlocalIntegralOp_def, integral_fintype Integrable.of_finite]
    simp [a, J, u]
  have hpair : IsNonlocalEigenpair Measure.count a J 0 u := ⟨h_eig, hu_sq⟩
  exact ⟨a, J, 0, u, hJ, hpair,
    nonlocalQuadraticForm_eq_eigenvalue hpair Integrable.of_finite Integrable.of_finite,
    nonlocalRayleighQuotient_eq_eigenvalue hpair Integrable.of_finite Integrable.of_finite,
    nonlocalDirichletForm_const_left Measure.count J (Real.sqrt 2)⁻¹ u⟩

/-- Negative eigenpair witness on `Fin 2` with counting measure: the zero function fails
`IsNonlocalEigenpair` because $\int_{\{0,1\}} 0^2\,d\mu_{\mathrm{count}} = 0 \ne 1$. -/
theorem not_isNonlocalEigenpair_zero (a : Fin 2 → ℝ) (J : Fin 2 → Fin 2 → ℝ) (lam : ℝ) :
    ¬ IsNonlocalEigenpair (Measure.count : Measure (Fin 2)) a J lam 0 := fun h ↦ by
  have h1 := h.2; simp at h1

/-- Negative domain-scoped eigenpair witness on `Fin 2` with counting measure and
$\Omega = \mathrm{univ}$: the zero function fails `IsNonlocalEigenpairOn` because
$\int_\Omega 0^2\,d\mu = 0 \ne 1$. -/
theorem not_isNonlocalEigenpairOn_zero (a : Fin 2 → ℝ) (J : Fin 2 → Fin 2 → ℝ) (lam : ℝ) :
    ¬ IsNonlocalEigenpairOn (Measure.count : Measure (Fin 2)) Set.univ a J lam 0 := fun h ↦ by
  have h1 := h.2; simp at h1

/-- Positive LCW witness on `Fin 2` with counting measure: a constant potential $a \equiv m$
satisfies `SatisfiesLCWDivergence` at threshold $m$. -/
theorem satisfiesLCWDivergence_count_fin2_const (m : ℝ) :
    SatisfiesLCWDivergence (Measure.count : Measure (Fin 2)) (fun _ ↦ m) m :=
  satisfiesLCWDivergence_const_self (by simp) m

/-- Negative LCW witness on `Fin 2` with counting measure: $a \equiv m + 1$ has finite integral
$2 \ne \infty$ and therefore fails `SatisfiesLCWDivergence` at threshold $m$. -/
theorem not_satisfiesLCWDivergence_const_add_one (m : ℝ) :
    ¬ SatisfiesLCWDivergence (Measure.count : Measure (Fin 2)) (fun _ ↦ m + 1) m := by
  rw [satisfiesLCWDivergence_iff]
  simp [add_sub_cancel_left]

/-- Negative simple-eigenpair witness on `EuclideanSpace ℝ (Fin 2)`: the identity operator has a
2-dimensional eigenspace at $\lambda_0 = 1$, so $(1, e_0)$ is not a simple eigenpair. -/
theorem not_isSimpleEigenpair_id_fin2 :
    ¬ IsSimpleEigenpair (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      1 (EuclideanSpace.single 0 (1 : ℝ)) := by
  intro h
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      LinearMap.ker (((1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap) := by simp
  rw [h.ker_eq_span, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp at h1

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` activating `IsSimpleEigenpair`, linearization
bijectivity, Hellmann–Feynman derivative, and non-uniqueness without orthogonality for the diagonal
family $B(t)(x_0, x_1) = ((1 + t) x_0, 2 x_1)$ around $u_0 = (1, 0)$ with $\lambda(t) = 1 + t$. -/
theorem exists_witness_euclideanFin2_simpleEigenpair :
    ∃ (B : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (B' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ),
      IsSelfAdjoint (B 0) ∧
      IsSimpleEigenpair (B 0) (lam 0) (u 0) ∧
      Function.Bijective (simpleEigenpairLinearization (B 0) (lam 0) (u 0)) ∧
      (∀ t, B t (u t) = lam t • u t) ∧
      (∀ t, ‖u t‖ = 1) ∧
      HasDerivAt B B' 0 ∧ HasDerivAt u 0 0 ∧ HasDerivAt lam 1 0 ∧
      (1 : ℝ) = ⟪u 0, B' (u 0)⟫_ℝ ∧
      ∃ w : EuclideanSpace ℝ (Fin 2),
        w ≠ 0 ∧ (lam 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - B 0) w = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (innerSL ℝ e0) e0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (innerSL ℝ e1) e1
  let B : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (1 + t) • P0 + (2 : ℝ) • P1
  let B' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := P0
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
  let lam : ℝ → ℝ := fun t ↦ 1 + t
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_e0 : ⟪e1, e0⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have hrank1_sa (v : EuclideanSpace ℝ (Fin 2)) :
      IsSelfAdjoint (ContinuousLinearMap.smulRight (innerSL ℝ v) v) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm v x, real_inner_comm y v]; ring
  have hB0_sa : IsSelfAdjoint (B 0) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have h0 : ⟪P0 x, y⟫_ℝ = ⟪x, P0 y⟫_ℝ := (hrank1_sa e0).isSymmetric x y
    have h1 : ⟪P1 x, y⟫_ℝ = ⟪x, P1 y⟫_ℝ := (hrank1_sa e1).isSymmetric x y
    simp only [B, ContinuousLinearMap.coe_coe, add_apply, smul_apply, add_zero, one_smul,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, h0, h1]
  have hBt_u : ∀ t, B t (u t) = lam t • u t := fun t ↦ by
    simp [B, P0, P1, u, lam, he0_norm, he1_e0]
  have hker : LinearMap.ker
      ((lam 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - B 0).toLinearMap) =
      Submodule.span ℝ {u 0} := by
    ext x; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    have happly : (lam 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - B 0) x =
        x - ⟪e0, x⟫_ℝ • e0 - (2 : ℝ) • (⟪e1, x⟫_ℝ • e1) := by simp [B, P0, P1, lam, sub_sub]
    constructor
    · intro hx; rw [happly] at hx
      have h1 : (x - ⟪e0, x⟫_ℝ • e0 - (2 : ℝ) • (⟪e1, x⟫_ℝ • e1)) 1 = 0 := by rw [hx]; rfl
      have hx1 : x 1 = 0 := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0, e1,
          EuclideanSpace.inner_single_left, PiLp.ofLp_single] at h1
        norm_num at h1; linarith
      refine ⟨x 0, ?_⟩; ext i; fin_cases i
      · simp [u, e0]
      · simp [u, e0, hx1]
    · rintro ⟨c, rfl⟩
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, hBt_u 0, smul_comm,
        sub_self]
  have hsimple : IsSimpleEigenpair (B 0) (lam 0) (u 0) := ⟨hBt_u 0, he0_norm, hker⟩
  have hclosed : IsClosed (LinearMap.range
      ((lam 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - B 0).toLinearMap) :
        Set (EuclideanSpace ℝ (Fin 2))) := Submodule.isClosed_of_finiteDimensional _
  have hbij := bijective_simpleEigenpairLinearization hB0_sa hsimple hclosed
  have hlam_deriv : HasDerivAt lam 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
  have hB_deriv : HasDerivAt B B' 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) • P0) ((1 : ℝ) • P0) 0 := hlam_deriv.smul_const P0
    simpa only [B, B', one_smul, add_zero] using
      h1.fun_add (hasDerivAt_const (0 : ℝ) ((2 : ℝ) • P1))
  have hu_deriv : HasDerivAt u 0 0 := hasDerivAt_const (0 : ℝ) e0
  have hhf : (1 : ℝ) = ⟪u 0, B' (u 0)⟫_ℝ :=
    hasDerivAt_eigenvalue_eq_inner hBt_u (fun _ ↦ he0_norm) hB0_sa hB_deriv hu_deriv hlam_deriv
  have hnonuniq := exists_ne_solve_sub_of_solve hsimple (map_zero _) one_ne_zero
  exact ⟨B, B', u, lam, hB0_sa, hsimple, hbij, hBt_u, fun _ ↦ he0_norm, hB_deriv, hu_deriv,
    hlam_deriv, hhf, ⟨0 + (1 : ℝ) • u 0, hnonuniq.1, hnonuniq.2⟩⟩

end Witnesses

end TauCeti.PDE
