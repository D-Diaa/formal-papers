module

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semidiscrete Galerkin Finite Element Error Estimates for Abstract Wave Equations

Deterministic semidiscrete Galerkin finite element error analysis for the abstract second-order
wave equation $u'' + \Lambda u = 0$ on a real Hilbert space $H$, following Baker (1976) and
Kovács–Larsson–Saedpanah (2010), built directly on canonical `HilbertBasis`,
`ContinuousLinearMap.posPow`, `LinearMap.IsSymmetric.cfc`, `Submodule.orthogonalProjectionOnto`,
`hilbertSchmidtEnergy`, and `MeasureTheory.unitP1Laplacian`.

## Main declarations (namespace `NumericalAnalysis`)

* Discrete wave propagators on finite-dimensional `V`: `discreteCos`, `discreteSinNorm`,
  `discreteSin`, with eigenvector action, algebraic/addition/symmetry/commutation laws,
  fractional-power factorizations, energy conservation, norm bounds, continuity, and time
  derivatives.
* Duality stability (`β = 0`, without any inverse inequality): `norm_posPow_neg_half_proj_le`,
  `norm_discreteSin_proj_sub_spectralSin_le_zero`, `norm_discreteCos_proj_sub_spectralCos_le_zero`.
* Baker (1976) Duhamel–integration-by-parts smooth-data error bounds (`β = 3`):
  `baker_duhamel_ibp`, `norm_discreteCos_proj_sub_spectralCos_le_hsq`,
  `norm_discreteSin_proj_sub_spectralSin_le_hsq`.
* General spectral frequency-cutoff interpolation (`μ = h^{-4/3}`):
  `spectral_cutoff_interp_le`.
* Fractional-regularity semidiscrete wave error theorems (`β ∈ [0, 3]` and `β ∈ [1, 4]`):
  `norm_discreteCos_proj_sub_spectralCos_le_rpow`,
  `norm_discreteSin_proj_sub_spectralSin_le_rpow`,
  `norm_discreteVel_ritz_sub_spectralVel_le_rpow`.
* Hilbert–Schmidt wave propagator error bounds:
  `hilbertSchmidtEnergy_comp_le_of_spectralNorm`,
  `hilbertSchmidtEnergy_discreteSin_proj_sub_spectralSin_comp_le`,
  `sq_hilbertSchmidtNorm_discreteSin_proj_sub_spectralSin_comp_le`,
  `hilbertSchmidtEnergy_discreteCos_proj_sub_spectralCos_comp_le`,
  `sq_hilbertSchmidtNorm_discreteCos_proj_sub_spectralCos_comp_le`.
* Concrete 1D `P_1` finite element instantiations and non-vacuity witness:
  `unitP1Laplacian_posPow_neg_one`, `dirichletSineBasis_spectralPow_neg_one`,
  `norm_unitP1_discreteCos_sub_spectralCos_le`, `norm_unitP1_discreteSin_sub_spectralSin_le`,
  `witness_unitP1_semidiscreteWave_nontrivial`.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace NumericalAnalysis

/-! ### Discrete Wave Propagators on a Finite-Dimensional Inner Product Space -/

section DiscreteWavePropagators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)

omit [FiniteDimensional ℝ V] in
private lemma hasEigenvalue_pos (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue Λh.toLinearMap μ) : 0 < μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hpos v hv.2
  rw [show Λh v = μ • v from Module.End.mem_eigenspace_iff.mp hv.1, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

private lemma abs_sinc_le_one (y : ℝ) : |Real.sinc y| ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [Real.sinc_of_ne_zero hy, abs_div, div_le_one (abs_pos.mpr hy)]; exact Real.abs_sin_le_abs

private lemma abs_mul_sinc_le (t ω : ℝ) : |t * Real.sinc (t * ω)| ≤ |t| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (abs_sinc_le_one _)

private lemma mul_sinc_mul_eq_sin_div {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    t * Real.sinc (t * ω) = Real.sin (t * ω) / ω := by
  simpa [mul_comm] using Real.mul_sinc_mul_of_ne_zero hω t

private lemma cfc_clm_eq_sum (f : ℝ → ℝ) :
    (hsym.cfc f).toContinuousLinearMap =
      ∑ i : Fin (Module.finrank ℝ V), f (hsym.eigenvalues rfl i) •
        InnerProductSpace.rankOne ℝ (hsym.eigenvectorBasis rfl i)
          (hsym.eigenvectorBasis rfl i) := by
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', hsym.cfc_apply rfl f v, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
    RCLike.ofReal_real_eq_id, id_eq]

private lemma cfc_clm_comp (f g : ℝ → ℝ) :
    (hsym.cfc f).toContinuousLinearMap.comp (hsym.cfc g).toContinuousLinearMap =
      (hsym.cfc (fun μ ↦ f μ * g μ)).toContinuousLinearMap := by
  ext v; change (hsym.cfc f * hsym.cfc g) v = hsym.cfc (fun μ ↦ f μ * g μ) v
  rw [← hsym.cfc_mul]; rfl

private lemma cfc_clm_commute (f g : ℝ → ℝ) :
    Commute (hsym.cfc f).toContinuousLinearMap (hsym.cfc g).toContinuousLinearMap := by
  rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    cfc_clm_comp, cfc_clm_comp]
  congr 2; ext μ; ring

private lemma comp_cfc_clm (f : ℝ → ℝ) :
    Λh.comp (hsym.cfc f).toContinuousLinearMap =
      (hsym.cfc (fun μ ↦ μ * f μ)).toContinuousLinearMap := by
  calc Λh.comp (hsym.cfc f).toContinuousLinearMap
      = (hsym.cfc (fun μ ↦ μ)).toContinuousLinearMap.comp (hsym.cfc f).toContinuousLinearMap := by
        congr 1; ext v; change Λh v = hsym.cfc (fun μ ↦ μ) v; rw [hsym.cfc_id']; rfl
    _ = (hsym.cfc (fun μ ↦ μ * f μ)).toContinuousLinearMap := cfc_clm_comp Λh hsym _ _

private lemma comp_posPow_neg_one (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) :
    Λh.comp (Λh.posPow hsym (-1)) = ContinuousLinearMap.id ℝ V := by
  calc Λh.comp (Λh.posPow hsym (-1))
      = (Λh.posPow hsym 1).comp (Λh.posPow hsym (-1)) := by rw [Λh.posPow_one hsym]
    _ = Λh.posPow hsym (1 + (-1)) := (Λh.posPow_add hsym hpos 1 (-1)).symm
    _ = ContinuousLinearMap.id ℝ V := by rw [add_neg_cancel, Λh.posPow_zero]

private lemma continuous_cfc_clm {f : ℝ → ℝ → ℝ} (hf : ∀ μ, Continuous (fun t ↦ f t μ)) :
    Continuous (fun t ↦ (hsym.cfc (f t)).toContinuousLinearMap) := by
  simp_rw [cfc_clm_eq_sum]
  rw [show (fun t ↦ ∑ i : Fin (Module.finrank ℝ V), f t (hsym.eigenvalues rfl i) •
        InnerProductSpace.rankOne ℝ (hsym.eigenvectorBasis rfl i) (hsym.eigenvectorBasis rfl i)) =
      ∑ i : Fin (Module.finrank ℝ V), fun t ↦ f t (hsym.eigenvalues rfl i) •
        InnerProductSpace.rankOne ℝ (hsym.eigenvectorBasis rfl i) (hsym.eigenvectorBasis rfl i) by
    ext t v; simp]
  exact Finset.sum_induction _ (fun g : ℝ → (V →L[ℝ] V) ↦ Continuous g)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i _ ↦ (hf _).smul continuous_const

/-- Discrete cosine wave propagator $\cos(t \Lambda_h^{1/2})$ on a finite-dimensional real inner
product space `V`, defined via `LinearMap.IsSymmetric.cfc`. -/
noncomputable def discreteCos (t : ℝ) : V →L[ℝ] V :=
  (hsym.cfc (fun μ : ℝ ↦ Real.cos (t * Real.sqrt μ))).toContinuousLinearMap

/-- Normalized discrete sine wave propagator $\sin(t \Lambda_h^{1/2})$ on `V`. -/
noncomputable def discreteSinNorm (t : ℝ) : V →L[ℝ] V :=
  (hsym.cfc (fun μ : ℝ ↦ Real.sin (t * Real.sqrt μ))).toContinuousLinearMap

/-- Discrete sine wave propagator $\Lambda_h^{-1/2} \sin(t \Lambda_h^{1/2})$ on `V`, realized
uniformly via $\mu \mapsto t\,\mathrm{sinc}(t\sqrt{\mu})$. -/
noncomputable def discreteSin (t : ℝ) : V →L[ℝ] V :=
  (hsym.cfc (fun μ : ℝ ↦ t * Real.sinc (t * Real.sqrt μ))).toContinuousLinearMap

theorem discreteCos_def (t : ℝ) :
    discreteCos Λh hsym t =
      (hsym.cfc (fun μ : ℝ ↦ Real.cos (t * Real.sqrt μ))).toContinuousLinearMap := by rfl

theorem discreteSinNorm_def (t : ℝ) :
    discreteSinNorm Λh hsym t =
      (hsym.cfc (fun μ : ℝ ↦ Real.sin (t * Real.sqrt μ))).toContinuousLinearMap := by rfl

theorem discreteSin_def (t : ℝ) :
    discreteSin Λh hsym t =
      (hsym.cfc (fun μ : ℝ ↦ t * Real.sinc (t * Real.sqrt μ))).toContinuousLinearMap := by rfl

@[simp] theorem discreteCos_apply_eigenvectorBasis {n : ℕ} (hn : Module.finrank ℝ V = n) (t : ℝ)
    (i : Fin n) :
    discreteCos Λh hsym t (hsym.eigenvectorBasis hn i) =
      Real.cos (t * Real.sqrt (hsym.eigenvalues hn i)) • hsym.eigenvectorBasis hn i :=
  hsym.cfc_apply_eigenvectorBasis hn _ i

@[simp] theorem discreteSinNorm_apply_eigenvectorBasis {n : ℕ} (hn : Module.finrank ℝ V = n)
    (t : ℝ) (i : Fin n) :
    discreteSinNorm Λh hsym t (hsym.eigenvectorBasis hn i) =
      Real.sin (t * Real.sqrt (hsym.eigenvalues hn i)) • hsym.eigenvectorBasis hn i :=
  hsym.cfc_apply_eigenvectorBasis hn _ i

@[simp] theorem discreteSin_apply_eigenvectorBasis {n : ℕ} (hn : Module.finrank ℝ V = n) (t : ℝ)
    (i : Fin n) :
    discreteSin Λh hsym t (hsym.eigenvectorBasis hn i) =
      (t * Real.sinc (t * Real.sqrt (hsym.eigenvalues hn i))) • hsym.eigenvectorBasis hn i :=
  hsym.cfc_apply_eigenvectorBasis hn _ i

@[simp] theorem discreteCos_zero : discreteCos Λh hsym 0 = ContinuousLinearMap.id ℝ V := by
  ext v; change hsym.cfc (fun μ : ℝ ↦ Real.cos (0 * Real.sqrt μ)) v = v
  rw [hsym.cfc_congr (g := 1) fun μ _ ↦ by simp, hsym.cfc_one]; rfl

@[simp] theorem discreteSinNorm_zero : discreteSinNorm Λh hsym 0 = 0 := by
  ext v; change hsym.cfc (fun μ : ℝ ↦ Real.sin (0 * Real.sqrt μ)) v = 0
  rw [hsym.cfc_congr (g := 0) fun μ _ ↦ by simp, hsym.cfc_zero]; rfl

@[simp] theorem discreteSin_zero : discreteSin Λh hsym 0 = 0 := by
  ext v; change hsym.cfc (fun μ : ℝ ↦ (0 : ℝ) * Real.sinc (0 * Real.sqrt μ)) v = 0
  rw [hsym.cfc_congr (g := 0) fun μ _ ↦ by simp, hsym.cfc_zero]; rfl

@[simp] theorem discreteCos_neg (t : ℝ) : discreteCos Λh hsym (-t) = discreteCos Λh hsym t := by
  ext v; exact DFunLike.congr_fun (hsym.cfc_congr fun μ _ ↦ by rw [neg_mul, Real.cos_neg]) v

@[simp] theorem discreteSinNorm_neg (t : ℝ) :
    discreteSinNorm Λh hsym (-t) = -(discreteSinNorm Λh hsym t) := by
  ext v; change hsym.cfc (fun μ : ℝ ↦ Real.sin ((-t) * Real.sqrt μ)) v =
    -(hsym.cfc (fun μ : ℝ ↦ Real.sin (t * Real.sqrt μ)) v)
  rw [hsym.cfc_congr (g := (fun _ ↦ (-1 : ℝ)) * (fun μ ↦ Real.sin (t * Real.sqrt μ)))
      fun μ _ ↦ by simp [neg_mul, Real.sin_neg], hsym.cfc_mul, hsym.cfc_const]; simp

@[simp] theorem discreteSin_neg (t : ℝ) :
    discreteSin Λh hsym (-t) = -(discreteSin Λh hsym t) := by
  ext v; change hsym.cfc (fun μ : ℝ ↦ (-t) * Real.sinc ((-t) * Real.sqrt μ)) v =
    -(hsym.cfc (fun μ : ℝ ↦ t * Real.sinc (t * Real.sqrt μ)) v)
  rw [hsym.cfc_congr (g := (fun _ ↦ (-1 : ℝ)) * (fun μ ↦ t * Real.sinc (t * Real.sqrt μ)))
      fun μ _ ↦ by
        simp only [Pi.mul_apply, show (-t) * Real.sqrt μ = -(t * Real.sqrt μ) by ring,
          Real.sinc_neg]; ring,
    hsym.cfc_mul, hsym.cfc_const]; simp

/-- Addition law for the discrete cosine propagator. -/
theorem discreteCos_add (s t : ℝ) :
    discreteCos Λh hsym (s + t) =
      (discreteCos Λh hsym s).comp (discreteCos Λh hsym t) -
        (discreteSinNorm Λh hsym s).comp (discreteSinNorm Λh hsym t) := by
  rw [discreteCos_def, discreteCos_def, discreteCos_def, discreteSinNorm_def,
    discreteSinNorm_def, cfc_clm_comp, cfc_clm_comp]
  ext v
  change hsym.cfc (fun μ : ℝ ↦ Real.cos ((s + t) * Real.sqrt μ)) v =
    hsym.cfc (fun μ : ℝ ↦ Real.cos (s * Real.sqrt μ) * Real.cos (t * Real.sqrt μ)) v -
      hsym.cfc (fun μ : ℝ ↦ Real.sin (s * Real.sqrt μ) * Real.sin (t * Real.sqrt μ)) v
  have hsub : hsym.cfc (fun μ : ℝ ↦ Real.cos ((s + t) * Real.sqrt μ)) +
      hsym.cfc (fun μ : ℝ ↦ Real.sin (s * Real.sqrt μ) * Real.sin (t * Real.sqrt μ)) =
      hsym.cfc (fun μ : ℝ ↦ Real.cos (s * Real.sqrt μ) * Real.cos (t * Real.sqrt μ)) := by
    rw [← hsym.cfc_add]
    exact hsym.cfc_congr fun μ _ ↦ by simp only [Pi.add_apply, add_mul, Real.cos_add]; ring
  exact eq_sub_of_add_eq (by simpa only [LinearMap.add_apply] using DFunLike.congr_fun hsub v)

/-- Addition law for the normalized discrete sine propagator. -/
theorem discreteSinNorm_add (s t : ℝ) :
    discreteSinNorm Λh hsym (s + t) =
      (discreteSinNorm Λh hsym s).comp (discreteCos Λh hsym t) +
        (discreteCos Λh hsym s).comp (discreteSinNorm Λh hsym t) := by
  rw [discreteSinNorm_def, discreteSinNorm_def, discreteCos_def, discreteCos_def,
    discreteSinNorm_def, cfc_clm_comp, cfc_clm_comp]
  ext v
  change hsym.cfc (fun μ : ℝ ↦ Real.sin ((s + t) * Real.sqrt μ)) v =
    (hsym.cfc (fun μ : ℝ ↦ Real.sin (s * Real.sqrt μ) * Real.cos (t * Real.sqrt μ)) +
      hsym.cfc (fun μ : ℝ ↦ Real.cos (s * Real.sqrt μ) * Real.sin (t * Real.sqrt μ))) v
  rw [← hsym.cfc_add]
  exact DFunLike.congr_fun
    (hsym.cfc_congr fun μ _ ↦ by simp only [Pi.add_apply, add_mul, Real.sin_add]) v

/-- Addition law for the discrete sine propagator, valid uniformly including zero eigenvalues. -/
theorem discreteSin_add (s t : ℝ) :
    discreteSin Λh hsym (s + t) =
      (discreteSin Λh hsym s).comp (discreteCos Λh hsym t) +
        (discreteCos Λh hsym s).comp (discreteSin Λh hsym t) := by
  rw [discreteSin_def, discreteSin_def, discreteCos_def, discreteCos_def, discreteSin_def,
    cfc_clm_comp, cfc_clm_comp]
  ext v
  change hsym.cfc (fun μ : ℝ ↦ (s + t) * Real.sinc ((s + t) * Real.sqrt μ)) v =
    (hsym.cfc (fun μ : ℝ ↦ s * Real.sinc (s * Real.sqrt μ) * Real.cos (t * Real.sqrt μ)) +
      hsym.cfc (fun μ : ℝ ↦ Real.cos (s * Real.sqrt μ) * (t * Real.sinc (t * Real.sqrt μ)))) v
  rw [← hsym.cfc_add]
  refine DFunLike.congr_fun (hsym.cfc_congr fun μ _ ↦ ?_) v
  simp only [Pi.add_apply]
  set ω := Real.sqrt μ
  by_cases hω : ω = 0
  · simp [hω]
  · rw [mul_sinc_mul_eq_sin_div hω, mul_sinc_mul_eq_sin_div hω, mul_sinc_mul_eq_sin_div hω,
      add_mul, Real.sin_add]; ring

theorem isSymmetric_discreteCos (t : ℝ) : (discreteCos Λh hsym t).toLinearMap.IsSymmetric :=
  hsym.isSymmetric_cfc _

theorem isSymmetric_discreteSinNorm (t : ℝ) :
    (discreteSinNorm Λh hsym t).toLinearMap.IsSymmetric := hsym.isSymmetric_cfc _

theorem isSymmetric_discreteSin (t : ℝ) : (discreteSin Λh hsym t).toLinearMap.IsSymmetric :=
  hsym.isSymmetric_cfc _

theorem commute_discreteCos_posPow (t α : ℝ) :
    Commute (discreteCos Λh hsym t) (Λh.posPow hsym α) := by
  rw [discreteCos_def, ContinuousLinearMap.posPow_def]; exact cfc_clm_commute Λh hsym _ _

theorem commute_discreteSinNorm_posPow (t α : ℝ) :
    Commute (discreteSinNorm Λh hsym t) (Λh.posPow hsym α) := by
  rw [discreteSinNorm_def, ContinuousLinearMap.posPow_def]; exact cfc_clm_commute Λh hsym _ _

theorem commute_discreteSin_posPow (t α : ℝ) :
    Commute (discreteSin Λh hsym t) (Λh.posPow hsym α) := by
  rw [discreteSin_def, ContinuousLinearMap.posPow_def]; exact cfc_clm_commute Λh hsym _ _

theorem commute_discreteCos_discreteSinNorm (s t : ℝ) :
    Commute (discreteCos Λh hsym s) (discreteSinNorm Λh hsym t) := by
  rw [discreteCos_def, discreteSinNorm_def]; exact cfc_clm_commute Λh hsym _ _

theorem commute_discreteCos_discreteSin (s t : ℝ) :
    Commute (discreteCos Λh hsym s) (discreteSin Λh hsym t) := by
  rw [discreteCos_def, discreteSin_def]; exact cfc_clm_commute Λh hsym _ _

theorem commute_discreteSinNorm_discreteSin (s t : ℝ) :
    Commute (discreteSinNorm Λh hsym s) (discreteSin Λh hsym t) := by
  rw [discreteSinNorm_def, discreteSin_def]; exact cfc_clm_commute Λh hsym _ _

/-- Factorization $\Lambda_h^{1/2} S_h(t) = \sin(t \Lambda_h^{1/2})$ for strictly positive
$\Lambda_h$. -/
theorem posPow_half_comp_discreteSin (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (t : ℝ) :
    (Λh.posPow hsym (1 / 2)).comp (discreteSin Λh hsym t) = discreteSinNorm Λh hsym t := by
  rw [ContinuousLinearMap.posPow_def, discreteSin_def, discreteSinNorm_def, cfc_clm_comp]
  ext v; refine DFunLike.congr_fun (hsym.cfc_congr fun μ hμ ↦ ?_) v
  have hω : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr (hasEigenvalue_pos Λh hpos hμ)).ne'
  rw [← Real.sqrt_eq_rpow, mul_sinc_mul_eq_sin_div hω, mul_div_cancel₀ _ hω]

/-- Factorization $\Lambda_h^{-1/2} \sin(t \Lambda_h^{1/2}) = S_h(t)$ for strictly positive
$\Lambda_h$. -/
theorem posPow_neg_half_comp_discreteSinNorm (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (t : ℝ) :
    (Λh.posPow hsym (-(1 / 2))).comp (discreteSinNorm Λh hsym t) = discreteSin Λh hsym t := by
  rw [ContinuousLinearMap.posPow_def, discreteSinNorm_def, discreteSin_def, cfc_clm_comp]
  ext v; refine DFunLike.congr_fun (hsym.cfc_congr fun μ hμ ↦ ?_) v
  have hμ_pos : 0 < μ := hasEigenvalue_pos Λh hpos hμ
  have hω : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  rw [Real.rpow_neg hμ_pos.le, ← Real.sqrt_eq_rpow, mul_sinc_mul_eq_sin_div hω, div_eq_inv_mul]

/-- Commuted factorization $\sin(t \Lambda_h^{1/2}) \Lambda_h^{-1/2} = S_h(t)$. -/
theorem discreteSinNorm_comp_posPow_neg_half (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (t : ℝ) :
    (discreteSinNorm Λh hsym t).comp (Λh.posPow hsym (-(1 / 2))) = discreteSin Λh hsym t := by
  rw [← ContinuousLinearMap.mul_def, (commute_discreteSinNorm_posPow Λh hsym t (-(1 / 2))).eq,
    ContinuousLinearMap.mul_def, posPow_neg_half_comp_discreteSinNorm Λh hsym hpos t]

/-- Factorization $\Lambda_h S_h(t) = \Lambda_h^{1/2} \sin(t \Lambda_h^{1/2})$ for strictly
positive $\Lambda_h$. -/
theorem comp_discreteSin_eq_posPow_half_comp_discreteSinNorm
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (t : ℝ) :
    Λh.comp (discreteSin Λh hsym t) =
      (Λh.posPow hsym (1 / 2)).comp (discreteSinNorm Λh hsym t) := by
  rw [discreteSin_def, comp_cfc_clm, ContinuousLinearMap.posPow_def, discreteSinNorm_def,
    cfc_clm_comp]
  ext v; refine DFunLike.congr_fun (hsym.cfc_congr fun μ hμ ↦ ?_) v
  have hμ_pos : 0 < μ := hasEigenvalue_pos Λh hpos hμ
  have hω : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  rw [← Real.sqrt_eq_rpow, mul_sinc_mul_eq_sin_div hω]; field_simp [hω]; rw [Real.sq_sqrt hμ_pos.le]

/-- Discrete wave energy conservation:
$\|\cos(t\Lambda_h^{1/2}) v\|^2 + \|\sin(t\Lambda_h^{1/2}) v\|^2 = \|v\|^2$. -/
theorem norm_discreteCos_sq_add_norm_discreteSinNorm_sq (t : ℝ) (v : V) :
    ‖discreteCos Λh hsym t v‖ ^ 2 + ‖discreteSinNorm Λh hsym t v‖ ^ 2 = ‖v‖ ^ 2 :=
  hsym.norm_cfc_apply_sq_add_norm_cfc_apply_sq (fun _ _ ↦ Real.cos_sq_add_sin_sq _) v

/-- Operator norm bound $\|C_h(t)\| \le 1$. -/
theorem norm_discreteCos_le (t : ℝ) : ‖discreteCos Λh hsym t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    hsym.norm_cfc_apply_le _ (fun _ _ ↦ Real.abs_cos_le_one _) v

/-- Operator norm bound $\|\sin(t \Lambda_h^{1/2})\| \le 1$. -/
theorem norm_discreteSinNorm_le (t : ℝ) : ‖discreteSinNorm Λh hsym t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    hsym.norm_cfc_apply_le _ (fun _ _ ↦ Real.abs_sin_le_one _) v

/-- Operator norm bound $\|S_h(t)\| \le |t|$. -/
theorem norm_discreteSin_le (t : ℝ) : ‖discreteSin Λh hsym t‖ ≤ |t| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg t) fun v ↦
    hsym.norm_cfc_apply_le _ (fun _ _ ↦ abs_mul_sinc_le t _) v

/-- Operator-valued time derivative $\frac{d}{dt} S_h(t) = C_h(t)$. -/
theorem hasDerivAt_discreteSin (t : ℝ) :
    HasDerivAt (fun s ↦ discreteSin Λh hsym s) (discreteCos Λh hsym t) t := by
  simp_rw [discreteSin_def, discreteCos_def, cfc_clm_eq_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hd : HasDerivAt (fun s ↦ s * Real.sinc (s * Real.sqrt (hsym.eigenvalues rfl i)))
      (Real.cos (t * Real.sqrt (hsym.eigenvalues rfl i))) t := by
    simpa [mul_comm] using Real.hasDerivAt_mul_sinc_mul (Real.sqrt (hsym.eigenvalues rfl i)) t
  exact hd.smul_const _

/-- Vector-valued time derivative $\frac{d}{dt} S_h(t) v = C_h(t) v$. -/
theorem hasDerivAt_discreteSin_apply (t : ℝ) (v : V) :
    HasDerivAt (fun s ↦ discreteSin Λh hsym s v) (discreteCos Λh hsym t v) t := by
  simpa using (hasDerivAt_discreteSin Λh hsym t).clm_apply (hasDerivAt_const t v)

/-- Operator-valued time derivative $\frac{d}{dt} C_h(t) = -\Lambda_h S_h(t)$ for strictly
positive $\Lambda_h$. -/
theorem hasDerivAt_discreteCos (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (t : ℝ) :
    HasDerivAt (fun s ↦ discreteCos Λh hsym s) (-(Λh.comp (discreteSin Λh hsym t))) t := by
  have hcomp : -(Λh.comp (discreteSin Λh hsym t)) =
      (hsym.cfc (fun μ : ℝ ↦ -(Real.sin (t * Real.sqrt μ) *
        Real.sqrt μ))).toContinuousLinearMap := by
    rw [discreteSin_def, comp_cfc_clm]; ext v
    change -(hsym.cfc (fun μ : ℝ ↦ μ * (t * Real.sinc (t * Real.sqrt μ))) v) =
      hsym.cfc (fun μ : ℝ ↦ -(Real.sin (t * Real.sqrt μ) * Real.sqrt μ)) v
    rw [show (fun μ : ℝ ↦ -(Real.sin (t * Real.sqrt μ) * Real.sqrt μ)) =
        (fun _ ↦ (-1 : ℝ)) * (fun μ ↦ Real.sin (t * Real.sqrt μ) * Real.sqrt μ) by
          ext; simp [Pi.mul_apply],
      hsym.cfc_mul, hsym.cfc_const]
    change -(hsym.cfc (fun μ : ℝ ↦ μ * (t * Real.sinc (t * Real.sqrt μ))) v) =
      ((-1 : ℝ) • (1 : V →ₗ[ℝ] V)) (hsym.cfc (fun μ ↦ Real.sin (t * Real.sqrt μ) * Real.sqrt μ) v)
    rw [LinearMap.smul_apply, one_apply_eq_self, neg_one_smul]
    congr 1; refine DFunLike.congr_fun (hsym.cfc_congr fun μ hμ ↦ ?_) v
    have hμ_pos : 0 < μ := hasEigenvalue_pos Λh hpos hμ
    have hω : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    rw [mul_sinc_mul_eq_sin_div hω]; field_simp [hω]; rw [Real.sq_sqrt hμ_pos.le]
  rw [hcomp]; simp_rw [discreteCos_def, cfc_clm_eq_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hd : HasDerivAt (fun s ↦ Real.cos (s * Real.sqrt (hsym.eigenvalues rfl i)))
      (-(Real.sin (t * Real.sqrt (hsym.eigenvalues rfl i)) *
        Real.sqrt (hsym.eigenvalues rfl i))) t := by
    simpa [mul_comm] using
      ((hasDerivAt_id t).mul_const (Real.sqrt (hsym.eigenvalues rfl i))).cos
  exact hd.smul_const _

/-- Vector-valued time derivative $\frac{d}{dt} C_h(t) v = -\Lambda_h S_h(t) v$ for strictly
positive $\Lambda_h$. -/
theorem hasDerivAt_discreteCos_apply (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (t : ℝ) (v : V) :
    HasDerivAt (fun s ↦ discreteCos Λh hsym s v) (-(Λh (discreteSin Λh hsym t v))) t := by
  simpa using (hasDerivAt_discreteCos Λh hsym hpos t).clm_apply (hasDerivAt_const t v)

/-- Operator-norm continuity of $t \mapsto S_h(t)$. -/
theorem continuous_discreteSin : Continuous (fun t ↦ discreteSin Λh hsym t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_discreteSin Λh hsym t).continuousAt

/-- Continuity of $t \mapsto S_h(t) v$. -/
theorem continuous_discreteSin_apply (v : V) : Continuous (fun t ↦ discreteSin Λh hsym t v) :=
  (continuous_discreteSin Λh hsym).clm_apply continuous_const

/-- Operator-norm continuity of $t \mapsto C_h(t)$. -/
theorem continuous_discreteCos : Continuous (fun t ↦ discreteCos Λh hsym t) :=
  continuous_cfc_clm Λh hsym fun _ ↦ Real.continuous_cos.comp (continuous_id.mul continuous_const)

/-- Continuity of $t \mapsto C_h(t) v$. -/
theorem continuous_discreteCos_apply (v : V) : Continuous (fun t ↦ discreteCos Λh hsym t v) :=
  (continuous_discreteCos Λh hsym).clm_apply continuous_const

/-- Operator-norm continuity of $t \mapsto \sin(t \Lambda_h^{1/2})$. -/
theorem continuous_discreteSinNorm : Continuous (fun t ↦ discreteSinNorm Λh hsym t) :=
  continuous_cfc_clm Λh hsym fun _ ↦ Real.continuous_sin.comp (continuous_id.mul continuous_const)

/-- Continuity of $t \mapsto \sin(t \Lambda_h^{1/2}) v$. -/
theorem continuous_discreteSinNorm_apply (v : V) :
    Continuous (fun t ↦ discreteSinNorm Λh hsym t v) :=
  (continuous_discreteSinNorm Λh hsym).clm_apply continuous_const

end DiscreteWavePropagators

/-! ### Duality Stability (`β = 0`, Without Any Inverse Inequality) -/

section DualityStability

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
variable (V : Submodule ℝ H) [FiniteDimensional ℝ V]
variable (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)

private lemma inner_orthogonalProjectionOnto_eq (x : H) (u : V) :
    ⟪V.orthogonalProjectionOnto x, u⟫ = ⟪x, (u : H)⟫ := by
  have h := V.starProjection_inner_eq_zero x (u : H) u.2
  rw [inner_sub_left, sub_eq_zero] at h; exact h.symm

/-- **Duality bound for $\Lambda_h^{-1/2} P_h$** (zero inverse inequality): under $H^1$-energy
compatibility $\|u\|_{H^1}^2 = \langle \Lambda_h u, u \rangle$ on $V$, one has
$\|\Lambda_h^{-1/2} P_h v\| \le \|v\|_{H^{-1}}$ for every $v \in H$. -/
theorem norm_posPow_neg_half_proj_le {c : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (henergy : ∀ u : V, b.InSpectralSpace ev 1 (u : H) ∧ b.spectralNormSq ev 1 (u : H) = ⟪Λh u, u⟫)
    (v : H) :
    ‖Λh.posPow hsym (-(1 / 2 : ℝ)) (V.orthogonalProjectionOnto v)‖ ≤
      b.spectralNorm ev (-1) v := by
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hev i)
  have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ (hev_pos i).le
  set w : V := Λh.posPow hsym (-(1 / 2 : ℝ)) (V.orthogonalProjectionOnto v)
  set u : V := Λh.posPow hsym (-(1 / 2 : ℝ)) w
  have hu_energy : b.spectralNormSq ev 1 (u : H) = ‖w‖ ^ 2 := by
    rw [(henergy u).2, ← Λh.norm_posPow_half_sq hsym hpos u]
    have hwu : Λh.posPow hsym (1 / 2) u = w := by
      rw [← ContinuousLinearMap.comp_apply, ← Λh.posPow_add hsym hpos,
        show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring, Λh.posPow_zero, ContinuousLinearMap.id_apply]
    rw [hwu]
  have hnorm_sq : ‖w‖ ^ 2 = ⟪v, (u : H)⟫ := calc
    ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
    _ = ⟪V.orthogonalProjectionOnto v, u⟫ :=
      (Λh.isSymmetric_posPow hsym (-(1 / 2 : ℝ))).apply_clm _ _
    _ = ⟪v, (u : H)⟫ := inner_orthogonalProjectionOnto_eq V v u
  have hv_m1 : Summable fun i ↦ (ev i) ^ (-1 : ℝ) * (b.repr v i) ^ 2 :=
    (HilbertBasis.inSpectralSpace_iff b ev (-1) v).mp
      (b.inSpectralSpace_of_le hc hev (by norm_num : (-1 : ℝ) ≤ 0)
        (b.inSpectralSpace_zero_exp ev v))
  have hu_1 : Summable fun i ↦ (ev i) ^ (1 : ℝ) * (b.repr (u : H) i) ^ 2 :=
    (HilbertBasis.inSpectralSpace_iff b ev 1 (u : H)).mp (henergy u).1
  have hinner_le : ⟪v, (u : H)⟫ ≤ b.spectralNorm ev (-1) v * ‖w‖ := by
    have hparseval : ⟪v, (u : H)⟫ = ∑' i, b.repr v i * b.repr (u : H) i := by
      rw [← (b.hasSum_inner_mul_inner v (u : H)).tsum_eq]
      exact tsum_congr fun i ↦ by
        rw [real_inner_comm (b i), ← b.repr_apply_apply, ← b.repr_apply_apply]
    let f : ι → ℝ := fun i ↦ |(ev i) ^ (-(1 / 2 : ℝ)) * b.repr v i|
    let g : ι → ℝ := fun i ↦ |(ev i) ^ (1 / 2 : ℝ) * b.repr (u : H) i|
    have hf_sq (i : ι) : (f i) ^ 2 = (ev i) ^ (-1 : ℝ) * (b.repr v i) ^ 2 := by
      simp only [f, sq_abs, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hev_nn i)]; norm_num
    have hg_sq (i : ι) : (g i) ^ 2 = (ev i) ^ (1 : ℝ) * (b.repr (u : H) i) ^ 2 := by
      simp only [g, sq_abs, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hev_nn i)]; norm_num
    have hf2 : Summable fun i ↦ (f i) ^ 2 := hv_m1.congr fun i ↦ (hf_sq i).symm
    have hg2 : Summable fun i ↦ (g i) ^ 2 := hu_1.congr fun i ↦ (hg_sq i).symm
    have hprod_eq (i : ι) : |b.repr v i * b.repr (u : H) i| = f i * g i := by
      simp only [f, g, ← abs_mul]; congr 1
      calc b.repr v i * b.repr (u : H) i
          = ((ev i) ^ (-(1 / 2 : ℝ)) * (ev i) ^ (1 / 2 : ℝ)) * (b.repr v i * b.repr (u : H) i) := by
            rw [← Real.rpow_add (hev_pos i), neg_add_cancel, Real.rpow_zero, one_mul]
        _ = (ev i) ^ (-(1 / 2 : ℝ)) * b.repr v i * ((ev i) ^ (1 / 2 : ℝ) * b.repr (u : H) i) := by
            ring
    have hfg_summ : Summable fun i ↦ f i * g i :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun i ↦ by nlinarith [sq_nonneg (f i - g i)]) ((hf2.add hg2).mul_left (1 / 2))
    have hcs_fg : ∑' i, f i * g i ≤
        (∑' i, (f i) ^ 2) ^ (1 / 2 : ℝ) * (∑' i, (g i) ^ 2) ^ (1 / 2 : ℝ) := by
      have hf_nn : ∀ i, 0 ≤ f i := fun _ ↦ abs_nonneg _
      have hg_nn : ∀ i, 0 ≤ g i := fun _ ↦ abs_nonneg _
      have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two hf_nn hg_nn (by simpa using hf2) (by simpa using hg2)
      simpa only [Real.rpow_two, one_div, abs_of_nonneg (hf_nn _), abs_of_nonneg (hg_nn _)] using
        hcs
    have htsum_f : ∑' i, (f i) ^ 2 = b.spectralNormSq ev (-1) v := by
      rw [HilbertBasis.spectralNormSq_def]; exact tsum_congr hf_sq
    have htsum_g : ∑' i, (g i) ^ 2 = ‖w‖ ^ 2 := by
      rw [← hu_energy, HilbertBasis.spectralNormSq_def]; exact tsum_congr hg_sq
    have habs_le : ⟪v, (u : H)⟫ ≤ ∑' i, f i * g i := by
      rw [hparseval]
      exact ((b.summable_inner_mul_inner v (u : H)).congr fun i ↦ by
        rw [real_inner_comm (b i), ← b.repr_apply_apply, ← b.repr_apply_apply]).tsum_le_tsum
        (fun i ↦ (le_abs_self _).trans_eq (hprod_eq i)) hfg_summ
    rw [htsum_f, htsum_g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg w), ← HilbertBasis.spectralNorm_def] at hcs_fg
    exact habs_le.trans hcs_fg
  rw [← hnorm_sq] at hinner_le
  nlinarith [norm_nonneg w, b.spectralNorm_nonneg ev (-1) v]

/-- **Duality stability (`β = 0`) for the sine wave error**:
$\|S_h(t) P_h v - S(t) v\| \le 2 \|v\|_{H^{-1}}$ without any inverse inequality. -/
theorem norm_discreteSin_proj_sub_spectralSin_le_zero {c : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (henergy : ∀ u : V, b.InSpectralSpace ev 1 (u : H) ∧ b.spectralNormSq ev 1 (u : H) = ⟪Λh u, u⟫)
    (t : ℝ) (v : H) :
    ‖(discreteSin Λh hsym t (V.orthogonalProjectionOnto v) : H) - b.spectralSin ev t v‖ ≤
      2 * b.spectralNorm ev (-1) v := by
  have h1 : ‖(discreteSin Λh hsym t (V.orthogonalProjectionOnto v) : H)‖ ≤
      b.spectralNorm ev (-1) v := by
    change ‖discreteSin Λh hsym t (V.orthogonalProjectionOnto v)‖ ≤ _
    rw [← discreteSinNorm_comp_posPow_neg_half Λh hsym hpos t, ContinuousLinearMap.comp_apply]
    exact ((discreteSinNorm Λh hsym t).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_discreteSinNorm_le Λh hsym t)).trans
        (norm_posPow_neg_half_proj_le b ev V Λh hsym hc hev hpos henergy v))
  have h2 : ‖b.spectralSin ev t v‖ ≤ b.spectralNorm ev (-1) v := by
    have hv_m1 : b.InSpectralSpace ev (-1) v :=
      b.inSpectralSpace_of_le hc hev (by norm_num : (-1 : ℝ) ≤ 0) (b.inSpectralSpace_zero_exp ev v)
    have hs := b.spectralNorm_spectralSin_le (fun i ↦ hc.trans_le (hev i)) (-1) t hv_m1
    rwa [show (-1 : ℝ) + 1 = 0 by norm_num, b.spectralNorm_zero_exp] at hs
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Zero-order stability (`β = 0`) for the cosine wave error**:
$\|C_h(t) P_h v - C(t) v\| \le 2 \|v\|$. -/
theorem norm_discreteCos_proj_sub_spectralCos_le_zero (t : ℝ) (v : H) :
    ‖(discreteCos Λh hsym t (V.orthogonalProjectionOnto v) : H) - b.spectralCos ev t v‖ ≤
      2 * ‖v‖ := by
  have h1 : ‖(discreteCos Λh hsym t (V.orthogonalProjectionOnto v) : H)‖ ≤ ‖v‖ := by
    change ‖discreteCos Λh hsym t (V.orthogonalProjectionOnto v)‖ ≤ ‖v‖
    exact ((discreteCos Λh hsym t).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_discreteCos_le Λh hsym t)).trans
        (V.norm_orthogonalProjectionOnto_apply_le v))
  have h2 : ‖b.spectralCos ev t v‖ ≤ ‖v‖ :=
    ((b.spectralCos ev t).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (b.norm_spectralCos_le ev t))
  exact (norm_sub_le _ _).trans (by linarith)

end DualityStability

/-! ### Baker (1976) Duhamel–IBP Smooth-Data Error Estimates (`β = 3`) -/

section BakerDuhamelSmoothError

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
variable (V : Submodule ℝ H) [FiniteDimensional ℝ V]
variable (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)

/-- **Baker (1976) Duhamel–integration-by-parts representation**: for any smooth exact wave
trajectory $u(s) = \Lambda^{-1} w(s)$ with $u''(s) = -w(s)$ and discrete wave trajectory $u_h(s)$
with $u_h''(s) + \Lambda_h u_h(s) = 0$ matching initial velocity $u_h'(0) = P_h u'(0)$, the Ritz
remainder $\theta(s) = u_h(s) - \Lambda_h^{-1} P_h w(s)$ satisfies
$$\theta(t) = C_h(t)\,\theta(0) - \int_0^t C_h(t - s)\,P_h\bigl(\Lambda_h^{-1} P_h w'(s) -
\Lambda^{-1} w'(s)\bigr)\,\mathrm{d}s.$$ -/
theorem baker_duhamel_ibp {c : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    {w w' : ℝ → H} {uh uh' : ℝ → V}
    (hw : ∀ s, HasDerivAt w (w' s) s) (hw'_cont : Continuous w')
    (hu' : ∀ s, HasDerivAt
      (fun τ ↦ b.spectralPow ev (-1)
        (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w' τ))
      (-w s) s)
    (huh : ∀ s, HasDerivAt uh (uh' s) s)
    (huh' : ∀ s, HasDerivAt uh' (-(Λh (uh s))) s)
    (h0_vel : uh' 0 = V.orthogonalProjectionOnto
      (b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w' 0)))
    (t : ℝ) :
    let A : H →L[ℝ] V := (Λh.posPow hsym (-1)).comp V.orthogonalProjectionOnto
    let B : H →L[ℝ] H :=
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
    uh t - A (w t) =
      discreteCos Λh hsym t (uh 0 - A (w 0)) -
        ∫ s in (0 : ℝ)..t,
          discreteCos Λh hsym (t - s) (V.orthogonalProjectionOnto ((A (w' s) : H) - B (w' s))) := by
  intro A B
  let G : ℝ → V := fun s ↦
    discreteCos Λh hsym (t - s) (uh s - A (w s)) +
      discreteSin Λh hsym (t - s) (uh' s - V.orthogonalProjectionOnto (B (w' s)))
  let g : ℝ → V := fun s ↦
    -(discreteCos Λh hsym (t - s) (V.orthogonalProjectionOnto ((A (w' s) : H) - B (w' s))))
  have hΛA : ∀ z : H, Λh (A z) = V.orthogonalProjectionOnto z := fun z ↦ by
    change (Λh.comp (Λh.posPow hsym (-1))) (V.orthogonalProjectionOnto z) = _
    rw [comp_posPow_neg_one Λh hsym hpos, ContinuousLinearMap.id_apply]
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (g s) s := fun s _ ↦ by
    have hts : HasDerivAt (fun τ ↦ t - τ) (-1) s := (hasDerivAt_id s).const_sub t
    have hC_ts := ((hasDerivAt_discreteCos Λh hsym hpos (t - s)).scomp s hts).congr_deriv
      (by simp : (-1 : ℝ) • -(Λh.comp (discreteSin Λh hsym (t - s))) =
        Λh.comp (discreteSin Λh hsym (t - s)))
    have hS_ts := ((hasDerivAt_discreteSin Λh hsym (t - s)).scomp s hts).congr_deriv
      (by simp : (-1 : ℝ) • discreteCos Λh hsym (t - s) = -(discreteCos Λh hsym (t - s)))
    have hθ := (huh s).sub (A.hasFDerivAt.comp_hasDerivAt s (hw s))
    have hψ := ((huh' s).sub
      (V.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt s (hu' s))).congr_deriv
      (by simp [map_neg, sub_neg_eq_add] :
        -(Λh (uh s)) - V.orthogonalProjectionOnto (-w s) =
          -(Λh (uh s)) + V.orthogonalProjectionOnto (w s))
    have hadd := (hC_ts.clm_apply hθ).add (hS_ts.clm_apply hψ)
    have hcomm : Λh (discreteSin Λh hsym (t - s) (uh s - A (w s))) =
        discreteSin Λh hsym (t - s) (Λh (uh s) - V.orthogonalProjectionOnto (w s)) := by
      have hc1 : Λh.comp (discreteSin Λh hsym (t - s)) =
          (discreteSin Λh hsym (t - s)).comp Λh := calc
        Λh.comp (discreteSin Λh hsym (t - s))
          = (Λh.posPow hsym 1).comp (discreteSin Λh hsym (t - s)) := by rw [Λh.posPow_one hsym]
        _ = (discreteSin Λh hsym (t - s)).comp (Λh.posPow hsym 1) := by
            simpa only [ContinuousLinearMap.mul_def] using
              (commute_discreteSin_posPow Λh hsym (t - s) 1).eq.symm
        _ = (discreteSin Λh hsym (t - s)).comp Λh := by rw [Λh.posPow_one hsym]
      calc Λh (discreteSin Λh hsym (t - s) (uh s - A (w s)))
          = (Λh.comp (discreteSin Λh hsym (t - s))) (uh s - A (w s)) := rfl
        _ = discreteSin Λh hsym (t - s) (Λh (uh s - A (w s))) := by rw [hc1]; rfl
        _ = discreteSin Λh hsym (t - s) (Λh (uh s) - V.orthogonalProjectionOnto (w s)) := by
            rw [map_sub, hΛA]
    have hproj : V.orthogonalProjectionOnto ((A (w' s) : H) - B (w' s)) =
        A (w' s) - V.orthogonalProjectionOnto (B (w' s)) := by
      rw [map_sub, V.orthogonalProjectionOnto_mem_subspace_eq_self]
    refine hadd.congr_deriv ?_
    change (Λh (discreteSin Λh hsym (t - s) (uh s - A (w s))) +
        discreteCos Λh hsym (t - s) (uh' s - A (w' s))) +
      (-(discreteCos Λh hsym (t - s) (uh' s - V.orthogonalProjectionOnto (B (w' s)))) +
        discreteSin Λh hsym (t - s) (-(Λh (uh s)) + V.orthogonalProjectionOnto (w s))) = g s
    rw [hcomm, show g s = -(discreteCos Λh hsym (t - s) (A (w' s) -
      V.orthogonalProjectionOnto (B (w' s)))) from by rw [← hproj]]
    simp only [map_sub, map_add, map_neg]; abel
  have hg_cont : Continuous g :=
    (((continuous_discreteCos Λh hsym).comp (continuous_const.sub continuous_id)).clm_apply
      (V.orthogonalProjectionOnto.continuous.comp
        ((V.subtypeL.continuous.comp (A.continuous.comp hw'_cont)).sub
          (B.continuous.comp hw'_cont)))).neg
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable 0 t)
  have hGt : G t = uh t - A (w t) := by simp [G]
  have hG0 : G 0 = discreteCos Λh hsym t (uh 0 - A (w 0)) := by
    dsimp only [G, B]; rw [sub_zero, h0_vel, sub_self, map_zero, add_zero]
  rw [hGt, hG0, show ∫ s in (0 : ℝ)..t, g s =
      -(∫ s in (0 : ℝ)..t, discreteCos Λh hsym (t - s)
        (V.orthogonalProjectionOnto ((A (w' s) : H) - B (w' s)))) from
    intervalIntegral.integral_neg] at hftc
  exact (eq_add_of_sub_eq hftc.symm).trans (by abel)

private lemma spectralPow_neg_one_spectralPowApply_one {c : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    {x : H} (hx : b.InSpectralSpace ev (2 * 1) x) :
    b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
      (b.spectralPowApply (fun i ↦ hc.le.trans (hev i)) 1 x hx) = x := by
  apply b.repr.injective; ext i
  rw [b.repr_spectralPow, b.repr_spectralPowApply, ← mul_assoc,
    ← Real.rpow_add (hc.trans_le (hev i)), neg_add_cancel, Real.rpow_zero, one_mul]

private lemma spectralPow_neg_one_comm_spectralCos {c : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (t : ℝ) (x : H) :
    b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
      (b.spectralCos ev t x) =
      b.spectralCos ev t
        (b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) x) := by
  apply b.repr.injective; ext i; simp only [b.repr_spectralPow, b.repr_spectralCos]; ring

private lemma spectralPow_neg_one_comm_spectralSin {c : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (t : ℝ) (x : H) :
    b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
      (b.spectralSin ev t x) =
      b.spectralSin ev t
        (b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) x) := by
  apply b.repr.injective; ext i; simp only [b.repr_spectralPow, b.repr_spectralSin]; ring

private lemma norm_baker_error_le {c C_R h M₀ M₁ : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hCR : 0 ≤ C_R)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {w w' : ℝ → H} {uh : ℝ → V} {t : ℝ} (ht : 0 ≤ t)
    (hibp : uh t - Λh.posPow hsym (-1) (V.orthogonalProjectionOnto (w t)) =
      discreteCos Λh hsym t
        (uh 0 - Λh.posPow hsym (-1) (V.orthogonalProjectionOnto (w 0))) -
      ∫ s in (0 : ℝ)..t, discreteCos Λh hsym (t - s)
        (V.orthogonalProjectionOnto
          (((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto (w' s)) : V) : H) -
            b.spectralPow ev (-1)
              (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w' s))))
    (h0_init : uh 0 = V.orthogonalProjectionOnto
      (b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w 0)))
    (hwt : ‖w t‖ ≤ M₀) (hw0 : ‖w 0‖ ≤ M₀) (hw' : ∀ s, ‖w' s‖ ≤ M₁) :
    ‖(uh t : H) -
        b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w t)‖ ≤
      C_R * (2 * M₀ + t * M₁) * h ^ 2 := by
  let A : H →L[ℝ] V := (Λh.posPow hsym (-1)).comp V.orthogonalProjectionOnto
  let B : H →L[ℝ] H :=
    b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
  have hC_proj_ritz (τ : ℝ) (z : H) (M : ℝ) (hz : ‖z‖ ≤ M) :
      ‖discreteCos Λh hsym τ (V.orthogonalProjectionOnto ((A z : H) - B z))‖ ≤ C_R * h ^ 2 * M :=
    ((discreteCos Λh hsym τ).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_discreteCos_le Λh hsym τ)).trans
        ((V.norm_orthogonalProjectionOnto_apply_le _).trans
          ((hritz z).trans (mul_le_mul_of_nonneg_left hz (by positivity)))))
  have hsplit : (uh t : H) - B (w t) =
      ((A (w t) : H) - B (w t)) + ((uh t - A (w t) : V) : H) := by simp
  rw [hsplit]
  have hterm1 : ‖(A (w t) : H) - B (w t)‖ ≤ C_R * h ^ 2 * M₀ :=
    (hritz (w t)).trans (mul_le_mul_of_nonneg_left hwt (by positivity))
  have hterm2 : ‖discreteCos Λh hsym t (uh 0 - A (w 0))‖ ≤ C_R * h ^ 2 * M₀ := by
    have hinit : uh 0 - A (w 0) = -(V.orthogonalProjectionOnto ((A (w 0) : H) - B (w 0))) := by
      rw [h0_init, map_sub, V.orthogonalProjectionOnto_mem_subspace_eq_self, neg_sub]
    rw [hinit, map_neg, norm_neg]; exact hC_proj_ritz t (w 0) M₀ hw0
  have hterm3 : ‖∫ s in (0 : ℝ)..t,
      discreteCos Λh hsym (t - s) (V.orthogonalProjectionOnto ((A (w' s) : H) - B (w' s)))‖ ≤
      C_R * h ^ 2 * M₁ * t := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := C_R * h ^ 2 * M₁) fun s _ ↦ hC_proj_ritz (t - s) (w' s) M₁ (hw' s)
    rwa [sub_zero, abs_of_nonneg ht] at hbd
  have hθ_le : ‖((uh t - A (w t) : V) : H)‖ ≤ C_R * h ^ 2 * M₀ + C_R * h ^ 2 * M₁ * t := by
    change ‖uh t - Λh.posPow hsym (-1) (V.orthogonalProjectionOnto (w t))‖ ≤ _
    rw [hibp]; exact (norm_sub_le _ _).trans (add_le_add hterm2 hterm3)
  exact (norm_add_le _ _).trans (by linarith)

/-- **Baker (1976) $O(h^2)$ smooth-data cosine wave error estimate ($u \in H^3$)**:
for $t \ge 0$, $\|C_h(t) P_h u - C(t) u\| \le C_R (2 / \sqrt{c} + t)\, h^2 \|u\|_{H^3}$. -/
theorem norm_discreteCos_proj_sub_spectralCos_le_hsq {c C_R h : ℝ} (hc : 0 < c)
    (hev : ∀ i, c ≤ ev i) (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (hCR : 0 ≤ C_R)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) {u : H} (hu : b.InSpectralSpace ev 3 u) :
    ‖(discreteCos Λh hsym t (V.orthogonalProjectionOnto u) : H) - b.spectralCos ev t u‖ ≤
      C_R * (2 / Real.sqrt c + t) * h ^ 2 * b.spectralNorm ev 3 u := by
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hev i)
  have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ (hev_pos i).le
  have hu2 : b.InSpectralSpace ev (2 * 1) u :=
    b.inSpectralSpace_of_le hc hev (by norm_num : (2 * 1 : ℝ) ≤ 3) hu
  let w0 : H := b.spectralPowApply hev_nn 1 u hu2
  have hterm3 (i : ι) :
      (ev i) ^ (1 : ℝ) * (b.repr w0 i) ^ 2 = (ev i) ^ (3 : ℝ) * (b.repr u i) ^ 2 := by
    rw [b.repr_spectralPowApply, mul_pow, Real.rpow_one, ← mul_assoc,
      show (ev i) ^ (3 : ℝ) = ev i * (ev i) ^ 2 by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring]
  have hw0_1 : b.InSpectralSpace ev 1 w0 := by
    rw [HilbertBasis.inSpectralSpace_iff] at hu ⊢; exact hu.congr fun i ↦ (hterm3 i).symm
  have hw0_norm1 : b.spectralNorm ev 1 w0 = b.spectralNorm ev 3 u := by
    rw [HilbertBasis.spectralNorm_def, HilbertBasis.spectralNorm_def,
      HilbertBasis.spectralNormSq_def, HilbertBasis.spectralNormSq_def]
    congr 1; exact tsum_congr hterm3
  let w0_half : H :=
    b.spectralPowApply hev_nn (1 / 2) w0 (by simpa [mul_one_div_cancel] using hw0_1)
  let B : H →L[ℝ] H :=
    b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
  let w : ℝ → H := fun s ↦ b.spectralCos ev s w0
  let w' : ℝ → H := fun s ↦ -(b.spectralSinNorm ev s w0_half)
  have hBw0 : B w0 = u := spectralPow_neg_one_spectralPowApply_one b ev hc hev hu2
  have hBw' : ∀ τ : ℝ, B (w' τ) = -(b.spectralSin ev τ w0) := fun τ ↦ by
    apply b.repr.injective; ext i
    have hω : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
    simp only [B, w', w0_half, map_neg, lp.coeFn_neg, Pi.neg_apply, b.repr_spectralPow,
      b.repr_spectralSinNorm, b.repr_spectralPowApply, b.repr_spectralSin]
    rw [Real.rpow_neg_one, ← Real.sqrt_eq_rpow, mul_sinc_mul_eq_sin_div hω]
    field_simp [hω, (hev_pos i).ne']; rw [Real.sq_sqrt (hev_nn i)]
  have hibp := baker_duhamel_ibp b ev V Λh hsym hc hev hpos (w := w) (w' := w')
    (uh := fun s ↦ discreteCos Λh hsym s (V.orthogonalProjectionOnto u))
    (uh' := fun s ↦ -(Λh (discreteSin Λh hsym s (V.orthogonalProjectionOnto u))))
    (fun s ↦ b.hasDerivAt_spectralCos_apply hev_nn s hw0_1)
    (b.continuous_spectralSinNorm_apply ev w0_half).neg
    (fun s ↦ by
      simp_rw [show ∀ τ, b.spectralPow ev (-1)
        (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w' τ) =
        -(b.spectralSin ev τ w0) from hBw']
      exact (b.hasDerivAt_spectralSin_apply ev s w0).neg)
    (fun s ↦ hasDerivAt_discreteCos_apply Λh hsym hpos s _)
    (fun s ↦ (Λh.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_discreteSin_apply Λh hsym s _)).neg)
    (by
      change -(Λh (discreteSin Λh hsym 0 (V.orthogonalProjectionOnto u))) =
        V.orthogonalProjectionOnto (B (w' 0))
      rw [hBw' 0]; simp) t
  have hw0_le : ‖w0‖ ≤ (1 / Real.sqrt c) * b.spectralNorm ev 3 u := by
    have hle := b.spectralNorm_le_of_le hc hev (by norm_num : (2 : ℝ) ≤ 3) hu
    rw [show ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hc.le,
      ← Real.sqrt_eq_rpow, inv_eq_one_div] at hle
    simpa [w0, b.norm_spectralPowApply hev_nn 1 u hu2] using hle
  have hw_le (s : ℝ) : ‖w s‖ ≤ (1 / Real.sqrt c) * b.spectralNorm ev 3 u :=
    ((b.spectralCos ev s).le_opNorm w0).trans
      ((mul_le_of_le_one_left (norm_nonneg w0) (b.norm_spectralCos_le ev s)).trans hw0_le)
  have hw'_le (s : ℝ) : ‖w' s‖ ≤ b.spectralNorm ev 3 u := by
    rw [show w' s = -(b.spectralSinNorm ev s w0_half) from rfl, norm_neg]
    refine ((b.spectralSinNorm ev s).le_opNorm w0_half).trans
      ((mul_le_of_le_one_left (norm_nonneg w0_half) (b.norm_spectralSinNorm_le ev s)).trans_eq ?_)
    rw [b.norm_spectralPowApply hev_nn (1 / 2) w0 (by simpa [mul_one_div_cancel] using hw0_1),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, hw0_norm1]
  have hbound := norm_baker_error_le b ev V Λh hsym hc hev hCR hritz (w := w) (w' := w')
    (uh := fun s ↦ discreteCos Λh hsym s (V.orthogonalProjectionOnto u)) ht hibp
    (by
      change discreteCos Λh hsym 0 (V.orthogonalProjectionOnto u) =
        V.orthogonalProjectionOnto (B (w 0))
      simp [w, hBw0])
    (hw_le t) (hw_le 0) hw'_le
  have hBwt : B (w t) = b.spectralCos ev t u := by
    rw [show B (w t) = b.spectralCos ev t (B w0) from
      spectralPow_neg_one_comm_spectralCos b ev hc hev t w0, hBw0]
  rw [show b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w t) =
    b.spectralCos ev t u from hBwt] at hbound
  exact hbound.trans_eq (by ring)

/-- **Baker (1976) $O(h^2)$ smooth-data sine wave error estimate ($v \in H^2$)**:
for $t \ge 0$, $\|S_h(t) P_h v - S(t) v\| \le C_R (2 / \sqrt{c} + t)\, h^2 \|v\|_{H^2}$. -/
theorem norm_discreteSin_proj_sub_spectralSin_le_hsq {c C_R h : ℝ} (hc : 0 < c)
    (hev : ∀ i, c ≤ ev i) (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫) (hCR : 0 ≤ C_R)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) {v : H} (hv : b.InSpectralSpace ev 2 v) :
    ‖(discreteSin Λh hsym t (V.orthogonalProjectionOnto v) : H) - b.spectralSin ev t v‖ ≤
      C_R * (2 / Real.sqrt c + t) * h ^ 2 * b.spectralNorm ev 2 v := by
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hev i)
  have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ (hev_pos i).le
  have hv1 : b.InSpectralSpace ev 1 v :=
    b.inSpectralSpace_of_le hc hev (by norm_num : (1 : ℝ) ≤ 2) hv
  let z0 : H := b.spectralPowApply hev_nn 1 v (by simpa using hv)
  let B : H →L[ℝ] H :=
    b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num))
  let w : ℝ → H := fun s ↦ b.spectralSin ev s z0
  let w' : ℝ → H := fun s ↦ b.spectralCos ev s z0
  have hBz0 : B z0 = v := spectralPow_neg_one_spectralPowApply_one b ev hc hev (by simpa using hv)
  have hBw' : ∀ τ : ℝ, B (w' τ) = b.spectralCos ev τ v := fun τ ↦ by
    rw [show B (w' τ) = b.spectralCos ev τ (B z0) from
      spectralPow_neg_one_comm_spectralCos b ev hc hev τ z0, hBz0]
  have hsin_eq : ∀ s : ℝ,
      b.spectralSinNorm ev s (b.spectralPowApply hev_nn (1 / 2) v
        (by simpa [mul_one_div_cancel] using hv1)) = w s := fun s ↦ by
    apply b.repr.injective; ext i
    have hω : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
    simp only [w, z0, b.repr_spectralSinNorm, b.repr_spectralPowApply, b.repr_spectralSin]
    rw [← Real.sqrt_eq_rpow, Real.rpow_one, mul_sinc_mul_eq_sin_div hω]
    field_simp [hω]; rw [Real.sq_sqrt (hev_nn i)]; ring
  have hibp := baker_duhamel_ibp b ev V Λh hsym hc hev hpos (w := w) (w' := w')
    (uh := fun s ↦ discreteSin Λh hsym s (V.orthogonalProjectionOnto v))
    (uh' := fun s ↦ discreteCos Λh hsym s (V.orthogonalProjectionOnto v))
    (fun s ↦ b.hasDerivAt_spectralSin_apply ev s z0)
    (b.continuous_spectralCos_apply ev z0)
    (fun s ↦ by
      simp_rw [show ∀ τ, b.spectralPow ev (-1)
        (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w' τ) =
        b.spectralCos ev τ v from hBw']
      rw [← hsin_eq s]; exact b.hasDerivAt_spectralCos_apply hev_nn s hv1)
    (fun s ↦ hasDerivAt_discreteSin_apply Λh hsym s _)
    (fun s ↦ hasDerivAt_discreteCos_apply Λh hsym hpos s _)
    (by
      change discreteCos Λh hsym 0 (V.orthogonalProjectionOnto v) =
        V.orthogonalProjectionOnto (B (w' 0))
      rw [hBw' 0]; simp) t
  have hz0_norm : ‖z0‖ = b.spectralNorm ev 2 v := by
    simpa [z0] using b.norm_spectralPowApply hev_nn 1 v (by simpa using hv)
  have hw_le (s : ℝ) : ‖w s‖ ≤ (1 / Real.sqrt c) * b.spectralNorm ev 2 v :=
    ((b.spectralSin ev s).le_opNorm z0).trans
      ((mul_le_mul_of_nonneg_right (b.norm_spectralSin_le_inv_sqrt hc hev s)
        (norm_nonneg z0)).trans_eq (by rw [hz0_norm]))
  have hw'_le (s : ℝ) : ‖w' s‖ ≤ b.spectralNorm ev 2 v :=
    ((b.spectralCos ev s).le_opNorm z0).trans
      ((mul_le_of_le_one_left (norm_nonneg z0) (b.norm_spectralCos_le ev s)).trans_eq hz0_norm)
  have hbound := norm_baker_error_le b ev V Λh hsym hc hev hCR hritz (w := w) (w' := w')
    (uh := fun s ↦ discreteSin Λh hsym s (V.orthogonalProjectionOnto v)) ht hibp
    (by
      change discreteSin Λh hsym 0 (V.orthogonalProjectionOnto v) =
        V.orthogonalProjectionOnto (B (w 0))
      simp [w])
    (hw_le t) (hw_le 0) hw'_le
  have hBwt : B (w t) = b.spectralSin ev t v := by
    rw [show B (w t) = b.spectralSin ev t (B z0) from
      spectralPow_neg_one_comm_spectralSin b ev hc hev t z0, hBz0]
  rw [show b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) (w t) =
    b.spectralSin ev t v from hBwt] at hbound
  exact hbound.trans_eq (by ring)

end BakerDuhamelSmoothError

/-! ### General Spectral Frequency-Cutoff Interpolation (`μ = h^{-4/3}`) -/

section FrequencyCutoffInterpolation

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma spectralNorm_le_of_term_le (b : HilbertBasis ι ℝ H) {ev : ι → ℝ}
    (hev_nn : ∀ i, 0 ≤ ev i) {β₁ β₂ C : ℝ} (hC : 0 ≤ C) {x y : H}
    (hy : b.InSpectralSpace ev β₂ y)
    (hterm : ∀ i, (ev i) ^ β₁ * (b.repr x i) ^ 2 ≤ C ^ 2 * ((ev i) ^ β₂ * (b.repr y i) ^ 2)) :
    b.InSpectralSpace ev β₁ x ∧ b.spectralNorm ev β₁ x ≤ C * b.spectralNorm ev β₂ y := by
  have hy_sum : Summable fun i ↦ (ev i) ^ β₂ * (b.repr y i) ^ 2 :=
    (HilbertBasis.inSpectralSpace_iff b ev β₂ y).mp hy
  have hx_sum : Summable fun i ↦ (ev i) ^ β₁ * (b.repr x i) ^ 2 :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev_nn i) _) (sq_nonneg _))
      hterm (hy_sum.mul_left (C ^ 2))
  refine ⟨(HilbertBasis.inSpectralSpace_iff b ev β₁ x).mpr hx_sum,
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (b.spectralNorm_nonneg _ _ _)) ?_⟩
  rw [b.spectralNorm_sq hev_nn, mul_pow, b.spectralNorm_sq hev_nn,
    HilbertBasis.spectralNormSq_def, HilbertBasis.spectralNormSq_def, ← tsum_mul_left]
  exact hx_sum.tsum_le_tsum hterm (hy_sum.mul_left (C ^ 2))

/-- **Spectral frequency-cutoff interpolation** (at spectral cutoff $\mu = h^{-4/3}$): if a bounded
operator $E : H \to_L H$ satisfies $\|E v\| \le M_0 \|v\|_{H^{r_0}}$ on $H^{r_0}$ and
$\|E v\| \le M_1 h^2 \|v\|_{H^{r_0 + 3}}$ on $H^{r_0 + 3}$, then for every $\theta \in [0, 1]$ and
$v \in H^{r_0 + 3\theta}$,
$$\|E v\| \le (M_0 + M_1)\, h^{2\theta}\, \|v\|_{H^{r_0 + 3\theta}}.$$ -/
theorem spectral_cutoff_interp_le (b : HilbertBasis ι ℝ H) {ev : ι → ℝ} (hev : ∀ i, 0 < ev i)
    (E : H →L[ℝ] H) {r₀ M₀ M₁ h θ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hh : 0 < h)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h0 : ∀ v : H, b.InSpectralSpace ev r₀ v → ‖E v‖ ≤ M₀ * b.spectralNorm ev r₀ v)
    (h1 : ∀ v : H, b.InSpectralSpace ev (r₀ + 3) v →
      ‖E v‖ ≤ M₁ * h ^ 2 * b.spectralNorm ev (r₀ + 3) v)
    {v : H} (hv : b.InSpectralSpace ev (r₀ + 3 * θ) v) :
    ‖E v‖ ≤ (M₀ + M₁) * h ^ (2 * θ) * b.spectralNorm ev (r₀ + 3 * θ) v := by
  classical
  have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ (hev i).le
  set μ : ℝ := h ^ (-(4 / 3 : ℝ))
  have hμ : 0 < μ := Real.rpow_pos_of_pos hh _
  let fLow : ι → ℝ := fun i ↦ if ev i ≤ μ then 1 else 0
  let fHigh : ι → ℝ := fun i ↦ if ev i ≤ μ then 0 else 1
  have hfLow : ∃ C, ∀ i, |fLow i| ≤ C := ⟨1, fun i ↦ by dsimp [fLow]; split_ifs <;> norm_num⟩
  have hfHigh : ∃ C, ∀ i, |fHigh i| ≤ C := ⟨1, fun i ↦ by dsimp [fHigh]; split_ifs <;> norm_num⟩
  let vLow : H := b.spectralMultiplier fLow hfLow v
  let vHigh : H := b.spectralMultiplier fHigh hfHigh v
  have hv_split : v = vLow + vHigh := by
    apply b.repr.injective; ext i
    simp only [vLow, vHigh, map_add, lp.coeFn_add, Pi.add_apply, b.repr_spectralMultiplier,
      fLow, fHigh]
    split_ifs <;> ring
  have hsq_rpow (a : ℝ) : (μ ^ (a / 2)) ^ 2 = μ ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  obtain ⟨hvLow_mem, hvLow_norm⟩ := spectralNorm_le_of_term_le b hev_nn
    (Real.rpow_nonneg hμ.le (3 * (1 - θ) / 2)) hv (x := vLow) fun i ↦ by
    rw [hsq_rpow]; simp only [vLow, b.repr_spectralMultiplier, fLow]
    split_ifs with hle
    · rw [one_mul,
        show (ev i) ^ (r₀ + 3) = (ev i) ^ (3 * (1 - θ)) * (ev i) ^ (r₀ + 3 * θ) by
          rw [← Real.rpow_add (hev i)]; congr 1; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hev_nn i) hle (by linarith : (0 : ℝ) ≤ 3 * (1 - θ)))
        (mul_nonneg (Real.rpow_nonneg (hev_nn i) _) (sq_nonneg _))
    · simp only [zero_mul, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hμ.le _)
        (mul_nonneg (Real.rpow_nonneg (hev_nn i) _) (sq_nonneg _))
  obtain ⟨hvHigh_mem, hvHigh_norm⟩ := spectralNorm_le_of_term_le b hev_nn
    (Real.rpow_nonneg hμ.le (-(3 * θ) / 2)) hv (x := vHigh) fun i ↦ by
    rw [hsq_rpow]; simp only [vHigh, b.repr_spectralMultiplier, fHigh]
    split_ifs with hle
    · simp only [zero_mul, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hμ.le _)
        (mul_nonneg (Real.rpow_nonneg (hev_nn i) _) (sq_nonneg _))
    · rw [one_mul,
        show (ev i) ^ r₀ = (ev i) ^ (-(3 * θ)) * (ev i) ^ (r₀ + 3 * θ) by
          rw [← Real.rpow_add (hev i)]; congr 1; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hμ (not_le.mp hle).le (by linarith : -(3 * θ) ≤ 0))
        (mul_nonneg (Real.rpow_nonneg (hev_nn i) _) (sq_nonneg _))
  have hpow_low : h ^ 2 * μ ^ (3 * (1 - θ) / 2) = h ^ (2 * θ) := by
    rw [← Real.rpow_natCast h 2, Nat.cast_ofNat, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    congr 1; ring
  have hpow_high : μ ^ (-(3 * θ) / 2) = h ^ (2 * θ) := by
    rw [← Real.rpow_mul hh.le]; congr 1; ring
  have hE_low : ‖E vLow‖ ≤ M₁ * h ^ (2 * θ) * b.spectralNorm ev (r₀ + 3 * θ) v :=
    (h1 vLow hvLow_mem).trans <| calc
      M₁ * h ^ 2 * b.spectralNorm ev (r₀ + 3) vLow
        ≤ M₁ * h ^ 2 * (μ ^ (3 * (1 - θ) / 2) * b.spectralNorm ev (r₀ + 3 * θ) v) :=
          mul_le_mul_of_nonneg_left hvLow_norm (by positivity)
      _ = M₁ * (h ^ 2 * μ ^ (3 * (1 - θ) / 2)) * b.spectralNorm ev (r₀ + 3 * θ) v := by ring
      _ = M₁ * h ^ (2 * θ) * b.spectralNorm ev (r₀ + 3 * θ) v := by rw [hpow_low]
  have hE_high : ‖E vHigh‖ ≤ M₀ * h ^ (2 * θ) * b.spectralNorm ev (r₀ + 3 * θ) v :=
    (h0 vHigh hvHigh_mem).trans <| calc
      M₀ * b.spectralNorm ev r₀ vHigh
        ≤ M₀ * (μ ^ (-(3 * θ) / 2) * b.spectralNorm ev (r₀ + 3 * θ) v) :=
          mul_le_mul_of_nonneg_left hvHigh_norm hM₀
      _ = M₀ * h ^ (2 * θ) * b.spectralNorm ev (r₀ + 3 * θ) v := by rw [hpow_high]; ring
  calc ‖E v‖ = ‖E vLow + E vHigh‖ := by rw [hv_split, map_add]
    _ ≤ ‖E vLow‖ + ‖E vHigh‖ := norm_add_le _ _
    _ ≤ (M₀ + M₁) * h ^ (2 * θ) * b.spectralNorm ev (r₀ + 3 * θ) v := by linarith

end FrequencyCutoffInterpolation

/-! ### Fractional-Regularity Semidiscrete Wave Error Theorems (`β ∈ [0, 3]` and `β ∈ [1, 4]`) -/

section FractionalWaveErrors

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
variable (V : Submodule ℝ H) [FiniteDimensional ℝ V]
variable (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)

/-- **Fractional semidiscrete cosine wave error estimate ($\beta \in [0, 3]$)**:
for $t \ge 0$ and $u \in H^\beta$,
$$\|C_h(t) P_h u - C(t) u\| \le \bigl(2 + C_R(2/\sqrt{c} + t)\bigr)\, h^{2\beta/3}
\|u\|_{H^\beta}.$$ -/
theorem norm_discreteCos_proj_sub_spectralCos_le_rpow {c C_R h β : ℝ} (hc : 0 < c)
    (hev : ∀ i, c ≤ ev i) (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) {u : H}
    (hu : b.InSpectralSpace ev β u) :
    ‖(discreteCos Λh hsym t (V.orthogonalProjectionOnto u) : H) - b.spectralCos ev t u‖ ≤
      (2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * β / 3) * b.spectralNorm ev β u := by
  let E : H →L[ℝ] H :=
    V.subtypeL.comp ((discreteCos Λh hsym t).comp V.orthogonalProjectionOnto) - b.spectralCos ev t
  have hinterp := spectral_cutoff_interp_le b (fun i ↦ hc.trans_le (hev i)) E
    (r₀ := 0) (M₀ := 2) (M₁ := C_R * (2 / Real.sqrt c + t)) (h := h) (θ := β / 3)
    (by norm_num) (by positivity) hh (by linarith) (by linarith)
    (fun w _ ↦ by
      simpa [E, b.spectralNorm_zero_exp] using
        norm_discreteCos_proj_sub_spectralCos_le_zero b ev V Λh hsym t w)
    (fun w hw ↦ by
      have hw' : b.InSpectralSpace ev 3 w := by simpa using hw
      simpa [E] using norm_discreteCos_proj_sub_spectralCos_le_hsq b ev V Λh hsym hc hev hpos
        hCR hritz ht hw')
    (by simpa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hu)
  simpa [E, show 2 * (β / 3) = 2 * β / 3 by ring,
    show (0 : ℝ) + 3 * (β / 3) = β by ring] using hinterp

/-- **Fractional semidiscrete sine wave error estimate ($\beta \in [0, 3]$)**:
for $t \ge 0$ and $v \in H^{\beta - 1}$,
$$\|S_h(t) P_h v - S(t) v\| \le \bigl(2 + C_R(2/\sqrt{c} + t)\bigr)\, h^{2\beta/3}
\|v\|_{H^{\beta - 1}}.$$ -/
theorem norm_discreteSin_proj_sub_spectralSin_le_rpow {c C_R h β : ℝ} (hc : 0 < c)
    (hev : ∀ i, c ≤ ev i) (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (henergy : ∀ u : V, b.InSpectralSpace ev 1 (u : H) ∧ b.spectralNormSq ev 1 (u : H) = ⟪Λh u, u⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) {v : H}
    (hv : b.InSpectralSpace ev (β - 1) v) :
    ‖(discreteSin Λh hsym t (V.orthogonalProjectionOnto v) : H) - b.spectralSin ev t v‖ ≤
      (2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * β / 3) * b.spectralNorm ev (β - 1) v := by
  let E : H →L[ℝ] H :=
    V.subtypeL.comp ((discreteSin Λh hsym t).comp V.orthogonalProjectionOnto) - b.spectralSin ev t
  have hinterp := spectral_cutoff_interp_le b (fun i ↦ hc.trans_le (hev i)) E
    (r₀ := -1) (M₀ := 2) (M₁ := C_R * (2 / Real.sqrt c + t)) (h := h) (θ := β / 3)
    (by norm_num) (by positivity) hh (by linarith) (by linarith)
    (fun w _ ↦ by
      simpa [E] using
        norm_discreteSin_proj_sub_spectralSin_le_zero b ev V Λh hsym hc hev hpos henergy t w)
    (fun w hw ↦ by
      have hw' : b.InSpectralSpace ev 2 w := by
        simpa [show (-1 : ℝ) + 3 = 2 by norm_num] using hw
      simpa [E, show (-1 : ℝ) + 3 = 2 by norm_num] using
        norm_discreteSin_proj_sub_spectralSin_le_hsq b ev V Λh hsym hc hev hpos hCR hritz ht hw')
    (by simpa [show (-1 : ℝ) + 3 * (β / 3) = β - 1 by ring] using hv)
  simpa [E, show 2 * (β / 3) = 2 * β / 3 by ring,
    show (-1 : ℝ) + 3 * (β / 3) = β - 1 by ring] using hinterp

/-- **Fractional semidiscrete wave velocity error with Ritz initial data ($\beta \in [1, 4]$)**:
for $t \ge 0$ and $u \in H^2 \cap H^\beta$ with Ritz initial data
$u_{h,0} = R_h u = \Lambda_h^{-1} P_h (\Lambda u)$, the velocity error
$-\Lambda_h S_h(t) u_{h,0} - (-\Lambda^{1/2} \sin(t\Lambda^{1/2}) u)$ satisfies the
$O(h^{2(\beta - 1)/3})$ bound in terms of $\|u\|_{H^\beta}$. -/
theorem norm_discreteVel_ritz_sub_spectralVel_le_rpow {c C_R h β : ℝ} (hc : 0 < c)
    (hev : ∀ i, c ≤ ev i) (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (henergy : ∀ u : V, b.InSpectralSpace ev 1 (u : H) ∧ b.spectralNormSq ev 1 (u : H) = ⟪Λh u, u⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ1 : 1 ≤ β) (hβ4 : β ≤ 4) {u : H}
    (hu : b.InSpectralSpace ev β u) (hu2 : b.InSpectralSpace ev (2 * 1) u) :
    have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ hc.le.trans (hev i)
    have hsin1 : b.InSpectralSpace ev (2 * (1 / 2)) (b.spectralSinNorm ev t u) := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, b.spectralSinNorm_def]
      exact b.inSpectralSpace_spectralMultiplier hev_nn 1
        ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩ (b.inSpectralSpace_of_le hc hev hβ1 hu)
    ‖(-(Λh (discreteSin Λh hsym t
        (Λh.posPow hsym (-1)
          (V.orthogonalProjectionOnto (b.spectralPowApply hev_nn 1 u hu2))))) : H) -
      (-(b.spectralPowApply hev_nn (1 / 2) (b.spectralSinNorm ev t u) hsin1))‖ ≤
      (2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * (β - 1) / 3) * b.spectralNorm ev β u := by
  intro hev_nn hsin1
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hev i)
  let w : H := b.spectralPowApply hev_nn 1 u hu2
  have hdisc : Λh (discreteSin Λh hsym t (Λh.posPow hsym (-1) (V.orthogonalProjectionOnto w))) =
      discreteSin Λh hsym t (V.orthogonalProjectionOnto w) := by
    have h1 : Λh.comp ((discreteSin Λh hsym t).comp (Λh.posPow hsym (-1))) =
        discreteSin Λh hsym t := calc
      Λh.comp ((discreteSin Λh hsym t).comp (Λh.posPow hsym (-1)))
        = Λh.comp ((Λh.posPow hsym (-1)).comp (discreteSin Λh hsym t)) := by
          congr 1; simpa only [ContinuousLinearMap.mul_def] using
            (commute_discreteSin_posPow Λh hsym t (-1)).eq
      _ = (Λh.comp (Λh.posPow hsym (-1))).comp (discreteSin Λh hsym t) := by
          rw [ContinuousLinearMap.comp_assoc]
      _ = discreteSin Λh hsym t := by
          rw [comp_posPow_neg_one Λh hsym hpos, ContinuousLinearMap.id_comp]
    exact DFunLike.congr_fun h1 (V.orthogonalProjectionOnto w)
  have hcont : b.spectralPowApply hev_nn (1 / 2) (b.spectralSinNorm ev t u) hsin1 =
      b.spectralSin ev t w := by
    apply b.repr.injective; ext i
    have hω : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
    simp only [w, b.repr_spectralPowApply, b.repr_spectralSinNorm, b.repr_spectralSin]
    rw [← Real.sqrt_eq_rpow, Real.rpow_one, mul_sinc_mul_eq_sin_div hω]
    field_simp [hω]; rw [Real.sq_sqrt (hev_nn i)]; ring
  have hw_term (i : ι) :
      (ev i) ^ (β - 1 - 1) * (b.repr w i) ^ 2 = (ev i) ^ β * (b.repr u i) ^ 2 := by
    rw [b.repr_spectralPowApply, mul_pow, Real.rpow_one, ← mul_assoc,
      show (ev i) ^ (β - 1 - 1) * (ev i) ^ 2 = (ev i) ^ β by
        rw [← Real.rpow_natCast, ← Real.rpow_add (hev_pos i)]; congr 1; ring]
  have hw_mem : b.InSpectralSpace ev (β - 1 - 1) w := by
    rw [HilbertBasis.inSpectralSpace_iff] at hu ⊢; exact hu.congr fun i ↦ (hw_term i).symm
  have hw_norm : b.spectralNorm ev (β - 1 - 1) w = b.spectralNorm ev β u := by
    rw [HilbertBasis.spectralNorm_def, HilbertBasis.spectralNorm_def,
      HilbertBasis.spectralNormSq_def, HilbertBasis.spectralNormSq_def]
    congr 1; exact tsum_congr hw_term
  rw [hdisc, hcont,
    show -((discreteSin Λh hsym t (V.orthogonalProjectionOnto w) : V) : H) -
      -(b.spectralSin ev t w) =
      -(((discreteSin Λh hsym t (V.orthogonalProjectionOnto w) : V) : H) - b.spectralSin ev t w) by
      abel, norm_neg, ← hw_norm]
  exact norm_discreteSin_proj_sub_spectralSin_le_rpow b ev V Λh hsym hc hev hpos henergy hCR hh
    hritz ht (by linarith) (by linarith) hw_mem

end FractionalWaveErrors

/-! ### Hilbert–Schmidt Wave Propagator Error Bounds -/

section HilbertSchmidtWaveErrors

variable {ι κ E H : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (htop : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le (c := (∑' a, ENNReal.ofReal (f a)).toReal) hf fun s ↦ ?_
  have h1 : ENNReal.ofReal (∑ a ∈ s, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hf a)]; exact sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h1

omit [CompleteSpace H] in
private lemma sq_hilbertSchmidtNorm_le_of_energy_le (T : E →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ (bE : HilbertBasis (exists_hilbertBasis ℝ E).choose ℝ E),
      T.hilbertSchmidtEnergy bE ≤ ENNReal.ofReal C) :
    T.hilbertSchmidtNorm ^ 2 ≤ C := by
  let bE := (exists_hilbertBasis ℝ E).choose_spec.choose
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ bE]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE bE)).trans_eq (ENNReal.toReal_ofReal hC)

/-- **General Tonelli bound for Hilbert–Schmidt energy from a spectral-scale error bound**:
if $\|T v\| \le K \|v\|_{H^r}$ for all $v \in H^r$ and
$\sum_i \lambda_i^r \|Q^{1/2\dagger} b_i\|^2 < \infty$, then
$E_{b_E}(T \circ Q^{1/2}) \le K^2 \sum_i \lambda_i^r \|Q^{1/2\dagger} b_i\|^2$ in
$\mathbb{R}_{\ge 0}^\infty$, requiring no boundedness restriction on $\Lambda^{r/2}$. -/
theorem hilbertSchmidtEnergy_comp_le_of_spectralNorm (bE : HilbertBasis κ ℝ E)
    (b : HilbertBasis ι ℝ H) {ev : ι → ℝ} (hev : ∀ i, 0 < ev i)
    (T : H →L[ℝ] H) (Qsqrt : E →L[ℝ] H) {r K : ℝ}
    (hT : ∀ v : H, b.InSpectralSpace ev r v → ‖T v‖ ≤ K * b.spectralNorm ev r v)
    (hsumm : Summable fun i : ι ↦ (ev i) ^ r * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :
    (T.comp Qsqrt).hilbertSchmidtEnergy bE ≤
      ENNReal.ofReal (K ^ 2 * ∑' i : ι, (ev i) ^ r *
        ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) := by
  have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ (hev i).le
  have hr_nn : ∀ i, 0 ≤ (ev i) ^ r := fun i ↦ Real.rpow_nonneg (hev_nn i) r
  have hterm_eq (i : ι) (j : κ) :
      ENNReal.ofReal ((ev i) ^ r) * ‖⟪bE j, ContinuousLinearMap.adjoint Qsqrt (b i)⟫‖ₑ ^ 2 =
        ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2) := by
    have hinner : ⟪bE j, ContinuousLinearMap.adjoint Qsqrt (b i)⟫ = b.repr (Qsqrt (bE j)) i := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, b.repr_apply_apply]
    rw [hinner, ENNReal.ofReal_mul (hr_nn i), ← sq_abs (b.repr (Qsqrt (bE j)) i),
      ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hdouble :
      (∑' j : κ, ∑' i : ι, ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2)) =
        ENNReal.ofReal (∑' i : ι, (ev i) ^ r * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) := by
    rw [_root_.tsum_comm]
    have hinner_i (i : ι) :
        (∑' j : κ, ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2)) =
          ENNReal.ofReal ((ev i) ^ r * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) := by
      simp_rw [← hterm_eq i]
      rw [ENNReal.tsum_mul_left, bE.tsum_enorm_sq_inner, ENNReal.ofReal_mul (hr_nn i),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hinner_i]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hr_nn i) (sq_nonneg _)) hsumm).symm
  have htop : (∑' j : κ, ∑' i : ι,
      ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2)) ≠ ⊤ := by
    rw [hdouble]; exact ENNReal.ofReal_ne_top
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ENNReal.ofReal_mul (sq_nonneg K), ← hdouble,
    ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun j ↦ ?_
  have hj_top : (∑' i : ι, ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (le_tsum
      (fun k ↦ ∑' i : ι, ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE k)) i) ^ 2)) j)
  have hj_sum : Summable fun i : ι ↦ (ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2 :=
    summable_of_tsum_ofReal_ne_top (fun i ↦ mul_nonneg (hr_nn i) (sq_nonneg _)) hj_top
  have hj_mem : b.InSpectralSpace ev r (Qsqrt (bE j)) :=
    (HilbertBasis.inSpectralSpace_iff b ev r _).mpr hj_sum
  have hj_sq : ‖T (Qsqrt (bE j))‖ ^ 2 ≤ K ^ 2 * b.spectralNormSq ev r (Qsqrt (bE j)) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hT (Qsqrt (bE j)) hj_mem) 2
    rwa [mul_pow, b.spectralNorm_sq hev_nn] at hpow
  have hcol : ENNReal.ofReal (b.spectralNormSq ev r (Qsqrt (bE j))) =
      ∑' i : ι, ENNReal.ofReal ((ev i) ^ r * (b.repr (Qsqrt (bE j)) i) ^ 2) := by
    rw [HilbertBasis.spectralNormSq_def]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hr_nn i) (sq_nonneg _)) hj_sum
  rw [ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← hcol, ← ENNReal.ofReal_mul (sq_nonneg K)]
  exact ENNReal.ofReal_le_ofReal hj_sq

/-- **Hilbert–Schmidt energy error bound for the semidiscrete sine wave propagator**
($\beta \in [0, 3]$, $t \ge 0$). -/
theorem hilbertSchmidtEnergy_discreteSin_proj_sub_spectralSin_comp_le
    (bE : HilbertBasis κ ℝ E) (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)
    {c C_R h β : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (henergy : ∀ u : V, b.InSpectralSpace ev 1 (u : H) ∧ b.spectralNormSq ev 1 (u : H) = ⟪Λh u, u⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) (Qsqrt : E →L[ℝ] H)
    (hsumm : Summable fun i : ι ↦
      (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :
    ((V.subtypeL.comp ((discreteSin Λh hsym t).comp V.orthogonalProjectionOnto) -
        b.spectralSin ev t).comp Qsqrt).hilbertSchmidtEnergy bE ≤
      ENNReal.ofReal (((2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * β / 3)) ^ 2 *
        ∑' i : ι, (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :=
  hilbertSchmidtEnergy_comp_le_of_spectralNorm bE b (fun i ↦ hc.trans_le (hev i))
    (V.subtypeL.comp ((discreteSin Λh hsym t).comp V.orthogonalProjectionOnto) - b.spectralSin ev t)
    Qsqrt
    (fun _ hv ↦ norm_discreteSin_proj_sub_spectralSin_le_rpow b ev V Λh hsym hc hev hpos henergy
      hCR hh hritz ht hβ0 hβ3 hv)
    hsumm

/-- **Real squared Hilbert–Schmidt norm bound for the semidiscrete sine wave propagator**
($\beta \in [0, 3]$, $t \ge 0$). -/
theorem sq_hilbertSchmidtNorm_discreteSin_proj_sub_spectralSin_comp_le
    (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)
    {c C_R h β : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (henergy : ∀ u : V, b.InSpectralSpace ev 1 (u : H) ∧ b.spectralNormSq ev 1 (u : H) = ⟪Λh u, u⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) (Qsqrt : E →L[ℝ] H)
    (hsumm : Summable fun i : ι ↦
      (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :
    ((V.subtypeL.comp ((discreteSin Λh hsym t).comp V.orthogonalProjectionOnto) -
        b.spectralSin ev t).comp Qsqrt).hilbertSchmidtNorm ^ 2 ≤
      ((2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * β / 3)) ^ 2 *
        ∑' i : ι, (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2 :=
  sq_hilbertSchmidtNorm_le_of_energy_le _
    (mul_nonneg (sq_nonneg _)
      (tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (hc.le.trans (hev i)) _) (sq_nonneg _)))
    fun bE ↦ hilbertSchmidtEnergy_discreteSin_proj_sub_spectralSin_comp_le bE b ev V Λh hsym
      hc hev hpos henergy hCR hh hritz ht hβ0 hβ3 Qsqrt hsumm

/-- **Hilbert–Schmidt energy error bound for the semidiscrete cosine wave propagator**
($\beta \in [1, 4]$, $t \ge 0$). -/
theorem hilbertSchmidtEnergy_discreteCos_proj_sub_spectralCos_comp_le
    (bE : HilbertBasis κ ℝ E) (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)
    {c C_R h β : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ1 : 1 ≤ β) (hβ4 : β ≤ 4) (Qsqrt : E →L[ℝ] H)
    (hsumm : Summable fun i : ι ↦
      (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :
    ((V.subtypeL.comp ((discreteCos Λh hsym t).comp V.orthogonalProjectionOnto) -
        b.spectralCos ev t).comp Qsqrt).hilbertSchmidtEnergy bE ≤
      ENNReal.ofReal (((2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * (β - 1) / 3)) ^ 2 *
        ∑' i : ι, (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :=
  hilbertSchmidtEnergy_comp_le_of_spectralNorm bE b (fun i ↦ hc.trans_le (hev i))
    (V.subtypeL.comp ((discreteCos Λh hsym t).comp V.orthogonalProjectionOnto) - b.spectralCos ev t)
    Qsqrt
    (fun _ hu ↦ norm_discreteCos_proj_sub_spectralCos_le_rpow b ev V Λh hsym hc hev hpos
      hCR hh hritz ht (by linarith) (by linarith) hu)
    hsumm

/-- **Real squared Hilbert–Schmidt norm bound for the semidiscrete cosine wave propagator**
($\beta \in [1, 4]$, $t \ge 0$). -/
theorem sq_hilbertSchmidtNorm_discreteCos_proj_sub_spectralCos_comp_le
    (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (Λh : V →L[ℝ] V) (hsym : Λh.toLinearMap.IsSymmetric)
    {c C_R h β : ℝ} (hc : 0 < c) (hev : ∀ i, c ≤ ev i)
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪Λh v, v⟫)
    (hCR : 0 ≤ C_R) (hh : 0 < h)
    (hritz : ∀ z : H, ‖((Λh.posPow hsym (-1) (V.orthogonalProjectionOnto z) : V) : H) -
      b.spectralPow ev (-1) (HilbertBasis.bounded_rpow_of_le_zero hc hev (by norm_num)) z‖ ≤
      C_R * h ^ 2 * ‖z‖)
    {t : ℝ} (ht : 0 ≤ t) (hβ1 : 1 ≤ β) (hβ4 : β ≤ 4) (Qsqrt : E →L[ℝ] H)
    (hsumm : Summable fun i : ι ↦
      (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2) :
    ((V.subtypeL.comp ((discreteCos Λh hsym t).comp V.orthogonalProjectionOnto) -
        b.spectralCos ev t).comp Qsqrt).hilbertSchmidtNorm ^ 2 ≤
      ((2 + C_R * (2 / Real.sqrt c + t)) * h ^ (2 * (β - 1) / 3)) ^ 2 *
        ∑' i : ι, (ev i) ^ (β - 1) * ‖ContinuousLinearMap.adjoint Qsqrt (b i)‖ ^ 2 :=
  sq_hilbertSchmidtNorm_le_of_energy_le _
    (mul_nonneg (sq_nonneg _)
      (tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (hc.le.trans (hev i)) _) (sq_nonneg _)))
    fun bE ↦ hilbertSchmidtEnergy_discreteCos_proj_sub_spectralCos_comp_le bE b ev V Λh hsym
      hc hev hpos hCR hh hritz ht hβ1 hβ4 Qsqrt hsumm

end HilbertSchmidtWaveErrors

/-! ### Concrete 1D `UnitIntervalP1` Instantiation and Non-Vacuity Witness -/

section UnitIntervalP1Witness

/-- Identification of `(MeasureTheory.unitP1Laplacian N).posPow _ (-1)` with
`MeasureTheory.unitP1LaplacianInv N`. -/
theorem unitP1Laplacian_posPow_neg_one (N : ℕ) :
    (MeasureTheory.unitP1Laplacian N).posPow (MeasureTheory.isSymmetric_unitP1Laplacian N) (-1) =
      MeasureTheory.unitP1LaplacianInv N := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h1 : MeasureTheory.unitP1Laplacian N
      ((MeasureTheory.unitP1Laplacian N).posPow
        (MeasureTheory.isSymmetric_unitP1Laplacian N) (-1) u) = u :=
    DFunLike.congr_fun (comp_posPow_neg_one (MeasureTheory.unitP1Laplacian N)
      (MeasureTheory.isSymmetric_unitP1Laplacian N)
      (fun _ hu ↦ MeasureTheory.inner_unitP1Laplacian_pos N hu)) u
  have h2 := congrArg (MeasureTheory.unitP1LaplacianInv N) h1
  rwa [MeasureTheory.unitP1LaplacianInv_unitP1Laplacian] at h2

/-- Identification of `dirichletSineBasis.spectralPow dirichletEigenvalue (-1)` with
`MeasureTheory.dirichletLaplacianInv`. -/
theorem dirichletSineBasis_spectralPow_neg_one :
    MeasureTheory.dirichletSineBasis.spectralPow MeasureTheory.dirichletEigenvalue (-1)
      (HilbertBasis.bounded_rpow_of_le_zero (sq_pos_of_pos Real.pi_pos)
        MeasureTheory.dirichletEigenvalue_ge_pi_sq (by norm_num)) =
      MeasureTheory.dirichletLaplacianInv := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  apply MeasureTheory.dirichletSineBasis.repr.injective; ext k
  rw [HilbertBasis.repr_spectralPow, MeasureTheory.dirichletSineBasis_repr_dirichletLaplacianInv,
    Real.rpow_neg_one]

private lemma unitP1_energy_compat (N : ℕ) (u : MeasureTheory.unitP1Submodule N) :
    MeasureTheory.dirichletSineBasis.InSpectralSpace MeasureTheory.dirichletEigenvalue 1
        (u : MeasureTheory.UnitIntervalL2) ∧
      MeasureTheory.dirichletSineBasis.spectralNormSq MeasureTheory.dirichletEigenvalue 1
        (u : MeasureTheory.UnitIntervalL2) = ⟪MeasureTheory.unitP1Laplacian N u, u⟫ :=
  ⟨by rw [HilbertBasis.inSpectralSpace_iff]
      simpa only [Real.rpow_one] using MeasureTheory.summable_dirichletEigenvalue_mul_sq_unitP1 N u,
   by rw [HilbertBasis.spectralNormSq_def]
      simpa only [Real.rpow_one] using MeasureTheory.tsum_dirichletEigenvalue_mul_sq_unitP1 N u⟩

private lemma unitP1_ritz_bound (N : ℕ) (w : MeasureTheory.UnitIntervalL2) :
    ‖(((MeasureTheory.unitP1Laplacian N).posPow (MeasureTheory.isSymmetric_unitP1Laplacian N) (-1)
        ((MeasureTheory.unitP1Submodule N).orthogonalProjectionOnto w) :
        MeasureTheory.unitP1Submodule N) : MeasureTheory.UnitIntervalL2) -
      MeasureTheory.dirichletSineBasis.spectralPow MeasureTheory.dirichletEigenvalue (-1)
        (HilbertBasis.bounded_rpow_of_le_zero (sq_pos_of_pos Real.pi_pos)
          MeasureTheory.dirichletEigenvalue_ge_pi_sq (by norm_num)) w‖ ≤
      1 * (1 / ((N : ℝ) + 1)) ^ 2 * ‖w‖ := by
  rw [unitP1Laplacian_posPow_neg_one, dirichletSineBasis_spectralPow_neg_one,
    ← MeasureTheory.unitP1Proj_def, one_mul]
  exact MeasureTheory.norm_unitP1LaplacianInv_unitP1Proj_sub_dirichletLaplacianInv_le N w

/-- **Concrete 1D uniform-mesh $P_1$ semidiscrete cosine wave error estimate** on $L^2((0, 1))$
with $h = 1 / (N + 1)$, $C_R = 1$, and $c = \pi^2$ for all $\beta \in [0, 3]$ and $t \ge 0$. -/
theorem norm_unitP1_discreteCos_sub_spectralCos_le (N : ℕ) {t β : ℝ} (ht : 0 ≤ t)
    (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) {u : MeasureTheory.UnitIntervalL2}
    (hu : MeasureTheory.dirichletSineBasis.InSpectralSpace MeasureTheory.dirichletEigenvalue β u) :
    ‖(discreteCos (MeasureTheory.unitP1Laplacian N) (MeasureTheory.isSymmetric_unitP1Laplacian N)
        t (MeasureTheory.unitP1Proj N u) : MeasureTheory.UnitIntervalL2) -
      MeasureTheory.dirichletSineBasis.spectralCos MeasureTheory.dirichletEigenvalue t u‖ ≤
      (2 + (2 / Real.pi + t)) * (1 / ((N : ℝ) + 1)) ^ (2 * β / 3) *
        MeasureTheory.dirichletSineBasis.spectralNorm MeasureTheory.dirichletEigenvalue β u := by
  have h := norm_discreteCos_proj_sub_spectralCos_le_rpow
    MeasureTheory.dirichletSineBasis MeasureTheory.dirichletEigenvalue
    (MeasureTheory.unitP1Submodule N) (MeasureTheory.unitP1Laplacian N)
    (MeasureTheory.isSymmetric_unitP1Laplacian N) (sq_pos_of_pos Real.pi_pos)
    MeasureTheory.dirichletEigenvalue_ge_pi_sq
    (fun _ hu ↦ MeasureTheory.inner_unitP1Laplacian_pos N hu)
    zero_le_one (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1)) (unitP1_ritz_bound N)
    ht hβ0 hβ3 hu
  rwa [← MeasureTheory.unitP1Proj_def, Real.sqrt_sq Real.pi_pos.le, one_mul] at h

/-- **Concrete 1D uniform-mesh $P_1$ semidiscrete sine wave error estimate** on $L^2((0, 1))$
with $h = 1 / (N + 1)$, $C_R = 1$, and $c = \pi^2$ for all $\beta \in [0, 3]$ and $t \ge 0$. -/
theorem norm_unitP1_discreteSin_sub_spectralSin_le (N : ℕ) {t β : ℝ} (ht : 0 ≤ t)
    (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) {v : MeasureTheory.UnitIntervalL2}
    (hv : MeasureTheory.dirichletSineBasis.InSpectralSpace MeasureTheory.dirichletEigenvalue
      (β - 1) v) :
    ‖(discreteSin (MeasureTheory.unitP1Laplacian N) (MeasureTheory.isSymmetric_unitP1Laplacian N)
        t (MeasureTheory.unitP1Proj N v) : MeasureTheory.UnitIntervalL2) -
      MeasureTheory.dirichletSineBasis.spectralSin MeasureTheory.dirichletEigenvalue t v‖ ≤
      (2 + (2 / Real.pi + t)) * (1 / ((N : ℝ) + 1)) ^ (2 * β / 3) *
        MeasureTheory.dirichletSineBasis.spectralNorm MeasureTheory.dirichletEigenvalue
          (β - 1) v := by
  have h := norm_discreteSin_proj_sub_spectralSin_le_rpow
    MeasureTheory.dirichletSineBasis MeasureTheory.dirichletEigenvalue
    (MeasureTheory.unitP1Submodule N) (MeasureTheory.unitP1Laplacian N)
    (MeasureTheory.isSymmetric_unitP1Laplacian N) (sq_pos_of_pos Real.pi_pos)
    MeasureTheory.dirichletEigenvalue_ge_pi_sq
    (fun _ hu ↦ MeasureTheory.inner_unitP1Laplacian_pos N hu)
    (unitP1_energy_compat N) zero_le_one (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))
    (unitP1_ritz_bound N) ht hβ0 hβ3 hv
  rwa [← MeasureTheory.unitP1Proj_def, Real.sqrt_sq Real.pi_pos.le, one_mul] at h

/-- Domain-authentic non-vacuity witness instantiating the fractional semidiscrete wave error
bounds on the nontrivial 1D $P_1$ finite element space $V_1 \subseteq L^2((0, 1))$ ($h = 1/2$)
with nonzero fundamental Dirichlet sine mode $e_0 \in H^{3/2}$ at $t = 1$. -/
theorem witness_unitP1_semidiscreteWave_nontrivial :
    Module.finrank ℝ (MeasureTheory.unitP1Submodule 1) = 1 ∧
      MeasureTheory.dirichletSineL2 0 ≠ 0 ∧
      ‖(discreteCos (MeasureTheory.unitP1Laplacian 1) (MeasureTheory.isSymmetric_unitP1Laplacian 1)
          1 (MeasureTheory.unitP1Proj 1 (MeasureTheory.dirichletSineL2 0)) :
          MeasureTheory.UnitIntervalL2) -
        MeasureTheory.dirichletSineBasis.spectralCos MeasureTheory.dirichletEigenvalue 1
          (MeasureTheory.dirichletSineL2 0)‖ ≤
        (2 + (2 / Real.pi + 1)) * (1 / 2 : ℝ) *
          MeasureTheory.dirichletSineBasis.spectralNorm MeasureTheory.dirichletEigenvalue
            (3 / 2) (MeasureTheory.dirichletSineL2 0) := by
  have he0 : MeasureTheory.dirichletSineL2 0 = MeasureTheory.dirichletSineBasis 0 :=
    (MeasureTheory.dirichletSineBasis_apply 0).symm
  have hmem : MeasureTheory.dirichletSineBasis.InSpectralSpace
      MeasureTheory.dirichletEigenvalue (3 / 2) (MeasureTheory.dirichletSineL2 0) := by
    rw [he0]; exact MeasureTheory.dirichletSineBasis.inSpectralSpace_basis _ _ 0
  have hbound := norm_unitP1_discreteCos_sub_spectralCos_le 1 (t := 1) (β := 3 / 2)
    zero_le_one (by norm_num) (by norm_num) hmem
  norm_num at hbound
  exact ⟨MeasureTheory.finrank_unitP1Submodule 1,
    MeasureTheory.orthonormal_dirichletSineL2.ne_zero 0, hbound⟩

end UnitIntervalP1Witness

end NumericalAnalysis
