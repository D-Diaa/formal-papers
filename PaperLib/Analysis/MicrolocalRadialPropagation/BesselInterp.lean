module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

/-!
# Complex Interpolation, Duality, Derivatives, and Translations on $H^s(\mathbb{R}^d)$

Analytic Euclidean Bessel-potential tools used to construct weighted $\mathrm{b}$-Sobolev spaces
and prove multiplier and diffeomorphism invariance:

1. **Scalar Bessel duality (`scalarDualEquiv`)**: isometric $\mathbb{C}$-linear identification
   $H^{-s}(E, \mathbb{C}) \simeq_{\mathrm{li}} (H^s(E, \mathbb{C}))^\star$ extending
   $(u, w) \mapsto \int u(x) w(x)\,dx$.
2. **Band-limited Schwartz density & complex interpolation (`exists_bessel_interp`)**: Hadamard
   three-line interpolation on $H^s(E, \mathbb{C})$ for operators agreeing on Schwartz space, plus
   integer-to-real interpolation for Schwartz linear maps (`exists_norm_schwartzLM_toBessel_le`).
3. **Exact order-shift norm identity, coordinate derivatives, and translations**:
   $\|u\|_{H^{s+1}}^2 = \|u\|_{H^s}^2 + (2\pi)^{-2} \sum_j \|\partial_j u\|_{H^s}^2$,
   bounded coordinate derivatives `coordDerivSobolev`, and translation isometries
   `translateSobolev`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff
  Topology LineDeriv Real

namespace Microlocal

section ScalarDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical isometric $\mathbb{C}$-linear identification $\mathbb{C} \simeq_{\mathrm{li}}
\mathbb{C}^\star$ given by $z \mapsto (w \mapsto w z)$. -/
def complexToStrongDualₗᵢ : ℂ ≃ₗᵢ[ℂ] StrongDual ℂ ℂ where
  toFun z := z • ContinuousLinearMap.id ℂ ℂ
  invFun f := f 1
  map_add' z w := by ext; simp
  map_smul' c z := by ext; simp
  left_inv z := by simp
  right_inv f := by ext; simp [smul_eq_mul]
  norm_map' z := by simp [norm_smul]

@[simp]
lemma complexToStrongDualₗᵢ_apply (z w : ℂ) : complexToStrongDualₗᵢ z w = z * w := by
  simp [complexToStrongDualₗᵢ]

@[simp]
lemma complexToStrongDualₗᵢ_symm_apply (f : StrongDual ℂ ℂ) :
    complexToStrongDualₗᵢ.symm f = f 1 := by
  rfl

/-- Postcomposition by a linear isometry equivalence induces a linear isometry equivalence of
Bessel-potential spaces. -/
def besselPostcompₗᵢ {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] (s : ℝ)
    (e : F ≃ₗᵢ[ℂ] G) : H^{s}(E, F) ≃ₗᵢ[ℂ] H^{s}(E, G) where
  toFun := BesselPotentialSpace.postcomp E s 2 (e : F →L[ℂ] G)
  invFun := BesselPotentialSpace.postcomp E s 2 (e.symm : G →L[ℂ] F)
  map_add' f g := map_add _ f g
  map_smul' c f := map_smul _ c f
  left_inv f := by
    ext φ
    simp [BesselPotentialSpace.toDistr_postcomp_apply]
  right_inv g := by
    ext φ
    simp [BesselPotentialSpace.toDistr_postcomp_apply]
  norm_map' f := by
    rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
    change ‖(BesselPotentialSpace.postcomp E s 2 (e : F →L[ℂ] G) f).toLp‖ = ‖f.toLp‖
    rw [BesselPotentialSpace.toLp_postcomp, Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal
      (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [(e : F →L[ℂ] G).coeFn_compLp f.toLp] with x hx
    rw [hx]
    exact e.norm_map _

/-- Scalar duality $H^{-s}(E, \mathbb{C}) \simeq_{\mathrm{li}} (H^s(E, \mathbb{C}))^\star$ via the
bilinear pairing extending $(w, u) \mapsto \int u(x) w(x)\,dx$. -/
def scalarDualEquiv (s : ℝ) : H^{-s}(E, ℂ) ≃ₗᵢ[ℂ] StrongDual ℂ H^{s}(E, ℂ) :=
  (besselPostcompₗᵢ (-s) complexToStrongDualₗᵢ).trans (BesselPotentialSpace.dualEquiv s)

lemma scalarDualEquiv_apply (s : ℝ) (w : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) :
    scalarDualEquiv s w u =
      (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing s 2 2 u w := by
  rw [scalarDualEquiv, LinearIsometryEquiv.trans_apply,
    BesselPotentialSpace.dualEquiv_apply_eq_integral,
    ContinuousLinearMap.besselPotentialPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [(complexToStrongDualₗᵢ : ℂ →L[ℂ] StrongDual ℂ ℂ).coeFn_compLp w.toLp] with x hx
  have hlp : (besselPostcompₗᵢ (-s) complexToStrongDualₗᵢ w).toLp =
      (complexToStrongDualₗᵢ : ℂ →L[ℂ] StrongDual ℂ ℂ).compLp w.toLp :=
    BesselPotentialSpace.toLp_postcomp _ _
  change ((besselPostcompₗᵢ (-s) complexToStrongDualₗᵢ w).toLp x) (u.toLp x) = u.toLp x * w.toLp x
  rw [hlp, hx]
  simp [mul_comm]

lemma scalarDualEquiv_toBesselPotentialSpaceCLM (s : ℝ) (w φ : 𝓢(E, ℂ)) :
    scalarDualEquiv s (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 w)
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = ∫ x, φ x * w x := by
  rw [scalarDualEquiv_apply, ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM]
  simp

lemma scalarDualEquiv_toBessel_right (s : ℝ) (w : H^{-s}(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    scalarDualEquiv s w (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = w.toDistr φ := by
  rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 w φ, scalarDualEquiv_apply]
  rw [ContinuousLinearMap.besselPotentialPairing_apply,
    ContinuousLinearMap.besselPotentialPairing_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_comm]

lemma toDistr_scalarDualEquiv_symm_apply (s : ℝ) (Λ : StrongDual ℂ H^{s}(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    ((scalarDualEquiv s).symm Λ).toDistr φ = Λ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) := by
  rw [← scalarDualEquiv_toBessel_right s ((scalarDualEquiv s).symm Λ) φ,
    LinearIsometryEquiv.apply_symm_apply]

end ScalarDuality

section FourierNormAndBandLimited

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared $L^2$ norm written as an integral of pointwise squared norms. -/
lemma norm_L2_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = inner ℂ f f := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K f).symm
  have h2 : inner ℂ f f = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (f x)
  have h3 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [h1, h2, integral_complex_ofReal]
  exact Complex.ofReal_injective h3

/-- Fourier-side squared $H^s$ norm of a scalar Schwartz function. -/
lemma norm_toBessel_sq_eq_integral (s : ℝ) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
      ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 := by
  set f : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ
  have hf_mem : MemLp f 2 (volume : Measure E) :=
    SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
  have hnorm : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ = ‖hf_mem.toLp‖ := by
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, Lp.norm_def,
      eLpNorm_congr_ae hf_mem.coeFn_toLp.symm]
  rw [hnorm, norm_L2_sq_eq_integral]
  refine integral_congr_ae (hf_mem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Integrability of $(1 + \|\xi\|^2)^s \|\widehat{u}(\xi)\|^2$ for a Schwartz function $u$. -/
lemma integrable_rpow_mul_norm_fourier_sq (s : ℝ) (u : 𝓢(E, ℂ)) :
    Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2) := by
  have hmem : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume :=
    SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
  have hf := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  refine hf.congr (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma fourier_sub_schwartz (u v : 𝓢(E, ℂ)) : 𝓕 (u - v) = 𝓕 u - 𝓕 v :=
  map_sub (SchwartzMap.fourierTransformCLM (V := E) (E := ℂ) ℂ) u v

private lemma fourier_add_schwartz (u v : 𝓢(E, ℂ)) : 𝓕 (u + v) = 𝓕 u + 𝓕 v :=
  map_add (SchwartzMap.fourierTransformCLM (V := E) (E := ℂ) ℂ) u v

private lemma fourier_smul_schwartz (c : ℂ) (u : 𝓢(E, ℂ)) : 𝓕 (c • u) = c • 𝓕 u :=
  map_smul (SchwartzMap.fourierTransformCLM (V := E) (E := ℂ) ℂ) c u

private lemma fourier_zero_schwartz : 𝓕 (0 : 𝓢(E, ℂ)) = 0 :=
  map_zero (SchwartzMap.fourierTransformCLM (V := E) (E := ℂ) ℂ)

/-- Every Schwartz function is the simultaneous limit in every $H^s(E, \mathbb{C})$ of a sequence
of band-limited Schwartz functions (whose Fourier transforms have compact support). -/
lemma exists_bandLimited_tendsto (u : 𝓢(E, ℂ)) :
    ∃ seq : ℕ → 𝓢(E, ℂ),
      (∀ k, HasCompactSupport ⇑(𝓕 (seq k) : 𝓢(E, ℂ))) ∧
      ∀ s : ℝ, Tendsto (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (seq k)) atTop
        (𝓝 (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : ℕ → 𝓢(E, ℂ) := fun k ↦
    have hcs : HasCompactSupport (fun ξ : E ↦ (χ (((k + 1 : ℝ)⁻¹) • ξ) : ℂ) * 𝓕 u ξ) := by
      have hne : ((k + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
      have h1 : HasCompactSupport (fun ξ : E ↦ χ (((k + 1 : ℝ)⁻¹) • ξ)) :=
        χ.hasCompactSupport.comp_smul hne
      have h2 : HasCompactSupport (fun ξ : E ↦ (χ (((k + 1 : ℝ)⁻¹) • ξ) : ℂ)) :=
        h1.comp_left Complex.ofReal_zero
      exact h2.mul_right
    have hsm : ContDiff ℝ ∞ (fun ξ : E ↦ (χ (((k + 1 : ℝ)⁻¹) • ξ) : ℂ) * 𝓕 u ξ) :=
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const.smul contDiff_id))).mul
        (𝓕 u).smooth'
    hcs.toSchwartzMap hsm
  have hφ_apply : ∀ k ξ, φ k ξ = (χ (((k + 1 : ℝ)⁻¹) • ξ) : ℂ) * 𝓕 u ξ := fun k ξ ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  refine ⟨fun k ↦ 𝓕⁻ (φ k), fun k ↦ ?_, fun s ↦ ?_⟩
  · have hfeq : (𝓕 (𝓕⁻ (φ k)) : 𝓢(E, ℂ)) = φ k := FourierTransform.fourier_fourierInv_eq (φ k)
    change HasCompactSupport ⇑(𝓕 (𝓕⁻ (φ k)) : 𝓢(E, ℂ))
    rw [hfeq]
    have hcoe : (φ k : E → ℂ) = fun ξ ↦ (χ (((k + 1 : ℝ)⁻¹) • ξ) : ℂ) * 𝓕 u ξ :=
      funext (hφ_apply k)
    rw [hcoe]
    have hne : ((k + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    exact ((χ.hasCompactSupport.comp_smul hne).comp_left Complex.ofReal_zero).mul_right
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hint_tend : Tendsto (fun k : ℕ ↦
        ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (𝓕⁻ (φ k) - u) ξ‖ ^ 2) atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun ξ ↦ 4 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2)) ?_ ?_ ?_ ?_
      · intro k
        exact (integrable_rpow_mul_norm_fourier_sq s (𝓕⁻ (φ k) - u)).aestronglyMeasurable
      · exact (integrable_rpow_mul_norm_fourier_sq s u).const_mul 4
      · intro k
        refine .of_forall fun ξ ↦ ?_
        have hsub : 𝓕 (𝓕⁻ (φ k) - u) ξ = ((χ (((k + 1 : ℝ)⁻¹) • ξ) - 1 : ℝ) : ℂ) * 𝓕 u ξ := by
          rw [fourier_sub_schwartz, sub_apply, FourierTransform.fourier_fourierInv_eq, hφ_apply]
          push_cast
          ring
        rw [hsub, Real.norm_of_nonneg (by positivity), norm_mul, mul_pow,
          Complex.norm_real]
        have hχ0 : 0 ≤ χ (((k + 1 : ℝ)⁻¹) • ξ) := χ.nonneg
        have hχ1 : χ (((k + 1 : ℝ)⁻¹) • ξ) ≤ 1 := χ.le_one
        have hbd : ‖χ (((k + 1 : ℝ)⁻¹) • ξ) - 1‖ ^ 2 ≤ 4 := by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith
        calc (1 + ‖ξ‖ ^ 2) ^ s * (‖χ (((k + 1 : ℝ)⁻¹) • ξ) - 1‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2)
            ≤ (1 + ‖ξ‖ ^ 2) ^ s * (4 * ‖𝓕 u ξ‖ ^ 2) := by gcongr
          _ = 4 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2) := by ring
      · refine .of_forall fun ξ ↦ ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (⌈‖ξ‖⌉₊)] with k hk
        have hnorm_le : ‖(((k + 1 : ℝ)⁻¹) • ξ)‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
            inv_mul_le_iff₀ (by positivity), mul_one]
          have h1 : ‖ξ‖ ≤ (⌈‖ξ‖⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈‖ξ‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hχeq : χ (((k + 1 : ℝ)⁻¹) • ξ) = 1 :=
          χ.one_of_mem_closedBall
            (by simpa [χ, Metric.mem_closedBall, dist_zero_right] using hnorm_le)
        have hsub : 𝓕 (𝓕⁻ (φ k) - u) ξ = 0 := by
          rw [fourier_sub_schwartz, sub_apply, FourierTransform.fourier_fourierInv_eq, hφ_apply,
            hχeq]
          simp
        rw [hsub]; simp
    filter_upwards [hint_tend.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with k hk
    rw [dist_eq_norm, ← map_sub]
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (𝓕⁻ (φ k) - u)‖ ^ 2 < ε ^ 2 := by
      rwa [norm_toBessel_sq_eq_integral]
    nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2 (𝓕⁻ (φ k) - u))]

/-- The linear subspace of band-limited Schwartz functions has dense image in $H^s(E, \mathbb{C})$.
-/
def bandLimitedSubmodule : Submodule ℂ 𝓢(E, ℂ) where
  carrier := {u : 𝓢(E, ℂ) | HasCompactSupport ⇑(𝓕 u : 𝓢(E, ℂ))}
  add_mem' {u v} hu hv := by
    change HasCompactSupport ⇑(𝓕 (u + v) : 𝓢(E, ℂ))
    rw [fourier_add_schwartz]
    have hcoe : (⇑((𝓕 u : 𝓢(E, ℂ)) + (𝓕 v : 𝓢(E, ℂ))) : E → ℂ) =
        ⇑(𝓕 u : 𝓢(E, ℂ)) + ⇑(𝓕 v : 𝓢(E, ℂ)) := rfl
    rw [hcoe]
    exact hu.add hv
  zero_mem' := by
    change HasCompactSupport ⇑(𝓕 (0 : 𝓢(E, ℂ)) : 𝓢(E, ℂ))
    rw [fourier_zero_schwartz]
    have hcoe : (⇑(0 : 𝓢(E, ℂ)) : E → ℂ) = 0 := rfl
    rw [hcoe]
    exact HasCompactSupport.zero
  smul_mem' c {u} hu := by
    change HasCompactSupport ⇑(𝓕 (c • u) : 𝓢(E, ℂ))
    rw [fourier_smul_schwartz]
    have hcoe : (⇑(c • (𝓕 u : 𝓢(E, ℂ))) : E → ℂ) = c • ⇑(𝓕 u : 𝓢(E, ℂ)) := rfl
    rw [hcoe]
    exact hu.smul_left

lemma denseRange_bandLimited_toBessel (s : ℝ) :
    DenseRange ((SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2).toLinearMap.comp
      (bandLimitedSubmodule (E := E)).subtype) := by
  have hsub : Dense (Set.range (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2)) :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, ⟨u, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hsub x) (ε / 2) (half_pos hε)
  obtain ⟨seq, hseq_bl, hseq_tend⟩ := exists_bandLimited_tendsto u
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (hseq_tend s) (ε / 2) (half_pos hε)).exists
  refine ⟨_, ⟨⟨seq k, hseq_bl k⟩, rfl⟩, ?_⟩
  have hsym := dist_comm (SchwartzMap.toBesselPotentialSpaceCLM s 2 (seq k))
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
  change dist x (SchwartzMap.toBesselPotentialSpaceCLM s 2 (seq k)) < ε
  exact (dist_triangle x (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) _).trans_lt (by linarith)

end FourierNormAndBandLimited

section ComplexInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def besselCopyEquiv {s t : ℝ} (h : s = t) :
    H^{s}(E, ℂ) ≃ₗᵢ[ℂ] H^{t}(E, ℂ) where
  toFun x := x.copy t h
  invFun x := x.copy s h.symm
  left_inv x := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ h.symm, BesselPotentialSpace.toDistr_copy _ h]
  right_inv x := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ h, BesselPotentialSpace.toDistr_copy _ h.symm]
  map_add' x y := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ h, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_copy _ h,
      BesselPotentialSpace.toDistr_copy _ h]
  map_smul' c x := by
    apply BesselPotentialSpace.ext
    rw [RingHom.id_apply, BesselPotentialSpace.toDistr_copy _ h, BesselPotentialSpace.toDistr_smul,
      BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_copy _ h]
  norm_map' x := by
    rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
    change ‖(x.copy t h).toLp‖ = ‖x.toLp‖
    rw [BesselPotentialSpace.toLp_copy _ h]

private lemma toDistr_besselCopyEquiv {s t : ℝ} (h : s = t) (x : H^{s}(E, ℂ)) :
    (besselCopyEquiv h x).toDistr = x.toDistr :=
  BesselPotentialSpace.toDistr_copy x h

private lemma besselCopyEquiv_toBessel {s t : ℝ} (h : s = t) (u : 𝓢(E, ℂ)) :
    besselCopyEquiv h (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM t 2 u := by
  apply BesselPotentialSpace.ext
  rw [toDistr_besselCopyEquiv]
  simp

/-- Analytic Bessel-weight shift of a band-limited Schwartz function:
$\widehat{u_{a, b}(z)}(\xi) = (1 + \|\xi\|^2)^{(a + b z)/2} \widehat{u}(\xi)$. -/
private def analyticBesselShift {u : 𝓢(E, ℂ)} (hu : HasCompactSupport ⇑(𝓕 u : 𝓢(E, ℂ)))
    (a b : ℝ) (z : ℂ) : 𝓢(E, ℂ) :=
  let f : E → ℂ := fun ξ ↦
    Complex.exp ((((a : ℂ) + (b : ℂ) * z) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) * 𝓕 u ξ
  have hcs : HasCompactSupport f := hu.mul_left
  have hsm : ContDiff ℝ ∞ f := by
    have hlog : ContDiff ℝ ∞ (fun ξ : E ↦ Real.log (1 + ‖ξ‖ ^ 2)) :=
      ContDiff.log (contDiff_const.add (contDiff_norm_sq ℝ)) fun ξ ↦ by positivity
    have hexp : ContDiff ℝ ∞ (fun ξ : E ↦
        Complex.exp ((((a : ℂ) + (b : ℂ) * z) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlog))
    exact hexp.mul (𝓕 u).smooth'
  𝓕⁻ (hcs.toSchwartzMap hsm)

private lemma fourier_analyticBesselShift {u : 𝓢(E, ℂ)} (hu : HasCompactSupport ⇑(𝓕 u : 𝓢(E, ℂ)))
    (a b : ℝ) (z : ℂ) (ξ : E) :
    𝓕 (analyticBesselShift hu a b z) ξ =
      Complex.exp ((((a : ℂ) + (b : ℂ) * z) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) * 𝓕 u ξ := by
  simp only [analyticBesselShift, FourierTransform.fourier_fourierInv_eq]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma analyticBesselShift_eq_self {u : 𝓢(E, ℂ)} (hu : HasCompactSupport ⇑(𝓕 u : 𝓢(E, ℂ)))
    (a b θ : ℝ) (h0 : a + b * θ = 0) :
    analyticBesselShift hu a b (θ : ℂ) = u := by
  have hf : (𝓕 (analyticBesselShift hu a b (θ : ℂ)) : 𝓢(E, ℂ)) = (𝓕 u : 𝓢(E, ℂ)) := by
    ext ξ
    rw [fourier_analyticBesselShift]
    have hz : ((a : ℂ) + (b : ℂ) * (θ : ℂ)) / 2 = 0 := by
      have : (a : ℂ) + (b : ℂ) * (θ : ℂ) = ((a + b * θ : ℝ) : ℂ) := by push_cast; ring
      rw [this, h0, Complex.ofReal_zero, zero_div]
    simp [hz]
  have h1 := congrArg (fun w : 𝓢(E, ℂ) ↦ (𝓕⁻ w : 𝓢(E, ℂ))) hf
  simpa only [FourierTransform.fourierInv_fourier_eq] using h1

private lemma norm_analyticBesselShift_toBessel {u : 𝓢(E, ℂ)}
    (hu : HasCompactSupport ⇑(𝓕 u : 𝓢(E, ℂ))) (s a b : ℝ) (z : ℂ) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s + a + b * z.re) 2 u‖ := by
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z)‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s + a + b * z.re) 2 u‖ ^ 2 := by
    rw [norm_toBessel_sq_eq_integral, norm_toBessel_sq_eq_integral]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_analyticBesselShift, norm_mul, Complex.norm_exp, mul_pow]
    have hre : ((((a : ℂ) + (b : ℂ) * z) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)).re =
        ((a + b * z.re) / 2) * Real.log (1 + ‖ξ‖ ^ 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [hre, ← Real.exp_nat_mul,
      show (2 : ℕ) * (((a + b * z.re) / 2) * Real.log (1 + ‖ξ‖ ^ 2)) =
        Real.log (1 + ‖ξ‖ ^ 2) * (a + b * z.re) by push_cast; ring,
      ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2),
      ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
    congr 2
    ring
  nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z)),
    norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (s + a + b * z.re) 2 u)]

private lemma differentiable_analyticBesselShift_toBessel {u : 𝓢(E, ℂ)}
    (hu : HasCompactSupport ⇑(𝓕 u : 𝓢(E, ℂ))) (s a b : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z)) := by
  intro z₀
  let K : Set E := tsupport ⇑(𝓕 u : 𝓢(E, ℂ))
  have hK : IsCompact K := hu
  have hlog_cont : Continuous (fun ξ : E ↦ Real.log (1 + ‖ξ‖ ^ 2)) :=
    Continuous.log (continuous_const.add (continuous_norm.pow 2)) fun ξ ↦ by positivity
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ ξ ∈ K, Real.log (1 + ‖ξ‖ ^ 2) ≤ L := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, le_rfl, fun ξ hξ ↦ (hKe ▸ hξ).elim⟩
    · obtain ⟨ξ₀, _, hmax⟩ := hK.exists_isMaxOn hKne hlog_cont.continuousOn
      exact ⟨max (Real.log (1 + ‖ξ₀‖ ^ 2)) 0, le_max_right _ _,
        fun ξ hξ ↦ (hmax hξ).trans (le_max_left _ _)⟩
  let g_deriv : E → ℂ := fun ξ ↦
    (((b : ℂ) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) * 𝓕 (analyticBesselShift hu a b z₀) ξ
  have hg_cs : HasCompactSupport g_deriv := by
    have hfun : g_deriv = fun ξ ↦
        ((((b : ℂ) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
          Complex.exp ((((a : ℂ) + (b : ℂ) * z₀) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ))) *
        𝓕 u ξ := by
      ext ξ
      simp only [g_deriv, fourier_analyticBesselShift, mul_assoc]
    rw [hfun]
    exact hu.mul_left
  have hg_sm : ContDiff ℝ ∞ g_deriv := by
    have hlog : ContDiff ℝ ∞ (fun ξ : E ↦ Real.log (1 + ‖ξ‖ ^ 2)) :=
      ContDiff.log (contDiff_const.add (contDiff_norm_sq ℝ)) fun ξ ↦ by positivity
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlog)).mul
      (𝓕 (analyticBesselShift hu a b z₀)).smooth'
  let d : 𝓢(E, ℂ) := 𝓕⁻ (hg_cs.toSchwartzMap hg_sm)
  have hfd : ∀ ξ, 𝓕 d ξ = g_deriv ξ := fun ξ ↦ by
    simp only [d, FourierTransform.fourier_fourierInv_eq]
    exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  refine HasDerivAt.differentiableAt (f' := SchwartzMap.toBesselPotentialSpaceCLM s 2 d) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set M : ℝ := (|b| / 2) * L + 1
  have hM : 0 < M := by positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set N0 : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z₀)‖
  set δ : ℝ := min M⁻¹ (c / (M ^ 2 * N0 + 1))
  have hδ : 0 < δ := lt_min (inv_pos.mpr hM) (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hhM : ‖h‖ * M ≤ 1 := by
    have h1 : ‖h‖ ≤ M⁻¹ := (hh.trans_le (min_le_left _ _)).le
    exact (mul_le_mul_of_nonneg_right h1 hM.le).trans (by rw [inv_mul_cancel₀ hM.ne'])
  have hdiff_sq :
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b (z₀ + h)) -
          SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z₀) -
          h • SchwartzMap.toBesselPotentialSpaceCLM s 2 d‖ ^ 2 ≤
        (M ^ 2 * ‖h‖ ^ 2 * N0) ^ 2 := by
    rw [← map_sub, ← map_smul, ← map_sub, norm_toBessel_sq_eq_integral]
    have hN0_sq : (M ^ 2 * ‖h‖ ^ 2 * N0) ^ 2 =
        ∫ ξ : E, (M ^ 2 * ‖h‖ ^ 2) ^ 2 *
          ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (analyticBesselShift hu a b z₀) ξ‖ ^ 2) := by
      rw [integral_const_mul, ← norm_toBessel_sq_eq_integral, mul_pow]
    rw [hN0_sq]
    refine integral_mono (integrable_rpow_mul_norm_fourier_sq s _)
      ((integrable_rpow_mul_norm_fourier_sq s _).const_mul _) fun ξ ↦ ?_
    by_cases hξ : ξ ∈ K
    · set w : ℂ := ((b : ℂ) / 2) * h * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)
      have hlog0 : 0 ≤ Real.log (1 + ‖ξ‖ ^ 2) :=
        Real.log_nonneg (by linarith [sq_nonneg ‖ξ‖])
      have hw_le : ‖w‖ ≤ ‖h‖ * M := by
        simp only [w, norm_mul, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
          abs_of_nonneg hlog0]
        have hLξ : Real.log (1 + ‖ξ‖ ^ 2) ≤ L := hL ξ hξ
        have h1 : |b| / 2 * ‖h‖ * Real.log (1 + ‖ξ‖ ^ 2) ≤ |b| / 2 * ‖h‖ * L :=
          mul_le_mul_of_nonneg_left hLξ (by positivity)
        have h2 : |b| / 2 * ‖h‖ * L ≤ ‖h‖ * M := by
          simp only [M]
          nlinarith [norm_nonneg h]
        exact h1.trans h2
      have hrem : ‖Complex.exp w - 1 - w‖ ≤ M ^ 2 * ‖h‖ ^ 2 := by
        have h1 := Complex.norm_exp_sub_one_sub_id_le (hw_le.trans hhM)
        calc ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := h1
          _ ≤ (‖h‖ * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
          _ = M ^ 2 * ‖h‖ ^ 2 := by ring
      have hfour :
          𝓕 (analyticBesselShift hu a b (z₀ + h) - analyticBesselShift hu a b z₀ - h • d) ξ =
            (Complex.exp w - 1 - w) * 𝓕 (analyticBesselShift hu a b z₀) ξ := by
        rw [fourier_sub_schwartz, fourier_sub_schwartz, fourier_smul_schwartz,
          sub_apply, sub_apply, smul_apply,
          fourier_analyticBesselShift, fourier_analyticBesselShift, hfd]
        dsimp only [g_deriv]
        rw [fourier_analyticBesselShift, smul_eq_mul]
        have hexp_eq :
            Complex.exp ((((a : ℂ) + (b : ℂ) * (z₀ + h)) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) =
              Complex.exp ((((a : ℂ) + (b : ℂ) * z₀) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
                Complex.exp w := by
          rw [← Complex.exp_add]
          congr 1
          simp only [w]
          ring
        rw [hexp_eq]
        simp only [w]
        ring
      rw [hfour, norm_mul, mul_pow]
      have hsq1 : ‖Complex.exp w - 1 - w‖ ^ 2 ≤ (M ^ 2 * ‖h‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hrem 2
      have hsq2 : (1 + ‖ξ‖ ^ 2) ^ s * (‖Complex.exp w - 1 - w‖ ^ 2 *
            ‖𝓕 (analyticBesselShift hu a b z₀) ξ‖ ^ 2) ≤
          (M ^ 2 * ‖h‖ ^ 2) ^ 2 *
            ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (analyticBesselShift hu a b z₀) ξ‖ ^ 2) := by
        calc _ = ‖Complex.exp w - 1 - w‖ ^ 2 *
              ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (analyticBesselShift hu a b z₀) ξ‖ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      exact hsq2
    · have h0 : 𝓕 u ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
      have hfour :
          𝓕 (analyticBesselShift hu a b (z₀ + h) -
            analyticBesselShift hu a b z₀ - h • d) ξ = 0 := by
        rw [fourier_sub_schwartz, fourier_sub_schwartz, fourier_smul_schwartz,
          sub_apply, sub_apply, smul_apply,
          fourier_analyticBesselShift, fourier_analyticBesselShift, hfd]
        simp [g_deriv, fourier_analyticBesselShift, h0]
      rw [hfour, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  have hdiff :
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b (z₀ + h)) -
          SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z₀) -
          h • SchwartzMap.toBesselPotentialSpaceCLM s 2 d‖ ≤
        M ^ 2 * ‖h‖ ^ 2 * N0 := by
    have hrhs0 : 0 ≤ M ^ 2 * ‖h‖ ^ 2 * N0 := by positivity
    nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2
      (analyticBesselShift hu a b (z₀ + h)) -
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (analyticBesselShift hu a b z₀) -
      h • SchwartzMap.toBesselPotentialSpaceCLM s 2 d)]
  have hbound : M ^ 2 * ‖h‖ ^ 2 * N0 ≤ c * ‖h‖ := by
    have hlt : ‖h‖ ≤ c / (M ^ 2 * N0 + 1) := (hh.trans_le (min_le_right _ _)).le
    have hpos : 0 < M ^ 2 * N0 + 1 := by positivity
    have hmul : ‖h‖ * (M ^ 2 * N0 + 1) ≤ c := (le_div_iff₀ hpos).mp hlt
    have hmul' : M ^ 2 * N0 * ‖h‖ ≤ c := by nlinarith [norm_nonneg h]
    calc M ^ 2 * ‖h‖ ^ 2 * N0 = (M ^ 2 * N0 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul' (norm_nonneg h)
  exact hdiff.trans hbound

/-- **Complex interpolation on $H^s(E, \mathbb{C})$.** If two bounded operators
$T_0 : H^{s_0} \to H^{t_0}$ and $T_1 : H^{s_1} \to H^{t_1}$ agree on Schwartz functions, then for
every $\theta \in [0, 1]$ they interpolate to a bounded operator
$T : H^{(1-\theta)s_0 + \theta s_1} \to H^{(1-\theta)t_0 + \theta t_1}$ with
$\|T\| \le \|T_0\|^{1-\theta} \|T_1\|^\theta$ agreeing with $T_0$ on Schwartz functions. -/
theorem exists_bessel_interp {s₀ s₁ t₀ t₁ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (T₀ : H^{s₀}(E, ℂ) →L[ℂ] H^{t₀}(E, ℂ)) (T₁ : H^{s₁}(E, ℂ) →L[ℂ] H^{t₁}(E, ℂ))
    (hagree : ∀ φ : 𝓢(E, ℂ),
      (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 φ)).toDistr =
        (T₁ (SchwartzMap.toBesselPotentialSpaceCLM s₁ 2 φ)).toDistr) :
    ∃ T : H^{(1 - θ) * s₀ + θ * s₁}(E, ℂ) →L[ℂ] H^{(1 - θ) * t₀ + θ * t₁}(E, ℂ),
      ‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ ∧
      ∀ φ : 𝓢(E, ℂ),
        (T (SchwartzMap.toBesselPotentialSpaceCLM ((1 - θ) * s₀ + θ * s₁) 2 φ)).toDistr =
          (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 φ)).toDistr := by
  rcases hθ0.eq_or_lt with rfl | hθ0'
  · have hs : (1 - (0 : ℝ)) * s₀ + 0 * s₁ = s₀ := by ring
    have ht : (1 - (0 : ℝ)) * t₀ + 0 * t₁ = t₀ := by ring
    let eS : H^{(1 - (0 : ℝ)) * s₀ + 0 * s₁}(E, ℂ) →L[ℂ] H^{s₀}(E, ℂ) :=
      (besselCopyEquiv (E := E) hs).toContinuousLinearEquiv.toContinuousLinearMap
    let eT : H^{t₀}(E, ℂ) →L[ℂ] H^{(1 - (0 : ℝ)) * t₀ + 0 * t₁}(E, ℂ) :=
      (besselCopyEquiv (E := E) ht.symm).toContinuousLinearEquiv.toContinuousLinearMap
    let T : H^{(1 - (0 : ℝ)) * s₀ + 0 * s₁}(E, ℂ) →L[ℂ]
        H^{(1 - (0 : ℝ)) * t₀ + 0 * t₁}(E, ℂ) := eT.comp (T₀.comp eS)
    refine ⟨T, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hnorm : ‖T x‖ ≤ ‖T₀‖ * ‖x‖ := by
        have heT : ∀ y, ‖eT y‖ = ‖y‖ := (besselCopyEquiv (E := E) ht.symm).norm_map
        have heS : ∀ y, ‖eS y‖ = ‖y‖ := (besselCopyEquiv (E := E) hs).norm_map
        change ‖eT (T₀ (eS x))‖ ≤ ‖T₀‖ * ‖x‖
        rw [heT]
        calc ‖T₀ (eS x)‖ ≤ ‖T₀‖ * ‖eS x‖ := T₀.le_opNorm (eS x)
          _ = ‖T₀‖ * ‖x‖ := by rw [heS]
      simpa using hnorm
    · intro φ
      change (besselCopyEquiv (E := E) ht.symm
        (T₀ (besselCopyEquiv (E := E) hs
          (SchwartzMap.toBesselPotentialSpaceCLM _ 2 φ)))).toDistr = _
      rw [toDistr_besselCopyEquiv, besselCopyEquiv_toBessel]
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · have hs : (1 - (1 : ℝ)) * s₀ + 1 * s₁ = s₁ := by ring
    have ht : (1 - (1 : ℝ)) * t₀ + 1 * t₁ = t₁ := by ring
    let eS : H^{(1 - (1 : ℝ)) * s₀ + 1 * s₁}(E, ℂ) →L[ℂ] H^{s₁}(E, ℂ) :=
      (besselCopyEquiv (E := E) hs).toContinuousLinearEquiv.toContinuousLinearMap
    let eT : H^{t₁}(E, ℂ) →L[ℂ] H^{(1 - (1 : ℝ)) * t₀ + 1 * t₁}(E, ℂ) :=
      (besselCopyEquiv (E := E) ht.symm).toContinuousLinearEquiv.toContinuousLinearMap
    let T : H^{(1 - (1 : ℝ)) * s₀ + 1 * s₁}(E, ℂ) →L[ℂ]
        H^{(1 - (1 : ℝ)) * t₀ + 1 * t₁}(E, ℂ) := eT.comp (T₁.comp eS)
    refine ⟨T, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hnorm : ‖T x‖ ≤ ‖T₁‖ * ‖x‖ := by
        have heT : ∀ y, ‖eT y‖ = ‖y‖ := (besselCopyEquiv (E := E) ht.symm).norm_map
        have heS : ∀ y, ‖eS y‖ = ‖y‖ := (besselCopyEquiv (E := E) hs).norm_map
        change ‖eT (T₁ (eS x))‖ ≤ ‖T₁‖ * ‖x‖
        rw [heT]
        calc ‖T₁ (eS x)‖ ≤ ‖T₁‖ * ‖eS x‖ := T₁.le_opNorm (eS x)
          _ = ‖T₁‖ * ‖x‖ := by rw [heS]
      simpa using hnorm
    · intro φ
      change (besselCopyEquiv (E := E) ht.symm
        (T₁ (besselCopyEquiv (E := E) hs
          (SchwartzMap.toBesselPotentialSpaceCLM _ 2 φ)))).toDistr = _
      rw [toDistr_besselCopyEquiv, besselCopyEquiv_toBessel, hagree]
  set sθ : ℝ := (1 - θ) * s₀ + θ * s₁
  set tθ : ℝ := (1 - θ) * t₀ + θ * t₁
  set M : ℝ := ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ
  have hM0 : 0 ≤ M := by positivity
  -- Hadamard pairing bound for band-limited `u` and `v`.
  have hpair : ∀ (u v : bandLimitedSubmodule (E := E)),
      ‖(T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr v.1‖ ≤
        M * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
    intro u v
    have hu : HasCompactSupport ⇑(𝓕 u.1 : 𝓢(E, ℂ)) := u.2
    have hv : HasCompactSupport ⇑(𝓕 v.1 : 𝓢(E, ℂ)) := v.2
    let au : ℝ := sθ - s₀
    let bu : ℝ := -(s₁ - s₀)
    let av : ℝ := t₀ - tθ
    let bv : ℝ := t₁ - t₀
    let Fu : ℂ → H^{s₀}(E, ℂ) := fun z ↦
      SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 (analyticBesselShift hu au bu z)
    let Fv : ℂ → H^{-t₀}(E, ℂ) := fun z ↦
      SchwartzMap.toBesselPotentialSpaceCLM (-t₀) 2 (analyticBesselShift hv av bv z)
    let G : ℂ → ℂ := fun z ↦
      (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing t₀ 2 2 (T₀ (Fu z)) (Fv z)
    have hmul_norm : ‖(ContinuousLinearMap.mul ℂ ℂ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      simp
    have hG_distr : ∀ z : ℂ, G z = (T₀ (Fu z)).toDistr (analyticBesselShift hv av bv z) := by
      intro z
      rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 (T₀ (Fu z))]
      dsimp only [G, Fv]
      rw [ContinuousLinearMap.besselPotentialPairing_apply,
        ContinuousLinearMap.besselPotentialPairing_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [mul_comm]
    have hG_diff : Differentiable ℂ G := by
      have hFu : Differentiable ℂ Fu := differentiable_analyticBesselShift_toBessel hu s₀ au bu
      have hFv : Differentiable ℂ Fv := differentiable_analyticBesselShift_toBessel hv (-t₀) av bv
      have hB : Differentiable ℂ (fun p : H^{t₀}(E, ℂ) × H^{-t₀}(E, ℂ) ↦
          (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing t₀ 2 2 p.1 p.2) :=
        ((ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing
          t₀ 2 2).isBoundedBilinearMap.differentiable
      exact hB.comp ((T₀.differentiable.comp hFu).prodMk hFv)
    have hG_bdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      refine ⟨‖T₀‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (sθ + |s₁ - s₀|) 2 u.1‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ + |t₁ - t₀|) 2 v.1‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      have h1 : ‖G z‖ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ)‖ * ‖T₀ (Fu z)‖ * ‖Fv z‖ :=
        ContinuousLinearMap.norm_besselPotentialPairing_le _ t₀ (T₀ (Fu z)) (Fv z)
      have hFu_le : ‖Fu z‖ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (sθ + |s₁ - s₀|) 2 u.1‖ := by
        rw [show ‖Fu z‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM (s₀ + au + bu * z.re) 2 u.1‖ from
          norm_analyticBesselShift_toBessel hu s₀ au bu z]
        have hle : s₀ + au + bu * z.re ≤ sθ + |s₁ - s₀| := by
          have : -(s₁ - s₀) * z.re ≤ |s₁ - s₀| := by
            have hneg : -(s₁ - s₀) ≤ |s₁ - s₀| := neg_le_abs _
            have hpos : (0 : ℝ) ≤ |s₁ - s₀| := abs_nonneg _
            nlinarith
          simp only [au, bu]
          linarith
        have := BesselPotentialSpace.norm_inclusion_apply_le hle
          (SchwartzMap.toBesselPotentialSpaceCLM (sθ + |s₁ - s₀|) 2 u.1)
        simpa using this
      have hFv_le : ‖Fv z‖ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ + |t₁ - t₀|) 2 v.1‖ := by
        rw [show ‖Fv z‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM (-t₀ + av + bv * z.re) 2 v.1‖ from
          norm_analyticBesselShift_toBessel hv (-t₀) av bv z]
        have hle : -t₀ + av + bv * z.re ≤ -tθ + |t₁ - t₀| := by
          have : (t₁ - t₀) * z.re ≤ |t₁ - t₀| := by
            have hle1 : t₁ - t₀ ≤ |t₁ - t₀| := le_abs_self _
            have hpos : (0 : ℝ) ≤ |t₁ - t₀| := abs_nonneg _
            nlinarith
          simp only [av, bv]
          linarith
        have := BesselPotentialSpace.norm_inclusion_apply_le hle
          (SchwartzMap.toBesselPotentialSpaceCLM (-tθ + |t₁ - t₀|) 2 v.1)
        simpa using this
      calc ‖G z‖ ≤ 1 * (‖T₀‖ * ‖Fu z‖) * ‖Fv z‖ := by
            refine h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul hmul_norm (T₀.le_opNorm (Fu z)) (norm_nonneg _) zero_le_one)
              (norm_nonneg _))
        _ = ‖T₀‖ * ‖Fu z‖ * ‖Fv z‖ := by ring
        _ ≤ ‖T₀‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (sθ + |s₁ - s₀|) 2 u.1‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ + |t₁ - t₀|) 2 v.1‖ := by
            gcongr
    have ha_bd : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)},
        ‖G z‖ ≤ ‖T₀‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
      intro z hz
      have hz0 : z.re = 0 := hz
      have h1 : ‖G z‖ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ)‖ * ‖T₀ (Fu z)‖ * ‖Fv z‖ :=
        ContinuousLinearMap.norm_besselPotentialPairing_le _ t₀ (T₀ (Fu z)) (Fv z)
      have hFu_eq : ‖Fu z‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ := by
        dsimp only [Fu]
        rw [norm_analyticBesselShift_toBessel, hz0,
          show s₀ + au + bu * 0 = sθ by simp only [au]; ring]
      have hFv_eq : ‖Fv z‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
        dsimp only [Fv]
        rw [norm_analyticBesselShift_toBessel, hz0,
          show -t₀ + av + bv * 0 = -tθ by simp only [av]; ring]
      calc ‖G z‖ ≤ 1 * (‖T₀‖ * ‖Fu z‖) * ‖Fv z‖ := by
            refine h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul hmul_norm (T₀.le_opNorm (Fu z)) (norm_nonneg _) zero_le_one)
              (norm_nonneg _))
        _ = ‖T₀‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
            rw [hFu_eq, hFv_eq, one_mul]
    have hb_bd : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)},
        ‖G z‖ ≤ ‖T₁‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
      intro z hz
      have hz1 : z.re = 1 := hz
      have hG1 : G z = (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing t₁ 2 2
          (T₁ (SchwartzMap.toBesselPotentialSpaceCLM s₁ 2 (analyticBesselShift hu au bu z)))
          (SchwartzMap.toBesselPotentialSpaceCLM (-t₁) 2 (analyticBesselShift hv av bv z)) := by
        rw [hG_distr, hagree,
          BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2
            (T₁ (SchwartzMap.toBesselPotentialSpaceCLM s₁ 2 (analyticBesselShift hu au bu z))),
          ContinuousLinearMap.besselPotentialPairing_apply,
          ContinuousLinearMap.besselPotentialPairing_apply]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [mul_comm]
      rw [hG1]
      have h1 := ContinuousLinearMap.norm_besselPotentialPairing_le
        (ContinuousLinearMap.mul ℂ ℂ) t₁
        (T₁ (SchwartzMap.toBesselPotentialSpaceCLM s₁ 2 (analyticBesselShift hu au bu z)))
        (SchwartzMap.toBesselPotentialSpaceCLM (-t₁) 2 (analyticBesselShift hv av bv z))
      have hFu_eq : ‖SchwartzMap.toBesselPotentialSpaceCLM s₁ 2
          (analyticBesselShift hu au bu z)‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ := by
        rw [norm_analyticBesselShift_toBessel, hz1,
          show s₁ + au + bu * 1 = sθ by simp only [au, bu]; ring]
      have hFv_eq : ‖SchwartzMap.toBesselPotentialSpaceCLM (-t₁) 2
          (analyticBesselShift hv av bv z)‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
        rw [norm_analyticBesselShift_toBessel, hz1,
          show -t₁ + av + bv * 1 = -tθ by simp only [av, bv]; ring]
      calc _ ≤ 1 * (‖T₁‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM s₁ 2
              (analyticBesselShift hu au bu z)‖) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-t₁) 2
              (analyticBesselShift hv av bv z)‖ := by
            refine h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul hmul_norm (T₁.le_opNorm _) (norm_nonneg _) zero_le_one)
              (norm_nonneg _))
        _ = ‖T₁‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖ := by
            rw [hFu_eq, hFv_eq, one_mul]
    have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := G) (z := (θ : ℂ)) zero_lt_one ⟨by simpa using hθ0, by simpa using hθ1⟩
      hG_diff.diffContOnCl hG_bdd ha_bd hb_bd
    have hGθ : G (θ : ℂ) = (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr v.1 := by
      rw [hG_distr]
      have huθ : analyticBesselShift hu au bu (θ : ℂ) = u.1 :=
        analyticBesselShift_eq_self hu au bu θ (by simp only [au, bu, sθ]; ring)
      have hvθ : analyticBesselShift hv av bv (θ : ℂ) = v.1 :=
        analyticBesselShift_eq_self hv av bv θ (by simp only [av, bv, tθ]; ring)
      simp only [Fu, huθ, hvθ]
    rw [hGθ] at hhad
    simp only [Complex.ofReal_re, sub_zero, div_one] at hhad
    set Nu : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖
    set Nv : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1‖
    have hrhs : (‖T₀‖ * Nu * Nv) ^ (1 - θ) * (‖T₁‖ * Nu * Nv) ^ θ = M * Nu * Nv := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have hNu : Nu ^ (1 - θ) * Nu ^ θ = Nu := by
        rcases eq_or_lt_of_le (norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1))
          with h0 | hpos
        · change 0 = Nu at h0
          rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
        · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      have hNv : Nv ^ (1 - θ) * Nv ^ θ = Nv := by
        rcases eq_or_lt_of_le (norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 v.1))
          with h0 | hpos
        · change 0 = Nv at h0
          rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
        · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      calc ‖T₀‖ ^ (1 - θ) * Nu ^ (1 - θ) * Nv ^ (1 - θ) * (‖T₁‖ ^ θ * Nu ^ θ * Nv ^ θ)
          = (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ) * (Nu ^ (1 - θ) * Nu ^ θ) *
              (Nv ^ (1 - θ) * Nv ^ θ) := by ring
        _ = M * Nu * Nv := by rw [hNu, hNv]
    exact hhad.trans_eq hrhs
  -- For each band-limited `u`, lift the functional `v ↦ (T₀ u).toDistr v` to `H^{tθ}` via duality.
  let e_v : bandLimitedSubmodule (E := E) →ₗ[ℂ] H^{-tθ}(E, ℂ) :=
    (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) (-tθ) 2).toLinearMap.comp
      (bandLimitedSubmodule (E := E)).subtype
  have he_v_dense : DenseRange e_v := denseRange_bandLimited_toBessel (-tθ)
  let Λ_of : bandLimitedSubmodule (E := E) → StrongDual ℂ H^{-tθ}(E, ℂ) := fun u ↦
    LinearMap.extendOfNorm
      { toFun := fun v : bandLimitedSubmodule (E := E) ↦
          (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr v.1
        map_add' := fun v₁ v₂ ↦ by simp
        map_smul' := fun c v ↦ by simp }
      e_v
  have hΛ_apply : ∀ u v : bandLimitedSubmodule (E := E),
      Λ_of u (e_v v) = (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr v.1 :=
    fun u v ↦ LinearMap.extendOfNorm_eq he_v_dense
      ⟨M * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖, fun w ↦ hpair u w⟩ v
  have hΛ_norm : ∀ u : bandLimitedSubmodule (E := E),
      ‖Λ_of u‖ ≤ M * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ :=
    fun u ↦ LinearMap.opNorm_extendOfNorm_le he_v_dense (by positivity) (fun w ↦ hpair u w)
  -- Convert `Λ_of u` to `H^{tθ}(E, ℂ)` via `(scalarDualEquiv (-tθ)).symm` + `besselCopyEquiv`.
  let lift : bandLimitedSubmodule (E := E) →ₗ[ℂ] H^{tθ}(E, ℂ) :=
    { toFun := fun u ↦ besselCopyEquiv (neg_neg tθ) ((scalarDualEquiv (-tθ)).symm (Λ_of u))
      map_add' := fun u₁ u₂ ↦ by
        apply BesselPotentialSpace.ext
        ext φ
        have hΛ_add : Λ_of (u₁ + u₂) = Λ_of u₁ + Λ_of u₂ := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          have heq : (Λ_of (u₁ + u₂) : H^{-tθ}(E, ℂ) → ℂ) =
              (Λ_of u₁ + Λ_of u₂ : H^{-tθ}(E, ℂ) → ℂ) :=
            he_v_dense.equalizer (Λ_of (u₁ + u₂)).continuous (Λ_of u₁ + Λ_of u₂).continuous
              (funext fun v ↦ by simp [hΛ_apply])
          exact congrFun heq x
        rw [toDistr_besselCopyEquiv, BesselPotentialSpace.toDistr_add,
          toDistr_besselCopyEquiv, toDistr_besselCopyEquiv,
          toDistr_scalarDualEquiv_symm_apply, hΛ_add, add_apply,
          add_apply, toDistr_scalarDualEquiv_symm_apply, toDistr_scalarDualEquiv_symm_apply]
      map_smul' := fun c u ↦ by
        apply BesselPotentialSpace.ext
        ext φ
        have hΛ_smul : Λ_of (c • u) = c • Λ_of u := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          have heq : (Λ_of (c • u) : H^{-tθ}(E, ℂ) → ℂ) = (c • Λ_of u : H^{-tθ}(E, ℂ) → ℂ) :=
            he_v_dense.equalizer (Λ_of (c • u)).continuous (c • Λ_of u).continuous
              (funext fun v ↦ by simp [hΛ_apply])
          exact congrFun heq x
        rw [toDistr_besselCopyEquiv, RingHom.id_apply, BesselPotentialSpace.toDistr_smul,
          toDistr_besselCopyEquiv, toDistr_scalarDualEquiv_symm_apply, hΛ_smul, smul_apply,
          smul_apply, toDistr_scalarDualEquiv_symm_apply] }
  have hlift_norm : ∀ u : bandLimitedSubmodule (E := E),
      ‖lift u‖ ≤ M * ‖SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1‖ := fun u ↦ by
    change ‖besselCopyEquiv (neg_neg tθ) ((scalarDualEquiv (-tθ)).symm (Λ_of u))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact hΛ_norm u
  -- Extend `lift` from band-limited functions to all of `H^{sθ}(E, ℂ)`.
  let e_u : bandLimitedSubmodule (E := E) →ₗ[ℂ] H^{sθ}(E, ℂ) :=
    (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) sθ 2).toLinearMap.comp
      (bandLimitedSubmodule (E := E)).subtype
  have he_u_dense : DenseRange e_u := denseRange_bandLimited_toBessel sθ
  let T : H^{sθ}(E, ℂ) →L[ℂ] H^{tθ}(E, ℂ) := lift.extendOfNorm e_u
  refine ⟨T, LinearMap.opNorm_extendOfNorm_le he_u_dense hM0 hlift_norm, fun φ ↦ ?_⟩
  -- First check agreement on band-limited `u`, then pass to general `φ`.
  have hT_bl : ∀ u : bandLimitedSubmodule (E := E),
      (T (SchwartzMap.toBesselPotentialSpaceCLM sθ 2 u.1)).toDistr =
        (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr := by
    intro u
    have hTu : T (e_u u) = lift u := LinearMap.extendOfNorm_eq he_u_dense ⟨M, hlift_norm⟩ u
    change (T (e_u u)).toDistr = _
    rw [hTu]
    ext ψ
    obtain ⟨seq, hseq_bl, hseq_tend⟩ := exists_bandLimited_tendsto ψ
    have hL : Tendsto (fun k ↦ (lift u).toDistr (seq k)) atTop (𝓝 ((lift u).toDistr ψ)) := by
      have h1 : ∀ k, (lift u).toDistr (seq k) =
          Λ_of u (SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 (seq k)) := fun k ↦ by
        simp [lift, toDistr_besselCopyEquiv, toDistr_scalarDualEquiv_symm_apply]
      have h2 : (lift u).toDistr ψ =
          Λ_of u (SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 ψ) := by
        simp [lift, toDistr_besselCopyEquiv, toDistr_scalarDualEquiv_symm_apply]
      simp_rw [h1, h2]
      exact (Λ_of u).continuous.continuousAt.tendsto.comp (hseq_tend (-tθ))
    have hR : Tendsto
        (fun k ↦ (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr (seq k))
        atTop (𝓝 ((T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr ψ)) := by
      let y₀ : H^{-(-t₀)}(E, ℂ) :=
        besselCopyEquiv (neg_neg t₀).symm (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1))
      have h1 : ∀ k, (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr (seq k) =
          scalarDualEquiv (-t₀) y₀ (SchwartzMap.toBesselPotentialSpaceCLM (-t₀) 2 (seq k)) :=
        fun k ↦ by rw [scalarDualEquiv_toBessel_right, toDistr_besselCopyEquiv]
      have h2 : (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr ψ =
          scalarDualEquiv (-t₀) y₀ (SchwartzMap.toBesselPotentialSpaceCLM (-t₀) 2 ψ) := by
        rw [scalarDualEquiv_toBessel_right, toDistr_besselCopyEquiv]
      simp_rw [h1, h2]
      exact (scalarDualEquiv (-t₀) y₀).continuous.continuousAt.tendsto.comp (hseq_tend (-t₀))
    have heq_seq : ∀ k, (lift u).toDistr (seq k) =
        (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 u.1)).toDistr (seq k) := fun k ↦ by
      have hk : (lift u).toDistr (seq k) = Λ_of u (e_v ⟨seq k, hseq_bl k⟩) := by
        simp [lift, toDistr_besselCopyEquiv, toDistr_scalarDualEquiv_symm_apply, e_v]
      rw [hk, hΛ_apply]
    exact tendsto_nhds_unique (hL.congr heq_seq) hR
  -- Now approximate arbitrary `φ` by band-limited `seq k`.
  obtain ⟨seq, hseq_bl, hseq_tend⟩ := exists_bandLimited_tendsto φ
  ext ψ
  have hL : Tendsto (fun k ↦ (T (SchwartzMap.toBesselPotentialSpaceCLM sθ 2 (seq k))).toDistr ψ)
      atTop (𝓝 ((T (SchwartzMap.toBesselPotentialSpaceCLM sθ 2 φ)).toDistr ψ)) := by
    have h1 : ∀ w : H^{tθ}(E, ℂ), w.toDistr ψ =
        (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing tθ 2 2 w
          (SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 ψ) := fun w ↦ by
      rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 w ψ,
        ContinuousLinearMap.besselPotentialPairing_apply,
        ContinuousLinearMap.besselPotentialPairing_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [mul_comm]
    simp_rw [h1]
    have hcont : Continuous (fun w : H^{tθ}(E, ℂ) ↦
        (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing tθ 2 2 w
          (SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 ψ)) :=
      ((ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing tθ 2 2).flip
        (SchwartzMap.toBesselPotentialSpaceCLM (-tθ) 2 ψ) |>.continuous
    exact (hcont.comp T.continuous).continuousAt.tendsto.comp (hseq_tend sθ)
  have hR : Tendsto (fun k ↦ (T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 (seq k))).toDistr ψ)
      atTop (𝓝 ((T₀ (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 φ)).toDistr ψ)) := by
    have h1 : ∀ w : H^{t₀}(E, ℂ), w.toDistr ψ =
        (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing t₀ 2 2 w
          (SchwartzMap.toBesselPotentialSpaceCLM (-t₀) 2 ψ) := fun w ↦ by
      rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 w ψ,
        ContinuousLinearMap.besselPotentialPairing_apply,
        ContinuousLinearMap.besselPotentialPairing_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [mul_comm]
    simp_rw [h1]
    have hcont : Continuous (fun w : H^{t₀}(E, ℂ) ↦
        (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing t₀ 2 2 w
          (SchwartzMap.toBesselPotentialSpaceCLM (-t₀) 2 ψ)) :=
      ((ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing t₀ 2 2).flip
        (SchwartzMap.toBesselPotentialSpaceCLM (-t₀) 2 ψ) |>.continuous
    exact (hcont.comp T₀.continuous).continuousAt.tendsto.comp (hseq_tend s₀)
  exact tendsto_nhds_unique
    (hL.congr fun k ↦ congrFun (congrArg DFunLike.coe (hT_bl ⟨seq k, hseq_bl k⟩)) ψ) hR

/-- Interpolating an order-preserving Schwartz linear map from all integer orders $k \in \mathbb{Z}$
to any real order $s \in \mathbb{R}$. -/
lemma exists_norm_schwartzLM_toBessel_le
    (L : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ))
    (hint : ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(E, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (L u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖)
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(E, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (L u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  let k : ℤ := ⌊s⌋
  let θ : ℝ := s - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le s)
  have hθ1 : θ ≤ 1 := by linarith [Int.lt_floor_add_one s]
  obtain ⟨C₀, _, hle₀⟩ := hint k
  obtain ⟨C₁, _, hle₁⟩ := hint (k + 1)
  let T₀ : H^{(k : ℝ)}(E, ℂ) →L[ℂ] H^{(k : ℝ)}(E, ℂ) :=
    LinearMap.extendOfNorm
      ((SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap.comp L)
      (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap
  let T₁ : H^{((k + 1 : ℤ) : ℝ)}(E, ℂ) →L[ℂ] H^{((k + 1 : ℤ) : ℝ)}(E, ℂ) :=
    LinearMap.extendOfNorm
      ((SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℤ) : ℝ) 2).toLinearMap.comp L)
      (SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℤ) : ℝ) 2).toLinearMap
  have hT₀ : ∀ φ : 𝓢(E, ℂ),
      T₀ (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 φ) =
        SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (L φ) :=
    fun φ ↦ LinearMap.extendOfNorm_eq
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (k : ℝ) ENNReal.ofNat_ne_top)
      ⟨C₀, hle₀⟩ φ
  have hT₁ : ∀ φ : 𝓢(E, ℂ),
      T₁ (SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℤ) : ℝ) 2 φ) =
        SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℤ) : ℝ) 2 (L φ) :=
    fun φ ↦ LinearMap.extendOfNorm_eq
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) ((k + 1 : ℤ) : ℝ)
        ENNReal.ofNat_ne_top)
      ⟨C₁, hle₁⟩ φ
  have hagree : ∀ φ : 𝓢(E, ℂ),
      (T₀ (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 φ)).toDistr =
        (T₁ (SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℤ) : ℝ) 2 φ)).toDistr :=
    fun φ ↦ by rw [hT₀, hT₁]; simp
  obtain ⟨T, _, hT⟩ := exists_bessel_interp hθ0 hθ1 T₀ T₁ hagree
  have hs_eq : (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℤ) : ℝ) = s := by
    simp only [θ, Int.cast_add, Int.cast_one]; ring
  refine ⟨‖T‖, norm_nonneg T, fun u ↦ ?_⟩
  have hTu : T (SchwartzMap.toBesselPotentialSpaceCLM
        ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℤ) : ℝ)) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM
        ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℤ) : ℝ)) 2 (L u) := by
    apply BesselPotentialSpace.ext
    rw [hT u, hT₀ u]
    simp
  have hbound := T.le_opNorm
    (SchwartzMap.toBesselPotentialSpaceCLM ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℤ) : ℝ)) 2 u)
  rw [hTu] at hbound
  have hnorm_eq : ∀ w : 𝓢(E, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 w‖ =
        ‖SchwartzMap.toBesselPotentialSpaceCLM ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℤ) : ℝ)) 2 w‖ :=
    fun w ↦ by rw [← besselCopyEquiv_toBessel hs_eq, LinearIsometryEquiv.norm_map]
  rw [hnorm_eq (L u), hnorm_eq u]
  exact hbound

end ComplexInterpolation

section DerivativesAndTranslations

/-- Exact Bessel-potential order-shift norm identity on $\mathbb{R}^d$:
$\|u\|_{H^{s+1}}^2 = \|u\|_{H^s}^2 + (2\pi)^{-2} \sum_{j=1}^d \|\partial_j u\|_{H^s}^2$. -/
lemma norm_toBessel_add_one_sq {d : ℕ} (s : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 +
        ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 := by
  simp_rw [norm_toBessel_sq_eq_integral]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_rpow_mul_norm_fourier_sq s _,
    ← integral_const_mul, ← integral_add (integrable_rpow_mul_norm_fourier_sq s u)
      ((integrable_finsetSum _ fun j _ ↦
        integrable_rpow_mul_norm_fourier_sq s _).const_mul _)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hsum : ∑ j : Fin d, (1 + ‖ξ‖ ^ 2) ^ s *
      ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2 =
      (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2) := by
    have hterm : ∀ j : Fin d,
        (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2 =
          (ξ j) ^ 2 * ((2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2)) := fun j ↦ by
      rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_real,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, Real.norm_eq_abs]
      ring_nf
      rw [sq_abs]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hsum, Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2), Real.rpow_one]
  have hpi : ((2 * π) ^ 2)⁻¹ * (2 * π) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  calc (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) * ‖𝓕 u ξ‖ ^ 2
      = (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 +
          1 * (‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2)) := by ring
    _ = (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 +
          ((2 * π) ^ 2)⁻¹ * (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2)) := by
          rw [hpi]
    _ = (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 +
          ((2 * π) ^ 2)⁻¹ * ((2 * π) ^ 2 * ‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2)) := by
          ring

/-- Directional derivative $H^s(\mathbb{R}^d, \mathbb{C}) \to H^{s - 1}(\mathbb{R}^d, \mathbb{C})$
along coordinate direction $j$, agreeing with $\partial_{e_j}$ on Schwartz space. -/
def coordDerivSobolev {d : ℕ} (s : ℝ) (j : Fin d) :
    H^{s}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] H^{s - 1}(TauCeti.CoordinateSpace d, ℂ) :=
  LinearMap.extendOfNorm
    ((SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2).toLinearMap.comp
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(TauCeti.CoordinateSpace d, ℂ)
        (EuclideanSpace.single j (1 : ℝ))).toLinearMap)
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

lemma norm_toBessel_coordDeriv_le {d : ℕ} (s : ℝ) (j : Fin d)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
        (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ≤
      (2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  have hsq := norm_toBessel_add_one_sq (s - 1) u
  have hs1 : s - 1 + 1 = s := sub_add_cancel s 1
  rw [hs1] at hsq
  have hj : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
      (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 ≤
      ∑ i : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun i : Fin d ↦
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (∂_{EuclideanSpace.single i (1 : ℝ)} u)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hle : ((2 * π) ^ 2)⁻¹ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
      (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 := by
    have h0 : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u‖ ^ 2 := sq_nonneg _
    nlinarith [inv_nonneg.mpr (sq_nonneg (2 * π))]
  have hmul : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
      (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 ≤
      ((2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) ^ 2 := by
    rw [mul_pow]
    have hpos : (0 : ℝ) < (2 * π) ^ 2 := by positivity
    exact (inv_mul_le_iff₀ hpos).mp hle
  have hrhs0 : 0 ≤ (2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by positivity
  nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
    (∂_{EuclideanSpace.single j (1 : ℝ)} u))]

@[simp]
lemma coordDerivSobolev_toBessel {d : ℕ} (s : ℝ) (j : Fin d)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    coordDerivSobolev s j (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
        (∂_{EuclideanSpace.single j (1 : ℝ)} u) :=
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ⟨2 * π, norm_toBessel_coordDeriv_le s j⟩ u

lemma norm_coordDerivSobolev_le {d : ℕ} (s : ℝ) (j : Fin d) :
    ‖coordDerivSobolev (d := d) s j‖ ≤ 2 * π :=
  LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    (by positivity) (norm_toBessel_coordDeriv_le s j)

/-- Translation of a Schwartz function $(T_a u)(x) = u(x - a)$. -/
def translateSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) :
    𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) where
  toFun u :=
    { toFun := fun x ↦ u (x - a)
      smooth' := u.smooth'.comp (contDiff_id.sub contDiff_const)
      decay' := fun k n ↦ by
        obtain ⟨C, hC⟩ := u.decay' 0 n
        obtain ⟨Ck, hCk⟩ := u.decay' k n
        refine ⟨(2 ^ k) * (Ck + ‖a‖ ^ k * C), fun x ↦ ?_⟩
        have hiter : iteratedFDeriv ℝ n (fun y ↦ u (y - a)) x =
            iteratedFDeriv ℝ n u (x - a) := by
          have heq : (fun y ↦ u (y - a)) = fun y ↦ u (y + (-a)) := by ext y; rw [sub_eq_add_neg]
          rw [heq, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
        rw [hiter]
        have htri : ‖x‖ ^ k ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by
          have h1 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
          have h2 : ‖x - a‖ + ‖a‖ ≤ 2 * max ‖x - a‖ ‖a‖ := by
            linarith [le_max_left ‖x - a‖ ‖a‖, le_max_right ‖x - a‖ ‖a‖]
          calc ‖x‖ ^ k ≤ (2 * max ‖x - a‖ ‖a‖) ^ k :=
                pow_le_pow_left₀ (norm_nonneg x) (h1.trans h2) k
            _ = 2 ^ k * (max ‖x - a‖ ‖a‖) ^ k := mul_pow _ _ _
            _ ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by
                gcongr
                rcases le_total ‖x - a‖ ‖a‖ with hle | hle
                · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (x - a)) k]
                · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg a) k]
        have h0 : ‖iteratedFDeriv ℝ n (u : E → ℂ) (x - a)‖ ≤ C := by
          have hC' : ‖x - a‖ ^ 0 * ‖iteratedFDeriv ℝ n (u : E → ℂ) (x - a)‖ ≤ C := hC (x - a)
          simpa only [pow_zero, one_mul] using hC'
        have hk : ‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n (u : E → ℂ) (x - a)‖ ≤ Ck := hCk (x - a)
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u (x - a)‖
            ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) * ‖iteratedFDeriv ℝ n u (x - a)‖ :=
              mul_le_mul_of_nonneg_right htri (norm_nonneg _)
          _ = 2 ^ k * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n u (x - a)‖ +
                ‖a‖ ^ k * ‖iteratedFDeriv ℝ n u (x - a)‖) := by ring
          _ ≤ 2 ^ k * (Ck + ‖a‖ ^ k * C) := by gcongr }
  map_add' u v := by ext x; rfl
  map_smul' c u := by ext x; rfl

@[simp]
lemma translateSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (u : 𝓢(E, ℂ)) (x : E) :
    translateSchwartz a u x = u (x - a) := by
  rfl

lemma fourier_translateSchwartz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a : E) (u : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (translateSchwartz a u) ξ = Real.fourierChar (-(⟪a, ξ⟫ : ℝ)) • 𝓕 u ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  change (∫ x : E, Real.fourierChar (-⟪x, ξ⟫) • u (x - a)) = _
  rw [← integral_add_right_eq_self (fun x : E ↦ Real.fourierChar (-⟪x, ξ⟫) • u (x - a)) a]
  simp only [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul,
    Circle.smul_def, Circle.coe_mul, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

lemma norm_toBessel_translateSchwartz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (a : E) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz a u)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz a u)‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 := by
    rw [norm_toBessel_sq_eq_integral, norm_toBessel_sq_eq_integral]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_translateSchwartz, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe,
      one_mul]
  nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz a u)),
    norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)]

/-- Translation by $a \in E$ as an exact linear isometry equivalence of $H^s(E, \mathbb{C})$
sending $u \mapsto u(\cdot - a)$ on Schwartz functions. -/
def translateSobolev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (a : E) : H^{s}(E, ℂ) ≃ₗᵢ[ℂ] H^{s}(E, ℂ) :=
  let fwd : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
    LinearMap.extendOfNorm
      ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap.comp (translateSchwartz a))
      (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap
  let bwd : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
    LinearMap.extendOfNorm
      ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap.comp (translateSchwartz (-a)))
      (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap
  have hfwd_eq : ∀ u : 𝓢(E, ℂ),
      fwd (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz a u) :=
    fun u ↦ LinearMap.extendOfNorm_eq
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
      ⟨1, fun v ↦ by rw [one_mul]; exact (norm_toBessel_translateSchwartz s a v).le⟩ u
  have hbwd_eq : ∀ u : 𝓢(E, ℂ),
      bwd (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz (-a) u) :=
    fun u ↦ LinearMap.extendOfNorm_eq
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
      ⟨1, fun v ↦ by rw [one_mul]; exact (norm_toBessel_translateSchwartz s (-a) v).le⟩ u
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun x ↦ by
      have hcomp : bwd.comp fwd = ContinuousLinearMap.id ℂ H^{s}(E, ℂ) := by
        refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
        rw [ContinuousLinearMap.comp_apply, hfwd_eq, hbwd_eq, ContinuousLinearMap.id_apply]
        congr 1; ext y; simp
      exact congrFun (congrArg DFunLike.coe hcomp) x
    right_inv := fun x ↦ by
      have hcomp : fwd.comp bwd = ContinuousLinearMap.id ℂ H^{s}(E, ℂ) := by
        refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
        rw [ContinuousLinearMap.comp_apply, hbwd_eq, hfwd_eq, ContinuousLinearMap.id_apply]
        congr 1; ext y; simp
      exact congrFun (congrArg DFunLike.coe hcomp) x
    norm_map' := fun x ↦ by
      have hd : DenseRange (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2) :=
        SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top
      have heq : (fun y : H^{s}(E, ℂ) ↦ ‖fwd y‖) = fun y ↦ ‖y‖ :=
        hd.equalizer (continuous_norm.comp fwd.continuous) continuous_norm
          (funext fun u ↦ by simp [hfwd_eq, norm_toBessel_translateSchwartz])
      exact congrFun heq x }

@[simp]
lemma translateSobolev_toBessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (a : E) (u : 𝓢(E, ℂ)) :
    translateSobolev s a (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz a u) := by
  dsimp only [translateSobolev]
  exact LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ⟨1, fun v ↦ by rw [one_mul]; exact (norm_toBessel_translateSchwartz s a v).le⟩ u

@[simp]
lemma translateSobolev_symm_toBessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (a : E) (u : 𝓢(E, ℂ)) :
    (translateSobolev s a).symm (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (translateSchwartz (-a) u) := by
  dsimp only [translateSobolev]
  exact LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ⟨1, fun v ↦ by rw [one_mul]; exact (norm_toBessel_translateSchwartz s (-a) v).le⟩ u

end DerivativesAndTranslations

end Microlocal
