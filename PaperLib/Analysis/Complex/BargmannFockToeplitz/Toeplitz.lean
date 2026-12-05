module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.Complex.BargmannFockToeplitz.FaberKrahn
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bergman–Fock Orthogonal Projection and Bounded Toeplitz Operators

For a Gaussian scale parameter `α > 0`, this module develops the orthogonal Bergman–Fock projection
`PaperLib.Complex.fockProjection α : Lp ℂ 2 (gaussianPlanarMeasure α) →L[ℂ] BargmannFockSpace α`
and the bounded-symbol Toeplitz operator calculus on `_root_.Complex.BargmannFockSpace α`:
1. **Mutual absolute continuity and `L∞` norm invariance**: `gaussianPlanarMeasure α` and planar
   Lebesgue `volume` are mutually absolutely continuous (`0 < α`), identifying null sets,
   null-measurable sets, almost-everywhere predicates, `eLpNorm · ∞`, `MemLp · ∞`, and `L∞` norms.
2. **Orthogonal Bergman–Fock projection**: `fockProjection α` and `starProjection` have operator
   norm `1`, with reproducing-kernel integral formula and pointwise growth bound
   `exp (α / 2 * ‖z‖ ^ 2) * ‖u‖`.
3. **Bounded-symbol Bargmann–Fock Toeplitz operators**: `fockToeplitzLp α`, `fockToeplitzFun α`,
   and `fockToeplitzReal α`, with kernel integral formulas, sesquilinear pairings, adjoint
   `(T_φ)† = T_{conj φ}`, self-adjointness and positivity, and Rayleigh supremum norm identities.
4. **Phase-space localization Toeplitz operators**: `fockLocalization α Ω hΩ` is self-adjoint and
   positive with quadratic form `∫_Ω ‖f z‖ ^ 2 dμ_α`, obeys the sharp Nicola–Tilli Faber–Krahn norm
   bound `1 - exp (-(α / π) * volume.real Ω)` when `volume Ω ≠ ∞`, and attains exact equality
   `1 - exp (-α * R ^ 2)` on open and closed Euclidean discs.

## Main declarations

- `PaperLib.Complex.gaussianPlanarMeasure_absolutelyContinuous`,
  `PaperLib.Complex.volume_absolutelyContinuous_gaussianPlanarMeasure`,
  `PaperLib.Complex.gaussianPlanarMeasure_eq_zero_iff`,
  `PaperLib.Complex.nullMeasurableSet_gaussianPlanarMeasure_iff`,
  `PaperLib.Complex.ae_gaussianPlanarMeasure_iff`,
  `PaperLib.Complex.eLpNorm_top_gaussianPlanarMeasure_eq`,
  `PaperLib.Complex.memLp_top_gaussianPlanarMeasure_iff`,
  `PaperLib.Complex.norm_toLp_top_gaussianPlanarMeasure_eq`
- `PaperLib.Complex.BargmannFockSpace.toLpCLM`, `PaperLib.Complex.fockProjection`,
  `PaperLib.Complex.toLp_fockProjection`, `PaperLib.Complex.fockProjection_toLp`,
  `PaperLib.Complex.inner_fockProjection_right`, `PaperLib.Complex.inner_fockProjection_left`,
  `PaperLib.Complex.norm_fockProjection`,
  `PaperLib.Complex.norm_starProjection_bargmannFockSubmodule`,
  `PaperLib.Complex.fockProjection_apply`, `PaperLib.Complex.norm_fockProjection_pointwise_le`,
  `PaperLib.Complex.fockProjection_toLp_conj`, `PaperLib.Complex.not_injective_fockProjection`
- `PaperLib.Complex.fockToeplitzLp`, `PaperLib.Complex.fockToeplitzFun`,
  `PaperLib.Complex.fockToeplitzReal`, `PaperLib.Complex.norm_fockToeplitzLp_le`,
  `PaperLib.Complex.norm_fockToeplitzFun_le`, `PaperLib.Complex.norm_fockToeplitzReal_le`,
  `PaperLib.Complex.fockToeplitzFun_apply`, `PaperLib.Complex.fockToeplitzReal_apply`,
  `PaperLib.Complex.inner_fockToeplitzFun_right`,
  `PaperLib.Complex.inner_fockToeplitzReal_self`, `PaperLib.Complex.adjoint_fockToeplitzFun`,
  `PaperLib.Complex.isSelfAdjoint_fockToeplitzReal`,
  `PaperLib.Complex.isPositive_fockToeplitzReal_of_ae_nonneg`,
  `PaperLib.Complex.norm_fockToeplitzReal_eq_sSup_sphere`,
  `PaperLib.Complex.norm_fockToeplitzReal_le_sSup_sphere_abs_integral`,
  `PaperLib.Complex.norm_fockToeplitzReal_le_of_forall_norm_eq_one`
- `PaperLib.Complex.memLp_top_indicator_one`, `PaperLib.Complex.fockLocalization`,
  `PaperLib.Complex.isSelfAdjoint_fockLocalization`,
  `PaperLib.Complex.isPositive_fockLocalization`, `PaperLib.Complex.inner_fockLocalization_self`,
  `PaperLib.Complex.norm_fockLocalization_le`, `PaperLib.Complex.norm_fockLocalization_ball`,
  `PaperLib.Complex.norm_fockLocalization_ball_eq_one_sub_exp_mul_sq`,
  `PaperLib.Complex.norm_fockLocalization_closedBall`,
  `PaperLib.Complex.norm_fockLocalization_closedBall_eq_one_sub_exp_mul_sq`,
  `PaperLib.Complex.fockLocalization_ball_eq_closedBall`

## References

- V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform.
  Part I*, Comm. Pure Appl. Math. (1961). DOI: 10.1002/cpa.3160140303.
- C. A. Berger and L. A. Coburn, *Toeplitz operators on the Segal–Bargmann space*, Trans. Amer.
  Math. Soc. (1987). DOI: 10.1090/s0002-9947-1987-0882716-4.
- K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics 263, Springer, 2012.
  DOI: 10.1007/978-1-4419-8801-0.
- F. Nicola and P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  Invent. Math. 230 (2022), no. 1, 1–30. DOI: 10.1007/s00222-022-01119-8.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace PaperLib.Complex

open _root_.Complex _root_.Complex.BargmannFockSpace

/-! ### 1. Mutual Absolute Continuity of `gaussianPlanarMeasure α` and Planar `volume` -/

section MeasureEquivalence

/-- `gaussianPlanarMeasure α` is absolutely continuous with respect to planar `volume`. -/
theorem gaussianPlanarMeasure_absolutelyContinuous {α : ℝ} : gaussianPlanarMeasure α ≪ volume := by
  rw [gaussianPlanarMeasure_def]
  exact withDensity_absolutelyContinuous volume (gaussianPlanarDensity α)

/-- For `α > 0`, planar `volume` is absolutely continuous with respect to `gaussianPlanarMeasure α`
since the Gaussian density is strictly positive everywhere on `ℂ`. -/
theorem volume_absolutelyContinuous_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) :
    volume ≪ gaussianPlanarMeasure α := by
  rw [gaussianPlanarMeasure_def]
  refine withDensity_absolutelyContinuous' (measurable_gaussianPlanarDensity α).aemeasurable ?_
  exact ae_of_all _ fun z ↦ by
    rw [gaussianPlanarDensity_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

/-- For `α > 0`, `gaussianPlanarMeasure α` and planar `volume` have identical null sets. -/
@[simp, grind =] theorem gaussianPlanarMeasure_eq_zero_iff {α : ℝ} (hα : 0 < α) {s : Set ℂ} :
    gaussianPlanarMeasure α s = 0 ↔ volume s = 0 :=
  ⟨fun hs ↦ volume_absolutelyContinuous_gaussianPlanarMeasure hα hs,
    fun hs ↦ gaussianPlanarMeasure_absolutelyContinuous hs⟩

/-- For `α > 0`, `gaussianPlanarMeasure α` and `volume` have identical null-measurable sets. -/
theorem nullMeasurableSet_gaussianPlanarMeasure_iff {α : ℝ} (hα : 0 < α) {s : Set ℂ} :
    NullMeasurableSet s (gaussianPlanarMeasure α) ↔ NullMeasurableSet s volume :=
  ⟨fun hs ↦ hs.mono_ac (volume_absolutelyContinuous_gaussianPlanarMeasure hα),
    fun hs ↦ hs.mono_ac gaussianPlanarMeasure_absolutelyContinuous⟩

/-- For `α > 0`, almost-everywhere predicates under `gaussianPlanarMeasure α` and `volume` agree. -/
theorem ae_gaussianPlanarMeasure_iff {α : ℝ} (hα : 0 < α) {p : ℂ → Prop} :
    (∀ᵐ z ∂gaussianPlanarMeasure α, p z) ↔ ∀ᵐ z ∂volume, p z := by
  simp only [ae_iff, gaussianPlanarMeasure_eq_zero_iff hα]

/-- For `α > 0`, almost-everywhere equality under `gaussianPlanarMeasure α` and `volume` agree. -/
theorem ae_eq_gaussianPlanarMeasure_iff {α : ℝ} (hα : 0 < α) {β : Type*} {f g : ℂ → β} :
    f =ᵐ[gaussianPlanarMeasure α] g ↔ f =ᵐ[volume] g :=
  ae_gaussianPlanarMeasure_iff hα

/-- For `α > 0`, `eLpNorm φ ∞` under `gaussianPlanarMeasure α` equals `eLpNorm φ ∞` on `volume`. -/
theorem eLpNorm_top_gaussianPlanarMeasure_eq {E : Type*} [NormedAddCommGroup E] {α : ℝ}
    (hα : 0 < α) (φ : ℂ → E) :
    eLpNorm φ ∞ (gaussianPlanarMeasure α) = eLpNorm φ ∞ volume := by
  have hac₁ : gaussianPlanarMeasure α ≪ volume := gaussianPlanarMeasure_absolutelyContinuous
  have hac₂ : volume ≪ gaussianPlanarMeasure α :=
    volume_absolutelyContinuous_gaussianPlanarMeasure hα
  by_cases hmeas : AEStronglyMeasurable φ volume
  · rw [eLpNorm_exponent_top (hmeas.mono_ac hac₁), eLpNorm_exponent_top hmeas]
    exact le_antisymm (eLpNormEssSup_mono_measure φ hac₁) (eLpNormEssSup_mono_measure φ hac₂)
  · have hmeas' : ¬ AEStronglyMeasurable φ (gaussianPlanarMeasure α) := fun h ↦
      hmeas (h.mono_ac hac₂)
    rw [eLpNorm_of_not_aestronglyMeasurable hmeas', eLpNorm_of_not_aestronglyMeasurable hmeas]

/-- For `α > 0`, `MemLp φ ∞ (gaussianPlanarMeasure α)` is equivalent to `MemLp φ ∞ volume`. -/
theorem memLp_top_gaussianPlanarMeasure_iff {E : Type*} [NormedAddCommGroup E] {α : ℝ}
    (hα : 0 < α) {φ : ℂ → E} :
    MemLp φ ∞ (gaussianPlanarMeasure α) ↔ MemLp φ ∞ volume := by
  simp only [memLp_iff, eLpNorm_top_gaussianPlanarMeasure_eq hα]

/-- For `α > 0` and `φ ∈ L∞(ℂ, volume)`, its `L∞` class norm in `Lp E ∞ (gaussianPlanarMeasure α)`
equals `‖hφ.toLp φ‖` in `Lp E ∞ volume`. -/
theorem norm_toLp_top_gaussianPlanarMeasure_eq {E : Type*} [NormedAddCommGroup E] {α : ℝ}
    (hα : 0 < α) {φ : ℂ → E} (hφ : MemLp φ ∞ volume) :
    ‖((memLp_top_gaussianPlanarMeasure_iff hα).mpr hφ).toLp φ‖ = ‖hφ.toLp φ‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_top_gaussianPlanarMeasure_eq hα φ]
end MeasureEquivalence

/-! ### 2. Orthogonal Bergman–Fock Projection -/

/-- Completeness of `↥(bargmannFockSubmodule α)` for `α > 0`. -/
instance instCompleteSpaceBargmannFockSubmodule (α : ℝ) [Fact (0 < α)] :
    CompleteSpace ↥(bargmannFockSubmodule α) :=
  _root_.Complex.BargmannFockSpace.instCompleteSpace α

/-- Continuous linear isometric inclusion of `BargmannFockSpace α` into `L²(μ_α)`. -/
def BargmannFockSpace.toLpCLM (α : ℝ) :
    BargmannFockSpace α →L[ℂ] Lp ℂ 2 (gaussianPlanarMeasure α) :=
  (bargmannFockSubmodule α).subtypeL

/-- Definitional equation for `BargmannFockSpace.toLpCLM`. -/
theorem BargmannFockSpace.toLpCLM_def (α : ℝ) :
    BargmannFockSpace.toLpCLM α = (bargmannFockSubmodule α).subtypeL := by rfl

/-- Pointwise evaluation of `BargmannFockSpace.toLpCLM` agrees with
`_root_.Complex.BargmannFockSpace.toLp`. -/
@[simp, grind =] theorem BargmannFockSpace.toLpCLM_apply (α : ℝ) (f : BargmannFockSpace α) :
    BargmannFockSpace.toLpCLM α f = _root_.Complex.BargmannFockSpace.toLp α f := by rfl

/-- Operator-norm bound `‖BargmannFockSpace.toLpCLM α‖ ≤ 1`. -/
theorem BargmannFockSpace.norm_toLpCLM_le (α : ℝ) : ‖BargmannFockSpace.toLpCLM α‖ ≤ 1 :=
  Submodule.norm_subtypeL_le (bargmannFockSubmodule α)

/-- The orthogonal Bergman–Fock projection `P_α : L²(ℂ, μ_α) →L[ℂ] BargmannFockSpace α` onto the
closed subspace of entire Gaussian square-integrable functions. -/
def fockProjection (α : ℝ) [Fact (0 < α)] :
    Lp ℂ 2 (gaussianPlanarMeasure α) →L[ℂ] BargmannFockSpace α :=
  (bargmannFockSubmodule α).orthogonalProjectionOnto

section FockProjectionAPI

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `PaperLib.Complex.fockProjection`. -/
theorem fockProjection_def :
    fockProjection α = (bargmannFockSubmodule α).orthogonalProjectionOnto := by rfl

/-- Ambient `L²` coercion of `fockProjection α u` via `starProjection`. -/
@[simp] theorem toLp_fockProjection (u : Lp ℂ 2 (gaussianPlanarMeasure α)) :
    _root_.Complex.BargmannFockSpace.toLp α (fockProjection α u) =
      (bargmannFockSubmodule α).starProjection u := by
  rfl

/-- `fockProjection α` acts as the identity on embedded elements of `BargmannFockSpace α`. -/
@[simp] theorem fockProjection_toLp (f : BargmannFockSpace α) :
    fockProjection α (_root_.Complex.BargmannFockSpace.toLp α f) = f :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self f

/-- Composing `fockProjection α` with `BargmannFockSpace.toLpCLM α` yields the identity operator. -/
@[simp] theorem fockProjection_comp_toLpCLM :
    fockProjection α ∘L BargmannFockSpace.toLpCLM α =
      ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  ext f : 1; exact fockProjection_toLp f

/-- Idempotence of `fockProjection α` along `(bargmannFockSubmodule α).starProjection`. -/
@[simp] theorem fockProjection_starProjection (u : Lp ℂ 2 (gaussianPlanarMeasure α)) :
    fockProjection α ((bargmannFockSubmodule α).starProjection u) = fockProjection α u := by
  rw [← toLp_fockProjection, fockProjection_toLp]

/-- Idempotence of the ambient Bargmann–Fock orthogonal projection `starProjection` on `L²(μ_α)`. -/
theorem isIdempotentElem_starProjection_bargmannFockSubmodule :
    IsIdempotentElem (bargmannFockSubmodule α).starProjection :=
  (bargmannFockSubmodule α).isIdempotentElem_starProjection

/-- Self-adjointness of the ambient Bargmann–Fock projection `starProjection` on `L²(μ_α)`. -/
theorem isSelfAdjoint_starProjection_bargmannFockSubmodule :
    IsSelfAdjoint (bargmannFockSubmodule α).starProjection :=
  isSelfAdjoint_starProjection (bargmannFockSubmodule α)

/-- The Hilbert-space adjoint of `fockProjection α` is `BargmannFockSpace.toLpCLM α`. -/
@[simp] theorem adjoint_fockProjection :
    ContinuousLinearMap.adjoint (fockProjection α) = BargmannFockSpace.toLpCLM α := by
  rw [fockProjection_def, BargmannFockSpace.toLpCLM_def]
  exact Submodule.adjoint_orthogonalProjectionOnto (bargmannFockSubmodule α)

/-- The Hilbert-space adjoint of `BargmannFockSpace.toLpCLM α` is `fockProjection α`. -/
@[simp] theorem adjoint_toLpCLM_bargmannFockSpace :
    ContinuousLinearMap.adjoint (BargmannFockSpace.toLpCLM α) = fockProjection α := by
  rw [BargmannFockSpace.toLpCLM_def, fockProjection_def]
  exact Submodule.adjoint_subtypeL (bargmannFockSubmodule α)

/-- Right inner-product adjointness of `fockProjection α`. -/
theorem inner_fockProjection_right (f : BargmannFockSpace α)
    (u : Lp ℂ 2 (gaussianPlanarMeasure α)) :
    ⟪f, fockProjection α u⟫_ℂ = ⟪_root_.Complex.BargmannFockSpace.toLp α f, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left f u

/-- Left inner-product adjointness of `fockProjection α`. -/
theorem inner_fockProjection_left (u : Lp ℂ 2 (gaussianPlanarMeasure α))
    (f : BargmannFockSpace α) :
    ⟪fockProjection α u, f⟫_ℂ = ⟪u, _root_.Complex.BargmannFockSpace.toLp α f⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right f u

/-- Contractivity of `fockProjection α`: `‖fockProjection α u‖ ≤ ‖u‖`. -/
theorem norm_fockProjection_apply_le (u : Lp ℂ 2 (gaussianPlanarMeasure α)) :
    ‖fockProjection α u‖ ≤ ‖u‖ :=
  (bargmannFockSubmodule α).norm_orthogonalProjectionOnto_apply_le u

/-- The operator norm of `fockProjection α` is `1`. -/
@[simp] theorem norm_fockProjection : ‖fockProjection α‖ = 1 := by
  refine (bargmannFockSubmodule α).norm_orthogonalProjectionOnto fun hbot ↦ ?_
  exact fockKernel_ne_zero (α := α) 0 <| _root_.Complex.BargmannFockSpace.toLp_injective α <|
    (Submodule.mem_bot ℂ).mp (hbot ▸ (fockKernel α 0).2)

/-- Operator norm `1` of the ambient Bargmann–Fock projection `starProjection` on `L²(μ_α)`. -/
@[simp] theorem norm_starProjection_bargmannFockSubmodule :
    ‖(bargmannFockSubmodule α).starProjection‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_) ?_
  · simpa [← toLp_fockProjection, _root_.Complex.BargmannFockSpace.norm_toLp] using
      norm_fockProjection_apply_le u
  · simpa [← toLp_fockProjection, _root_.Complex.BargmannFockSpace.norm_toLp] using
      (bargmannFockSubmodule α).starProjection.le_opNorm
        (_root_.Complex.BargmannFockSpace.toLp α (fockNormKernel α 0))

/-- `fockProjection α u = 0` if and only if `u ∈ (bargmannFockSubmodule α)ᗮ`. -/
theorem fockProjection_eq_zero_iff {u : Lp ℂ 2 (gaussianPlanarMeasure α)} :
    fockProjection α u = 0 ↔ u ∈ (bargmannFockSubmodule α)ᗮ :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff

/-- The kernel of `fockProjection α` is `(bargmannFockSubmodule α)ᗮ`. -/
@[simp] theorem ker_fockProjection :
    LinearMap.ker (fockProjection α : Lp ℂ 2 (gaussianPlanarMeasure α) →ₗ[ℂ] BargmannFockSpace α) =
      (bargmannFockSubmodule α)ᗮ :=
  (bargmannFockSubmodule α).ker_orthogonalProjectionOnto

/-- Integrability of `w ↦ u w * conj (fockKernel α z w)` under `gaussianPlanarMeasure α`. -/
theorem integrable_mul_conj_fockKernel (u : Lp ℂ 2 (gaussianPlanarMeasure α)) (z : ℂ) :
    Integrable (fun w : ℂ ↦ (u : ℂ → ℂ) w * conj (fockKernel α z w)) (gaussianPlanarMeasure α) := by
  refine (L2.integrable_inner (𝕜 := ℂ)
    (_root_.Complex.BargmannFockSpace.toLp α (fockKernel α z)) u).congr ?_
  filter_upwards [(fockKernel α z).coeFn_ae_eq] with w hw
  change ⟪(_root_.Complex.BargmannFockSpace.toLp α (fockKernel α z) : ℂ → ℂ) w,
      (u : ℂ → ℂ) w⟫_ℂ =
    (u : ℂ → ℂ) w * conj (fockKernel α z w)
  rw [RCLike.inner_apply, hw]

/-- Pointwise reproducing-kernel integral formula for `fockProjection α`:
`fockProjection α u z = ∫ w, u w * conj (fockKernel α z w) ∂gaussianPlanarMeasure α`. -/
theorem fockProjection_apply (u : Lp ℂ 2 (gaussianPlanarMeasure α)) (z : ℂ) :
    fockProjection α u z =
      ∫ w : ℂ, (u : ℂ → ℂ) w * conj (fockKernel α z w) ∂gaussianPlanarMeasure α := by
  rw [← inner_fockKernel_left z (fockProjection α u), inner_fockProjection_right, L2.inner_def]
  refine integral_congr_ae <| (fockKernel α z).coeFn_ae_eq.mono fun w hw ↦ ?_
  change ⟪(_root_.Complex.BargmannFockSpace.toLp α (fockKernel α z) : ℂ → ℂ) w,
    (u : ℂ → ℂ) w⟫_ℂ = _
  rw [RCLike.inner_apply, hw]

/-- Explicit exponential form of the reproducing-kernel integral formula for `fockProjection α`. -/
theorem fockProjection_apply_exp (u : Lp ℂ 2 (gaussianPlanarMeasure α)) (z : ℂ) :
    fockProjection α u z =
      ∫ w : ℂ, (u : ℂ → ℂ) w * _root_.Complex.exp ((α : ℂ) * z * conj w)
        ∂gaussianPlanarMeasure α := by
  rw [fockProjection_apply]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [fockKernel_apply, ← _root_.Complex.exp_conj]
  simp only [map_mul, _root_.Complex.conj_ofReal, RCLike.conj_conj]

/-- Pointwise reproducing growth bound for `fockProjection α`:
`‖fockProjection α u z‖ ≤ exp (α / 2 * ‖z‖ ^ 2) * ‖u‖`. -/
theorem norm_fockProjection_pointwise_le (u : Lp ℂ 2 (gaussianPlanarMeasure α)) (z : ℂ) :
    ‖fockProjection α u z‖ ≤ Real.exp (α / 2 * ‖z‖ ^ 2) * ‖u‖ :=
  ((fockProjection α u).norm_apply_le z).trans
    (mul_le_mul_of_nonneg_left (norm_fockProjection_apply_le u) (Real.exp_nonneg _))

/-- Nontrivial kernel witness: `fockProjection α` annihilates the `L²(μ_α)` class of `conj`. -/
@[simp] theorem fockProjection_toLp_conj :
    fockProjection α ((memLp_conj_gaussianPlanarMeasure hα.out).toLp (conj : ℂ → ℂ)) = 0 := by
  set u := (memLp_conj_gaussianPlanarMeasure hα.out).toLp (conj : ℂ → ℂ)
  apply (fockMonomialBasis α).repr.injective
  rw [map_zero]; ext n
  rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, coe_fockMonomialBasis,
    inner_fockProjection_right, L2.inner_def]
  have heq : (fun z : ℂ ↦
      ⟪(_root_.Complex.BargmannFockSpace.toLp α (fockMonomial α n) : ℂ → ℂ) z,
        (u : ℂ → ℂ) z⟫_ℂ)
      =ᵐ[gaussianPlanarMeasure α]
      fun z : ℂ ↦
        ((Real.sqrt (α ^ n / n.factorial) : ℝ) : ℂ) * (conj z ^ (n + 1) * z ^ 0) := by
    filter_upwards [(fockMonomial α n).coeFn_ae_eq,
      (memLp_conj_gaussianPlanarMeasure hα.out).coeFn_toLp] with z hm hu
    rw [RCLike.inner_apply, hm, hu, fockMonomial_apply, map_mul, _root_.Complex.conj_ofReal,
      map_pow, pow_succ, pow_zero, mul_one]; ring
  rw [integral_congr_ae heq, integral_const_mul,
    integral_conj_pow_mul_pow_gaussianPlanarMeasure hα.out (n + 1) 0]; simp

/-- Non-injectivity of the Bergman–Fock projection `fockProjection α`. -/
theorem not_injective_fockProjection : ¬ Function.Injective (fockProjection α) := by
  intro hinj
  have hzero : (memLp_conj_gaussianPlanarMeasure hα.out).toLp (conj : ℂ → ℂ) = 0 :=
    hinj (fockProjection_toLp_conj.trans (map_zero (fockProjection α)).symm)
  exact toLp_conj_notMem_bargmannFockSubmodule hα.out (hzero ▸ (bargmannFockSubmodule α).zero_mem)
end FockProjectionAPI

/-! ### 3. Bounded-Symbol Bargmann–Fock Toeplitz Operators (`fockToeplitzLp`, `fockToeplitzFun`) -/

private theorem norm_compress_multiplicationOperator_le {α : ℝ} [Fact (0 < α)]
    (φ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    ‖fockProjection α ∘L Lp.multiplicationOperator φ ∘L BargmannFockSpace.toLpCLM α‖ ≤ ‖φ‖ := by
  calc ‖fockProjection α ∘L Lp.multiplicationOperator φ ∘L BargmannFockSpace.toLpCLM α‖
      ≤ ‖fockProjection α‖ *
          (‖Lp.multiplicationOperator (E := ℂ) φ‖ * ‖BargmannFockSpace.toLpCLM α‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖φ‖ * 1) := by
        gcongr
        exacts [(norm_fockProjection (α := α)).le, Lp.norm_multiplicationOperator_le φ,
          BargmannFockSpace.norm_toLpCLM_le α]
    _ = ‖φ‖ := by ring

/-- The bundled Bargmann–Fock Toeplitz operator map sending `φ : Lp ℂ ∞ (gaussianPlanarMeasure α)`
to the compression `T_φ = P_α M_φ |_{𝓕_α²}` of `Lp.multiplicationOperator φ`. -/
def fockToeplitzLp (α : ℝ) [Fact (0 < α)] :
    Lp ℂ ∞ (gaussianPlanarMeasure α) →L[ℂ] BargmannFockSpace α →L[ℂ] BargmannFockSpace α :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        fockProjection α ∘L Lp.multiplicationOperator φ ∘L BargmannFockSpace.toLpCLM α
      map_add' := fun φ ψ ↦ by
        simp only [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' := fun c φ ↦ by
        simp only [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun φ ↦ (one_mul ‖φ‖).symm ▸ norm_compress_multiplicationOperator_le φ

section FockToeplitzLpAPI
variable {α : ℝ} [Fact (0 < α)]

/-- Definitional compression equation for `PaperLib.Complex.fockToeplitzLp`. -/
theorem fockToeplitzLp_def (φ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    fockToeplitzLp α φ =
      fockProjection α ∘L Lp.multiplicationOperator φ ∘L BargmannFockSpace.toLpCLM α := by rfl

/-- Action of `fockToeplitzLp α φ` as `fockProjection α` applied to `φ • toLp α f`. -/
theorem fockToeplitzLp_apply_eq_fockProjection (φ : Lp ℂ ∞ (gaussianPlanarMeasure α))
    (f : BargmannFockSpace α) :
    fockToeplitzLp α φ f = fockProjection α (φ • _root_.Complex.BargmannFockSpace.toLp α f) := by
  rw [fockToeplitzLp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BargmannFockSpace.toLpCLM_apply, Lp.multiplicationOperator_apply]

/-- Ambient `L²` coercion of `fockToeplitzLp α φ f` via `starProjection`. -/
theorem toLp_fockToeplitzLp_apply (φ : Lp ℂ ∞ (gaussianPlanarMeasure α))
    (f : BargmannFockSpace α) :
    _root_.Complex.BargmannFockSpace.toLp α (fockToeplitzLp α φ f) =
      (bargmannFockSubmodule α).starProjection
        (φ • _root_.Complex.BargmannFockSpace.toLp α f) := by
  rw [fockToeplitzLp_apply_eq_fockProjection, toLp_fockProjection]

/-- `fockToeplitzLp α φ f = 0` iff `φ • toLp α f` lies in `(bargmannFockSubmodule α)ᗮ`. -/
theorem fockToeplitzLp_apply_eq_zero_iff (φ : Lp ℂ ∞ (gaussianPlanarMeasure α))
    (f : BargmannFockSpace α) :
    fockToeplitzLp α φ f = 0 ↔
      φ • _root_.Complex.BargmannFockSpace.toLp α f ∈ (bargmannFockSubmodule α)ᗮ := by
  rw [fockToeplitzLp_apply_eq_fockProjection, fockProjection_eq_zero_iff]

/-- The zero symbol induces the zero Toeplitz operator. -/
@[simp] theorem fockToeplitzLp_zero : fockToeplitzLp α 0 = 0 := map_zero (fockToeplitzLp α)

/-- Additivity of `fockToeplitzLp α` in the `L∞` symbol. -/
@[simp] theorem fockToeplitzLp_add (φ ψ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    fockToeplitzLp α (φ + ψ) = fockToeplitzLp α φ + fockToeplitzLp α ψ :=
  map_add (fockToeplitzLp α) φ ψ

/-- Negation preservation of `fockToeplitzLp α` in the `L∞` symbol. -/
@[simp] theorem fockToeplitzLp_neg (φ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    fockToeplitzLp α (-φ) = -fockToeplitzLp α φ := map_neg (fockToeplitzLp α) φ

/-- Subtraction preservation of `fockToeplitzLp α` in the `L∞` symbol. -/
@[simp] theorem fockToeplitzLp_sub (φ ψ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    fockToeplitzLp α (φ - ψ) = fockToeplitzLp α φ - fockToeplitzLp α ψ :=
  map_sub (fockToeplitzLp α) φ ψ

/-- Complex homogeneity of `fockToeplitzLp α` in the `L∞` symbol. -/
theorem fockToeplitzLp_smul (c : ℂ) (φ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    fockToeplitzLp α (c • φ) = c • fockToeplitzLp α φ := map_smul (fockToeplitzLp α) c φ

/-- A constant `L∞` symbol acts on `BargmannFockSpace α` by scalar multiplication. -/
@[simp] theorem fockToeplitzLp_const (c : ℂ) :
    fockToeplitzLp α (Lp.const ∞ (gaussianPlanarMeasure α) c) =
      c • ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  ext f : 1
  rw [fockToeplitzLp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BargmannFockSpace.toLpCLM_apply, Lp.multiplicationOperator_const, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_apply, ContinuousLinearMap.id_apply,
    fockProjection_toLp]

/-- Scalar `algebraMap` symbols in `L∞` act on `BargmannFockSpace α` by scalar multiplication. -/
@[simp] theorem fockToeplitzLp_algebraMap (c : ℂ) :
    fockToeplitzLp α (algebraMap ℂ (Lp ℂ ∞ (gaussianPlanarMeasure α)) c) =
      c • ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  rw [Lp.algebraMap_eq_const, Algebra.algebraMap_self_apply, fockToeplitzLp_const]

/-- The unit `L∞` symbol `1` acts as the identity operator on `BargmannFockSpace α`. -/
@[simp] theorem fockToeplitzLp_one :
    fockToeplitzLp α 1 = ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  simpa using fockToeplitzLp_algebraMap (α := α) 1

/-- Right sesquilinear pairing of `fockToeplitzLp α φ` in ambient `L²(μ_α)`. -/
theorem inner_fockToeplitzLp_right (φ : Lp ℂ ∞ (gaussianPlanarMeasure α))
    (f g : BargmannFockSpace α) :
    ⟪f, fockToeplitzLp α φ g⟫_ℂ =
      ⟪_root_.Complex.BargmannFockSpace.toLp α f,
        φ • _root_.Complex.BargmannFockSpace.toLp α g⟫_ℂ := by
  rw [fockToeplitzLp_apply_eq_fockProjection, inner_fockProjection_right]

/-- Left sesquilinear pairing of `fockToeplitzLp α φ` in ambient `L²(μ_α)`. -/
theorem inner_fockToeplitzLp_left (φ : Lp ℂ ∞ (gaussianPlanarMeasure α))
    (f g : BargmannFockSpace α) :
    ⟪fockToeplitzLp α φ f, g⟫_ℂ =
      ⟪φ • _root_.Complex.BargmannFockSpace.toLp α f,
        _root_.Complex.BargmannFockSpace.toLp α g⟫_ℂ := by
  rw [fockToeplitzLp_apply_eq_fockProjection, inner_fockProjection_left]

/-- The Hilbert-space adjoint of `fockToeplitzLp α φ` is `fockToeplitzLp α (star φ)`. -/
@[simp] theorem adjoint_fockToeplitzLp (φ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    ContinuousLinearMap.adjoint (fockToeplitzLp α φ) = fockToeplitzLp α (star φ) := by
  rw [fockToeplitzLp_def, fockToeplitzLp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_toLpCLM_bargmannFockSpace,
    adjoint_fockProjection, Lp.adjoint_multiplicationOperator, ContinuousLinearMap.comp_assoc]

/-- Operator-norm upper bound `‖fockToeplitzLp α φ‖ ≤ ‖φ‖` for `L∞` symbols. -/
theorem norm_fockToeplitzLp_le (φ : Lp ℂ ∞ (gaussianPlanarMeasure α)) :
    ‖fockToeplitzLp α φ‖ ≤ ‖φ‖ := norm_compress_multiplicationOperator_le φ

/-- Vector-norm upper bound `‖fockToeplitzLp α φ f‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_fockToeplitzLp_apply_le (φ : Lp ℂ ∞ (gaussianPlanarMeasure α))
    (f : BargmannFockSpace α) :
    ‖fockToeplitzLp α φ f‖ ≤ ‖φ‖ * ‖f‖ :=
  ((fockToeplitzLp α φ).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_fockToeplitzLp_le φ) (norm_nonneg f))
end FockToeplitzLpAPI

/-- Bounded Bargmann–Fock Toeplitz operator `T_φ` associated to an essentially bounded complex
function symbol `φ : ℂ → ℂ` with respect to planar Lebesgue `volume`. -/
def fockToeplitzFun (α : ℝ) [hα : Fact (0 < α)] (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume) :
    BargmannFockSpace α →L[ℂ] BargmannFockSpace α :=
  fockToeplitzLp α (((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).toLp φ)

section FockToeplitzFunAPI
variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `PaperLib.Complex.fockToeplitzFun`. -/
theorem fockToeplitzFun_def (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume) :
    fockToeplitzFun α φ hφ =
      fockToeplitzLp α (((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).toLp φ) := by rfl

private lemma coeFn_symbol_smul_toLp_ae (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    ((((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).toLp φ •
        _root_.Complex.BargmannFockSpace.toLp α f : Lp ℂ 2 (gaussianPlanarMeasure α)) : ℂ → ℂ)
      =ᵐ[gaussianPlanarMeasure α] fun z ↦ φ z * f z := by
  have hmem : MemLp φ ∞ (gaussianPlanarMeasure α) :=
    (memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hmem.toLp φ)
      (_root_.Complex.BargmannFockSpace.toLp α f),
    hmem.coeFn_toLp, f.coeFn_ae_eq] with z hsmul hφz hfz
  rw [hsmul]
  change (hmem.toLp φ : ℂ → ℂ) z •
      (_root_.Complex.BargmannFockSpace.toLp α f : ℂ → ℂ) z = φ z * f z
  rw [hφz, hfz, smul_eq_mul]

/-- `fockToeplitzFun α` depends only on the planar `volume`-almost-everywhere class of `φ`. -/
theorem fockToeplitzFun_congr_ae {φ ψ : ℂ → ℂ} (hφ : MemLp φ ∞ volume) (hψ : MemLp ψ ∞ volume)
    (hfg : φ =ᵐ[volume] ψ) :
    fockToeplitzFun α φ hφ = fockToeplitzFun α ψ hψ := by
  rw [fockToeplitzFun_def, fockToeplitzFun_def]
  exact congrArg (fockToeplitzLp α)
    (MemLp.toLp_congr _ _ ((ae_eq_gaussianPlanarMeasure_iff hα.out).mpr hfg))

/-- The zero complex function symbol induces the zero Toeplitz operator. -/
@[simp] theorem fockToeplitzFun_zero (h0 : MemLp (0 : ℂ → ℂ) ∞ volume) :
    fockToeplitzFun α 0 h0 = 0 := by
  rw [fockToeplitzFun_def, MemLp.toLp_zero, fockToeplitzLp_zero]

/-- Constant complex function symbols act on `BargmannFockSpace α` by scalar multiplication. -/
@[simp] theorem fockToeplitzFun_const (c : ℂ) (hc : MemLp (fun _ : ℂ ↦ c) ∞ volume) :
    fockToeplitzFun α (fun _ ↦ c) hc = c • ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  rw [fockToeplitzFun_def, ← fockToeplitzLp_const (α := α) c]
  refine congrArg (fockToeplitzLp α) (Lp.ext ?_)
  exact (((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hc).coeFn_toLp).trans
    (Lp.coeFn_const ∞ (gaussianPlanarMeasure α) c).symm

/-- The constant unit function `1 : ℂ → ℂ` induces the identity Toeplitz operator. -/
@[simp] theorem fockToeplitzFun_one (h1 : MemLp (1 : ℂ → ℂ) ∞ volume) :
    fockToeplitzFun α 1 h1 = ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  have heq : fockToeplitzFun α 1 h1 =
      fockToeplitzFun α (fun _ ↦ (1 : ℂ)) (memLp_top_const 1) :=
    fockToeplitzFun_congr_ae h1 (memLp_top_const 1) (ae_of_all _ fun _ ↦ rfl)
  rw [heq, fockToeplitzFun_const, one_smul]

/-- Additivity of `fockToeplitzFun α` in the complex function symbol. -/
theorem fockToeplitzFun_add {φ ψ : ℂ → ℂ} (hφ : MemLp φ ∞ volume) (hψ : MemLp ψ ∞ volume)
    (hφψ : MemLp (φ + ψ) ∞ volume := hφ.add hψ) :
    fockToeplitzFun α (φ + ψ) hφψ = fockToeplitzFun α φ hφ + fockToeplitzFun α ψ hψ := by
  rw [fockToeplitzFun_def, fockToeplitzFun_def, fockToeplitzFun_def, ← fockToeplitzLp_add]
  exact congrArg (fockToeplitzLp α) (MemLp.toLp_add _ _)

/-- Complex scalar homogeneity of `fockToeplitzFun α` in the complex function symbol. -/
theorem fockToeplitzFun_smul (c : ℂ) {φ : ℂ → ℂ} (hφ : MemLp φ ∞ volume)
    (hcφ : MemLp (c • φ) ∞ volume := hφ.const_smul c) :
    fockToeplitzFun α (c • φ) hcφ = c • fockToeplitzFun α φ hφ := by
  rw [fockToeplitzFun_def, fockToeplitzFun_def, ← fockToeplitzLp_smul]
  exact congrArg (fockToeplitzLp α) (MemLp.toLp_const_smul c _)

/-- Negation preservation of `fockToeplitzFun α` in the complex function symbol. -/
theorem fockToeplitzFun_neg {φ : ℂ → ℂ} (hφ : MemLp φ ∞ volume)
    (hneg : MemLp (-φ) ∞ volume := hφ.neg) :
    fockToeplitzFun α (-φ) hneg = -fockToeplitzFun α φ hφ := by
  rw [fockToeplitzFun_def, fockToeplitzFun_def, ← fockToeplitzLp_neg]
  exact congrArg (fockToeplitzLp α) (MemLp.toLp_neg _)

/-- Subtraction preservation of `fockToeplitzFun α` in the complex function symbol. -/
theorem fockToeplitzFun_sub {φ ψ : ℂ → ℂ} (hφ : MemLp φ ∞ volume) (hψ : MemLp ψ ∞ volume)
    (hsub : MemLp (φ - ψ) ∞ volume := hφ.sub hψ) :
    fockToeplitzFun α (φ - ψ) hsub = fockToeplitzFun α φ hφ - fockToeplitzFun α ψ hψ := by
  rw [fockToeplitzFun_def, fockToeplitzFun_def, fockToeplitzFun_def, ← fockToeplitzLp_sub]
  exact congrArg (fockToeplitzLp α) (MemLp.toLp_sub _ _)

/-- Operator-norm upper bound `‖fockToeplitzFun α φ hφ‖ ≤ ‖hφ.toLp φ‖` against planar `volume`. -/
theorem norm_fockToeplitzFun_le (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume) :
    ‖fockToeplitzFun α φ hφ‖ ≤ ‖hφ.toLp φ‖ := by
  rw [fockToeplitzFun_def, ← norm_toLp_top_gaussianPlanarMeasure_eq hα.out hφ]
  exact norm_fockToeplitzLp_le _

/-- Vector-norm upper bound `‖fockToeplitzFun α φ hφ f‖ ≤ ‖hφ.toLp φ‖ * ‖f‖`. -/
theorem norm_fockToeplitzFun_apply_le (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    ‖fockToeplitzFun α φ hφ f‖ ≤ ‖hφ.toLp φ‖ * ‖f‖ :=
  ((fockToeplitzFun α φ hφ).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_fockToeplitzFun_le φ hφ) (norm_nonneg f))

/-- Integrability of `w ↦ φ w * f w * conj (fockKernel α z w)` under `gaussianPlanarMeasure α`. -/
theorem integrable_mul_mul_conj_fockKernel (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) (z : ℂ) :
    Integrable (fun w : ℂ ↦ φ w * f w * conj (fockKernel α z w)) (gaussianPlanarMeasure α) := by
  refine (integrable_mul_conj_fockKernel
    (((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).toLp φ •
      _root_.Complex.BargmannFockSpace.toLp α f)
    z).congr ?_
  filter_upwards [coeFn_symbol_smul_toLp_ae φ hφ f] with w hw; rw [hw]

/-- Pointwise reproducing-kernel integral representation for `fockToeplitzFun α`:
`fockToeplitzFun α φ hφ f z = ∫ w, φ w * f w * conj (fockKernel α z w) ∂gaussianPlanarMeasure α`. -/
theorem fockToeplitzFun_apply (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume) (f : BargmannFockSpace α)
    (z : ℂ) :
    fockToeplitzFun α φ hφ f z =
      ∫ w : ℂ, φ w * f w * conj (fockKernel α z w) ∂gaussianPlanarMeasure α := by
  rw [fockToeplitzFun_def, fockToeplitzLp_apply_eq_fockProjection, fockProjection_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_symbol_smul_toLp_ae φ hφ f] with w hw; rw [hw]

/-- Integrability of `z ↦ conj (f z) * (φ z * g z)` under `gaussianPlanarMeasure α`. -/
theorem integrable_conj_mul_mul_bargmannFockSpace (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (f g : BargmannFockSpace α) :
    Integrable (fun z : ℂ ↦ conj (f z) * (φ z * g z)) (gaussianPlanarMeasure α) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (_root_.Complex.BargmannFockSpace.toLp α f)
    (((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).toLp φ •
      _root_.Complex.BargmannFockSpace.toLp α g)).congr ?_
  filter_upwards [f.coeFn_ae_eq, coeFn_symbol_smul_toLp_ae φ hφ g] with z hfz hgz
  change ⟪(_root_.Complex.BargmannFockSpace.toLp α f : ℂ → ℂ) z, _⟫_ℂ = _
  rw [RCLike.inner_apply, hfz, hgz]; ring

/-- Right sesquilinear pairing formula for `fockToeplitzFun α`. -/
theorem inner_fockToeplitzFun_right (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (f g : BargmannFockSpace α) :
    ⟪f, fockToeplitzFun α φ hφ g⟫_ℂ =
      ∫ z : ℂ, conj (f z) * (φ z * g z) ∂gaussianPlanarMeasure α := by
  rw [fockToeplitzFun_def, inner_fockToeplitzLp_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_ae_eq, coeFn_symbol_smul_toLp_ae φ hφ g] with z hfz hgz
  change ⟪(_root_.Complex.BargmannFockSpace.toLp α f : ℂ → ℂ) z, _⟫_ℂ = _
  rw [RCLike.inner_apply, hfz, hgz]; ring

/-- Left sesquilinear pairing formula for `fockToeplitzFun α`. -/
theorem inner_fockToeplitzFun_left (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (f g : BargmannFockSpace α) :
    ⟪fockToeplitzFun α φ hφ f, g⟫_ℂ =
      ∫ z : ℂ, conj (φ z * f z) * g z ∂gaussianPlanarMeasure α := by
  rw [fockToeplitzFun_def, inner_fockToeplitzLp_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_symbol_smul_toLp_ae φ hφ f, g.coeFn_ae_eq] with z hfz hgz
  change ⟪_, (_root_.Complex.BargmannFockSpace.toLp α g : ℂ → ℂ) z⟫_ℂ = _
  rw [RCLike.inner_apply, hfz, hgz]; ring

/-- The Hilbert-space adjoint of `fockToeplitzFun α φ hφ` is `fockToeplitzFun α (conj ∘ φ)`. -/
theorem adjoint_fockToeplitzFun (φ : ℂ → ℂ) (hφ : MemLp φ ∞ volume)
    (hconj : MemLp (fun z ↦ conj (φ z)) ∞ volume := hφ.star) :
    ContinuousLinearMap.adjoint (fockToeplitzFun α φ hφ) =
      fockToeplitzFun α (fun z ↦ conj (φ z)) hconj := by
  rw [fockToeplitzFun_def, fockToeplitzFun_def, adjoint_fockToeplitzLp]
  refine congrArg (fockToeplitzLp α) (Lp.ext ?_)
  filter_upwards [Lp.coeFn_star (((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).toLp φ),
    ((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hφ).coeFn_toLp,
    ((memLp_top_gaussianPlanarMeasure_iff hα.out).mpr hconj).coeFn_toLp] with z hstar h1 h2
  rw [hstar, Pi.star_apply, h1, h2, RCLike.star_def]

/-- Non-self-adjoint separation witness: `T_i` is not self-adjoint on `BargmannFockSpace α`. -/
theorem not_isSelfAdjoint_fockToeplitzFun_const_I
    (hI : MemLp (fun _ : ℂ ↦ _root_.Complex.I) ∞ volume :=
      memLp_top_const _root_.Complex.I) :
    ¬ IsSelfAdjoint (fockToeplitzFun α (fun _ ↦ _root_.Complex.I) hI) := by
  intro hsa
  have hadj : ContinuousLinearMap.adjoint (fockToeplitzFun α (fun _ ↦ _root_.Complex.I) hI) =
      fockToeplitzFun α (fun _ ↦ _root_.Complex.I) hI := by
    rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hsa
  rw [adjoint_fockToeplitzFun (hconj := memLp_top_const _), _root_.Complex.conj_I,
    fockToeplitzFun_const, fockToeplitzFun_const] at hadj
  have heval := congrArg (fun T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α ↦
    T (fockKernel α 0) 0) hadj
  simp only [smul_apply, ContinuousLinearMap.id_apply, RKHS.coe_smul, Pi.smul_apply,
    fockKernel_apply, mul_zero, _root_.Complex.exp_zero, smul_eq_mul, mul_one] at heval
  exact _root_.Complex.I_ne_zero (by linear_combination -heval / 2)
end FockToeplitzFunAPI

/-! ### 4. Real-Symbol Self-Adjoint Toeplitz Operators and Rayleigh Supremum Norm -/

/-- Bounded self-adjoint Bargmann–Fock Toeplitz operator `T_φ` associated to an essentially bounded
real-valued function symbol `φ : ℂ → ℝ` with respect to planar Lebesgue `volume`. -/
def fockToeplitzReal (α : ℝ) [Fact (0 < α)] (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    BargmannFockSpace α →L[ℂ] BargmannFockSpace α :=
  fockToeplitzFun α (fun z ↦ (φ z : ℂ)) (hφ.ofReal : MemLp (fun z ↦ (φ z : ℂ)) ∞ volume)

private lemma norm_inner_self_le_opNorm_of_norm_eq_one {α : ℝ}
    (T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α) {f : BargmannFockSpace α} (hf : ‖f‖ = 1) :
    ‖⟪f, T f⟫_ℂ‖ ≤ ‖T‖ :=
  (norm_inner_le_norm f (T f)).trans <| by
    rw [hf, one_mul]; exact (T.le_opNorm f).trans (by rw [hf, mul_one])

section FockToeplitzRealAPI
variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `PaperLib.Complex.fockToeplitzReal`. -/
theorem fockToeplitzReal_def (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    fockToeplitzReal α φ hφ =
      fockToeplitzFun α (fun z ↦ (φ z : ℂ))
        (hφ.ofReal : MemLp (fun z ↦ (φ z : ℂ)) ∞ volume) := by rfl

private lemma memLp_complexOfReal {φ : ℂ → ℝ} (hφ : MemLp φ ∞ volume) :
    MemLp (fun z ↦ (φ z : ℂ)) ∞ volume := hφ.ofReal

private lemma norm_toLp_ofReal_eq {φ : ℂ → ℝ} (hφ : MemLp φ ∞ volume) :
    ‖(memLp_complexOfReal hφ).toLp (fun z ↦ (φ z : ℂ))‖ = ‖hφ.toLp φ‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_exponent_top (memLp_complexOfReal hφ).aestronglyMeasurable,
    eLpNorm_exponent_top hφ.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm,
    eLpNormEssSup_eq_essSup_eNorm]
  exact congrArg ENNReal.toReal (congrArg (essSup · volume) (funext fun z ↦ by
    simp [eNorm_eq_nnNorm]))

/-- `fockToeplitzReal α` depends only on the planar `volume`-almost-everywhere class of `φ`. -/
theorem fockToeplitzReal_congr_ae {φ ψ : ℂ → ℝ} (hφ : MemLp φ ∞ volume) (hψ : MemLp ψ ∞ volume)
    (hfg : φ =ᵐ[volume] ψ) :
    fockToeplitzReal α φ hφ = fockToeplitzReal α ψ hψ := by
  rw [fockToeplitzReal_def, fockToeplitzReal_def]
  exact fockToeplitzFun_congr_ae _ _ (hfg.mono fun _ hz ↦ congrArg _root_.Complex.ofReal hz)

/-- The zero real function symbol induces the zero Toeplitz operator. -/
@[simp] theorem fockToeplitzReal_zero (h0 : MemLp (0 : ℂ → ℝ) ∞ volume) :
    fockToeplitzReal α 0 h0 = 0 := by
  rw [fockToeplitzReal_def]
  exact (fockToeplitzFun_congr_ae _ MemLp.zero (ae_of_all _ fun _ ↦ by simp)).trans
    (fockToeplitzFun_zero MemLp.zero)

/-- Constant real function symbols act on `BargmannFockSpace α` by real scalar multiplication. -/
@[simp] theorem fockToeplitzReal_const (c : ℝ) (hc : MemLp (fun _ : ℂ ↦ c) ∞ volume) :
    fockToeplitzReal α (fun _ ↦ c) hc =
      (c : ℂ) • ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  rw [fockToeplitzReal_def]; exact fockToeplitzFun_const (c : ℂ) _

/-- The constant unit real function `1 : ℂ → ℝ` induces the identity Toeplitz operator. -/
@[simp] theorem fockToeplitzReal_one (h1 : MemLp (1 : ℂ → ℝ) ∞ volume) :
    fockToeplitzReal α 1 h1 = ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  have heq : fockToeplitzReal α 1 h1 =
      fockToeplitzReal α (fun _ ↦ (1 : ℝ)) (memLp_top_const 1) :=
    fockToeplitzReal_congr_ae h1 (memLp_top_const 1) (ae_of_all _ fun _ ↦ rfl)
  rw [heq, fockToeplitzReal_const, _root_.Complex.ofReal_one, one_smul]

/-- Additivity of `fockToeplitzReal α` in the real function symbol. -/
theorem fockToeplitzReal_add {φ ψ : ℂ → ℝ} (hφ : MemLp φ ∞ volume) (hψ : MemLp ψ ∞ volume)
    (hφψ : MemLp (φ + ψ) ∞ volume := hφ.add hψ) :
    fockToeplitzReal α (φ + ψ) hφψ = fockToeplitzReal α φ hφ + fockToeplitzReal α ψ hψ := by
  rw [fockToeplitzReal_def, fockToeplitzReal_def, fockToeplitzReal_def,
    ← fockToeplitzFun_add (memLp_complexOfReal hφ) (memLp_complexOfReal hψ)]
  exact fockToeplitzFun_congr_ae _ _ (ae_of_all _ fun _ ↦ by simp)

/-- Real scalar homogeneity of `fockToeplitzReal α` in the real function symbol. -/
theorem fockToeplitzReal_smul (c : ℝ) {φ : ℂ → ℝ} (hφ : MemLp φ ∞ volume)
    (hcφ : MemLp (c • φ) ∞ volume := hφ.const_smul c) :
    fockToeplitzReal α (c • φ) hcφ = (c : ℂ) • fockToeplitzReal α φ hφ := by
  rw [fockToeplitzReal_def, fockToeplitzReal_def,
    ← fockToeplitzFun_smul (c : ℂ) (memLp_complexOfReal hφ)]
  exact fockToeplitzFun_congr_ae _ _ (ae_of_all _ fun _ ↦ by simp)

/-- Negation preservation of `fockToeplitzReal α` in the real function symbol. -/
theorem fockToeplitzReal_neg {φ : ℂ → ℝ} (hφ : MemLp φ ∞ volume)
    (hneg : MemLp (-φ) ∞ volume := hφ.neg) :
    fockToeplitzReal α (-φ) hneg = -fockToeplitzReal α φ hφ := by
  rw [fockToeplitzReal_def, fockToeplitzReal_def, ← fockToeplitzFun_neg (memLp_complexOfReal hφ)]
  exact fockToeplitzFun_congr_ae _ _ (ae_of_all _ fun _ ↦ by simp)

/-- Subtraction preservation of `fockToeplitzReal α` in the real function symbol. -/
theorem fockToeplitzReal_sub {φ ψ : ℂ → ℝ} (hφ : MemLp φ ∞ volume) (hψ : MemLp ψ ∞ volume)
    (hsub : MemLp (φ - ψ) ∞ volume := hφ.sub hψ) :
    fockToeplitzReal α (φ - ψ) hsub = fockToeplitzReal α φ hφ - fockToeplitzReal α ψ hψ := by
  rw [fockToeplitzReal_def, fockToeplitzReal_def, fockToeplitzReal_def,
    ← fockToeplitzFun_sub (memLp_complexOfReal hφ) (memLp_complexOfReal hψ)]
  exact fockToeplitzFun_congr_ae _ _ (ae_of_all _ fun _ ↦ by simp)

/-- Operator-norm upper bound `‖fockToeplitzReal α φ hφ‖ ≤ ‖hφ.toLp φ‖` against planar `volume`. -/
theorem norm_fockToeplitzReal_le (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    ‖fockToeplitzReal α φ hφ‖ ≤ ‖hφ.toLp φ‖ := by
  rw [fockToeplitzReal_def, ← norm_toLp_ofReal_eq hφ]; exact norm_fockToeplitzFun_le _ _

/-- Vector-norm upper bound `‖fockToeplitzReal α φ hφ f‖ ≤ ‖hφ.toLp φ‖ * ‖f‖`. -/
theorem norm_fockToeplitzReal_apply_le (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    ‖fockToeplitzReal α φ hφ f‖ ≤ ‖hφ.toLp φ‖ * ‖f‖ :=
  ((fockToeplitzReal α φ hφ).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_fockToeplitzReal_le φ hφ) (norm_nonneg f))

/-- Integrability of `w ↦ (φ w : ℂ) * f w * conj (fockKernel α z w)` under `μ_α`. -/
theorem integrable_ofReal_mul_mul_conj_fockKernel (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) (z : ℂ) :
    Integrable (fun w : ℂ ↦ (φ w : ℂ) * f w * conj (fockKernel α z w))
      (gaussianPlanarMeasure α) :=
  integrable_mul_mul_conj_fockKernel (fun w ↦ (φ w : ℂ)) hφ.ofReal f z

/-- Pointwise reproducing-kernel integral representation for `fockToeplitzReal α`. -/
theorem fockToeplitzReal_apply (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) (f : BargmannFockSpace α)
    (z : ℂ) :
    fockToeplitzReal α φ hφ f z =
      ∫ w : ℂ, (φ w : ℂ) * f w * conj (fockKernel α z w) ∂gaussianPlanarMeasure α := by
  rw [fockToeplitzReal_def]; exact fockToeplitzFun_apply (fun w ↦ (φ w : ℂ)) _ f z

/-- Integrability of `z ↦ conj (f z) * ((φ z : ℂ) * g z)` under `gaussianPlanarMeasure α`. -/
theorem integrable_conj_mul_ofReal_mul_bargmannFockSpace (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f g : BargmannFockSpace α) :
    Integrable (fun z : ℂ ↦ conj (f z) * ((φ z : ℂ) * g z)) (gaussianPlanarMeasure α) :=
  integrable_conj_mul_mul_bargmannFockSpace (fun z ↦ (φ z : ℂ)) hφ.ofReal f g

/-- Integrability of `z ↦ φ z * ‖f z‖ ^ 2` under `gaussianPlanarMeasure α`. -/
theorem integrable_mul_norm_sq_bargmannFockSpace (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    Integrable (fun z : ℂ ↦ φ z * ‖f z‖ ^ 2) (gaussianPlanarMeasure α) := by
  refine (integrable_conj_mul_ofReal_mul_bargmannFockSpace φ hφ f f).re.congr (ae_of_all _ fun z ↦
    ?_)
  dsimp only
  rw [mul_left_comm, _root_.Complex.conj_mul', ← _root_.Complex.ofReal_pow,
    ← _root_.Complex.ofReal_mul, RCLike.re_eq_complex_re, _root_.Complex.ofReal_re]

/-- Integrability of `z ↦ |φ z| * ‖f z‖ ^ 2` under `gaussianPlanarMeasure α`. -/
theorem integrable_abs_mul_norm_sq_bargmannFockSpace (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    Integrable (fun z : ℂ ↦ |φ z| * ‖f z‖ ^ 2) (gaussianPlanarMeasure α) :=
  integrable_mul_norm_sq_bargmannFockSpace (fun z ↦ |φ z|) hφ.norm f

/-- Right sesquilinear pairing formula for `fockToeplitzReal α`. -/
theorem inner_fockToeplitzReal_right (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f g : BargmannFockSpace α) :
    ⟪f, fockToeplitzReal α φ hφ g⟫_ℂ =
      ∫ z : ℂ, conj (f z) * ((φ z : ℂ) * g z) ∂gaussianPlanarMeasure α := by
  rw [fockToeplitzReal_def]; exact inner_fockToeplitzFun_right (fun z ↦ (φ z : ℂ)) _ f g

/-- Left sesquilinear pairing formula for `fockToeplitzReal α`. -/
theorem inner_fockToeplitzReal_left (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f g : BargmannFockSpace α) :
    ⟪fockToeplitzReal α φ hφ f, g⟫_ℂ =
      ∫ z : ℂ, conj (f z) * ((φ z : ℂ) * g z) ∂gaussianPlanarMeasure α := by
  rw [fockToeplitzReal_def, inner_fockToeplitzFun_left]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [map_mul, _root_.Complex.conj_ofReal]; ring

/-- Quadratic form identity for `fockToeplitzReal α`. -/
theorem inner_fockToeplitzReal_self (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    ⟪f, fockToeplitzReal α φ hφ f⟫_ℂ =
      ((∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α : ℝ) : ℂ) := by
  rw [inner_fockToeplitzReal_right, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  rw [RCLike.ofReal_eq_complex_ofReal, mul_left_comm, _root_.Complex.conj_mul',
    _root_.Complex.ofReal_mul, _root_.Complex.ofReal_pow]

/-- Real part of the quadratic form `⟪f, fockToeplitzReal α φ hφ f⟫_ℂ`. -/
theorem re_inner_fockToeplitzReal_self (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    (⟪f, fockToeplitzReal α φ hφ f⟫_ℂ).re =
      ∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
  rw [inner_fockToeplitzReal_self, _root_.Complex.ofReal_re]

/-- Modulus of the quadratic form `⟪f, fockToeplitzReal α φ hφ f⟫_ℂ`. -/
theorem norm_inner_fockToeplitzReal_self (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    (f : BargmannFockSpace α) :
    ‖⟪f, fockToeplitzReal α φ hφ f⟫_ℂ‖ =
      |∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α| := by
  rw [inner_fockToeplitzReal_self, _root_.Complex.norm_real, Real.norm_eq_abs]

/-- The Hilbert-space adjoint of `fockToeplitzReal α φ hφ` is itself. -/
@[simp] theorem adjoint_fockToeplitzReal (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    ContinuousLinearMap.adjoint (fockToeplitzReal α φ hφ) = fockToeplitzReal α φ hφ := by
  rw [fockToeplitzReal_def, adjoint_fockToeplitzFun]
  exact fockToeplitzFun_congr_ae _ _ (ae_of_all _ fun z ↦ _root_.Complex.conj_ofReal (φ z))

/-- Every real-symbol Bargmann–Fock Toeplitz operator `fockToeplitzReal α φ hφ` is self-adjoint. -/
theorem isSelfAdjoint_fockToeplitzReal (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    IsSelfAdjoint (fockToeplitzReal α φ hφ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_fockToeplitzReal]

/-- Every real-symbol Bargmann–Fock Toeplitz operator `fockToeplitzReal α φ hφ` is symmetric. -/
theorem isSymmetric_fockToeplitzReal (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    (fockToeplitzReal α φ hφ : BargmannFockSpace α →ₗ[ℂ] BargmannFockSpace α).IsSymmetric :=
  (isSelfAdjoint_fockToeplitzReal φ hφ).isSymmetric

/-- If `φ ≥ 0` almost everywhere with respect to planar `volume`, then `fockToeplitzReal α φ hφ`
is a positive operator on `BargmannFockSpace α`. -/
theorem isPositive_fockToeplitzReal_of_ae_nonneg {φ : ℂ → ℝ} (hφ : MemLp φ ∞ volume)
    (hnn : 0 ≤ᵐ[volume] φ) :
    (fockToeplitzReal α φ hφ).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨isSelfAdjoint_fockToeplitzReal φ hφ, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply,
    (isSymmetric_fockToeplitzReal φ hφ).apply_clm f f, RCLike.re_eq_complex_re,
    re_inner_fockToeplitzReal_self]
  exact integral_nonneg_of_ae <| ((ae_gaussianPlanarMeasure_iff hα.out).mpr hnn).mono fun _ hz ↦
    mul_nonneg hz (sq_nonneg _)

private lemma nonempty_sphere_bargmannFockSpace :
    (Metric.sphere (0 : BargmannFockSpace α) 1).Nonempty :=
  ⟨fockNormKernel α 0, by simp [norm_fockNormKernel]⟩

private lemma bddAbove_image_norm_inner_sphere (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    BddAbove ((fun f : BargmannFockSpace α ↦ ‖⟪f, fockToeplitzReal α φ hφ f⟫_ℂ‖) ''
      Metric.sphere 0 1) :=
  ⟨‖fockToeplitzReal α φ hφ‖, by
    rintro _ ⟨f, hf, rfl⟩
    exact norm_inner_self_le_opNorm_of_norm_eq_one _ (by simpa using hf)⟩

private lemma abs_rayleighQuotient_fockToeplitzReal_eq_of_norm_eq_one (φ : ℂ → ℝ)
    (hφ : MemLp φ ∞ volume) {u : BargmannFockSpace α} (hu : ‖u‖ = 1) :
    |(fockToeplitzReal α φ hφ).rayleighQuotient u| =
      |∫ z : ℂ, φ z * ‖u z‖ ^ 2 ∂gaussianPlanarMeasure α| := by
  rw [ContinuousLinearMap.rayleighQuotient, hu, one_pow, div_one,
    ContinuousLinearMap.reApplyInnerSelf_apply,
    (isSymmetric_fockToeplitzReal φ hφ).apply_clm u u, RCLike.re_eq_complex_re,
    re_inner_fockToeplitzReal_self]

private lemma exists_norm_eq_one_abs_rayleighQuotient_eq (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    {f : BargmannFockSpace α} (hf : f ≠ 0) :
    ∃ u : BargmannFockSpace α, ‖u‖ = 1 ∧ |(fockToeplitzReal α φ hφ).rayleighQuotient f| =
      |∫ z : ℂ, φ z * ‖u z‖ ^ 2 ∂gaussianPlanarMeasure α| := by
  have hu : ‖(((‖f‖⁻¹ : ℝ) : ℂ) • f)‖ = 1 := by
    rw [norm_smul, _root_.Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, hu, ?_⟩
  rw [← (fockToeplitzReal α φ hφ).rayleigh_smul f
    (_root_.Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hf))),
    abs_rayleighQuotient_fockToeplitzReal_eq_of_norm_eq_one φ hφ hu]

private lemma abs_integral_mul_norm_sq_le (φ : ℂ → ℝ) (f : BargmannFockSpace α) :
    |∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α| ≤
      ∫ z : ℂ, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
  calc |∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α|
      = ‖∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : ℂ, ‖φ z * ‖f z‖ ^ 2‖ ∂gaussianPlanarMeasure α := norm_integral_le_integral_norm _
    _ = ∫ z : ℂ, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]

/-- Unit-sphere Rayleigh supremum identity for the operator norm of `fockToeplitzReal α φ hφ`. -/
theorem norm_fockToeplitzReal_eq_sSup_sphere (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    ‖fockToeplitzReal α φ hφ‖ =
      sSup ((fun f : BargmannFockSpace α ↦ ‖⟪f, fockToeplitzReal α φ hφ f⟫_ℂ‖) ''
        Metric.sphere 0 1) := by
  let S := (fun f : BargmannFockSpace α ↦ ‖⟪f, fockToeplitzReal α φ hφ f⟫_ℂ‖) '' Metric.sphere 0 1
  have hne : S.Nonempty := nonempty_sphere_bargmannFockSpace.image _
  have hbdd : BddAbove S := bddAbove_image_norm_inner_sphere φ hφ
  refine le_antisymm ?_ (csSup_le hne <| by
    rintro _ ⟨f, hf, rfl⟩; exact norm_inner_self_le_opNorm_of_norm_eq_one _ (by simpa using hf))
  rw [(fockToeplitzReal α φ hφ).norm_eq_iSup_rayleighQuotient (isSymmetric_fockToeplitzReal φ hφ)]
  refine ciSup_le fun f ↦ ?_
  by_cases hf : f = 0
  · obtain ⟨_, ⟨g, hg, rfl⟩⟩ := hne
    rw [hf, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨g, hg, rfl⟩)
  · obtain ⟨u, hu, heq⟩ := exists_norm_eq_one_abs_rayleighQuotient_eq φ hφ hf
    rw [heq, ← norm_inner_fockToeplitzReal_self φ hφ u]
    exact le_csSup hbdd ⟨u, by simpa using hu, rfl⟩

/-- Integral form of the unit-sphere Rayleigh supremum identity for `‖fockToeplitzReal α φ hφ‖`. -/
theorem norm_fockToeplitzReal_eq_sSup_sphere_integral (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    ‖fockToeplitzReal α φ hφ‖ =
      sSup ((fun f : BargmannFockSpace α ↦
        |∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α|) '' Metric.sphere 0 1) := by
  rw [norm_fockToeplitzReal_eq_sSup_sphere]
  refine congrArg sSup ?_; ext y; simp only [mem_image, norm_inner_fockToeplitzReal_self]

/-- Upper bound on `‖fockToeplitzReal α φ hφ‖` by the unit-sphere supremum of the absolute-symbol
quadratic integral `∫ z, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α`. -/
theorem norm_fockToeplitzReal_le_sSup_sphere_abs_integral (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume) :
    ‖fockToeplitzReal α φ hφ‖ ≤
      sSup ((fun f : BargmannFockSpace α ↦
        ∫ z : ℂ, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) '' Metric.sphere 0 1) := by
  let S_abs := (fun f : BargmannFockSpace α ↦
    ∫ z : ℂ, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) '' Metric.sphere 0 1
  have hbdd : BddAbove S_abs := by
    refine ⟨‖fockToeplitzReal α (fun z ↦ |φ z|) hφ.norm‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; dsimp only
    rw [← re_inner_fockToeplitzReal_self (α := α) (fun z ↦ |φ z|) hφ.norm f]
    exact (_root_.Complex.re_le_norm _).trans (le_of_le_of_eq
      (le_csSup (bddAbove_image_norm_inner_sphere (fun z ↦ |φ z|) hφ.norm) ⟨f, hf, rfl⟩)
      (norm_fockToeplitzReal_eq_sSup_sphere (fun z ↦ |φ z|) hφ.norm).symm)
  rw [norm_fockToeplitzReal_eq_sSup_sphere_integral]
  refine csSup_le (nonempty_sphere_bargmannFockSpace.image _) ?_
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  exact (abs_integral_mul_norm_sq_le φ f).trans (le_csSup hbdd ⟨f, hf, rfl⟩)

/-- For `volume`-almost-everywhere nonnegative symbols `φ ≥ 0`, `‖fockToeplitzReal α φ hφ‖` equals
the unit-sphere supremum of `∫ z, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α`. -/
theorem norm_fockToeplitzReal_eq_sSup_sphere_of_ae_nonneg {φ : ℂ → ℝ} (hφ : MemLp φ ∞ volume)
    (hnn : 0 ≤ᵐ[volume] φ) :
    ‖fockToeplitzReal α φ hφ‖ =
      sSup ((fun f : BargmannFockSpace α ↦
        ∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) '' Metric.sphere 0 1) := by
  rw [norm_fockToeplitzReal_eq_sSup_sphere_integral]; refine congrArg sSup ?_
  ext y; simp only [mem_image]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have hnonneg : 0 ≤ ∫ z : ℂ, φ z * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [(ae_gaussianPlanarMeasure_iff hα.out).mpr hnn] with z hz
    exact mul_nonneg hz (sq_nonneg _)
  rw [abs_of_nonneg hnonneg]

/-- Uniform unit-vector quadratic-form criterion: if `0 ≤ C` and
`∫ z, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α ≤ C` for every `f : BargmannFockSpace α` with
`‖f‖ = 1`, then `‖fockToeplitzReal α φ hφ‖ ≤ C`. -/
theorem norm_fockToeplitzReal_le_of_forall_norm_eq_one (φ : ℂ → ℝ) (hφ : MemLp φ ∞ volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : BargmannFockSpace α, ‖f‖ = 1 →
      ∫ z : ℂ, |φ z| * ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α ≤ C) :
    ‖fockToeplitzReal α φ hφ‖ ≤ C := by
  rw [(fockToeplitzReal α φ hφ).norm_eq_iSup_rayleighQuotient (isSymmetric_fockToeplitzReal φ hφ)]
  refine ciSup_le fun f ↦ ?_
  by_cases hf : f = 0
  · simpa [hf] using hC
  · obtain ⟨u, hu, heq⟩ := exists_norm_eq_one_abs_rayleighQuotient_eq φ hφ hf
    exact (heq.trans_le (abs_integral_mul_norm_sq_le φ u)).trans (h u hu)
end FockToeplitzRealAPI

/-! ### 5. Phase-Space Localization Toeplitz Operators -/

/-- For any Lebesgue null-measurable `Ω : Set ℂ`, `Ω.indicator (1 : ℂ → ℝ)` lies in `L∞`. -/
theorem memLp_top_indicator_one {Ω : Set ℂ} (hΩ : NullMeasurableSet Ω volume) :
    MemLp (Ω.indicator (1 : ℂ → ℝ)) ∞ volume :=
  MemLp.indicator hΩ (memLp_top_const (1 : ℝ))

/-- Phase-space localization Toeplitz operator `T_{α, 1_Ω}` for null-measurable `Ω : Set ℂ`. -/
def fockLocalization (α : ℝ) [Fact (0 < α)] (Ω : Set ℂ) (hΩ : NullMeasurableSet Ω volume) :
    BargmannFockSpace α →L[ℂ] BargmannFockSpace α :=
  fockToeplitzReal α (Ω.indicator 1) (memLp_top_indicator_one hΩ)

section FockLocalizationAPI
variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `PaperLib.Complex.fockLocalization`. -/
theorem fockLocalization_def (Ω : Set ℂ) (hΩ : NullMeasurableSet Ω volume) :
    fockLocalization α Ω hΩ =
      fockToeplitzReal α (Ω.indicator 1) (memLp_top_indicator_one hΩ) := by rfl

/-- `fockLocalization α` depends only on the planar `volume`-almost-everywhere class of `Ω`. -/
theorem fockLocalization_congr_ae {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : NullMeasurableSet Ω₁ volume)
    (hΩ₂ : NullMeasurableSet Ω₂ volume) (h : Ω₁ =ᵐ[volume] Ω₂) :
    fockLocalization α Ω₁ hΩ₁ = fockLocalization α Ω₂ hΩ₂ :=
  fockToeplitzReal_congr_ae _ _ (indicator_ae_eq_of_ae_eq_set h)

/-- Every phase-space localization Toeplitz operator `fockLocalization α Ω hΩ` is self-adjoint. -/
theorem isSelfAdjoint_fockLocalization (Ω : Set ℂ) (hΩ : NullMeasurableSet Ω volume) :
    IsSelfAdjoint (fockLocalization α Ω hΩ) :=
  isSelfAdjoint_fockToeplitzReal _ _

/-- Every phase-space localization Toeplitz operator `fockLocalization α Ω hΩ` is positive. -/
theorem isPositive_fockLocalization (Ω : Set ℂ) (hΩ : NullMeasurableSet Ω volume) :
    (fockLocalization α Ω hΩ).IsPositive :=
  isPositive_fockToeplitzReal_of_ae_nonneg _
    (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)

/-- Quadratic form identity for `fockLocalization α Ω hΩ`:
`⟪f, fockLocalization α Ω hΩ f⟫_ℂ = ∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α`. -/
theorem inner_fockLocalization_self (Ω : Set ℂ) (hΩ : NullMeasurableSet Ω volume)
    (f : BargmannFockSpace α) :
    ⟪f, fockLocalization α Ω hΩ f⟫_ℂ =
      ((∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α : ℝ) : ℂ) := by
  rw [fockLocalization_def, inner_fockToeplitzReal_self]; congr 1
  rw [← integral_indicator₀ (hΩ.mono_ac gaussianPlanarMeasure_absolutelyContinuous)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); by_cases hz : z ∈ Ω <;> simp [hz]

/-- Sharp **Nicola–Tilli Faber–Krahn operator-norm bound** for phase-space localization operators:
for every planar Lebesgue null-measurable `Ω : Set ℂ` with `volume Ω ≠ ∞`,
`‖fockLocalization α Ω hΩ‖ ≤ 1 - exp (-(α / π) * volume.real Ω)`. -/
theorem norm_fockLocalization_le {Ω : Set ℂ} (hΩ : NullMeasurableSet Ω volume)
    (hfin : volume Ω ≠ ∞) :
    ‖fockLocalization α Ω hΩ‖ ≤ 1 - Real.exp (-(α / Real.pi) * volume.real Ω) := by
  have hexp_le : Real.exp (-(α / Real.pi) * volume.real Ω) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hα.out.le Real.pi_pos.le)) measureReal_nonneg)
  refine norm_fockToeplitzReal_le_of_forall_norm_eq_one _ _ (sub_nonneg.mpr hexp_le) fun f hf ↦ ?_
  refine (le_of_eq ?_).trans (BargmannFockSpace.setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one
    hf hΩ hfin)
  rw [← integral_indicator₀ (hΩ.mono_ac gaussianPlanarMeasure_absolutelyContinuous)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); by_cases hz : z ∈ Ω <;> simp [hz]

private lemma setIntegral_le_norm_fockLocalization {Ω : Set ℂ} (hΩ : NullMeasurableSet Ω volume)
    {f : BargmannFockSpace α} (hf : ‖f‖ = 1) :
    (∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) ≤ ‖fockLocalization α Ω hΩ‖ := by
  have h :
      (∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) = ‖⟪f, fockLocalization α Ω hΩ f⟫_ℂ‖ := by
    rw [inner_fockLocalization_self, _root_.Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact h.trans_le (norm_inner_self_le_opNorm_of_norm_eq_one _ hf)

/-- Phase-space localization operators on open and closed Euclidean discs coincide. -/
theorem fockLocalization_ball_eq_closedBall (w₀ : ℂ) (R : ℝ) :
    fockLocalization α (ball w₀ R) measurableSet_ball.nullMeasurableSet =
      fockLocalization α (closedBall w₀ R) measurableSet_closedBall.nullMeasurableSet :=
  fockLocalization_congr_ae _ _ (ae_eq_set.mpr
    ⟨by simp [sdiff_eq_empty.mpr ball_subset_closedBall],
      by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume w₀ R⟩)

/-- Area-form operator norm of `fockLocalization` on `Metric.ball w₀ R` (`0 ≤ R`). -/
theorem norm_fockLocalization_ball (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ‖fockLocalization α (ball w₀ R) measurableSet_ball.nullMeasurableSet‖ =
      1 - Real.exp (-(α / Real.pi) * volume.real (ball w₀ R)) :=
  le_antisymm (norm_fockLocalization_le _ measure_ball_lt_top.ne)
    ((BargmannFockSpace.setIntegral_fockNormKernel_ball_eq w₀ hR).symm.le.trans
      (setIntegral_le_norm_fockLocalization _ (norm_fockNormKernel w₀)))

/-- Exact operator norm `1 - exp (-α * R ^ 2)` of `fockLocalization` on `ball w₀ R` (`0 ≤ R`). -/
theorem norm_fockLocalization_ball_eq_one_sub_exp_mul_sq (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ‖fockLocalization α (ball w₀ R) measurableSet_ball.nullMeasurableSet‖ =
      1 - Real.exp (-α * R ^ 2) := by
  rw [norm_fockLocalization_ball w₀ hR, measureReal_def, _root_.Complex.volume_ball,
    ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR, ENNReal.toReal_ofReal (sq_nonneg R),
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  congr 2; field_simp [Real.pi_pos.ne']

/-- Area-form operator norm of `fockLocalization` on `Metric.closedBall w₀ R` (`0 ≤ R`). -/
theorem norm_fockLocalization_closedBall (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ‖fockLocalization α (closedBall w₀ R) measurableSet_closedBall.nullMeasurableSet‖ =
      1 - Real.exp (-(α / Real.pi) * volume.real (closedBall w₀ R)) :=
  le_antisymm (norm_fockLocalization_le _ (isCompact_closedBall w₀ R).measure_lt_top.ne)
    ((BargmannFockSpace.setIntegral_fockNormKernel_closedBall_eq w₀ hR).symm.le.trans
      (setIntegral_le_norm_fockLocalization _ (norm_fockNormKernel w₀)))

/-- Exact norm `1 - exp (-α * R ^ 2)` of `fockLocalization` on `closedBall w₀ R` (`0 ≤ R`). -/
theorem norm_fockLocalization_closedBall_eq_one_sub_exp_mul_sq (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ‖fockLocalization α (closedBall w₀ R) measurableSet_closedBall.nullMeasurableSet‖ =
      1 - Real.exp (-α * R ^ 2) := by
  rw [← fockLocalization_ball_eq_closedBall, norm_fockLocalization_ball_eq_one_sub_exp_mul_sq w₀ hR]
end FockLocalizationAPI
end PaperLib.Complex
