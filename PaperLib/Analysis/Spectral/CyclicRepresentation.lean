module

public import PaperLib.Analysis.Spectral.GelfandHille.CyclicSubspace
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.RCLike
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.RCLikeDecomposition
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Cyclic Spectral Equivalence and Separable Spectral Representation over `RCLike 𝕜`

For a bounded self-adjoint operator `A : H →L[𝕜] H` on a complete Hilbert space `H` over
`RCLike 𝕜`, this module constructs the multiplication-operator representation on each cyclic
subspace and assembles the separable spectral theorem in multiplication-operator form.

## Main declarations

- Multiplication operators on `L²` (`MeasureTheory.Lp`): `mulByFun`, `mulByFun_def`,
  `coeFn_mulByFun`, `norm_mulByFun_apply_le`, `opNorm_mulByFun_le`, `isSelfAdjoint_mulByFun`,
  `inner_mulByFun_self`, `re_inner_mulByFun_self`, `mulIdOp`, `mulIdOp_def`, `coeFn_mulIdOp`,
  `isSelfAdjoint_mulIdOp`, `inner_mulIdOp_self`, `re_inner_mulIdOp_self`,
  `le_re_inner_mulIdOp_self_of_Icc_compl`, `re_inner_mulIdOp_self_le_of_Icc_compl`,
  `spectrum_restrictScalars_mulIdOp_subset_Icc`, `mem_spectrum_restrictScalars_mulIdOp_iff`,
  `comapSubtypeEquiv`, `coeFn_comapSubtypeEquiv`, `coeFn_comapSubtypeEquiv_symm`.
- Cyclic subspace representation (`ContinuousLinearMap`): `cyclicSubspace_isReducing`,
  `cyclicSpectralEquiv`, `cyclicSpectralEquiv_restrict`, `coeFn_cyclicSpectralEquiv_restrict`,
  `cyclicSpectralEquiv_symm_poly`, `coeFn_cyclicSpectralEquiv_poly`,
  `nullSingletonClass_spectralDiagMeasure_of_mem_spectralContinuousSubspace`,
  `cyclicSpectralEquivSpectrum`, `coeFn_cyclicSpectralEquivSpectrum_restrict`.
- Separable spectral representation (`ContinuousLinearMap`): `exists_cyclic_isHilbertSum`,
  `exists_spectralRepresentation_enat`, `exists_spectralRepresentation_countable`,
  `exists_spectralRepresentation_spectrum_enat`.
- Non-vacuity and multiplicity sharpness witnesses (`ContinuousLinearMap`):
  `exists_cyclic_diag_two_witness`, `id_euclideanSpace_two_not_cyclic`,
  `mulIdOp_Icc_zero_one_continuous_spectrum`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Polynomial BoundedContinuousFunction

namespace MeasureTheory.Lp

section MulByFun

/-- Pointwise multiplication of an `Lp 𝕜 2 μ` function by an a.e. bounded real measurable
function stays in `MemLp _ 2 μ`. -/
theorem memLp_mulByFun {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    MemLp (fun x ↦ (φ x : 𝕜) * f x) 2 μ := by
  obtain ⟨C, hC⟩ := hφb
  have hmeas : AEStronglyMeasurable (fun x ↦ (φ x : 𝕜) * f x) μ :=
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable hφm).mul (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).of_le_mul (c := C) hmeas ?_
  filter_upwards [hC] with x hx
  rw [norm_mul, RCLike.norm_ofReal]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Multiplication operator `f ↦ (φ · : 𝕜) * f` on `Lp 𝕜 2 μ` for an a.e. bounded real
measurable multiplier `φ : α → ℝ`. -/
def mulByFun (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  let C := max (Classical.choose hφb) 0
  have hC : ∀ᵐ x ∂μ, |φ x| ≤ C :=
    (Classical.choose_spec hφb).mono fun _ hx ↦ hx.trans (le_max_left _ 0)
  LinearMap.mkContinuous
    { toFun f := (memLp_mulByFun hφm hφb f).toLp (fun x ↦ (φ x : 𝕜) * f x)
      map_add' f g := Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_mulByFun hφm hφb (f + g)),
          Lp.coeFn_add ((memLp_mulByFun hφm hφb f).toLp _)
            ((memLp_mulByFun hφm hφb g).toLp _),
          MemLp.coeFn_toLp (memLp_mulByFun hφm hφb f),
          MemLp.coeFn_toLp (memLp_mulByFun hφm hφb g), Lp.coeFn_add f g]
          with x h1 ha h2 h3 hfg
        simp only [Pi.add_apply] at ha hfg; rw [h1, ha, h2, h3, hfg, mul_add]
      map_smul' c f := Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_mulByFun hφm hφb (c • f)),
          Lp.coeFn_smul c ((memLp_mulByFun hφm hφb f).toLp _),
          MemLp.coeFn_toLp (memLp_mulByFun hφm hφb f), Lp.coeFn_smul c f]
          with x h1 hs h2 hsm
        simp only [RingHom.id_apply]; simp only [Pi.smul_apply, smul_eq_mul] at hs hsm
        rw [h1, hs, h2, hsm, mul_left_comm] }
    C fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [MemLp.coeFn_toLp (memLp_mulByFun hφm hφb f), hC] with x hx hφx
      change ‖((memLp_mulByFun hφm hφb f).toLp _) x‖ ≤ C * ‖f x‖
      rw [hx, norm_mul, RCLike.norm_ofReal]; exact mul_le_mul_of_nonneg_right hφx (norm_nonneg _)

/-- Unfolding formula for `MeasureTheory.Lp.mulByFun`. -/
theorem mulByFun_def (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    mulByFun 𝕜 μ φ hφm hφb f =
      (memLp_mulByFun hφm hφb f).toLp (fun x ↦ (φ x : 𝕜) * f x) := by rfl

/-- Almost-everywhere action of `MeasureTheory.Lp.mulByFun`. -/
@[simp] theorem coeFn_mulByFun (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    ⇑(mulByFun 𝕜 μ φ hφm hφb f) =ᵐ[μ] fun x ↦ (φ x : 𝕜) * f x := by
  rw [mulByFun_def]; exact MemLp.coeFn_toLp (memLp_mulByFun hφm hφb f)

/-- Pointwise norm bound for `MeasureTheory.Lp.mulByFun`. -/
theorem norm_mulByFun_apply_le (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    ‖mulByFun 𝕜 μ φ hφm hφb f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulByFun 𝕜 μ φ hφm hφb f, hC] with x hx hφx
  rw [hx, norm_mul, RCLike.norm_ofReal]; exact mul_le_mul_of_nonneg_right hφx (norm_nonneg _)

/-- Operator norm bound for `MeasureTheory.Lp.mulByFun`. -/
theorem opNorm_mulByFun_le (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, |φ x| ≤ C) : ‖mulByFun 𝕜 μ φ hφm hφb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (norm_mulByFun_apply_le 𝕜 μ hφm hφb hC)

/-- Multiplication by an a.e. bounded real measurable function on `Lp 𝕜 2 μ` is self-adjoint. -/
theorem isSelfAdjoint_mulByFun (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) : IsSelfAdjoint (mulByFun 𝕜 μ φ hφm hφb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro f g
  change ⟪mulByFun 𝕜 μ φ hφm hφb f, g⟫_𝕜 = ⟪f, mulByFun 𝕜 μ φ hφm hφb g⟫_𝕜
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulByFun 𝕜 μ φ hφm hφb f, coeFn_mulByFun 𝕜 μ φ hφm hφb g] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, RCLike.inner_apply, map_mul, RCLike.conj_ofReal]; ring

private lemma integrable_mul_norm_sq {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    Integrable (fun x ↦ φ x * ‖f x‖ ^ 2) μ := by
  obtain ⟨C, hC⟩ := hφb
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  refine (hsq.const_mul (max C 0)).mono' (hφm.mul ((Lp.aestronglyMeasurable f).norm.pow 2)) ?_
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left C 0)) (sq_nonneg _)

/-- Full quadratic form of `MeasureTheory.Lp.mulByFun`. -/
theorem inner_mulByFun_self (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    ⟪f, mulByFun 𝕜 μ φ hφm hφb f⟫_𝕜 = ((∫ x, φ x * ‖f x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  rw [L2.inner_def]; have hint := integrable_mul_norm_sq hφm hφb f
  have hcongr : (fun x ↦ ⟪f x, (mulByFun 𝕜 μ φ hφm hφb f) x⟫_𝕜) =ᵐ[μ]
      fun x ↦ ((φ x * ‖f x‖ ^ 2 : ℝ) : 𝕜) := by
    filter_upwards [coeFn_mulByFun 𝕜 μ φ hφm hφb f] with x hx
    rw [hx, RCLike.inner_apply, mul_assoc, ← RCLike.inner_apply,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_mul, RCLike.ofReal_pow]
  rw [integral_congr_ae hcongr]; exact (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm hint

/-- Real quadratic form of `MeasureTheory.Lp.mulByFun`. -/
theorem re_inner_mulByFun_self (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ)
    (hφb : ∃ C : ℝ, ∀ᵐ x ∂μ, |φ x| ≤ C) (f : Lp 𝕜 2 μ) :
    RCLike.re ⟪f, mulByFun 𝕜 μ φ hφm hφb f⟫_𝕜 = ∫ x, φ x * ‖f x‖ ^ 2 ∂μ := by
  rw [inner_mulByFun_self, RCLike.ofReal_re]

end MulByFun

section MulIdOp

/-- If `μ (Icc (-M) M)ᶜ = 0`, then `|t| ≤ M` holds `μ`-almost everywhere. -/
theorem exists_ae_abs_le_of_Icc_compl {μ : Measure ℝ}
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) : ∃ M : ℝ, ∀ᵐ t : ℝ ∂μ, |t| ≤ M := by
  obtain ⟨M, hM⟩ := hμ; exact ⟨M, (ae_iff.mpr hM).mono fun _ ht ↦ abs_le.mpr ht⟩

/-- Multiplication by the coordinate `t ↦ (t : 𝕜)` on `Lp 𝕜 2 μ` for a compactly supported
Borel measure `μ` on `ℝ`. -/
def mulIdOp (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  mulByFun 𝕜 μ id continuous_id.aestronglyMeasurable (exists_ae_abs_le_of_Icc_compl hμ)

/-- Unfolding formula for `MeasureTheory.Lp.mulIdOp`. -/
theorem mulIdOp_def (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) :
    mulIdOp 𝕜 μ hμ =
      mulByFun 𝕜 μ id continuous_id.aestronglyMeasurable
        (exists_ae_abs_le_of_Icc_compl hμ) := by rfl

/-- Almost-everywhere action of `MeasureTheory.Lp.mulIdOp`. -/
@[simp] theorem coeFn_mulIdOp (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) (f : Lp 𝕜 2 μ) :
    ⇑(mulIdOp 𝕜 μ hμ f) =ᵐ[μ] fun t : ℝ ↦ (t : 𝕜) * f t :=
  coeFn_mulByFun 𝕜 μ id continuous_id.aestronglyMeasurable (exists_ae_abs_le_of_Icc_compl hμ) f

/-- `MeasureTheory.Lp.mulIdOp` is self-adjoint. -/
theorem isSelfAdjoint_mulIdOp (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) : IsSelfAdjoint (mulIdOp 𝕜 μ hμ) :=
  isSelfAdjoint_mulByFun 𝕜 μ id continuous_id.aestronglyMeasurable
    (exists_ae_abs_le_of_Icc_compl hμ)

/-- Full quadratic form of `MeasureTheory.Lp.mulIdOp`. -/
theorem inner_mulIdOp_self (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) (f : Lp 𝕜 2 μ) :
    ⟪f, mulIdOp 𝕜 μ hμ f⟫_𝕜 = ((∫ t : ℝ, t * ‖f t‖ ^ 2 ∂μ : ℝ) : 𝕜) :=
  inner_mulByFun_self 𝕜 μ id continuous_id.aestronglyMeasurable
    (exists_ae_abs_le_of_Icc_compl hμ) f

/-- Real quadratic form of `MeasureTheory.Lp.mulIdOp`. -/
theorem re_inner_mulIdOp_self (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) (f : Lp 𝕜 2 μ) :
    RCLike.re ⟪f, mulIdOp 𝕜 μ hμ f⟫_𝕜 = ∫ t : ℝ, t * ‖f t‖ ^ 2 ∂μ :=
  re_inner_mulByFun_self 𝕜 μ id continuous_id.aestronglyMeasurable
    (exists_ae_abs_le_of_Icc_compl hμ) f

/-- Operator norm bound for `MeasureTheory.Lp.mulIdOp` when `μ` is supported in `[-M, M]`. -/
theorem opNorm_mulIdOp_le (𝕜 : Type*) [RCLike 𝕜] (μ : Measure ℝ)
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : μ (Set.Icc (-M) M)ᶜ = 0) : ‖mulIdOp 𝕜 μ hμ‖ ≤ M :=
  opNorm_mulByFun_le 𝕜 μ continuous_id.aestronglyMeasurable
    (exists_ae_abs_le_of_Icc_compl hμ) hM0 ((ae_iff.mpr hM).mono fun _ ht ↦ abs_le.mpr ht)

private lemma integral_norm_sq_eq {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    (f : Lp 𝕜 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hcongr : (fun x ↦ ⟪f x, f x⟫_𝕜) = fun x ↦ RCLike.ofRealCLM (‖f x‖ ^ 2) := by
    ext x; rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
  have h2 : RCLike.re ⟪f, f⟫_𝕜 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [L2.inner_def, hcongr, (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm hint,
      RCLike.ofRealCLM_apply, RCLike.ofReal_re]
  exact h2.symm.trans (inner_self_eq_norm_sq f)

/-- Lower Rayleigh bound for `MeasureTheory.Lp.mulIdOp` when `μ` is supported in `[a, b]`. -/
theorem le_re_inner_mulIdOp_self_of_Icc_compl (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {a b : ℝ} (hab : μ (Set.Icc a b)ᶜ = 0)
    (f : Lp 𝕜 2 μ) : a * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, mulIdOp 𝕜 μ hμ f⟫_𝕜 := by
  rw [re_inner_mulIdOp_self, ← integral_norm_sq_eq f, ← integral_const_mul]
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hint := integrable_mul_norm_sq continuous_id.aestronglyMeasurable
    (exists_ae_abs_le_of_Icc_compl hμ) f
  exact integral_mono_ae (hsq.const_mul a) hint
    ((ae_iff.mpr hab).mono fun t ht ↦ mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _))

/-- Upper Rayleigh bound for `MeasureTheory.Lp.mulIdOp` when `μ` is supported in `[a, b]`. -/
theorem re_inner_mulIdOp_self_le_of_Icc_compl (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {a b : ℝ} (hab : μ (Set.Icc a b)ᶜ = 0)
    (f : Lp 𝕜 2 μ) : RCLike.re ⟪f, mulIdOp 𝕜 μ hμ f⟫_𝕜 ≤ b * ‖f‖ ^ 2 := by
  rw [re_inner_mulIdOp_self, ← integral_norm_sq_eq f, ← integral_const_mul]
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hint := integrable_mul_norm_sq continuous_id.aestronglyMeasurable
    (exists_ae_abs_le_of_Icc_compl hμ) f
  exact integral_mono_ae hint (hsq.const_mul b)
    ((ae_iff.mpr hab).mono fun t ht ↦ mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _))

/-- If `μ (Metric.ball r δ) = 0` for some `δ > 0`, then `(r : 𝕜) • id - mulIdOp 𝕜 μ hμ` is
invertible. -/
theorem isUnit_sub_mulIdOp_of_ball_eq_zero (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {r δ : ℝ} (hδ : 0 < δ)
    (hball : μ (Metric.ball r δ) = 0) :
    IsUnit ((r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) - mulIdOp 𝕜 μ hμ) := by
  let ψ : ℝ → ℝ := fun t ↦ if |r - t| < δ then 0 else (r - t)⁻¹
  have hψm : Measurable ψ := Measurable.ite
    (measurableSet_lt (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      measurable_const)
    measurable_const (continuous_const.sub continuous_id).measurable.inv
  have hψb : ∃ C : ℝ, ∀ᵐ t : ℝ ∂μ, |ψ t| ≤ C := ⟨δ⁻¹, ae_of_all μ fun t ↦ by
    dsimp only [ψ]; split_ifs with h
    · rw [abs_zero]; positivity
    · push Not at h; rw [abs_inv]; exact inv_anti₀ hδ h⟩
  let Rinv := mulByFun 𝕜 μ ψ hψm.aestronglyMeasurable hψb
  let B := (r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) - mulIdOp 𝕜 μ hμ
  have hnotmem : ∀ᵐ t : ℝ ∂μ, t ∉ Metric.ball r δ := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hball
  have hpt : ∀ᵐ t : ℝ ∂μ, (r - t) * ψ t = 1 := by
    filter_upwards [hnotmem] with t ht
    have hge : δ ≤ |r - t| := by
      by_contra hlt; push Not at hlt
      exact ht (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hlt)
    have hne : r - t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hge; linarith
    simp [ψ, not_lt.mpr hge, mul_inv_cancel₀ hne]
  have hprod : ∀ f : Lp 𝕜 2 μ, B (Rinv f) = f ∧ Rinv (B f) = f := fun f ↦ by
    have hBeq (g : Lp 𝕜 2 μ) : B g = (r : 𝕜) • g - mulIdOp 𝕜 μ hμ g := rfl
    have hid (t : ℝ) (x : 𝕜) : (r : 𝕜) * ((ψ t : 𝕜) * x) - (t : 𝕜) * ((ψ t : 𝕜) * x) =
        (((r - t) * ψ t : ℝ) : 𝕜) * x := by rw [RCLike.ofReal_mul, RCLike.ofReal_sub]; ring
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · rw [hBeq]
      filter_upwards [Lp.coeFn_sub ((r : 𝕜) • Rinv f) (mulIdOp 𝕜 μ hμ (Rinv f)),
        Lp.coeFn_smul (r : 𝕜) (Rinv f), coeFn_mulIdOp 𝕜 μ hμ (Rinv f),
        coeFn_mulByFun 𝕜 μ ψ hψm.aestronglyMeasurable hψb f, hpt] with t hsub hsm hmul hinv h1
      change ((r : 𝕜) • Rinv f - mulIdOp 𝕜 μ hμ (Rinv f)) t = _ at hsub
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul, hinv, hid, h1,
        RCLike.ofReal_one, one_mul]
    · rw [hBeq]
      filter_upwards [coeFn_mulByFun 𝕜 μ ψ hψm.aestronglyMeasurable hψb
          ((r : 𝕜) • f - mulIdOp 𝕜 μ hμ f),
        Lp.coeFn_sub ((r : 𝕜) • f) (mulIdOp 𝕜 μ hμ f),
        Lp.coeFn_smul (r : 𝕜) f, coeFn_mulIdOp 𝕜 μ hμ f, hpt] with t hinv hsub hsm hmul h1
      change ((r : 𝕜) • f - mulIdOp 𝕜 μ hμ f) t = _ at hsub
      rw [hinv, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul,
        show (ψ t : 𝕜) * ((r : 𝕜) * f t - (t : 𝕜) * f t) =
          (((r - t) * ψ t : ℝ) : 𝕜) * f t from by rw [RCLike.ofReal_mul, RCLike.ofReal_sub]; ring,
        h1, RCLike.ofReal_one, one_mul]
  exact isUnit_iff_exists.mpr ⟨Rinv, ContinuousLinearMap.ext fun f ↦ (hprod f).1,
    ContinuousLinearMap.ext fun f ↦ (hprod f).2⟩

private lemma not_mem_spectrum_restrictScalars_of_isUnit {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ}
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {r : ℝ}
    (hu : IsUnit ((r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) - mulIdOp 𝕜 μ hμ)) :
    r ∉ spectrum ℝ ((mulIdOp 𝕜 μ hμ).restrictScalars ℝ) := by
  obtain ⟨u, hu⟩ := hu
  let Rinv : Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ := (u⁻¹ : (_ →L[𝕜] _)ˣ).val.restrictScalars ℝ
  have hleft : Rinv * (algebraMap ℝ (Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ) r -
      (mulIdOp 𝕜 μ hμ).restrictScalars ℝ) = 1 := ContinuousLinearMap.ext fun f ↦ by
    have h := congrArg (fun T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ ↦ T f) (hu ▸ u.inv_mul)
    simpa [Rinv, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul] using h
  have hright : (algebraMap ℝ (Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ) r -
      (mulIdOp 𝕜 μ hμ).restrictScalars ℝ) * Rinv = 1 := ContinuousLinearMap.ext fun f ↦ by
    have h := congrArg (fun T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ ↦ T f) (hu ▸ u.mul_inv)
    simpa [Rinv, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul] using h
  exact fun hr ↦ hr (isUnit_iff_exists.mpr ⟨Rinv, hright, hleft⟩)

/-- Spectrum inclusion for `mulIdOp` restricted to `ℝ` inside any closed full-measure set. -/
theorem spectrum_restrictScalars_mulIdOp_subset_of_isClosed (𝕜 : Type*) [RCLike 𝕜]
    {μ : Measure ℝ} (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {K : Set ℝ} (hK : IsClosed K)
    (hsupp : μ Kᶜ = 0) :
    spectrum ℝ ((mulIdOp 𝕜 μ hμ).restrictScalars ℝ) ⊆ K := by
  intro r hr; by_contra hrK
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hK.isOpen_compl r hrK
  exact not_mem_spectrum_restrictScalars_of_isUnit hμ
    (isUnit_sub_mulIdOp_of_ball_eq_zero 𝕜 hμ hδ (measure_mono_null hsub hsupp)) hr

/-- Spectrum of `(mulIdOp 𝕜 μ hμ).restrictScalars ℝ` is contained in `[a, b]` when `μ` is
supported in `[a, b]`. -/
theorem spectrum_restrictScalars_mulIdOp_subset_Icc (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) {a b : ℝ} (hab : μ (Set.Icc a b)ᶜ = 0) :
    spectrum ℝ ((mulIdOp 𝕜 μ hμ).restrictScalars ℝ) ⊆ Set.Icc a b :=
  spectrum_restrictScalars_mulIdOp_subset_of_isClosed 𝕜 hμ isClosed_Icc hab

/-- Exact topological-support characterization of the real spectrum of `mulIdOp` for finite
compactly supported measures. -/
theorem mem_spectrum_restrictScalars_mulIdOp_iff (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) (r : ℝ) :
    r ∈ spectrum ℝ ((mulIdOp 𝕜 μ hμ).restrictScalars ℝ) ↔
      ∀ δ : ℝ, 0 < δ → 0 < μ (Metric.ball r δ) := by
  constructor
  · intro hr δ hδ; by_contra h0
    exact not_mem_spectrum_restrictScalars_of_isUnit hμ
      (isUnit_sub_mulIdOp_of_ball_eq_zero 𝕜 hμ hδ (le_antisymm (not_lt.mp h0) bot_le)) hr
  · intro hpos ⟨u, hu⟩
    let S := (u⁻¹ : (Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ)ˣ).val
    let δ : ℝ := (2 * (‖S‖ + 1))⁻¹
    have hδ : 0 < δ := by positivity
    have hball_pos : 0 < μ (Metric.ball r δ) := hpos δ hδ
    have hball_ne_top : μ (Metric.ball r δ) ≠ ∞ := measure_ne_top μ _
    let f : Lp 𝕜 2 μ := indicatorConstLp 2 measurableSet_ball hball_ne_top (1 : 𝕜)
    have hcoe : (f : ℝ → 𝕜) =ᵐ[μ] (Metric.ball r δ).indicator (fun _ ↦ (1 : 𝕜)) :=
      indicatorConstLp_coeFn
    have hf_norm_sq : ‖f‖ ^ 2 = μ.real (Metric.ball r δ) := by
      rw [← integral_norm_sq_eq f]
      have hcongr : (fun t ↦ ‖f t‖ ^ 2) =ᵐ[μ] (Metric.ball r δ).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hcoe] with t ht
        rw [ht]; by_cases htm : t ∈ Metric.ball r δ <;> simp [htm]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_ball, setIntegral_const,
        smul_eq_mul, mul_one]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr fun hf0 ↦ by
      rw [hf0, norm_zero, sq, mul_zero] at hf_norm_sq
      have hreal0 : μ.real (Metric.ball r δ) = 0 := hf_norm_sq.symm
      rw [measureReal_eq_zero_iff hball_ne_top] at hreal0; exact hball_pos.ne' hreal0
    let B := algebraMap ℝ (Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ) r - (mulIdOp 𝕜 μ hμ).restrictScalars ℝ
    have hbound : ‖B f‖ ≤ δ * ‖f‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      have hB_ae : ⇑(B f) =ᵐ[μ] fun t ↦ ((r - t : ℝ) : 𝕜) * f t := by
        rw [show B f = r • f - mulIdOp 𝕜 μ hμ f from rfl]
        filter_upwards [Lp.coeFn_sub (r • f) (mulIdOp 𝕜 μ hμ f),
          Lp.coeFn_smul r f, coeFn_mulIdOp 𝕜 μ hμ f] with t hsub hsmul hmul
        rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hmul, RCLike.real_smul_eq_coe_mul,
          RCLike.ofReal_sub]; ring
      filter_upwards [hB_ae, hcoe] with t hBt hft
      rw [hBt]; by_cases htm : t ∈ Metric.ball r δ
      · rw [norm_mul, RCLike.norm_ofReal]
        have hlt : |r - t| ≤ δ := by
          rw [abs_sub_comm]
          exact (by simpa [Metric.mem_ball, Real.dist_eq] using htm : |t - r| < δ).le
        exact mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
      · have hf0 : f t = 0 := by rw [hft, Set.indicator_of_notMem htm]
        simp [hf0]
    have hinv_eq : S (B f) = f := by
      have hSB : S * B = 1 := by dsimp only [S, B]; rw [← hu]; exact u.inv_mul
      exact congrArg (fun T : Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ ↦ T f) hSB
    have hle : ‖f‖ ≤ ‖S‖ * (δ * ‖f‖) := calc
      ‖f‖ = ‖S (B f)‖ := by rw [hinv_eq]
      _ ≤ ‖S‖ * ‖B f‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (δ * ‖f‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg S)
    have hle1 : 1 ≤ ‖S‖ * δ := le_of_mul_le_mul_right (by simpa [mul_assoc] using hle) hf_pos
    have hlt1 : ‖S‖ * δ < 1 := by
      rw [show δ = (2 * (‖S‖ + 1))⁻¹ from rfl, ← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith [norm_nonneg S]
    exact not_le_of_gt hlt1 hle1

end MulIdOp

section SubtypeEquiv

private lemma measurePreserving_subtype_comap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s)
    (hcompl : μ sᶜ = 0) :
    MeasurePreserving ((↑) : s → α) (μ.comap ((↑) : s → α)) μ where
  measurable := measurable_subtype_coe
  map_eq := by
    ext B hB; have hemb := MeasurableEmbedding.subtype_coe hs
    rw [Measure.map_apply measurable_subtype_coe hB, hemb.comap_apply,
      Set.image_preimage_eq_inter_range, Subtype.range_coe, ← Measure.restrict_apply hB,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)]

private lemma memLp_extend_comap {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hcompl : μ sᶜ = 0)
    (g : Lp 𝕜 2 (μ.comap ((↑) : s → α))) :
    MemLp (Function.extend ((↑) : s → α) g 0) 2 μ := by
  let gExt : α → 𝕜 := Function.extend ((↑) : s → α) g 0
  have hemb := MeasurableEmbedding.subtype_coe hs
  have hmp := measurePreserving_subtype_comap hs hcompl
  have h_meas : StronglyMeasurable gExt :=
    hemb.stronglyMeasurable_extend (Lp.stronglyMeasurable g) stronglyMeasurable_const
  have h_comp : gExt ∘ ((↑) : s → α) = g := funext (Subtype.val_injective.extend_apply g 0)
  have h_elp : eLpNorm gExt 2 μ = eLpNorm g 2 (μ.comap ((↑) : s → α)) :=
    (congrArg (fun ν : Measure α ↦ eLpNorm gExt 2 ν) hmp.map_eq.symm).trans <| by
      rw [eLpNorm_map_measure h_meas.aestronglyMeasurable
        measurable_subtype_coe.aemeasurable, h_comp]
  rw [memLp_iff, h_elp]; exact Lp.eLpNorm_lt_top g

/-- Unitary `𝕜`-linear isometric equivalence `Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.comap Subtype.val)` for
any full-measure measurable subset `s`. -/
def comapSubtypeEquiv (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hcompl : μ sᶜ = 0) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.comap ((↑) : s → α)) :=
  let hmp := measurePreserving_subtype_comap hs hcompl
  let V : Lp 𝕜 2 μ →ₗᵢ[𝕜] Lp 𝕜 2 (μ.comap ((↑) : s → α)) :=
    Lp.compMeasurePreservingₗᵢ 𝕜 ((↑) : s → α) hmp
  LinearIsometryEquiv.ofSurjective V fun g ↦ by
    refine ⟨(memLp_extend_comap hs hcompl g).toLp (Function.extend ((↑) : s → α) g 0), Lp.ext ?_⟩
    have h1 := Lp.coeFn_compMeasurePreserving
      ((memLp_extend_comap hs hcompl g).toLp (Function.extend ((↑) : s → α) g 0)) hmp
    have h2 : ⇑((memLp_extend_comap hs hcompl g).toLp (Function.extend ((↑) : s → α) g 0)) ∘
        ((↑) : s → α) =ᵐ[μ.comap ((↑) : s → α)]
        (Function.extend ((↑) : s → α) g 0) ∘ ((↑) : s → α) :=
      hmp.quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (memLp_extend_comap hs hcompl g))
    exact (h1.trans h2).trans (ae_of_all _ fun x ↦ Subtype.val_injective.extend_apply g 0 x)

/-- Almost-everywhere action of `MeasureTheory.Lp.comapSubtypeEquiv`. -/
@[simp] theorem coeFn_comapSubtypeEquiv (𝕜 : Type*) [RCLike 𝕜] {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (hcompl : μ sᶜ = 0)
    (f : Lp 𝕜 2 μ) :
    ⇑(comapSubtypeEquiv 𝕜 μ hs hcompl f) =ᵐ[μ.comap ((↑) : s → α)] fun x : s ↦ f x.1 :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_subtype_comap hs hcompl)

/-- Almost-everywhere action of `(MeasureTheory.Lp.comapSubtypeEquiv ...).symm`. -/
@[simp] theorem coeFn_comapSubtypeEquiv_symm (𝕜 : Type*) [RCLike 𝕜] {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (hcompl : μ sᶜ = 0)
    (g : Lp 𝕜 2 (μ.comap ((↑) : s → α))) :
    ⇑((comapSubtypeEquiv 𝕜 μ hs hcompl).symm g) =ᵐ[μ] Function.extend ((↑) : s → α) g 0 := by
  let f₀ : Lp 𝕜 2 μ :=
    (memLp_extend_comap hs hcompl g).toLp (Function.extend ((↑) : s → α) g 0)
  have hmp := measurePreserving_subtype_comap hs hcompl
  have hV : comapSubtypeEquiv 𝕜 μ hs hcompl f₀ = g := by
    refine Lp.ext ?_
    have h1 := coeFn_comapSubtypeEquiv 𝕜 μ hs hcompl f₀
    have h2 : (fun x : s ↦ f₀ x.1) =ᵐ[μ.comap ((↑) : s → α)]
        (Function.extend ((↑) : s → α) g 0) ∘ ((↑) : s → α) :=
      hmp.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (memLp_extend_comap hs hcompl g))
    exact (h1.trans h2).trans (ae_of_all _ fun x ↦ Subtype.val_injective.extend_apply g 0 x)
  rw [(LinearIsometryEquiv.symm_apply_eq _).mpr hV.symm]
  exact MemLp.coeFn_toLp (memLp_extend_comap hs hcompl g)

end SubtypeEquiv

end MeasureTheory.Lp

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ### Cyclic subspace spectral equivalence (`\label{thm:cyclic-spectral-equiv}`) -/

section CyclicSpectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Every cyclic subspace of a self-adjoint operator is reducing. -/
theorem cyclicSubspace_isReducing (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    (cyclicSubspace A ψ).IsReducing (A : Module.End 𝕜 H) :=
  (hA.isSymmetric.isReducing_iff_mem_invtSubmodule _).2 fun _ hx ↦
    mapsTo_cyclicSubspace A ψ hx

omit [CompleteSpace H] in
/-- Polynomial evaluation `Polynomial.aeval A p ψ` lies in `cyclicSubspace A ψ`. -/
theorem aeval_apply_mem_cyclicSubspace (A : H →L[𝕜] H) (ψ : H) (p : 𝕜[X]) :
    Polynomial.aeval A p ψ ∈ cyclicSubspace A ψ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply]; exact (cyclicSubspace A ψ).add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply]
    exact (cyclicSubspace A ψ).smul_mem a (pow_apply_mem_cyclicSubspace A ψ n)

/-- Every polynomial function `t ↦ p.eval (t : 𝕜)` belongs to
`MemLp _ 2 (A.spectralDiagMeasure hA ψ)`. -/
theorem memLp_eval_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H)
    (p : 𝕜[X]) : MemLp (fun t : ℝ ↦ p.eval (t : 𝕜)) 2 (A.spectralDiagMeasure hA ψ) := by
  have hcont : Continuous (fun t : ℝ ↦ p.eval (t : 𝕜)) := p.continuous.comp RCLike.continuous_ofReal
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    ((ae_iff.mpr (A.spectralDiagMeasure_Icc_compl hA ψ)).mono fun t ht ↦ hC t ht)

private lemma integrable_of_Icc_compl {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}
    (hIcc : μ (Set.Icc (-M) M)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_iff.mpr hIcc).mono fun t ht ↦ hC t ht)).integrable one_le_two

/-- Inner product of polynomial iterates equals the spectral `L²`-integral of the polynomials. -/
theorem inner_aeval_eq_integral_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : H) (p q : 𝕜[X]) :
    ⟪Polynomial.aeval A p ψ, Polynomial.aeval A q ψ⟫_𝕜 =
      ∫ t : ℝ, star (p.eval (t : 𝕜)) * q.eval (t : 𝕜) ∂(A.spectralDiagMeasure hA ψ) := by
  let μ := A.spectralDiagMeasure hA ψ
  have hint (p₁ q₁ : 𝕜[X]) :
      Integrable (fun t : ℝ ↦ star (p₁.eval (t : 𝕜)) * q₁.eval (t : 𝕜)) μ :=
    (memLp_eval_spectralDiagMeasure A hA ψ p₁).star.integrable_mul
      (memLp_eval_spectralDiagMeasure A hA ψ q₁)
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, add_apply, inner_add_left, Polynomial.eval_add, star_add, add_mul]
    rw [hp₁, hp₂, ← integral_add (hint p₁ q) (hint p₂ q)]
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, add_apply, inner_add_right, Polynomial.eval_add, mul_add]
      rw [hq₁, hq₂, ← integral_add (hint _ q₁) (hint _ q₂)]
    | monomial n b =>
      have hpow : ⟪(A ^ m) ψ, (A ^ n) ψ⟫_𝕜 = ⟪ψ, (A ^ (m + n)) ψ⟫_𝕜 := by
        rw [← adjoint_inner_right (A ^ m), ← star_eq_adjoint, (hA.pow m).star_eq,
          ← mul_apply_eq_comp, ← pow_add]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, smul_apply, smul_apply,
        inner_smul_left, inner_smul_right, hpow,
        A.inner_pow_eq_integral_spectralDiagMeasure hA ψ (m + n)]
      simp only [Polynomial.eval_monomial]
      have hcongr : (fun t : ℝ ↦ star (a * (t : 𝕜) ^ m) * (b * (t : 𝕜) ^ n)) =
          fun t : ℝ ↦ (star a * b) * RCLike.ofRealCLM (t ^ (m + n)) := by
        ext t; rw [star_mul, star_pow, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofRealCLM_apply,
          RCLike.ofReal_pow, pow_add]; ring
      have hint_pow : Integrable (fun t : ℝ ↦ t ^ (m + n)) μ :=
        integrable_of_Icc_compl (A.spectralDiagMeasure_Icc_compl hA ψ) (continuous_pow (m + n))
      rw [hcongr, integral_const_mul, (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm hint_pow,
        RCLike.ofRealCLM_apply, show A.spectralDiagMeasure hA ψ = μ from rfl, RCLike.star_def]
      ring

private def polyToLp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    𝕜[X] →ₗ[𝕜] Lp 𝕜 2 (A.spectralDiagMeasure hA ψ) where
  toFun p := (memLp_eval_spectralDiagMeasure A hA ψ p).toLp (fun t : ℝ ↦ p.eval (t : 𝕜))
  map_add' p q := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ (p + q)),
      Lp.coeFn_add ((memLp_eval_spectralDiagMeasure A hA ψ p).toLp _)
        ((memLp_eval_spectralDiagMeasure A hA ψ q).toLp _),
      MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ p),
      MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ q)] with t h1 hadd h2 h3
    rw [h1, hadd, Pi.add_apply, h2, h3, Polynomial.eval_add]
  map_smul' c p := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ (c • p)),
      Lp.coeFn_smul c ((memLp_eval_spectralDiagMeasure A hA ψ p).toLp _),
      MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ p)] with t h1 hsmul h2
    simp only [RingHom.id_apply]
    rw [h1, hsmul, Pi.smul_apply, h2, Polynomial.eval_smul, smul_eq_mul]

private lemma coeFn_polyToLp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) (p : 𝕜[X]) :
    ⇑(polyToLp A hA ψ p) =ᵐ[A.spectralDiagMeasure hA ψ] fun t : ℝ ↦ p.eval (t : 𝕜) :=
  MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ p)

private lemma denseRange_polyToLp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    DenseRange (polyToLp A hA ψ) := by
  let μ := A.spectralDiagMeasure hA ψ
  have hdense_bcf : DenseRange (BoundedContinuousFunction.toLp 2 μ 𝕜 : (ℝ →ᵇ 𝕜) →L[𝕜] Lp 𝕜 2 μ) :=
    BoundedContinuousFunction.toLp_denseRange (p := 2) (E := 𝕜) μ 𝕜 (by norm_num)
  rw [Metric.denseRange_iff]; intro f ε hε
  obtain ⟨g, hg⟩ := hdense_bcf.exists_dist_lt f (half_pos hε)
  let Cμ : ℝ := (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ) + 1
  have hCμ : 0 < Cμ := by positivity
  let δ : ℝ := ε / (4 * Cμ); have hδ : 0 < δ := by positivity
  obtain ⟨pRe, hpRe⟩ := exists_polynomial_near_of_continuousOn (-‖A‖) ‖A‖
    (fun t ↦ RCLike.re (g t)) (RCLike.continuous_re.comp g.continuous).continuousOn δ hδ
  obtain ⟨pIm, hpIm⟩ := exists_polynomial_near_of_continuousOn (-‖A‖) ‖A‖
    (fun t ↦ RCLike.im (g t)) (RCLike.continuous_im.comp g.continuous).continuousOn δ hδ
  let p : 𝕜[X] := pRe.map (algebraMap ℝ 𝕜) + (RCLike.I : 𝕜) • pIm.map (algebraMap ℝ 𝕜)
  refine ⟨p, ?_⟩
  have hbound_ae : ∀ᵐ t : ℝ ∂μ,
      ‖(polyToLp A hA ψ p - BoundedContinuousFunction.toLp 2 μ 𝕜 g) t‖ ≤ 2 * δ := by
    filter_upwards [Lp.coeFn_sub (polyToLp A hA ψ p) (BoundedContinuousFunction.toLp 2 μ 𝕜 g),
      coeFn_polyToLp A hA ψ p, BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) g,
      ae_iff.mpr (A.spectralDiagMeasure_Icc_compl hA ψ)] with t hsub hp hg_ae ht_icc
    rw [hsub, Pi.sub_apply, hp, hg_ae]
    have hpeval : p.eval (t : 𝕜) =
        ((pRe.eval t : ℝ) : 𝕜) + (RCLike.I : 𝕜) * ((pIm.eval t : ℝ) : 𝕜) := by
      simp [p, Polynomial.eval_map, RCLike.algebraMap_eq_ofReal]
    have hgeq : g t =
        ((RCLike.re (g t) : ℝ) : 𝕜) + (RCLike.I : 𝕜) * ((RCLike.im (g t) : ℝ) : 𝕜) := by
      rw [mul_comm]; exact (RCLike.re_add_im (g t)).symm
    have hdiff : p.eval (t : 𝕜) - g t = ((pRe.eval t - RCLike.re (g t) : ℝ) : 𝕜) +
        (RCLike.I : 𝕜) * ((pIm.eval t - RCLike.im (g t) : ℝ) : 𝕜) := by
      conv_lhs => rw [hpeval, hgeq]
      rw [RCLike.ofReal_sub, RCLike.ofReal_sub]; ring
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    calc ‖p.eval (t : 𝕜) - g t‖
        ≤ ‖((pRe.eval t - RCLike.re (g t) : ℝ) : 𝕜)‖ +
            ‖(RCLike.I : 𝕜) * ((pIm.eval t - RCLike.im (g t) : ℝ) : 𝕜)‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ = |pRe.eval t - RCLike.re (g t)| + ‖(RCLike.I : 𝕜)‖ * |pIm.eval t - RCLike.im (g t)| := by
          rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      _ ≤ δ + 1 * δ := by
          gcongr
          · exact (hpRe t ht_icc).le
          · exact (hpIm t ht_icc).le
      _ = 2 * δ := by ring
  have hnorm_diff : dist (BoundedContinuousFunction.toLp 2 μ 𝕜 g) (polyToLp A hA ψ p) ≤
      (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ) * (2 * δ) := by
    rw [dist_comm, dist_eq_norm]; exact Lp.norm_le_of_ae_bound (by positivity) hbound_ae
  have hlt_half : (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ) * (2 * δ) < ε / 2 := by
    have h1 : (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ) < Cμ := by dsimp [Cμ]; linarith
    calc (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ) * (2 * δ)
      _ < Cμ * (2 * δ) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 2 := by dsimp only [δ]; field_simp [hCμ.ne']; norm_num
  exact (dist_triangle f (BoundedContinuousFunction.toLp 2 μ 𝕜 g) _).trans_lt (by linarith)

private def polyToCyclic (A : H →L[𝕜] H) (ψ : H) : 𝕜[X] →ₗ[𝕜] cyclicSubspace A ψ where
  toFun p := ⟨Polynomial.aeval A p ψ, A.aeval_apply_mem_cyclicSubspace ψ p⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma norm_polyToCyclic_eq (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) (p : 𝕜[X]) :
    ‖polyToCyclic A ψ p‖ = ‖polyToLp A hA ψ p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
    ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  congr 1
  change ⟪Polynomial.aeval A p ψ, Polynomial.aeval A p ψ⟫_𝕜 =
    ⟪polyToLp A hA ψ p, polyToLp A hA ψ p⟫_𝕜
  rw [inner_aeval_eq_integral_spectralDiagMeasure, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_polyToLp A hA ψ p] with t ht
  rw [ht, RCLike.inner_apply, RCLike.star_def, mul_comm]

private def cyclicSpectralEquivInv (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    Lp 𝕜 2 (A.spectralDiagMeasure hA ψ) →ₗᵢ[𝕜] cyclicSubspace A ψ :=
  have := (isClosed_cyclicSubspace A ψ).isComplete.completeSpace_coe
  (polyToCyclic A ψ).extendOfIsometry (denseRange_polyToLp A hA ψ) (norm_polyToCyclic_eq A hA ψ)

private lemma surjective_cyclicSpectralEquivInv (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    Function.Surjective (cyclicSpectralEquivInv A hA ψ) := by
  have := (isClosed_cyclicSubspace A ψ).isComplete.completeSpace_coe
  let V := cyclicSpectralEquivInv A hA ψ
  let W : Lp 𝕜 2 (A.spectralDiagMeasure hA ψ) →ₗᵢ[𝕜] H :=
    (cyclicSubspace A ψ).subtypeₗᵢ.comp V
  have hcl : IsClosed (LinearMap.range W.toLinearMap : Set H) :=
    W.isometry.isClosedEmbedding.isClosed_range
  have hpow : ∀ k : ℕ, (A ^ k) ψ ∈ LinearMap.range W.toLinearMap := fun k ↦ by
    refine ⟨polyToLp A hA ψ (Polynomial.X ^ k), ?_⟩
    change ((V (polyToLp A hA ψ (Polynomial.X ^ k)) : cyclicSubspace A ψ) : H) = (A ^ k) ψ
    rw [show V (polyToLp A hA ψ (Polynomial.X ^ k)) = polyToCyclic A ψ (Polynomial.X ^ k) from
      (polyToCyclic A ψ).extendOfIsometry_eq (denseRange_polyToLp A hA ψ)
        (norm_polyToCyclic_eq A hA ψ) (Polynomial.X ^ k)]
    simp [polyToCyclic]
  have hspan : Submodule.span 𝕜 (Set.range fun k : ℕ ↦ (A ^ k) ψ) ≤
      LinearMap.range W.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hpow k
  have hcyc : cyclicSubspace A ψ ≤ LinearMap.range W.toLinearMap := by
    rw [cyclicSubspace_def]; exact Submodule.topologicalClosure_minimal _ hspan hcl
  intro x; obtain ⟨f, hf⟩ := hcyc x.2; exact ⟨f, Subtype.ext hf⟩

/-- Unitary `𝕜`-linear isometric equivalence between the cyclic subspace `cyclicSubspace A ψ`
and `Lp 𝕜 2 (A.spectralDiagMeasure hA ψ)` for any bounded self-adjoint operator `A` on a
complete Hilbert space (without assuming separability). -/
def cyclicSpectralEquiv (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    cyclicSubspace A ψ ≃ₗᵢ[𝕜] Lp 𝕜 2 (A.spectralDiagMeasure hA ψ) :=
  (LinearIsometryEquiv.ofSurjective (cyclicSpectralEquivInv A hA ψ)
    (surjective_cyclicSpectralEquivInv A hA ψ)).symm

/-- Action of `(A.cyclicSpectralEquiv hA ψ).symm` on polynomial `L²`-classes. -/
theorem cyclicSpectralEquiv_symm_of_ae_eq_poly (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H)
    (p : 𝕜[X]) {f : Lp 𝕜 2 (A.spectralDiagMeasure hA ψ)}
    (hf : ⇑f =ᵐ[A.spectralDiagMeasure hA ψ] fun t : ℝ ↦ p.eval (t : 𝕜)) :
    ((A.cyclicSpectralEquiv hA ψ).symm f : H) = Polynomial.aeval A p ψ := by
  have := (isClosed_cyclicSubspace A ψ).isComplete.completeSpace_coe
  have hfeq : f = polyToLp A hA ψ p := Lp.ext (hf.trans (coeFn_polyToLp A hA ψ p).symm)
  rw [hfeq]
  have hV : (A.cyclicSpectralEquiv hA ψ).symm (polyToLp A hA ψ p) =
      cyclicSpectralEquivInv A hA ψ (polyToLp A hA ψ p) := rfl
  rw [hV, cyclicSpectralEquivInv,
    (polyToCyclic A ψ).extendOfIsometry_eq (denseRange_polyToLp A hA ψ)
      (norm_polyToCyclic_eq A hA ψ) p]
  rfl

/-- Action of `(A.cyclicSpectralEquiv hA ψ).symm` on `memLp_eval_spectralDiagMeasure.toLp`. -/
theorem cyclicSpectralEquiv_symm_poly (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H)
    (p : 𝕜[X]) :
    ((A.cyclicSpectralEquiv hA ψ).symm
        ((memLp_eval_spectralDiagMeasure A hA ψ p).toLp (fun t : ℝ ↦ p.eval (t : 𝕜))) : H) =
      Polynomial.aeval A p ψ :=
  cyclicSpectralEquiv_symm_of_ae_eq_poly A hA ψ p
    (MemLp.coeFn_toLp (memLp_eval_spectralDiagMeasure A hA ψ p))

/-- Action of `A.cyclicSpectralEquiv hA ψ` on polynomial vectors `Polynomial.aeval A p ψ`. -/
theorem coeFn_cyclicSpectralEquiv_poly (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H)
    (p : 𝕜[X]) :
    ⇑(A.cyclicSpectralEquiv hA ψ
        ⟨Polynomial.aeval A p ψ, A.aeval_apply_mem_cyclicSubspace ψ p⟩) =ᵐ[
      A.spectralDiagMeasure hA ψ] fun t : ℝ ↦ p.eval (t : 𝕜) := by
  have heq : ⟨Polynomial.aeval A p ψ, A.aeval_apply_mem_cyclicSubspace ψ p⟩ =
      (A.cyclicSpectralEquiv hA ψ).symm (polyToLp A hA ψ p) := Subtype.ext
    (cyclicSpectralEquiv_symm_of_ae_eq_poly A hA ψ p (coeFn_polyToLp A hA ψ p)).symm
  rw [heq, LinearIsometryEquiv.apply_symm_apply]; exact coeFn_polyToLp A hA ψ p

/-- Action of `A.cyclicSpectralEquiv hA ψ` on iterates `(A ^ k) ψ`. -/
theorem coeFn_cyclicSpectralEquiv_pow (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) (k : ℕ) :
    ⇑(A.cyclicSpectralEquiv hA ψ ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩) =ᵐ[
      A.spectralDiagMeasure hA ψ] fun t : ℝ ↦ (t : 𝕜) ^ k := by
  simpa using coeFn_cyclicSpectralEquiv_poly A hA ψ (Polynomial.X ^ k)

/-- `A.cyclicSpectralEquiv hA ψ` maps the cyclic generator `ψ` to the constant `1` in `L²`. -/
theorem coeFn_cyclicSpectralEquiv_self (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    ⇑(A.cyclicSpectralEquiv hA ψ ⟨ψ, self_mem_cyclicSubspace A ψ⟩) =ᵐ[
      A.spectralDiagMeasure hA ψ] fun _ : ℝ ↦ (1 : 𝕜) := by
  simpa using coeFn_cyclicSpectralEquiv_pow A hA ψ 0

/-- Operator intertwining: `cyclicSpectralEquiv` conjugates `A.restrict` on `cyclicSubspace A ψ`
to `MeasureTheory.Lp.mulIdOp`. -/
theorem cyclicSpectralEquiv_restrict (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H)
    (x : cyclicSubspace A ψ) :
    A.cyclicSpectralEquiv hA ψ (A.restrict (mapsTo_cyclicSubspace A ψ) x) =
      MeasureTheory.Lp.mulIdOp 𝕜 (A.spectralDiagMeasure hA ψ)
        ⟨‖A‖, A.spectralDiagMeasure_Icc_compl hA ψ⟩ (A.cyclicSpectralEquiv hA ψ x) := by
  let μ := A.spectralDiagMeasure hA ψ
  let hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0 := ⟨‖A‖, A.spectralDiagMeasure_Icc_compl hA ψ⟩
  let U := A.cyclicSpectralEquiv hA ψ
  let L₁ : cyclicSubspace A ψ →L[𝕜] Lp 𝕜 2 μ :=
    U.toLinearIsometry.toContinuousLinearMap.comp (A.restrict (mapsTo_cyclicSubspace A ψ))
  let L₂ : cyclicSubspace A ψ →L[𝕜] Lp 𝕜 2 μ :=
    (MeasureTheory.Lp.mulIdOp 𝕜 μ hμ).comp U.toLinearIsometry.toContinuousLinearMap
  change L₁ x = L₂ x
  have hpow (k : ℕ) :
      L₁ ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩ =
        L₂ ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩ := by
    refine Lp.ext ?_
    have hL₁ : A.restrict (mapsTo_cyclicSubspace A ψ)
        ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩ =
        ⟨(A ^ (k + 1)) ψ, pow_apply_mem_cyclicSubspace A ψ (k + 1)⟩ :=
      Subtype.ext (congrArg (fun T : H →L[𝕜] H ↦ T ψ) (pow_succ' A k).symm)
    change ⇑(U (A.restrict (mapsTo_cyclicSubspace A ψ)
        ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩)) =ᵐ[μ]
      ⇑(MeasureTheory.Lp.mulIdOp 𝕜 μ hμ (U ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩))
    rw [hL₁]
    filter_upwards [coeFn_cyclicSpectralEquiv_pow A hA ψ (k + 1),
      MeasureTheory.Lp.coeFn_mulIdOp 𝕜 μ hμ
        (U ⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩),
      coeFn_cyclicSpectralEquiv_pow A hA ψ k] with t ht1 ht2 ht3
    rw [ht1, ht2, ht3, pow_succ']
  let S₀ := Submodule.span 𝕜
    (Set.range fun k : ℕ ↦ (⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩ :
      cyclicSubspace A ψ))
  have hspan_set : (S₀ : Set (cyclicSubspace A ψ)) ⊆ {y | L₁ y = L₂ y} := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hz => obtain ⟨k, rfl⟩ := hz; exact hpow k
    | zero => simp
    | add _ _ _ _ hu hv => change L₁ _ = L₂ _ at hu hv ⊢; rw [map_add, map_add, hu, hv]
    | smul _ _ _ hu => change L₁ _ = L₂ _ at hu ⊢; rw [map_smul, map_smul, hu]
  have hlift (z : H) (hz : z ∈ Submodule.span 𝕜 (Set.range fun k : ℕ ↦ (A ^ k) ψ)) :
      ∃ z' ∈ S₀, (z' : H) = z := by
    induction hz using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨k, rfl⟩ := hw
      exact ⟨⟨(A ^ k) ψ, pow_apply_mem_cyclicSubspace A ψ k⟩,
        Submodule.subset_span ⟨k, rfl⟩, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
      exact ⟨u' + v', Submodule.add_mem _ hu' hv', rfl⟩
    | smul c _ _ hu =>
      obtain ⟨u', hu', rfl⟩ := hu; exact ⟨c • u', Submodule.smul_mem _ c hu', rfl⟩
  have hdense : Dense (S₀ : Set (cyclicSubspace A ψ)) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro y
    let z : H := y
    have hy_mem : z ∈ closure (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ (A ^ k) ψ) : Set H) := by
      have hz : z ∈ cyclicSubspace A ψ := y.2
      rwa [cyclicSubspace_def] at hz
    rw [Metric.mem_closure_iff] at hy_mem ⊢; intro ε hε
    obtain ⟨w, hw, hdist⟩ := hy_mem ε hε; obtain ⟨w', hw', rfl⟩ := hlift w hw
    exact ⟨w', hw', hdist⟩
  exact closure_minimal hspan_set (isClosed_eq L₁.continuous L₂.continuous)
    (hdense.closure_eq ▸ Set.mem_univ x)

/-- Almost-everywhere intertwining equation for `A.cyclicSpectralEquiv hA ψ`. -/
theorem coeFn_cyclicSpectralEquiv_restrict (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H)
    (x : cyclicSubspace A ψ) :
    ⇑(A.cyclicSpectralEquiv hA ψ (A.restrict (mapsTo_cyclicSubspace A ψ) x)) =ᵐ[
      A.spectralDiagMeasure hA ψ]
      fun t : ℝ ↦ (t : 𝕜) * (A.cyclicSpectralEquiv hA ψ x) t := by
  rw [cyclicSpectralEquiv_restrict]
  exact MeasureTheory.Lp.coeFn_mulIdOp 𝕜 (A.spectralDiagMeasure hA ψ)
    ⟨‖A‖, A.spectralDiagMeasure_Icc_compl hA ψ⟩ (A.cyclicSpectralEquiv hA ψ x)

/-- Any vector in `A.spectralContinuousSubspace hA` has an atomless spectral diagonal measure. -/
theorem nullSingletonClass_spectralDiagMeasure_of_mem_spectralContinuousSubspace
    (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) {ψ : H}
    (hψ : ψ ∈ A.spectralContinuousSubspace hA) :
    NullSingletonClass (A.spectralDiagMeasure hA ψ) :=
  ⟨(mem_spectralContinuousSubspace_iff A hA ψ).1 hψ⟩

/-- Subtype-measure version of `cyclicSpectralEquiv` supported on
`spectrum ℝ (A.restrictScalars ℝ)`. -/
def cyclicSpectralEquivSpectrum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    cyclicSubspace A ψ ≃ₗᵢ[𝕜]
      Lp 𝕜 2 ((A.spectralDiagMeasure hA ψ).comap
        ((↑) : spectrum ℝ (A.restrictScalars ℝ) → ℝ)) :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  (A.cyclicSpectralEquiv hA ψ).trans
    (MeasureTheory.Lp.comapSubtypeEquiv 𝕜 (A.spectralDiagMeasure hA ψ)
      (spectrum.isClosed _).measurableSet (A.spectralDiagMeasure_spectrum_compl hA ψ))

/-- Almost-everywhere intertwining equation for `cyclicSpectralEquivSpectrum`. -/
theorem coeFn_cyclicSpectralEquivSpectrum_restrict (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : H) (x : cyclicSubspace A ψ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let ν := (A.spectralDiagMeasure hA ψ).comap
      ((↑) : spectrum ℝ (A.restrictScalars ℝ) → ℝ)
    ⇑(A.cyclicSpectralEquivSpectrum hA ψ (A.restrict (mapsTo_cyclicSubspace A ψ) x)) =ᵐ[ν]
      fun t : spectrum ℝ (A.restrictScalars ℝ) ↦
        (t.1 : 𝕜) * (A.cyclicSpectralEquivSpectrum hA ψ x) t := by
  intro _
  let μ := A.spectralDiagMeasure hA ψ; let σ := spectrum ℝ (A.restrictScalars ℝ)
  have hclosed : IsClosed σ := spectrum.isClosed _
  have hmp := MeasureTheory.Lp.measurePreserving_subtype_comap hclosed.measurableSet
    (A.spectralDiagMeasure_spectrum_compl hA ψ)
  dsimp only [cyclicSpectralEquivSpectrum]; simp only [LinearIsometryEquiv.trans_apply]
  have h1 := MeasureTheory.Lp.coeFn_comapSubtypeEquiv 𝕜 μ hclosed.measurableSet
    (A.spectralDiagMeasure_spectrum_compl hA ψ)
    (A.cyclicSpectralEquiv hA ψ (A.restrict (mapsTo_cyclicSubspace A ψ) x))
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_cyclicSpectralEquiv_restrict A hA ψ x)
  dsimp only [Function.comp_def] at h2
  have h3 := MeasureTheory.Lp.coeFn_comapSubtypeEquiv 𝕜 μ hclosed.measurableSet
    (A.spectralDiagMeasure_spectrum_compl hA ψ) (A.cyclicSpectralEquiv hA ψ x)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3; rw [ht1, ht2, ht3]

end CyclicSpectral

/-! ### Separable spectral representation (`\label{thm:separable-spectral-representation}`) -/

section SeparableSpectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*}
    {v : ι → H} (hv : Orthonormal 𝕜 v) : Countable ι := by
  have hdisj : Pairwise fun i j : ι ↦
      Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2)) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj; rw [Metric.mem_ball] at hxi hxj
    have hinner : ⟪v i, -v j⟫_𝕜 = 0 := by rw [inner_neg_right, hv.2 hij, neg_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v i) (-v j) hinner
    rw [norm_neg, hv.1 i, hv.1 j, ← sub_eq_add_neg] at hpyth
    have hdist_sq : dist (v i) (v j) * dist (v i) (v j) = 2 := by rw [dist_eq_norm]; linarith
    have htri : dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
    have hlt : dist (v i) (v j) < 1 := by rw [dist_comm (v i) x] at htri; linarith
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

private lemma range_subtype_comp_symm (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    LinearMap.range ((cyclicSubspace A ψ).subtypeₗᵢ.comp
      (A.cyclicSpectralEquiv hA ψ).symm.toLinearIsometry).toLinearMap =
      cyclicSubspace A ψ := by
  ext x; refine ⟨?_, fun hx ↦ ⟨A.cyclicSpectralEquiv hA ψ ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨f, rfl⟩; exact ((A.cyclicSpectralEquiv hA ψ).symm f).2
  · change (((A.cyclicSpectralEquiv hA ψ).symm
      (A.cyclicSpectralEquiv hA ψ ⟨x, hx⟩) : cyclicSubspace A ψ) : H) = x
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- Every bounded self-adjoint operator on a complete Hilbert space decomposes `H` as a Hilbert
sum of cyclic subspaces indexed by a family of pairwise cyclically orthogonal unit vectors. -/
theorem exists_cyclic_isHilbertSum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    ∃ (S : Set H),
      (∀ v ∈ S, ‖v‖ = 1) ∧
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → (cyclicSubspace A v).IsOrtho (cyclicSubspace A w)) ∧
      (⨆ v : S, cyclicSubspace A v.1).topologicalClosure = ⊤ ∧
      IsHilbertSum 𝕜 (fun v : S ↦ Lp 𝕜 2 (A.spectralDiagMeasure hA v.1))
        (fun v : S ↦ (cyclicSubspace A v.1).subtypeₗᵢ.comp
          (A.cyclicSpectralEquiv hA v.1).symm.toLinearIsometry) := by
  let 𝒞 : Set (Set H) :=
    {S | (∀ v ∈ S, ‖v‖ = 1) ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → (cyclicSubspace A v).IsOrtho (cyclicSubspace A w)}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro v ⟨s, hs, hvs⟩; exact (hc hs).1 v hvs
    · rintro v ⟨s₁, hs₁, hvs₁⟩ w ⟨s₂, hs₂, hws₂⟩ hvw
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 v (h12 hvs₁) w hws₂ hvw
      · exact (hc hs₁).2 v hvs₁ w (h21 hws₂) hvw
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset 𝒞 hchain
  let U : Submodule 𝕜 H := ⨆ v : S, cyclicSubspace A v.1
  let K : Submodule 𝕜 H := U.topologicalClosure
  have hU_inv : ∀ x ∈ U, A x ∈ U := by
    change U ≤ U.comap (A : H →ₗ[𝕜] H)
    exact iSup_le fun v _ hx ↦ le_iSup (fun v : S ↦ cyclicSubspace A v.1) v
      (mapsTo_cyclicSubspace A v.1 hx)
  have hsub_K : (U : Set H) ⊆ A ⁻¹' (K : Set H) :=
    fun x hx ↦ Submodule.le_topologicalClosure U (hU_inv x hx)
  have hK_inv : ∀ x ∈ K, A x ∈ K :=
    closure_minimal hsub_K ((Submodule.isClosed_topologicalClosure U).preimage A.continuous)
  have hK_orth_inv : ∀ x ∈ Kᗮ, A x ∈ Kᗮ :=
    ((hA.isSymmetric.isReducing_iff_mem_invtSubmodule K).2 hK_inv).orthogonal_mem_invtSubmodule
  have hK_top : K = ⊤ := by
    have hK_orth_bot : Kᗮ = ⊥ := by
      by_contra hne
      have hex : ∃ u : H, u ∈ Kᗮ ∧ u ≠ 0 := by
        by_contra hall; push Not at hall
        exact absurd (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot 𝕜).mpr (hall x hx)) hne
      obtain ⟨u, hu_orth, hu0⟩ := hex
      let v₀ : H := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
      have hv₀_orth : v₀ ∈ Kᗮ := Kᗮ.smul_mem ((‖u‖⁻¹ : ℝ) : 𝕜) hu_orth
      have hv₀_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have hpow_mem : ∀ k : ℕ, (A ^ k) v₀ ∈ Kᗮ := fun k ↦ by
        induction k with
        | zero => simpa using hv₀_orth
        | succ k ih =>
          rw [show (A ^ (k + 1)) v₀ = A ((A ^ k) v₀) from by rw [pow_succ']; rfl]
          exact hK_orth_inv _ ih
      have hcyc_le : cyclicSubspace A v₀ ≤ Kᗮ := by
        rw [cyclicSubspace_def]
        refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal K)
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hpow_mem k
      have hv₀_not_mem : v₀ ∉ S := fun hv₀S ↦ by
        have hv₀_K : v₀ ∈ K := Submodule.le_topologicalClosure U
          (le_iSup (fun v : S ↦ cyclicSubspace A v.1) ⟨v₀, hv₀S⟩
            (self_mem_cyclicSubspace A v₀))
        have h0 : v₀ = 0 :=
          inner_self_eq_zero.mp ((Submodule.mem_orthogonal K v₀).1 hv₀_orth v₀ hv₀_K)
        rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
      have hins : insert v₀ S ∈ 𝒞 := ⟨by rintro v (rfl | hv); exacts [hv₀_norm, hS_mem.1 v hv],
        by
          rintro v (rfl | hv) w (rfl | hw) hvw
          · exact absurd rfl hvw
          · have hw_K : cyclicSubspace A w ≤ K :=
              (le_iSup (fun s : S ↦ cyclicSubspace A s.1) ⟨w, hw⟩).trans
                (Submodule.le_topologicalClosure U)
            rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
            have hxy : ⟪y, x⟫_𝕜 = 0 := (Submodule.mem_orthogonal K x).1 (hcyc_le hx) y (hw_K hy)
            rw [← inner_conj_symm, hxy, map_zero]
          · have hv_K : cyclicSubspace A v ≤ K :=
              (le_iSup (fun s : S ↦ cyclicSubspace A s.1) ⟨v, hv⟩).trans
                (Submodule.le_topologicalClosure U)
            rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
            exact (Submodule.mem_orthogonal K y).1 (hcyc_le hy) x (hv_K hx)
          · exact hS_mem.2 v hv w hw hvw⟩
      exact hv₀_not_mem (hS_max hins (Set.subset_insert v₀ S) (Set.mem_insert v₀ S))
    have hcl_K : K.topologicalClosure = K :=
      (Submodule.isClosed_topologicalClosure U).submodule_topologicalClosure_eq
    rw [← hcl_K, ← Submodule.orthogonal_orthogonal_eq_closure, hK_orth_bot,
      Submodule.bot_orthogonal_eq_top]
  let V : ∀ v : S, Lp 𝕜 2 (A.spectralDiagMeasure hA v.1) →ₗᵢ[𝕜] H := fun v ↦
    (cyclicSubspace A v.1).subtypeₗᵢ.comp (A.cyclicSpectralEquiv hA v.1).symm.toLinearIsometry
  have hVortho : OrthogonalFamily 𝕜 (fun v : S ↦ Lp 𝕜 2 (A.spectralDiagMeasure hA v.1)) V := by
    intro v w hvw f g; have hne : v.1 ≠ w.1 := fun heq ↦ hvw (Subtype.ext heq)
    exact (Submodule.isOrtho_iff_inner_eq.1 (hS_mem.2 v.1 v.2 w.1 w.2 hne))
      _ ((A.cyclicSpectralEquiv hA v.1).symm f).2
      _ ((A.cyclicSpectralEquiv hA w.1).symm g).2
  have hVtotal : ⊤ ≤ (⨆ v : S, LinearMap.range (V v).toLinearMap).topologicalClosure := by
    dsimp only [V]; simp_rw [range_subtype_comp_symm]; exact hK_top.ge
  exact ⟨S, hS_mem.1, hS_mem.2, hK_top, IsHilbertSum.mk hVortho hVtotal⟩

private lemma exists_enat_equiv_of_countable {ι : Type*} [Countable ι] :
    ∃ N : ℕ∞, Nonempty ({n : ℕ // (n : ℕ∞) < N} ≃ ι) := by
  by_cases hfin : Finite ι
  · let k : ℕ := Nat.card ι
    let e₁ : {n : ℕ // (n : ℕ∞) < (k : ℕ∞)} ≃ Fin k :=
      { toFun n := ⟨n.1, Nat.cast_lt.mp n.2⟩, invFun i := ⟨i.1, Nat.cast_lt.mpr i.2⟩
        left_inv _ := by ext; rfl, right_inv _ := by ext; rfl }
    exact ⟨(k : ℕ∞), ⟨e₁.trans (Finite.equivFinOfCardEq (rfl : Nat.card ι = k)).symm⟩⟩
  · rw [not_finite_iff_infinite] at hfin
    obtain ⟨e₂⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
    let e₁ : {n : ℕ // (n : ℕ∞) < (⊤ : ℕ∞)} ≃ ℕ :=
      { toFun n := n.1, invFun n := ⟨n, WithTop.coe_lt_top n⟩
        left_inv _ := by ext; rfl, right_inv _ := rfl }
    exact ⟨(⊤ : ℕ∞), ⟨e₁.trans e₂⟩⟩

/-- Separable Spectral Theorem (Multiplication Operator Form, indexed by
`{n : ℕ // (n : ℕ∞) < N}`). Any bounded self-adjoint operator `A` on a separable complete Hilbert
space `H` over `RCLike 𝕜` is unitarily equivalent to coordinatewise multiplication by `t ↦ t`
on a countable Hilbert sum `lp (fun n ↦ Lp 𝕜 2 (μ n)) 2` of finite Borel spectral measures
`μ n = A.spectralDiagMeasure hA (v n)`. -/
theorem exists_spectralRepresentation_enat [TopologicalSpace.SeparableSpace H]
    (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∃ (N : ℕ∞) (v : {n : ℕ // (n : ℕ∞) < N} → H)
      (μ : {n : ℕ // (n : ℕ∞) < N} → Measure ℝ)
      (U : H ≃ₗᵢ[𝕜] lp (fun n ↦ Lp 𝕜 2 (μ n)) 2),
      (∀ n, ‖v n‖ = 1 ∧ μ n = A.spectralDiagMeasure hA (v n) ∧ IsFiniteMeasure (μ n) ∧
        μ n ≠ 0 ∧ μ n (spectrum ℝ (A.restrictScalars ℝ))ᶜ = 0) ∧
      (∀ (x : H) (n), ⇑(U (A x) n) =ᵐ[μ n] fun t : ℝ ↦ (t : 𝕜) * (U x n) t) ∧
      (∀ (φ : lp (fun n ↦ Lp 𝕜 2 (μ n)) 2) (n),
        ⇑(U (A (U.symm φ)) n) =ᵐ[μ n] fun t : ℝ ↦ (t : 𝕜) * (φ n) t) ∧
      (A.spectralContinuousSubspace hA = ⊤ → ∀ n, NullSingletonClass (μ n)) := by
  intro _
  obtain ⟨S, hS_norm, hS_orth, hS_tot, _⟩ := exists_cyclic_isHilbertSum A hA
  have hS_orthonorm : Orthonormal 𝕜 (fun s : S ↦ s.1) := ⟨fun s ↦ hS_norm s.1 s.2,
    fun {s t} hst ↦ (Submodule.isOrtho_iff_inner_eq.1
      (hS_orth s.1 s.2 t.1 t.2 (fun h ↦ hst (Subtype.ext h))))
      s.1 (self_mem_cyclicSubspace A s.1) t.1 (self_mem_cyclicSubspace A t.1)⟩
  have : Countable S := countable_of_orthonormal hS_orthonorm
  obtain ⟨N, ⟨e⟩⟩ := exists_enat_equiv_of_countable (ι := S)
  let v : {n : ℕ // (n : ℕ∞) < N} → H := fun n ↦ (e n).1
  let μ : {n : ℕ // (n : ℕ∞) < N} → Measure ℝ := fun n ↦ A.spectralDiagMeasure hA (v n)
  let V : ∀ n, Lp 𝕜 2 (μ n) →ₗᵢ[𝕜] H := fun n ↦
    (cyclicSubspace A (v n)).subtypeₗᵢ.comp
      (A.cyclicSpectralEquiv hA (v n)).symm.toLinearIsometry
  have hVortho : OrthogonalFamily 𝕜 (fun n ↦ Lp 𝕜 2 (μ n)) V := fun m n hmn f g ↦
    (Submodule.isOrtho_iff_inner_eq.1
      (hS_orth (v m) (e m).2 (v n) (e n).2 (fun heq ↦ hmn (e.injective (Subtype.ext heq)))))
      _ ((A.cyclicSpectralEquiv hA (v m)).symm f).2
      _ ((A.cyclicSpectralEquiv hA (v n)).symm g).2
  have hVtotal : ⊤ ≤ (⨆ n, LinearMap.range (V n).toLinearMap).topologicalClosure := by
    dsimp only [V, μ]; simp_rw [range_subtype_comp_symm]
    have hsup : (⨆ n, cyclicSubspace A (v n)) = ⨆ s : S, cyclicSubspace A s.1 := by
      refine le_antisymm (iSup_le fun n ↦ le_iSup (fun s : S ↦ cyclicSubspace A s.1) (e n))
        (iSup_le fun s ↦ ?_)
      obtain ⟨n, rfl⟩ := e.surjective s; exact le_iSup (fun m ↦ cyclicSubspace A (v m)) n
    rw [hsup, hS_tot]
  have hsum : IsHilbertSum 𝕜 (fun n ↦ Lp 𝕜 2 (μ n)) V := IsHilbertSum.mk hVortho hVtotal
  let U : H ≃ₗᵢ[𝕜] lp (fun n ↦ Lp 𝕜 2 (μ n)) 2 := hsum.linearIsometryEquiv
  have hIcc (n : {n : ℕ // (n : ℕ∞) < N}) :
      ∃ M : ℝ, (μ n) (Set.Icc (-M) M)ᶜ = 0 := ⟨‖A‖, A.spectralDiagMeasure_Icc_compl hA (v n)⟩
  have hintertwine : ∀ (x : H) (n : {n : ℕ // (n : ℕ∞) < N}),
      U (A x) n = MeasureTheory.Lp.mulIdOp 𝕜 (μ n) (hIcc n) (U x n) := fun x n ↦ by
    let L₁ : H →L[𝕜] Lp 𝕜 2 (μ n) :=
      (lp.evalCLM 𝕜 (fun m ↦ Lp 𝕜 2 (μ m)) 2 n).comp
        (U.toLinearIsometry.toContinuousLinearMap.comp A)
    let L₂ : H →L[𝕜] Lp 𝕜 2 (μ n) :=
      (MeasureTheory.Lp.mulIdOp 𝕜 (μ n) (hIcc n)).comp
        ((lp.evalCLM 𝕜 (fun m ↦ Lp 𝕜 2 (μ m)) 2 n).comp U.toLinearIsometry.toContinuousLinearMap)
    change L₁ x = L₂ x
    have hgen (m : {n : ℕ // (n : ℕ∞) < N}) (w : Lp 𝕜 2 (μ m)) : L₁ (V m w) = L₂ (V m w) := by
      have hU_single : U (V m w) = lp.single 2 m w := by
        rw [← hsum.linearIsometryEquiv_symm_apply_single (i := m) w,
          LinearIsometryEquiv.apply_symm_apply]
      let y : cyclicSubspace A (v m) := (A.cyclicSpectralEquiv hA (v m)).symm w
      have hinv : (A.cyclicSpectralEquiv hA (v m)).symm
          (MeasureTheory.Lp.mulIdOp 𝕜 (μ m) (hIcc m) w) =
          A.restrict (mapsTo_cyclicSubspace A (v m)) y := by
        rw [LinearIsometryEquiv.symm_apply_eq]; dsimp only [y]
        rw [cyclicSpectralEquiv_restrict A hA (v m) y, LinearIsometryEquiv.apply_symm_apply]
      have hAy : A (V m w) = V m (MeasureTheory.Lp.mulIdOp 𝕜 (μ m) (hIcc m) w) := by
        change ((A.restrict (mapsTo_cyclicSubspace A (v m)) y : cyclicSubspace A (v m)) : H) =
          (((A.cyclicSpectralEquiv hA (v m)).symm
            (MeasureTheory.Lp.mulIdOp 𝕜 (μ m) (hIcc m) w) : cyclicSubspace A (v m)) : H)
        rw [hinv]
      have hUAy : U (A (V m w)) = lp.single 2 m (MeasureTheory.Lp.mulIdOp 𝕜 (μ m) (hIcc m) w) := by
        rw [hAy, ← hsum.linearIsometryEquiv_symm_apply_single (i := m),
          LinearIsometryEquiv.apply_symm_apply]
      change U (A (V m w)) n = MeasureTheory.Lp.mulIdOp 𝕜 (μ n) (hIcc n) (U (V m w) n)
      rw [hUAy, hU_single]; by_cases hmn : m = n
      · subst hmn; simp [lp.single_apply]
      · simp [lp.single_apply, hmn]
    have hsup_eq : ((⨆ m, LinearMap.range (V m).toLinearMap : Submodule 𝕜 H) : Set H) ⊆
        {z : H | L₁ z = L₂ z} := fun z hz ↦ by
      induction hz using Submodule.iSup_induction' with
      | mem m _ hwm => obtain ⟨u, rfl⟩ := hwm; exact hgen m u
      | zero => simp
      | add _ _ _ _ hu hv => change L₁ _ = L₂ _ at hu hv ⊢; rw [map_add, map_add, hu, hv]
    have hz_mem : x ∈ (⨆ m, LinearMap.range (V m).toLinearMap).topologicalClosure := by
      rw [eq_top_iff.mpr hVtotal]; exact Submodule.mem_top
    exact closure_minimal hsup_eq (isClosed_eq L₁.continuous L₂.continuous) hz_mem
  refine ⟨N, v, μ, U, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hS_norm (v n) (e n).2, rfl, A.isFiniteMeasure_spectralDiagMeasure hA (v n), ?_,
      A.spectralDiagMeasure_spectrum_compl hA (v n)⟩
    intro hμ0; rw [A.spectralDiagMeasure_eq_zero_iff hA (v n)] at hμ0
    have hn := hS_norm (v n) (e n).2; rw [hμ0, norm_zero] at hn; exact zero_ne_one hn
  · intro x n; rw [hintertwine x n]; exact MeasureTheory.Lp.coeFn_mulIdOp 𝕜 (μ n) (hIcc n) (U x n)
  · intro φ n
    have h := hintertwine (U.symm φ) n; rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [h]; exact MeasureTheory.Lp.coeFn_mulIdOp 𝕜 (μ n) (hIcc n) (φ n)
  · intro hcont n
    refine A.nullSingletonClass_spectralDiagMeasure_of_mem_spectralContinuousSubspace hA ?_
    rw [hcont]; exact Submodule.mem_top

/-- Countable-index variant of the separable spectral theorem. -/
theorem exists_spectralRepresentation_countable [TopologicalSpace.SeparableSpace H]
    (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∃ (ι : Type) (_ : Countable ι) (v : ι → H) (μ : ι → Measure ℝ)
      (U : H ≃ₗᵢ[𝕜] lp (fun i ↦ Lp 𝕜 2 (μ i)) 2),
      (∀ i, ‖v i‖ = 1 ∧ μ i = A.spectralDiagMeasure hA (v i) ∧ IsFiniteMeasure (μ i) ∧
        μ i ≠ 0 ∧ μ i (spectrum ℝ (A.restrictScalars ℝ))ᶜ = 0) ∧
      (∀ (x : H) (i), ⇑(U (A x) i) =ᵐ[μ i] fun t : ℝ ↦ (t : 𝕜) * (U x i) t) ∧
      (∀ (φ : lp (fun i ↦ Lp 𝕜 2 (μ i)) 2) (i),
        ⇑(U (A (U.symm φ)) i) =ᵐ[μ i] fun t : ℝ ↦ (t : 𝕜) * (φ i) t) ∧
      (A.spectralContinuousSubspace hA = ⊤ → ∀ i, NullSingletonClass (μ i)) := by
  intro _
  obtain ⟨N, v, μ, U, h1, h2, h3, h4⟩ := exists_spectralRepresentation_enat A hA
  exact ⟨{n : ℕ // (n : ℕ∞) < N}, inferInstance, v, μ, U, h1, h2, h3, h4⟩

omit [CompleteSpace H] in
private def lpCongr {ι : Type*} {G₁ G₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, InnerProductSpace 𝕜 (G₁ i)]
    [∀ i, NormedAddCommGroup (G₂ i)] [∀ i, InnerProductSpace 𝕜 (G₂ i)]
    (e : ∀ i, G₁ i ≃ₗᵢ[𝕜] G₂ i) : lp G₁ 2 ≃ₗᵢ[𝕜] lp G₂ 2 where
  toFun φ := ⟨fun i ↦ e i (φ i), (memℓp_gen_iff (by norm_num)).2 <| by
    simpa using (memℓp_gen_iff (by norm_num)).1 (lp.memℓp φ)⟩
  invFun ψ := ⟨fun i ↦ (e i).symm (ψ i), (memℓp_gen_iff (by norm_num)).2 <| by
    simpa using (memℓp_gen_iff (by norm_num)).1 (lp.memℓp ψ)⟩
  left_inv φ := lp.ext <| funext fun i ↦ (e i).left_inv (φ i)
  right_inv ψ := lp.ext <| funext fun i ↦ (e i).right_inv (ψ i)
  map_add' φ₁ φ₂ := lp.ext <| funext fun i ↦ by simp only [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c φ := lp.ext <| funext fun i ↦ by
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, map_smul]
  norm_map' φ := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hsq : ‖(⟨fun i ↦ e i (φ i), (memℓp_gen_iff h2).2 <| by
        simpa using (memℓp_gen_iff h2).1 (lp.memℓp φ)⟩ : lp G₂ 2)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖φ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]; exact tsum_congr fun i ↦ by simp
    exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

omit [CompleteSpace H] in
private lemma lpCongr_apply {ι : Type*} {G₁ G₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, InnerProductSpace 𝕜 (G₁ i)]
    [∀ i, NormedAddCommGroup (G₂ i)] [∀ i, InnerProductSpace 𝕜 (G₂ i)]
    (e : ∀ i, G₁ i ≃ₗᵢ[𝕜] G₂ i) (φ : lp G₁ 2) (i : ι) : lpCongr e φ i = e i (φ i) := rfl

/-- Subtype-measure variant of the separable spectral theorem on
`spectrum ℝ (A.restrictScalars ℝ)`. -/
theorem exists_spectralRepresentation_spectrum_enat [TopologicalSpace.SeparableSpace H]
    (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∃ (N : ℕ∞) (v : {n : ℕ // (n : ℕ∞) < N} → H)
      (ν : {n : ℕ // (n : ℕ∞) < N} → Measure (spectrum ℝ (A.restrictScalars ℝ)))
      (U : H ≃ₗᵢ[𝕜] lp (fun n ↦ Lp 𝕜 2 (ν n)) 2),
      (∀ n, ‖v n‖ = 1 ∧
        ν n = (A.spectralDiagMeasure hA (v n)).comap ((↑) : _ → ℝ) ∧
        IsFiniteMeasure (ν n) ∧ ν n ≠ 0) ∧
      (∀ (x : H) (n),
        ⇑(U (A x) n) =ᵐ[ν n]
          fun t : spectrum ℝ (A.restrictScalars ℝ) ↦ (t.1 : 𝕜) * (U x n) t) ∧
      (∀ (φ : lp (fun n ↦ Lp 𝕜 2 (ν n)) 2) (n),
        ⇑(U (A (U.symm φ)) n) =ᵐ[ν n]
          fun t : spectrum ℝ (A.restrictScalars ℝ) ↦ (t.1 : 𝕜) * (φ n) t) ∧
      (A.spectralContinuousSubspace hA = ⊤ → ∀ n, NullSingletonClass (ν n)) := by
  intro _
  let σ := spectrum ℝ (A.restrictScalars ℝ); have hclosed : IsClosed σ := spectrum.isClosed _
  obtain ⟨N, v, μ, U₀, hprops, hinter_x, _, hnull⟩ := exists_spectralRepresentation_enat A hA
  let ν : {n : ℕ // (n : ℕ∞) < N} → Measure σ := fun n ↦ (μ n).comap ((↑) : σ → ℝ)
  let eqv (n : {n : ℕ // (n : ℕ∞) < N}) : Lp 𝕜 2 (μ n) ≃ₗᵢ[𝕜] Lp 𝕜 2 (ν n) :=
    MeasureTheory.Lp.comapSubtypeEquiv 𝕜 (μ n) hclosed.measurableSet (hprops n).2.2.2.2
  have hmp (n : {n : ℕ // (n : ℕ∞) < N}) : MeasurePreserving ((↑) : σ → ℝ) (ν n) (μ n) :=
    MeasureTheory.Lp.measurePreserving_subtype_comap hclosed.measurableSet (hprops n).2.2.2.2
  let U : H ≃ₗᵢ[𝕜] lp (fun n ↦ Lp 𝕜 2 (ν n)) 2 := U₀.trans (lpCongr eqv)
  have hU_apply (z : H) (n) : U z n = eqv n (U₀ z n) := lpCongr_apply eqv (U₀ z) n
  have hx_inter (x : H) (n : {n : ℕ // (n : ℕ∞) < N}) :
      ⇑(U (A x) n) =ᵐ[ν n] fun t : σ ↦ (t.1 : 𝕜) * (U x n) t := by
    have h1 : ⇑(eqv n (U₀ (A x) n)) =ᵐ[ν n] fun t : σ ↦ (U₀ (A x) n) t.1 :=
      MeasureTheory.Lp.coeFn_comapSubtypeEquiv 𝕜 (μ n) hclosed.measurableSet
        (hprops n).2.2.2.2 (U₀ (A x) n)
    have h2 : (fun t : σ ↦ (U₀ (A x) n) t.1) =ᵐ[ν n] fun t : σ ↦ (t.1 : 𝕜) * (U₀ x n) t.1 :=
      (hmp n).quasiMeasurePreserving.ae_eq_comp (hinter_x x n)
    have h3 : ⇑(eqv n (U₀ x n)) =ᵐ[ν n] fun t : σ ↦ (U₀ x n) t.1 :=
      MeasureTheory.Lp.coeFn_comapSubtypeEquiv 𝕜 (μ n) hclosed.measurableSet
        (hprops n).2.2.2.2 (U₀ x n)
    rw [hU_apply (A x) n, hU_apply x n]
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3; rw [ht1, ht2, ht3]
  refine ⟨N, v, ν, U, ?_, hx_inter, fun φ n ↦ ?_, ?_⟩
  · intro n
    have hfin_μ : IsFiniteMeasure (μ n) := (hprops n).2.2.1
    have hfin_ν : IsFiniteMeasure (ν n) := ⟨by
      rw [← Set.preimage_univ (f := ((↑) : σ → ℝ)),
        ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, (hmp n).map_eq]
      exact measure_lt_top (μ n) Set.univ⟩
    refine ⟨(hprops n).1, ?_, hfin_ν, fun hν0 ↦ (hprops n).2.2.2.1 ?_⟩
    · dsimp only [ν]; rw [(hprops n).2.1]
    · rw [← (hmp n).map_eq, hν0, Measure.map_zero]
  · simpa [LinearIsometryEquiv.apply_symm_apply] using hx_inter (U.symm φ) n
  · intro hcont n
    have : NullSingletonClass (μ n) := hnull hcont n
    refine ⟨fun x ↦ ?_⟩
    have hemb := MeasurableEmbedding.subtype_coe hclosed.measurableSet
    rw [show ν n = (μ n).comap ((↑) : σ → ℝ) from rfl, hemb.comap_apply, Set.image_singleton]
    exact measure_singleton (x.1)

end SeparableSpectral

/-! ### Non-vacuity and multiplicity sharpness witnesses
(`\label{prop:cyclic-spectral-witnesses}`) -/

section Witnesses

/-- Every `Lp 𝕜 2 μ` multiplication operator `mulIdOp 𝕜 μ hμ` associated with an atomless measure
has `spectralContinuousSubspace = ⊤` and trivial real point spectrum. -/
theorem spectralContinuousSubspace_mulIdOp (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    [NullSingletonClass μ] (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0) :
    (MeasureTheory.Lp.mulIdOp 𝕜 μ hμ).spectralContinuousSubspace
      (MeasureTheory.Lp.isSelfAdjoint_mulIdOp 𝕜 μ hμ) = ⊤ ∧
      ∀ r : ℝ,
        (MeasureTheory.Lp.mulIdOp 𝕜 μ hμ -
          (r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ)).ker = ⊥ := by
  let A := MeasureTheory.Lp.mulIdOp 𝕜 μ hμ
  have hA := MeasureTheory.Lp.isSelfAdjoint_mulIdOp 𝕜 μ hμ
  have hker : ∀ r : ℝ, (A - (r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ)).ker = ⊥ := fun r ↦ by
    rw [eq_bot_iff]; intro f hf
    have hsub_eq : A f = (r : 𝕜) • f := sub_eq_zero.mp hf
    rw [Submodule.mem_bot]; refine Lp.ext ?_
    have hsub : ⇑(A f) =ᵐ[μ] ⇑((r : 𝕜) • f) := by rw [hsub_eq]
    have hpt : ∀ᵐ t : ℝ ∂μ, (t - r : ℝ) = 0 ∨ f t = 0 := by
      filter_upwards [MeasureTheory.Lp.coeFn_mulIdOp 𝕜 μ hμ f, Lp.coeFn_smul (r : 𝕜) f, hsub]
        with t ht1 ht2 h12
      have hmul : (t : 𝕜) * f t = (r : 𝕜) * f t := by
        rw [← ht1, h12, ht2, Pi.smul_apply, smul_eq_mul]
      have hdiff : ((t - r : ℝ) : 𝕜) * f t = 0 := by
        rw [RCLike.ofReal_sub]; linear_combination hmul
      rcases mul_eq_zero.mp hdiff with htr | hft
      · exact Or.inl (RCLike.ofReal_eq_zero.mp htr)
      · exact Or.inr hft
    filter_upwards [hpt, Measure.ae_ne μ r, Lp.coeFn_zero 𝕜 2 μ] with t ht hne hz
    rw [hz, Pi.zero_apply]
    rcases ht with htr | hft
    · exact absurd (sub_eq_zero.mp htr) hne
    · exact hft
  refine ⟨?_, hker⟩
  rw [eq_top_iff]; intro f _; rw [mem_spectralContinuousSubspace_iff]; intro r
  have hmem : A.spectralProj hA {r} (measurableSet_singleton r) f ∈
      (A - (r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ)).ker := by
    rw [A.ker_sub_smul_eq_range_spectralProj_singleton hA r]; exact ⟨f, rfl⟩
  rw [hker r, Submodule.mem_bot] at hmem
  rw [← MeasureTheory.measureReal_eq_zero_iff (measure_ne_top _ _),
    ← A.norm_spectralProj_apply_sq hA {r} (measurableSet_singleton r) f, hmem, norm_zero, sq,
    mul_zero]

/-- Witness 1 (Cyclic 2D diagonal operator): `diag(0, 1)` on `EuclideanSpace 𝕜 (Fin 2)` is
self-adjoint, admits a unit cyclic vector `ψ`, and admits a spectral multiplication
representation with `N = 1`. -/
theorem exists_cyclic_diag_two_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (hA : IsSelfAdjoint A) (ψ : EuclideanSpace 𝕜 (Fin 2)),
      ‖ψ‖ = 1 ∧ IsCyclicVector A ψ ∧
      Nonempty (cyclicSubspace A ψ ≃ₗᵢ[𝕜] Lp 𝕜 2 (A.spectralDiagMeasure hA ψ)) := by
  let Afun : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    { toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 1 then x 1 else 0
      map_add' _ _ := by
        apply WithLp.ofLp_injective 2; ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' _ _ := by
        apply WithLp.ofLp_injective 2; ext i
        simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  let A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    LinearMap.mkContinuous Afun 1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue]
      have h0 : ‖(Afun x) 0‖ ^ 2 = 0 := by
        change ‖(if (0 : Fin 2) = 1 then x 1 else 0)‖ ^ 2 = 0; simp
      have h1 : ‖(Afun x) 1‖ ^ 2 = ‖x 1‖ ^ 2 := by
        change ‖(if (1 : Fin 2) = 1 then x 1 else 0)‖ ^ 2 = ‖x 1‖ ^ 2; simp
      rw [h0, h1, zero_add]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hA : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff_isSymmetric]; intro x y; change ⟪A x, y⟫_𝕜 = ⟪x, A y⟫_𝕜
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue]
    have hAx0 : (A x) 0 = 0 := by change (if (0 : Fin 2) = 1 then x 1 else 0) = 0; simp
    have hAx1 : (A x) 1 = x 1 := by change (if (1 : Fin 2) = 1 then x 1 else 0) = x 1; simp
    have hAy0 : (A y) 0 = 0 := by change (if (0 : Fin 2) = 1 then y 1 else 0) = 0; simp
    have hAy1 : (A y) 1 = y 1 := by change (if (1 : Fin 2) = 1 then y 1 else 0) = y 1; simp
    rw [hAx0, hAx1, hAy0, hAy1]; simp
  let u : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : 𝕜)
  have hu_norm : ‖u‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp [u]; norm_num
  let ψ : EuclideanSpace 𝕜 (Fin 2) := ((Real.sqrt 2)⁻¹ : 𝕜) • u
  have hψ_norm : ‖ψ‖ = 1 := by
    dsimp only [ψ]
    rw [norm_smul, hu_norm, ← RCLike.ofReal_inv, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ_norm; exact zero_ne_one hψ_norm
  have hcyc : cyclicSubspace A ψ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hu_mem : u ∈ cyclicSubspace A ψ := by
      have heq : u = (Real.sqrt 2 : 𝕜) • ψ := by
        dsimp only [ψ]
        rw [smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), RCLike.ofReal_one, one_smul]
      rw [heq]; exact (cyclicSubspace A ψ).smul_mem _ (self_mem_cyclicSubspace A ψ)
    have hAu_mem : A u ∈ cyclicSubspace A ψ := mapsTo_cyclicSubspace A ψ hu_mem
    have hx_eq : x = x 0 • (u - A u) + x 1 • A u := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · have hAu0 : (A u) 0 = 0 := by change (if (0 : Fin 2) = 1 then u 1 else 0) = 0; simp
        simp [u, hAu0]
      · have hAu1 : (A u) 1 = 1 := by change (if (1 : Fin 2) = 1 then u 1 else 0) = 1; simp [u]
        simp [u, hAu1]
    rw [hx_eq]
    exact (cyclicSubspace A ψ).add_mem
      ((cyclicSubspace A ψ).smul_mem _ ((cyclicSubspace A ψ).sub_mem hu_mem hAu_mem))
      ((cyclicSubspace A ψ).smul_mem _ hAu_mem)
  exact ⟨A, hA, ψ, hψ_norm, ⟨hψ_ne, hcyc⟩, ⟨A.cyclicSpectralEquiv hA ψ⟩⟩

/-- Witness 2 (Multiplicity-2 identity operator): `id` on `EuclideanSpace 𝕜 (Fin 2)` has no
cyclic vector, and every spectral multiplication representation `(N, v, μ, U)` satisfies
`2 ≤ N`. -/
theorem id_euclideanSpace_two_not_cyclic (𝕜 : Type*) [RCLike 𝕜] :
    let I₂ := ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))
    let hI₂ : IsSelfAdjoint I₂ := by rw [isSelfAdjoint_iff_isSymmetric]; intro _ _; rfl
    (∀ ψ : EuclideanSpace 𝕜 (Fin 2), ¬ IsCyclicVector I₂ ψ) ∧
      ∀ (N : ℕ∞) (v : {n : ℕ // (n : ℕ∞) < N} → EuclideanSpace 𝕜 (Fin 2))
        (μ : {n : ℕ // (n : ℕ∞) < N} → Measure ℝ)
        (_ : EuclideanSpace 𝕜 (Fin 2) ≃ₗᵢ[𝕜] lp (fun n ↦ Lp 𝕜 2 (μ n)) 2),
        (∀ n, ‖v n‖ = 1 ∧ μ n = I₂.spectralDiagMeasure hI₂ (v n)) → (2 : ℕ∞) ≤ N := by
  intro I₂ hI₂
  have hI₂_pow (k : ℕ) (x : EuclideanSpace 𝕜 (Fin 2)) : (I₂ ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih]; rfl
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine ⟨fun ψ ⟨_, htop⟩ ↦ ?_, fun N v μ U hcond ↦ ?_⟩
  · have hcyc_le : cyclicSubspace I₂ ψ ≤ Submodule.span 𝕜 {ψ} := by
      rw [cyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_of_finiteDimensional _)
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      dsimp only; rw [hI₂_pow k ψ]; exact Submodule.subset_span rfl
    have hfin1 : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 2)) ≤
        Module.finrank 𝕜 (Submodule.span 𝕜 {ψ}) := by
      rw [← finrank_top 𝕜 (EuclideanSpace 𝕜 (Fin 2))]; exact Submodule.finrank_mono (htop ▸ hcyc_le)
    have hfin2 : Module.finrank 𝕜 (Submodule.span 𝕜 {ψ}) ≤ 1 := by
      by_cases hψ0 : ψ = 0
      · rw [hψ0, Submodule.span_zero_singleton, finrank_bot]; norm_num
      · rw [finrank_span_singleton hψ0]
    omega
  · by_contra hlt; push Not at hlt; cases N with
    | top => simp at hlt
    | coe m =>
      have hm2 : m < 2 := Nat.cast_lt.mp hlt; interval_cases m
      · have : Subsingleton (lp (fun n : {n : ℕ // (n : ℕ∞) < (0 : ℕ)} ↦ Lp 𝕜 2 (μ n)) 2) :=
          ⟨fun _ _ ↦ lp.ext <| funext fun ⟨_, hn⟩ ↦ by simp at hn⟩
        have h0 : (U (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : 𝕜))) = U 0 := Subsingleton.elim _ _
        have h10 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) ↦ x 0) (U.injective h0); simp at h10
      · let n₀ : {n : ℕ // (n : ℕ∞) < (1 : ℕ)} := ⟨0, by norm_num⟩
        have huniq : ∀ n : {n : ℕ // (n : ℕ∞) < (1 : ℕ)}, n = n₀ := fun ⟨k, hk⟩ ↦
          Subtype.ext (Nat.lt_one_iff.mp (Nat.cast_lt.mp hk))
        have hv0 : ‖v n₀‖ = 1 := (hcond n₀).1
        have hμ0 : μ n₀ = I₂.spectralDiagMeasure hI₂ (v n₀) := (hcond n₀).2
        have : IsFiniteMeasure (μ n₀) := by
          rw [hμ0]; exact I₂.isFiniteMeasure_spectralDiagMeasure hI₂ (v n₀)
        have hIcc : (μ n₀) (Set.Icc (-‖I₂‖) ‖I₂‖)ᶜ = 0 := by
          rw [hμ0]; exact I₂.spectralDiagMeasure_Icc_compl hI₂ (v n₀)
        have hmom (k : ℕ) : ∫ t : ℝ, t ^ k ∂(μ n₀) = 1 := by
          rw [hμ0, ← I₂.re_inner_pow_eq_integral_spectralDiagMeasure hI₂ (v n₀) k,
            hI₂_pow k (v n₀), inner_self_eq_norm_sq, hv0, one_pow]
        have hint_poly (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ k) (μ n₀) :=
          integrable_of_Icc_compl hIcc (continuous_pow k)
        have hadd1 : Integrable (fun t : ℝ ↦ t ^ 2 + (-2 : ℝ) * t ^ 1) (μ n₀) :=
          (hint_poly 2).add ((hint_poly 1).const_mul (-2))
        have hfun : (fun t : ℝ ↦ (t - 1) ^ 2) =
            fun t : ℝ ↦ (t ^ 2 + (-2 : ℝ) * t ^ 1) + t ^ 0 := funext fun t ↦ by ring
        have hint0 : ∫ t : ℝ, (t - 1) ^ 2 ∂(μ n₀) = 0 := by
          rw [hfun, integral_add hadd1 (hint_poly 0),
            integral_add (hint_poly 2) ((hint_poly 1).const_mul (-2)), integral_const_mul,
            hmom 2, hmom 1, hmom 0]; ring
        have hae1 : ∀ᵐ t : ℝ ∂(μ n₀), t = 1 := by
          have h0 := (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun t ↦ sq_nonneg (t - 1)) (hfun ▸ hadd1.add (hint_poly 0))).mp hint0
          exact h0.mono fun t ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
        let c₁ : Lp 𝕜 2 (μ n₀) := (memLp_const (1 : 𝕜)).toLp (fun _ ↦ (1 : 𝕜))
        have hspan_top : Submodule.span 𝕜 {c₁} = ⊤ := by
          rw [eq_top_iff]; intro f _; rw [Submodule.mem_span_singleton]; refine ⟨f 1, Lp.ext ?_⟩
          filter_upwards [Lp.coeFn_smul (f 1) c₁,
            MemLp.coeFn_toLp (memLp_const (1 : 𝕜) (μ := μ n₀) (p := 2)), hae1]
            with t hsmul hc1 ht
          rw [hsmul, Pi.smul_apply, hc1, smul_eq_mul, mul_one, ht]
        have hfin_lp : Module.finrank 𝕜 (Lp 𝕜 2 (μ n₀)) ≤ 1 := by
          rw [← finrank_top 𝕜 (Lp 𝕜 2 (μ n₀)), ← hspan_top]
          by_cases hc0 : c₁ = 0
          · rw [hc0, Submodule.span_zero_singleton, finrank_bot]; norm_num
          · rw [finrank_span_singleton hc0]
        have : Finite {n : ℕ // (n : ℕ∞) < (1 : ℕ)} := Finite.of_equiv Unit
          ⟨fun _ ↦ n₀, fun _ ↦ (), fun _ ↦ rfl, fun n ↦ (huniq n).symm⟩
        let e_coord : lp (fun n : {n : ℕ // (n : ℕ∞) < (1 : ℕ)} ↦ Lp 𝕜 2 (μ n)) 2 ≃ₗ[𝕜]
            Lp 𝕜 2 (μ n₀) :=
          { toFun φ := φ n₀, invFun g := ⟨fun n ↦ huniq n ▸ g, Memℓp.all _⟩
            left_inv φ := by ext n; rcases huniq n with rfl; rfl
            right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
        have hfin_E : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 2)) =
            Module.finrank 𝕜 (Lp 𝕜 2 (μ n₀)) := (U.toLinearEquiv.trans e_coord).finrank_eq
        omega

/-- Witness 3 (Purely continuous spectrum on `[0, 1]`): `mulIdOp` on
`Lp 𝕜 2 (volume.restrict (Set.Icc (0 : ℝ) 1))` is self-adjoint with
`spectralContinuousSubspace = ⊤`, empty real point spectrum, and real spectrum equal to `[0, 1]`. -/
theorem mulIdOp_Icc_zero_one_continuous_spectrum (𝕜 : Type*) [RCLike 𝕜] :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (hμ : ∃ M : ℝ, μ (Set.Icc (-M) M)ᶜ = 0),
      let A := MeasureTheory.Lp.mulIdOp 𝕜 μ hμ
      let hA := MeasureTheory.Lp.isSelfAdjoint_mulIdOp 𝕜 μ hμ
      A.spectralContinuousSubspace hA = ⊤ ∧
        (∀ r : ℝ, (A - (r : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ)).ker = ⊥) ∧
        spectrum ℝ (A.restrictScalars ℝ) = Set.Icc (0 : ℝ) 1 := by
  intro μ
  have hIcc1 : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    dsimp only [μ]; rw [Measure.restrict_apply measurableSet_Icc.compl]
    have hempty : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false]; rintro ⟨hnot, _, h1⟩; exact hnot ⟨by linarith, h1⟩
    rw [hempty, measure_empty]
  refine ⟨⟨1, hIcc1⟩, ?_⟩; dsimp only
  have : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have : NullSingletonClass μ := Measure.restrict.instNullSingletonClass _
  refine ⟨(spectralContinuousSubspace_mulIdOp 𝕜 ⟨1, hIcc1⟩).1,
    (spectralContinuousSubspace_mulIdOp 𝕜 ⟨1, hIcc1⟩).2, ?_⟩
  ext r; rw [MeasureTheory.Lp.mem_spectrum_restrictScalars_mulIdOp_iff 𝕜 ⟨1, hIcc1⟩ r]
  constructor
  · intro hpos; by_contra hr
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isClosed_Icc.isOpen_compl r hr
    have h0 : μ (Metric.ball r δ) = 0 := by
      dsimp only [μ]; rw [Measure.restrict_apply measurableSet_ball]
      have hempty : Metric.ball r δ ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht1, ht2⟩; exact hsub ht1 ht2
      rw [hempty, measure_empty]
    exact (hpos δ hδ).ne' h0
  · intro hr δ hδ
    let a := max 0 (r - δ / 2); let b := min 1 (r + δ / 2)
    have hab : a < b := by
      rcases hr with ⟨hr0, hr1⟩
      simp only [a, b, lt_min_iff, max_lt_iff]; constructor <;> constructor <;> linarith
    have hsub_int : Set.Ioo a b ⊆ Metric.ball r δ ∩ Set.Icc (0 : ℝ) 1 := by
      intro t ⟨hta, htb⟩
      have ha1 : 0 ≤ a := le_max_left _ _; have ha2 : r - δ / 2 ≤ a := le_max_right _ _
      have hb1 : b ≤ 1 := min_le_left _ _; have hb2 : b ≤ r + δ / 2 := min_le_right _ _
      refine ⟨?_, ⟨by linarith, by linarith⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    dsimp only [μ]; rw [Measure.restrict_apply measurableSet_ball]
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
      (measure_mono hsub_int)

end Witnesses

end ContinuousLinearMap

end
