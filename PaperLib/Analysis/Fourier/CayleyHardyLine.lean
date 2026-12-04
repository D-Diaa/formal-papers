module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Fourier.Hardy.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# The Boundary Hardy Space $H^2_+(\mathbb{R})$ and the Unitary Cayley Transform

This module formalizes the upper half-plane boundary Hardy space $H^2_+(\mathbb{R})$ on the real
line and the unitary Cayley transform $L^2(\mathbb{T}) \simeq_{\mathbb{C}} L^2(\mathbb{R})$
carrying the periodic Hardy space $H^2(\mathbb{T})$ onto $H^2_+(\mathbb{R})$ (K. Hoffman,
*Banach Spaces of Analytic Functions*, Prentice-Hall, 1962, Ch. 8; H. Helson, *Lectures on
Invariant Subspaces*, Academic Press, 1964, Lecture V), proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.hardyLineSubmodule`, `MeasureTheory.mem_hardyLineSubmodule_iff`,
  `MeasureTheory.isClosed_hardyLineSubmodule`: the closed Hardy subspace
  $H^2_+(\mathbb{R}) = \mathcal{F}_B^{-1}(\chi_{(0, \infty)} L^2(\mathbb{R}))$ of
  $L^2(\mathbb{R})$.
* `MeasureTheory.cayleyCircle`, `MeasureTheory.cayleyCircle_apply`,
  `MeasureTheory.cayleyUnitary`, `MeasureTheory.cayleyUnitary_coeFn`,
  `MeasureTheory.cayleyUnitary_multiplicationOperator`, `MeasureTheory.fourier_one_cayleyCircle`,
  `MeasureTheory.map_hardySubmodule_cayleyUnitary`: the unitary Cayley transform
  $L^2(\mathbb{T}) \simeq_{\mathbb{C}} L^2(\mathbb{R})$ mapping `TauCeti.hardySubmodule` onto
  `hardyLineSubmodule` and intertwining $L^\infty$ multiplication operators.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate

namespace MeasureTheory

section HardyLine

private def halfLineSupportSubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {g : Lp ℂ 2 (volume : Measure ℝ) | ∀ᵐ x ∂volume, x ≤ 0 → g x = 0}
  zero_mem' := by filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx _; exact hx
  add_mem' {f g} hf hg := by
    change ∀ᵐ x ∂volume, x ≤ 0 → (f + g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hf0 hg0 hx
    rw [hadd, Pi.add_apply, hf0 hx, hg0 hx, add_zero]
  smul_mem' c {f} hf := by
    change ∀ᵐ x ∂volume, x ≤ 0 → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hf0 hx
    rw [hsmul, Pi.smul_apply, hf0 hx, smul_zero]

private theorem mem_halfLineSupportSubmodule_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
    g ∈ halfLineSupportSubmodule ↔ ∀ᵐ x ∂volume, x ≤ 0 → g x = 0 :=
  Iff.rfl

private theorem isClosed_halfLineSupportSubmodule :
    IsClosed (halfLineSupportSubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  let χ : ℝ → ℂ := (Set.Iic (0 : ℝ)).indicator 1
  have hχ_mem : MemLp χ ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable 1
      (.of_forall fun x ↦ by by_cases hx : x ≤ 0 <;> simp [χ, hx])
  let M : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.multiplicationOperator (hχ_mem.toLp χ)
  have heq : (halfLineSupportSubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) = M ⁻¹' {0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff,
      mem_halfLineSupportSubmodule_iff, Lp.ext_iff]
    constructor
    · intro hg
      filter_upwards [Lp.multiplicationOperator_ae (hχ_mem.toLp χ) g, hχ_mem.coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hg] with x hm hχ0 hz hg0
      rw [hm, hχ0, hz, Pi.zero_apply, smul_eq_mul]
      by_cases hx : x ≤ 0
      · rw [hg0 hx, mul_zero]
      · simp [χ, hx]
    · intro hM
      filter_upwards [Lp.multiplicationOperator_ae (hχ_mem.toLp χ) g, hχ_mem.coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hM] with x hm hχ0 hz hM0 hx
      rw [hm, hχ0, smul_eq_mul] at hM0; rw [hz] at hM0; simpa [χ, hx] using hM0
  rw [heq]; exact isClosed_singleton.preimage M.continuous

/-- The boundary Hardy subspace
$H^2_+(\mathbb{R}) = \mathcal{F}_B^{-1}(\chi_{(0,\infty)} L^2(\mathbb{R}))$ of $L^2(\mathbb{R})$,
consisting of functions whose Bochner–Fourier transform vanishes almost everywhere on
$(-\infty, 0]$. -/
def hardyLineSubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  halfLineSupportSubmodule.map (Lp.bochnerPlancherelEquivReal ℂ).symm.toLinearMap

/-- Membership in `hardyLineSubmodule` means the Bochner–Fourier transform vanishes almost
everywhere on $(-\infty, 0]$. -/
@[simp]
theorem mem_hardyLineSubmodule_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ hardyLineSubmodule ↔
      ∀ᵐ ξ ∂volume, ξ ≤ 0 → (Lp.bochnerPlancherelEquivReal ℂ f) ξ = 0 := by
  simp only [hardyLineSubmodule, Submodule.mem_map]; constructor
  · rintro ⟨g, hg, rfl⟩
    change ∀ᵐ ξ ∂volume, ξ ≤ 0 →
      (Lp.bochnerPlancherelEquivReal ℂ ((Lp.bochnerPlancherelEquivReal ℂ).symm g)) ξ = 0
    rw [LinearIsometryEquiv.apply_symm_apply]; exact hg
  · intro hf
    exact ⟨Lp.bochnerPlancherelEquivReal ℂ f, hf,
      (Lp.bochnerPlancherelEquivReal ℂ).symm_apply_apply f⟩

/-- `hardyLineSubmodule` is a closed subspace of `L²(ℝ)`. -/
theorem isClosed_hardyLineSubmodule :
    IsClosed (hardyLineSubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  have heq : (hardyLineSubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      (Lp.bochnerPlancherelEquivReal ℂ) ⁻¹'
        (halfLineSupportSubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    ext f; exact mem_hardyLineSubmodule_iff f
  rw [heq]
  exact isClosed_halfLineSupportSubmodule.preimage (Lp.bochnerPlancherelEquivReal ℂ).continuous

end HardyLine

section CayleyTransform

private theorem memLp_two_of_lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ)
    (hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ < ⊤) : MemLp f 2 μ := by
  change eLpNorm f 2 μ < ⊤
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, eLpNorm']
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlint

private theorem lintegral_enorm_sq_lt_top_of_memLp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ < ⊤ := by
  have h : eLpNorm f 2 μ < ⊤ := hf
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable, eLpNorm'] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h

private def cayleyReal (x : ℝ) : ℝ := Real.pi⁻¹ * Real.arctan x

/-- The Cayley parameterization $x \mapsto \pi^{-1}\arctan x \pmod{1}$ of `AddCircle 1`. -/
@[expose]
def cayleyCircle (x : ℝ) : AddCircle (1 : ℝ) :=
  ((Real.pi⁻¹ * Real.arctan x : ℝ) : AddCircle (1 : ℝ))

/-- Pointwise unfolding lemma for `cayleyCircle`. -/
@[simp]
theorem cayleyCircle_apply (x : ℝ) :
    cayleyCircle x = ((Real.pi⁻¹ * Real.arctan x : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

private def cayleyKernel (x : ℝ) : ℂ := ((Real.pi.sqrt : ℂ) * ((x : ℂ) + Complex.I))⁻¹

/-- Continuity of `cayleyCircle`. -/
theorem continuous_cayleyCircle : Continuous cayleyCircle :=
  continuous_quotient_mk'.comp (continuous_const.mul Real.continuous_arctan)

private theorem measurable_cayleyKernel : Measurable cayleyKernel :=
  (measurable_const.mul ((Complex.measurable_ofReal.comp measurable_id).add measurable_const)).inv

private theorem cayleyReal_mem_Ioo (x : ℝ) :
    cayleyReal x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  dsimp only [cayleyReal]
  have h1 := Real.neg_pi_div_two_lt_arctan x; have h2 := Real.arctan_lt_pi_div_two x
  have hpi_inv : (0 : ℝ) < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hpi_eq : Real.pi⁻¹ * (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  constructor <;> nlinarith

private theorem cayleyReal_strictMono : StrictMono cayleyReal := fun _ _ hxy ↦
  mul_lt_mul_of_pos_left (Real.arctan_strictMono hxy) (inv_pos.mpr Real.pi_pos)

private theorem cayleyReal_image_univ :
    cayleyReal '' Set.univ = Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioo]; constructor
  · rintro ⟨x, rfl⟩; exact cayleyReal_mem_Ioo x
  · rintro ⟨hy1, hy2⟩; refine ⟨Real.tan (Real.pi * y), ?_⟩; dsimp only [cayleyReal]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]),
      inv_mul_cancel_left₀ Real.pi_ne_zero]

private theorem hasDerivAt_cayleyReal (x : ℝ) :
    HasDerivAt cayleyReal ((Real.pi * (1 + x ^ 2))⁻¹) x := by
  convert (Real.hasDerivAt_arctan x).const_mul Real.pi⁻¹ using 1
  · ext y; rfl
  · field_simp [Real.pi_ne_zero, (show 0 < 1 + x ^ 2 by positivity).ne']

private theorem cayleyKernel_ne_zero (x : ℝ) : cayleyKernel x ≠ 0 := by
  dsimp only [cayleyKernel]
  refine inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
    fun h ↦ ?_)
  have him := congr_arg Complex.im h; simp at him

private theorem norm_sq_cayleyKernel (x : ℝ) :
    ‖cayleyKernel x‖ ^ 2 = (Real.pi * (1 + x ^ 2))⁻¹ := by
  dsimp only [cayleyKernel]
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Complex.normSq_eq_norm_sq,
    show Complex.normSq ((x : ℂ) + Complex.I) = 1 + x ^ 2 by simp [Complex.normSq_apply]; ring]

private theorem enorm_sq_cayleyKernel (x : ℝ) :
    ‖cayleyKernel x‖ₑ ^ 2 = ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_cayleyKernel]

private theorem lintegral_haarAddCircle_eq_cayley (g : AddCircle (1 : ℝ) → ℝ≥0∞) :
    ∫⁻ b : AddCircle (1 : ℝ), g b ∂AddCircle.haarAddCircle =
      ∫⁻ x : ℝ, ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) * g (cayleyCircle x) := by
  have h1 : (∫⁻ b : AddCircle (1 : ℝ), g b ∂AddCircle.haarAddCircle) =
      ∫⁻ a in Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1), g (a : AddCircle (1 : ℝ)) := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
    rw [← hvol, ← AddCircle.lintegral_preimage (T := 1) (-(1 / 2 : ℝ)) g]
  have hae : (Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) : Set ℝ) =ᵐ[volume]
      Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by ring]
    exact Ioo_ae_eq_Ioc.symm
  rw [h1, setLIntegral_congr hae, ← cayleyReal_image_univ,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_cayleyReal x).hasDerivWithinAt)
      (cayleyReal_strictMono.monotone.monotoneOn _) (fun a ↦ g (a : AddCircle (1 : ℝ))),
    setLIntegral_univ]; rfl

/-- Almost-everywhere pullback along `cayleyCircle` from `AddCircle.haarAddCircle` to Lebesgue
measure on `ℝ`. -/
theorem ae_cayleyCircle {P : AddCircle (1 : ℝ) → Prop}
    (hP : ∀ᵐ b ∂AddCircle.haarAddCircle (T := 1), P b) :
    ∀ᵐ x ∂volume, P (cayleyCircle x) := by
  obtain ⟨T, hST, hT_meas, hT_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have h0 : ∫⁻ x : ℝ, ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) *
      T.indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞) (cayleyCircle x) = 0 := by
    rw [← lintegral_haarAddCircle_eq_cayley]
    change ∫⁻ b : AddCircle (1 : ℝ), T.indicator (fun _ ↦ (1 : ℝ≥0∞)) b ∂AddCircle.haarAddCircle = 0
    rw [lintegral_indicator_const hT_meas, hT_null, mul_zero]
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) *
      T.indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞) (cayleyCircle x)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((measurable_const.indicator hT_meas).comp continuous_cayleyCircle.measurable)
  rw [lintegral_eq_zero_iff' hm.aemeasurable] at h0; filter_upwards [h0] with x hx
  have hpos : ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rcases mul_eq_zero.mp hx with h | h
  · exact (hpos h).elim
  · by_contra hPx
    have hxT : cayleyCircle x ∈ T := hST hPx
    rw [Set.indicator_of_mem hxT] at h
    exact one_ne_zero h

private theorem memLp_cayleyTransform (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    MemLp (fun x : ℝ ↦ cayleyKernel x * F (cayleyCircle x)) 2 (volume : Measure ℝ) := by
  let F₀ : AddCircle (1 : ℝ) → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hae : (fun x : ℝ ↦ cayleyKernel x * F (cayleyCircle x)) =ᵐ[volume]
      fun x : ℝ ↦ cayleyKernel x * F₀ (cayleyCircle x) := by
    filter_upwards [ae_cayleyCircle (Lp.aestronglyMeasurable F).ae_eq_mk] with x hx; rw [hx]
  refine memLp_two_of_lintegral_enorm_sq_lt_top
    ((measurable_cayleyKernel.mul ((Lp.aestronglyMeasurable F).measurable_mk.comp
      continuous_cayleyCircle.measurable)).aestronglyMeasurable.congr hae.symm) ?_
  have hlint : ∫⁻ x : ℝ, ‖cayleyKernel x * F (cayleyCircle x)‖ₑ ^ (2 : ℕ) ∂volume =
      ∫⁻ b : AddCircle (1 : ℝ), ‖F b‖ₑ ^ (2 : ℕ) ∂AddCircle.haarAddCircle := by
    rw [lintegral_haarAddCircle_eq_cayley]
    exact lintegral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [eNorm_mul, mul_pow, enorm_sq_cayleyKernel])
  rw [hlint]; exact lintegral_enorm_sq_lt_top_of_memLp_two (Lp.memLp F)

private def cayleyIso :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun F := (memLp_cayleyTransform F).toLp (fun x ↦ cayleyKernel x * F (cayleyCircle x))
  map_add' F G := Lp.ext <| by
    filter_upwards [(memLp_cayleyTransform (F + G)).coeFn_toLp,
      Lp.coeFn_add ((memLp_cayleyTransform F).toLp _) ((memLp_cayleyTransform G).toLp _),
      (memLp_cayleyTransform F).coeFn_toLp, (memLp_cayleyTransform G).coeFn_toLp,
      ae_cayleyCircle (Lp.coeFn_add F G)] with x hFG hadd hF hG hcirc
    rw [hFG, hadd, Pi.add_apply, hF, hG, hcirc, Pi.add_apply, mul_add]
  map_smul' c F := Lp.ext <| by
    filter_upwards [(memLp_cayleyTransform (c • F)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cayleyTransform F).toLp _),
      (memLp_cayleyTransform F).coeFn_toLp,
      ae_cayleyCircle (Lp.coeFn_smul c F)] with x hcF hsmul hF hcirc
    simp only [RingHom.id_apply]
    rw [hcF, hsmul, Pi.smul_apply, hF, hcirc, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  norm_map' F := by
    change ‖(memLp_cayleyTransform F).toLp _‖ = ‖F‖
    rw [Lp.norm_toLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (memLp_cayleyTransform F).aestronglyMeasurable, eLpNorm', Lp.norm_def,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable F), eLpNorm']
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]; congr 2
    rw [lintegral_haarAddCircle_eq_cayley]
    exact lintegral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [eNorm_mul, mul_pow, enorm_sq_cayleyKernel])

private theorem surjective_cayleyIso : Function.Surjective cayleyIso := by
  intro f
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_ae : (f : ℝ → ℂ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  let ι : AddCircle (1 : ℝ) → ℝ := fun b ↦
    (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) b : ℝ)
  have hι_meas : Measurable ι :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (T := 1) (-(1 / 2 : ℝ))).measurable
  let G : AddCircle (1 : ℝ) → ℂ := fun b ↦
    (cayleyKernel (Real.tan (Real.pi * ι b)))⁻¹ * f₀ (Real.tan (Real.pi * ι b))
  have htan_meas : Measurable (fun b : AddCircle (1 : ℝ) ↦ Real.tan (Real.pi * ι b)) := by
    have htan_eq : (fun b : AddCircle (1 : ℝ) ↦ Real.tan (Real.pi * ι b)) =
        (fun b ↦ Real.sin (Real.pi * ι b)) / (fun b ↦ Real.cos (Real.pi * ι b)) := by
      ext b; exact Real.tan_eq_sin_div_cos _
    rw [htan_eq]; exact (Real.measurable_sin.comp (measurable_const.mul hι_meas)).div
      (Real.measurable_cos.comp (measurable_const.mul hι_meas))
  have hG_meas : Measurable G :=
    (measurable_cayleyKernel.comp htan_meas).inv.mul
      ((Lp.aestronglyMeasurable f).measurable_mk.comp htan_meas)
  have hG_cayley : ∀ x : ℝ, G (cayleyCircle x) = (cayleyKernel x)⁻¹ * f₀ x := by
    intro x; have h := cayleyReal_mem_Ioo x
    have hιx : ι (cayleyCircle x) = cayleyReal x := by
      dsimp only [ι, cayleyCircle, cayleyReal] at h ⊢
      rw [AddCircle.equivIoc_coe_of_mem ⟨h.1, by linarith [h.2]⟩]
    dsimp only [G, cayleyReal] at hιx ⊢
    rw [hιx, mul_inv_cancel_left₀ Real.pi_ne_zero, Real.tan_arctan]
  have hG_mem : MemLp G 2 (AddCircle.haarAddCircle (T := 1)) := by
    refine memLp_two_of_lintegral_enorm_sq_lt_top hG_meas.aestronglyMeasurable ?_
    have hlint : ∫⁻ b : AddCircle (1 : ℝ), ‖G b‖ₑ ^ (2 : ℕ) ∂AddCircle.haarAddCircle =
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℕ) ∂volume := by
      rw [lintegral_haarAddCircle_eq_cayley]
      refine (lintegral_congr_ae (.of_forall fun x ↦ ?_)).trans
        (lintegral_congr_ae (hf₀_ae.symm.mono fun x hx ↦ by
          change ‖f₀ x‖ₑ ^ (2 : ℕ) = ‖f x‖ₑ ^ (2 : ℕ); rw [hx]))
      have hk0 : ‖cayleyKernel x‖ₑ ≠ 0 := by
        rw [ne_eq, eNorm_eq_zero]; exact cayleyKernel_ne_zero x
      rw [hG_cayley x, eNorm_mul, mul_pow, ← enorm_sq_cayleyKernel,
        eNorm_inv (cayleyKernel_ne_zero x), ← mul_assoc,
        ← mul_pow, ENNReal.mul_inv_cancel hk0 eNorm_ne_top, one_pow, one_mul]
    rw [hlint]; exact lintegral_enorm_sq_lt_top_of_memLp_two (Lp.memLp f)
  refine ⟨hG_mem.toLp G, Lp.ext ?_⟩
  filter_upwards [(memLp_cayleyTransform (hG_mem.toLp G)).coeFn_toLp,
    ae_cayleyCircle hG_mem.coeFn_toLp, hf₀_ae] with x h1 h2 h3
  change ((memLp_cayleyTransform (hG_mem.toLp G)).toLp _ : ℝ → ℂ) x = (f : ℝ → ℂ) x
  rw [h1, h2, hG_cayley x, ← mul_assoc, mul_inv_cancel₀ (cayleyKernel_ne_zero x), one_mul, h3]

/-- The unitary Cayley transform `L²(𝕋) ≃ₗᵢ[ℂ] L²(ℝ)` defined by
`(U F)(x) = (√π (x + i))⁻¹ F(π⁻¹ arctan x)`. -/
def cayleyUnitary :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective cayleyIso surjective_cayleyIso

/-- Almost-everywhere evaluation of `cayleyUnitary`. -/
theorem cayleyUnitary_coeFn (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (cayleyUnitary F : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ((Real.pi.sqrt : ℂ) * ((x : ℂ) + Complex.I))⁻¹ *
        F ((Real.pi⁻¹ * Real.arctan x : ℝ)) := by
  change (cayleyIso F : ℝ → ℂ) =ᵐ[volume] _; exact (memLp_cayleyTransform F).coeFn_toLp

/-- `cayleyUnitary` intertwines `Lp.multiplicationOperator` on `L²(𝕋)` and `L²(ℝ)`. -/
theorem cayleyUnitary_multiplicationOperator
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : Lp ℂ ∞ (volume : Measure ℝ))
    (hab : ∀ᵐ x ∂volume, b x = a (cayleyCircle x)) :
    cayleyUnitary.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Lp.multiplicationOperator a =
      Lp.multiplicationOperator b ∘L
        cayleyUnitary.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
  simp only [ContinuousLinearMap.comp_apply]
  filter_upwards [cayleyUnitary_coeFn (Lp.multiplicationOperator a F),
    Lp.multiplicationOperator_ae b (cayleyUnitary F), cayleyUnitary_coeFn F,
    ae_cayleyCircle (Lp.multiplicationOperator_ae a F), hab] with x h1 h2 h3 h4 h5
  change (cayleyUnitary (Lp.multiplicationOperator a F) : ℝ → ℂ) x =
    (Lp.multiplicationOperator b (cayleyUnitary F) : ℝ → ℂ) x
  rw [h1, h2, h3, h5]
  have h4' : (Lp.multiplicationOperator a F) ((Real.pi⁻¹ * Real.arctan x : ℝ)) =
      a ((Real.pi⁻¹ * Real.arctan x : ℝ)) * F ((Real.pi⁻¹ * Real.arctan x : ℝ)) := by
    simpa [cayleyCircle, cayleyReal, smul_eq_mul] using h4
  rw [h4', smul_eq_mul]; dsimp only [cayleyCircle, cayleyReal]; ring

/-- The fundamental character `fourier 1` pulled back along `cayleyCircle` equals
`(1 + i x) / (1 - i x)`. -/
theorem fourier_one_cayleyCircle (x : ℝ) :
    fourier (1 : ℤ) (cayleyCircle x) =
      ((1 : ℂ) + Complex.I * (x : ℂ)) / ((1 : ℂ) - Complex.I * (x : ℂ)) := by
  have h1 : fourier (1 : ℤ) (cayleyCircle x) =
      Complex.exp (2 * Complex.I * (Real.arctan x : ℂ)) := by
    dsimp only [cayleyCircle, cayleyReal]; rw [fourier_coe_apply]; congr 1
    simp only [Int.cast_one]; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp [hpi]
  have h2 : Complex.exp (2 * Complex.I * (Real.arctan x : ℂ)) =
      (Complex.exp ((Real.arctan x : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan]
  have hden1 : ((1 : ℂ) - (x : ℂ) * Complex.I) ≠ 0 := by
    intro h; have hre := congr_arg Complex.re h; simp at hre
  have hden2 : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  push_cast; field_simp [hden1, hden2]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
  push_cast; linear_combination (-(x : ℂ) ^ 2) * hI2 + (-(x : ℂ) ^ 3) * hI3

private theorem cayleyUnitary_fourierBasis_nat (n : ℕ) :
    (cayleyUnitary (fourierBasis (T := 1) (n : ℤ)) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ((Real.pi.sqrt : ℂ) * Complex.I)⁻¹ *
        ((1 : ℂ) + Complex.I * (x : ℂ)) ^ n *
        ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ ^ (n + 1) := by
  rw [congr_fun (coe_fourierBasis (T := 1)) (n : ℤ)]
  filter_upwards [cayleyUnitary_coeFn (fourierLp (T := 1) 2 (n : ℤ)),
    ae_cayleyCircle (coeFn_fourierLp (T := 1) 2 (n : ℤ))] with x h1 h2
  have h2' : (fourierLp (T := 1) 2 (n : ℤ)) ((Real.pi⁻¹ * Real.arctan x : ℝ)) =
      fourier (T := 1) (n : ℤ) (cayleyCircle x) := by simpa [cayleyCircle, cayleyReal] using h2
  have hpow_f : fourier (T := 1) (n : ℤ) (cayleyCircle x) =
      (fourier (T := 1) (1 : ℤ) (cayleyCircle x)) ^ n := by
    dsimp only [cayleyCircle]
    rw [fourier_coe_apply (T := 1), fourier_coe_apply (T := 1), ← Complex.exp_nat_mul]
    congr 1; simp only [Int.cast_natCast, Int.cast_one]; push_cast; ring
  rw [h1, h2', hpow_f, fourier_one_cayleyCircle]
  have hden : ((1 : ℂ) - Complex.I * (x : ℂ)) ≠ 0 := by
    intro h; have hre := congr_arg Complex.re h; simp at hre
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsplit : (x : ℂ) + Complex.I = Complex.I * ((1 : ℂ) - Complex.I * (x : ℂ)) := by
    calc (x : ℂ) + Complex.I = Complex.I * 1 - Complex.I ^ 2 * (x : ℂ) := by rw [Complex.I_sq]; ring
      _ = Complex.I * ((1 : ℂ) - Complex.I * (x : ℂ)) := by ring
  rw [hsplit, div_pow, pow_succ]; field_simp [hden, hpi, Complex.I_ne_zero]
  rw [one_div, inv_pow, mul_assoc (((1 : ℂ) + Complex.I * (x : ℂ)) ^ n),
    mul_inv_cancel₀ (pow_ne_zero n hden), mul_one]

private def laguerreBase (m : ℕ) (t : ℝ) : ℂ :=
  if 0 < t then ((t ^ m * Real.exp (-t) : ℝ) : ℂ) else 0

private theorem integrableOn_Ioi_pow_mul_exp_neg (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-t)) (Set.Ioi 0) volume := by
  have hexp_half : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2)) (Set.Ioi 0) volume := by
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-s / 2)) (Real.exp (-t / 2)) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t := by
        convert (hasDerivAt_neg t).div_const (2 : ℝ) using 1; ring
      convert ((Real.hasDerivAt_exp (-t / 2)).comp t hd).const_mul (-2 : ℝ) using 1
      · ext s; simp
      · ring
    have htend : Tendsto (fun s : ℝ ↦ -2 * Real.exp (-s / 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ ↦ -2 * Real.exp (-(s / 2))) atTop (𝓝 (-2 * 0)) :=
        tendsto_const_nhds.mul
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const zero_lt_two))
      simpa [neg_div] using h2
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos _).le) htend
  refine (hexp_half.const_mul ((2 : ℝ) ^ m * (m.factorial : ℝ))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by positivity)]
  have hterm : (t / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (t / 2) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (div_nonneg ht.le zero_le_two) (m + 1))
  have hpow : t ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (t / 2) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hterm; linarith
  calc t ^ m * Real.exp (-t)
      ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (t / 2)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (-t / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem integrable_laguerreBase (m : ℕ) :
    Integrable (laguerreBase m) (volume : Measure ℝ) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union]
  exact ⟨(integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun
      (fun t ht ↦ by simp [laguerreBase, not_lt.mpr ht]) measurableSet_Iic,
    ((integrableOn_Ioi_pow_mul_exp_neg m).ofReal).congr_fun
      (fun t (ht : t ∈ Set.Ioi 0) ↦ by simp [laguerreBase, Set.mem_Ioi.mp ht]) measurableSet_Ioi⟩

private theorem memLp_Ioi_pow_mul_exp_neg_mul (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MemLp (fun t : ℝ ↦ if 0 < t then t ^ k * Real.exp (-δ * t) else 0) 2
      (volume : Measure ℝ) := by
  have h2δ : (2 * δ) ≠ 0 := by positivity
  have hcomp : Integrable (fun t : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun u ↦ u ^ (2 * k) * Real.exp (-u)) ((2 * δ) * t))
      (volume : Measure ℝ) :=
    ((integrableOn_Ioi_pow_mul_exp_neg (2 * k)).integrable_indicator
      measurableSet_Ioi).comp_mul_left' h2δ
  have hdom : Integrable (fun t : ℝ ↦
      if 0 < t then (t ^ k * Real.exp (-δ * t)) ^ 2 else 0) (volume : Measure ℝ) := by
    refine (hcomp.const_mul ((2 * δ)⁻¹ ^ (2 * k))).congr (.of_forall fun t ↦ ?_)
    dsimp only; by_cases ht : 0 < t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by positivity : 0 < 2 * δ * t))]
      have h1 : (2 * δ)⁻¹ ^ (2 * k) * (2 * δ * t) ^ (2 * k) = t ^ (2 * k) := by
        rw [← mul_pow, inv_mul_cancel_left₀ h2δ]
      have h2 : Real.exp (-(2 * δ * t)) = (Real.exp (-δ * t)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (2 * δ)⁻¹ ^ (2 * k) * ((2 * δ * t) ^ (2 * k) * Real.exp (-(2 * δ * t)))
          = ((2 * δ)⁻¹ ^ (2 * k) * (2 * δ * t) ^ (2 * k)) * Real.exp (-(2 * δ * t)) := by ring
        _ = (t ^ k * Real.exp (-δ * t)) ^ 2 := by
            rw [h1, h2, mul_pow, ← pow_mul, Nat.mul_comm k 2]
    · have h2δt : (2 * δ * t) ∉ Set.Ioi (0 : ℝ) := fun h ↦
        ht (pos_of_mul_pos_right h (by positivity))
      simp [ht, Set.indicator_of_notMem h2δt]
  refine (memLp_two_iff_integrable_sq_norm
    ((Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aestronglyMeasurable)).mpr
    (hdom.congr (.of_forall fun t ↦ ?_))
  by_cases ht : 0 < t
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Real.norm_eq_abs, sq_abs]
  · simp [ht]

private theorem integrable_Ioi_pow_mul_exp_neg_mul_norm (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (r : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun t : ℝ ↦ if 0 < t then t ^ k * Real.exp (-δ * t) * ‖r t‖ else 0)
      (volume : Measure ℝ) :=
  ((memLp_Ioi_pow_mul_exp_neg_mul k hδ).integrable_mul (Lp.memLp r).norm).congr
    (.of_forall fun t ↦ by by_cases ht : 0 < t <;> simp [ht])

private theorem memLp_laguerreBase_two (m : ℕ) :
    MemLp (laguerreBase m) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aestronglyMeasurable).mpr ?_
  refine ((memLp_two_iff_integrable_sq_norm
    (memLp_Ioi_pow_mul_exp_neg_mul m zero_lt_one).aestronglyMeasurable).mp
    (memLp_Ioi_pow_mul_exp_neg_mul m zero_lt_one)).congr (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t <;> simp [ht, Complex.norm_exp]

private noncomputable def laguerreBaseLp (m : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_laguerreBase_two m).toLp (laguerreBase m)

private theorem laguerreBaseLp_mem_halfLine (m : ℕ) :
    laguerreBaseLp m ∈ halfLineSupportSubmodule := by
  rw [mem_halfLineSupportSubmodule_iff]; dsimp only [laguerreBaseLp]
  filter_upwards [(memLp_laguerreBase_two m).coeFn_toLp] with t ht hle
  rw [ht]; simp [laguerreBase, not_lt.mpr hle]

private theorem integral_Ioi_pow_mul_exp_neg_mul (m : ℕ) (z : ℂ) (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((t ^ m : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
      (m.factorial : ℂ) * z⁻¹ ^ (m + 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := fun t ↦ by
    rw [Complex.norm_exp]; simp
  have hint_m : ∀ k : ℕ, IntegrableOn
      (fun t : ℝ ↦ ((t ^ k : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := fun k ↦ by
    refine ((integrableOn_Ioi_pow_mul_exp_neg_mul_aux k hz)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.le k), hnorm_exp t]
  induction m with
  | zero =>
    let F : ℝ → ℂ := fun s ↦ -z⁻¹ * Complex.exp (-z * (s : ℂ))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-z * (t : ℂ))) t := fun t _ ↦ by
      convert ((Complex.hasDerivAt_exp (-z * (t : ℂ))).comp t
        (Complex.ofRealCLM.hasDerivAt.const_mul (-z))).const_mul (-z⁻¹) using 1
      · ext s; simp [F]
      · simp; field_simp [hz0]
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, ← mul_zero ‖z⁻¹‖]
      exact (tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hz))).congr fun s ↦ by
        dsimp only [F, Function.comp_def, id_eq]; rw [norm_mul, norm_neg, hnorm_exp s, neg_mul]
    have hlim := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (by simpa using hint_m 0) htend
    simpa [F] using hlim
  | succ m ih =>
    let F : ℝ → ℂ := fun s ↦ -z⁻¹ * ((s ^ (m + 1) : ℝ) : ℂ) * Complex.exp (-z * (s : ℂ))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (((t ^ (m + 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) -
          (((m + 1 : ℝ) : ℂ) * z⁻¹) * (((t ^ m : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))) t :=
      fun t _ ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ ((s ^ (m + 1) : ℝ) : ℂ))
          ((((m + 1 : ℕ) : ℝ) * t ^ m : ℝ) : ℂ) t := by
        convert ((hasDerivAt_id t).pow (m + 1)).ofReal_comp using 1 <;> simp
      have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)))
          (-z * Complex.exp (-z * (t : ℂ))) t := by
        convert (Complex.hasDerivAt_exp (-z * (t : ℂ))).comp t
          (Complex.ofRealCLM.hasDerivAt.const_mul (-z)) using 1
        · ext s; simp
        · simp; ring
      convert (hp.mul he).const_mul (-z⁻¹) using 1
      · ext s; dsimp only [F, Pi.mul_apply]; ring
      · push_cast; field_simp [hz0]; ring
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, ← mul_zero ‖z⁻¹‖]
      have hpow_lim : Tendsto (fun s : ℝ ↦ s ^ (m + 1) * Real.exp (-z.re * s)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ ↦ u ^ (m + 1) * Real.exp (-u)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)
        have h2 := (tendsto_const_nhds (x := (z.re⁻¹) ^ (m + 1))).mul
          (h1.comp (tendsto_id.const_mul_atTop hz))
        rw [mul_zero] at h2
        refine h2.congr' ((Filter.eventually_gt_atTop 0).mono fun s (hs : 0 < s) ↦ ?_)
        dsimp only [Function.comp_def, id_eq]
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hz.ne', neg_mul]
      refine (tendsto_const_nhds.mul hpow_lim).congr'
        ((Filter.eventually_gt_atTop 0).mono fun s (hs : 0 < s) ↦ ?_)
      dsimp only [F]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hs.le _), hnorm_exp s]; ring
    have hlim := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((hint_m (m + 1)).sub ((hint_m m).const_mul _)) htend
    rw [integral_sub (hint_m (m + 1)) ((hint_m m).const_mul _), integral_const_mul,
      show F 0 = 0 by simp [F], sub_zero] at hlim
    rw [sub_eq_zero.mp hlim, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
where
  integrableOn_Ioi_pow_mul_exp_neg_mul_aux (k : ℕ) {a : ℝ} (ha : 0 < a) :
      IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-a * t)) (Set.Ioi 0) volume := by
    have hcomp : IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-u)) (Set.Ioi 0) volume :=
      integrableOn_Ioi_pow_mul_exp_neg k
    have hmap :
        IntegrableOn (fun t : ℝ ↦ (a * t) ^ k * Real.exp (-(a * t))) (Set.Ioi 0) volume := by
      have h1 := (hcomp.integrable_indicator measurableSet_Ioi).comp_mul_left' ha.ne'
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union] at h1
      refine h1.2.congr_fun (fun t (ht : t ∈ Set.Ioi 0) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos ha (Set.mem_Ioi.mp ht)))]
    refine IntegrableOn.congr_fun (hmap.const_mul (a⁻¹ ^ k)) (fun t _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ ha.ne', neg_mul]

private theorem bochnerFourierInv_laguerreBase (m : ℕ) (x : ℝ) :
    bochnerFourierInv (laguerreBase m) x =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ((m.factorial : ℂ) * ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ ^ (m + 1)) := by
  rw [bochnerFourierInv_def, Module.finrank_self ℝ]; simp only [Nat.cast_one]
  refine congr_arg (fun z : ℂ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • z) ?_
  have hsplit : (∫ t : ℝ, Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I) • laguerreBase m t) =
      ∫ t in Set.Ioi (0 : ℝ), ((t ^ m : ℝ) : ℂ) *
        Complex.exp (-((1 : ℂ) - Complex.I * (x : ℂ)) * (t : ℂ)) := by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), laguerreBase,
        ite_eq_left_iff.mpr fun h ↦ (h ht).elim, smul_eq_mul]
      rw [RCLike.inner_apply t x, conj_trivial, Complex.ofReal_mul (t ^ m), Complex.ofReal_exp,
        ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      refine congr_arg (fun w ↦ ((t ^ m : ℝ) : ℂ) * Complex.exp w) ?_; push_cast; ring
    · simp [ht, laguerreBase]
  rw [hsplit, integral_Ioi_pow_mul_exp_neg_mul m _ (by simp)]

private theorem span_range_smul_eq (c : ℕ → ℂ) (hc : ∀ n : ℕ, c n ≠ 0)
    (v : ℕ → Lp ℂ 2 (volume : Measure ℝ)) :
    Submodule.span ℂ (Set.range fun n : ℕ ↦ c n • v n) = Submodule.span ℂ (Set.range v) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨n, rfl⟩; exact Submodule.smul_mem _ (c n) (Submodule.subset_span ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    rw [← inv_smul_smul₀ (hc n) (v n)]
    exact Submodule.smul_mem _ (c n)⁻¹ (Submodule.subset_span ⟨n, rfl⟩)

private theorem span_range_le_of_step {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P Q : ℕ → E) (T : E →ₗ[ℂ] E)
    (h0 : P 0 ∈ Submodule.span ℂ (Set.range Q)) (hT : ∀ n : ℕ, T (P n) = P (n + 1))
    (hS : ∀ m : ℕ, T (Q m) ∈ Submodule.span ℂ (Set.range Q)) :
    Submodule.span ℂ (Set.range P) ≤ Submodule.span ℂ (Set.range Q) := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [← hT n]
    refine Submodule.span_induction (p := fun y _ ↦ T y ∈ Submodule.span ℂ (Set.range Q))
      (by rintro _ ⟨m, rfl⟩; exact hS m) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) ih

private theorem span_cayley_fourierBasis_eq_span_laguerre :
    Submodule.span ℂ
        (Set.range fun n : ℕ ↦ cayleyUnitary (fourierBasis (T := 1) (n : ℤ))) =
      Submodule.span ℂ
        (Set.range fun m : ℕ ↦ (Lp.bochnerPlancherelEquivReal ℂ).symm (laguerreBaseLp m)) := by
  let cP : ℂ := (Real.pi.sqrt : ℂ) * Complex.I
  have hcP : cP ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)) Complex.I_ne_zero
  let cR : ℕ → ℂ := fun m ↦ (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (m.factorial : ℂ)
  have hcR : ∀ m : ℕ, cR m ≠ 0 := fun m ↦ mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  let P : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    cP • cayleyUnitary (fourierBasis (T := 1) (n : ℤ))
  let R : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun m ↦
    (cR m)⁻¹ • (Lp.bochnerPlancherelEquivReal ℂ).symm (laguerreBaseLp m)
  have hP_ae : ∀ n : ℕ, (P n : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ((1 : ℂ) + Complex.I * (x : ℂ)) ^ n *
        ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ ^ (n + 1) := fun n ↦ by
    filter_upwards [Lp.coeFn_smul cP (cayleyUnitary (fourierBasis (T := 1) (n : ℤ))),
      cayleyUnitary_fourierBasis_nat n] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcP, one_mul]
  have hR_ae : ∀ m : ℕ, (R m : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ ^ (m + 1) := fun m ↦ by
    dsimp only [R, laguerreBaseLp]
    filter_upwards [Lp.coeFn_smul (cR m)⁻¹ ((Lp.bochnerPlancherelEquivReal ℂ).symm
      ((memLp_laguerreBase_two m).toLp (laguerreBase m))),
      (integrable_laguerreBase m).coeFn_bochnerPlancherelEquiv_symm_toLp
      (memLp_laguerreBase_two m)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, bochnerFourierInv_laguerreBase, Complex.real_smul, smul_eq_mul,
      ← mul_assoc (cR m)⁻¹, ← mul_assoc ((cR m)⁻¹ * _), mul_assoc (cR m)⁻¹]
    dsimp only [cR]; rw [inv_mul_cancel₀ (hcR m), one_mul]
  have hPR0 : P 0 = R 0 := Lp.ext <| by
    filter_upwards [hP_ae 0, hR_ae 0] with x h1 h2; simp [h1, h2]
  have hz_mem : MemLp (fun x : ℝ ↦ fourier (1 : ℤ) (cayleyCircle x)) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound
      ((fourier (1 : ℤ)).continuous.comp continuous_cayleyCircle).aestronglyMeasurable
      1 (.of_forall fun _ ↦ (Circle.norm_coe _).le)
  have hu_mem : MemLp (fun x : ℝ ↦ ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹) ∞
      (volume : Measure ℝ) := by
    refine memLp_top_of_bound (by fun_prop) 1 (.of_forall fun x ↦ ?_)
    rw [norm_inv, inv_le_one_iff₀]; right
    have hnsq : 1 ≤ ‖(1 : ℂ) - Complex.I * (x : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; nlinarith [sq_nonneg x]
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.I * (x : ℂ))]
  let Mz : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.multiplicationOperator (hz_mem.toLp _)
  let Mu : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.multiplicationOperator (hu_mem.toLp _)
  have hMzP : ∀ n : ℕ, Mz (P n) = P (n + 1) := fun n ↦ Lp.ext <| by
    filter_upwards [Lp.multiplicationOperator_ae (hz_mem.toLp _) (P n), hz_mem.coeFn_toLp,
      hP_ae n, hP_ae (n + 1)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul, fourier_one_cayleyCircle, div_eq_mul_inv, pow_succ', pow_succ']
    ring
  have hMuR : ∀ m : ℕ, Mu (R m) = R (m + 1) := fun m ↦ Lp.ext <| by
    filter_upwards [Lp.multiplicationOperator_ae (hu_mem.toLp _) (R m), hu_mem.coeFn_toLp,
      hR_ae m, hR_ae (m + 1)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul, pow_succ']; ring
  have hMzR : ∀ m : ℕ, Mz (R m) = (2 : ℂ) • R (m + 1) - R m := fun m ↦ Lp.ext <| by
    filter_upwards [Lp.multiplicationOperator_ae (hz_mem.toLp _) (R m), hz_mem.coeFn_toLp,
      hR_ae m, hR_ae (m + 1), Lp.coeFn_sub ((2 : ℂ) • R (m + 1)) (R m),
      Lp.coeFn_smul (2 : ℂ) (R (m + 1))] with x h1 h2 h3 h4 h5 h6
    have hadd : fourier (1 : ℤ) (cayleyCircle x) =
        -1 + 2 * ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ := by
      rw [fourier_one_cayleyCircle]
      have hden : ((1 : ℂ) - Complex.I * (x : ℂ)) ≠ 0 := by
        intro h; have hre := congr_arg Complex.re h; simp at hre
      field_simp [hden]; ring
    rw [h1, h2, h5, Pi.sub_apply, h6, Pi.smul_apply, h3, h4, smul_eq_mul, smul_eq_mul,
      hadd, pow_succ']; ring
  have hMuP : ∀ n : ℕ, Mu (P n) = (1 / 2 : ℂ) • P n + (1 / 2 : ℂ) • P (n + 1) :=
    fun n ↦ Lp.ext <| by
    filter_upwards [Lp.multiplicationOperator_ae (hu_mem.toLp _) (P n), hu_mem.coeFn_toLp,
      hP_ae n, hP_ae (n + 1), Lp.coeFn_add ((1 / 2 : ℂ) • P n) ((1 / 2 : ℂ) • P (n + 1)),
      Lp.coeFn_smul (1 / 2 : ℂ) (P n), Lp.coeFn_smul (1 / 2 : ℂ) (P (n + 1))] with
      x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h3, h4,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hden : ((1 : ℂ) - Complex.I * (x : ℂ)) ≠ 0 := by
      intro h; have hre := congr_arg Complex.re h; simp at hre
    have hsplit : (1 : ℂ) = (1 / 2 : ℂ) * ((1 : ℂ) - Complex.I * (x : ℂ)) +
        (1 / 2 : ℂ) * ((1 : ℂ) + Complex.I * (x : ℂ)) := by ring
    rw [pow_succ', pow_succ']
    linear_combination (((1 : ℂ) + Complex.I * (x : ℂ)) ^ n *
        ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ ^ (n + 1) *
        ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹) * hsplit +
      ((1 / 2 : ℂ) * (((1 : ℂ) + Complex.I * (x : ℂ)) ^ n *
        ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ ^ (n + 1))) * (mul_inv_cancel₀ hden)
  have hspan_PR : Submodule.span ℂ (Set.range P) = Submodule.span ℂ (Set.range R) :=
    le_antisymm
      (span_range_le_of_step P R Mz.toLinearMap
        (by rw [hPR0]; exact Submodule.subset_span ⟨0, rfl⟩) hMzP fun m ↦ by
        dsimp only [ContinuousLinearMap.coe_coe]; rw [hMzR m]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + 1, rfl⟩))
          (Submodule.subset_span ⟨m, rfl⟩))
      (span_range_le_of_step R P Mu.toLinearMap
        (by rw [← hPR0]; exact Submodule.subset_span ⟨0, rfl⟩) hMuR fun n ↦ by
        dsimp only [ContinuousLinearMap.coe_coe]; rw [hMuP n]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n + 1, rfl⟩)))
  rw [← span_range_smul_eq (fun _ ↦ cP) (fun _ ↦ hcP)
      (fun n : ℕ ↦ cayleyUnitary (fourierBasis (T := 1) (n : ℤ))),
    ← span_range_smul_eq (fun m ↦ (cR m)⁻¹) (fun m ↦ inv_ne_zero (hcR m))
      (fun m : ℕ ↦ (Lp.bochnerPlancherelEquivReal ℂ).symm (laguerreBaseLp m))]
  exact hspan_PR

private theorem span_laguerreBaseLp_topologicalClosure_eq :
    (Submodule.span ℂ (Set.range laguerreBaseLp)).topologicalClosure =
      halfLineSupportSubmodule := by
  have hle : (Submodule.span ℂ (Set.range laguerreBaseLp)).topologicalClosure ≤
      halfLineSupportSubmodule :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr laguerreBaseLp_mem_halfLine))
      isClosed_halfLineSupportSubmodule
  refine le_antisymm hle fun g hg ↦ ?_
  let S := (Submodule.span ℂ (Set.range laguerreBaseLp)).topologicalClosure
  have hS_proj : S.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr (Submodule.isClosed_topologicalClosure _)
  let r : Lp ℂ 2 (volume : Measure ℝ) := g - S.starProjection g
  have hr_mem : r ∈ halfLineSupportSubmodule :=
    halfLineSupportSubmodule.sub_mem hg (hle (S.starProjection_apply_mem g))
  have hr_orth : ∀ m : ℕ, ⟪laguerreBaseLp m, r⟫_ℂ = 0 := fun m ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range.mpr ⟨m, rfl⟩)))
      (S.sub_starProjection_mem_orthogonal g)
  suffices hr_zero : r = 0 by rw [sub_eq_zero.mp hr_zero]; exact S.starProjection_apply_mem g
  let w : ℝ → ℂ := fun t ↦ if 0 < t then ((Real.exp (-t) : ℝ) : ℂ) * r t else 0
  have hw_meas : AEStronglyMeasurable w (volume : Measure ℝ) :=
    (((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable r)).indicator
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))).congr
      (.of_forall fun t ↦ by by_cases ht : 0 < t <;> simp [w, ht])
  have hw_mem2 : MemLp w 2 (volume : Measure ℝ) :=
    memLp_two_of_lintegral_enorm_sq_lt_top hw_meas <|
      (lintegral_mono fun t ↦ by
        by_cases ht : 0 < t
        · simp only [w, ite_eq_left_iff.mpr fun h ↦ (h ht).elim, eNorm_mul]
          have hexp : ‖((Real.exp (-t) : ℝ) : ℂ)‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              ENNReal.ofReal_le_one]
            exact Real.exp_le_one_iff.mpr (by linarith)
          exact pow_le_pow_left' (mul_le_of_le_one_left' hexp) 2
        · simp [w, ht]).trans_lt (lintegral_enorm_sq_lt_top_of_memLp_two (Lp.memLp r))
  have hw_int : Integrable w (volume : Measure ℝ) := by
    have he2 : MemLp (fun t : ℝ ↦ if 0 < t then ((Real.exp (-t) : ℝ) : ℂ) else 0) 2
        (volume : Measure ℝ) :=
      (memLp_laguerreBase_two 0).ae_eq (.of_forall fun t ↦ by
        by_cases ht : 0 < t <;> simp [laguerreBase, ht])
    refine (he2.integrable_mul (Lp.memLp r)).congr (.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t <;> simp [w, ht]
  have hw_moments : ∀ k : ℕ, ∫ t : ℝ, ((t ^ k : ℝ) : ℂ) * w t = 0 := fun k ↦ by
    have hinner := hr_orth k; rw [L2.inner_def] at hinner
    refine (integral_congr_ae ?_).trans hinner; dsimp only [laguerreBaseLp]
    filter_upwards [(memLp_laguerreBase_two k).coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply]; by_cases htpos : 0 < t
    · simp only [w, laguerreBase, ite_eq_left_iff.mpr fun h ↦ (h htpos).elim, Complex.conj_ofReal]
      push_cast; ring
    · simp [w, laguerreBase, htpos]
  let U : Set ℂ := {z : ℂ | -1 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let Φ : ℕ → ℂ → ℂ := fun k z ↦
    ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ k * Complex.exp (Complex.I * z * (t : ℂ)) * w t
  have hΦ_deriv : ∀ (k : ℕ) (z₀ : ℂ), z₀ ∈ U → HasDerivAt (Φ k) (Φ (k + 1) z₀) z₀ := by
    intro k z₀ hz₀
    let δ : ℝ := (z₀.im + 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [show -1 < z₀.im from hz₀]
    have hzim_ball : ∀ z ∈ Metric.ball z₀ δ, δ < z.im + 1 := fun z hz ↦ by
      have hdist := Complex.abs_im_le_norm (z - z₀); rw [Complex.sub_im] at hdist
      have hball : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      dsimp [δ] at hball ⊢; linarith [(abs_lt.mp (hdist.trans_lt hball)).1]
    have hF_dom : ∀ (m : ℕ) (z : ℂ), z ∈ Metric.ball z₀ δ →
        ∀ t : ℝ, ‖(Complex.I * (t : ℂ)) ^ m * Complex.exp (Complex.I * z * (t : ℂ)) * w t‖ ≤
          if 0 < t then t ^ m * Real.exp (-δ * t) * ‖r t‖ else 0 := by
      intro m z hz t; by_cases ht : 0 < t
      · simp only [w, ite_eq_left_iff.mpr fun h ↦ (h ht).elim, norm_mul, norm_pow,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
          abs_of_pos (Real.exp_pos _), Complex.norm_exp]
        have hre : (Complex.I * z * (t : ℂ)).re = -z.im * t := by simp
        rw [hre, ← mul_assoc (t ^ m * Real.exp (-z.im * t)), mul_assoc (t ^ m), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hzim_ball z hz]))
            (pow_nonneg ht.le m)) (norm_nonneg _)
      · simp [w, ht]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
      (Filter.Eventually.of_forall fun z ↦
        (((Complex.continuous_ofReal.const_mul Complex.I).pow k).mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul (Complex.I * z)))
          ).aestronglyMeasurable.mul hw_meas)
      ((integrable_Ioi_pow_mul_exp_neg_mul_norm k hδ r).mono' (by fun_prop)
        (.of_forall (hF_dom k z₀ (Metric.mem_ball_self hδ))))
      ((((Complex.continuous_ofReal.const_mul Complex.I).pow (k + 1)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul (Complex.I * z₀)))
        ).aestronglyMeasurable.mul hw_meas)
      (Filter.Eventually.of_forall fun t z hz ↦ hF_dom (k + 1) z hz t)
      (integrable_Ioi_pow_mul_exp_neg_mul_norm (k + 1) hδ r)
      (Filter.Eventually.of_forall fun t z _ ↦ ?_)).2
    have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.I * z * (t : ℂ)) (Complex.I * 1 * (t : ℂ)) z :=
      ((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)
    convert (((Complex.hasDerivAt_exp (Complex.I * z * (t : ℂ))).comp z hd1).const_mul
      ((Complex.I * (t : ℂ)) ^ k)).mul_const (w t) using 1
    · ext y; simp [Function.comp_def]
    · rw [pow_succ']; ring
  have hΦ0_an : AnalyticOnNhd ℂ (Φ 0) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hΦ_deriv 0 z hz).differentiableAt.differentiableWithinAt) hU_open
  have hΦ0_iter : ∀ k : ℕ, ∀ z ∈ U, iteratedDeriv k (Φ 0) z = Φ k z := by
    intro k; induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz; rw [iteratedDeriv_succ,
        EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) fun w hw ↦ ih w hw)]
      exact (hΦ_deriv k z hz).deriv
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  have hord_top : analyticOrderAt (Φ 0) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n ↦ ?_
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hΦ0_an 0 h0U)]
    intro k _; rw [hΦ0_iter k 0 h0U]; dsimp only [Φ]
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow, ← Complex.ofReal_pow,
      mul_assoc, integral_const_mul, hw_moments k, mul_zero]
  have hΦ0_eq0 : Set.EqOn (Φ 0) 0 U :=
    hΦ0_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_gt (LinearMap.isLinear (Complex.imCLM : ℂ →ₗ[ℝ] ℝ)) (-1)).isPreconnected
      h0U (analyticOrderAt_eq_top.mp hord_top)
  have hbf_zero : ∀ ξ : ℝ, bochnerFourier w ξ = 0 := fun ξ ↦ by
    rw [bochnerFourier_def]
    have h0 := hΦ0_eq0 (show (-(ξ : ℂ)) ∈ U by simp [U])
    dsimp only [Φ] at h0; simp only [pow_zero, one_mul, Pi.zero_apply] at h0
    have hint : (∫ t : ℝ, Complex.exp (-(⟪t, ξ⟫_ℝ : ℂ) * Complex.I) • w t) = 0 := by
      convert h0 using 2; ext t
      rw [RCLike.inner_apply t ξ, starRingEnd_apply, star_trivial, smul_eq_mul]
      push_cast; ring_nf
    rw [hint, smul_zero]
  have hw_lp_zero : hw_mem2.toLp w = 0 := by
    apply (Lp.bochnerPlancherelEquivReal ℂ).injective; rw [map_zero]; apply Lp.ext
    filter_upwards [hw_int.coeFn_bochnerPlancherelEquiv_toLp hw_mem2,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
    rw [h1, hbf_zero ξ, h2, Pi.zero_apply]
  have hr_nonpos : ∀ᵐ t ∂volume, t ≤ 0 → r t = 0 :=
    (mem_halfLineSupportSubmodule_iff (g := r)).mp hr_mem
  apply Lp.ext
  filter_upwards [Lp.ext_iff.mp hw_lp_zero, hw_mem2.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hr_nonpos] with t h1 h2 h3 hle
  rw [h3, Pi.zero_apply]
  by_cases ht : 0 < t
  · rw [h2, h3] at h1
    simp only [w, ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Pi.zero_apply, mul_eq_zero,
      Complex.ofReal_eq_zero] at h1
    rcases h1 with hexp | hr0
    · exact ((Real.exp_pos (-t)).ne' hexp).elim
    · exact hr0
  · exact hle (not_lt.mp ht)

private theorem map_topologicalClosure_linearIsometryEquiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (S : Submodule ℂ H₁) :
    S.topologicalClosure.map e.toLinearMap = (S.map e.toLinearMap).topologicalClosure := by
  ext y
  change y ∈ e.toHomeomorph '' closure (S : Set H₁) ↔ y ∈ closure (e.toHomeomorph '' (S : Set H₁))
  rw [e.toHomeomorph.image_closure]

/-- The Cayley transform maps `TauCeti.hardySubmodule` onto `hardyLineSubmodule`. -/
theorem map_hardySubmodule_cayleyUnitary :
    TauCeti.hardySubmodule.map cayleyUnitary.toLinearMap = hardyLineSubmodule := by
  rw [TauCeti.hardySubmodule_def, map_topologicalClosure_linearIsometryEquiv,
    Submodule.map_span, ← Set.range_comp]
  change (Submodule.span ℂ
      (Set.range fun n : ℕ ↦ cayleyUnitary (fourierBasis (T := 1) (n : ℤ)))).topologicalClosure =
    hardyLineSubmodule
  rw [span_cayley_fourierBasis_eq_span_laguerre]
  have h1 : (Submodule.span ℂ
      (Set.range fun m : ℕ ↦
        (Lp.bochnerPlancherelEquivReal ℂ).symm (laguerreBaseLp m))).topologicalClosure =
      ((Submodule.span ℂ (Set.range laguerreBaseLp)).map
        (Lp.bochnerPlancherelEquivReal ℂ).symm.toLinearMap).topologicalClosure := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [h1, ← map_topologicalClosure_linearIsometryEquiv,
    span_laguerreBaseLp_topologicalClosure_eq]; rfl

end CayleyTransform

end MeasureTheory
